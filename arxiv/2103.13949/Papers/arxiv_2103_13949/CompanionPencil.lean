module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leili Rafiee Sevyeri, Robert M. Corless,
   "Approximate GCD in Lagrange bases", arXiv:2103.13949, https://arxiv.org/abs/2103.13949.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Generalized Companion Matrix Pencils and Root Clustering in Lagrange Bases

This module formalizes the generalized companion matrix pencil for polynomials represented by values
at distinct interpolation nodes in a Lagrange basis, together with root cluster polynomials,
multiplicity-weighted centroid merging, multiple-root Taylor perturbation identities, and the
deterministic divide-and-conquer root clustering algorithm from Leili Rafiee Sevyeri and
Robert M. Corless, *Approximate GCD in Lagrange bases* (`arXiv:2103.13949`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2103_13949.lagrangeNormFactor`: scalar normalization factor
  $\ell_k = (\prod_{j \neq k} (x_k - x_j))^{-1}$ of the $k$-th Lagrange basis polynomial.
* `Papers.arxiv_2103_13949.lagrangeCompanionC0` and
  `Papers.arxiv_2103_13949.lagrangeCompanionC1`: the $(n + 2) \times (n + 2)$ generalized
  companion matrix pair $(\mathbf{C}_0, \mathbf{C}_1)$ associated with nodes $x_0, \ldots, x_n$ and
  values $p_0, \ldots, p_n$.
* `Papers.arxiv_2103_13949.det_lagrangeCompanionPencil_eq_eval_interpolate`,
  `Papers.arxiv_2103_13949.det_lagrangeCompanionPencil_eq_eval`, and
  `Papers.arxiv_2103_13949.det_lagrangeCompanionPencil_poly`: Corless's Lagrange companion pencil
  determinant identity $\det(z \mathbf{C}_1 - \mathbf{C}_0) = P(z)$ for the Lagrange interpolant and
  for polynomials of degree at most $n$, both pointwise and in the polynomial ring $F[X]$.
* `Papers.arxiv_2103_13949.eval_eq_zero_iff_exists_generalizedEigenvector`: generalized
  eigenvalue characterization of polynomial roots in a Lagrange basis.
* `Papers.arxiv_2103_13949.RootCluster`, `Papers.arxiv_2103_13949.clusteredListPoly`,
  `Papers.arxiv_2103_13949.clusteredFinsetPoly`, and `Papers.arxiv_2103_13949.mergeClusters`:
  root clusters $(c, m) \in \mathbb{C} \times \mathbb{N}$, their associated monic polynomials, and
  multiplicity-weighted centroid merging.
* `Papers.arxiv_2103_13949.eval_iterate_derivative_mul_X_sub_C_pow`,
  `Papers.arxiv_2103_13949.perturbed_multiple_root_eq`, and
  `Papers.arxiv_2103_13949.exists_taylor_remainder_multiple_root`: multiple-root derivative,
  perturbation equation, and exact Taylor expansion for $m$-fold zeros.
* `Papers.arxiv_2103_13949.clusterRootsDC`, `Papers.arxiv_2103_13949.sum_mult_clusterRootsDC`,
  `Papers.arxiv_2103_13949.clusterRootsDC_three_point_benchmark`,
  `Papers.arxiv_2103_13949.clusterRootsDC_five_point_real`, and
  `Papers.arxiv_2103_13949.divide_and_conquer_recurrence_bound`: deterministic divide-and-conquer
  complex root clustering, multiplicity conservation, concrete clustering benchmarks, and the
  $O(n \log n)$ divide-and-conquer recurrence bound.

## Source correspondence

* Section 3 (``, lines 837–868): `lagrangeNormFactor`,
  `lagrangeCompanionC0`, `lagrangeCompanionC1`, `det_lagrangeCompanionPencil_eq_eval_interpolate`,
  `det_lagrangeCompanionPencil_eq_eval`, `det_lagrangeCompanionPencil_poly`,
  `eval_eq_zero_iff_exists_generalizedEigenvector`.
* Section 4 (``, ``, lines 937–1180) and Section 7
  clustering traces (lines 1413–1416): `RootCluster`, `mergeClusters`, `perturbed_multiple_root_eq`,
  `sortClustersByRe`, `sortClustersByIm`, `mergeIntoStrip`, `checkStrip`, `clusterSortedDC`,
  `clusterRootsDC`, `sum_mult_clusterRootsDC`, `mult_pos_of_mem_clusterRootsDC`,
  `clusterRootsDC_three_point_benchmark`, `clusterRootsDC_five_point_real`,
  `clusterRootsDC_section7_P`, `clusterRootsDC_section7_Q`, `divide_and_conquer_recurrence_bound`.
* Section 8 (``, lines 1536–1540): `eval_iterate_derivative_mul_X_sub_C_pow`,
  `exists_taylor_remainder_multiple_root`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_13949

open scoped BigOperators Matrix Polynomial

/-! ### Section 3: Generalized Companion Matrix Pencil in Lagrange Basis -/

section CompanionPencil

/-- Scalar normalization factor $\ell_k = (\prod_{j \neq k} (x_k - x_j))^{-1}$ of the $k$-th
Lagrange basis polynomial associated with nodes $x_0, \ldots, x_n$. -/
noncomputable def lagrangeNormFactor {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (k : Fin (n + 1)) : F :=
  (∏ j ∈ Finset.univ.erase k, (x k - x j))⁻¹

/-- Definitional characterization of `lagrangeNormFactor`. -/
theorem lagrangeNormFactor_def {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (k : Fin (n + 1)) :
    lagrangeNormFactor x k = (∏ j ∈ Finset.univ.erase k, (x k - x j))⁻¹ :=
  rfl

/-- The scalar normalization factor agrees with `Lagrange.nodalWeight` over `Finset.univ`. -/
theorem lagrangeNormFactor_eq_nodalWeight {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (k : Fin (n + 1)) :
    lagrangeNormFactor x k = Lagrange.nodalWeight Finset.univ x k := by
  rw [lagrangeNormFactor_def, Lagrange.nodalWeight, Finset.prod_inv_distrib]

/-- For pairwise distinct nodes, every Lagrange normalization factor $\ell_k$ is nonzero. -/
theorem lagrangeNormFactor_ne_zero {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) (k : Fin (n + 1)) :
    lagrangeNormFactor x k ≠ 0 := by
  rw [lagrangeNormFactor_eq_nodalWeight]
  exact Lagrange.nodalWeight_ne_zero hx.injOn (Finset.mem_univ k)

/-- Factorization $L_k(X) = \ell_k \prod_{j \neq k} (X - x_j)$ of the $k$-th Lagrange basis
polynomial in terms of `lagrangeNormFactor`. -/
theorem lagrangeBasis_eq_normFactor_mul_prod {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (k : Fin (n + 1)) :
    Lagrange.basis Finset.univ x k =
      Polynomial.C (lagrangeNormFactor x k) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (x j)) := by
  rw [lagrangeNormFactor_def, Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, map_prod]

/-- Generalized companion matrix $\mathbf{C}_0 \in F^{(n+2) \times (n+2)}$ of a polynomial given by
its values $p_0, \ldots, p_n$ at nodes $x_0, \ldots, x_n$, with border row
$(0, -p_0, \ldots, -p_n)$, border column $(0, \ell_0, \ldots, \ell_n)^T$, and diagonal node block
$\mathrm{diag}(x_0, \ldots, x_n)$. -/
noncomputable def lagrangeCompanionC0 {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) : Matrix (Fin (n + 2)) (Fin (n + 2)) F :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 0 (fun k ↦ -p k) j)
      (fun k ↦ Fin.cases (lagrangeNormFactor x k) (fun m ↦ if k = m then x k else 0) j)
      i

/-- Definitional characterization of `lagrangeCompanionC0`. -/
theorem lagrangeCompanionC0_def {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) (i j : Fin (n + 2)) :
    lagrangeCompanionC0 x p i j =
      Fin.cases
        (Fin.cases 0 (fun k ↦ -p k) j)
        (fun k ↦ Fin.cases (lagrangeNormFactor x k) (fun m ↦ if k = m then x k else 0) j)
        i := rfl

@[simp, grind =]
theorem lagrangeCompanionC0_zero_zero {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) : lagrangeCompanionC0 x p 0 0 = 0 := rfl

@[simp, grind =]
theorem lagrangeCompanionC0_zero_succ {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) (k : Fin (n + 1)) : lagrangeCompanionC0 x p 0 k.succ = -p k := rfl

@[simp, grind =]
theorem lagrangeCompanionC0_succ_zero {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) (k : Fin (n + 1)) :
    lagrangeCompanionC0 x p k.succ 0 = lagrangeNormFactor x k := rfl

@[simp, grind =]
theorem lagrangeCompanionC0_succ_succ {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) (k j : Fin (n + 1)) :
    lagrangeCompanionC0 x p k.succ j.succ = if k = j then x k else 0 := rfl

/-- Companion pencil matrix $\mathbf{C}_1 \in F^{(n+2) \times (n+2)}$ equal to the identity matrix
except with its $(0, 0)$ entry replaced by $0$. -/
def lagrangeCompanionC1 (F : Type*) [Zero F] [One F] (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) F :=
  Matrix.of fun i j ↦
    Fin.cases 0 (fun k ↦ Fin.cases 0 (fun m ↦ if k = m then 1 else 0) j) i

/-- Definitional characterization of `lagrangeCompanionC1`. -/
theorem lagrangeCompanionC1_def (F : Type*) [Zero F] [One F] (n : ℕ) (i j : Fin (n + 2)) :
    lagrangeCompanionC1 F n i j =
      Fin.cases 0 (fun k ↦ Fin.cases 0 (fun m ↦ if k = m then 1 else 0) j) i := rfl

@[simp, grind =]
theorem lagrangeCompanionC1_zero_zero (F : Type*) [Zero F] [One F] (n : ℕ) :
    lagrangeCompanionC1 F n 0 0 = 0 := rfl

@[simp, grind =]
theorem lagrangeCompanionC1_zero_succ (F : Type*) [Zero F] [One F] (n : ℕ) (k : Fin (n + 1)) :
    lagrangeCompanionC1 F n 0 k.succ = 0 := rfl

@[simp, grind =]
theorem lagrangeCompanionC1_succ_zero (F : Type*) [Zero F] [One F] (n : ℕ) (k : Fin (n + 1)) :
    lagrangeCompanionC1 F n k.succ 0 = 0 := rfl

@[simp, grind =]
theorem lagrangeCompanionC1_succ_succ (F : Type*) [Zero F] [One F] (n : ℕ) (k j : Fin (n + 1)) :
    lagrangeCompanionC1 F n k.succ j.succ = if k = j then 1 else 0 := rfl

/-- Bordered diagonal matrix over a commutative ring $R$, unifying scalar and polynomial determinant
expansions of $z \mathbf{C}_1 - \mathbf{C}_0$. -/
private def borderedDiagMatrix {R : Type*} [CommRing R] {n : ℕ}
    (u v d : Fin (n + 1) → R) : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 0 u j)
      (fun k ↦ Fin.cases (v k) (fun m ↦ if k = m then d k else 0) j)
      i

/-- Determinant of a bordered diagonal matrix via Laplace expansion along row $0$ and column $0$. -/
private lemma det_borderedDiagMatrix {R : Type*} [CommRing R] {n : ℕ}
    (u v d : Fin (n + 1) → R) :
    (borderedDiagMatrix u v d).det =
      ∑ k : Fin (n + 1), -(u k * v k) * ∏ j ∈ Finset.univ.erase k, d j := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h00 : borderedDiagMatrix u v d 0 0 = 0 := rfl
  rw [h00, mul_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    (borderedDiagMatrix u v d).submatrix Fin.succ k.succ.succAbove
  change (-1 : R) ^ (k.succ : ℕ) * borderedDiagMatrix u v d 0 k.succ * M.det =
    -(u k * v k) * ∏ j ∈ Finset.univ.erase k, d j
  have h0k : borderedDiagMatrix u v d 0 k.succ = u k := rfl
  rw [h0k, Matrix.det_succ_column_zero M]
  have hMcol0 : ∀ i : Fin (n + 1), M i 0 = v i := fun i ↦ by
    simp [M, borderedDiagMatrix]
  have hsub_zero : ∀ i : Fin (n + 1), i ≠ k →
      (M.submatrix i.succAbove Fin.succ).det = 0 := by
    intro i hik
    obtain ⟨m, hm⟩ : ∃ m : Fin n, i.succAbove m = k :=
      Fin.exists_succAbove_eq hik.symm
    refine Matrix.det_eq_zero_of_row_eq_zero m fun j ↦ ?_
    have hcol : k.succ.succAbove j.succ = (k.succAbove j).succ :=
      Fin.succ_succAbove_succ k j
    simp only [Matrix.submatrix_apply, M, borderedDiagMatrix, Matrix.of_apply, hcol,
      Fin.cases_succ, hm]
    exact ite_eq_right (Fin.succAbove_ne k j).symm
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [hsub_zero i hik, mul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have hsub_diag : M.submatrix k.succAbove Fin.succ =
      Matrix.diagonal (fun j : Fin n ↦ d (k.succAbove j)) := by
    ext i j
    have hcol : k.succ.succAbove j.succ = (k.succAbove j).succ :=
      Fin.succ_succAbove_succ k j
    simp only [Matrix.submatrix_apply, M, borderedDiagMatrix, Matrix.of_apply, hcol,
      Fin.cases_succ, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : k.succAbove i ≠ k.succAbove j :=
        Fin.succAbove_right_injective.ne hij
      simp [hij, hne]
  rw [hMcol0 k, hsub_diag, Matrix.det_diagonal]
  have hprod : (∏ j : Fin n, d (k.succAbove j)) = ∏ j ∈ Finset.univ.erase k, d j := by
    have hmap : Finset.univ.erase k =
        Finset.univ.map ⟨k.succAbove, Fin.succAbove_right_injective⟩ := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hy, _⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hy; ⟨j, trivial, hj⟩,
        by rintro ⟨j, _, rfl⟩; exact ⟨Fin.succAbove_ne k j, trivial⟩⟩
    rw [hmap, Finset.prod_map]
    rfl
  rw [hprod, Fin.val_succ, pow_succ]
  calc
    (-1 : R) ^ (k : ℕ) * (-1 : R) * u k *
          ((-1 : R) ^ (k : ℕ) * v k * ∏ j ∈ Finset.univ.erase k, d j)
        = ((-1 : R) ^ (k : ℕ) * (-1 : R) ^ (k : ℕ)) * (-1 : R) * (u k * v k) *
            ∏ j ∈ Finset.univ.erase k, d j := by ring
    _ = -(u k * v k) * ∏ j ∈ Finset.univ.erase k, d j := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

/-- Helper expressing the scalar pencil $z \mathbf{C}_1 - \mathbf{C}_0$ as `borderedDiagMatrix`. -/
private lemma sub_lagrangeCompanionPencil_eq_borderedDiag {F : Type*} [Field F] {n : ℕ}
    (x p : Fin (n + 1) → F) (z : F) :
    z • lagrangeCompanionC1 F n - lagrangeCompanionC0 x p =
      borderedDiagMatrix p (fun k ↦ -lagrangeNormFactor x k) (fun k ↦ z - x k) := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun m ↦ ?_) j
  · simp [borderedDiagMatrix]
  · simp [borderedDiagMatrix]
  · simp [borderedDiagMatrix]
  · by_cases hkm : k = m <;> simp [borderedDiagMatrix, hkm]

/-- Corless's Lagrange companion pencil theorem (interpolant evaluation form): for distinct nodes
$x_0, \ldots, x_n$, the determinant $\det(z \mathbf{C}_1 - \mathbf{C}_0)$ equals the Lagrange
interpolant of $(x_k, p_k)$ evaluated at $z$. -/
theorem det_lagrangeCompanionPencil_eq_eval_interpolate {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) (p : Fin (n + 1) → F) (z : F) :
    Matrix.det (z • lagrangeCompanionC1 F n - lagrangeCompanionC0 x p) =
      (Lagrange.interpolate Finset.univ x p).eval z := by
  rw [sub_lagrangeCompanionPencil_eq_borderedDiag, det_borderedDiagMatrix]
  by_cases hz : ∀ k : Fin (n + 1), z ≠ x k
  · rw [Lagrange.eval_interpolate_not_at_node p (fun k _ ↦ hz k),
      Lagrange.eval_nodal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : z - x k ≠ 0 := sub_ne_zero.mpr (hz k)
    rw [← lagrangeNormFactor_eq_nodalWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    calc
      -(p k * -lagrangeNormFactor x k) * ∏ j ∈ Finset.univ.erase k, (z - x j)
          = ((z - x k) * (z - x k)⁻¹) *
              ((∏ j ∈ Finset.univ.erase k, (z - x j)) * lagrangeNormFactor x k * p k) := by
            rw [mul_inv_cancel₀ hzk]
            ring
      _ = ((z - x k) * ∏ j ∈ Finset.univ.erase k, (z - x j)) *
            (lagrangeNormFactor x k * (z - x k)⁻¹ * p k) := by ring
  · push Not at hz
    obtain ⟨k₀, rfl⟩ := hz
    rw [Lagrange.eval_interpolate_at_node p hx.injOn (Finset.mem_univ k₀), Finset.sum_eq_single k₀]
    · have hprod : (∏ j ∈ Finset.univ.erase k₀, (x k₀ - x j)) =
          (lagrangeNormFactor x k₀)⁻¹ := by
        rw [lagrangeNormFactor_def, inv_inv]
      have hne : lagrangeNormFactor x k₀ ≠ 0 := lagrangeNormFactor_ne_zero hx k₀
      rw [hprod]
      calc
        -(p k₀ * -lagrangeNormFactor x k₀) * (lagrangeNormFactor x k₀)⁻¹
            = p k₀ * (lagrangeNormFactor x k₀ * (lagrangeNormFactor x k₀)⁻¹) := by ring
        _ = p k₀ := by rw [mul_inv_cancel₀ hne, mul_one]
    · intro k _ hk
      have hmem : k₀ ∈ Finset.univ.erase k :=
        Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₀⟩
      rw [Finset.prod_eq_zero hmem (sub_self (x k₀)), mul_zero]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀

/-- Corless's Lagrange companion pencil theorem (polynomial evaluation form): for distinct nodes
$x_0, \ldots, x_n$ and any polynomial $P \in F[X]$ of degree strictly less than $n + 1$,
$\det(z \mathbf{C}_1 - \mathbf{C}_0) = P(z)$ for every $z \in F$. -/
theorem det_lagrangeCompanionPencil_eq_eval {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) {P : F[X]}
    (hdeg : P.degree < ((n + 1 : ℕ) : WithBot ℕ)) (z : F) :
    Matrix.det (z • lagrangeCompanionC1 F n - lagrangeCompanionC0 x (fun k ↦ P.eval (x k))) =
      P.eval z := by
  rw [det_lagrangeCompanionPencil_eq_eval_interpolate hx]
  have hcard : (((Finset.univ : Finset (Fin (n + 1))).card : ℕ) : WithBot ℕ) =
      ((n + 1 : ℕ) : WithBot ℕ) := by simp
  rw [← Lagrange.eq_interpolate hx.injOn (hcard.symm ▸ hdeg)]

/-- Convenience specialization of `det_lagrangeCompanionPencil_eq_eval` under the bound
$\mathrm{natDegree}(P) \le n$. -/
theorem det_lagrangeCompanionPencil_eq_eval_of_natDegree_le {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) {P : F[X]}
    (hdeg : P.natDegree ≤ n) (z : F) :
    Matrix.det (z • lagrangeCompanionC1 F n - lagrangeCompanionC0 x (fun k ↦ P.eval (x k))) =
      P.eval z := by
  refine det_lagrangeCompanionPencil_eq_eval hx ?_ z
  exact (Polynomial.degree_le_of_natDegree_le hdeg).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))

/-- Polynomial-ring determinant identity for the Lagrange companion pencil: over $F[X]$, the
characteristic determinant $\det(X \mathbf{C}_1 - \mathbf{C}_0)$ equals $P$ whenever $x_0, \ldots,
x_n$ are distinct and $\mathrm{natDegree}(P) \le n$. -/
theorem det_lagrangeCompanionPencil_poly {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) {P : F[X]}
    (hdeg : P.natDegree ≤ n) :
    Matrix.det ((Polynomial.X : F[X]) • (lagrangeCompanionC1 F n).map Polynomial.C -
      (lagrangeCompanionC0 x (fun k ↦ P.eval (x k))).map Polynomial.C) = P := by
  have hpencil :
      (Polynomial.X : F[X]) • (lagrangeCompanionC1 F n).map Polynomial.C -
        (lagrangeCompanionC0 x (fun k ↦ P.eval (x k))).map Polynomial.C =
      borderedDiagMatrix
        (fun k ↦ Polynomial.C (P.eval (x k)))
        (fun k ↦ -Polynomial.C (lagrangeNormFactor x k))
        (fun k ↦ Polynomial.X - Polynomial.C (x k)) := by
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun m ↦ ?_) j
    · simp [borderedDiagMatrix]
    · simp [borderedDiagMatrix]
    · simp [borderedDiagMatrix]
    · by_cases hkm : k = m <;> simp [borderedDiagMatrix, hkm]
  rw [hpencil, det_borderedDiagMatrix]
  have hdeg' : P.degree < (((Finset.univ : Finset (Fin (n + 1))).card : ℕ) : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hdeg).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  conv_rhs => rw [Lagrange.eq_interpolate hx.injOn hdeg', Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lagrangeBasis_eq_normFactor_mul_prod]
  ring

/-- Generalized eigenvalue characterization of polynomial roots in a Lagrange basis: for distinct
nodes $x_0, \ldots, x_n$ and $P \in F[X]$ with $\mathrm{natDegree}(P) \le n$, a scalar $z \in F$ is
a root of $P$ if and only if there exists a nonzero vector $v \in F^{n+2}$ satisfying
$\mathbf{C}_0 v = z \mathbf{C}_1 v$. -/
theorem eval_eq_zero_iff_exists_generalizedEigenvector {F : Type*} [Field F] {n : ℕ}
    {x : Fin (n + 1) → F} (hx : Function.Injective x) {P : F[X]}
    (hdeg : P.natDegree ≤ n) (z : F) :
    P.eval z = 0 ↔ ∃ v : Fin (n + 2) → F, v ≠ 0 ∧
      lagrangeCompanionC0 x (fun k ↦ P.eval (x k)) *ᵥ v =
        z • (lagrangeCompanionC1 F n *ᵥ v) := by
  rw [← det_lagrangeCompanionPencil_eq_eval_of_natDegree_le hx hdeg z,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ ⟨v, hv0, ?_⟩, fun ⟨v, hv0, hv⟩ ↦ ⟨v, hv0, ?_⟩⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hv
    exact hv.symm
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
    exact hv.symm

end CompanionPencil

/-! ### Section 4 & Section 8: Root Clusters, Multiplicity Perturbation, and Clustering -/

section RootClusters

/-- A complex root cluster represented by its center $c \in \mathbb{C}$ and multiplicity
$m \in \mathbb{N}$. -/
@[ext]
structure RootCluster where
  /-- Approximate complex root location (cluster center). -/
  center : ℂ
  /-- Estimated root multiplicity assigned to the cluster. -/
  mult : ℕ

/-- Monic polynomial factor $(X - c)^m \in \mathbb{C}[X]$ associated with a single root cluster. -/
noncomputable def RootCluster.polyFactor (c : RootCluster) : ℂ[X] :=
  (Polynomial.X - Polynomial.C c.center) ^ c.mult

/-- Definitional characterization of `RootCluster.polyFactor`. -/
theorem RootCluster.polyFactor_def (c : RootCluster) :
    c.polyFactor = (Polynomial.X - Polynomial.C c.center) ^ c.mult := rfl

@[simp]
theorem monic_polyFactor (c : RootCluster) : c.polyFactor.Monic :=
  (Polynomial.monic_X_sub_C c.center).pow c.mult

@[simp, grind =]
theorem natDegree_polyFactor (c : RootCluster) : c.polyFactor.natDegree = c.mult := by
  rw [RootCluster.polyFactor_def, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

@[simp, grind =]
theorem roots_polyFactor (c : RootCluster) :
    c.polyFactor.roots = Multiset.replicate c.mult c.center := by
  rw [RootCluster.polyFactor_def, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton]

/-- Monic polynomial $\prod_{(c, m) \in L} (X - c)^m$ associated with a list of root clusters. -/
noncomputable def clusteredListPoly (L : List RootCluster) : ℂ[X] :=
  (L.map RootCluster.polyFactor).prod

/-- Definitional characterization of `clusteredListPoly`. -/
theorem clusteredListPoly_def (L : List RootCluster) :
    clusteredListPoly L = (L.map RootCluster.polyFactor).prod := rfl

@[simp, grind =]
theorem clusteredListPoly_nil : clusteredListPoly [] = 1 := rfl

@[simp, grind =]
theorem clusteredListPoly_cons (c : RootCluster) (L : List RootCluster) :
    clusteredListPoly (c :: L) = c.polyFactor * clusteredListPoly L := rfl

@[simp]
theorem monic_clusteredListPoly (L : List RootCluster) : (clusteredListPoly L).Monic := by
  induction L with
  | nil => exact Polynomial.monic_one
  | cons c L ih => exact (monic_polyFactor c).mul ih

@[simp, grind =]
theorem natDegree_clusteredListPoly (L : List RootCluster) :
    (clusteredListPoly L).natDegree = (L.map RootCluster.mult).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [clusteredListPoly_cons, (monic_polyFactor c).natDegree_mul (monic_clusteredListPoly L),
      natDegree_polyFactor, ih, List.map_cons, List.sum_cons]

@[simp, grind =]
theorem roots_clusteredListPoly (L : List RootCluster) :
    (clusteredListPoly L).roots =
      ((L.map fun c ↦ Multiset.replicate c.mult c.center) : Multiset (Multiset ℂ)).sum := by
  classical
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [clusteredListPoly_cons,
      Polynomial.roots_mul ((monic_polyFactor c).mul (monic_clusteredListPoly L)).ne_zero,
      roots_polyFactor, ih]; simp

/-- Monic polynomial $\prod_{c \in S} (X - c.\mathrm{center})^{c.\mathrm{mult}}$ associated with a
finite set of root clusters. -/
noncomputable def clusteredFinsetPoly (S : Finset RootCluster) : ℂ[X] :=
  ∏ c ∈ S, c.polyFactor

/-- Definitional characterization of `clusteredFinsetPoly`. -/
theorem clusteredFinsetPoly_def (S : Finset RootCluster) :
    clusteredFinsetPoly S = ∏ c ∈ S, c.polyFactor := rfl

@[simp]
theorem monic_clusteredFinsetPoly (S : Finset RootCluster) : (clusteredFinsetPoly S).Monic :=
  Polynomial.monic_prod_of_monic S RootCluster.polyFactor fun c _ ↦ monic_polyFactor c

@[simp, grind =]
theorem natDegree_clusteredFinsetPoly (S : Finset RootCluster) :
    (clusteredFinsetPoly S).natDegree = ∑ c ∈ S, c.mult := by
  rw [clusteredFinsetPoly_def,
    Polynomial.natDegree_prod_of_monic S RootCluster.polyFactor (fun c _ ↦ monic_polyFactor c)]
  exact Finset.sum_congr rfl fun c _ ↦ natDegree_polyFactor c

@[simp, grind =]
theorem degree_clusteredFinsetPoly (S : Finset RootCluster) :
    (clusteredFinsetPoly S).degree = ((∑ c ∈ S, c.mult : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_clusteredFinsetPoly S).ne_zero,
    natDegree_clusteredFinsetPoly]

@[simp, grind =]
theorem roots_clusteredFinsetPoly (S : Finset RootCluster) :
    (clusteredFinsetPoly S).roots = ∑ c ∈ S, Multiset.replicate c.mult c.center := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [clusteredFinsetPoly_def]
  | insert c S hc ih =>
    rw [clusteredFinsetPoly_def, Finset.prod_insert hc, ← clusteredFinsetPoly_def,
      Polynomial.roots_mul ((monic_polyFactor c).mul (monic_clusteredFinsetPoly S)).ne_zero,
      roots_polyFactor, ih, Finset.sum_insert hc]

/-- Multiplicity-weighted centroid merge of two root clusters $(u, d_u)$ and $(v, d_v)$ into
$\left(\frac{d_u u + d_v v}{d_u + d_v}, d_u + d_v\right)$. -/
noncomputable def mergeClusters (u v : RootCluster) : RootCluster :=
  ⟨((u.mult : ℂ) * u.center + (v.mult : ℂ) * v.center) / ((u.mult + v.mult : ℕ) : ℂ),
    u.mult + v.mult⟩

/-- Definitional characterization of `mergeClusters`. -/
theorem mergeClusters_def (u v : RootCluster) :
    mergeClusters u v =
      ⟨((u.mult : ℂ) * u.center + (v.mult : ℂ) * v.center) / ((u.mult + v.mult : ℕ) : ℂ),
        u.mult + v.mult⟩ := rfl

@[simp, grind =]
theorem mergeClusters_center (u v : RootCluster) :
    (mergeClusters u v).center =
      ((u.mult : ℂ) * u.center + (v.mult : ℂ) * v.center) / ((u.mult + v.mult : ℕ) : ℂ) := rfl

@[simp, grind =]
theorem mergeClusters_mult (u v : RootCluster) : (mergeClusters u v).mult = u.mult + v.mult := rfl

/-- Multiplicity-weighted cluster merging is commutative. -/
theorem mergeClusters_comm (u v : RootCluster) : mergeClusters u v = mergeClusters v u := by
  ext <;> simp [add_comm]

/-- Distance from the left cluster center $u$ to the merged centroid equals
$\frac{d_v}{d_u + d_v} \|u - v\|$ whenever $d_u + d_v > 0$. -/
theorem norm_center_sub_mergeClusters_left {u v : RootCluster} (hpos : 0 < u.mult + v.mult) :
    ‖u.center - (mergeClusters u v).center‖ =
      (v.mult : ℝ) / ((u.mult + v.mult : ℕ) : ℝ) * ‖u.center - v.center‖ := by
  have hneC : ((u.mult + v.mult : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hdiff : u.center - (mergeClusters u v).center =
      ((v.mult : ℂ) / ((u.mult + v.mult : ℕ) : ℂ)) * (u.center - v.center) := by
    rw [mergeClusters_center, sub_div' hneC, div_mul_eq_mul_div]
    congr 1
    push_cast
    ring
  rw [hdiff, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]

/-- Distance from the right cluster center $v$ to the merged centroid equals
$\frac{d_u}{d_u + d_v} \|u - v\|$ whenever $d_u + d_v > 0$. -/
theorem norm_center_sub_mergeClusters_right {u v : RootCluster} (hpos : 0 < u.mult + v.mult) :
    ‖v.center - (mergeClusters u v).center‖ =
      (u.mult : ℝ) / ((u.mult + v.mult : ℕ) : ℝ) * ‖u.center - v.center‖ := by
  rw [mergeClusters_comm, add_comm u.mult v.mult, norm_sub_rev u.center v.center]
  exact norm_center_sub_mergeClusters_left (add_comm u.mult v.mult ▸ hpos)

/-- If $\|u - v\| \le \sigma$ and $d_u + d_v > 0$, the left cluster center lies within $\sigma$ of
the merged centroid. -/
theorem norm_center_sub_mergeClusters_left_le {u v : RootCluster} {σ : ℝ}
    (hpos : 0 < u.mult + v.mult) (hdist : ‖u.center - v.center‖ ≤ σ) :
    ‖u.center - (mergeClusters u v).center‖ ≤ σ := by
  rw [norm_center_sub_mergeClusters_left hpos]
  have hle : (v.mult : ℝ) / ((u.mult + v.mult : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast Nat.le_add_left v.mult u.mult
  calc
    (v.mult : ℝ) / ((u.mult + v.mult : ℕ) : ℝ) * ‖u.center - v.center‖
        ≤ 1 * σ := mul_le_mul hle hdist (norm_nonneg _) zero_le_one
    _ = σ := one_mul σ

/-- If $\|u - v\| \le \sigma$ and $d_u + d_v > 0$, the right cluster center lies within $\sigma$ of
the merged centroid. -/
theorem norm_center_sub_mergeClusters_right_le {u v : RootCluster} {σ : ℝ}
    (hpos : 0 < u.mult + v.mult) (hdist : ‖u.center - v.center‖ ≤ σ) :
    ‖v.center - (mergeClusters u v).center‖ ≤ σ := by
  rw [mergeClusters_comm, norm_sub_rev u.center v.center] at *
  exact norm_center_sub_mergeClusters_left_le (add_comm u.mult v.mult ▸ hpos) hdist

end RootClusters

/-! ### Multiple-Root Perturbation and Exact Taylor Expansion -/

section MultipleRootPerturbation

/-- At an $m$-fold root $r$ of $p(X) = q(X) (X - r)^m$, the $m$-th formal derivative satisfies
$p^{(m)}(r) = m!\, q(r)$. -/
theorem eval_iterate_derivative_mul_X_sub_C_pow (q : ℂ[X]) (r : ℂ) (m : ℕ) :
    (Polynomial.derivative^[m] (q * (Polynomial.X - Polynomial.C r) ^ m)).eval r =
      (m.factorial : ℂ) * q.eval r := by
  have hfac := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) m)
    (q * (Polynomial.X - Polynomial.C r) ^ m)
  rw [← hfac, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul,
    ← Polynomial.taylor_coeff, Polynomial.taylor_mul, Polynomial.taylor_pow]
  have hlin : Polynomial.taylor r (Polynomial.X - Polynomial.C r) = Polynomial.X := by
    simp [Polynomial.taylor_apply]
  have hcoeff : ((Polynomial.taylor r q * Polynomial.X ^ m).coeff m) = q.eval r := by
    simpa [Polynomial.taylor_coeff_zero] using
      Polynomial.coeff_mul_X_pow (Polynomial.taylor r q) m 0
  rw [hlin, hcoeff]

/-- Exact perturbation equation for a polynomial $p(X) = q(X) (X - r)^m$ perturbed by $\Delta p$:
every root $z$ of $p + \Delta p$ satisfies $(z - r)^m q(z) = -\Delta p(z)$. -/
theorem perturbed_multiple_root_eq (q : ℂ[X]) (r : ℂ) (m : ℕ) (Δp : ℂ[X]) (z : ℂ)
    (hz : (q * (Polynomial.X - Polynomial.C r) ^ m + Δp).eval z = 0) :
    (z - r) ^ m * q.eval z = -Δp.eval z := by
  have heval : q.eval z * (z - r) ^ m + Δp.eval z = 0 := by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using hz
  linear_combination heval

/-- Exact Taylor expansion around an $m$-fold root $r$ of $p(X) = q(X) (X - r)^m$: there exists a
remainder polynomial $\mathrm{rem} \in \mathbb{C}[X]$ such that for every displacement $\delta \in
\mathbb{C}$,
$$p(r + \delta) = \frac{p^{(m)}(r)}{m!} \delta^m + \delta^{m + 1}\, \mathrm{rem}(\delta).$$ -/
theorem exists_taylor_remainder_multiple_root (q : ℂ[X]) (r : ℂ) (m : ℕ) :
    ∃ rem : ℂ[X], ∀ δ : ℂ,
      (q * (Polynomial.X - Polynomial.C r) ^ m).eval (r + δ) =
        ((Polynomial.derivative^[m] (q * (Polynomial.X - Polynomial.C r) ^ m)).eval r /
          (m.factorial : ℂ)) * δ ^ m +
        δ ^ (m + 1) * rem.eval δ := by
  let qt : ℂ[X] := Polynomial.taylor r q
  refine ⟨qt /ₘ Polynomial.X, fun δ ↦ ?_⟩
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eval_iterate_derivative_mul_X_sub_C_pow, mul_div_cancel_left₀ _ hfac_ne]
  have htaylor : (q * (Polynomial.X - Polynomial.C r) ^ m).eval (r + δ) =
      qt.eval δ * δ ^ m := by
    rw [add_comm r δ, ← Polynomial.taylor_eval, Polynomial.taylor_mul, Polynomial.taylor_pow]
    have hlin : Polynomial.taylor r (Polynomial.X - Polynomial.C r) = Polynomial.X := by
      simp [Polynomial.taylor_apply]
    rw [hlin, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hdiv := Polynomial.modByMonic_add_div qt Polynomial.X
  have hmod : qt %ₘ Polynomial.X = Polynomial.C (q.eval r) := by
    rw [Polynomial.modByMonic_X, Polynomial.taylor_eval, zero_add]
  have hqt_eval : qt.eval δ = q.eval r + δ * (qt /ₘ Polynomial.X).eval δ := by
    have hev := congrArg (Polynomial.eval δ) hdiv
    rw [hmod] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hev
    exact hev.symm
  rw [htaylor, hqt_eval]
  ring

end MultipleRootPerturbation

/-! ### Divide-and-Conquer Complex Root Clustering (`Algorithm 1`) -/

section DivideAndConquerClustering

/-- Lexicographic $(\mathrm{Re}, \mathrm{Im})$ preorder on `RootCluster` centers. -/
def clusterReImLE (a b : RootCluster) : Prop :=
  a.center.re < b.center.re ∨ (a.center.re = b.center.re ∧ a.center.im ≤ b.center.im)

/-- Imaginary-part preorder on `RootCluster` centers used in the vertical strip merge. -/
def clusterImLE (a b : RootCluster) : Prop :=
  a.center.im ≤ b.center.im

/-- Stable sorting of root clusters by $(\mathrm{Re}, \mathrm{Im})$ lexicographic order. -/
noncomputable def sortClustersByRe (L : List RootCluster) : List RootCluster :=
  have := Classical.propDecidable
  L.mergeSort fun a b ↦ decide (clusterReImLE a b)

/-- Definitional characterization of `sortClustersByRe`. -/
theorem sortClustersByRe_def (L : List RootCluster) :
    sortClustersByRe L =
      (have := Classical.propDecidable; L.mergeSort fun a b ↦ decide (clusterReImLE a b)) := rfl

/-- `sortClustersByRe L` is a permutation of `L`. -/
theorem perm_sortClustersByRe (L : List RootCluster) : List.Perm (sortClustersByRe L) L :=
  List.mergeSort_perm L _

@[simp, grind =]
theorem length_sortClustersByRe (L : List RootCluster) :
    (sortClustersByRe L).length = L.length := (perm_sortClustersByRe L).length_eq

/-- If `L` is already sorted in lexicographic $(\mathrm{Re}, \mathrm{Im})$ order,
`sortClustersByRe` acts as the identity. -/
theorem sortClustersByRe_eq_self {L : List RootCluster}
    (h : L.Pairwise clusterReImLE) : sortClustersByRe L = L := by
  classical
  rw [sortClustersByRe_def]
  exact List.mergeSort_of_pairwise
    (h.imp fun {a b} hab ↦ @decide_eq_true _ (Classical.propDecidable _) hab)

/-- Stable sorting of root clusters by imaginary part of their centers. -/
noncomputable def sortClustersByIm (L : List RootCluster) : List RootCluster :=
  have := Classical.propDecidable
  L.mergeSort fun a b ↦ decide (clusterImLE a b)

/-- Definitional characterization of `sortClustersByIm`. -/
theorem sortClustersByIm_def (L : List RootCluster) :
    sortClustersByIm L =
      (have := Classical.propDecidable; L.mergeSort fun a b ↦ decide (clusterImLE a b)) := rfl

/-- `sortClustersByIm L` is a permutation of `L`. -/
theorem perm_sortClustersByIm (L : List RootCluster) : List.Perm (sortClustersByIm L) L :=
  List.mergeSort_perm L _

@[simp, grind =]
theorem length_sortClustersByIm (L : List RootCluster) :
    (sortClustersByIm L).length = L.length := (perm_sortClustersByIm L).length_eq

/-- If `L` is already sorted in nondecreasing imaginary-part order (in particular, when all input
clusters are real so $\mathrm{Im} = 0$), `sortClustersByIm` acts as the identity. -/
theorem sortClustersByIm_eq_self {L : List RootCluster}
    (h : L.Pairwise clusterImLE) : sortClustersByIm L = L := by
  classical
  rw [sortClustersByIm_def]
  exact List.mergeSort_of_pairwise
    (h.imp fun {a b} hab ↦ @decide_eq_true _ (Classical.propDecidable _) hab)

/-- For purely real clusters ($\mathrm{Im} = 0$), `sortClustersByIm` preserves list order. -/
theorem sortClustersByIm_of_im_eq_zero {L : List RootCluster}
    (h : ∀ c ∈ L, c.center.im = 0) : sortClustersByIm L = L := by
  refine sortClustersByIm_eq_self (List.pairwise_iff_forall_sublist.mpr ?_)
  intro a b hab
  change a.center.im ≤ b.center.im
  rw [h a (hab.subset List.mem_cons_self),
    h b (hab.subset (List.mem_cons_of_mem a List.mem_cons_self))]

/-- Strip-merging step: inserts `c` into the active strip list `L` by merging `c` into the first
cluster `u` in `L` within Euclidean distance $\sigma$, or appending `c` if no such `u` exists. -/
noncomputable def mergeIntoStrip (σ : ℝ) : List RootCluster → RootCluster → List RootCluster
  | [], c => [c]
  | u :: rest, c =>
    have := Classical.propDecidable
    if ‖u.center - c.center‖ ≤ σ then mergeClusters u c :: rest
    else u :: mergeIntoStrip σ rest c

@[simp, grind =]
theorem mergeIntoStrip_nil (σ : ℝ) (c : RootCluster) : mergeIntoStrip σ [] c = [c] := rfl

/-- Step-wise characterization of `mergeIntoStrip` on a nonempty list `u :: rest`. -/
theorem mergeIntoStrip_cons (σ : ℝ) (u : RootCluster) (rest : List RootCluster)
    (c : RootCluster) :
    mergeIntoStrip σ (u :: rest) c =
      (have := Classical.propDecidable
       if ‖u.center - c.center‖ ≤ σ then mergeClusters u c :: rest
       else u :: mergeIntoStrip σ rest c) := rfl

theorem mergeIntoStrip_cons_of_le {σ : ℝ} {u : RootCluster} (rest : List RootCluster)
    {c : RootCluster} (h : ‖u.center - c.center‖ ≤ σ) :
    mergeIntoStrip σ (u :: rest) c = mergeClusters u c :: rest := by
  rw [mergeIntoStrip_cons, ite_eq_left h]

theorem mergeIntoStrip_cons_of_gt {σ : ℝ} {u : RootCluster} (rest : List RootCluster)
    {c : RootCluster} (h : σ < ‖u.center - c.center‖) :
    mergeIntoStrip σ (u :: rest) c = u :: mergeIntoStrip σ rest c := by
  rw [mergeIntoStrip_cons, ite_eq_right (not_le_of_gt h)]

/-- Sequential strip check (`CheckStrip`) folding `mergeIntoStrip` across the strip list `R`. -/
noncomputable def checkStrip (σ : ℝ) (R : List RootCluster) : List RootCluster :=
  R.foldl (mergeIntoStrip σ) []

/-- Definitional characterization of `checkStrip`. -/
theorem checkStrip_def (σ : ℝ) (R : List RootCluster) :
    checkStrip σ R = R.foldl (mergeIntoStrip σ) [] := rfl

@[simp, grind =]
theorem checkStrip_nil (σ : ℝ) : checkStrip σ [] = [] := rfl

/-- Multiplicity conservation across a single `mergeIntoStrip` insertion. -/
theorem sum_mult_mergeIntoStrip (σ : ℝ) (L : List RootCluster) (c : RootCluster) :
    ((mergeIntoStrip σ L c).map RootCluster.mult).sum =
      (L.map RootCluster.mult).sum + c.mult := by
  induction L with
  | nil => simp
  | cons u rest ih =>
    rw [mergeIntoStrip_cons]
    split_ifs
    · simp [add_assoc, add_comm]
    · simp [ih, add_assoc]

/-- Positive-multiplicity preservation across `mergeIntoStrip`. -/
theorem mult_pos_of_mem_mergeIntoStrip {σ : ℝ} {L : List RootCluster} {c : RootCluster}
    (hL : ∀ u ∈ L, 0 < u.mult) (hc : 0 < c.mult) :
    ∀ w ∈ mergeIntoStrip σ L c, 0 < w.mult := by
  induction L with
  | nil =>
    intro w hw
    simp only [mergeIntoStrip_nil, List.mem_singleton] at hw
    exact hw ▸ hc
  | cons u rest ih =>
    intro w hw
    rw [mergeIntoStrip_cons] at hw
    split_ifs at hw
    · simp only [List.mem_cons] at hw
      rcases hw with hw | hw
      · rw [hw, mergeClusters_mult]
        exact Nat.add_pos_left (hL u List.mem_cons_self) c.mult
      · exact hL w (List.mem_cons_of_mem u hw)
    · simp only [List.mem_cons] at hw
      rcases hw with hw | hw
      · exact hw ▸ hL u List.mem_cons_self
      · exact ih (fun v hv ↦ hL v (List.mem_cons_of_mem u hv)) w hw

private lemma sum_mult_foldl_mergeIntoStrip (σ : ℝ) (acc R : List RootCluster) :
    ((R.foldl (mergeIntoStrip σ) acc).map RootCluster.mult).sum =
      (acc.map RootCluster.mult).sum + (R.map RootCluster.mult).sum := by
  induction R generalizing acc with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons, ih, sum_mult_mergeIntoStrip, List.map_cons, List.sum_cons, add_assoc]

private lemma mult_pos_foldl_mergeIntoStrip {σ : ℝ} {acc R : List RootCluster}
    (hacc : ∀ u ∈ acc, 0 < u.mult) (hR : ∀ c ∈ R, 0 < c.mult) :
    ∀ w ∈ R.foldl (mergeIntoStrip σ) acc, 0 < w.mult := by
  induction R generalizing acc with
  | nil => exact hacc
  | cons c rest ih =>
    rw [List.foldl_cons]
    exact ih (mult_pos_of_mem_mergeIntoStrip hacc (hR c List.mem_cons_self))
      (fun v hv ↦ hR v (List.mem_cons_of_mem c hv))

/-- Multiplicity conservation for `checkStrip`. -/
@[simp, grind =]
theorem sum_mult_checkStrip (σ : ℝ) (R : List RootCluster) :
    ((checkStrip σ R).map RootCluster.mult).sum = (R.map RootCluster.mult).sum := by
  rw [checkStrip_def, sum_mult_foldl_mergeIntoStrip, List.map_nil, List.sum_nil, zero_add]

/-- Positive-multiplicity preservation for `checkStrip`. -/
theorem mult_pos_of_mem_checkStrip {σ : ℝ} {R : List RootCluster}
    (hR : ∀ c ∈ R, 0 < c.mult) :
    ∀ w ∈ checkStrip σ R, 0 < w.mult :=
  mult_pos_foldl_mergeIntoStrip (by simp) hR

private lemma div_two_lt_self {n : ℕ} (hn : 1 < n) : (n + 1) / 2 < n := by
  rw [Nat.div_lt_iff_lt_mul (by decide)]; linarith

private lemma div_two_sub_one_lt {n : ℕ} (hn : 1 < n) : (n + 1) / 2 - 1 < n :=
  (Nat.sub_le ((n + 1) / 2) 1).trans_lt (div_two_lt_self hn)

private lemma length_take_mid_lt {α : Type*} {L : List α} (h : 1 < L.length) :
    (L.take ((L.length + 1) / 2)).length < L.length := by
  rw [List.length_take]
  exact min_lt_of_left_lt (div_two_lt_self h)

private lemma length_drop_mid_lt {α : Type*} {L : List α} (h : 1 < L.length) :
    (L.drop ((L.length + 1) / 2)).length < L.length := by
  rw [List.length_drop]
  have hpos : 0 < (L.length + 1) / 2 := Nat.div_pos (by linarith) (by decide)
  exact Nat.sub_lt (Nat.zero_lt_of_lt h) hpos

/-- Recursive core of the divide-and-conquer root clustering algorithm on a list sorted by real
part: splits `L` at `mid = (L.length + 1) / 2` around vertical line $x = \mathrm{Re}(L[\mathrm{mid}
- 1])$, recursively clusters both halves, selects strip clusters within horizontal distance $\sigma$
of $x_{\mathrm{mid}}$, sorts the combined strip by imaginary part, runs `checkStrip`, and
concatenates `outL ++ T ++ outR`. -/
noncomputable def clusterSortedDC (σ : ℝ) (L : List RootCluster) : List RootCluster :=
  if h : L.length ≤ 1 then
    L
  else
    have := Classical.propDecidable
    let mid : ℕ := (L.length + 1) / 2
    have hgt : 1 < L.length := Nat.lt_of_not_ge h
    have hmid_lt_len : mid < L.length :=
      (Nat.div_lt_iff_lt_mul (Nat.zero_lt_two)).mpr (by linarith)
    let xMid : ℝ := (L[mid - 1]'((Nat.sub_le mid 1).trans_lt hmid_lt_len)).center.re
    have _htake : (L.take mid).length < L.length :=
      (List.length_take).trans_lt (min_lt_of_left_lt hmid_lt_len)
    have _hdrop : (L.drop mid).length < L.length :=
      (List.length_drop).trans_lt
        (Nat.sub_lt (Nat.zero_lt_of_lt hgt) (Nat.div_pos (by linarith) Nat.zero_lt_two))
    let sL := clusterSortedDC σ (L.take mid)
    let sR := clusterSortedDC σ (L.drop mid)
    let inStrip : RootCluster → Bool := fun c ↦ decide (|c.center.re - xMid| ≤ σ)
    let pL := sL.partition inStrip
    let pR := sR.partition inStrip
    let T := checkStrip σ (sortClustersByIm (pL.1 ++ pR.1))
    pL.2 ++ T ++ pR.2
termination_by L.length

/-- Base case of `clusterSortedDC` on lists of length at most $1$. -/
theorem clusterSortedDC_of_length_le_one (σ : ℝ) {L : List RootCluster} (h : L.length ≤ 1) :
    clusterSortedDC σ L = L := by
  rw [clusterSortedDC, dite_eq_left h]

@[simp, grind =]
theorem clusterSortedDC_nil (σ : ℝ) : clusterSortedDC σ [] = [] :=
  clusterSortedDC_of_length_le_one σ (by simp)

@[simp, grind =]
theorem clusterSortedDC_singleton (σ : ℝ) (c : RootCluster) : clusterSortedDC σ [c] = [c] :=
  clusterSortedDC_of_length_le_one σ (by simp)

/-- Unfolding equation for `clusterSortedDC` when `1 < L.length`. -/
theorem clusterSortedDC_of_one_lt_length (σ : ℝ) {L : List RootCluster} (h : 1 < L.length) :
    clusterSortedDC σ L =
      (have := Classical.propDecidable
       let mid : ℕ := (L.length + 1) / 2
       let xMid : ℝ :=
         (L[mid - 1]'((Nat.sub_le mid 1).trans_lt
           ((Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr (by linarith)))).center.re
       let sL := clusterSortedDC σ (L.take mid)
       let sR := clusterSortedDC σ (L.drop mid)
       let inStrip : RootCluster → Bool := fun c ↦ decide (|c.center.re - xMid| ≤ σ)
       let pL := sL.partition inStrip
       let pR := sR.partition inStrip
       pL.2 ++ checkStrip σ (sortClustersByIm (pL.1 ++ pR.1)) ++ pR.2) := by
  conv_lhs => rw [clusterSortedDC]
  rw [dite_eq_right (not_le_of_gt h)]

/-- Deterministic divide-and-conquer complex root clustering algorithm (`ClusterRoots`), sorting the
input clusters by real part and invoking `clusterSortedDC`. -/
noncomputable def clusterRootsDC (σ : ℝ) (L : List RootCluster) : List RootCluster :=
  clusterSortedDC σ (sortClustersByRe L)

/-- Definitional characterization of `clusterRootsDC`. -/
theorem clusterRootsDC_def (σ : ℝ) (L : List RootCluster) :
    clusterRootsDC σ L = clusterSortedDC σ (sortClustersByRe L) :=
  rfl

@[simp, grind =]
theorem clusterRootsDC_nil (σ : ℝ) : clusterRootsDC σ [] = [] := by
  simp [clusterRootsDC_def, sortClustersByRe_def]

@[simp, grind =]
theorem clusterRootsDC_singleton (σ : ℝ) (c : RootCluster) : clusterRootsDC σ [c] = [c] := by
  simp [clusterRootsDC_def, sortClustersByRe_def]

private lemma sum_mult_partition (p : RootCluster → Bool) (L : List RootCluster) :
    (((L.partition p).1).map RootCluster.mult).sum +
      (((L.partition p).2).map RootCluster.mult).sum =
      (L.map RootCluster.mult).sum := by
  rw [List.partition_eq_filter_filter]
  dsimp only
  have hfn : (not ∘ p) = fun x ↦ !p x := rfl
  rw [hfn]
  have hperm := (List.filter_append_perm p L).map RootCluster.mult
  rw [← hperm.sum_eq, List.map_append, List.sum_append]

private lemma sum_mult_of_perm {L₁ L₂ : List RootCluster} (h : List.Perm L₁ L₂) :
    (L₁.map RootCluster.mult).sum = (L₂.map RootCluster.mult).sum :=
  (h.map RootCluster.mult).sum_eq

/-- Multiplicity conservation for `clusterSortedDC`. -/
theorem sum_mult_clusterSortedDC (σ : ℝ) (L : List RootCluster) :
    ((clusterSortedDC σ L).map RootCluster.mult).sum = (L.map RootCluster.mult).sum := by
  suffices hmain : ∀ n (M : List RootCluster), M.length = n →
      ((clusterSortedDC σ M).map RootCluster.mult).sum = (M.map RootCluster.mult).sum from
    hmain L.length L rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM
    subst hM
    by_cases hle : M.length ≤ 1
    · rw [clusterSortedDC_of_length_le_one σ hle]
    · have hgt : 1 < M.length := Nat.lt_of_not_ge hle
      rw [clusterSortedDC_of_one_lt_length σ hgt]
      dsimp only
      set mid : ℕ := (M.length + 1) / 2
      have ihL := ih _ (length_take_mid_lt hgt) (M.take mid) rfl
      have ihR := ih _ (length_drop_mid_lt hgt) (M.drop mid) rfl
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
        sum_mult_checkStrip, sum_mult_of_perm (perm_sortClustersByIm _),
        List.map_append, List.sum_append]
      have hpL := sum_mult_partition
        (have := Classical.propDecidable
         fun c ↦ decide (|c.center.re - (M[mid - 1]'(div_two_sub_one_lt hgt)).center.re| ≤ σ))
        (clusterSortedDC σ (M.take mid))
      have hpR := sum_mult_partition
        (have := Classical.propDecidable
         fun c ↦ decide (|c.center.re - (M[mid - 1]'(div_two_sub_one_lt hgt)).center.re| ≤ σ))
        (clusterSortedDC σ (M.drop mid))
      have hsplit : ((M.take mid).map RootCluster.mult).sum +
          ((M.drop mid).map RootCluster.mult).sum = (M.map RootCluster.mult).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      linarith

/-- Total root multiplicity is conserved by `clusterRootsDC`. -/
theorem sum_mult_clusterRootsDC (σ : ℝ) (L : List RootCluster) :
    ((clusterRootsDC σ L).map RootCluster.mult).sum = (L.map RootCluster.mult).sum := by
  rw [clusterRootsDC_def, sum_mult_clusterSortedDC, sum_mult_of_perm (perm_sortClustersByRe L)]

/-- Positive multiplicities are preserved by `clusterSortedDC`. -/
theorem mult_pos_of_mem_clusterSortedDC {σ : ℝ} {L : List RootCluster}
    (hpos : ∀ c ∈ L, 0 < c.mult) :
    ∀ c ∈ clusterSortedDC σ L, 0 < c.mult := by
  suffices hmain : ∀ n (M : List RootCluster), M.length = n → (∀ c ∈ M, 0 < c.mult) →
      ∀ c ∈ clusterSortedDC σ M, 0 < c.mult from
    hmain L.length L rfl hpos
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM hMpos
    subst hM
    by_cases hle : M.length ≤ 1
    · rw [clusterSortedDC_of_length_le_one σ hle]
      exact hMpos
    · have hgt : 1 < M.length := Nat.lt_of_not_ge hle
      rw [clusterSortedDC_of_one_lt_length σ hgt]
      dsimp only
      set mid : ℕ := (M.length + 1) / 2
      have ihL := ih _ (length_take_mid_lt hgt) (M.take mid) rfl
        (fun c hc ↦ hMpos c (List.mem_of_mem_take hc))
      have ihR := ih _ (length_drop_mid_lt hgt) (M.drop mid) rfl
        (fun c hc ↦ hMpos c (List.mem_of_mem_drop hc))
      intro c hc
      rw [List.mem_append, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · rw [List.partition_eq_filter_filter] at hc
        exact ihL c (List.mem_of_mem_filter hc)
      · refine mult_pos_of_mem_checkStrip (fun u hu ↦ ?_) c hc
        rw [(perm_sortClustersByIm _).mem_iff, List.mem_append,
          List.partition_eq_filter_filter, List.partition_eq_filter_filter] at hu
        rcases hu with hu | hu
        · exact ihL u (List.mem_of_mem_filter hu)
        · exact ihR u (List.mem_of_mem_filter hu)
      · rw [List.partition_eq_filter_filter] at hc
        exact ihR c (List.mem_of_mem_filter hc)

/-- Positive multiplicities are preserved by `clusterRootsDC`: if every input cluster has positive
multiplicity, every output cluster also has positive multiplicity. -/
theorem mult_pos_of_mem_clusterRootsDC {σ : ℝ} {L : List RootCluster}
    (hpos : ∀ c ∈ L, 0 < c.mult) :
    ∀ c ∈ clusterRootsDC σ L, 0 < c.mult := by
  rw [clusterRootsDC_def]
  exact mult_pos_of_mem_clusterSortedDC fun c hc ↦
    hpos c ((perm_sortClustersByRe L).mem_iff.mp hc)

/-! ### Concrete Benchmarks & Divide-and-Conquer Complexity Recurrence -/

/-- Helper characterizing real-center `RootCluster` norms as real absolute values. -/
private lemma norm_real_center_sub (a b : ℝ) : ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Helper simplifying `mergeClusters` on real centers. -/
private lemma mergeClusters_ofReal (a b : ℝ) (ma mb : ℕ) :
    mergeClusters ⟨(a : ℂ), ma⟩ ⟨(b : ℂ), mb⟩ =
      ⟨((((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ) : ℝ) : ℂ), ma + mb⟩ := by
  ext <;> simp [mergeClusters]

private lemma partition_singleton_true {α : Type*} {p : α → Bool} {x : α} (hx : p x = true) :
    [x].partition p = ([x], []) := by simp [List.partition_eq_filter_filter, hx]

private lemma partition_singleton_false {α : Type*} {p : α → Bool} {x : α} (hx : p x = false) :
    [x].partition p = ([], [x]) := by simp [List.partition_eq_filter_filter, hx]

private lemma partition_pair_false_true {α : Type*} {p : α → Bool} {x y : α}
    (hx : p x = false) (hy : p y = true) : [x, y].partition p = ([y], [x]) := by
  simp [List.partition_eq_filter_filter, hx, hy]

private lemma partition_pair_true_false {α : Type*} {p : α → Bool} {x y : α}
    (hx : p x = true) (hy : p y = false) : [x, y].partition p = ([x], [y]) := by
  simp [List.partition_eq_filter_filter, hx, hy]

private lemma checkStrip_pair_real_le {σ a b : ℝ} {ma mb : ℕ} (h : |a - b| ≤ σ) :
    checkStrip σ (sortClustersByIm [⟨(a : ℂ), ma⟩, ⟨(b : ℂ), mb⟩]) =
      [⟨((((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ) : ℝ) : ℂ), ma + mb⟩] := by
  rw [sortClustersByIm_of_im_eq_zero (by simp), checkStrip_def, List.foldl_cons, List.foldl_cons,
    List.foldl_nil, mergeIntoStrip_nil,
    mergeIntoStrip_cons_of_le [] (by simpa [norm_real_center_sub] using h), mergeClusters_ofReal]

/-- Helper for evaluating `clusterSortedDC` on a $2$-element real list. -/
private lemma clusterSortedDC_pair_real {σ a b : ℝ} {ma mb : ℕ} (hdist : |a - b| ≤ σ) :
    clusterSortedDC σ [⟨(a : ℂ), ma⟩, ⟨(b : ℂ), mb⟩] =
      [⟨((((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ) : ℝ) : ℂ), ma + mb⟩] := by
  have hσ : 0 ≤ σ := (abs_nonneg _).trans hdist
  rw [clusterSortedDC_of_one_lt_length σ (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1) / 2 = 1 by rfl, Nat.sub_self, List.getElem_cons_zero,
    Complex.ofReal_re, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    clusterSortedDC_singleton]
  have hp1 := partition_singleton_true
    (p := have := Classical.propDecidable; fun c : RootCluster ↦ decide (|c.center.re - a| ≤ σ))
    (x := ⟨(a : ℂ), ma⟩) (by simp [hσ])
  have hp2 := partition_singleton_true
    (p := have := Classical.propDecidable; fun c : RootCluster ↦ decide (|c.center.re - a| ≤ σ))
    (x := ⟨(b : ℂ), mb⟩) (by simp [abs_sub_comm, hdist])
  rw [hp1, hp2]; dsimp only [List.nil_append, List.cons_append, List.append_nil]
  rw [checkStrip_pair_real_le hdist, List.append_nil]

/-- Helper evaluating `clusterSortedDC` on a $2$-element real list separated by $> \sigma$. -/
private lemma clusterSortedDC_pair_real_sep {σ a b : ℝ} {ma mb : ℕ} (hdist : σ < |a - b|) :
    clusterSortedDC σ [⟨(a : ℂ), ma⟩, ⟨(b : ℂ), mb⟩] = [⟨(a : ℂ), ma⟩, ⟨(b : ℂ), mb⟩] := by
  rw [clusterSortedDC_of_one_lt_length σ (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1) / 2 = 1 by rfl, Nat.sub_self, List.getElem_cons_zero,
    Complex.ofReal_re, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    clusterSortedDC_singleton]
  have hp2 := partition_singleton_false
    (p := have := Classical.propDecidable; fun c : RootCluster ↦ decide (|c.center.re - a| ≤ σ))
    (x := ⟨(b : ℂ), mb⟩) (by simp [abs_sub_comm, not_le_of_gt hdist])
  rw [hp2]
  by_cases hσ : 0 ≤ σ
  · have hp1 := partition_singleton_true
      (p := have := Classical.propDecidable; fun c : RootCluster ↦ decide (|c.center.re - a| ≤ σ))
      (x := ⟨(a : ℂ), ma⟩) (by simp [hσ])
    rw [hp1]; dsimp only [List.nil_append, List.cons_append, List.append_nil]
    rw [sortClustersByIm_of_im_eq_zero (by simp), checkStrip_def, List.foldl_cons, List.foldl_nil,
      mergeIntoStrip_nil]; rfl
  · have hp1 := partition_singleton_false
      (p := have := Classical.propDecidable; fun c : RootCluster ↦ decide (|c.center.re - a| ≤ σ))
      (x := ⟨(a : ℂ), ma⟩) (by simp [not_le.mp hσ])
    rw [hp1]; dsimp only [List.nil_append, List.cons_append]
    rw [sortClustersByIm_eq_self List.Pairwise.nil, checkStrip_nil]; rfl

/-- Helper evaluating `clusterSortedDC` on a $3$-element real list $[a, b, c]$ when all three merge
into a single cluster. -/
private lemma clusterSortedDC_triple_real_all {σ a b c : ℝ} {ma mb mc : ℕ}
    (hab : |a - b| ≤ σ)
    (hm_strip : |((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ) - b| ≤ σ)
    (hc_strip : |c - b| ≤ σ)
    (hmc : |((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ) - c| ≤ σ) :
    clusterSortedDC σ [⟨(a : ℂ), ma⟩, ⟨(b : ℂ), mb⟩, ⟨(c : ℂ), mc⟩] =
      [mergeClusters
        ⟨((((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ) : ℝ) : ℂ), ma + mb⟩
        ⟨(c : ℂ), mc⟩] := by
  rw [clusterSortedDC_of_one_lt_length σ (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1 + 1) / 2 = 2 by rfl, show 2 - 1 = 1 by rfl, List.getElem_cons_succ,
    List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, clusterSortedDC_singleton, clusterSortedDC_pair_real hab]
  set mVal : ℝ := ((ma : ℝ) * a + (mb : ℝ) * b) / ((ma + mb : ℕ) : ℝ)
  have hp1 := partition_singleton_true
    (p := have := Classical.propDecidable; fun u : RootCluster ↦ decide (|u.center.re - b| ≤ σ))
    (x := ⟨(mVal : ℂ), ma + mb⟩) (by simpa only [Complex.ofReal_re] using decide_eq_true hm_strip)
  have hp2 := partition_singleton_true
    (p := have := Classical.propDecidable; fun u : RootCluster ↦ decide (|u.center.re - b| ≤ σ))
    (x := ⟨(c : ℂ), mc⟩) (by simp [hc_strip])
  rw [hp1, hp2]; dsimp only [List.nil_append, List.cons_append, List.append_nil]
  rw [checkStrip_pair_real_le hmc, mergeClusters_ofReal]; rfl

/-- Helper evaluating `clusterSortedDC` on a $3$-element real list $[a, b, c]$ when $|a - b| >
\sigma$ excludes $a$ from the strip around $b$ and $|c - b| \le \sigma$. -/
private lemma clusterSortedDC_triple_real_right {σ a b c : ℝ} {ma mb mc : ℕ}
    (hab : σ < |a - b|) (hc_strip : |c - b| ≤ σ) :
    clusterSortedDC σ [⟨(a : ℂ), ma⟩, ⟨(b : ℂ), mb⟩, ⟨(c : ℂ), mc⟩] =
      [⟨(a : ℂ), ma⟩,
       ⟨((((mb : ℝ) * b + (mc : ℝ) * c) / ((mb + mc : ℕ) : ℝ) : ℝ) : ℂ), mb + mc⟩] := by
  have hσ : 0 ≤ σ := (abs_nonneg _).trans hc_strip
  have hbc : |b - c| ≤ σ := by rwa [abs_sub_comm]
  rw [clusterSortedDC_of_one_lt_length σ (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1 + 1) / 2 = 2 by rfl, show 2 - 1 = 1 by rfl, List.getElem_cons_succ,
    List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, clusterSortedDC_singleton,
    clusterSortedDC_pair_real_sep hab]
  have hp1 := partition_pair_false_true
    (p := have := Classical.propDecidable; fun u : RootCluster ↦ decide (|u.center.re - b| ≤ σ))
    (x := ⟨(a : ℂ), ma⟩) (y := ⟨(b : ℂ), mb⟩) (by simp [not_le_of_gt hab]) (by simp [hσ])
  have hp2 := partition_singleton_true
    (p := have := Classical.propDecidable; fun u : RootCluster ↦ decide (|u.center.re - b| ≤ σ))
    (x := ⟨(c : ℂ), mc⟩) (by simp [hc_strip])
  rw [hp1, hp2]; dsimp only [List.cons_append, List.nil_append, List.append_nil]
  rw [checkStrip_pair_real_le hbc]; rfl

/-- Suboptimality benchmark from the divide-and-conquer clustering discussion: for tolerance
$\sigma = 1/2$ and input $[(1, 1), (3/2, 1), (2, 1)]$, `clusterRootsDC` merges $(1, 1)$ and
$(3/2, 1)$ into $(5/4, 2)$ in the left subcall and then leaves $(2, 1)$ unmerged because
$|5/4 - 2| = 3/4 > 1/2$, returning $[(5/4, 2), (2, 1)]$ rather than $(3/2, 3)$. -/
theorem clusterRootsDC_three_point_benchmark :
    clusterRootsDC (1 / 2 : ℝ) [⟨1, 1⟩, ⟨3 / 2, 1⟩, ⟨2, 1⟩] = [⟨5 / 4, 2⟩, ⟨2, 1⟩] := by
  have hinput : ([⟨1, 1⟩, ⟨3 / 2, 1⟩, ⟨2, 1⟩] : List RootCluster) =
      [⟨((1 : ℝ) : ℂ), 1⟩, ⟨((3 / 2 : ℝ) : ℂ), 1⟩, ⟨((2 : ℝ) : ℂ), 1⟩] := by norm_num
  rw [hinput, clusterRootsDC_def, sortClustersByRe_eq_self (by norm_num [clusterReImLE]),
    clusterSortedDC_of_one_lt_length (1 / 2 : ℝ) (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1 + 1) / 2 = 2 by rfl, show 2 - 1 = 1 by rfl, List.getElem_cons_succ,
    List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, clusterSortedDC_singleton]
  rw [clusterSortedDC_pair_real (by norm_num),
    show (((1 : ℕ) : ℝ) * 1 + ((1 : ℕ) : ℝ) * (3 / 2)) / ((1 + 1 : ℕ) : ℝ) = 5 / 4 by norm_num]
  have hp1 := partition_singleton_true
    (p := have := Classical.propDecidable
          fun u : RootCluster ↦ decide (|u.center.re - 3 / 2| ≤ 1 / 2))
    (x := ⟨((5 / 4 : ℝ) : ℂ), 2⟩) (by norm_num)
  have hp2 := partition_singleton_true
    (p := have := Classical.propDecidable
          fun u : RootCluster ↦ decide (|u.center.re - 3 / 2| ≤ 1 / 2))
    (x := ⟨((2 : ℝ) : ℂ), 1⟩) (by norm_num)
  rw [hp1, hp2]; dsimp only [List.nil_append, List.cons_append, List.append_nil]
  rw [sortClustersByIm_of_im_eq_zero (by simp), checkStrip_def, List.foldl_cons, List.foldl_cons,
    List.foldl_nil, mergeIntoStrip_nil,
    mergeIntoStrip_cons_of_gt [] (by norm_num [norm_real_center_sub]), mergeIntoStrip_nil]; norm_num

/-- Five-point real chain clustering benchmark: for any $\sigma > 0$, the five points
$\{-0.02\sigma, 0, 0.02\sigma, 0.49\sigma, 1.48\sigma\}$ of multiplicity $1$ are merged by
`clusterRootsDC` into the single multiplicity-$5$ cluster $(0.394\sigma, 5)$, demonstrating that a
point at distance $1.48\sigma > \sigma$ from $0$ can be absorbed via iterative centroid shifts. -/
theorem clusterRootsDC_five_point_real {σ : ℝ} (hσ : 0 < σ) :
    clusterRootsDC σ
      [⟨((-1 / 50 * σ : ℝ) : ℂ), 1⟩, ⟨0, 1⟩, ⟨((1 / 50 * σ : ℝ) : ℂ), 1⟩,
       ⟨((49 / 100 * σ : ℝ) : ℂ), 1⟩, ⟨((37 / 25 * σ : ℝ) : ℂ), 1⟩] =
      [⟨((197 / 500 * σ : ℝ) : ℂ), 5⟩] := by
  have h0 : (⟨0, 1⟩ : RootCluster) = ⟨((0 : ℝ) : ℂ), 1⟩ := by simp
  rw [h0, clusterRootsDC_def, sortClustersByRe_eq_self]
  · have hLeft : clusterSortedDC σ
        [⟨((-1 / 50 * σ : ℝ) : ℂ), 1⟩, ⟨((0 : ℝ) : ℂ), 1⟩, ⟨((1 / 50 * σ : ℝ) : ℂ), 1⟩] =
        [⟨((0 : ℝ) : ℂ), 3⟩] := by
      have hm_s : |(((1 : ℕ) : ℝ) * (-1 / 50 * σ) + ((1 : ℕ) : ℝ) * 0) /
          ((1 + 1 : ℕ) : ℝ) - 0| ≤ σ := by
        rw [show (((1 : ℕ) : ℝ) * (-1 / 50 * σ) + ((1 : ℕ) : ℝ) * 0) /
            ((1 + 1 : ℕ) : ℝ) - 0 = -(1 / 100 * σ) by push_cast; ring,
          abs_neg, abs_of_pos (by linarith)]; linarith
      have hmc_s : |(((1 : ℕ) : ℝ) * (-1 / 50 * σ) + ((1 : ℕ) : ℝ) * 0) /
          ((1 + 1 : ℕ) : ℝ) - 1 / 50 * σ| ≤ σ := by
        rw [show (((1 : ℕ) : ℝ) * (-1 / 50 * σ) + ((1 : ℕ) : ℝ) * 0) /
            ((1 + 1 : ℕ) : ℝ) - 1 / 50 * σ = -(3 / 100 * σ) by push_cast; ring,
          abs_neg, abs_of_pos (by linarith)]; linarith
      rw [clusterSortedDC_triple_real_all (by rw [sub_zero, abs_of_neg (by linarith)]; linarith)
        hm_s (by rw [sub_zero, abs_of_pos (by linarith)]; linarith) hmc_s, mergeClusters_ofReal]
      congr 2; push_cast; ring
    have hRight : clusterSortedDC σ
        [⟨((49 / 100 * σ : ℝ) : ℂ), 1⟩, ⟨((37 / 25 * σ : ℝ) : ℂ), 1⟩] =
        [⟨((197 / 200 * σ : ℝ) : ℂ), 2⟩] := by
      rw [clusterSortedDC_pair_real (by
        rw [show 49 / 100 * σ - 37 / 25 * σ = -(99 / 100 * σ) by ring,
          abs_neg, abs_of_pos (by linarith)]; linarith)]
      congr 2; push_cast; ring
    rw [clusterSortedDC_of_one_lt_length σ (by simp)]
    dsimp only [List.length_cons, List.length_nil]
    simp only [show (1 + 1 + 1 + 1 + 1 + 1) / 2 = 3 by rfl, show 3 - 1 = 2 by rfl,
      List.getElem_cons_succ, List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero, hLeft, hRight]
    have hp1 := partition_singleton_true
      (p := have := Classical.propDecidable
            fun u : RootCluster ↦ decide (|u.center.re - 1 / 50 * σ| ≤ σ))
      (x := ⟨((0 : ℝ) : ℂ), 3⟩)
      (by simp only [Complex.ofReal_re, zero_sub, abs_neg, decide_eq_true_eq]
          rw [abs_of_pos (by linarith)]; linarith)
    have hp2 := partition_singleton_true
      (p := have := Classical.propDecidable
            fun u : RootCluster ↦ decide (|u.center.re - 1 / 50 * σ| ≤ σ))
      (x := ⟨((197 / 200 * σ : ℝ) : ℂ), 2⟩)
      (by simp only [Complex.ofReal_re, decide_eq_true_eq]
          rw [show 197 / 200 * σ - 1 / 50 * σ = 193 / 200 * σ by ring,
            abs_of_pos (by linarith)]; linarith)
    rw [hp1, hp2]; dsimp only [List.nil_append, List.cons_append, List.append_nil]
    rw [checkStrip_pair_real_le (by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith),
      List.append_nil]
    congr 2; push_cast; ring
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        clusterReImLE, Complex.ofReal_re]
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact ⟨Or.inl (by linarith), Or.inl (by linarith)⟩
    · exact Or.inl (by linarith)

/-- Exact clustering trace on the $7$-root input $R_P$ from the numerical example at $\sigma = 1/2$:
$[(1, 1), (1.7, 1), (1.75, 1), (1.85, 1), (1.9, 1), (2.6, 1), (2.8, 1)] \mapsto
[(1, 1), (9/5, 4), (27/10, 2)]$, where $9/5 = (1.7 + 1.75 + 1.85 + 1.9)/4$. -/
theorem clusterRootsDC_section7_P :
    clusterRootsDC (1 / 2 : ℝ)
      [⟨1, 1⟩, ⟨17 / 10, 1⟩, ⟨7 / 4, 1⟩, ⟨37 / 20, 1⟩, ⟨19 / 10, 1⟩, ⟨13 / 5, 1⟩, ⟨14 / 5, 1⟩] =
      [⟨1, 1⟩, ⟨9 / 5, 4⟩, ⟨27 / 10, 2⟩] := by
  have hinput :
      ([⟨1, 1⟩, ⟨17 / 10, 1⟩, ⟨7 / 4, 1⟩, ⟨37 / 20, 1⟩, ⟨19 / 10, 1⟩, ⟨13 / 5, 1⟩, ⟨14 / 5, 1⟩] :
        List RootCluster) =
      [⟨((1 : ℝ) : ℂ), 1⟩, ⟨((17 / 10 : ℝ) : ℂ), 1⟩, ⟨((7 / 4 : ℝ) : ℂ), 1⟩,
       ⟨((37 / 20 : ℝ) : ℂ), 1⟩, ⟨((19 / 10 : ℝ) : ℂ), 1⟩, ⟨((13 / 5 : ℝ) : ℂ), 1⟩,
       ⟨((14 / 5 : ℝ) : ℂ), 1⟩] := by norm_num
  rw [hinput, clusterRootsDC_def, sortClustersByRe_eq_self (by norm_num [clusterReImLE])]
  have hL4 : clusterSortedDC (1 / 2 : ℝ)
      [⟨((1 : ℝ) : ℂ), 1⟩, ⟨((17 / 10 : ℝ) : ℂ), 1⟩, ⟨((7 / 4 : ℝ) : ℂ), 1⟩,
       ⟨((37 / 20 : ℝ) : ℂ), 1⟩] =
      [⟨((1 : ℝ) : ℂ), 1⟩, ⟨((53 / 30 : ℝ) : ℂ), 3⟩] := by
    rw [clusterSortedDC_of_one_lt_length (1 / 2 : ℝ) (by simp)]
    dsimp only [List.length_cons, List.length_nil]
    simp only [show (1 + 1 + 1 + 1 + 1) / 2 = 2 by rfl, show 2 - 1 = 1 by rfl,
      List.getElem_cons_succ, List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons,
      List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [clusterSortedDC_pair_real_sep (by norm_num), clusterSortedDC_pair_real (by norm_num),
      show (((1 : ℕ) : ℝ) * (7 / 4) + ((1 : ℕ) : ℝ) * (37 / 20)) / ((1 + 1 : ℕ) : ℝ) = 9 / 5 by
        norm_num]
    have hp1 := partition_pair_false_true
      (p := have := Classical.propDecidable
            fun u : RootCluster ↦ decide (|u.center.re - 17 / 10| ≤ 1 / 2))
      (x := ⟨((1 : ℝ) : ℂ), 1⟩) (y := ⟨((17 / 10 : ℝ) : ℂ), 1⟩) (by norm_num) (by norm_num)
    have hp2 := partition_singleton_true
      (p := have := Classical.propDecidable
            fun u : RootCluster ↦ decide (|u.center.re - 17 / 10| ≤ 1 / 2))
      (x := ⟨((9 / 5 : ℝ) : ℂ), 2⟩) (by norm_num)
    rw [hp1, hp2]; dsimp only [List.cons_append, List.nil_append, List.append_nil]
    rw [checkStrip_pair_real_le (by norm_num)]; norm_num
  have hR3 : clusterSortedDC (1 / 2 : ℝ)
      [⟨((19 / 10 : ℝ) : ℂ), 1⟩, ⟨((13 / 5 : ℝ) : ℂ), 1⟩, ⟨((14 / 5 : ℝ) : ℂ), 1⟩] =
      [⟨((19 / 10 : ℝ) : ℂ), 1⟩, ⟨((27 / 10 : ℝ) : ℂ), 2⟩] := by
    rw [clusterSortedDC_triple_real_right (by norm_num) (by norm_num)]; norm_num
  rw [clusterSortedDC_of_one_lt_length (1 / 2 : ℝ) (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) / 2 = 4 by rfl, show 4 - 1 = 3 by rfl,
    List.getElem_cons_succ, List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, hL4, hR3]
  have hp1 := partition_pair_false_true
    (p := have := Classical.propDecidable
          fun u : RootCluster ↦ decide (|u.center.re - 37 / 20| ≤ 1 / 2))
    (x := ⟨((1 : ℝ) : ℂ), 1⟩) (y := ⟨((53 / 30 : ℝ) : ℂ), 3⟩) (by norm_num) (by norm_num)
  have hp2 := partition_pair_true_false
    (p := have := Classical.propDecidable
          fun u : RootCluster ↦ decide (|u.center.re - 37 / 20| ≤ 1 / 2))
    (x := ⟨((19 / 10 : ℝ) : ℂ), 1⟩) (y := ⟨((27 / 10 : ℝ) : ℂ), 2⟩) (by norm_num) (by norm_num)
  rw [hp1, hp2]; dsimp only [List.cons_append, List.nil_append]
  rw [checkStrip_pair_real_le (by norm_num)]; norm_num

/-- Exact clustering trace on the $6$-root input $R_Q$ from the numerical example at $\sigma = 1/2$:
$[(1.31, 1), (1.33, 1), (1.45, 1), (1.50, 1), (2.8, 1), (3, 1)] \mapsto
[(559/400, 4), (29/10, 2)]$, where $559/400 = (1.31 + 1.33 + 1.45 + 1.50)/4$. -/
theorem clusterRootsDC_section7_Q :
    clusterRootsDC (1 / 2 : ℝ)
      [⟨131 / 100, 1⟩, ⟨133 / 100, 1⟩, ⟨29 / 20, 1⟩, ⟨3 / 2, 1⟩, ⟨14 / 5, 1⟩, ⟨3, 1⟩] =
      [⟨559 / 400, 4⟩, ⟨29 / 10, 2⟩] := by
  have hinput :
      ([⟨131 / 100, 1⟩, ⟨133 / 100, 1⟩, ⟨29 / 20, 1⟩, ⟨3 / 2, 1⟩, ⟨14 / 5, 1⟩, ⟨3, 1⟩] :
        List RootCluster) =
      [⟨((131 / 100 : ℝ) : ℂ), 1⟩, ⟨((133 / 100 : ℝ) : ℂ), 1⟩, ⟨((29 / 20 : ℝ) : ℂ), 1⟩,
       ⟨((3 / 2 : ℝ) : ℂ), 1⟩, ⟨((14 / 5 : ℝ) : ℂ), 1⟩, ⟨((3 : ℝ) : ℂ), 1⟩] := by norm_num
  rw [hinput, clusterRootsDC_def, sortClustersByRe_eq_self (by norm_num [clusterReImLE])]
  have hL3 : clusterSortedDC (1 / 2 : ℝ)
      [⟨((131 / 100 : ℝ) : ℂ), 1⟩, ⟨((133 / 100 : ℝ) : ℂ), 1⟩, ⟨((29 / 20 : ℝ) : ℂ), 1⟩] =
      [⟨((409 / 300 : ℝ) : ℂ), 3⟩] := by
    rw [clusterSortedDC_triple_real_all (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mergeClusters_ofReal]; norm_num
  have hR3 : clusterSortedDC (1 / 2 : ℝ)
      [⟨((3 / 2 : ℝ) : ℂ), 1⟩, ⟨((14 / 5 : ℝ) : ℂ), 1⟩, ⟨((3 : ℝ) : ℂ), 1⟩] =
      [⟨((3 / 2 : ℝ) : ℂ), 1⟩, ⟨((29 / 10 : ℝ) : ℂ), 2⟩] := by
    rw [clusterSortedDC_triple_real_right (by norm_num) (by norm_num)]; norm_num
  rw [clusterSortedDC_of_one_lt_length (1 / 2 : ℝ) (by simp)]
  dsimp only [List.length_cons, List.length_nil]
  simp only [show (1 + 1 + 1 + 1 + 1 + 1 + 1) / 2 = 3 by rfl, show 3 - 1 = 2 by rfl,
    List.getElem_cons_succ, List.getElem_cons_zero, Complex.ofReal_re, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, hL3, hR3]
  have hp1 := partition_singleton_true
    (p := have := Classical.propDecidable
          fun u : RootCluster ↦ decide (|u.center.re - 29 / 20| ≤ 1 / 2))
    (x := ⟨((409 / 300 : ℝ) : ℂ), 3⟩) (by norm_num)
  have hp2 := partition_pair_true_false
    (p := have := Classical.propDecidable
          fun u : RootCluster ↦ decide (|u.center.re - 29 / 20| ≤ 1 / 2))
    (x := ⟨((3 / 2 : ℝ) : ℂ), 1⟩) (y := ⟨((29 / 10 : ℝ) : ℂ), 2⟩) (by norm_num) (by norm_num)
  rw [hp1, hp2]; dsimp only [List.nil_append, List.cons_append]
  rw [checkStrip_pair_real_le (by norm_num)]; norm_num

/-- Tight inductive bound for the divide-and-conquer root clustering recurrence: if $0 \le c$,
$T(0) \le 0$, $T(1) \le c$, and
$T(n) \le T(\lceil n / 2 \rceil) + T(\lfloor n / 2 \rfloor) + c n$ for all $n \ge 2$, then
$T(0) \le 0$ and $T(n) \le c (2n - 1) (\lceil \log_2 n \rceil + 1)$ for all $n \ge 1$. -/
private lemma divide_and_conquer_recurrence_tight (T : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hT0 : T 0 ≤ 0) (hT1 : T 1 ≤ c)
    (hrec : ∀ n ≥ 2, T n ≤ T ((n + 1) / 2) + T (n / 2) + c * (n : ℝ)) (n : ℕ) :
    T n ≤ if n = 0 then 0 else c * (2 * (n : ℝ) - 1) * (Nat.clog 2 n + 1 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simpa using hT0
    · simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero,
        zero_add, mul_one]; linarith
    · set m := m' + 2
      have hge2 : 2 ≤ m := Nat.le_add_left 2 m'
      have hl1 : (m + 1) / 2 ≠ 0 := (Nat.div_pos (by linarith) (by decide)).ne'
      have hr1 : m / 2 ≠ 0 := (Nat.div_pos hge2 (by decide)).ne'
      have ihL := ih ((m + 1) / 2) (div_two_lt_self (by linarith))
      have ihR := ih (m / 2) (Nat.div_lt_self (by linarith) (by decide))
      rw [ite_eq_right hl1] at ihL
      rw [ite_eq_right hr1] at ihR
      rw [ite_eq_right (Nat.succ_ne_zero (m' + 1))]
      have hclog_eq : Nat.clog 2 m = Nat.clog 2 ((m + 1) / 2) + 1 := by
        simpa using Nat.clog_of_two_le (by decide : 1 < 2) hge2
      set k : ℝ := (Nat.clog 2 ((m + 1) / 2) : ℝ)
      have hk_nonneg : 0 ≤ k := Nat.cast_nonneg _
      have hclogR_le : (Nat.clog 2 (m / 2) : ℝ) ≤ k :=
        Nat.cast_le.mpr (Nat.clog_mono_right 2 (Nat.div_le_div_right (Nat.le_succ m)))
      have hclog_m : (Nat.clog 2 m : ℝ) = k + 1 := by rw [hclog_eq, Nat.cast_add, Nat.cast_one]
      have hsum_nat : (m + 1) / 2 + m / 2 = m := by
        have h1 := Nat.div_add_mod m 2
        have h2 := Nat.div_add_mod (m + 1) 2
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · have hm1' : (m + 1) % 2 = 1 := by rw [Nat.add_mod, hm0]
          linarith
        · have hm1' : (m + 1) % 2 = 0 := by rw [Nat.add_mod, hm1]
          linarith
      have hsum_real : (((m + 1) / 2 : ℕ) : ℝ) + ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hsum_nat
      have hr_pos : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hr1)
      have hstepR :
          c * (2 * ((m / 2 : ℕ) : ℝ) - 1) * ((Nat.clog 2 (m / 2) : ℝ) + 1) ≤
            c * (2 * ((m / 2 : ℕ) : ℝ) - 1) * (k + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc (by linarith))
      rw [hclog_m]
      calc
        T m ≤ T ((m + 1) / 2) + T (m / 2) + c * (m : ℝ) := hrec m hge2
        _ ≤ c * (2 * (((m + 1) / 2 : ℕ) : ℝ) - 1) * (k + 1) +
              c * (2 * ((m / 2 : ℕ) : ℝ) - 1) * (k + 1) + c * (m : ℝ) := by
            linarith [ihL, ihR, hstepR]
        _ = c * (2 * ((((m + 1) / 2 : ℕ) : ℝ) + ((m / 2 : ℕ) : ℝ)) - 2) * (k + 1) +
              c * (m : ℝ) := by ring
        _ = c * (2 * (m : ℝ) - 2) * (k + 1) + c * (m : ℝ) := by rw [hsum_real]
        _ ≤ c * (2 * (m : ℝ) - 1) * (k + 1 + 1) := by
            have hnonneg : 0 ≤ c * ((m : ℝ) + k) :=
              mul_nonneg hc (add_nonneg (Nat.cast_nonneg m) hk_nonneg)
            linarith

/-- Master-theorem complexity bound for the divide-and-conquer root clustering recurrence: if
$0 \le c$, $T(0) \le 0$, $T(1) \le c$, and
$T(n) \le T(\lceil n / 2 \rceil) + T(\lfloor n / 2 \rfloor) + c n$ for all $n \ge 2$,
then $T(n) \le 4 c n (\lceil \log_2 n \rceil + 1)$ for every $n \ge 1$. -/
theorem divide_and_conquer_recurrence_bound (T : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hT0 : T 0 ≤ 0) (hT1 : T 1 ≤ c)
    (hrec : ∀ n ≥ 2, T n ≤ T ((n + 1) / 2) + T (n / 2) + c * (n : ℝ)) :
    ∀ n ≥ 1, T n ≤ 4 * c * (n : ℝ) * (Nat.clog 2 n + 1 : ℝ) := by
  intro n hn
  have hmain := divide_and_conquer_recurrence_tight T hc hT0 hT1 hrec n
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp hn)] at hmain
  have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog : (0 : ℝ) ≤ (Nat.clog 2 n + 1 : ℝ) := by positivity
  have hgap : 0 ≤ c * (2 * (n : ℝ) + 1) * (Nat.clog 2 n + 1 : ℝ) :=
    mul_nonneg (mul_nonneg hc (by linarith)) hlog
  linarith

end DivideAndConquerClustering

end Papers.arxiv_2103_13949
