module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pui Ho Lam, Hing Cheung So, Cheung Fat
   Chan, "Arbitrary order of convergence for Riesz fractional derivative via central difference
   method", arXiv:2108.03772v1, https://arxiv.org/abs/2108.03772. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2108_03772.SincFilter

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symmetric Integer Vandermonde Inversion and Central-Difference Prefilter

Formalizes Section 2 (Part 2) and Algorithm 1 of Lam, So, and Chan (`arXiv:2108.03772v1`),
reducing the `(2 N_h + 1) × (2 N_h + 1)` symmetric integer Vandermonde system to an
`(N_h + 1) × (N_h + 1)` even-moment system for central-difference prefilter weights.

## Formalization notes

- In Eq. (38), the source writes `L_j^{k-1}(x - 1)` where Eq. (39) uses `L_j^{k-1}(x)`; we
  formalize the exact recurrence `(j^2 - k^2) L_j^k(x) = (x^2 - k^2) L_j^{k-1}(x)`.
- In Algorithm 1, the caption specifies row scaling `∏_{r=1}^n r (r - 1/2)`, whose consecutive
  ratio is `n (n - 1/2)`, whereas the pseudocode prints `2 n`; `rawAlg1Matrix` uses the exact
  ratio `n (n - 1/2)` matching the caption.
-/

namespace Papers.arxiv_2108_03772

@[expose] public section

open Finset Matrix Polynomial

/-! ### 1. Symmetric integer nodes, Vandermonde matrix, and Lagrange basis -/

/-- The `2 * k + 1` symmetric integer nodes `{-k, -(k - 1), ..., k}` in `ℝ`. -/
def symIntNodes (k : ℕ) : Fin (2 * k + 1) → ℝ := fun i ↦ (i : ℝ) - (k : ℝ)

/-- Injectivity of the symmetric integer node map `symIntNodes k`. -/
theorem symIntNodes_injective (k : ℕ) : Function.Injective (symIntNodes k) :=
  fun _ _ hij ↦ Fin.ext (Nat.cast_injective (sub_left_inj.mp hij))

/-- Reversing the index negates the symmetric integer node: `x_{2k - i} = -x_i`. -/
theorem symIntNodes_rev (k : ℕ) (i : Fin (2 * k + 1)) :
    symIntNodes k (Fin.rev i) = -symIntNodes k i := by
  have hi : (i : ℕ) ≤ 2 * k := Nat.le_of_lt_succ i.2
  have hrev : (Fin.rev i : ℕ) = 2 * k - (i : ℕ) := by simp only [Fin.val_rev]; omega
  simp only [symIntNodes, hrev, Nat.cast_sub hi]; push_cast; ring

/-- The `(2 * k + 1) × (2 * k + 1)` Vandermonde matrix on `{-k, ..., k}`. -/
def symIntVandermonde (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.vandermonde (symIntNodes k)

/-- The symmetric integer Vandermonde matrix is invertible over `ℝ`. -/
theorem isUnit_symIntVandermonde (k : ℕ) : IsUnit (symIntVandermonde k) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (symIntNodes_injective k)

/-- The `j`-th Lagrange basis polynomial on `{-k, ..., k}`. -/
noncomputable def symLagrangeBasis (k : ℕ) (j : Fin (2 * k + 1)) : Polynomial ℝ :=
  Lagrange.basis Finset.univ (symIntNodes k) j

private lemma eval_symLagrangeBasis_self (k : ℕ) (j : Fin (2 * k + 1)) :
    (symLagrangeBasis k j).eval (symIntNodes k j) = 1 :=
  Lagrange.eval_basis_self (symIntNodes_injective k).injOn (mem_univ j)

private lemma eval_symLagrangeBasis_of_ne {k : ℕ} {i j : Fin (2 * k + 1)} (hij : j ≠ i) :
    (symLagrangeBasis k j).eval (symIntNodes k i) = 0 :=
  Lagrange.eval_basis_of_ne hij (mem_univ i)

/-- Each Lagrange basis polynomial `symLagrangeBasis k j` has degree `2 * k`. -/
theorem symLagrangeBasis_natDegree (k : ℕ) (j : Fin (2 * k + 1)) :
    (symLagrangeBasis k j).natDegree = 2 * k := by
  rw [symLagrangeBasis, Lagrange.natDegree_basis (symIntNodes_injective k).injOn (mem_univ j)]
  simp

private lemma prod_range_sub_eq_factorial (n : ℕ) : (∏ m ∈ range n, (n - m)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ', Nat.factorial_succ, mul_comm]; simp [ih]

private lemma prod_Iio_fin {N : ℕ} (j : Fin N) (f : ℕ → ℝ) :
    (∏ i ∈ Finset.Iio j, f (i : ℕ)) = ∏ m ∈ range (j : ℕ), f m :=
  Finset.prod_bij (fun i _ ↦ (i : ℕ))
    (fun _ hi ↦ mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp hi))) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_trans (mem_range.mp hm) j.2⟩,
      mem_Iio.mpr (Fin.mk_lt_mk.mpr (mem_range.mp hm)), rfl⟩) (fun _ _ ↦ rfl)

private lemma prod_symIntNodes_sub_eq (k : ℕ) (j : Fin (2 * k + 1)) :
    (∏ i ∈ Finset.univ.erase j, (symIntNodes k j - symIntNodes k i)) =
      (-1 : ℝ) ^ (2 * k - (j : ℕ)) *
        (((j : ℕ).factorial * (2 * k - (j : ℕ)).factorial : ℕ) : ℝ) := by
  have herase : (Finset.univ.erase j : Finset (Fin (2 * k + 1))) = Finset.Iio j ∪ Finset.Ioi j := by
    ext i; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [herase, prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2))]
  have hleft : (∏ i ∈ Finset.Iio j, (symIntNodes k j - symIntNodes k i)) =
      ((j : ℕ).factorial : ℝ) := by
    have h1 : (∏ i ∈ Finset.Iio j, (symIntNodes k j - symIntNodes k i)) =
        ∏ i ∈ Finset.Iio j, (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp only [symIntNodes, Nat.cast_sub (le_of_lt (Fin.lt_def.mp (mem_Iio.mp hi)))]; ring
    rw [h1, prod_Iio_fin j (fun m ↦ (((j : ℕ) - m : ℕ) : ℝ)), ← Nat.cast_prod,
      prod_range_sub_eq_factorial]
  have hright : (∏ i ∈ Finset.Ioi j, (symIntNodes k j - symIntNodes k i)) =
      (-1 : ℝ) ^ (2 * k - (j : ℕ)) * (((2 * k - (j : ℕ)).factorial : ℕ) : ℝ) := by
    have h1 : (∏ i ∈ Finset.Ioi j, (symIntNodes k j - symIntNodes k i)) =
        ∏ m ∈ range (2 * k - (j : ℕ)), (-(((m + 1 : ℕ)) : ℝ)) :=
      Finset.prod_bij (fun i _ ↦ (i : ℕ) - (j : ℕ) - 1)
        (fun i hi ↦ by
          have := Fin.lt_def.mp (mem_Ioi.mp hi); have := i.2; exact mem_range.mpr (by omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := Fin.lt_def.mp (mem_Ioi.mp hi₁); have := Fin.lt_def.mp (mem_Ioi.mp hi₂)
          exact Fin.ext (by omega))
        (fun m hm ↦ ⟨⟨(j : ℕ) + m + 1, by have := mem_range.mp hm; omega⟩,
          mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by have := mem_range.mp hm; omega)), by dsimp; omega⟩)
        (fun i hi ↦ by
          have hlt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp (mem_Ioi.mp hi)
          have hsub : ((i : ℕ) - (j : ℕ) - 1 + 1 : ℕ) = (i : ℕ) - (j : ℕ) := by omega
          simp only [symIntNodes]; rw [hsub, Nat.cast_sub (le_of_lt hlt)]; ring)
    rw [h1, Finset.prod_neg, Finset.card_range, ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  rw [hleft, hright]; push_cast; ring

/-- Explicit factored form of `symLagrangeBasis k j` matching Eq. (32). -/
theorem symLagrangeBasis_eq_prod (k : ℕ) (j : Fin (2 * k + 1)) :
    symLagrangeBasis k j =
      Polynomial.C (((-1 : ℝ) ^ (2 * k - (j : ℕ))) /
        (((j : ℕ).factorial * (2 * k - (j : ℕ)).factorial : ℕ) : ℝ)) *
      ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (symIntNodes k i)) := by
  simp only [symLagrangeBasis, Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib,
    ← map_prod, Finset.prod_inv_distrib]
  rw [prod_symIntNodes_sub_eq]; congr 2
  have hsign : ((-1 : ℝ) ^ (2 * k - (j : ℕ)))⁻¹ = (-1 : ℝ) ^ (2 * k - (j : ℕ)) := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [mul_inv, hsign, div_eq_mul_inv]

/-- Vandermonde-inverse column orthogonality for `symLagrangeBasis k j`. -/
theorem sum_symIntVandermonde_mul_coeff (k : ℕ) (i j : Fin (2 * k + 1)) :
    ∑ r : Fin (2 * k + 1),
      symIntNodes k i ^ (r : ℕ) * (symLagrangeBasis k j).coeff r = if i = j then 1 else 0 := by
  have hdeg : (symLagrangeBasis k j).natDegree < 2 * k + 1 := by
    rw [symLagrangeBasis_natDegree]; omega
  have heval : (symLagrangeBasis k j).eval (symIntNodes k i) =
      ∑ r : Fin (2 * k + 1), symIntNodes k i ^ (r : ℕ) * (symLagrangeBasis k j).coeff r := by
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [← heval]; split_ifs with hij
  · subst hij; exact eval_symLagrangeBasis_self k i
  · exact eval_symLagrangeBasis_of_ne (Ne.symm hij)

/-- Matrix form: `symIntVandermonde k` times the basis coefficient matrix equals `1`. -/
theorem symIntVandermonde_mul_coeffMatrix (k : ℕ) :
    symIntVandermonde k *
      Matrix.of (fun r j : Fin (2 * k + 1) ↦ (symLagrangeBasis k j).coeff r) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, symIntVandermonde, Matrix.vandermonde_apply, Matrix.of_apply,
    Matrix.one_apply]
  exact sum_symIntVandermonde_mul_coeff k i j

/-! ### 2. Reflection symmetry and odd/even coefficient ratio -/

private lemma symLagrangeBasis_degree_lt (k : ℕ) (j : Fin (2 * k + 1)) :
    (symLagrangeBasis k j).degree < #(Finset.univ : Finset (Fin (2 * k + 1))) := by
  simp only [symLagrangeBasis, Lagrange.degree_basis (symIntNodes_injective k).injOn (mem_univ j),
    card_univ, Fintype.card_fin, add_tsub_cancel_right]
  norm_cast; omega

private lemma coeff_comp_neg_X (p : Polynomial ℝ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : ℝ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' generalizing n with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add, mul_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, neg_pow, ← map_one Polynomial.C, ← map_neg,
      ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

/-- Reflection identity `L_j^k(-x) = L_{2k - j}^k(x)` (Eq. (33)). -/
theorem symLagrangeBasis_comp_neg_X (k : ℕ) (j : Fin (2 * k + 1)) :
    (symLagrangeBasis k j).comp (-Polynomial.X) = symLagrangeBasis k (Fin.rev j) := by
  refine eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (symIntNodes_injective k).injOn ?_ (symLagrangeBasis_degree_lt k (Fin.rev j)) ?_
  · rw [Polynomial.degree_comp, Polynomial.degree_neg, Polynomial.degree_X, mul_one]
    · exact symLagrangeBasis_degree_lt k j
    · rw [Polynomial.degree_neg, Polynomial.degree_X]; exact zero_lt_one
  · intro i _
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← symIntNodes_rev]
    by_cases hij : Fin.rev j = i
    · subst hij; rw [Fin.rev_rev, eval_symLagrangeBasis_self, eval_symLagrangeBasis_self]
    · have hij' : j ≠ Fin.rev i := fun h ↦ hij (by rw [h, Fin.rev_rev])
      rw [eval_symLagrangeBasis_of_ne hij', eval_symLagrangeBasis_of_ne hij]

/-- Even-degree coefficients are symmetric under `Fin.rev`: `v_{2i, j}^k = v_{2i, 2k - j}^k`. -/
theorem symLagrangeBasis_coeff_even_symm (k i : ℕ) (j : Fin (2 * k + 1)) :
    (symLagrangeBasis k j).coeff (2 * i) = (symLagrangeBasis k (Fin.rev j)).coeff (2 * i) := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (2 * i)) (symLagrangeBasis_comp_neg_X k j)
  rwa [coeff_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul] at h

private noncomputable def symNodalPoly (k : ℕ) : Polynomial ℝ :=
  Polynomial.X * ∏ m ∈ Finset.Icc 1 k, (Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) ^ 2))

private lemma symNodalPoly_monic (k : ℕ) : (symNodalPoly k).Monic :=
  Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_X_pow_sub_C _ two_ne_zero)

private lemma symNodalPoly_natDegree (k : ℕ) : (symNodalPoly k).natDegree = 2 * k + 1 := by
  have hm : ∀ m ∈ Finset.Icc 1 k, (Polynomial.X ^ 2 - Polynomial.C ((m : ℝ) ^ 2)).Monic :=
    fun _ _ ↦ Polynomial.monic_X_pow_sub_C _ two_ne_zero
  rw [symNodalPoly, Polynomial.natDegree_mul Polynomial.X_ne_zero
    ((Polynomial.monic_prod_of_monic _ _ hm).ne_zero),
    Polynomial.natDegree_X, Polynomial.natDegree_prod_of_monic _ _ hm]
  simp only [Polynomial.natDegree_X_pow_sub_C, Finset.sum_const, Nat.card_Icc,
    add_tsub_cancel_right, smul_eq_mul]; omega

private lemma symNodalPoly_eval_node (k : ℕ) (i : Fin (2 * k + 1)) :
    (symNodalPoly k).eval (symIntNodes k i) = 0 := by
  simp only [symNodalPoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C]
  rcases lt_trichotomy (i : ℕ) k with hlt | heq | hgt
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := k - (i : ℕ))
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
        simp only [symIntNodes, Nat.cast_sub (le_of_lt hlt)]; ring))
  · exact mul_eq_zero_of_left (by simp [symIntNodes, heq]) _
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (i : ℕ) - k)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
        simp only [symIntNodes, Nat.cast_sub (le_of_lt hgt)]; ring))

private lemma symNodalPoly_coeff_even (k i : ℕ) : (symNodalPoly k).coeff (2 * i) = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [symNodalPoly]
  · have hodd : (symNodalPoly k).comp (-Polynomial.X) = -symNodalPoly k := by
      simp only [symNodalPoly, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.prod_comp,
        Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.C_comp, neg_sq, neg_mul]
    have hcoeff := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (2 * i)) hodd
    rw [coeff_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul, Polynomial.coeff_neg] at hcoeff
    linarith

/-- Odd/even coefficient ratio (Eq. (34)): `v_{2i-1, j}^k = x_j * v_{2i, j}^k` for `1 ≤ i`. -/
theorem symLagrangeBasis_coeff_odd_eq_mul_even (k : ℕ) {i : ℕ} (hi : 1 ≤ i)
    (j : Fin (2 * k + 1)) :
    (symLagrangeBasis k j).coeff (2 * i - 1) =
      symIntNodes k j * (symLagrangeBasis k j).coeff (2 * i) := by
  set L := symLagrangeBasis k j
  set Q := (Polynomial.X - Polynomial.C (symIntNodes k j)) * L
  set c := L.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (Lagrange.basis_ne_zero (symIntNodes_injective k).injOn (mem_univ j))
  have hQ_eq : Q = Polynomial.C c * symNodalPoly k := by
    refine eq_of_degree_le_of_eval_index_eq Finset.univ
      (symIntNodes_injective k).injOn ?_ ?_ ?_ ?_
    · rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C]; dsimp only [L]
      rw [symLagrangeBasis, Lagrange.degree_basis (symIntNodes_injective k).injOn (mem_univ j)]
      simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right]; norm_cast; omega
    · rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_C_mul hc_ne,
        Polynomial.degree_eq_natDegree (symNodalPoly_monic k).ne_zero, symNodalPoly_natDegree]
      dsimp only [L]
      rw [symLagrangeBasis, Lagrange.degree_basis (symIntNodes_injective k).injOn (mem_univ j)]
      simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right]; norm_cast; omega
    · rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C _).leadingCoeff, one_mul,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (symNodalPoly_monic k).leadingCoeff, mul_one]
    · intro r _
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, symNodalPoly_eval_node, mul_zero]
      by_cases hrj : r = j
      · subst hrj; simp
      · rw [eval_symLagrangeBasis_of_ne (Ne.symm hrj), mul_zero]
  have hQ_coeff : Q.coeff (2 * i) = 0 := by
    rw [hQ_eq, Polynomial.coeff_C_mul, symNodalPoly_coeff_even, mul_zero]
  have h2i : 2 * i = (2 * i - 1) + 1 := by omega
  have hQ_expand : Q.coeff ((2 * i - 1) + 1) =
      L.coeff (2 * i - 1) - symIntNodes k j * L.coeff ((2 * i - 1) + 1) := by
    simp only [Q, sub_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  rw [h2i] at hQ_coeff ⊢; rw [Nat.add_sub_cancel]; linarith

/-! ### 3. Stage recurrences for boundary and interior Lagrange basis polynomials -/

private lemma symLagrangeBasis_last_eval_succ (k : ℕ) :
    (symLagrangeBasis k (Fin.last (2 * k))).eval ((k + 1 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
  rw [symLagrangeBasis_eq_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Fin.val_last, Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have herase : (Finset.univ.erase (Fin.last (2 * k)) : Finset (Fin (2 * k + 1))) =
      Finset.Iio (Fin.last (2 * k)) := by
    ext i; simp only [mem_erase, mem_univ, and_true, mem_Iio]
    exact Fin.lt_last_iff_ne_last.symm
  have h1 : (∏ i ∈ Finset.Iio (Fin.last (2 * k)), (((k + 1 : ℕ) : ℝ) - symIntNodes k i)) =
      ∏ i ∈ Finset.Iio (Fin.last (2 * k)), (((2 * k + 1) - (i : ℕ) : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hle : (i : ℕ) ≤ 2 * k + 1 := by have := i.2; omega
      simp only [symIntNodes, Nat.cast_sub hle]; push_cast; ring
  have hfac : (∏ m ∈ range (2 * k), ((2 * k + 1) - m)) = (2 * k + 1).factorial := by
    have h2 := prod_range_sub_eq_factorial (2 * k + 1)
    rw [Finset.prod_range_succ] at h2; simpa using h2
  rw [herase, h1, prod_Iio_fin (Fin.last (2 * k)) (fun m ↦ (((2 * k + 1) - m : ℕ) : ℝ)),
    Fin.val_last, ← Nat.cast_prod, hfac, Nat.factorial_succ, Nat.cast_mul, one_div]
  have hfac_ne : (((2 * k).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]

/-- Stage recurrence for the boundary basis polynomial `j = k` (Eq. (35)). -/
theorem symLagrangeBasis_last_recurrence {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k * (2 * k - 1) : ℕ) : ℝ) • symLagrangeBasis k (Fin.last (2 * k)) =
      (Polynomial.X + Polynomial.C (k : ℝ)) *
        (Polynomial.X - Polynomial.C ((k - 1 : ℕ) : ℝ)) *
        symLagrangeBasis (k - 1) (Fin.last (2 * (k - 1))) := by
  have hk_ne : ((2 * k * (2 * k - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (by omega))
  refine eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (symIntNodes_injective k).injOn ?_ ?_ ?_
  · rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hk_ne]
    exact symLagrangeBasis_degree_lt k _
  · rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_X_add_C,
      Polynomial.degree_X_sub_C, symLagrangeBasis,
      Lagrange.degree_basis (symIntNodes_injective (k - 1)).injOn (mem_univ _)]
    simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right]; norm_cast; omega
  · intro i _
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · have hi' : i = 0 := Fin.ext hi0; subst hi'
      rw [eval_symLagrangeBasis_of_ne (fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega)]; simp [symIntNodes]
    · rcases eq_or_ne (i : ℕ) (2 * k - 1) with hi2k1 | hi2k1
      · rw [eval_symLagrangeBasis_of_ne (fun h ↦ by
          have := congr_arg Fin.val h; simp [hi2k1] at this; omega)]
        simp only [symIntNodes, hi2k1]
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub hk]; push_cast; ring
      · rcases eq_or_ne (i : ℕ) (2 * k) with hi2k | hi2k
        · have hi' : i = Fin.last (2 * k) := Fin.ext hi2k; subst hi'
          rw [eval_symLagrangeBasis_self]
          have hnode : symIntNodes k (Fin.last (2 * k)) = ((k - 1 + 1 : ℕ) : ℝ) := by
            simp only [symIntNodes, Fin.val_last]; push_cast; rw [Nat.cast_sub hk]; ring
          rw [hnode, symLagrangeBasis_last_eval_succ (k - 1)]
          have h1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
          rw [h1]; push_cast; rw [Nat.cast_sub hk]; ring
        · rw [eval_symLagrangeBasis_of_ne (fun h ↦ hi2k (congr_arg Fin.val h).symm)]
          let i' : Fin (2 * (k - 1) + 1) := ⟨(i : ℕ) - 1, by omega⟩
          have hi'_ne : Fin.last (2 * (k - 1)) ≠ i' := fun h ↦ by
            have := congr_arg Fin.val h; dsimp [i'] at this; omega
          have hnode : symIntNodes k i = symIntNodes (k - 1) i' := by
            simp only [symIntNodes, i', Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi0),
              Nat.cast_sub hk]; push_cast; ring
          rw [hnode, eval_symLagrangeBasis_of_ne hi'_ne]; ring

private lemma linear_quad_factor_expand (k : ℕ) (hk : 1 ≤ k) :
    (Polynomial.X + Polynomial.C (k : ℝ)) * (Polynomial.X - Polynomial.C ((k - 1 : ℕ) : ℝ)) =
      Polynomial.X ^ 2 + Polynomial.X - Polynomial.C (((k * (k - 1) : ℕ) : ℝ)) := by
  rw [Nat.cast_mul, Nat.cast_sub hk, map_mul, map_sub]; push_cast; simp only [map_one]; ring

private lemma coeff_X_sq_mul (p : Polynomial ℝ) (d : ℕ) :
    (Polynomial.X ^ 2 * p).coeff d = if 2 ≤ d then p.coeff (d - 2) else 0 := by
  rcases d with _ | _ | d
  · simp
  · simp [sq, mul_assoc, Polynomial.coeff_X_mul]
  · rw [Polynomial.coeff_X_pow_mul]; simp

/-- Constant coefficient vanishes for `j = k` when `k ≥ 1` (Eq. (37)). -/
theorem symLagrangeBasis_last_coeff_zero {k : ℕ} (hk : 1 ≤ k) :
    (symLagrangeBasis k (Fin.last (2 * k))).coeff 0 = 0 := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 0) (symLagrangeBasis_last_recurrence hk)
  rw [linear_quad_factor_expand k hk] at h
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, sub_mul, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, coeff_X_sq_mul, Polynomial.coeff_C_mul] at h
  rcases eq_or_ne k 1 with rfl | hk2
  · norm_num at h; exact h
  · rw [symLagrangeBasis_last_coeff_zero (k := k - 1) (by omega), mul_zero] at h
    norm_num at h; rcases h with (rfl | _) | h0 <;> [omega; omega; exact h0]

/-- Linear coefficient recurrence for `j = k` (Eq. (37)). -/
theorem symLagrangeBasis_last_coeff_one {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k * (2 * k - 1) : ℕ) : ℝ) * (symLagrangeBasis k (Fin.last (2 * k))).coeff 1 =
      (symLagrangeBasis (k - 1) (Fin.last (2 * (k - 1)))).coeff 0 -
        ((k * (k - 1) : ℕ) : ℝ) * (symLagrangeBasis (k - 1) (Fin.last (2 * (k - 1)))).coeff 1 := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 1) (symLagrangeBasis_last_recurrence hk)
  rw [linear_quad_factor_expand k hk] at h
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, sub_mul, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, coeff_X_sq_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at h
  norm_num at h; push_cast at h ⊢; exact h

/-- General coefficient recurrence (`i + 2`) for `j = k` (Eq. (36)). -/
theorem symLagrangeBasis_last_coeff_add_two {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ((2 * k * (2 * k - 1) : ℕ) : ℝ) * (symLagrangeBasis k (Fin.last (2 * k))).coeff (i + 2) =
      (symLagrangeBasis (k - 1) (Fin.last (2 * (k - 1)))).coeff i +
        (symLagrangeBasis (k - 1) (Fin.last (2 * (k - 1)))).coeff (i + 1) -
        ((k * (k - 1) : ℕ) : ℝ) *
          (symLagrangeBasis (k - 1) (Fin.last (2 * (k - 1)))).coeff (i + 2) := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (i + 2)) (symLagrangeBasis_last_recurrence hk)
  rw [linear_quad_factor_expand k hk] at h
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, sub_mul, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, coeff_X_sq_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
    Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at h
  exact h

/-- Stage recurrence for interior basis polynomials `0 < j < 2k` (Eqs. (38)–(39)). -/
theorem symLagrangeBasis_interior_recurrence {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k + 1))
    (hj0 : 0 < (j : ℕ)) (hjk : (j : ℕ) < 2 * k) :
    (symIntNodes k j ^ 2 - (k : ℝ) ^ 2) • symLagrangeBasis k j =
      (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) ^ 2)) *
        symLagrangeBasis (k - 1) ⟨(j : ℕ) - 1, by omega⟩ := by
  have hsc_ne : symIntNodes k j ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
    intro heq; rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp heq) with h1 | h2
    · have : ((j : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
        simp only [symIntNodes] at h1; push_cast; linarith
      have := Nat.cast_injective this; omega
    · have : ((j : ℕ) : ℝ) = 0 := by simp only [symIntNodes] at h2; linarith
      have := Nat.cast_eq_zero.mp this; omega
  refine eq_of_degrees_lt_of_eval_index_eq Finset.univ
    (symIntNodes_injective k).injOn ?_ ?_ ?_
  · rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hsc_ne]
    exact symLagrangeBasis_degree_lt k _
  · rw [Polynomial.degree_mul, Polynomial.degree_X_pow_sub_C two_pos, symLagrangeBasis,
      Lagrange.degree_basis (symIntNodes_injective (k - 1)).injOn (mem_univ _)]
    simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right]; norm_cast; omega
  · intro i _
    rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · rw [eval_symLagrangeBasis_of_ne (fun h ↦ by rw [← h] at hi0; omega)]; simp [symIntNodes, hi0]
    · rcases eq_or_ne (i : ℕ) (2 * k) with hi2k | hi2k
      · rw [eval_symLagrangeBasis_of_ne (fun h ↦ by rw [← h] at hi2k; omega)]
        simp only [symIntNodes, hi2k]; push_cast; ring
      · let i' : Fin (2 * (k - 1) + 1) := ⟨(i : ℕ) - 1, by omega⟩
        let j' : Fin (2 * (k - 1) + 1) := ⟨(j : ℕ) - 1, by omega⟩
        have hnode : symIntNodes k i = symIntNodes (k - 1) i' := by
          simp only [symIntNodes, i', Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi0),
            Nat.cast_sub hk]; push_cast; ring
        by_cases hij : j = i
        · subst hij; rw [eval_symLagrangeBasis_self, hnode, eval_symLagrangeBasis_self]
        · have hij' : j' ≠ i' := fun h ↦ hij (Fin.ext (by
            have := congr_arg Fin.val h; dsimp [i', j'] at this; omega))
          rw [eval_symLagrangeBasis_of_ne hij, hnode, eval_symLagrangeBasis_of_ne hij',
            mul_zero, mul_zero]

/-- Constant coefficient recurrence for interior basis polynomials (Eq. (40)). -/
theorem symLagrangeBasis_interior_coeff_zero {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k + 1))
    (hj0 : 0 < (j : ℕ)) (hjk : (j : ℕ) < 2 * k) :
    ((k : ℝ) ^ 2 - symIntNodes k j ^ 2) * (symLagrangeBasis k j).coeff 0 =
      (k : ℝ) ^ 2 * (symLagrangeBasis (k - 1) ⟨(j : ℕ) - 1, by omega⟩).coeff 0 := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 0)
    (symLagrangeBasis_interior_recurrence hk j hj0 hjk)
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, sub_mul, Polynomial.coeff_sub,
    coeff_X_sq_mul, Polynomial.coeff_C_mul] at h; norm_num at h; linarith

/-- Linear coefficient recurrence for interior basis polynomials (Eq. (40)). -/
theorem symLagrangeBasis_interior_coeff_one {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k + 1))
    (hj0 : 0 < (j : ℕ)) (hjk : (j : ℕ) < 2 * k) :
    ((k : ℝ) ^ 2 - symIntNodes k j ^ 2) * (symLagrangeBasis k j).coeff 1 =
      (k : ℝ) ^ 2 * (symLagrangeBasis (k - 1) ⟨(j : ℕ) - 1, by omega⟩).coeff 1 := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 1)
    (symLagrangeBasis_interior_recurrence hk j hj0 hjk)
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, sub_mul, Polynomial.coeff_sub,
    coeff_X_sq_mul, Polynomial.coeff_C_mul] at h; norm_num at h; linarith

/-- General coefficient recurrence (`i + 2`) for interior basis polynomials (Eq. (39)). -/
theorem symLagrangeBasis_interior_coeff_add_two {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k + 1))
    (hj0 : 0 < (j : ℕ)) (hjk : (j : ℕ) < 2 * k) (i : ℕ) :
    ((k : ℝ) ^ 2 - symIntNodes k j ^ 2) * (symLagrangeBasis k j).coeff (i + 2) =
      (k : ℝ) ^ 2 * (symLagrangeBasis (k - 1) ⟨(j : ℕ) - 1, by omega⟩).coeff (i + 2) -
        (symLagrangeBasis (k - 1) ⟨(j : ℕ) - 1, by omega⟩).coeff i := by
  have h := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (i + 2))
    (symLagrangeBasis_interior_recurrence hk j hj0 hjk)
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, sub_mul, Polynomial.coeff_sub,
    coeff_X_sq_mul, Polynomial.coeff_C_mul, Nat.le_add_left, ↓reduceIte,
    Nat.add_sub_cancel] at h; linarith

/-! ### 4. Even-row Vandermonde inverse, cosine-moment system, Algorithm 1, and closed forms -/

/-- Index `N_h + m` in `Fin (2 * N_h + 1)` corresponding to non-negative node `m`. -/
def rightNodeIdx (N_h : ℕ) (m : Fin (N_h + 1)) : Fin (2 * N_h + 1) := ⟨N_h + m, by omega⟩

private lemma symIntNodes_rightNodeIdx (N_h : ℕ) (m : Fin (N_h + 1)) :
    symIntNodes N_h (rightNodeIdx N_h m) = (m : ℝ) := by
  simp only [symIntNodes, rightNodeIdx, Nat.cast_add]; ring

/-- The `(N_h + 1) × (N_h + 1)` reduced inverse Vandermonde matrix with `(m, i)` entry
`v_{2i, N_h + m}^{N_h} = (L_{N_h + m}^{N_h}).coeff (2 * i)`. -/
noncomputable def evenVandermondeInv (N_h : ℕ) : Matrix (Fin (N_h + 1)) (Fin (N_h + 1)) ℝ :=
  Matrix.of fun m i ↦ (symLagrangeBasis N_h (rightNodeIdx N_h m)).coeff (2 * i)

/-- The `(N_h + 1) × (N_h + 1)` even-power moment matrix with `(i, m)` entry
`(if m = 0 then 1 else 2) * m^{2i}`. -/
def evenPowerMatrix (N_h : ℕ) : Matrix (Fin (N_h + 1)) (Fin (N_h + 1)) ℝ :=
  Matrix.of fun i m ↦
    if (m : ℕ) = 0 then (if (i : ℕ) = 0 then 1 else 0) else 2 * (m : ℝ) ^ (2 * (i : ℕ))

/-- Exact inverse of `cosineTaylorMatrix N_h * Matrix.diagonal (diagOneTwo N_h)`. -/
noncomputable def scaledCosineInv (N_h : ℕ) : Matrix (Fin (N_h + 1)) (Fin (N_h + 1)) ℝ :=
  evenVandermondeInv N_h *
    Matrix.diagonal (fun i : Fin (N_h + 1) ↦ (-1 : ℝ) ^ (i : ℕ) * ((2 * (i : ℕ)).factorial : ℝ))

private lemma even_coeff_sum_eq_half_eval_add_neg (p : Polynomial ℝ) {k : ℕ}
    (hdeg : p.natDegree ≤ 2 * k) (x : ℝ) :
    2 * ∑ i : Fin (k + 1), p.coeff (2 * i) * x ^ (2 * (i : ℕ)) = p.eval x + p.eval (-x) := by
  have hlt : p.natDegree < 2 * k + 1 := Nat.lt_succ_of_le hdeg
  rw [Polynomial.eval_eq_sum_range' hlt, Polynomial.eval_eq_sum_range' hlt,
    ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  have hsplit : ∀ r : Fin (2 * k + 1),
      p.coeff r * x ^ (r : ℕ) + p.coeff r * (-x) ^ (r : ℕ) =
        if Even (r : ℕ) then 2 * (p.coeff r * x ^ (r : ℕ)) else 0 := by
    intro r; rcases Nat.even_or_odd (r : ℕ) with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_pow]; ring
    · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, hodd.neg_pow]; ring
  simp_rw [hsplit, ← Finset.sum_filter, ← Finset.mul_sum]; congr 1
  refine Finset.sum_bij (fun i _ ↦ (⟨2 * (i : ℕ), by omega⟩ : Fin (2 * k + 1)))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, even_two_mul _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
    (fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨_, m, hm⟩
      exact ⟨⟨m, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩) (fun _ _ ↦ rfl)

/-- Left inverse: `evenVandermondeInv N_h * evenPowerMatrix N_h = 1`. -/
theorem evenVandermondeInv_mul_evenPowerMatrix (N_h : ℕ) :
    evenVandermondeInv N_h * evenPowerMatrix N_h = 1 := by
  ext m₁ m₂
  simp only [Matrix.mul_apply, evenVandermondeInv, evenPowerMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rcases eq_or_ne (m₂ : ℕ) 0 with hm2 | hm2
  · have hm2' : m₂ = 0 := Fin.ext hm2; subst hm2'
    simp only [Fin.val_zero, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, mul_zero, ↓reduceIte, Polynomial.coeff_zero_eq_eval_zero]
      have h0 : (0 : ℝ) = symIntNodes N_h (rightNodeIdx N_h 0) := by
        simp [symIntNodes_rightNodeIdx]
      conv_lhs => arg 1; rw [h0]
      split_ifs with hm1
      · subst hm1; exact eval_symLagrangeBasis_self N_h _
      · exact eval_symLagrangeBasis_of_ne fun h ↦
          hm1 (Fin.ext (by have := congr_arg Fin.val h; dsimp [rightNodeIdx] at this; omega))
    · intro i _ hi0; simp [Fin.val_ne_zero_iff.mpr hi0]
    · intro h; exact absurd (mem_univ 0) h
  · have hm2_ne : m₂ ≠ 0 := Fin.val_ne_zero_iff.mp hm2
    simp only [hm2, ↓reduceIte]
    have hrearr : (∑ i : Fin (N_h + 1),
        (symLagrangeBasis N_h (rightNodeIdx N_h m₁)).coeff (2 * i) *
          (2 * (m₂ : ℝ) ^ (2 * (i : ℕ)))) =
        2 * ∑ i : Fin (N_h + 1),
          (symLagrangeBasis N_h (rightNodeIdx N_h m₁)).coeff (2 * i) *
            (m₂ : ℝ) ^ (2 * (i : ℕ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrearr, even_coeff_sum_eq_half_eval_add_neg _
      (le_of_eq (symLagrangeBasis_natDegree N_h _))]
    have hpos : (m₂ : ℝ) = symIntNodes N_h (rightNodeIdx N_h m₂) :=
      (symIntNodes_rightNodeIdx N_h m₂).symm
    have hneg : -(m₂ : ℝ) = symIntNodes N_h (Fin.rev (rightNodeIdx N_h m₂)) := by
      rw [symIntNodes_rev, symIntNodes_rightNodeIdx]
    have hne_rev : rightNodeIdx N_h m₁ ≠ Fin.rev (rightNodeIdx N_h m₂) := fun h ↦ by
      have := congr_arg Fin.val h; simp only [rightNodeIdx, Fin.val_rev] at this; omega
    conv_lhs => arg 1; rw [hpos]
    conv_lhs => arg 2; rw [hneg]
    rw [eval_symLagrangeBasis_of_ne hne_rev, add_zero]
    split_ifs with hm12
    · subst hm12; exact eval_symLagrangeBasis_self N_h _
    · exact eval_symLagrangeBasis_of_ne fun h ↦
        hm12 (Fin.ext (by have := congr_arg Fin.val h; dsimp [rightNodeIdx] at this; omega))

/-- Right inverse: `evenPowerMatrix N_h * evenVandermondeInv N_h = 1`. -/
theorem evenPowerMatrix_mul_evenVandermondeInv (N_h : ℕ) :
    evenPowerMatrix N_h * evenVandermondeInv N_h = 1 :=
  mul_eq_one_comm.mp (evenVandermondeInv_mul_evenPowerMatrix N_h)

private lemma cosineTaylorMatrix_mul_diagOneTwo_eq (N_h : ℕ) :
    cosineTaylorMatrix N_h * Matrix.diagonal (diagOneTwo N_h) =
      Matrix.diagonal (fun i : Fin (N_h + 1) ↦
        (-1 : ℝ) ^ (i : ℕ) / ((2 * (i : ℕ)).factorial : ℝ)) * evenPowerMatrix N_h := by
  ext i m
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, cosineTaylorMatrix_apply, diagOneTwo_apply,
    evenPowerMatrix, Matrix.of_apply]
  rcases eq_or_ne (m : ℕ) 0 with hm | hm
  · rcases eq_or_ne (i : ℕ) 0 with hi | hi
    · simp [hi, (Fin.ext hm : m = 0)]
    · simp [hm, hi, zero_pow (by omega : 2 * (i : ℕ) ≠ 0)]
  · have hm' : m ≠ 0 := fun h ↦ hm (congrArg Fin.val h)
    simp only [hm, hm', ↓reduceIte]; ring

/-- Right inverse for the cosine-Taylor system in Eq. (24). -/
theorem cosineTaylorMatrix_mul_diagOneTwo_mul_scaledCosineInv (N_h : ℕ) :
    (cosineTaylorMatrix N_h * Matrix.diagonal (diagOneTwo N_h)) * scaledCosineInv N_h = 1 := by
  rw [cosineTaylorMatrix_mul_diagOneTwo_eq, scaledCosineInv, Matrix.mul_assoc,
    ← Matrix.mul_assoc (evenPowerMatrix N_h), evenPowerMatrix_mul_evenVandermondeInv,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    have hfac : (((2 * (i : ℕ)).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (i : ℕ) / ((2 * (i : ℕ)).factorial : ℝ) *
          ((-1 : ℝ) ^ (i : ℕ) * ((2 * (i : ℕ)).factorial : ℝ))
        = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
            (((2 * (i : ℕ)).factorial : ℝ) / ((2 * (i : ℕ)).factorial : ℝ)) := by ring
      _ = 1 := by rw [hsign, div_self hfac, mul_one]
  · rfl

/-- Left inverse for the cosine-Taylor system in Eq. (24). -/
theorem scaledCosineInv_mul_cosineTaylorMatrix_mul_diagOneTwo (N_h : ℕ) :
    scaledCosineInv N_h * (cosineTaylorMatrix N_h * Matrix.diagonal (diagOneTwo N_h)) = 1 :=
  mul_eq_one_comm.mp (cosineTaylorMatrix_mul_diagOneTwo_mul_scaledCosineInv N_h)

/-- Row scaling `∏_{r=1}^n r (r - 1/2)` from the caption of Algorithm 1. -/
noncomputable def alg1RowScale (n : ℕ) : ℝ :=
  ∏ r ∈ Finset.Icc 1 n, (r : ℝ) * ((r : ℝ) - 1 / 2)

private lemma alg1RowScale_zero : alg1RowScale 0 = 1 := by simp [alg1RowScale]

private lemma alg1RowScale_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    alg1RowScale n = ((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
    have h := Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)
      (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 1 / 2))
    simp only [alg1RowScale, Nat.add_sub_cancel] at h ⊢; rw [h, mul_comm]

/-- Stage-by-stage recurrence entries of Algorithm 1 (with exact caption scaling). -/
noncomputable def rawAlg1Entry : ℕ → ℕ → ℕ → ℝ
  | 0, n, m => if n = 0 ∧ m = 0 then 1 else 0
  | k + 1, n, m =>
    let K := k + 1
    if n > K ∨ m > K then 0
    else if m = K then
      if n = 0 then 0
      else (((n : ℝ) * ((n : ℝ) - 1 / 2)) * rawAlg1Entry k (n - 1) k -
        ((k : ℝ) ^ 2) * rawAlg1Entry k n k) / ((2 * K * (2 * K - 1) : ℕ) : ℝ)
    else
      if n = 0 then rawAlg1Entry k 0 m
      else (((K : ℝ) ^ 2) * rawAlg1Entry k n m -
        ((n : ℝ) * ((n : ℝ) - 1 / 2)) * rawAlg1Entry k (n - 1) m) /
        ((K : ℝ) ^ 2 - (m : ℝ) ^ 2)

private lemma rawAlg1Entry_of_gt {k n m : ℕ} (h : n > k ∨ m > k) : rawAlg1Entry k n m = 0 := by
  cases k with
  | zero => simp only [rawAlg1Entry, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; omega
  | succ k => simp only [rawAlg1Entry, ite_eq_left h]

/-- The `(N_h + 1) × (N_h + 1)` matrix returned by Algorithm 1. -/
noncomputable def rawAlg1Matrix (N_h : ℕ) : Matrix (Fin (N_h + 1)) (Fin (N_h + 1)) ℝ :=
  Matrix.of fun n m ↦ rawAlg1Entry N_h n m

private lemma rawAlg1Entry_eq_scaled_coeff (k n m : ℕ) (hm : m ≤ k) :
    rawAlg1Entry k n m =
      alg1RowScale n * (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * n) := by
  induction k generalizing n m with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [rawAlg1Entry, alg1RowScale_zero, symLagrangeBasis, Lagrange.basis]
    · rw [rawAlg1Entry_of_gt (Or.inl (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [symLagrangeBasis_natDegree]; omega), mul_zero]
  | succ k ih =>
    by_cases hn : n ≤ k + 1
    · have hnot : ¬(n > k + 1 ∨ m > k + 1) := by omega
      simp only [rawAlg1Entry, ite_eq_right hnot]
      by_cases hmK : m = k + 1
      · subst hmK; rw [ite_eq_left rfl]
        have hlast_K : (⟨k + 1 + (k + 1), by omega⟩ : Fin (2 * (k + 1) + 1)) =
            Fin.last (2 * (k + 1)) := by ext; simp; omega
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [ite_eq_left rfl, hlast_K, symLagrangeBasis_last_coeff_zero (by omega), mul_zero]
        · rw [ite_eq_right hn0]
          have hidx_k : (⟨k + k, by omega⟩ : Fin (2 * k + 1)) = Fin.last (2 * k) := by
            ext; simp; omega
          have ih1 := ih (n - 1) k le_rfl; rw [hidx_k] at ih1
          have ih2 := ih n k le_rfl; rw [hidx_k] at ih2
          have h0 := symLagrangeBasis_last_coeff_add_two (k := k + 1) (Nat.le_add_left 1 k)
            (2 * (n - 1))
          have hodd := symLagrangeBasis_coeff_odd_eq_mul_even k (i := n) (by omega)
            (Fin.last (2 * k))
          have hnode_k : symIntNodes k (Fin.last (2 * k)) = (k : ℝ) := by
            simp only [symIntNodes, Fin.val_last]; push_cast; ring
          have h2n : 2 * (n - 1) + 2 = 2 * n := by omega
          have h2n1 : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
          have hrec : ((2 * (k + 1) * (2 * (k + 1) - 1) : ℕ) : ℝ) *
              (symLagrangeBasis (k + 1) (Fin.last (2 * (k + 1)))).coeff (2 * n) =
              (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * (n - 1)) +
                (k : ℝ) * (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * n) -
                (((k + 1) * k : ℕ) : ℝ) *
                  (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * n) := by
            convert h0 using 2 <;> simp [h2n, h2n1, hodd, hnode_k]
          rw [ih1, ih2, hlast_K, alg1RowScale_of_ne_zero hn0]
          have hK_ne : ((2 * (k + 1) * (2 * (k + 1) - 1) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr
              (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (by omega))
          rw [div_eq_iff hK_ne]
          calc ((n : ℝ) * ((n : ℝ) - 1 / 2)) *
                (alg1RowScale (n - 1) *
                  (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * (n - 1))) -
                (k : ℝ) ^ 2 *
                  ((((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                    (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * n))
              = (((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  ((symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * (n - 1)) +
                    (k : ℝ) * (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * n) -
                    (((k + 1) * k : ℕ) : ℝ) *
                      (symLagrangeBasis k (Fin.last (2 * k))).coeff (2 * n)) := by
                rw [Nat.cast_mul]; push_cast; ring
            _ = (((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  (((2 * (k + 1) * (2 * (k + 1) - 1) : ℕ) : ℝ) *
                    (symLagrangeBasis (k + 1) (Fin.last (2 * (k + 1)))).coeff (2 * n)) := by
                rw [← hrec]
            _ = (((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  (symLagrangeBasis (k + 1) (Fin.last (2 * (k + 1)))).coeff (2 * n) *
                  ((2 * (k + 1) * (2 * (k + 1) - 1) : ℕ) : ℝ) := by ring
      · rw [ite_eq_right hmK]
        have hden_ne : ((k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ 0 := by
          intro h; rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h) with h1 | h2
          · exact hmK (Nat.cast_injective h1).symm
          · have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
        have hnode_m : symIntNodes (k + 1) ⟨k + 1 + m, by omega⟩ = (m : ℝ) := by
          simp only [symIntNodes, Nat.cast_add]; ring
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [ite_eq_left rfl, ih 0 m (by omega), alg1RowScale_zero, one_mul, one_mul]
          simp only [mul_zero]
          rcases eq_or_ne m 0 with rfl | hm0
          · have hrec0 := symLagrangeBasis_interior_coeff_zero (k := k + 1) (Nat.le_add_left 1 k)
              ⟨k + 1 + 0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            rw [hnode_m] at hrec0
            have hrec0' : (((k + 1 : ℕ) : ℝ) ^ 2) *
                (symLagrangeBasis (k + 1) ⟨k + 1 + 0, by omega⟩).coeff 0 =
                ((k + 1 : ℕ) : ℝ) ^ 2 * (symLagrangeBasis k ⟨k + 0, by omega⟩).coeff 0 := by
              convert hrec0 using 2 <;> simp
            exact (mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
              hrec0').symm
          · have hev1 : (symLagrangeBasis k ⟨k + m, by omega⟩).coeff 0 = 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              have h0 : (0 : ℝ) = symIntNodes k ⟨k, by omega⟩ := by simp [symIntNodes]
              conv_lhs => rw [h0]
              exact eval_symLagrangeBasis_of_ne (i := (⟨k, by omega⟩ : Fin (2 * k + 1)))
                (j := ⟨k + m, by omega⟩) (Fin.ne_of_val_ne (by dsimp; omega))
            have hev2 : (symLagrangeBasis (k + 1) ⟨k + 1 + m, by omega⟩).coeff 0 = 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              have h0 : (0 : ℝ) = symIntNodes (k + 1) ⟨k + 1, by omega⟩ := by simp [symIntNodes]
              conv_lhs => rw [h0]
              exact eval_symLagrangeBasis_of_ne
                (i := (⟨k + 1, by omega⟩ : Fin (2 * (k + 1) + 1)))
                (j := ⟨k + 1 + m, by omega⟩) (Fin.ne_of_val_ne (by dsimp; omega))
            rw [hev1, hev2]
        · rw [ite_eq_right hn0]
          have ih1 := ih (n - 1) m (by omega)
          have ih2 := ih n m (by omega)
          have hrec0 := symLagrangeBasis_interior_coeff_add_two (k := k + 1) (Nat.le_add_left 1 k)
            ⟨k + 1 + m, by omega⟩ (by simp) (by simp; omega) (2 * (n - 1))
          have h2n : 2 * (n - 1) + 2 = 2 * n := by omega
          rw [hnode_m] at hrec0
          have hrec : (((k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) *
              (symLagrangeBasis (k + 1) ⟨k + 1 + m, by omega⟩).coeff (2 * n) =
              ((k + 1 : ℕ) : ℝ) ^ 2 * (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * n) -
                (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * (n - 1)) := by
            convert hrec0 using 2 <;> simp [h2n]
          rw [ih1, ih2, alg1RowScale_of_ne_zero hn0, div_eq_iff hden_ne]
          calc ((k + 1 : ℕ) : ℝ) ^ 2 *
                ((((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * n)) -
                ((n : ℝ) * ((n : ℝ) - 1 / 2)) *
                  (alg1RowScale (n - 1) *
                    (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * (n - 1)))
              = (((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  (((k + 1 : ℕ) : ℝ) ^ 2 * (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * n) -
                    (symLagrangeBasis k ⟨k + m, by omega⟩).coeff (2 * (n - 1))) := by ring
            _ = (((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  ((((k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) *
                    (symLagrangeBasis (k + 1) ⟨k + 1 + m, by omega⟩).coeff (2 * n)) := by
                rw [← hrec]
            _ = (((n : ℝ) * ((n : ℝ) - 1 / 2)) * alg1RowScale (n - 1)) *
                  (symLagrangeBasis (k + 1) ⟨k + 1 + m, by omega⟩).coeff (2 * n) *
                  (((k + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) := by ring
    · rw [rawAlg1Entry_of_gt (Or.inl (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [symLagrangeBasis_natDegree]; omega), mul_zero]

/-- Exact relation between Algorithm 1's matrix and `evenVandermondeInv`:
`(rawAlg1Matrix N_h)ᵀ = evenVandermondeInv N_h * diag(alg1RowScale)`. -/
theorem rawAlg1Matrix_transpose_eq_evenVandermondeInv_mul_diagonal (N_h : ℕ) :
    (rawAlg1Matrix N_h)ᵀ =
      evenVandermondeInv N_h *
        Matrix.diagonal (fun n : Fin (N_h + 1) ↦ alg1RowScale n) := by
  ext m n
  simp only [Matrix.transpose_apply, rawAlg1Matrix, Matrix.mul_diagonal, evenVandermondeInv,
    rightNodeIdx, Matrix.of_apply]
  rw [mul_comm]
  exact rawAlg1Entry_eq_scaled_coeff N_h n m (Nat.le_of_lt_succ m.2)

/-- Prefilter weights `g = scaledCosineInv N_h * b` recovered from Taylor moments `b`. -/
noncomputable def filterWeightsFromMoments {N_h : ℕ} (b : Fin (N_h + 1) → ℝ) :
    Fin (N_h + 1) → ℝ :=
  (scaledCosineInv N_h).mulVec b

/-- Closed-form second-order (`N = 2`, `N_h = 0`) filter weight: `g_0 = 1`. -/
theorem filterWeights_order2 :
    filterWeightsFromMoments (N_h := 0) (fun _ ↦ (1 : ℝ)) 0 = 1 := by
  simp [filterWeightsFromMoments, scaledCosineInv, evenVandermondeInv, rightNodeIdx,
    symLagrangeBasis, Lagrange.basis, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.of_apply]

private lemma symLagrangeBasis_zero_eq_one (j : Fin 1) : symLagrangeBasis 0 j = 1 := by
  rw [Fin.eq_zero j]; simp [symLagrangeBasis, Lagrange.basis]

/-- Closed-form fourth-order (`N = 4`, `N_h = 1`) filter weights:
`g_0 = 1 + α / 12` and `g_1 = -α / 24` for `b = [1, α / 24]`. -/
theorem filterWeights_order4 (α : ℝ) :
    let b : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else α / 24
    filterWeightsFromMoments b 0 = 1 + α / 12 ∧
      filterWeightsFromMoments b 1 = -α / 24 := by
  intro b
  have h10 : (symLagrangeBasis 1 (rightNodeIdx 1 0)).coeff 0 = 1 := by
    have hrec := symLagrangeBasis_interior_coeff_zero (k := 1) le_rfl (rightNodeIdx 1 0)
      (by decide) (by decide)
    rw [symLagrangeBasis_zero_eq_one, AddMonoidAlgebra.coeff_one_zero] at hrec
    simp only [symIntNodes, rightNodeIdx] at hrec; norm_num at hrec; exact hrec
  have h12 : (symLagrangeBasis 1 (rightNodeIdx 1 0)).coeff 2 = -1 := by
    have hrec := symLagrangeBasis_interior_coeff_add_two (k := 1) le_rfl (rightNodeIdx 1 0)
      (by decide) (by decide) 0
    rw [symLagrangeBasis_zero_eq_one, Polynomial.coeff_one, Polynomial.coeff_one] at hrec
    simp only [symIntNodes, rightNodeIdx] at hrec; norm_num at hrec; exact hrec
  have h20 : (symLagrangeBasis 1 (rightNodeIdx 1 1)).coeff 0 = 0 := by
    simpa [rightNodeIdx] using symLagrangeBasis_last_coeff_zero (k := 1) le_rfl
  have h22 : (symLagrangeBasis 1 (rightNodeIdx 1 1)).coeff 2 = 1 / 2 := by
    have hrec := symLagrangeBasis_last_coeff_add_two (k := 1) le_rfl 0
    rw [symLagrangeBasis_zero_eq_one, Polynomial.coeff_one, Polynomial.coeff_one,
      Polynomial.coeff_one] at hrec
    have hidx : (Fin.last 2 : Fin 3) = rightNodeIdx 1 1 := rfl
    rw [hidx] at hrec; norm_num at hrec; linarith
  have hexpand : ∀ m : Fin 2, filterWeightsFromMoments b m =
      (symLagrangeBasis 1 (rightNodeIdx 1 m)).coeff 0 -
        2 * (symLagrangeBasis 1 (rightNodeIdx 1 m)).coeff 2 * (α / 24) := by
    intro m
    simp only [filterWeightsFromMoments, scaledCosineInv, evenVandermondeInv,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero,
      mul_one, b, Nat.factorial_zero, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hexpand 0, hexpand 1, h10, h12, h20, h22]
  exact ⟨by ring, by ring⟩

end

end Papers.arxiv_2108_03772
