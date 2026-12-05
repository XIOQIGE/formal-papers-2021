module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Basic
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-Sum Dirichlet Convolution Algebra

Partial-fraction sum-to-product identities and finite-sum linearization for 2-fold,
3-fold, and $n$-fold Dirichlet convolutions. All results hold under standard Lean axioms.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

section FiniteAlgebra

variable {K : Type*} [Field K]

/-- Elementary two-term rational identity `(z/(y-z))*(y/(x-y)) + (z/(x-z))*(x/(y-x)) =
(z/(y-z))*(z/(x-z))`. -/
theorem sum_to_product_rat {x y z : K} (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y) :
    (z / (y - z)) * (y / (x - y)) + (z / (x - z)) * (x / (y - x)) =
      (z / (y - z)) * (z / (x - z)) := by
  have hxz : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hyz : y - z ≠ 0 := sub_ne_zero.mpr hy
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hyx' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  field_simp [hxz, hyz, hxy', hyx']
  ring

/-- Polynomial-root proof of the $n$-point partial-fraction identity:
`∑ i, (z / (c i - z)) * ∏ j ∈ Finset.univ.erase i, (c i / (c j - c i)) = ∏ i, (z / (c i - z))`. -/
theorem partial_fraction_sum_to_prod {n : ℕ} (hn : 1 ≤ n) {c : Fin n → K} {z : K}
    (hc0 : ∀ i, c i ≠ 0) (hcinj : Function.Injective c) (hcz : ∀ i, c i ≠ z) :
    ∑ i : Fin n, (z / (c i - z)) * ∏ j ∈ Finset.univ.erase i, (c i / (c j - c i)) =
      ∏ i : Fin n, (z / (c i - z)) := by
  have hprod_ne : ∏ j : Fin n, (c j - z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hcz j)
  apply mul_right_cancel₀ hprod_ne
  have hlhs :
      (∑ i : Fin n, (z / (c i - z)) * ∏ j ∈ Finset.univ.erase i, (c i / (c j - c i))) *
        ∏ j : Fin n, (c j - z) =
      ∑ i : Fin n, z * (∏ j ∈ Finset.univ.erase i, (c j - z)) *
        (c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit : ∏ j : Fin n, (c j - z) =
        (c i - z) * ∏ j ∈ Finset.univ.erase i, (c j - z) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hprod_c : ∏ j ∈ Finset.univ.erase i, (c i / (c j - c i)) =
        c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
    have hcz_i : c i - z ≠ 0 := sub_ne_zero.mpr (hcz i)
    rw [hsplit, hprod_c]
    field_simp [hcz_i]
  have hrhs : (∏ i : Fin n, (z / (c i - z))) * ∏ j : Fin n, (c j - z) = z ^ n := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ i : Fin n, (z / (c i - z)) * (c i - z) = z := fun i ↦
      div_mul_cancel₀ z (sub_ne_zero.mpr (hcz i))
    simp [hterm]
  rw [hlhs, hrhs]
  let P : Polynomial K :=
    (∑ i : Fin n, Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
      Polynomial.C (c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i))) -
    Polynomial.X ^ n
  have hdeg : P.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦ ?_
    have hdeg_prod :
        (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)).natDegree ≤ n - 1 := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hterm_deg : ∀ j ∈ Finset.univ.erase i,
          (Polynomial.C (c j) - Polynomial.X).natDegree ≤ 1 := fun j _ ↦
        le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      calc ∑ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X).natDegree
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 :=
            Finset.sum_le_sum (f := fun j ↦ (Polynomial.C (c j) - Polynomial.X).natDegree)
              hterm_deg
        _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    simpa only [Polynomial.natDegree_C, add_zero] using
      le_trans (Polynomial.natDegree_mul_le) (by simp only [Polynomial.natDegree_X]; omega)
  have heval0 : P.eval 0 = 0 := by
    have hn0 : n ≠ 0 := by omega
    have hsum0 : (∑ i : Fin n,
        Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
          Polynomial.C (c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i))).eval 0 =
        ∑ i : Fin n,
          (Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
            Polynomial.C (c i ^ (n - 1) /
              ∏ j ∈ Finset.univ.erase i, (c j - c i))).eval 0 :=
      map_sum (Polynomial.evalRingHom 0) _ _
    simp only [P, Polynomial.eval_sub, hsum0, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
      Finset.sum_const_zero, Polynomial.eval_pow, zero_pow hn0, sub_self]
  have hevalc : ∀ k : Fin n, P.eval (c k) = 0 := fun k ↦ by
    have hsum_k :
        ∑ i : Fin n, c k * (∏ j ∈ Finset.univ.erase i, (c j - c k)) *
          (c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i)) =
        c k * (∏ j ∈ Finset.univ.erase k, (c j - c k)) *
          (c k ^ (n - 1) / ∏ j ∈ Finset.univ.erase k, (c j - c k)) := by
      refine Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
      have hk_mem : k ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      have h0 : ∏ j ∈ Finset.univ.erase i, (c j - c k) = 0 :=
        Finset.prod_eq_zero hk_mem (sub_self (c k))
      rw [h0, mul_zero, zero_mul]
    have hden_ne : ∏ j ∈ Finset.univ.erase k, (c j - c k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (hcinj h))
    have hsumc : (∑ i : Fin n,
        Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
          Polynomial.C (c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i))).eval (c k) =
        ∑ i : Fin n,
          (Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
            Polynomial.C (c i ^ (n - 1) /
              ∏ j ∈ Finset.univ.erase i, (c j - c i))).eval (c k) :=
      map_sum (Polynomial.evalRingHom (c k)) _ _
    simp only [P, Polynomial.eval_sub, hsumc, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_pow]
    rw [hsum_k, mul_assoc (c k), mul_div_cancel₀ _ hden_ne]
    calc c k * c k ^ (n - 1) - c k ^ n = c k ^ (1 + (n - 1)) - c k ^ n := by rw [pow_add, pow_one]
      _ = 0 := by rw [show 1 + (n - 1) = n by omega, sub_self]
  have hP0 : P = 0 := by
    by_contra hne
    classical
    let R : Finset K := insert 0 (Finset.univ.image c)
    have hsub : R ⊆ P.roots.toFinset := by
      intro r hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact heval0
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        exact hevalc k
    have hcardR : R.card = n + 1 := by
      have h0_notin : (0 : K) ∉ Finset.univ.image c := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun i ↦ hc0 i
      rw [Finset.card_insert_of_notMem h0_notin, Finset.card_image_of_injective _ hcinj,
        Finset.card_fin]
    have hcard_roots : R.card ≤ P.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P))
    omega
  have hz := congrArg (Polynomial.eval z) hP0
  have hsumz : (∑ i : Fin n,
      Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
        Polynomial.C (c i ^ (n - 1) / ∏ j ∈ Finset.univ.erase i, (c j - c i))).eval z =
      ∑ i : Fin n,
        (Polynomial.X * (∏ j ∈ Finset.univ.erase i, (Polynomial.C (c j) - Polynomial.X)) *
          Polynomial.C (c i ^ (n - 1) /
            ∏ j ∈ Finset.univ.erase i, (c j - c i))).eval z :=
    map_sum (Polynomial.evalRingHom z) _ _
  simp only [P, Polynomial.eval_sub, hsumz, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_zero] at hz
  exact sub_eq_zero.mp hz

/-- Finite-sum composition rule (`Prop 4.1` / `lem:Lemma`):
`ψ_{x, a·ψ_{y,b}}(z) + ψ_{y, b·ψ_{x,a}}(z) = ψ_{x,a}(z) * ψ_{y,b}(z)`. -/
theorem zetaGenFunFinite_sum_prod {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (x a : ι → K) (y b : κ → K) {z : K}
    (hx : ∀ p ∈ S, x p ≠ z) (hy : ∀ q ∈ T, y q ≠ z) (hxy : ∀ p ∈ S, ∀ q ∈ T, x p ≠ y q) :
    zetaGenFunFinite S x (fun p ↦ a p * zetaGenFunFinite T y b (x p)) z +
      zetaGenFunFinite T y (fun q ↦ b q * zetaGenFunFinite S x a (y q)) z =
      zetaGenFunFinite S x a z * zetaGenFunFinite T y b z := by
  simp only [zetaGenFunFinite_apply]
  calc (∑ p ∈ S, a p * (∑ q ∈ T, b q * (x p / (y q - x p))) * (z / (x p - z))) +
        ∑ q ∈ T, b q * (∑ p ∈ S, a p * (y q / (x p - y q))) * (z / (y q - z))
    _ = (∑ p ∈ S, ∑ q ∈ T, a p * (b q * (x p / (y q - x p))) * (z / (x p - z))) +
          ∑ p ∈ S, ∑ q ∈ T, b q * (a p * (y q / (x p - y q))) * (z / (y q - z)) := by
        congr 1
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
        · simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm (s := T) (t := S)]
    _ = ∑ p ∈ S, ∑ q ∈ T,
          (a p * (z / (x p - z))) * (b q * (z / (y q - z))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hid := sum_to_product_rat (hx p hp) (hy q hq) (hxy p hp q hq)
        calc a p * (b q * (x p / (y q - x p))) * (z / (x p - z)) +
              b q * (a p * (y q / (x p - y q))) * (z / (y q - z))
          _ = a p * b q * ((z / (y q - z)) * (y q / (x p - y q)) +
                (z / (x p - z)) * (x p / (y q - x p))) := by ring
          _ = a p * b q * ((z / (y q - z)) * (z / (x p - z))) := by rw [hid]
          _ = a p * (z / (x p - z)) * (b q * (z / (y q - z))) := by ring
    _ = (∑ p ∈ S, a p * (z / (x p - z))) * ∑ q ∈ T, b q * (z / (y q - z)) :=
        (Finset.sum_mul_sum _ _ _ _).symm

/-- Finite-sum $n$-fold generating-function product rule (`eq:psi`). -/
theorem zetaGenFunFinite_n_prod {n : ℕ} (hn : 1 ≤ n) {ι : Type*}
    (S : Fin n → Finset ι) (x a : Fin n → ι → K) {z : K}
    (hx0 : ∀ i, ∀ p ∈ S i, x i p ≠ 0) (hx_ne : ∀ i, ∀ p ∈ S i, x i p ≠ z)
    (hdisj : ∀ i j, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, x i p ≠ x j q) :
    ∑ i : Fin n,
      zetaGenFunFinite (S i) (x i)
        (fun p ↦ a i p * ∏ j ∈ Finset.univ.erase i, zetaGenFunFinite (S j) (x j) (a j) (x i p)) z =
      ∏ i : Fin n, zetaGenFunFinite (S i) (x i) (a i) z := by
  classical
  simp only [zetaGenFunFinite_apply]
  have hsingle : ∀ i : Fin n,
      ∑ q ∈ S i, a i q *
        (∏ j ∈ Finset.univ.erase i, ∑ r ∈ S j, a j r * (x i q / (x j r - x i q))) *
        (z / (x i q - z)) =
      ∑ p ∈ Fintype.piFinset S,
        (∏ j : Fin n, a j (p j)) *
          ((z / (x i (p i) - z)) *
            ∏ j ∈ Finset.univ.erase i, (x i (p i) / (x j (p j) - x i (p i)))) := by
    intro i
    have hstep1 : ∀ q ∈ S i,
        a i q * (∏ j ∈ Finset.univ.erase i, ∑ r ∈ S j, a j r * (x i q / (x j r - x i q))) *
          (z / (x i q - z)) =
        ∑ p ∈ Fintype.piFinset S,
          ∏ j : Fin n,
            if j = i then (if p j = q then a i q * (z / (x i q - z)) else 0)
            else a j (p j) * (x i q / (x j (p j) - x i q)) := by
      intro q hq
      have hfactor :
          a i q * (∏ j ∈ Finset.univ.erase i, ∑ r ∈ S j, a j r * (x i q / (x j r - x i q))) *
            (z / (x i q - z)) =
          ∏ j : Fin n, ∑ r ∈ S j,
            if j = i then (if r = q then a i q * (z / (x i q - z)) else 0)
            else a j r * (x i q / (x j r - x i q)) := by
        have hrest :
            (∏ j ∈ Finset.univ.erase i, ∑ r ∈ S j, a j r * (x i q / (x j r - x i q))) =
            ∏ j ∈ Finset.univ.erase i, ∑ r ∈ S j,
              if j = i then (if r = q then a i q * (z / (x i q - z)) else 0)
              else a j r * (x i q / (x j r - x i q)) := by
          refine Finset.prod_congr rfl fun j hj ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ite_eq_right (Finset.mem_erase.mp hj).1]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, Finset.sum_ite_eq', hq]
        rw [← hrest]
        ring
      rw [hfactor]
      exact Finset.prod_univ_sum S _
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Fintype.mem_piFinset] at hp
    rw [Finset.sum_eq_single (p i)]
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrem :
          ∏ j ∈ Finset.univ.erase i,
            (if j = i then (if p j = p i then a i (p i) * (z / (x i (p i) - z)) else 0)
            else a j (p j) * (x i (p i) / (x j (p j) - x i (p i)))) =
          (∏ j ∈ Finset.univ.erase i, a j (p j)) *
            (∏ j ∈ Finset.univ.erase i, x i (p i) / (x j (p j) - x i (p i))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      rw [hrem, ← Finset.mul_prod_erase Finset.univ (fun j ↦ a j (p j)) (Finset.mem_univ i)]
      ring
    · intro q _ hqi
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hqi.symm]
    · intro hnot; exact absurd (hp i) hnot
  simp_rw [hsingle]
  rw [← Finset.sum_comm]
  have hrhs :
      ∏ i : Fin n, ∑ q ∈ S i, a i q * (z / (x i q - z)) =
      ∑ p ∈ Fintype.piFinset S,
        (∏ j : Fin n, a j (p j)) * (∏ i : Fin n, (z / (x i (p i) - z))) := by
    rw [Finset.prod_univ_sum S]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Fintype.mem_piFinset] at hp
  rw [← Finset.mul_sum]
  congr 1
  refine partial_fraction_sum_to_prod hn (fun i ↦ hx0 i (p i) (hp i)) ?_ ?_
  · intro i j hij
    by_contra hne
    exact absurd hij (hdisj i j hne (p i) (hp i) (p j) (hp j))
  · exact fun i ↦ hx_ne i (p i) (hp i)

theorem geom_sum_two_terms {x y : K} {N : ℕ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    ∑ k ∈ Finset.Icc 1 N, (1 / x ^ k) * (1 / y ^ (N + 1 - k)) =
      1 / (y ^ N * (x - y)) - 1 / (x ^ N * (x - y)) := by
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hxN : x ^ N ≠ 0 := pow_ne_zero N hx0
  have hyN : y ^ N ≠ 0 := pow_ne_zero N hy0
  have hmul : (∑ k ∈ Finset.Icc 1 N, (1 / x ^ k) * (1 / y ^ (N + 1 - k))) *
      (x ^ N * y ^ N * (x - y)) = x ^ N - y ^ N := by
    rw [Finset.sum_mul]
    have hsplit : ∀ k ∈ Finset.Icc 1 N,
        (1 / x ^ k) * (1 / y ^ (N + 1 - k)) * (x ^ N * y ^ N * (x - y)) =
        x ^ (N - k) * y ^ (k - 1) * (x - y) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hkx : x ^ N = x ^ k * x ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk.2]
      have hky : y ^ N = y ^ (N + 1 - k) * y ^ (k - 1) := by
        rw [← pow_add, show N + 1 - k + (k - 1) = N by omega]
      rw [hkx, hky]
      field_simp [pow_ne_zero k hx0, pow_ne_zero (N + 1 - k) hy0]
    rw [Finset.sum_congr rfl hsplit]
    have hbij : ∑ k ∈ Finset.Icc 1 N, x ^ (N - k) * y ^ (k - 1) * (x - y) =
        ∑ k ∈ Finset.range N, (x ^ (N - 1 - k) * y ^ k * x - x ^ (N - 1 - k) * y ^ k * y) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        rw [show N - 1 - (k - 1) = N - k by omega]; ring
    rw [hbij]
    have hgeom := Commute.mul_geom_sum₂ (Commute.all x y) N
    rw [mul_comm, Finset.sum_mul] at hgeom
    calc ∑ k ∈ Finset.range N, (x ^ (N - 1 - k) * y ^ k * x - x ^ (N - 1 - k) * y ^ k * y)
      _ = ∑ k ∈ Finset.range N, (x ^ (N - 1 - k) * y ^ k * (x - y)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k ∈ Finset.range N, x ^ k * y ^ (N - 1 - k)) * (x - y) := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_bij (fun k _ ↦ N - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_range] at hk₁ hk₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            refine ⟨N - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k hk; rw [Finset.mem_range] at hk
            rw [show N - 1 - (N - 1 - k) = k by omega]
      _ = x ^ N - y ^ N := by
          rw [← hgeom]
          simp only [Finset.sum_mul]
  have hden : x ^ N * y ^ N * (x - y) ≠ 0 := by positivity
  calc ∑ k ∈ Finset.Icc 1 N, (1 / x ^ k) * (1 / y ^ (N + 1 - k))
    _ = ((∑ k ∈ Finset.Icc 1 N, (1 / x ^ k) * (1 / y ^ (N + 1 - k))) *
          (x ^ N * y ^ N * (x - y))) / (x ^ N * y ^ N * (x - y)) :=
        (mul_div_cancel_right₀ _ hden).symm
    _ = (x ^ N - y ^ N) / (x ^ N * y ^ N * (x - y)) := by rw [hmul]
    _ = 1 / (y ^ N * (x - y)) - 1 / (x ^ N * (x - y)) := by
        field_simp [hxN, hyN, hxy']

/-- Finite-sum two-fold Dirichlet convolution theorem (`eq:2terms` finite version). -/
theorem dirichletConv_finite_two {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (x a : ι → K) (y b : κ → K) {N : ℕ}
    (hx0 : ∀ p ∈ S, x p ≠ 0) (hy0 : ∀ q ∈ T, y q ≠ 0) (hxy : ∀ p ∈ S, ∀ q ∈ T, x p ≠ y q) :
    dirichletConv (dirichletFiniteSum S x a) (dirichletFiniteSum T y b) N =
      dirichletFiniteSum S x (fun p ↦ a p * zetaGenFunFinite T y b (x p)) (N + 1) +
        dirichletFiniteSum T y (fun q ↦ b q * zetaGenFunFinite S x a (y q)) (N + 1) := by
  simp only [dirichletConv_apply, dirichletFiniteSum_apply, zetaGenFunFinite_apply]
  calc ∑ k ∈ Finset.Icc 1 N, (∑ p ∈ S, a p / x p ^ k) * (∑ q ∈ T, b q / y q ^ (N + 1 - k))
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ S, ∑ q ∈ T,
          (a p * b q) * ((1 / x p ^ k) * (1 / y q ^ (N + 1 - k))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p ∈ S, ∑ q ∈ T, (a p * b q) *
          ∑ k ∈ Finset.Icc 1 N, (1 / x p ^ k) * (1 / y q ^ (N + 1 - k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ p ∈ S, ∑ q ∈ T,
          (a p * (b q * (x p / (y q - x p))) / x p ^ (N + 1) +
           b q * (a p * (y q / (x p - y q))) / y q ^ (N + 1)) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        rw [geom_sum_two_terms (hx0 p hp) (hy0 q hq) (hxy p hp q hq)]
        have hp0 := hx0 p hp
        have hq0 := hy0 q hq
        have hpq : x p - y q ≠ 0 := sub_ne_zero.mpr (hxy p hp q hq)
        have hqp : y q - x p ≠ 0 := sub_ne_zero.mpr (hxy p hp q hq).symm
        field_simp [hp0, hq0, hpq, hqp]
        ring
    _ = (∑ p ∈ S, a p * (∑ q ∈ T, b q * (x p / (y q - x p))) / x p ^ (N + 1)) +
          ∑ q ∈ T, b q * (∑ p ∈ S, a p * (y q / (x p - y q))) / y q ^ (N + 1) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Finite-sum $n$-fold Dirichlet convolution theorem (`main_theorem` finite version). -/
theorem iteratedDirichletConv_finite {n : ℕ} (hn : 2 ≤ n) {ι : Type*}
    (S : Fin n → Finset ι) (x a : Fin n → ι → K) (N : ℕ)
    (hx0 : ∀ i, ∀ p ∈ S i, x i p ≠ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, x i p ≠ x j q) :
    iteratedDirichletConv n (fun i ↦ dirichletFiniteSum (S i) (x i) (a i)) N =
      ∑ i : Fin n,
        dirichletFiniteSum (S i) (x i)
          (fun p ↦ a i p *
            ∏ j ∈ Finset.univ.erase i, zetaGenFunFinite (S j) (x j) (a j) (x i p))
          (N + 1) := by
  classical
  induction n, hn using Nat.le_induction generalizing N with
  | base =>
    rw [iteratedDirichletConv_two]
    rw [dirichletConv_finite_two (S 0) (S 1) (x 0) (a 0) (x 1) (a 1) (hx0 0) (hx0 1)
      (hdisj 0 1 (by decide))]
    rw [Fin.sum_univ_two]
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp [h0, h1]
  | succ k hk ih =>
    rw [iteratedDirichletConv_succ hk]
    have hinner :
        (fun m ↦ if m = 0 then (0 : K) else
          iteratedDirichletConv k (fun i ↦ dirichletFiniteSum (S i.castSucc) (x i.castSucc)
            (a i.castSucc)) (m - 1)) =
        fun m ↦ if m = 0 then 0 else
          ∑ i : Fin k,
            dirichletFiniteSum (S i.castSucc) (x i.castSucc)
              (fun p ↦ a i.castSucc p *
                ∏ j ∈ Finset.univ.erase i,
                  zetaGenFunFinite (S j.castSucc) (x j.castSucc) (a j.castSucc) (x i.castSucc p))
              m := by
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [ite_eq_right hm.ne', ite_eq_right hm.ne']
        have hih := ih (fun i ↦ S i.castSucc) (fun i ↦ x i.castSucc) (fun i ↦ a i.castSucc)
          (m - 1) (fun i ↦ hx0 i.castSucc)
          (fun i j hij ↦ hdisj i.castSucc j.castSucc (Fin.castSucc_injective k |>.ne hij))
        simpa [Nat.sub_add_cancel hm] using hih
    have hconv_eq :
        dirichletConv (dirichletFiniteSum (S (Fin.last k)) (x (Fin.last k)) (a (Fin.last k)))
          (fun m ↦ if m = 0 then (0 : K) else
            iteratedDirichletConv k (fun i ↦ dirichletFiniteSum (S i.castSucc) (x i.castSucc)
              (a i.castSucc)) (m - 1)) N =
        ∑ i : Fin k,
          dirichletConv (dirichletFiniteSum (S (Fin.last k)) (x (Fin.last k)) (a (Fin.last k)))
            (dirichletFiniteSum (S i.castSucc) (x i.castSucc)
              (fun p ↦ a i.castSucc p *
                ∏ j ∈ Finset.univ.erase i,
                  zetaGenFunFinite (S j.castSucc) (x j.castSucc) (a j.castSucc)
                    (x i.castSucc p))) N := by
      rw [hinner, ← dirichletConv_sum_right]
      simp only [dirichletConv_apply]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [ite_eq_right (by omega : N + 1 - m ≠ 0)]
    rw [hconv_eq]
    have hstep :
        ∑ i : Fin k,
          dirichletConv (dirichletFiniteSum (S (Fin.last k)) (x (Fin.last k)) (a (Fin.last k)))
            (dirichletFiniteSum (S i.castSucc) (x i.castSucc)
              (fun p ↦ a i.castSucc p *
                ∏ j ∈ Finset.univ.erase i,
                  zetaGenFunFinite (S j.castSucc) (x j.castSucc) (a j.castSucc)
                    (x i.castSucc p))) N =
        ∑ i : Fin k,
          (dirichletFiniteSum (S (Fin.last k)) (x (Fin.last k))
            (fun p ↦ a (Fin.last k) p *
              zetaGenFunFinite (S i.castSucc) (x i.castSucc)
                (fun q ↦ a i.castSucc q *
                  ∏ j ∈ Finset.univ.erase i,
                    zetaGenFunFinite (S j.castSucc) (x j.castSucc) (a j.castSucc)
                      (x i.castSucc q)) (x (Fin.last k) p)) (N + 1) +
           dirichletFiniteSum (S i.castSucc) (x i.castSucc)
            (fun q ↦ a i.castSucc q *
              (∏ j ∈ Finset.univ.erase i,
                zetaGenFunFinite (S j.castSucc) (x j.castSucc) (a j.castSucc) (x i.castSucc q)) *
              zetaGenFunFinite (S (Fin.last k)) (x (Fin.last k)) (a (Fin.last k))
                (x i.castSucc q)) (N + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dirichletConv_finite_two _ _ _ _ _ _ (hx0 (Fin.last k)) (hx0 i.castSucc)
        (fun p hp q hq ↦ hdisj (Fin.last k) i.castSucc (Fin.castSucc_lt_last i).ne' p hp q hq)]
    rw [hstep, Finset.sum_add_distrib, Fin.sum_univ_castSucc, add_comm]
    congr 1
    · simp only [dirichletFiniteSum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      have herase : Finset.univ.erase i.castSucc =
          insert (Fin.last k) ((Finset.univ.erase i).image Fin.castSucc) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [(Fin.castSucc_lt_last i).ne']
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_image, ne_eq, Fin.castSucc_inj]
          constructor
          · intro hji; right; exact ⟨j', hji, rfl⟩
          · rintro (h | ⟨j'', hj'', hjj⟩)
            · exact absurd h (Fin.castSucc_lt_last _).ne
            · subst hjj; exact hj''
      have hnotin : Fin.last k ∉ (Finset.univ.erase i).image Fin.castSucc := by
        intro h
        simp only [Finset.mem_image, Fin.ext_iff] at h
        rcases h with ⟨j, _, hj⟩
        exact (Fin.castSucc_lt_last j).ne (Fin.ext hj)
      rw [herase, Finset.prod_insert hnotin, Finset.prod_image (fun _ _ _ _ h ↦
        Fin.castSucc_injective k h), mul_comm (zetaGenFunFinite (S (Fin.last k)) _ _ _),
        ← mul_assoc]
    · simp only [dirichletFiniteSum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.sum_div, ← Finset.mul_sum]
      congr 2
      have hprod := zetaGenFunFinite_n_prod (by omega : 1 ≤ k) (fun i ↦ S i.castSucc)
        (fun i ↦ x i.castSucc) (fun i ↦ a i.castSucc) (z := x (Fin.last k) p)
        (fun i ↦ hx0 i.castSucc)
        (fun i q hq ↦ hdisj i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne q hq p hp)
        (fun i j hij ↦ hdisj i.castSucc j.castSucc (Fin.castSucc_injective k |>.ne hij))
      rw [hprod]
      have herase : Finset.univ.erase (Fin.last k) = Finset.univ.image Fin.castSucc := by
        ext j
        refine Fin.lastCases (by simp) (fun j' ↦ ?_) j
        simp [(Fin.castSucc_lt_last j').ne]
      rw [herase, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h)]

/-- Finite-sum three-fold Dirichlet convolution theorem (`eq:3terms` finite version). -/
theorem dirichletConv_finite_three {ι₁ ι₂ ι₃ : Type*}
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (S₃ : Finset ι₃)
    (x a : ι₁ → K) (y b : ι₂ → K) (z c : ι₃ → K) (N : ℕ)
    (hx0 : ∀ p ∈ S₁, x p ≠ 0) (hy0 : ∀ q ∈ S₂, y q ≠ 0) (hz0 : ∀ r ∈ S₃, z r ≠ 0)
    (hxy : ∀ p ∈ S₁, ∀ q ∈ S₂, x p ≠ y q)
    (hxz : ∀ p ∈ S₁, ∀ r ∈ S₃, x p ≠ z r)
    (hyz : ∀ q ∈ S₂, ∀ r ∈ S₃, y q ≠ z r) :
    dirichletConv (dirichletFiniteSum S₃ z c)
        (fun m ↦ if m = 0 then 0 else
          dirichletConv (dirichletFiniteSum S₂ y b) (dirichletFiniteSum S₁ x a) (m - 1)) N =
      dirichletFiniteSum S₁ x
          (fun p ↦ a p * zetaGenFunFinite S₂ y b (x p) * zetaGenFunFinite S₃ z c (x p)) (N + 1) +
        dirichletFiniteSum S₂ y
          (fun q ↦ b q * zetaGenFunFinite S₁ x a (y q) * zetaGenFunFinite S₃ z c (y q)) (N + 1) +
        dirichletFiniteSum S₃ z
          (fun r ↦ c r * zetaGenFunFinite S₁ x a (z r) *
            zetaGenFunFinite S₂ y b (z r)) (N + 1) := by
  have h12 : ∀ m,
      (if m = 0 then (0 : K) else
        dirichletConv (dirichletFiniteSum S₂ y b) (dirichletFiniteSum S₁ x a) (m - 1)) =
      if m = 0 then 0 else
        dirichletFiniteSum S₁ x (fun p ↦ a p * zetaGenFunFinite S₂ y b (x p)) m +
          dirichletFiniteSum S₂ y (fun q ↦ b q * zetaGenFunFinite S₁ x a (y q)) m := fun m ↦ by
    rcases m with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simpa [add_comm] using
        dirichletConv_finite_two S₂ S₁ y b x a hy0 hx0
          (fun q hq p hp ↦ (hxy p hp q hq).symm)
  have hconv_eq :
      dirichletConv (dirichletFiniteSum S₃ z c)
          (fun m ↦ if m = 0 then 0 else
            dirichletConv (dirichletFiniteSum S₂ y b) (dirichletFiniteSum S₁ x a) (m - 1)) N =
      dirichletConv (dirichletFiniteSum S₃ z c)
          (dirichletFiniteSum S₁ x (fun p ↦ a p * zetaGenFunFinite S₂ y b (x p))) N +
        dirichletConv (dirichletFiniteSum S₃ z c)
          (dirichletFiniteSum S₂ y (fun q ↦ b q * zetaGenFunFinite S₁ x a (y q))) N := by
    rw [← dirichletConv_add_right]
    rw [dirichletConv_apply (dirichletFiniteSum S₃ z c),
      dirichletConv_apply (dirichletFiniteSum S₃ z c)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [h12 (N + 1 - k), ite_eq_right (by omega : N + 1 - k ≠ 0), Pi.add_apply]
  rw [hconv_eq,
    dirichletConv_finite_two S₃ S₁ z c x _ hz0 hx0 (fun r hr p hp ↦ (hxz p hp r hr).symm),
    dirichletConv_finite_two S₃ S₂ z c y _ hz0 hy0 (fun r hr q hq ↦ (hyz q hq r hr).symm)]
  have hcomp :
      dirichletFiniteSum S₃ z (fun r ↦ c r * zetaGenFunFinite S₁ x
          (fun p ↦ a p * zetaGenFunFinite S₂ y b (x p)) (z r)) (N + 1) +
        dirichletFiniteSum S₃ z (fun r ↦ c r * zetaGenFunFinite S₂ y
          (fun q ↦ b q * zetaGenFunFinite S₁ x a (y q)) (z r)) (N + 1) =
      dirichletFiniteSum S₃ z
        (fun r ↦ c r * zetaGenFunFinite S₁ x a (z r) * zetaGenFunFinite S₂ y b (z r)) (N + 1) := by
    simp only [dirichletFiniteSum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hsp := zetaGenFunFinite_sum_prod S₁ S₂ x a y b (fun p hp ↦ hxz p hp r hr)
      (fun q hq ↦ hyz q hq r hr) hxy
    rw [← add_div, ← mul_add, hsp, mul_assoc]
  rw [add_add_add_comm, hcomp, add_comm]

end FiniteAlgebra

end Papers.arxiv_2107_06457
