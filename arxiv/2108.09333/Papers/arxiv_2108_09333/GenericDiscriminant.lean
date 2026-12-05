module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2108_09333.GenericDynatomic

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Resultant Helpers and Generic Iterate Discriminant Non-Vanishing

This module exposes resultant base-change and discriminant-separability equivalences together with
the non-vanishing discriminant of $f^{m+n}(x) - f^m(x)$ for the generic degree-$k$ polynomial
over $K(a_0, \dots, a_k)$ (Lemma 2.13 of Doyle–Fili–Hyde, `arXiv:2108.09333v1`).

## Main declarations
- `Papers.arxiv_2108_09333.map_resultant`
- `Papers.arxiv_2108_09333.separable_of_discr_ne_zero`
- `Papers.arxiv_2108_09333.discr_ne_zero_of_separable`
- `Papers.arxiv_2108_09333.genericPoly_iterate_sub_discr_ne_zero`
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

lemma map_resultant {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P Q : A[X]) (m n : ℕ) :
    (P.map φ).resultant (Q.map φ) m n = φ (P.resultant Q m n) := by
  simp only [Polynomial.resultant]
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.sylvester, Polynomial.sylvester,
    Matrix.of_apply, Matrix.of_apply]
  cases j using Fin.addCases <;> simp [Polynomial.coeff_map, apply_ite φ]

lemma separable_of_discr_ne_zero {F : Type*} [Field F] {P : F[X]}
    (hdeg : 0 < P.degree) (hdiscr : P.discr ≠ 0) : P.Separable := by
  have hres := Polynomial.resultant_deriv hdeg
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_degree_gt hdeg
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hsign : ((-1 : F) ^ (P.natDegree * (P.natDegree - 1) / 2)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hres0 : Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) ≠ 0 := by
    rw [hres]
    exact mul_ne_zero (mul_ne_zero hsign hlc) hdiscr
  have hres0' : Polynomial.resultant P P.derivative ≠ 0 := by
    have hderiv_deg : P.derivative.natDegree ≤ P.natDegree - 1 :=
      Polynomial.natDegree_derivative_le P
    by_contra h0
    have h_eq : Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) =
        P.leadingCoeff ^ ((P.natDegree - 1) - P.derivative.natDegree) *
          Polynomial.resultant P P.derivative := by
      have hadd := Polynomial.resultant_add_right_deg P P.derivative P.natDegree
        P.derivative.natDegree ((P.natDegree - 1) - P.derivative.natDegree) le_rfl
      rw [Nat.add_sub_of_le hderiv_deg] at hadd
      exact hadd
    rw [h_eq, h0, mul_zero] at hres0
    exact hres0 rfl
  by_contra hsep
  exact hres0' (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hP0, hsep⟩)

lemma discr_ne_zero_of_separable {F : Type*} [Field F] {P : F[X]}
    (hdeg : 0 < P.degree) (hderiv : P.derivative.natDegree = P.natDegree - 1)
    (hsep : P.Separable) : P.discr ≠ 0 := by
  have hres0 : Polynomial.resultant P P.derivative ≠ 0 := by
    intro h0
    exact (Polynomial.resultant_eq_zero_iff.mp h0).2 hsep
  have hres := Polynomial.resultant_deriv hdeg
  rw [← hderiv] at hres
  intro hd0
  rw [hd0, mul_zero] at hres
  exact hres0 hres

/-- Non-vanishing discriminant of `f^{m+n}(x) - f^m(x)` for the generic degree-`k` polynomial
over any field `K` (Lemma 2.13). -/
theorem genericPoly_iterate_sub_discr_ne_zero {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let R := MvPolynomial (Fin (k + 1)) K
    let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    (fL.polyIterate (m + n) - fL.polyIterate m).discr ≠ 0 := by
  dsimp only
  have hsep := genericPoly_iterate_sub_separable (K := K) hk m hn
  dsimp only at hsep
  set P := ((genericPoly K k).map
    (algebraMap (MvPolynomial (Fin (k + 1)) K) (FractionRing (MvPolynomial (Fin (k + 1)) K))))
  set G := P.polyIterate (m + n) - P.polyIterate m
  have hP_deg : P.natDegree = k := by
    dsimp only [P]
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _),
      natDegree_genericPoly]
  have hG_deg : G.natDegree = k ^ (m + n) := by
    dsimp only [G]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_polyIterate, hP_deg]
    · rw [Polynomial.natDegree_polyIterate, Polynomial.natDegree_polyIterate, hP_deg]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hG_pos : 0 < G.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
      simp [h0] at hG_deg
      have : 0 < k ^ (m + n) := Nat.pow_pos (by omega)
      omega), hG_deg]
    exact WithBot.coe_lt_coe.mpr (Nat.pow_pos (by omega))
  have hres0 : Polynomial.resultant G G.derivative ≠ 0 :=
    fun h0 ↦ (Polynomial.resultant_eq_zero_iff.mp h0).2 hsep
  have hderiv_deg : G.derivative.natDegree ≤ G.natDegree - 1 :=
    Polynomial.natDegree_derivative_le G
  have h_eq : Polynomial.resultant G G.derivative G.natDegree (G.natDegree - 1) =
      G.leadingCoeff ^ ((G.natDegree - 1) - G.derivative.natDegree) *
        Polynomial.resultant G G.derivative := by
    have hadd := Polynomial.resultant_add_right_deg G G.derivative G.natDegree
      G.derivative.natDegree ((G.natDegree - 1) - G.derivative.natDegree) le_rfl
    rw [Nat.add_sub_of_le hderiv_deg] at hadd
    exact hadd
  have hres_deg_ne : Polynomial.resultant G G.derivative G.natDegree (G.natDegree - 1) ≠ 0 := by
    rw [h_eq]
    exact mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_degree_gt hG_pos))) hres0
  have hres := Polynomial.resultant_deriv hG_pos
  intro hd0
  rw [hd0, mul_zero] at hres
  exact hres_deg_ne hres

end Papers.arxiv_2108_09333
