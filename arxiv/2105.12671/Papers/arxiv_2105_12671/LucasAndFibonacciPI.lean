module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candice Marshall, Asamoah Nkwanta,
   "Constructing Pseudo-involutions in the Riordan Group", arXiv:2105.12671,
   https://arxiv.org/abs/2105.12671. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import Papers.arxiv_2105_12671.Defs

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Lucas and Convolved Fibonacci Pseudo-Involutions

This module formalizes Section 5 of Marshall and Nkwanta (`arXiv:2105.12671`), covering:

- **Theorem 22 and the `g₀ = ±1` remark**: unique construction of the companion series `f(z)` making
  `(g(z), f(z))` a pseudo-involution when `g₀ = ±1` and `g₁ ≠ 0`.
- **Example 23 (Lucas pseudo-involution)**: explicit construction from the modified Lucas generating
  function, verification of the displayed 9×9 lower-triangular entries, first 8 terms of the `A`-
  and `Z`-sequences, and infinitude of both sequences.
- **Proposition 24**: closure of pseudo-involutions under taking natural and integer powers of `g`.
- **Convolved Fibonacci pseudo-involution**: explicit construction for `g(z) = (1 - z - z²)⁻ⁿ`,
  verification of the `n = 2` 9×9 entries, first 8 terms and infinitude of its `A`- and
  `Z`-sequences, and equality of its `A`-sequence with the `n = 1` Fibonacci pseudo-involution.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2105_12671

open Combinatorics PowerSeries
open scoped BigOperators Polynomial

/-! ### Private Algebraic, Truncation, and Irrationality Helpers -/

private theorem isPseudoInvolution_iff_series {R : Type*} [CommRing R] {D : RiordanArray R} :
    IsPseudoInvolution D ↔ D.g * D.g.subst (-D.f) = 1 ∧ (-D.f).subst (-D.f) = X := by
  rw [isPseudoInvolution_iff, RiordanArray.ext_iff, RiordanArray.one_g, RiordanArray.one_f,
    RiordanArray.mul_g (D * signMatrix R), RiordanArray.mul_f (D * signMatrix R),
    mul_signMatrix_g, mul_signMatrix_f]

private theorem inv_of_isPseudoInvolution {R : Type*} [CommRing R] {D : RiordanArray R}
    (hD : IsPseudoInvolution D) :
    (D⁻¹).g = D.g.subst (-X) ∧ (D⁻¹).f = -(D.f.subst (-X)) := by
  have hinv : D⁻¹ = signMatrix R * D * signMatrix R :=
    inv_eq_of_mul_eq_one_right (by simpa [mul_assoc] using isPseudoInvolution_iff.mp hD)
  rw [hinv]
  exact ⟨by rw [mul_signMatrix_g, signMatrix_mul_g], by rw [mul_signMatrix_f, signMatrix_mul_f]⟩

private theorem X_mul_shift_eq_self {R : Type*} [CommRing R] {φ : R⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) : X * PowerSeries.shift φ = φ := by
  ext n; cases n with
  | zero => simp [hφ]
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_shift]

private theorem zSeries_mul_inv_f_eq_one_sub_inv_g {R : Type*} [CommRing R]
    (D : RiordanArray R) (hD : D.IsNormalized) : D.zSeries hD * (D⁻¹).f = 1 - (D⁻¹).g := by
  have h0g : PowerSeries.constantCoeff (1 - (D⁻¹).g) = 0 := by
    simp [RiordanArray.isNormalized_iff.mp hD.inv]
  have h := congrArg (fun u ↦ X * u) (D.zSeries_mul_shift_inv_f hD)
  rw [← mul_assoc, mul_comm X (D.zSeries hD), mul_assoc,
    X_mul_shift_eq_self (D⁻¹).constantCoeff_f, X_mul_shift_eq_self h0g] at h
  exact h

private theorem ringInverse_ringInverse {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : IsUnit (PowerSeries.constantCoeff u)) : Ring.inverse (Ring.inverse u) = u := by
  have hunit : IsUnit (Ring.inverse u) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_ringInverse hu)
  exact hunit.mul_left_cancel
    ((Ring.mul_inverse_cancel _ hunit).trans (ringInverse_mul_of_isUnit_constantCoeff hu).symm)

private def convMul (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

private def convPow (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => convMul (convPow a k) a n

private noncomputable def intPoly (l : List ℤ) : ℂ⟦X⟧ :=
  ∑ i ∈ Finset.range l.length, PowerSeries.C (l.getD i 0 : ℂ) * X ^ i

private theorem coeff_intPoly (l : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (intPoly l) = (l.getD n 0 : ℂ) := by
  rw [intPoly, map_sum]
  by_cases h : n < l.length
  · rw [Finset.sum_eq_single n]
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    · intro b _ hbn
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun hn ↦ absurd hn.symm hbn)]
    · intro hn; exact absurd (Finset.mem_range.mpr h) hn
  · rw [Finset.sum_eq_zero, List.getD, List.getElem?_eq_none (not_lt.mp h), Option.getD_none,
      Int.cast_zero]
    intro b hb
    have hbn : n ≠ b := by have := Finset.mem_range.mp hb; omega
    rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun hn ↦ absurd hn hbn)]

private theorem coeff_mul_eq_convMul {F G : ℂ⟦X⟧} {a b : ℕ → ℤ} {n : ℕ}
    (hF : ∀ m ≤ n, PowerSeries.coeff m F = (a m : ℂ))
    (hG : ∀ m ≤ n, PowerSeries.coeff m G = (b m : ℂ)) :
    PowerSeries.coeff n (F * G) = (convMul a b n : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convMul,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hF i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), hG (n - i) (Nat.sub_le n i),
    Int.cast_mul]

private theorem coeff_pow_eq_convPow {F : ℂ⟦X⟧} {a : ℕ → ℤ} {n : ℕ}
    (hF : ∀ m ≤ n, PowerSeries.coeff m F = (a m : ℂ)) :
    ∀ k m, m ≤ n → PowerSeries.coeff m (F ^ k) = (convPow a k m : ℂ)
  | 0, m, _ => by simp only [pow_zero, convPow, PowerSeries.coeff_one]; split_ifs <;> simp
  | k + 1, m, hm => by
    rw [pow_succ, convPow]
    exact coeff_mul_eq_convMul
      (fun j hj ↦ coeff_pow_eq_convPow hF k j (le_trans hj hm))
      (fun j hj ↦ hF j (le_trans hj hm))

private theorem coeff_eq_of_quad {N : ℕ} {a b c p : List ℤ} {f : ℂ⟦X⟧}
    (hquad : intPoly a * f ^ 2 + intPoly b * f + intPoly c = 0)
    (hp : ∀ n : Fin N,
      convMul (fun k ↦ a.getD k 0) (convMul (fun k ↦ p.getD k 0) (fun k ↦ p.getD k 0)) n.1 +
        convMul (fun k ↦ b.getD k 0) (fun k ↦ p.getD k 0) n.1 + c.getD n.1 0 = 0)
    (h0 : PowerSeries.coeff 0 f = (p.getD 0 0 : ℂ))
    (hu : a.getD 0 0 * (p.getD 0 0 + p.getD 0 0) + b.getD 0 0 ≠ 0) :
    ∀ n < N, PowerSeries.coeff n f = (p.getD n 0 : ℂ) := by
  let P : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (p.getD n 0 : ℂ)
  have hP : ∀ m, PowerSeries.coeff m P = (p.getD m 0 : ℂ) := fun m ↦ PowerSeries.coeff_mk m _
  have hPquad : ∀ n < N,
      PowerSeries.coeff n (intPoly a * P ^ 2 + intPoly b * P + intPoly c) = 0 := by
    intro n hn
    rw [map_add, map_add, sq,
      coeff_mul_eq_convMul (fun m _ ↦ coeff_intPoly a m)
        (fun m _ ↦ coeff_mul_eq_convMul (fun j _ ↦ hP j) (fun j _ ↦ hP j)),
      coeff_mul_eq_convMul (fun m _ ↦ coeff_intPoly b m) (fun m _ ↦ hP m), coeff_intPoly]
    simpa [Int.cast_add] using congrArg (Int.cast (R := ℂ)) (hp ⟨n, hn⟩)
  let U : ℂ⟦X⟧ := intPoly a * (f + P) + intPoly b
  have hU0 : PowerSeries.coeff 0 U ≠ 0 := by
    have h0mul : PowerSeries.coeff 0 (intPoly a * (f + P)) =
        PowerSeries.coeff 0 (intPoly a) * (PowerSeries.coeff 0 f + PowerSeries.coeff 0 P) := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [show U = intPoly a * (f + P) + intPoly b from rfl, map_add, h0mul, coeff_intPoly,
      coeff_intPoly, h0, hP 0]
    exact_mod_cast hu
  have hprod : ∀ n < N, PowerSeries.coeff n (U * (f - P)) = 0 := by
    intro n hn
    have halg : U * (f - P) = (intPoly a * f ^ 2 + intPoly b * f + intPoly c) -
        (intPoly a * P ^ 2 + intPoly b * P + intPoly c) := by dsimp only [U]; ring
    rw [halg, hquad, zero_sub, map_neg, hPquad n hn, neg_zero]
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hc := hprod n hn
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at hc
    have hrest : ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) U * PowerSeries.coeff (n - (k + 1)) (f - P) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : n - (k + 1) < n := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, ih (n - (k + 1)) hlt (lt_trans hlt hn), hP, sub_self, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, map_sub, hP] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hU0)

private theorem finite_support_imp_eq_poly {F : ℂ⟦X⟧}
    (hfin : ¬ Set.Infinite {j : ℕ | PowerSeries.coeff j F ≠ 0}) :
    ∃ p : ℂ[X], (p : ℂ⟦X⟧) = F := by
  have hf : Set.Finite {j : ℕ | PowerSeries.coeff j F ≠ 0} := Set.not_infinite.mp hfin
  refine ⟨PowerSeries.trunc (hf.toFinset.sup id + 1) F, ?_⟩
  ext n; rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · symm; by_contra hne
    have hle : n ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hne)
    omega

private theorem not_isSquare_quartic (c₁ c₂ c₃ c₄ : ℤ) (hc₄ : (c₄ : ℂ) ≠ 0)
    (hdisc : (4 * (c₂ : ℂ) - (c₁ : ℂ) ^ 2) ^ 2 ≠ 64 * (c₄ : ℂ)) :
    ¬ ∃ r : ℂ[X], r ^ 2 =
        1 + (c₁ : ℂ[X]) * Polynomial.X + (c₂ : ℂ[X]) * Polynomial.X ^ 2 +
        (c₃ : ℂ[X]) * Polynomial.X ^ 3 + (c₄ : ℂ[X]) * Polynomial.X ^ 4 := by
  rintro ⟨r, hr⟩
  let Q : ℂ[X] := 1 + Polynomial.C (c₁ : ℂ) * Polynomial.X +
    Polynomial.C (c₂ : ℂ) * Polynomial.X ^ 2 + Polynomial.C (c₃ : ℂ) * Polynomial.X ^ 3 +
    Polynomial.C (c₄ : ℂ) * Polynomial.X ^ 4
  have hr' : r ^ 2 = Q := by simpa [Q, Polynomial.map_intCast] using hr
  have hQdeg : Q.natDegree = 4 := by
    have hlt : (1 + Polynomial.C (c₁ : ℂ) * Polynomial.X +
        Polynomial.C (c₂ : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (c₃ : ℂ) * Polynomial.X ^ 3 : ℂ[X]).natDegree <
        (Polynomial.C (c₄ : ℂ) * Polynomial.X ^ 4 : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_C_mul_X_pow 4 (c₄ : ℂ) hc₄]; compute_degree!
    rw [show Q = _ + Polynomial.C (c₄ : ℂ) * Polynomial.X ^ 4 from rfl,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X_pow 4 (c₄ : ℂ) hc₄]
  have hrdeg : r.natDegree = 2 := by
    have h2 := congrArg Polynomial.natDegree hr'
    rw [Polynomial.natDegree_pow, hQdeg] at h2; omega
  have hr_gt2 : ∀ k > 2, r.coeff k = 0 := fun k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff : ∀ n, (r ^ 2).coeff n = Q.coeff n := fun n ↦ congrArg (fun p ↦ p.coeff n) hr'
  have hc0 := hcoeff 0; have hc1 := hcoeff 1; have hc2 := hcoeff 2; have hc4 := hcoeff 4
  simp only [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.sub_self, hr_gt2 3 (by omega), hr_gt2 4 (by omega), zero_mul, mul_zero, add_zero]
    at hc0 hc1 hc2 hc4
  norm_num at hc2 hc4
  rw [show Q.coeff 0 = 1 by
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_one]; norm_num] at hc0
  rw [show Q.coeff 1 = (c₁ : ℂ) by
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_one]; norm_num] at hc1
  rw [show Q.coeff 2 = (c₂ : ℂ) by
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_one]; norm_num] at hc2
  rw [show Q.coeff 4 = (c₄ : ℂ) by
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_one]; norm_num] at hc4
  apply hdisc
  have hb : 4 * r.coeff 1 ^ 2 = (c₁ : ℂ) ^ 2 := by
    linear_combination -4 * r.coeff 1 ^ 2 * hc0 + (2 * r.coeff 0 * r.coeff 1 + (c₁ : ℂ)) * hc1
  have hac : 8 * r.coeff 0 * r.coeff 2 = 4 * (c₂ : ℂ) - (c₁ : ℂ) ^ 2 := by
    linear_combination 4 * hc2 - hb
  linear_combination -(8 * r.coeff 0 * r.coeff 2 + 4 * (c₂ : ℂ) - (c₁ : ℂ) ^ 2) * hac +
    64 * r.coeff 2 ^ 2 * hc0 + 64 * hc4

/-! ### 1. Theorem 22 and the `g₀ = ±1` Remark (`main.tex:273–277, 374`) -/

private theorem isUnit_coeff_one_sub_one {g : ℂ⟦X⟧} (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    IsUnit (PowerSeries.coeff 1 (g - 1)) := by
  rw [isUnit_iff_ne_zero, map_sub, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), sub_zero]
  exact hg1

/-- The unique companion series `f(z) = -\bar{G}(-G(z)/g(z))` from Theorem 22, where
`G(z) = g(z) - 1`. -/
noncomputable def theorem22F (g : ℂ⟦X⟧) (hg1 : PowerSeries.coeff 1 g ≠ 0) : ℂ⟦X⟧ :=
  -(((g - 1).substInvOfIsUnit (isUnit_coeff_one_sub_one hg1)).subst (-(g - 1) * Ring.inverse g))

/-- Unfolding identity for `theorem22F`. -/
theorem theorem22F_def (g : ℂ⟦X⟧) (hg1 : PowerSeries.coeff 1 g ≠ 0)
    (hG1 : IsUnit (PowerSeries.coeff 1 (g - 1))) :
    theorem22F g hg1 = -(((g - 1).substInvOfIsUnit hG1).subst (-(g - 1) * Ring.inverse g)) := by
  rfl

private theorem neg_sub_one_mul_inverse_eq {g : ℂ⟦X⟧} (hg0 : PowerSeries.constantCoeff g = 1) :
    -(g - 1) * Ring.inverse g = Ring.inverse g - 1 := by
  have hu : IsUnit (PowerSeries.constantCoeff g) := by rw [hg0]; exact isUnit_one
  linear_combination -mul_ringInverse_of_isUnit_constantCoeff hu

/-- `theorem22F g hg1` has vanishing constant coefficient when `g(0) = 1`. -/
theorem constantCoeff_theorem22F {g : ℂ⟦X⟧} (hg0 : PowerSeries.constantCoeff g = 1)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    PowerSeries.constantCoeff (theorem22F g hg1) = 0 := by
  have hu : IsUnit (PowerSeries.constantCoeff g) := by rw [hg0]; exact isUnit_one
  have hw0 : PowerSeries.constantCoeff (-(g - 1) * Ring.inverse g) = 0 := by
    rw [neg_sub_one_mul_inverse_eq hg0, map_sub, constantCoeff_ringInverse hu, hg0,
      Ring.inverse_one, map_one, sub_self]
  rw [theorem22F_def g hg1 (isUnit_coeff_one_sub_one hg1), map_neg, constantCoeff_subst_eq hw0,
    PowerSeries.constantCoeff_substInvOfIsUnit, neg_zero]

/-- `theorem22F g hg1` has linear coefficient `1` when `g(0) = 1`. -/
theorem coeff_one_theorem22F {g : ℂ⟦X⟧} (hg0 : PowerSeries.constantCoeff g = 1)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    PowerSeries.coeff 1 (theorem22F g hg1) = 1 := by
  have hG1 := isUnit_coeff_one_sub_one hg1
  have hu : IsUnit (PowerSeries.constantCoeff g) := by rw [hg0]; exact isUnit_one
  have hw0 : PowerSeries.constantCoeff (-(g - 1) * Ring.inverse g) = 0 := by
    rw [neg_sub_one_mul_inverse_eq hg0, map_sub, constantCoeff_ringInverse hu, hg0,
      Ring.inverse_one, map_one, sub_self]
  have hw1 : PowerSeries.coeff 1 (-(g - 1) * Ring.inverse g) = -PowerSeries.coeff 1 (g - 1) := by
    rw [neg_mul, map_neg, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, constantCoeff_ringInverse hu]
  rw [theorem22F_def g hg1 hG1, map_neg, PowerSeries.coeff_one_subst hw0, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_one_substInvOfIsUnit, hw1, mul_neg, neg_neg]
  exact hG1.unit.inv_mul

/-- The proper Riordan array `(g, theorem22F g hg1)` constructed by Theorem 22. -/
noncomputable def theorem22RiordanArray (g : ℂ⟦X⟧) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) : RiordanArray ℂ where
  g := g
  f := theorem22F g hg1
  isUnit_constantCoeff_g := by rw [hg0]; exact isUnit_one
  constantCoeff_f := constantCoeff_theorem22F hg0 hg1
  isUnit_coeff_one_f := by rw [coeff_one_theorem22F hg0 hg1]; exact isUnit_one

/-- First generating series of `theorem22RiordanArray`. -/
@[simp]
theorem theorem22RiordanArray_g (g : ℂ⟦X⟧) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) : (theorem22RiordanArray g hg0 hg1).g = g := by rfl

/-- Second generating series of `theorem22RiordanArray`. -/
@[simp]
theorem theorem22RiordanArray_f (g : ℂ⟦X⟧) (hg0 : PowerSeries.constantCoeff g = 1)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    (theorem22RiordanArray g hg0 hg1).f = theorem22F g hg1 := by rfl

/-- Theorem 22 (existence): `(g, theorem22F g hg1)` is a pseudo-involution. -/
theorem theorem22RiordanArray_isPseudoInvolution {g : ℂ⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 1) (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    IsPseudoInvolution (theorem22RiordanArray g hg0 hg1) := by
  rw [isPseudoInvolution_iff_series, theorem22RiordanArray_g, theorem22RiordanArray_f]
  set G : ℂ⟦X⟧ := g - 1
  have hG0 : PowerSeries.constantCoeff G = 0 := by simp [G, hg0]
  have hG1 := isUnit_coeff_one_sub_one hg1
  have hu : IsUnit (PowerSeries.constantCoeff g) := by rw [hg0]; exact isUnit_one
  set Gbar := G.substInvOfIsUnit hG1
  set w := -G * Ring.inverse g
  have hw_eq : w = Ring.inverse g - 1 := neg_sub_one_mul_inverse_eq hg0
  have hw0 : PowerSeries.constantCoeff w = 0 := by
    rw [hw_eq, map_sub, constantCoeff_ringInverse hu, hg0, Ring.inverse_one, map_one, sub_self]
  have hsubw : PowerSeries.HasSubst w := .of_constantCoeff_zero' hw0
  set F := Gbar.subst w
  have hnegf : -theorem22F g hg1 = F := by rw [theorem22F_def g hg1 hG1, neg_neg]
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    rw [constantCoeff_subst_eq hw0, PowerSeries.constantCoeff_substInvOfIsUnit]
  have hsubF : PowerSeries.HasSubst F := .of_constantCoeff_zero' hF0
  have hGsubF : G.subst F = w := by
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit G hG1) hsubw G,
      G.subst_substInvOfIsUnit_right hG0 hG1, PowerSeries.subst_X hsubw]
  have hgsubF : g.subst F = Ring.inverse g := by
    have h1 : G.subst F = g.subst F - 1 := by
      rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubF, map_sub, map_one,
        PowerSeries.coe_substAlgHom]
    rw [h1, hw_eq] at hGsubF; exact sub_left_inj.mp hGsubF
  rw [hnegf]
  refine ⟨by rw [hgsubF, mul_ringInverse_of_isUnit_constantCoeff hu], ?_⟩
  have hwsubF : w.subst F = G := by
    rw [hw_eq, ← PowerSeries.coe_substAlgHom (R := ℂ) hsubF, map_sub, map_one,
      PowerSeries.coe_substAlgHom, subst_ringInverse hu hF0, hgsubF, ringInverse_ringInverse hu]
  rw [PowerSeries.subst_comp_subst_apply hsubw hsubF Gbar, hwsubF,
    G.subst_substInvOfIsUnit_left hG0 hG1]

/-- Theorem 22 (uniqueness): any pseudo-involution with column-0 series `g` (`g(0) = 1`, `g₁ ≠ 0`)
has second generating series equal to `theorem22F g hg1`. -/
theorem eq_theorem22F_of_isPseudoInvolution {g : ℂ⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 1) (hg1 : PowerSeries.coeff 1 g ≠ 0)
    {D : RiordanArray ℂ} (hDg : D.g = g) (hPI : IsPseudoInvolution D) :
    D.f = theorem22F g hg1 := by
  have hG0 : PowerSeries.constantCoeff (g - 1) = 0 := by simp [hg0]
  have hG1 := isUnit_coeff_one_sub_one hg1
  have hu : IsUnit (PowerSeries.constantCoeff g) := by rw [hg0]; exact isUnit_one
  have hmul : g * g.subst (-D.f) = 1 := by
    rw [← hDg]; exact (isPseudoInvolution_iff_series.mp hPI).1
  have hgsub : g.subst (-D.f) = Ring.inverse g :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr hu).mul_left_cancel
      (hmul.trans (mul_ringInverse_of_isUnit_constantCoeff hu).symm)
  have hsubF : PowerSeries.HasSubst (-D.f) := .of_constantCoeff_zero' (by simp [D.constantCoeff_f])
  have hGsub : (g - 1).subst (-D.f) = -(g - 1) * Ring.inverse g := by
    rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubF, map_sub, map_one,
      PowerSeries.coe_substAlgHom, hgsub, neg_sub_one_mul_inverse_eq hg0]
  have hcomp := congrArg (PowerSeries.subst · ((g - 1).substInvOfIsUnit hG1)) hGsub
  rw [← PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hG0) hsubF
      ((g - 1).substInvOfIsUnit hG1),
    (g - 1).subst_substInvOfIsUnit_left hG0 hG1, PowerSeries.subst_X hsubF] at hcomp
  rw [theorem22F_def g hg1 hG1, ← hcomp, neg_neg]

/-- Theorem 22 (unique `RiordanArray` packaging): given `g` with `g(0) = 1` and `g₁ ≠ 0`, there is
a unique proper Riordan array `D` with `D.g = g` that is a pseudo-involution. -/
theorem theorem22_existsUnique_pseudoInvolution {g : ℂ⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 1) (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    ∃! D : RiordanArray ℂ, D.g = g ∧ IsPseudoInvolution D := by
  refine ⟨theorem22RiordanArray g hg0 hg1,
    ⟨rfl, theorem22RiordanArray_isPseudoInvolution hg0 hg1⟩, ?_⟩
  rintro D ⟨hDg, hPI⟩
  exact RiordanArray.ext hDg (eq_theorem22F_of_isPseudoInvolution hg0 hg1 hDg hPI)

/-- Theorem 22 (unique `f` packaging): given `g` with `g(0) = 1` and `g₁ ≠ 0`, there is a unique
power series `f` such that `(g, f)` is a proper Riordan pseudo-involution. -/
theorem theorem22_existsUnique_f {g : ℂ⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 1) (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    ∃! f : ℂ⟦X⟧, ∃ (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f)),
      IsPseudoInvolution ⟨g, f, by rw [hg0]; exact isUnit_one, hf0, hf1⟩ := by
  refine ⟨theorem22F g hg1,
    ⟨constantCoeff_theorem22F hg0 hg1,
      by rw [coeff_one_theorem22F hg0 hg1]; exact isUnit_one,
      theorem22RiordanArray_isPseudoInvolution hg0 hg1⟩, ?_⟩
  rintro f ⟨hf0, hf1, hPI⟩
  exact eq_theorem22F_of_isPseudoInvolution hg0 hg1 rfl hPI

/-- The `g₀ = ±1` remark: if `g(0) = 1` or `g(0) = -1` and `g₁ ≠ 0`, then there exists a unique
proper Riordan array `D` with `D.g = g` that is a pseudo-involution. -/
theorem existsUnique_pseudoInvolution_of_constantCoeff_eq_pm_one {g : ℂ⟦X⟧}
    (hg0 : PowerSeries.constantCoeff g = 1 ∨ PowerSeries.constantCoeff g = -1)
    (hg1 : PowerSeries.coeff 1 g ≠ 0) :
    ∃! D : RiordanArray ℂ, D.g = g ∧ IsPseudoInvolution D := by
  rcases hg0 with h1 | hm1
  · exact theorem22_existsUnique_pseudoInvolution h1 hg1
  · have hg'0 : PowerSeries.constantCoeff (-g) = 1 := by simp [hm1]
    have hg'1 : PowerSeries.coeff 1 (-g) ≠ 0 := by simp [hg1]
    have hneg_pi : ∀ (D : RiordanArray ℂ), IsPseudoInvolution D ↔
        IsPseudoInvolution ⟨-D.g, D.f, by rw [map_neg]; exact D.isUnit_constantCoeff_g.neg,
          D.constantCoeff_f, D.isUnit_coeff_one_f⟩ := by
      intro D
      rw [isPseudoInvolution_iff_series, isPseudoInvolution_iff_series]
      have hsub : PowerSeries.HasSubst (-D.f) :=
        .of_constantCoeff_zero' (by simp [D.constantCoeff_f])
      have hng : (-D.g).subst (-D.f) = -(D.g.subst (-D.f)) := by
        rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub, map_neg, PowerSeries.coe_substAlgHom]
      simp [hng]
    let D0 : RiordanArray ℂ :=
      ⟨g, theorem22F (-g) hg'1, by rw [hm1]; exact isUnit_one.neg,
        constantCoeff_theorem22F hg'0 hg'1,
        by rw [coeff_one_theorem22F hg'0 hg'1]; exact isUnit_one⟩
    refine ⟨D0, ⟨rfl, (hneg_pi D0).mpr (theorem22RiordanArray_isPseudoInvolution hg'0 hg'1)⟩, ?_⟩
    rintro D ⟨hDg, hPI⟩
    let D' : RiordanArray ℂ :=
      ⟨-D.g, D.f, by rw [map_neg]; exact D.isUnit_constantCoeff_g.neg,
        D.constantCoeff_f, D.isUnit_coeff_one_f⟩
    exact RiordanArray.ext hDg
      (eq_theorem22F_of_isPseudoInvolution hg'0 hg'1 (D := D') (by simp [D', hDg])
        ((hneg_pi D).mp hPI))

/-! ### 2. Example 23: Lucas Pseudo-Involution (`main.tex:284–314`) -/

/-- Shifted modified Lucas generating function `G(z) = \mathcal{L}(z) - 1`. -/
noncomputable def lucasG : ℂ⟦X⟧ :=
  modLucasSeries ℂ - 1

/-- Unfolding identity for `lucasG`. -/
theorem lucasG_def : lucasG = modLucasSeries ℂ - 1 := by rfl

/-- Closed form `G(z) = (z + 2z²)\mathcal{F}(z)`. -/
theorem lucasG_eq : lucasG = (X + 2 * X ^ 2) * fibSeries ℂ := by
  rw [lucasG_def, modLucasSeries_def]
  linear_combination denom_mul_fibSeries ℂ

/-- The linear coefficient of `lucasG` is `1`, hence a unit. -/
theorem isUnit_coeff_one_lucasG : IsUnit (PowerSeries.coeff 1 lucasG) :=
  isUnit_coeff_one_sub_one (by rw [coeff_one_modLucasSeries]; exact one_ne_zero)

/-- Compositional inverse `\bar{G}(z) = \frac{-(1+z)+\sqrt{1+10z+5z^2}}{2(2+z)}` of `lucasG`. -/
noncomputable def lucasGBar : ℂ⟦X⟧ :=
  (-(1 + X) + sqrtSeries (1 + 10 * X + 5 * X ^ 2)) * Ring.inverse (2 * (2 + X))

/-- Unfolding identity for `lucasGBar`. -/
theorem lucasGBar_def :
    lucasGBar = (-(1 + X) + sqrtSeries (1 + 10 * X + 5 * X ^ 2)) * Ring.inverse (2 * (2 + X)) := by
  rfl

/-- `lucasGBar` has vanishing constant coefficient. -/
theorem constantCoeff_lucasGBar : PowerSeries.constantCoeff lucasGBar = 0 := by
  have hr : PowerSeries.constantCoeff (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧) = 1 := by simp
  rw [lucasGBar_def, map_mul, map_add, map_neg, constantCoeff_sqrtSeries hr]; simp

/-- `lucasGBar` equals the compositional inverse of `lucasG`. -/
theorem lucasGBar_eq_substInv :
    lucasGBar = lucasG.substInvOfIsUnit isUnit_coeff_one_lucasG := by
  have hr : PowerSeries.constantCoeff (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧) = 1 := by simp
  have hd : IsUnit (PowerSeries.constantCoeff (2 * (2 + X) : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]; simp only [map_mul, map_add, map_ofNat, PowerSeries.constantCoeff_X]
    norm_num
  have hmul : 2 * (2 + X) * lucasGBar = -(1 + X) + sqrtSeries (1 + 10 * X + 5 * X ^ 2) := by
    rw [lucasGBar_def, mul_comm (2 * (2 + X)), mul_assoc,
      ringInverse_mul_of_isUnit_constantCoeff hd, mul_one]
  have hsq : (2 * (2 + X) * lucasGBar + (1 + X)) ^ 2 = 1 + 10 * X + 5 * X ^ 2 := by
    rw [hmul, neg_add_cancel_comm, sqrtSeries_sq hr]
  have h4u : IsUnit (4 * (2 + X) : ℂ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp only [map_mul, map_add, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  have hquad : (2 + X) * lucasGBar ^ 2 + (1 + X) * lucasGBar - X = 0 :=
    h4u.mul_left_cancel (by linear_combination hsq)
  have hsubB : PowerSeries.HasSubst lucasGBar := .of_constantCoeff_zero' constantCoeff_lucasGBar
  have hrel : lucasG * (1 - X - X ^ 2) = X + 2 * X ^ 2 := by
    rw [lucasG_eq, mul_assoc, fibSeries_mul_denom, mul_one]
  have hsubst := congrArg (PowerSeries.subst lucasGBar) hrel
  rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubB, map_mul, map_sub, map_sub, map_one, map_pow,
    map_add, map_mul, map_ofNat, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hsubst
  have hden : IsUnit (1 - lucasGBar - lucasGBar ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_lucasGBar]
  exact lucasG.eq_substInvOfIsUnit_of_subst_eq_X (by rw [lucasG_def]; simp)
    isUnit_coeff_one_lucasG hsubB
    (hden.mul_right_cancel (by linear_combination hsubst + hquad))

/-- Rational form `1/\mathcal{L}(z) - 1 = (-z - 2z^2)/(1 + z^2)`. -/
theorem inv_modLucasSeries_sub_one :
    Ring.inverse (modLucasSeries ℂ) - 1 = (-X - 2 * X ^ 2) * Ring.inverse (1 + X ^ 2) := by
  have huL : IsUnit (modLucasSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_modLucasSeries]; exact isUnit_one
  have huD : IsUnit (PowerSeries.constantCoeff (1 + X ^ 2 : ℂ⟦X⟧)) := by simp
  have hinv : Ring.inverse (modLucasSeries ℂ) = (1 - X - X ^ 2) * Ring.inverse (1 + X ^ 2) := by
    refine huL.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ huL, ← mul_assoc, modLucasSeries_mul_denom,
      mul_ringInverse_of_isUnit_constantCoeff huD]
  rw [hinv]
  linear_combination mul_ringInverse_of_isUnit_constantCoeff huD

/-- Radicand `1 - 10z - 13z^2 + 10z^3 + z^4` appearing in the Lucas pseudo-involution. -/
noncomputable def lucasRadicand (K : Type*) [CommRing K] : K⟦X⟧ :=
  1 - 10 * X - 13 * X ^ 2 + 10 * X ^ 3 + X ^ 4

/-- Unfolding identity for `lucasRadicand`. -/
theorem lucasRadicand_def (K : Type*) [CommRing K] :
    lucasRadicand K = 1 - 10 * X - 13 * X ^ 2 + 10 * X ^ 3 + X ^ 4 := by rfl

/-- Constant coefficient of `lucasRadicand` is `1`. -/
@[simp]
theorem constantCoeff_lucasRadicand (K : Type*) [CommRing K] :
    PowerSeries.constantCoeff (lucasRadicand K) = 1 := by simp [lucasRadicand_def]

/-- Companion generating series `f(z) = (1 - z - z^2 - \sqrt{1-10z-13z^2+10z^3+z^4})/(4 - 2z)`
of the Lucas pseudo-involution. -/
noncomputable def lucasPseudoInvolutionF (K : Type*) [Field K] [CharZero K] : K⟦X⟧ :=
  (1 - X - X ^ 2 - sqrtSeries (lucasRadicand K)) * Ring.inverse (4 - 2 * X)

/-- Unfolding identity for `lucasPseudoInvolutionF`. -/
theorem lucasPseudoInvolutionF_def (K : Type*) [Field K] [CharZero K] :
    lucasPseudoInvolutionF K =
      (1 - X - X ^ 2 - sqrtSeries (lucasRadicand K)) * Ring.inverse (4 - 2 * X) := by rfl

/-- Example 23 derivation: `lucasPseudoInvolutionF ℂ = -\bar{G}(1/\mathcal{L}(z) - 1)`. -/
theorem lucasPseudoInvolutionF_eq_neg_GBar :
    lucasPseudoInvolutionF ℂ = -(lucasGBar.subst (Ring.inverse (modLucasSeries ℂ) - 1)) := by
  set w : ℂ⟦X⟧ := Ring.inverse (modLucasSeries ℂ) - 1
  have hw_eq : w = (-X - 2 * X ^ 2) * Ring.inverse (1 + X ^ 2) := inv_modLucasSeries_sub_one
  have huD : IsUnit (PowerSeries.constantCoeff (1 + X ^ 2 : ℂ⟦X⟧)) := by simp
  have hw0 : PowerSeries.constantCoeff w = 0 := by rw [hw_eq, map_mul]; simp
  have hsubw : PowerSeries.HasSubst w := .of_constantCoeff_zero' hw0
  have hwD : w * (1 + X ^ 2) = -X - 2 * X ^ 2 := by
    rw [hw_eq, mul_assoc, ringInverse_mul_of_isUnit_constantCoeff huD, mul_one]
  have hrad_mul : (1 + 10 * w + 5 * w ^ 2) * (1 + X ^ 2) ^ 2 = lucasRadicand ℂ := by
    rw [lucasRadicand_def]
    linear_combination (10 * (1 + X ^ 2) + 5 * (w * (1 + X ^ 2) - X - 2 * X ^ 2)) * hwD
  have hrad_eq : 1 + 10 * w + 5 * w ^ 2 = lucasRadicand ℂ * Ring.inverse (1 + X ^ 2) ^ 2 := by
    have hinvD : (1 + X ^ 2 : ℂ⟦X⟧) ^ 2 * Ring.inverse (1 + X ^ 2) ^ 2 = 1 := by
      rw [← mul_pow, mul_ringInverse_of_isUnit_constantCoeff huD, one_pow]
    linear_combination (1 + 10 * w + 5 * w ^ 2) * (-hinvD) +
      Ring.inverse (1 + X ^ 2) ^ 2 * hrad_mul
  have hsqrt_w : (sqrtSeries (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧)).subst w =
      sqrtSeries (lucasRadicand ℂ) * Ring.inverse (1 + X ^ 2) := by
    rw [sqrtSeries_subst (by simp) hw0]
    have hsubp : (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧).subst w = 1 + 10 * w + 5 * w ^ 2 := by
      rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubw]
      simp [map_ofNat, PowerSeries.substAlgHom_X]
    rw [hsubp]; symm
    refine eq_sqrtSeries_of_sq (by simp [hw0]) ?_
      (by rw [mul_pow, sqrtSeries_sq (constantCoeff_lucasRadicand ℂ), hrad_eq])
    rw [map_mul, constantCoeff_sqrtSeries (constantCoeff_lucasRadicand ℂ),
      constantCoeff_ringInverse huD]; simp
  have hd2 : IsUnit (PowerSeries.constantCoeff (2 * (2 + X) : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]; simp only [map_mul, map_add, map_ofNat, PowerSeries.constantCoeff_X]
    norm_num
  have hd2w : IsUnit (PowerSeries.constantCoeff (2 * (2 + w) : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]; simp only [map_mul, map_add, map_ofNat, hw0]; norm_num
  have hd4 : IsUnit (PowerSeries.constantCoeff (4 - 2 * X : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]
    simp only [map_sub, map_mul, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  have hGsub : lucasGBar.subst w * (2 * (2 + w)) =
      -(1 + w) + (sqrtSeries (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧)).subst w := by
    rw [lucasGBar_def, ← PowerSeries.coe_substAlgHom (R := ℂ) hsubw, map_mul,
      PowerSeries.coe_substAlgHom, subst_ringInverse hd2 hw0]
    have hsubd : (2 * (2 + X) : ℂ⟦X⟧).subst w = 2 * (2 + w) := by
      rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubw]
      simp [map_ofNat, PowerSeries.substAlgHom_X]
    have hsubn : (-(1 + X) + sqrtSeries (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧)).subst w =
        -(1 + w) + (sqrtSeries (1 + 10 * X + 5 * X ^ 2 : ℂ⟦X⟧)).subst w := by
      rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubw, map_add, map_neg, map_add, map_one,
        PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom]
    rw [hsubd, hsubn, mul_assoc, ringInverse_mul_of_isUnit_constantCoeff hd2w, mul_one]
  have hmul4 : -(lucasGBar.subst w) * (4 - 2 * X) =
      1 - X - X ^ 2 - sqrtSeries (lucasRadicand ℂ) := by
    linear_combination 2 * lucasGBar.subst w * hwD - (1 + X ^ 2) * hGsub + hwD -
      (1 + X ^ 2) * hsqrt_w - sqrtSeries (lucasRadicand ℂ) *
        ringInverse_mul_of_isUnit_constantCoeff huD
  rw [lucasPseudoInvolutionF_def, ← hmul4, mul_assoc,
    mul_ringInverse_of_isUnit_constantCoeff hd4, mul_one]

/-- `lucasPseudoInvolutionF ℂ` coincides with the Theorem 22 companion of `modLucasSeries ℂ`. -/
theorem lucasPseudoInvolutionF_eq_theorem22 :
    lucasPseudoInvolutionF ℂ =
      theorem22F (modLucasSeries ℂ) (by rw [coeff_one_modLucasSeries]; exact one_ne_zero) := by
  rw [lucasPseudoInvolutionF_eq_neg_GBar, lucasGBar_eq_substInv,
    theorem22F_def _ _ isUnit_coeff_one_lucasG,
    neg_sub_one_mul_inverse_eq (constantCoeff_modLucasSeries ℂ)]
  rfl

/-- Quadratic equation satisfied by `lucasPseudoInvolutionF ℂ`:
`(2 - z) f(z)^2 - (1 - z - z^2) f(z) + (z + 2z^2) = 0`. -/
theorem lucasPseudoInvolutionF_quad :
    (2 - X) * lucasPseudoInvolutionF ℂ ^ 2 -
      (1 - X - X ^ 2) * lucasPseudoInvolutionF ℂ + (X + 2 * X ^ 2) = 0 := by
  have hd4 : IsUnit (PowerSeries.constantCoeff (4 - 2 * X : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]
    simp only [map_sub, map_mul, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  have hmul : (4 - 2 * X) * lucasPseudoInvolutionF ℂ =
      1 - X - X ^ 2 - sqrtSeries (lucasRadicand ℂ) := by
    rw [lucasPseudoInvolutionF_def, mul_comm (4 - 2 * X), mul_assoc,
      ringInverse_mul_of_isUnit_constantCoeff hd4, mul_one]
  have hsq : ((4 - 2 * X) * lucasPseudoInvolutionF ℂ - (1 - X - X ^ 2)) ^ 2 =
      1 - 10 * X - 13 * X ^ 2 + 10 * X ^ 3 + X ^ 4 := by
    rw [hmul, sub_sub_cancel_left, neg_sq, sqrtSeries_sq (constantCoeff_lucasRadicand ℂ),
      lucasRadicand_def]
  have hu8 : IsUnit ((4 - 2 * X : ℂ⟦X⟧) * 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp only [map_mul, map_sub, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  exact hu8.mul_left_cancel (by linear_combination hsq)

/-- Example 23: the Lucas pseudo-involution Riordan array
`(\mathcal{L}(z), lucasPseudoInvolutionF ℂ)`. -/
noncomputable def lucasPseudoInvolution : RiordanArray ℂ where
  g := modLucasSeries ℂ
  f := lucasPseudoInvolutionF ℂ
  isUnit_constantCoeff_g := by rw [constantCoeff_modLucasSeries]; exact isUnit_one
  constantCoeff_f := by
    rw [lucasPseudoInvolutionF_eq_theorem22]
    exact constantCoeff_theorem22F (constantCoeff_modLucasSeries ℂ) _
  isUnit_coeff_one_f := by
    rw [lucasPseudoInvolutionF_eq_theorem22,
      coeff_one_theorem22F (constantCoeff_modLucasSeries ℂ) _]
    exact isUnit_one

/-- First generating series of `lucasPseudoInvolution`. -/
@[simp]
theorem lucasPseudoInvolution_g : lucasPseudoInvolution.g = modLucasSeries ℂ := by rfl

/-- Second generating series of `lucasPseudoInvolution`. -/
@[simp]
theorem lucasPseudoInvolution_f : lucasPseudoInvolution.f = lucasPseudoInvolutionF ℂ := by rfl

/-- `lucasPseudoInvolution` is normalized (`g(0) = 1`). -/
theorem isNormalized_lucasPseudoInvolution : lucasPseudoInvolution.IsNormalized := by
  rw [RiordanArray.isNormalized_iff, lucasPseudoInvolution_g, constantCoeff_modLucasSeries]

/-- Example 23: `lucasPseudoInvolution` is a pseudo-involution. -/
theorem lucasPseudoInvolution_isPseudoInvolution : IsPseudoInvolution lucasPseudoInvolution := by
  have heq : lucasPseudoInvolution =
      theorem22RiordanArray (modLucasSeries ℂ) (constantCoeff_modLucasSeries ℂ)
        (by rw [coeff_one_modLucasSeries]; exact one_ne_zero) :=
    RiordanArray.ext rfl lucasPseudoInvolutionF_eq_theorem22
  rw [heq]; exact theorem22RiordanArray_isPseudoInvolution _ _

/-- Column `0` of `lucasPseudoInvolution` consists of the modified Lucas numbers. -/
theorem lucasPseudoInvolution_col_zero (n : ℕ) :
    lucasPseudoInvolution.entry n 0 = (modLucasSeq n : ℂ) := by
  rw [RiordanArray.entry_def, pow_zero, mul_one, lucasPseudoInvolution_g, coeff_modLucasSeries]

/-- Displayed 9×9 lower-triangular entries of `lucasPseudoInvolution` from Example 23. -/
def lucasDisplayedEntries : List (List ℤ) :=
  [ [1], [1, 1], [3, 6, 1], [4, 33, 11, 1], [7, 214, 88, 16, 1],
    [11, 1572, 699, 168, 21, 1], [18, 12686, 5787, 1584, 273, 26, 1],
    [29, 108583, 50036, 14652, 2994, 403, 31, 1],
    [47, 967294, 447998, 136436, 30792, 5054, 558, 36, 1] ]

private theorem coeff_lucasPseudoInvolutionF_lt9 :
    ∀ n < 9, PowerSeries.coeff n (lucasPseudoInvolutionF ℂ) =
      (([0, 1, 5, 25, 170, 1300, 10730, 93025, 835295] : List ℤ).getD n 0 : ℂ) := by
  refine coeff_eq_of_quad (a := [2, -1]) (b := [-1, 1, 1]) (c := [0, 1, 2])
    (p := [0, 1, 5, 25, 170, 1300, 10730, 93025, 835295]) ?_ (by decide) ?_ (by decide)
  · simp only [intPoly, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, map_zero, map_one, map_neg, map_ofNat]
    linear_combination lucasPseudoInvolutionF_quad
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa using lucasPseudoInvolution.constantCoeff_f

private theorem modLucasSeq_lt9 : ∀ m < 9,
    (modLucasSeq m : ℂ) = (([1, 1, 3, 4, 7, 11, 18, 29, 47] : List ℤ).getD m 0 : ℂ) := by
  have h3 : modLucasSeq 3 = 4 := by rw [modLucasSeq_add_three 0]; simp
  have h4 : modLucasSeq 4 = 7 := by rw [modLucasSeq_add_three 1, h3]; simp
  have h5 : modLucasSeq 5 = 11 := by rw [modLucasSeq_add_three 2, h4, h3]
  have h6 : modLucasSeq 6 = 18 := by rw [modLucasSeq_add_three 3, h5, h4]
  have h7 : modLucasSeq 7 = 29 := by rw [modLucasSeq_add_three 4, h6, h5]
  have h8 : modLucasSeq 8 = 47 := by rw [modLucasSeq_add_three 5, h7, h6]
  intro m hm; interval_cases m <;> simp [h3, h4, h5, h6, h7, h8]

/-- Verification of all 45 displayed lower-triangular entries (rows `0..8`) of
`lucasPseudoInvolution`. -/
theorem lucasPseudoInvolution_entries_9x9 (n : Fin 9) (k : Fin (n.1 + 1)) :
    lucasPseudoInvolution.entry n.1 k.1 =
      (((lucasDisplayedEntries.getD n.1 []).getD k.1 0 : ℤ) : ℂ) := by
  rw [RiordanArray.entry_def, lucasPseudoInvolution_g, lucasPseudoInvolution_f]
  have hg : ∀ m ≤ n.1, PowerSeries.coeff m (modLucasSeries ℂ) =
      (([1, 1, 3, 4, 7, 11, 18, 29, 47] : List ℤ).getD m 0 : ℂ) :=
    fun m hm ↦ by rw [coeff_modLucasSeries]; exact modLucasSeq_lt9 m (lt_of_le_of_lt hm n.2)
  have hf : ∀ m ≤ n.1, PowerSeries.coeff m (lucasPseudoInvolutionF ℂ) =
      (([0, 1, 5, 25, 170, 1300, 10730, 93025, 835295] : List ℤ).getD m 0 : ℂ) :=
    fun m hm ↦ coeff_lucasPseudoInvolutionF_lt9 m (lt_of_le_of_lt hm n.2)
  rw [coeff_mul_eq_convMul hg (fun m hm ↦ coeff_pow_eq_convPow hf k.1 m hm)]
  congr 1
  have hdec : ∀ (i : Fin 9) (j : Fin (i.1 + 1)),
      convMul (fun m ↦ ([1, 1, 3, 4, 7, 11, 18, 29, 47] : List ℤ).getD m 0)
        (convPow (fun m ↦ ([0, 1, 5, 25, 170, 1300, 10730, 93025, 835295] : List ℤ).getD m 0) j.1)
        i.1 = (lucasDisplayedEntries.getD i.1 []).getD j.1 0 := by decide
  exact hdec n k

private theorem lucas_inv_f_quad :
    (2 + X) * (lucasPseudoInvolution⁻¹).f ^ 2 +
      (1 + X - X ^ 2) * (lucasPseudoInvolution⁻¹).f + (-X + 2 * X ^ 2) = 0 := by
  have hinv := (inv_of_isPseudoInvolution lucasPseudoInvolution_isPseudoInvolution).2
  have hsub : PowerSeries.HasSubst (-X : ℂ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have h := congrArg (PowerSeries.subst (-X : ℂ⟦X⟧)) lucasPseudoInvolutionF_quad
  rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero,
    PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h
  rw [hinv, lucasPseudoInvolution_f]; linear_combination h

private theorem lucas_aSeries_quad :
    (2 * X - 1) * lucasPseudoInvolution.aSeries ^ 2 +
      (1 + X - X ^ 2) * lucasPseudoInvolution.aSeries + (2 * X + X ^ 2) = 0 := by
  have hAf := lucasPseudoInvolution.aSeries_mul_inv_f_eq_X
  have hmul := congrArg (fun u ↦ lucasPseudoInvolution.aSeries ^ 2 * u) lucas_inv_f_quad
  rw [mul_zero] at hmul
  have hX : X * ((2 * X - 1) * lucasPseudoInvolution.aSeries ^ 2 +
      (1 + X - X ^ 2) * lucasPseudoInvolution.aSeries + (2 * X + X ^ 2)) = 0 := by
    linear_combination hmul - (2 + X) * (lucasPseudoInvolution.aSeries *
      (lucasPseudoInvolution⁻¹).f + X) * hAf -
      (1 + X - X ^ 2) * lucasPseudoInvolution.aSeries * hAf
  exact (mul_eq_zero.mp hX).resolve_left PowerSeries.X_ne_zero

private theorem lucas_zSeries_quad :
    let S := (1 + X - X ^ 2) * lucasPseudoInvolution.zSeries isNormalized_lucasPseudoInvolution
    S ^ 2 - (1 + X - X ^ 2) * S + (2 + X) * X * (2 * X - 1) = 0 := by
  set S := (1 + X - X ^ 2) * lucasPseudoInvolution.zSeries isNormalized_lucasPseudoInvolution
  have hzg := zSeries_mul_inv_f_eq_one_sub_inv_g lucasPseudoInvolution
    isNormalized_lucasPseudoInvolution
  have hinvg := (inv_of_isPseudoInvolution lucasPseudoInvolution_isPseudoInvolution).1
  have hsub : PowerSeries.HasSubst (-X : ℂ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hL := congrArg (PowerSeries.subst (-X : ℂ⟦X⟧)) (modLucasSeries_mul_denom ℂ)
  rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub] at hL
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hL
  have hSf : S * (lucasPseudoInvolution⁻¹).f = X - 2 * X ^ 2 := by
    rw [show S * (lucasPseudoInvolution⁻¹).f = (1 + X - X ^ 2) *
      (lucasPseudoInvolution.zSeries isNormalized_lucasPseudoInvolution *
        (lucasPseudoInvolution⁻¹).f) by ring, hzg, hinvg, lucasPseudoInvolution_g]
    linear_combination -hL
  have hmul := congrArg (fun u ↦ S ^ 2 * u) lucas_inv_f_quad
  rw [mul_zero] at hmul
  have hX : (X * (2 * X - 1)) * (S ^ 2 - (1 + X - X ^ 2) * S + (2 + X) * X * (2 * X - 1)) = 0 := by
    linear_combination hmul - (2 + X) * (S * (lucasPseudoInvolution⁻¹).f + (X - 2 * X ^ 2)) * hSf -
      (1 + X - X ^ 2) * S * hSf
  have hne : (X * (2 * X - 1) : ℂ⟦X⟧) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; simp [PowerSeries.coeff_succ_X_mul] at h1
  exact (mul_eq_zero.mp hX).resolve_left hne

/-- First 8 terms of the `A`-sequence of `lucasPseudoInvolution`:
`1, 5, 0, 45, -225, 1980, -16200, 142920`. -/
theorem lucasPseudoInvolution_aSeq_first8 (j : Fin 8) :
    lucasPseudoInvolution.aSeq j.1 =
      (([1, 5, 0, 45, -225, 1980, -16200, 142920] : List ℤ).getD j.1 0 : ℂ) := by
  rw [← RiordanArray.coeff_aSeries]
  refine coeff_eq_of_quad (a := [-1, 2]) (b := [1, 1, -1]) (c := [0, 2, 1])
    (p := [1, 5, 0, 45, -225, 1980, -16200, 142920]) ?_ (by decide) ?_ (by decide) j.1 j.2
  · simp only [intPoly, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, map_zero, map_one, map_neg, map_ofNat]
    linear_combination lucas_aSeries_quad
  · rw [RiordanArray.coeff_aSeries, RiordanArray.aSeq_zero, lucasPseudoInvolution_f,
      lucasPseudoInvolutionF_eq_theorem22, coeff_one_theorem22F (constantCoeff_modLucasSeries ℂ)]
    simp

/-- First 8 terms of the `Z`-sequence of `lucasPseudoInvolution`:
`1, 2, -11, 58, -384, 2872, -23416, 201608`. -/
theorem lucasPseudoInvolution_zSeq_first8 (j : Fin 8) :
    lucasPseudoInvolution.zSeq isNormalized_lucasPseudoInvolution j.1 =
      (([1, 2, -11, 58, -384, 2872, -23416, 201608] : List ℤ).getD j.1 0 : ℂ) := by
  rw [← RiordanArray.coeff_zSeries]
  refine coeff_eq_of_quad (a := [1, 2, -1, -2, 1]) (b := [-1, -2, 1, 2, -1])
    (c := [0, -2, 3, 2]) (p := [1, 2, -11, 58, -384, 2872, -23416, 201608])
    ?_ (by decide) ?_ (by decide) j.1 j.2
  · simp only [intPoly, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, map_zero, map_one, map_neg, map_ofNat]
    linear_combination lucas_zSeries_quad
  · have h10 := lucasPseudoInvolution.entry_succ_zero_eq_sum_zSeq
      isNormalized_lucasPseudoInvolution 0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, lucasPseudoInvolution_col_zero,
      modLucasSeq_zero, modLucasSeq_one, Nat.cast_one, mul_one] at h10
    rw [RiordanArray.coeff_zSeries, ← h10]; simp

/-- The `A`-sequence of `lucasPseudoInvolution` has infinitely many nonzero terms. -/
theorem lucasPseudoInvolution_aSeq_infinite :
    Set.Infinite {j | lucasPseudoInvolution.aSeq j ≠ 0} := by
  by_contra hfin
  have hfin' : ¬ Set.Infinite {j | PowerSeries.coeff j lucasPseudoInvolution.aSeries ≠ 0} := by
    simpa only [RiordanArray.coeff_aSeries] using hfin
  rcases finite_support_imp_eq_poly hfin' with ⟨p, hp⟩
  refine not_isSquare_quartic 10 (-13) (-10) 1 (by norm_num) (by norm_num)
    ⟨2 * (2 * Polynomial.X - 1) * p + (1 + Polynomial.X - Polynomial.X ^ 2), ?_⟩
  apply Polynomial.coe_injective
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, map_intCast,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, hp]
  push_cast
  linear_combination 4 * (2 * X - 1) * lucas_aSeries_quad

/-- The `Z`-sequence of `lucasPseudoInvolution` has infinitely many nonzero terms. -/
theorem lucasPseudoInvolution_zSeq_infinite :
    Set.Infinite {j | lucasPseudoInvolution.zSeq isNormalized_lucasPseudoInvolution j ≠ 0} := by
  by_contra hfin
  have hfin' : ¬ Set.Infinite
      {j | PowerSeries.coeff j
        (lucasPseudoInvolution.zSeries isNormalized_lucasPseudoInvolution) ≠ 0} := by
    simpa only [RiordanArray.coeff_zSeries] using hfin
  rcases finite_support_imp_eq_poly hfin' with ⟨p, hp⟩
  refine not_isSquare_quartic 10 (-13) (-10) 1 (by norm_num) (by norm_num)
    ⟨2 * ((1 + Polynomial.X - Polynomial.X ^ 2) * p) - (1 + Polynomial.X - Polynomial.X ^ 2), ?_⟩
  apply Polynomial.coe_injective
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, map_intCast,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, hp]
  push_cast
  linear_combination 4 * lucas_zSeries_quad

/-! ### 3. Proposition 24: Powers of `g(z)` (`main.tex:323–327`) -/

/-- Replace the first generating series `g` of a Riordan array `D` by `g ^ n`. -/
noncomputable def powG {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) : RiordanArray R where
  g := D.g ^ n
  f := D.f
  isUnit_constantCoeff_g := by rw [map_pow]; exact D.isUnit_constantCoeff_g.pow n
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

/-- First generating series of `powG D n`. -/
@[simp]
theorem powG_g {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    (powG D n).g = D.g ^ n := by rfl

/-- Second generating series of `powG D n`. -/
@[simp]
theorem powG_f {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    (powG D n).f = D.f := by rfl

/-- `powG` preserves the `A`-series, since the `A`-series depends only on `f`. -/
theorem aSeries_powG {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    (powG D n).aSeries = D.aSeries := by
  rw [RiordanArray.aSeries_def, RiordanArray.aSeries_def, RiordanArray.inv_f, RiordanArray.inv_f]
  rfl

/-- `powG` preserves the `A`-sequence. -/
theorem aSeq_powG {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    (powG D n).aSeq = D.aSeq := by
  ext j; rw [RiordanArray.aSeq_def, RiordanArray.aSeq_def, aSeries_powG]

/-- Proposition 24: if `(g, f)` is a pseudo-involution, then `(g^n, f)` is a pseudo-involution for
every natural number `n`. -/
theorem proposition24_powG_isPseudoInvolution {R : Type*} [CommRing R] {D : RiordanArray R}
    (hD : IsPseudoInvolution D) (n : ℕ) : IsPseudoInvolution (powG D n) := by
  rw [isPseudoInvolution_iff_series] at hD ⊢
  have hsub : PowerSeries.HasSubst (-D.f) := .of_constantCoeff_zero' (by simp [D.constantCoeff_f])
  refine ⟨?_, hD.2⟩
  rw [powG_g, powG_f, ← PowerSeries.coe_substAlgHom (R := R) hsub, map_pow,
    PowerSeries.coe_substAlgHom, ← mul_pow, hD.1, one_pow]

/-- Integer-power version of `powG`: replace `g` by the unit integer power `g ^ n`. -/
noncomputable def zpowG {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℤ) :
    RiordanArray R where
  g := ((D.isUnit_g.unit ^ n : R⟦X⟧ˣ) : R⟦X⟧)
  f := D.f
  isUnit_constantCoeff_g := PowerSeries.isUnit_iff_constantCoeff.mp (D.isUnit_g.unit ^ n).isUnit
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

/-- First generating series of `zpowG D n`. -/
@[simp]
theorem zpowG_g {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℤ) :
    (zpowG D n).g = ((D.isUnit_g.unit ^ n : R⟦X⟧ˣ) : R⟦X⟧) := by rfl

/-- Second generating series of `zpowG D n`. -/
@[simp]
theorem zpowG_f {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℤ) :
    (zpowG D n).f = D.f := by rfl

/-- On natural numbers, `zpowG` agrees with `powG`. -/
theorem zpowG_natCast {R : Type*} [CommRing R] (D : RiordanArray R) (n : ℕ) :
    zpowG D (n : ℤ) = powG D n := RiordanArray.ext (by simp) rfl

/-- Integer-power extension of Proposition 24: if `(g, f)` is a pseudo-involution, then `(g^n, f)`
is a pseudo-involution for every integer `n`. -/
theorem zpowG_isPseudoInvolution {R : Type*} [CommRing R] {D : RiordanArray R}
    (hD : IsPseudoInvolution D) (n : ℤ) : IsPseudoInvolution (zpowG D n) := by
  rw [isPseudoInvolution_iff_series] at hD ⊢
  have hsub : PowerSeries.HasSubst (-D.f) := .of_constantCoeff_zero' (by simp [D.constantCoeff_f])
  refine ⟨?_, hD.2⟩
  let φ : R⟦X⟧ →+* R⟦X⟧ := (PowerSeries.substAlgHom hsub).toRingHom
  let u : R⟦X⟧ˣ := D.isUnit_g.unit
  let v : R⟦X⟧ˣ := Units.map φ.toMonoidHom u
  have huv : u * v = 1 := Units.ext (by simpa [u, v, φ, PowerSeries.coe_substAlgHom] using hD.1)
  have hpow : (u ^ n) * (v ^ n) = 1 := by rw [← mul_zpow, huv, one_zpow]
  have hsubst : ((u ^ n : R⟦X⟧ˣ) : R⟦X⟧).subst (-D.f) = ((v ^ n : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [← PowerSeries.coe_substAlgHom (R := R) hsub]
    exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u n)
  rw [zpowG_g, zpowG_f, hsubst]
  exact congrArg Units.val hpow

/-! ### 4. Convolved Fibonacci Pseudo-Involution (`main.tex:329–347`) -/

/-- Radicand `1 - 6z - z^2 + 10z^3 + 5z^4` of the convolved Fibonacci pseudo-involution. -/
noncomputable def fibRadicand (K : Type*) [CommRing K] : K⟦X⟧ :=
  1 - 6 * X - X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4

/-- Unfolding identity for `fibRadicand`. -/
theorem fibRadicand_def (K : Type*) [CommRing K] :
    fibRadicand K = 1 - 6 * X - X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4 := by rfl

/-- Constant coefficient of `fibRadicand` is `1`. -/
@[simp]
theorem constantCoeff_fibRadicand (K : Type*) [CommRing K] :
    PowerSeries.constantCoeff (fibRadicand K) = 1 := by simp [fibRadicand_def]

/-- Companion generating series
`f(z) = (1 - z - z^2 - \sqrt{1-6z-z^2+10z^3+5z^4})/(2 - 2z - 2z^2)` of the Fibonacci and
convolved Fibonacci pseudo-involutions. -/
noncomputable def fibPseudoInvolutionF (K : Type*) [Field K] [CharZero K] : K⟦X⟧ :=
  (1 - X - X ^ 2 - sqrtSeries (fibRadicand K)) * Ring.inverse (2 - 2 * X - 2 * X ^ 2)

/-- Unfolding identity for `fibPseudoInvolutionF`. -/
theorem fibPseudoInvolutionF_def (K : Type*) [Field K] [CharZero K] :
    fibPseudoInvolutionF K =
      (1 - X - X ^ 2 - sqrtSeries (fibRadicand K)) * Ring.inverse (2 - 2 * X - 2 * X ^ 2) := by
  rfl

/-- `fibPseudoInvolutionF ℂ` has vanishing constant coefficient. -/
theorem constantCoeff_fibPseudoInvolutionF :
    PowerSeries.constantCoeff (fibPseudoInvolutionF ℂ) = 0 := by
  rw [fibPseudoInvolutionF_def, map_mul, map_sub,
    constantCoeff_sqrtSeries (constantCoeff_fibRadicand ℂ)]; simp

/-- Quadratic equation satisfied by `fibPseudoInvolutionF ℂ`:
`(1 - z - z^2) f(z)^2 - (1 - z - z^2) f(z) + (z + z^2) = 0`. -/
theorem fibPseudoInvolutionF_quad :
    (1 - X - X ^ 2) * fibPseudoInvolutionF ℂ ^ 2 -
      (1 - X - X ^ 2) * fibPseudoInvolutionF ℂ + (X + X ^ 2) = 0 := by
  have hd : IsUnit (PowerSeries.constantCoeff (2 - 2 * X - 2 * X ^ 2 : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]
    simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  have hmul : (2 - 2 * X - 2 * X ^ 2) * fibPseudoInvolutionF ℂ =
      1 - X - X ^ 2 - sqrtSeries (fibRadicand ℂ) := by
    rw [fibPseudoInvolutionF_def, mul_comm (2 - 2 * X - 2 * X ^ 2), mul_assoc,
      ringInverse_mul_of_isUnit_constantCoeff hd, mul_one]
  have hsq : ((2 - 2 * X - 2 * X ^ 2) * fibPseudoInvolutionF ℂ - (1 - X - X ^ 2)) ^ 2 =
      1 - 6 * X - X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4 := by
    rw [hmul, sub_sub_cancel_left, neg_sq, sqrtSeries_sq (constantCoeff_fibRadicand ℂ),
      fibRadicand_def]
  have hu : IsUnit (4 * (1 - X - X ^ 2 : ℂ⟦X⟧)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp only [map_mul, map_sub, map_pow, map_one, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  exact hu.mul_left_cancel (by linear_combination hsq)

private theorem coeff_fibPseudoInvolutionF_lt9 :
    ∀ n < 9, PowerSeries.coeff n (fibPseudoInvolutionF ℂ) =
      (([0, 1, 3, 9, 32, 126, 538, 2429, 11412] : List ℤ).getD n 0 : ℂ) := by
  refine coeff_eq_of_quad (a := [1, -1, -1]) (b := [-1, 1, 1]) (c := [0, 1, 1])
    (p := [0, 1, 3, 9, 32, 126, 538, 2429, 11412]) ?_ (by decide) ?_ (by decide)
  · simp only [intPoly, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_zero, Int.cast_one, Int.cast_neg,
      map_zero, map_one, map_neg]
    linear_combination fibPseudoInvolutionF_quad
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_fibPseudoInvolutionF]; simp

/-- Linear coefficient of `fibPseudoInvolutionF ℂ` is `1`. -/
theorem coeff_one_fibPseudoInvolutionF :
    PowerSeries.coeff 1 (fibPseudoInvolutionF ℂ) = 1 := by
  simpa using coeff_fibPseudoInvolutionF_lt9 1 (by omega)

/-- The `n = 1` Fibonacci pseudo-involution `(\mathcal{F}(z), fibPseudoInvolutionF ℂ)`. -/
noncomputable def fibPseudoInvolution : RiordanArray ℂ where
  g := fibSeries ℂ
  f := fibPseudoInvolutionF ℂ
  isUnit_constantCoeff_g := by rw [constantCoeff_fibSeries]; exact isUnit_one
  constantCoeff_f := constantCoeff_fibPseudoInvolutionF
  isUnit_coeff_one_f := by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one

/-- First generating series of `fibPseudoInvolution`. -/
@[simp]
theorem fibPseudoInvolution_g : fibPseudoInvolution.g = fibSeries ℂ := by rfl

/-- Second generating series of `fibPseudoInvolution`. -/
@[simp]
theorem fibPseudoInvolution_f : fibPseudoInvolution.f = fibPseudoInvolutionF ℂ := by rfl

/-- `fibPseudoInvolution` is a pseudo-involution. -/
theorem fibPseudoInvolution_isPseudoInvolution : IsPseudoInvolution fibPseudoInvolution := by
  rw [isPseudoInvolution_iff_series, fibPseudoInvolution_g, fibPseudoInvolution_f]
  set F := -fibPseudoInvolutionF ℂ
  have hF0 : PowerSeries.constantCoeff F = 0 := by simp [F, constantCoeff_fibPseudoInvolutionF]
  have hsubF : PowerSeries.HasSubst F := .of_constantCoeff_zero' hF0
  have hprod : (1 - X - X ^ 2) * (1 - F - F ^ 2) = 1 := by
    dsimp only [F]; linear_combination -fibPseudoInvolutionF_quad
  have hgsub : (fibSeries ℂ).subst F * (1 - F - F ^ 2) = 1 := by
    have h := congrArg (PowerSeries.subst F) (fibSeries_mul_denom ℂ)
    rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubF] at h
    simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at h
    exact h
  have hu1 : IsUnit (1 - F - F ^ 2) := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hF0]
  have hgs : (fibSeries ℂ).subst F = 1 - X - X ^ 2 :=
    hu1.mul_right_cancel (hgsub.trans hprod.symm)
  refine ⟨by rw [hgs, fibSeries_mul_denom], ?_⟩
  have hcomp := congrArg (PowerSeries.subst F) hprod
  rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsubF] at hcomp
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hcomp
  have hden : 1 - F.subst F - (F.subst F) ^ 2 = 1 - X - X ^ 2 :=
    hu1.mul_left_cancel (hcomp.trans (by rw [mul_comm]; exact hprod.symm))
  have hu2 : IsUnit (1 + F.subst F + X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [constantCoeff_subst_eq hF0, hF0]
  exact sub_eq_zero.mp (hu2.mul_left_cancel (by linear_combination -hden))

/-- `fibPseudoInvolutionF ℂ` equals the unique companion of `fibSeries ℂ` given by Theorem 22. -/
theorem fibPseudoInvolutionF_eq_theorem22 :
    fibPseudoInvolutionF ℂ =
      theorem22F (fibSeries ℂ) (by rw [coeff_one_fibSeries]; exact one_ne_zero) :=
  eq_theorem22F_of_isPseudoInvolution (constantCoeff_fibSeries ℂ)
    (by rw [coeff_one_fibSeries]; exact one_ne_zero) rfl fibPseudoInvolution_isPseudoInvolution

/-- The convolved Fibonacci pseudo-involution `(\mathcal{F}(z)^n, fibPseudoInvolutionF ℂ)`. -/
noncomputable def convolvedFibPseudoInvolution (n : ℕ) : RiordanArray ℂ :=
  powG fibPseudoInvolution n

/-- Unfolding identity for `convolvedFibPseudoInvolution`. -/
theorem convolvedFibPseudoInvolution_def (n : ℕ) :
    convolvedFibPseudoInvolution n = powG fibPseudoInvolution n := by rfl

/-- First generating series of `convolvedFibPseudoInvolution n`. -/
@[simp]
theorem convolvedFibPseudoInvolution_g (n : ℕ) :
    (convolvedFibPseudoInvolution n).g = fibSeries ℂ ^ n := by rfl

/-- Second generating series of `convolvedFibPseudoInvolution n`. -/
@[simp]
theorem convolvedFibPseudoInvolution_f (n : ℕ) :
    (convolvedFibPseudoInvolution n).f = fibPseudoInvolutionF ℂ := by rfl

/-- `convolvedFibPseudoInvolution n` is normalized for every `n`. -/
theorem isNormalized_convolvedFibPseudoInvolution (n : ℕ) :
    (convolvedFibPseudoInvolution n).IsNormalized := by
  rw [RiordanArray.isNormalized_iff, convolvedFibPseudoInvolution_g, map_pow,
    constantCoeff_fibSeries, one_pow]

/-- By Proposition 24, `convolvedFibPseudoInvolution n` is a pseudo-involution for every `n`. -/
theorem convolvedFibPseudoInvolution_isPseudoInvolution (n : ℕ) :
    IsPseudoInvolution (convolvedFibPseudoInvolution n) :=
  proposition24_powG_isPseudoInvolution fibPseudoInvolution_isPseudoInvolution n

/-- Displayed 9×9 lower-triangular entries of `convolvedFibPseudoInvolution 2`. -/
def convolvedFib2DisplayedEntries : List (List ℤ) :=
  [ [1], [2, 1], [5, 5, 1], [10, 20, 8, 1], [20, 75, 44, 11, 1],
    [38, 285, 212, 77, 14, 1], [71, 1138, 976, 448, 119, 17, 1],
    [130, 4820, 4476, 2390, 810, 170, 20, 1],
    [235, 21545, 20838, 12266, 4905, 1325, 230, 23, 1] ]

private theorem fibSeq_lt9 : ∀ m < 9,
    (fibSeq m : ℂ) = (([1, 1, 2, 3, 5, 8, 13, 21, 34] : List ℤ).getD m 0 : ℂ) := by
  have h2 : fibSeq 2 = 2 := by rw [fibSeq_add_two 0]; simp
  have h3 : fibSeq 3 = 3 := by rw [fibSeq_add_two 1, h2]; simp
  have h4 : fibSeq 4 = 5 := by rw [fibSeq_add_two 2, h3, h2]
  have h5 : fibSeq 5 = 8 := by rw [fibSeq_add_two 3, h4, h3]
  have h6 : fibSeq 6 = 13 := by rw [fibSeq_add_two 4, h5, h4]
  have h7 : fibSeq 7 = 21 := by rw [fibSeq_add_two 5, h6, h5]
  have h8 : fibSeq 8 = 34 := by rw [fibSeq_add_two 6, h7, h6]
  intro m hm; interval_cases m <;> simp [h2, h3, h4, h5, h6, h7, h8]

/-- Verification of all 45 displayed lower-triangular entries (rows `0..8`) of
`convolvedFibPseudoInvolution 2`. -/
theorem convolvedFibPseudoInvolution_two_entries_9x9 (n : Fin 9) (k : Fin (n.1 + 1)) :
    (convolvedFibPseudoInvolution 2).entry n.1 k.1 =
      (((convolvedFib2DisplayedEntries.getD n.1 []).getD k.1 0 : ℤ) : ℂ) := by
  rw [RiordanArray.entry_def, convolvedFibPseudoInvolution_g, convolvedFibPseudoInvolution_f]
  have hfib : ∀ m < 9, PowerSeries.coeff m (fibSeries ℂ) =
      (([1, 1, 2, 3, 5, 8, 13, 21, 34] : List ℤ).getD m 0 : ℂ) :=
    fun m hm ↦ by rw [coeff_fibSeries]; exact fibSeq_lt9 m hm
  have hg : ∀ m ≤ n.1, PowerSeries.coeff m (fibSeries ℂ ^ 2) =
      (([1, 2, 5, 10, 20, 38, 71, 130, 235] : List ℤ).getD m 0 : ℂ) := by
    intro m hm
    have hm9 : m < 9 := lt_of_le_of_lt hm n.2
    rw [sq, coeff_mul_eq_convMul (fun j hj ↦ hfib j (lt_of_le_of_lt hj hm9))
      (fun j hj ↦ hfib j (lt_of_le_of_lt hj hm9))]
    congr 1
    have hdec : ∀ i : Fin 9,
        convMul (fun j ↦ ([1, 1, 2, 3, 5, 8, 13, 21, 34] : List ℤ).getD j 0)
          (fun j ↦ ([1, 1, 2, 3, 5, 8, 13, 21, 34] : List ℤ).getD j 0) i.1 =
        ([1, 2, 5, 10, 20, 38, 71, 130, 235] : List ℤ).getD i.1 0 := by decide
    exact hdec ⟨m, hm9⟩
  have hf : ∀ m ≤ n.1, PowerSeries.coeff m (fibPseudoInvolutionF ℂ) =
      (([0, 1, 3, 9, 32, 126, 538, 2429, 11412] : List ℤ).getD m 0 : ℂ) :=
    fun m hm ↦ coeff_fibPseudoInvolutionF_lt9 m (lt_of_le_of_lt hm n.2)
  rw [coeff_mul_eq_convMul hg (fun m hm ↦ coeff_pow_eq_convPow hf k.1 m hm)]
  congr 1
  have hdec : ∀ (i : Fin 9) (j : Fin (i.1 + 1)),
      convMul (fun m ↦ ([1, 2, 5, 10, 20, 38, 71, 130, 235] : List ℤ).getD m 0)
        (convPow (fun m ↦ ([0, 1, 3, 9, 32, 126, 538, 2429, 11412] : List ℤ).getD m 0) j.1) i.1 =
        (convolvedFib2DisplayedEntries.getD i.1 []).getD j.1 0 := by decide
  exact hdec n k

private theorem fib2_inv_f_quad :
    (1 + X - X ^ 2) * ((convolvedFibPseudoInvolution 2)⁻¹).f ^ 2 +
      (1 + X - X ^ 2) * ((convolvedFibPseudoInvolution 2)⁻¹).f + (-X + X ^ 2) = 0 := by
  have hinv := (inv_of_isPseudoInvolution (convolvedFibPseudoInvolution_isPseudoInvolution 2)).2
  have hsub : PowerSeries.HasSubst (-X : ℂ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have h := congrArg (PowerSeries.subst (-X : ℂ⟦X⟧)) fibPseudoInvolutionF_quad
  rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero,
    PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at h
  rw [hinv, convolvedFibPseudoInvolution_f]; linear_combination h

private theorem fib2_aSeries_quad :
    (X - 1) * (convolvedFibPseudoInvolution 2).aSeries ^ 2 +
      (1 + X - X ^ 2) * (convolvedFibPseudoInvolution 2).aSeries + X * (1 + X - X ^ 2) = 0 := by
  have hAf := (convolvedFibPseudoInvolution 2).aSeries_mul_inv_f_eq_X
  have hmul := congrArg (fun u ↦ (convolvedFibPseudoInvolution 2).aSeries ^ 2 * u) fib2_inv_f_quad
  rw [mul_zero] at hmul
  have hX : X * ((X - 1) * (convolvedFibPseudoInvolution 2).aSeries ^ 2 +
      (1 + X - X ^ 2) * (convolvedFibPseudoInvolution 2).aSeries + X * (1 + X - X ^ 2)) = 0 := by
    linear_combination hmul - (1 + X - X ^ 2) * ((convolvedFibPseudoInvolution 2).aSeries *
      ((convolvedFibPseudoInvolution 2)⁻¹).f + X) * hAf -
      (1 + X - X ^ 2) * (convolvedFibPseudoInvolution 2).aSeries * hAf
  exact (mul_eq_zero.mp hX).resolve_left PowerSeries.X_ne_zero

private theorem fib2_zSeries_quad :
    let S := (1 + X - X ^ 2) ^ 2 *
      (convolvedFibPseudoInvolution 2).zSeries (isNormalized_convolvedFibPseudoInvolution 2)
    S ^ 2 - (1 + X - X ^ 2) * (2 + X - X ^ 2) * S -
      (1 + X - X ^ 2) * X * (1 - X) * (2 + X - X ^ 2) ^ 2 = 0 := by
  set S := (1 + X - X ^ 2) ^ 2 *
    (convolvedFibPseudoInvolution 2).zSeries (isNormalized_convolvedFibPseudoInvolution 2)
  have hzg := zSeries_mul_inv_f_eq_one_sub_inv_g (convolvedFibPseudoInvolution 2)
    (isNormalized_convolvedFibPseudoInvolution 2)
  have hinvg := (inv_of_isPseudoInvolution (convolvedFibPseudoInvolution_isPseudoInvolution 2)).1
  have hsub : PowerSeries.HasSubst (-X : ℂ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hF := congrArg (PowerSeries.subst (-X : ℂ⟦X⟧)) (fibSeries_mul_denom ℂ)
  rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub] at hF
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hF
  have hF2 : (fibSeries ℂ ^ 2).subst (-X : ℂ⟦X⟧) * (1 + X - X ^ 2) ^ 2 = 1 := by
    rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub, map_pow, PowerSeries.coe_substAlgHom,
      ← mul_pow]
    have : (fibSeries ℂ).subst (-X : ℂ⟦X⟧) * (1 + X - X ^ 2) = 1 := by linear_combination hF
    rw [this, one_pow]
  have hSf : S * ((convolvedFibPseudoInvolution 2)⁻¹).f = X * (1 - X) * (2 + X - X ^ 2) := by
    rw [show S * ((convolvedFibPseudoInvolution 2)⁻¹).f = (1 + X - X ^ 2) ^ 2 *
      ((convolvedFibPseudoInvolution 2).zSeries (isNormalized_convolvedFibPseudoInvolution 2) *
        ((convolvedFibPseudoInvolution 2)⁻¹).f) by ring, hzg, hinvg,
      convolvedFibPseudoInvolution_g]
    linear_combination -hF2
  have hmul := congrArg (fun u ↦ S ^ 2 * u) fib2_inv_f_quad
  rw [mul_zero] at hmul
  have hX : (X * (X - 1)) * (S ^ 2 - (1 + X - X ^ 2) * (2 + X - X ^ 2) * S -
      (1 + X - X ^ 2) * X * (1 - X) * (2 + X - X ^ 2) ^ 2) = 0 := by
    linear_combination hmul - (1 + X - X ^ 2) *
      (S * ((convolvedFibPseudoInvolution 2)⁻¹).f + X * (1 - X) * (2 + X - X ^ 2)) * hSf -
      (1 + X - X ^ 2) * S * hSf
  have hne : (X * (X - 1) : ℂ⟦X⟧) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0; simp [PowerSeries.coeff_succ_X_mul] at h1
  exact (mul_eq_zero.mp hX).resolve_left hne

/-- First 8 terms of the `A`-sequence of `convolvedFibPseudoInvolution 2`:
`1, 3, 0, 5, -15, 70, -310, 1455`. -/
theorem convolvedFibPseudoInvolution_two_aSeq_first8 (j : Fin 8) :
    (convolvedFibPseudoInvolution 2).aSeq j.1 =
      (([1, 3, 0, 5, -15, 70, -310, 1455] : List ℤ).getD j.1 0 : ℂ) := by
  rw [← RiordanArray.coeff_aSeries]
  refine coeff_eq_of_quad (a := [-1, 1]) (b := [1, 1, -1]) (c := [0, 1, 1, -1])
    (p := [1, 3, 0, 5, -15, 70, -310, 1455]) ?_ (by decide) ?_ (by decide) j.1 j.2
  · simp only [intPoly, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_zero, Int.cast_one, Int.cast_neg,
      map_zero, map_one, map_neg]
    linear_combination fib2_aSeries_quad
  · rw [RiordanArray.coeff_aSeries, RiordanArray.aSeq_zero, convolvedFibPseudoInvolution_f,
      coeff_one_fibPseudoInvolutionF]; simp

/-- First 8 terms of the `Z`-sequence of `convolvedFibPseudoInvolution 2`:
`2, 1, -5, 20, -77, 308, -1303, 5805`. -/
theorem convolvedFibPseudoInvolution_two_zSeq_first8 (j : Fin 8) :
    (convolvedFibPseudoInvolution 2).zSeq (isNormalized_convolvedFibPseudoInvolution 2) j.1 =
      (([2, 1, -5, 20, -77, 308, -1303, 5805] : List ℤ).getD j.1 0 : ℂ) := by
  rw [← RiordanArray.coeff_zSeries]
  refine coeff_eq_of_quad (a := [1, 4, 2, -8, -5, 8, 2, -4, 1])
    (b := [-2, -7, -2, 13, 5, -11, -1, 4, -1]) (c := [0, -4, -4, 11, 6, -11, -1, 4, -1])
    (p := [2, 1, -5, 20, -77, 308, -1303, 5805]) ?_ (by decide) ?_ (by decide) j.1 j.2
  · simp only [intPoly, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, map_zero, map_one, map_neg, map_ofNat]
    linear_combination fib2_zSeries_quad
  · have h10 := (convolvedFibPseudoInvolution 2).entry_succ_zero_eq_sum_zSeq
      (isNormalized_convolvedFibPseudoInvolution 2) 0
    have he10 := convolvedFibPseudoInvolution_two_entries_9x9 ⟨1, by omega⟩ ⟨0, by omega⟩
    have he00 := convolvedFibPseudoInvolution_two_entries_9x9 ⟨0, by omega⟩ ⟨0, by omega⟩
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at h10
    rw [he10, he00] at h10
    norm_num [convolvedFib2DisplayedEntries] at h10
    rw [RiordanArray.coeff_zSeries, ← h10]; norm_num

/-- The `A`-sequence of `convolvedFibPseudoInvolution 2` coincides with that of
`fibPseudoInvolution`. -/
theorem convolvedFibPseudoInvolution_two_aSeq_eq_fib :
    (convolvedFibPseudoInvolution 2).aSeq = fibPseudoInvolution.aSeq :=
  aSeq_powG fibPseudoInvolution 2

/-- The `A`-sequence of `convolvedFibPseudoInvolution 2` has infinitely many nonzero terms. -/
theorem convolvedFibPseudoInvolution_two_aSeq_infinite :
    Set.Infinite {j | (convolvedFibPseudoInvolution 2).aSeq j ≠ 0} := by
  by_contra hfin
  have hfin' : ¬ Set.Infinite
      {j | PowerSeries.coeff j (convolvedFibPseudoInvolution 2).aSeries ≠ 0} := by
    simpa only [RiordanArray.coeff_aSeries] using hfin
  rcases finite_support_imp_eq_poly hfin' with ⟨p, hp⟩
  refine not_isSquare_quartic 6 (-1) (-10) 5 (by norm_num) (by norm_num)
    ⟨2 * (Polynomial.X - 1) * p + (1 + Polynomial.X - Polynomial.X ^ 2), ?_⟩
  apply Polynomial.coe_injective
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, map_intCast,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, hp]
  push_cast
  linear_combination 4 * (X - 1) * fib2_aSeries_quad

/-- The `Z`-sequence of `convolvedFibPseudoInvolution 2` has infinitely many nonzero terms. -/
theorem convolvedFibPseudoInvolution_two_zSeq_infinite :
    Set.Infinite
      {j | (convolvedFibPseudoInvolution 2).zSeq
        (isNormalized_convolvedFibPseudoInvolution 2) j ≠ 0} := by
  by_contra hfin
  have hfin' : ¬ Set.Infinite
      {j | PowerSeries.coeff j
        ((convolvedFibPseudoInvolution 2).zSeries
          (isNormalized_convolvedFibPseudoInvolution 2)) ≠ 0} := by
    simpa only [RiordanArray.coeff_zSeries] using hfin
  rcases finite_support_imp_eq_poly hfin' with ⟨p, hp⟩
  let s : ℂ[X] := (1 + Polynomial.X - Polynomial.X ^ 2) ^ 2 * p
  have hs_quad :
      s ^ 2 - (1 + Polynomial.X - Polynomial.X ^ 2) * (2 + Polynomial.X - Polynomial.X ^ 2) * s -
        (1 + Polynomial.X - Polynomial.X ^ 2) * Polynomial.X * (1 - Polynomial.X) *
          (2 + Polynomial.X - Polynomial.X ^ 2) ^ 2 = 0 := by
    apply Polynomial.coe_injective
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [s, map_pow, map_add, map_sub, map_mul, map_one, map_ofNat, map_zero,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, hp]
    exact fib2_zSeries_quad
  have hs2 : s.eval 2 = 0 := by
    have h := congrArg (Polynomial.eval 2) hs_quad
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at h
    norm_num at h; exact h
  rcases Polynomial.dvd_iff_isRoot.mpr hs2 with ⟨t₁, ht₁⟩
  have ht₁m1 : t₁.eval (-1) = 0 := by
    have hs_m1 : s.eval (-1) = 0 := by
      have h := congrArg (Polynomial.eval (-1)) hs_quad
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at h
      norm_num at h; exact h
    rw [ht₁] at hs_m1; simp at hs_m1
    exact hs_m1.resolve_left (by norm_num)
  rcases Polynomial.dvd_iff_isRoot.mpr ht₁m1 with ⟨t₂, ht₂⟩
  have hst : s = (2 + Polynomial.X - Polynomial.X ^ 2) * (-t₂) := by
    rw [ht₁, ht₂, map_neg, map_one, show Polynomial.C (2 : ℂ) = 2 from map_ofNat _ 2]; ring
  refine not_isSquare_quartic 6 (-1) (-10) 5 (by norm_num) (by norm_num)
    ⟨2 * (-t₂) - (1 + Polynomial.X - Polynomial.X ^ 2), ?_⟩
  have hfac : (2 + Polynomial.X - Polynomial.X ^ 2) ^ 2 *
      ((2 * (-t₂) - (1 + Polynomial.X - Polynomial.X ^ 2)) ^ 2 -
        (1 + (6 : ℂ[X]) * Polynomial.X + ((-1 : ℤ) : ℂ[X]) * Polynomial.X ^ 2 +
          ((-10 : ℤ) : ℂ[X]) * Polynomial.X ^ 3 + (5 : ℂ[X]) * Polynomial.X ^ 4)) = 0 := by
    push_cast
    linear_combination 4 * hs_quad -
      (4 * (s + (2 + Polynomial.X - Polynomial.X ^ 2) * (-t₂)) -
        4 * (1 + Polynomial.X - Polynomial.X ^ 2) * (2 + Polynomial.X - Polynomial.X ^ 2)) * hst
  have hne : (2 + Polynomial.X - Polynomial.X ^ 2 : ℂ[X]) ^ 2 ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval 0) h0; simp at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

end Papers.arxiv_2105_12671
