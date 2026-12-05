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
public import PaperLib.Combinatorics.Riordan.Subgroups
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2105_12671.Defs

import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Pseudo-Involutions and Subgroups of the Riordan Group

This module formalizes Section 3 of Marshall and Nkwanta (`arXiv:2105.12671`), characterizing
involutions and pseudo-involutions in the Riordan group and across its standard subgroups:
Appell, Bell, Associated (Lagrange), Derivative, and Hitting-Time, together with counterexamples
and sharp repairs for the literal statements of Corollary 12 and Proposition 19.

## Main declarations

- **Proposition 11 & Corollary 12**: `proposition11`, `corollary12_repaired`,
  `corollary12_literal_counterexample`.
- **Proposition 13**: `proposition13`.
- **Proposition 14 & Example 15 (Appell subgroup)**: `proposition14`, `example15Array`,
  `example15Array_mem_appellSubgroup`, `example15Array_isPseudoInvolution`.
- **Propositions 16–18 (Bell, Associated/Lagrange, Derivative subgroups)**: `proposition16`,
  `proposition17`, `proposition18`.
- **Proposition 19 (Hitting-time subgroup)**: `proposition19_literal_no_powerSeries`,
  `proposition19_repaired`.
-/

public section

namespace Papers.arxiv_2105_12671

open Combinatorics PowerSeries

section GeneralRing

variable {R : Type*} [CommRing R]

private theorem hasSubst_neg_f (D : RiordanArray R) : PowerSeries.HasSubst (-D.f) :=
  .of_constantCoeff_zero' (by simp [D.constantCoeff_f])

private theorem subst_neg_eq_neg_subst {φ u : R⟦X⟧} (hu : PowerSeries.HasSubst u) :
    (-φ).subst u = -(φ.subst u) := by
  rw [← PowerSeries.coe_substAlgHom (R := R) hu, map_neg]

private theorem derivative_mul_subst_eq_one_of_comp_inv {f : R⟦X⟧} (hf0 : constantCoeff f = 0)
    (hF : (-f).subst (-f) = X) :
    PowerSeries.derivative f * (PowerSeries.derivative f).subst (-f) = 1 := by
  have hsub : PowerSeries.HasSubst (-f) := .of_constantCoeff_zero' (by simp [hf0])
  have hdiff := congrArg (PowerSeries.derivative (R := R)) hF
  rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_X, map_neg,
    subst_neg_eq_neg_subst hsub, neg_mul_neg, mul_comm] at hdiff
  exact hdiff

/-! ### 1. Proposition 11, Corollary 12, and Proposition 13 -/

/-- Proposition 11: a Riordan matrix `D = (g, F)` is an involution if and only if
`g(z) * g(F(z)) = 1` and `F(F(z)) = z`. -/
theorem proposition11 (D : RiordanArray R) :
    IsInvolution D ↔ D.g * D.g.subst D.f = 1 ∧ D.f.subst D.f = X := by
  rw [isInvolution_iff, RiordanArray.ext_iff, RiordanArray.mul_g, RiordanArray.mul_f,
    RiordanArray.one_g, RiordanArray.one_f]

/-- Sharp repaired Corollary 12: a Riordan matrix `D = (g, f)` is a pseudo-involution if and
only if `g(z) * g(-f(z)) = 1` and `-f(-f(z)) = z`. -/
theorem corollary12_repaired (D : RiordanArray R) :
    IsPseudoInvolution D ↔ D.g * D.g.subst (-D.f) = 1 ∧ (-D.f).subst (-D.f) = X := by
  rw [isPseudoInvolution_def, proposition11 (D * signMatrix R), mul_signMatrix_g,
    mul_signMatrix_f]

/-- Proposition 13: a Riordan matrix `A` is a pseudo-involution if and only if `A⁻¹` is a
pseudo-involution. -/
theorem proposition13 (A : RiordanArray R) :
    IsPseudoInvolution A ↔ IsPseudoInvolution A⁻¹ := by
  rw [isPseudoInvolution_iff, isPseudoInvolution_iff_mul_left, isInvolution_iff]
  constructor
  · intro h
    have hinv := congrArg Inv.inv h
    simp only [mul_inv_rev, signMatrix_inv, inv_one] at hinv
    exact hinv
  · intro h
    have hinv := congrArg Inv.inv h
    simp only [mul_inv_rev, signMatrix_inv, inv_inv, inv_one] at hinv
    exact hinv

/-! ### 2. Subgroups: Appell, Bell, Associated (Lagrange), Derivative, and Hitting-Time -/

/-- Proposition 14: an element `D = (g, z)` of the Appell subgroup is a pseudo-involution if
and only if `g(z) * g(-z) = 1`. -/
theorem proposition14 {D : RiordanArray R} (hD : D ∈ RiordanArray.appellSubgroup R) :
    IsPseudoInvolution D ↔ D.g * D.g.subst (-X) = 1 := by
  have hf : D.f = X := RiordanArray.mem_appellSubgroup.mp hD
  have hsub : PowerSeries.HasSubst (-X : R⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hXX : (-X : R⟦X⟧).subst (-X : R⟦X⟧) = X := by
    rw [subst_neg_X (R := R) hsub, neg_neg]
  rw [corollary12_repaired, hf, hXX]
  simp

/-- Proposition 16: an element `D` of the Bell subgroup (`D.f = z * D.g`) is a pseudo-involution
if and only if `-D.f` is a compositional involution (`-f(-f(z)) = z`). -/
theorem proposition16 {D : RiordanArray R} (hD : D ∈ RiordanArray.bellSubgroup R) :
    IsPseudoInvolution D ↔ IsCompositionalInvolution (-D.f) := by
  rw [corollary12_repaired, isCompositionalInvolution_iff]
  refine ⟨And.right, fun hF ↦ ⟨?_, hF⟩⟩
  have hbell : D.f = X * D.g := RiordanArray.mem_bellSubgroup.mp hD
  have hsub : PowerSeries.HasSubst (-D.f) := hasSubst_neg_f D
  have hstep : X * (D.g * D.g.subst (-D.f)) = X * 1 := by
    calc
      X * (D.g * D.g.subst (-D.f))
          = (X * D.g) * D.g.subst (-D.f) := (mul_assoc _ _ _).symm
      _ = D.f * D.g.subst (-D.f) := by rw [← hbell]
      _ = (-(-D.f)) * D.g.subst (-D.f) := by rw [neg_neg]
      _ = (-X : R⟦X⟧).subst (-D.f) * D.g.subst (-D.f) := by rw [subst_neg_X hsub]
      _ = ((-X) * D.g).subst (-D.f) := (PowerSeries.subst_mul hsub (-X) D.g).symm
      _ = (-(X * D.g)).subst (-D.f) := by rw [neg_mul]
      _ = (-D.f).subst (-D.f) := by rw [← hbell]
      _ = X := hF
      _ = X * 1 := (mul_one X).symm
  have hshift := congrArg PowerSeries.shift hstep
  simpa only [PowerSeries.shift_X_mul] using hshift

/-- Proposition 17: an element `D = (1, f)` of the Associated (Lagrange) subgroup is a
pseudo-involution if and only if `-D.f` is a compositional involution. -/
theorem proposition17 {D : RiordanArray R} (hD : D ∈ RiordanArray.lagrangeSubgroup R) :
    IsPseudoInvolution D ↔ IsCompositionalInvolution (-D.f) := by
  have hg : D.g = 1 := RiordanArray.mem_lagrangeSubgroup.mp hD
  rw [corollary12_repaired, isCompositionalInvolution_iff, hg, PowerSeries.subst_one, one_mul]
  simp

/-- Proposition 18: an element `D = (f', f)` of the Derivative subgroup is a pseudo-involution
if and only if `-D.f` is a compositional involution. -/
theorem proposition18 {D : RiordanArray R} (hD : D ∈ RiordanArray.derivativeSubgroup R) :
    IsPseudoInvolution D ↔ IsCompositionalInvolution (-D.f) := by
  rw [corollary12_repaired, isCompositionalInvolution_iff]
  refine ⟨And.right, fun hF ↦ ⟨?_, hF⟩⟩
  have hder : D.g = PowerSeries.derivative D.f := RiordanArray.mem_derivativeSubgroup.mp hD
  rw [hder]
  exact derivative_mul_subst_eq_one_of_comp_inv D.constantCoeff_f hF

/-- Sharp repaired Proposition 19: an element `D` of the Hitting-time subgroup
(`D.g * D.f = z * D.f'`) is a pseudo-involution if and only if `-D.f` is a compositional
involution. -/
theorem proposition19_repaired {D : RiordanArray R}
    (hD : D ∈ RiordanArray.hittingTimeSubgroup R) :
    IsPseudoInvolution D ↔ IsCompositionalInvolution (-D.f) := by
  rw [corollary12_repaired, isCompositionalInvolution_iff]
  refine ⟨And.right, fun hF ↦ ⟨?_, hF⟩⟩
  have hHT : D.g * D.f = X * PowerSeries.derivative D.f :=
    RiordanArray.mem_hittingTimeSubgroup.mp hD
  have hsub : PowerSeries.HasSubst (-D.f) := hasSubst_neg_f D
  have hchain : PowerSeries.derivative D.f * (PowerSeries.derivative D.f).subst (-D.f) = 1 :=
    derivative_mul_subst_eq_one_of_comp_inv D.constantCoeff_f hF
  have hf_sub : D.f.subst (-D.f) = -X := by
    have hneg : -(D.f.subst (-D.f)) = X := by
      rw [← subst_neg_eq_neg_subst hsub, hF]
    calc
      D.f.subst (-D.f) = -(-(D.f.subst (-D.f))) := (neg_neg _).symm
      _ = -X := by rw [hneg]
  have hHT_sub : D.g.subst (-D.f) * X = D.f * (PowerSeries.derivative D.f).subst (-D.f) := by
    have h1 := congrArg (PowerSeries.subst (-D.f)) hHT
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub,
      hf_sub] at h1
    have h2 := congrArg Neg.neg h1
    simpa [mul_neg, neg_mul] using h2
  have hprod : (D.g * D.g.subst (-D.f)) * (X * D.f) = 1 * (X * D.f) := by
    calc
      (D.g * D.g.subst (-D.f)) * (X * D.f)
          = (D.g * D.f) * (D.g.subst (-D.f) * X) := by ring
      _ = (X * PowerSeries.derivative D.f) *
            (D.f * (PowerSeries.derivative D.f).subst (-D.f)) := by rw [hHT, hHT_sub]
      _ = (PowerSeries.derivative D.f * (PowerSeries.derivative D.f).subst (-D.f)) *
            (X * D.f) := by ring
      _ = 1 * (X * D.f) := by rw [hchain]
  have hfactor : D.f = X * PowerSeries.shift D.f :=
    (PowerSeries.X_mul_shift_of_constantCoeff_zero D.constantCoeff_f).symm
  have hX2 : X * (X * ((D.g * D.g.subst (-D.f)) * PowerSeries.shift D.f)) =
      X * (X * (1 * PowerSeries.shift D.f)) := by
    calc
      X * (X * ((D.g * D.g.subst (-D.f)) * PowerSeries.shift D.f))
          = (D.g * D.g.subst (-D.f)) * (X * (X * PowerSeries.shift D.f)) := by ring
      _ = (D.g * D.g.subst (-D.f)) * (X * D.f) :=
          congrArg (fun p ↦ (D.g * D.g.subst (-D.f)) * (X * p)) hfactor.symm
      _ = 1 * (X * D.f) := hprod
      _ = 1 * (X * (X * PowerSeries.shift D.f)) := congrArg (fun p ↦ 1 * (X * p)) hfactor
      _ = X * (X * (1 * PowerSeries.shift D.f)) := by ring
  have hshift1 := congrArg PowerSeries.shift hX2
  simp only [PowerSeries.shift_X_mul] at hshift1
  have hshift2 := congrArg PowerSeries.shift hshift1
  simp only [PowerSeries.shift_X_mul] at hshift2
  exact D.isUnit_shift_f.mul_right_cancel hshift2

end GeneralRing

/-! ### 3. Counterexamples to Literal Corollary 12 & Proposition 19, and Example 15 -/

/-- Counterexample to the literal statement of Corollary 12: for the Pascal Riordan matrix `P`,
the pair `(P.g, -P.f) = P * M` satisfies `P.g * P.g.subst (-P.f) = 1` and
`(-P.f).subst (-P.f) = X`, yet `P * M` is NOT a pseudo-involution (it is an involution). -/
theorem corollary12_literal_counterexample :
    let P : RiordanArray ℂ := RiordanArray.pascal ℂ
    (P.g * P.g.subst (-P.f) = 1 ∧ (-P.f).subst (-P.f) = X) ∧
      ¬ IsPseudoInvolution (P * signMatrix ℂ) := by
  let P : RiordanArray ℂ := RiordanArray.pascal ℂ
  have hsub : PowerSeries.HasSubst (-P.f) := hasSubst_neg_f P
  have h1pf : 1 + P.f = P.g := by
    have hmul : (1 - X : ℂ⟦X⟧) * (1 + P.f) = (1 - X : ℂ⟦X⟧) * P.g := by
      rw [RiordanArray.pascal_g, RiordanArray.pascal_f, mul_add, mul_one,
        ← mul_assoc, mul_comm (1 - X : ℂ⟦X⟧) X, mul_assoc, one_sub_X_mul_invOneSubX]
      ring
    have hu : IsUnit (1 - X : ℂ⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    exact hu.mul_left_cancel hmul
  have hg : P.g * P.g.subst (-P.f) = 1 := by
    have h1 := congrArg (PowerSeries.subst (-P.f)) (one_sub_X_mul_invOneSubX ℂ)
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_sub hsub, PowerSeries.subst_one,
      PowerSeries.subst_X hsub, sub_neg_eq_add, h1pf, ← RiordanArray.pascal_g] at h1
    exact h1
  have hf : (-P.f).subst (-P.f) = X := by
    have hbell : P.f = X * P.g :=
      RiordanArray.mem_bellSubgroup.mp (RiordanArray.pascal_mem_bellSubgroup ℂ)
    calc
      (-P.f).subst (-P.f) = (-(X * P.g)).subst (-P.f) := by rw [← hbell]
      _ = ((-X) * P.g).subst (-P.f) := by rw [neg_mul]
      _ = (-X : ℂ⟦X⟧).subst (-P.f) * P.g.subst (-P.f) := PowerSeries.subst_mul hsub (-X) P.g
      _ = P.f * P.g.subst (-P.f) := by rw [subst_neg_X hsub, neg_neg]
      _ = X * (P.g * P.g.subst (-P.f)) := by rw [hbell, mul_assoc]
      _ = X := by rw [hg, mul_one]
  refine ⟨⟨hg, hf⟩, ?_⟩
  intro h
  rw [isPseudoInvolution_iff] at h
  have hP2 : P * P = 1 := by
    simpa only [P, mul_assoc, signMatrix_mul_self, mul_one] using h
  have h10 := congrArg (fun D : RiordanArray ℂ ↦ D.toMatrix 1 0) hP2
  rw [RiordanArray.toMatrix_mul, Matrix.ltMul_apply, Finset.sum_range_succ,
    Finset.sum_range_one, RiordanArray.toMatrix_one] at h10
  simp only [P, RiordanArray.toMatrix_apply, RiordanArray.pascal_entry] at h10
  have hone10 : (1 : Matrix ℕ ℕ ℂ) 1 0 = 0 := by simp
  rw [hone10] at h10
  norm_num at h10

private theorem isUnit_constantCoeff_one_sub_C_X (k : ℝ) :
    IsUnit (PowerSeries.constantCoeff (1 - PowerSeries.C (k : ℂ) * X)) := by
  simp

private theorem isUnit_constantCoeff_one_add_C_X (k : ℝ) :
    IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.C (k : ℂ) * X)) := by
  simp

/-- Example 15: for any real parameter `k`, the Appell Riordan array
`((1 + k z) / (1 - k z), z)`. -/
noncomputable def example15Array (k : ℝ) : RiordanArray ℂ :=
  RiordanArray.appellOf
    ((1 + PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 - PowerSeries.C (k : ℂ) * X))
    (by
      rw [map_mul]
      exact (isUnit_constantCoeff_one_add_C_X k).mul
        (isUnit_constantCoeff_ringInverse (isUnit_constantCoeff_one_sub_C_X k)))

/-- Unfolding identity for `example15Array`. -/
theorem example15Array_def (k : ℝ) :
    example15Array k =
      RiordanArray.appellOf
        ((1 + PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 - PowerSeries.C (k : ℂ) * X))
        (by
          rw [map_mul]
          exact (isUnit_constantCoeff_one_add_C_X k).mul
            (isUnit_constantCoeff_ringInverse (isUnit_constantCoeff_one_sub_C_X k))) := by
  rfl

/-- First generating series of `example15Array k`. -/
@[simp]
theorem example15Array_g (k : ℝ) :
    (example15Array k).g =
      (1 + PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 - PowerSeries.C (k : ℂ) * X) := by
  rw [example15Array_def, RiordanArray.appellOf_g]

/-- Second generating series of `example15Array k`. -/
@[simp]
theorem example15Array_f (k : ℝ) : (example15Array k).f = X := by
  rw [example15Array_def, RiordanArray.appellOf_f]

/-- Example 15: `example15Array k` belongs to the Appell subgroup for every `k : ℝ`. -/
theorem example15Array_mem_appellSubgroup (k : ℝ) :
    example15Array k ∈ RiordanArray.appellSubgroup ℂ := by
  rw [example15Array_def]
  exact RiordanArray.appellOf_mem _ _

/-- Example 15: `example15Array k` is a pseudo-involution for every `k : ℝ`. -/
theorem example15Array_isPseudoInvolution (k : ℝ) :
    IsPseudoInvolution (example15Array k) := by
  rw [proposition14 (example15Array_mem_appellSubgroup k), example15Array_g]
  have hsub : PowerSeries.HasSubst (-X : ℂ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  have hneg0 : PowerSeries.constantCoeff (-X : ℂ⟦X⟧) = 0 := by simp
  have hC : (PowerSeries.C (k : ℂ)).subst (-X) = PowerSeries.C (k : ℂ) := by
    rw [← PowerSeries.coe_substAlgHom (R := ℂ) hsub]
    exact (PowerSeries.substAlgHom hsub).commutes (k : ℂ)
  have h1 : (1 + PowerSeries.C (k : ℂ) * X).subst (-X) = 1 - PowerSeries.C (k : ℂ) * X := by
    rw [PowerSeries.subst_add hsub, PowerSeries.subst_one, PowerSeries.subst_mul hsub,
      hC, PowerSeries.subst_X hsub]
    ring
  have h2 : (1 - PowerSeries.C (k : ℂ) * X).subst (-X) = 1 + PowerSeries.C (k : ℂ) * X := by
    rw [PowerSeries.subst_sub hsub, PowerSeries.subst_one, PowerSeries.subst_mul hsub,
      hC, PowerSeries.subst_X hsub]
    ring
  rw [PowerSeries.subst_mul hsub, h1,
    subst_ringInverse (isUnit_constantCoeff_one_sub_C_X k) hneg0, h2]
  have hm1 : (1 + PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 + PowerSeries.C (k : ℂ) * X) = 1 :=
    mul_ringInverse_of_isUnit_constantCoeff (isUnit_constantCoeff_one_add_C_X k)
  have hm2 : (1 - PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 - PowerSeries.C (k : ℂ) * X) = 1 :=
    mul_ringInverse_of_isUnit_constantCoeff (isUnit_constantCoeff_one_sub_C_X k)
  calc
    (1 + PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 - PowerSeries.C (k : ℂ) * X) *
        ((1 - PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 + PowerSeries.C (k : ℂ) * X))
        = ((1 + PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 + PowerSeries.C (k : ℂ) * X)) *
            ((1 - PowerSeries.C (k : ℂ) * X) * Ring.inverse (1 - PowerSeries.C (k : ℂ) * X)) := by
          ring
    _ = 1 * 1 := by rw [hm1, hm2]
    _ = 1 := one_mul 1

/-- Disproof of the literal formula `g(z) = f'(z) / f(z)` in Proposition 19: for any formal power
series `f ∈ ℂ⟦X⟧` with `f(0) = 0` and `f'(0) ≠ 0`, there is no formal power series `g ∈ ℂ⟦X⟧`
satisfying `g * f = f'`. -/
theorem proposition19_literal_no_powerSeries {f : ℂ⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    ¬ ∃ g : ℂ⟦X⟧, g * f = PowerSeries.derivative f := by
  rintro ⟨g, hg⟩
  have h0 := congrArg PowerSeries.constantCoeff hg
  rw [map_mul, hf0, mul_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_derivative] at h0
  simp only [Nat.cast_zero, zero_add, mul_one] at h0
  exact hf1 h0.symm

end Papers.arxiv_2105_12671
