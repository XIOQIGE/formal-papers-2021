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
public import Papers.arxiv_2105_12671.LucasAndFibonacciPI
public import Papers.arxiv_2105_12671.Subgroups

import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Constructing Pseudo-Involutions Starting with `f(z)`

This module formalizes Section 6 of Marshall and Nkwanta (`arXiv:2105.12671`), covering:

- **Theorem 25**: for a formal power series `f` with `f(0) = 0`, `f'(0) ≠ 0`, and `-f(-f(z)) = z`,
  the set of invertible power series `g` making `(g, f)` a pseudo-involution forms a subgroup of
  `ℂ⟦X⟧ˣ` containing `1`, `f(z)/z`, `f'(z)`, and `z f'(z)/f(z)`, and is infinite whenever `-f`
  has exact compositional order `2` (sharp against `f(z) = -z`, where the subgroup is `{1, -1}`).
- **Subsection 6.1**: construction of four Fibonacci-type pseudo-involutions sharing
  `f = fibPseudoInvolutionF ℂ` in the Associated (Lagrange), Bell, Derivative, and Hitting-Time
  subgroups, verification of the closed-form derivative `f'(z)` and all four displayed 10×10
  lower-triangular matrices, and pairwise distinctness of all six Fibonacci-type
  pseudo-involutions sharing `f`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2105_12671

open Combinatorics PowerSeries
open scoped BigOperators

/-! ### Private Algebraic and Truncation Helpers -/

private theorem X_mul_shift_eq {R : Type*} [CommRing R] {φ : R⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) : X * PowerSeries.shift φ = φ := by
  ext n; cases n with
  | zero => simp [hφ]
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_shift]

private theorem isUnit_constantCoeff_shift {f : ℂ⟦X⟧} (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    IsUnit (PowerSeries.constantCoeff (PowerSeries.shift f)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift, isUnit_iff_ne_zero]
  exact hf1

private theorem isUnit_constantCoeff_derivative {f : ℂ⟦X⟧} (hf1 : PowerSeries.coeff 1 f ≠ 0) :
    IsUnit (PowerSeries.constantCoeff (PowerSeries.derivative f)) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
    isUnit_iff_ne_zero]
  simpa using hf1

private theorem derivative_natCast_eq_zero (n : ℕ) : PowerSeries.derivative (n : ℂ⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ℂ)) n, PowerSeries.derivative_C]

private theorem derivative_X_pow (k : ℕ) :
    PowerSeries.derivative ((X : ℂ⟦X⟧) ^ (k + 1)) = ((k + 1 : ℕ) : ℂ⟦X⟧) * X ^ k := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, PowerSeries.derivative_X, smul_eq_mul, mul_one,
    nsmul_eq_mul]

private def convMul (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

private def convPow (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => convMul (convPow a k) a n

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
    exact coeff_mul_eq_convMul (fun j hj ↦ coeff_pow_eq_convPow hF k j (le_trans hj hm))
      (fun j hj ↦ hF j (le_trans hj hm))

private theorem coeff_eq_of_mul_sub_zero {N : ℕ} {U F : ℂ⟦X⟧} {p : List ℤ}
    (hU0 : PowerSeries.coeff 0 U ≠ 0)
    (hprod : ∀ n < N,
      PowerSeries.coeff n (U * (F - PowerSeries.mk fun m ↦ (p.getD m 0 : ℂ))) = 0) :
    ∀ n < N, PowerSeries.coeff n F = (p.getD n 0 : ℂ) := by
  let P : ℂ⟦X⟧ := PowerSeries.mk fun m ↦ (p.getD m 0 : ℂ)
  have hP : ∀ m, PowerSeries.coeff m P = (p.getD m 0 : ℂ) := fun m ↦ PowerSeries.coeff_mk m _
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hc := hprod n hn
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at hc
    have hrest : ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) U * PowerSeries.coeff (n - (k + 1)) (F - P) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : n - (k + 1) < n := by have := Finset.mem_range.mp hk; omega
      rw [map_sub, ih (n - (k + 1)) hlt (lt_trans hlt hn), hP, sub_self, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, map_sub, hP] at hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hU0)

/-! ### 1. Theorem 25: Subgroup of `g`'s for a Fixed `f` (`main.tex:377–397`) -/

/-- Theorem 25: given `f ∈ ℂ⟦X⟧` with `f(0) = 0`, `[X¹] f ≠ 0`, and `-f(-f(z)) = z`, the units
`g ∈ ℂ⟦X⟧ˣ` for which `(g, f)` is a Riordan pseudo-involution form a subgroup of `ℂ⟦X⟧ˣ`. -/
noncomputable def pseudoInvolutionGSubgroup (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : IsCompositionalInvolution (-f)) : Subgroup ℂ⟦X⟧ˣ where
  carrier :=
    {u : ℂ⟦X⟧ˣ | IsPseudoInvolution
      ⟨(u : ℂ⟦X⟧), f, PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit, hf0,
        isUnit_iff_ne_zero.mpr hf1⟩}
  one_mem' := by
    change IsPseudoInvolution ⟨((1 : ℂ⟦X⟧ˣ) : ℂ⟦X⟧), f, _, hf0, _⟩
    rw [corollary12_repaired]
    exact ⟨by simp, isCompositionalInvolution_iff.mp hcomp⟩
  mul_mem' {u₁ u₂} h₁ h₂ := by
    have hsub : PowerSeries.HasSubst (-f) := .of_constantCoeff_zero' (by simp [hf0])
    change IsPseudoInvolution ⟨(u₁ : ℂ⟦X⟧), f, _, hf0, _⟩ at h₁
    change IsPseudoInvolution ⟨(u₂ : ℂ⟦X⟧), f, _, hf0, _⟩ at h₂
    change IsPseudoInvolution ⟨((u₁ * u₂ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧), f, _, hf0, _⟩
    rw [corollary12_repaired] at h₁ h₂ ⊢
    dsimp only at h₁ h₂ ⊢
    refine ⟨?_, isCompositionalInvolution_iff.mp hcomp⟩
    rw [Units.val_mul, PowerSeries.subst_mul hsub]
    linear_combination (u₂ : ℂ⟦X⟧) * (u₂ : ℂ⟦X⟧).subst (-f) * h₁.1 + h₂.1
  inv_mem' {u} hu := by
    have hsub : PowerSeries.HasSubst (-f) := .of_constantCoeff_zero' (by simp [hf0])
    change IsPseudoInvolution ⟨(u : ℂ⟦X⟧), f, _, hf0, _⟩ at hu
    change IsPseudoInvolution ⟨((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧), f, _, hf0, _⟩
    rw [corollary12_repaired] at hu ⊢
    dsimp only at hu ⊢
    refine ⟨?_, isCompositionalInvolution_iff.mp hcomp⟩
    have hinv_mul : ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) * (u : ℂ⟦X⟧) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv_sub : ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧).subst (-f) * (u : ℂ⟦X⟧).subst (-f) = 1 := by
      rw [← PowerSeries.subst_mul hsub, hinv_mul, PowerSeries.subst_one]
    linear_combination -((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) * ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧).subst (-f) * hu.1 +
      ((u⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧).subst (-f) * (u : ℂ⟦X⟧).subst (-f) * hinv_mul + hinv_sub

/-- Definitional carrier formula for `pseudoInvolutionGSubgroup`. -/
theorem pseudoInvolutionGSubgroup_def (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : IsCompositionalInvolution (-f)) :
    (pseudoInvolutionGSubgroup f hf0 hf1 hcomp : Set ℂ⟦X⟧ˣ) =
      {u : ℂ⟦X⟧ˣ | IsPseudoInvolution
        ⟨(u : ℂ⟦X⟧), f, PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit, hf0,
          isUnit_iff_ne_zero.mpr hf1⟩} := by rfl

/-- Membership characterization for `pseudoInvolutionGSubgroup`: a unit `u` belongs to the
subgroup if and only if `u(z) * u(-f(z)) = 1`. -/
@[simp]
theorem mem_pseudoInvolutionGSubgroup_iff {f : ℂ⟦X⟧}
    {hf0 : PowerSeries.constantCoeff f = 0} {hf1 : PowerSeries.coeff 1 f ≠ 0}
    {hcomp : IsCompositionalInvolution (-f)} {u : ℂ⟦X⟧ˣ} :
    u ∈ pseudoInvolutionGSubgroup f hf0 hf1 hcomp ↔
      (u : ℂ⟦X⟧) * (u : ℂ⟦X⟧).subst (-f) = 1 := by
  change IsPseudoInvolution ⟨(u : ℂ⟦X⟧), f, _, hf0, _⟩ ↔ _
  rw [corollary12_repaired]
  exact and_iff_left (isCompositionalInvolution_iff.mp hcomp)

/-- The unit `1` (Associated / Lagrange subgroup, Proposition 17) lies in
`pseudoInvolutionGSubgroup`. -/
theorem one_mem_pseudoInvolutionGSubgroup (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : IsCompositionalInvolution (-f)) :
    (1 : ℂ⟦X⟧ˣ) ∈ pseudoInvolutionGSubgroup f hf0 hf1 hcomp := by
  let D : RiordanArray ℂ :=
    ⟨((1 : ℂ⟦X⟧ˣ) : ℂ⟦X⟧), f, PowerSeries.isUnit_iff_constantCoeff.mp (1 : ℂ⟦X⟧ˣ).isUnit,
      hf0, isUnit_iff_ne_zero.mpr hf1⟩
  exact (proposition17 (show D ∈ RiordanArray.lagrangeSubgroup ℂ from rfl)).mpr hcomp

/-- `PowerSeries.shift f` (`f(z)/z`, Bell subgroup, Proposition 16) lies in
`pseudoInvolutionGSubgroup`. -/
theorem shift_mem_pseudoInvolutionGSubgroup (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : IsCompositionalInvolution (-f)) :
    ∃ u ∈ pseudoInvolutionGSubgroup f hf0 hf1 hcomp, (u : ℂ⟦X⟧) = PowerSeries.shift f := by
  have hu : IsUnit (PowerSeries.shift f) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_shift hf1)
  refine ⟨hu.unit, ?_, IsUnit.unit_spec hu⟩
  let D : RiordanArray ℂ :=
    ⟨(hu.unit : ℂ⟦X⟧), f, PowerSeries.isUnit_iff_constantCoeff.mp hu.unit.isUnit,
      hf0, isUnit_iff_ne_zero.mpr hf1⟩
  have hmem : D ∈ RiordanArray.bellSubgroup ℂ := by
    rw [RiordanArray.mem_bellSubgroup]
    change f = X * (hu.unit : ℂ⟦X⟧)
    rw [IsUnit.unit_spec hu, X_mul_shift_eq hf0]
  exact (proposition16 hmem).mpr hcomp

/-- `PowerSeries.derivative f` (`f'(z)`, Derivative subgroup, Proposition 18) lies in
`pseudoInvolutionGSubgroup`. -/
theorem derivative_mem_pseudoInvolutionGSubgroup (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : IsCompositionalInvolution (-f)) :
    ∃ u ∈ pseudoInvolutionGSubgroup f hf0 hf1 hcomp, (u : ℂ⟦X⟧) = PowerSeries.derivative f := by
  have hu : IsUnit (PowerSeries.derivative f) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_derivative hf1)
  refine ⟨hu.unit, ?_, IsUnit.unit_spec hu⟩
  let D : RiordanArray ℂ :=
    ⟨(hu.unit : ℂ⟦X⟧), f, PowerSeries.isUnit_iff_constantCoeff.mp hu.unit.isUnit,
      hf0, isUnit_iff_ne_zero.mpr hf1⟩
  exact (proposition18 (by rw [RiordanArray.mem_derivativeSubgroup]; exact IsUnit.unit_spec hu)).mpr
    hcomp

/-- `f'(z) * (f(z)/z)⁻¹` (`z f'(z)/f(z)`, Hitting-Time subgroup, Proposition 19) lies in
`pseudoInvolutionGSubgroup`. -/
theorem hittingTime_g_mem_pseudoInvolutionGSubgroup (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : IsCompositionalInvolution (-f)) :
    ∃ u ∈ pseudoInvolutionGSubgroup f hf0 hf1 hcomp,
      (u : ℂ⟦X⟧) = PowerSeries.derivative f * Ring.inverse (PowerSeries.shift f) := by
  have hsh := isUnit_constantCoeff_shift hf1
  have hu : IsUnit (PowerSeries.derivative f * Ring.inverse (PowerSeries.shift f)) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_derivative hf1)).mul
      (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_ringInverse hsh))
  refine ⟨hu.unit, ?_, IsUnit.unit_spec hu⟩
  let D : RiordanArray ℂ :=
    ⟨(hu.unit : ℂ⟦X⟧), f, PowerSeries.isUnit_iff_constantCoeff.mp hu.unit.isUnit,
      hf0, isUnit_iff_ne_zero.mpr hf1⟩
  have hmem : D ∈ RiordanArray.hittingTimeSubgroup ℂ := by
    rw [RiordanArray.mem_hittingTimeSubgroup]
    change (hu.unit : ℂ⟦X⟧) * f = X * PowerSeries.derivative f
    rw [IsUnit.unit_spec hu]
    linear_combination PowerSeries.derivative f * Ring.inverse (PowerSeries.shift f) *
      (X_mul_shift_eq hf0).symm +
      X * PowerSeries.derivative f * ringInverse_mul_of_isUnit_constantCoeff hsh
  exact (proposition19_repaired hmem).mpr hcomp

/-- Theorem 25 (infinitude): if `-f` has exact compositional order `2`, then
`pseudoInvolutionGSubgroup f hf0 hf1 ...` is infinite. -/
theorem theorem25_infinite (f : ℂ⟦X⟧)
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hcomp : HasCompositionalOrderTwo (-f)) :
    Set.Infinite
      (pseudoInvolutionGSubgroup f hf0 hf1
        (isCompositionalInvolution_iff.mpr (hasCompositionalOrderTwo_iff.mp hcomp).1) :
          Set ℂ⟦X⟧ˣ) := by
  have hF : (-f).subst (-f) = X := (hasCompositionalOrderTwo_iff.mp hcomp).1
  have hFne : -f ≠ X := (hasCompositionalOrderTwo_iff.mp hcomp).2
  have hsub : PowerSeries.HasSubst (-f) := .of_constantCoeff_zero' (by simp [hf0])
  have h1 : ∀ c : ℕ, IsUnit (1 + PowerSeries.C (c : ℂ) * X : ℂ⟦X⟧) := fun c ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have h2 : ∀ c : ℕ, IsUnit (1 + PowerSeries.C (c : ℂ) * (-f) : ℂ⟦X⟧) := fun c ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hf0]
  let φ : ℕ → ℂ⟦X⟧ˣ := fun c ↦ (h1 c).unit * ((h2 c).unit)⁻¹
  let ψ : ℂ⟦X⟧ˣ →* ℂ⟦X⟧ˣ := Units.map (PowerSeries.substAlgHom hsub).toRingHom.toMonoidHom
  refine Set.infinite_of_injective_forall_mem (f := φ) ?_ ?_
  · intro c₁ c₂ heq
    have hmul : (h1 c₁).unit * (h2 c₂).unit = (h1 c₂).unit * (h2 c₁).unit := calc
      (h1 c₁).unit * (h2 c₂).unit = φ c₁ * (h2 c₁).unit * (h2 c₂).unit := by
            simp only [φ, inv_mul_cancel_right]
      _ = φ c₂ * (h2 c₂).unit * (h2 c₁).unit := by
            rw [heq, mul_assoc, mul_comm (h2 c₁).unit, ← mul_assoc]
      _ = (h1 c₂).unit * (h2 c₁).unit := by simp only [φ, inv_mul_cancel_right]
    have hval := congrArg Units.val hmul
    simp only [Units.val_mul, IsUnit.unit_spec] at hval
    have hfac : PowerSeries.C ((c₁ : ℂ) - (c₂ : ℂ)) * (X - (-f)) = 0 := by
      rw [map_sub]; linear_combination hval
    have hC0 : PowerSeries.C ((c₁ : ℂ) - (c₂ : ℂ)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (Ne.symm hFne))
    exact Nat.cast_injective
      (sub_eq_zero.mp (by simpa using congrArg PowerSeries.constantCoeff hC0))
  · intro c
    change φ c ∈ pseudoInvolutionGSubgroup f hf0 hf1 _
    rw [mem_pseudoInvolutionGSubgroup_iff]
    have hC : (PowerSeries.substAlgHom hsub) (PowerSeries.C (c : ℂ)) = PowerSeries.C (c : ℂ) := by
      rw [← PowerSeries.algebraMap_eq]; exact (PowerSeries.substAlgHom hsub).commutes (c : ℂ)
    have hψ1 : ψ (h1 c).unit = (h2 c).unit := Units.ext (by
      change (PowerSeries.substAlgHom hsub) ((h1 c).unit : ℂ⟦X⟧) = ((h2 c).unit : ℂ⟦X⟧)
      rw [IsUnit.unit_spec, IsUnit.unit_spec, map_add, map_one, map_mul, hC,
        PowerSeries.substAlgHom_X])
    have hψ2 : ψ (h2 c).unit = (h1 c).unit := Units.ext (by
      change (PowerSeries.substAlgHom hsub) ((h2 c).unit : ℂ⟦X⟧) = ((h1 c).unit : ℂ⟦X⟧)
      rw [IsUnit.unit_spec, IsUnit.unit_spec, map_add, map_one, map_mul, hC,
        PowerSeries.coe_substAlgHom, hF])
    have hψφ : ψ (φ c) = (φ c)⁻¹ := by
      dsimp only [φ]; rw [map_mul, map_inv, hψ1, hψ2, mul_inv_rev, inv_inv, mul_comm]
    have hprod : ((φ c * ψ (φ c) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := by
      rw [hψφ, mul_inv_cancel, Units.val_one]
    rw [Units.val_mul] at hprod
    rw [← PowerSeries.coe_substAlgHom hsub]
    exact hprod

/-- Sharpness of the exact-order-`2` hypothesis in Theorem 25: when `f = -X` (so `-f = X` has
compositional order `1`), the subgroup of admissible `g`'s equals `{1, -1}`. -/
theorem pseudoInvolutionGSubgroup_neg_X_eq_pair :
    (pseudoInvolutionGSubgroup (-X : ℂ⟦X⟧) (by simp) (by simp)
      (by rw [isCompositionalInvolution_iff, neg_neg, PowerSeries.X_subst]) : Set ℂ⟦X⟧ˣ) =
      {1, -1} := by
  ext u
  change u ∈ pseudoInvolutionGSubgroup (-X : ℂ⟦X⟧) _ _ _ ↔ _
  rw [mem_pseudoInvolutionGSubgroup_iff, neg_neg, PowerSeries.X_subst]
  constructor
  · intro hu
    have hfac : ((u : ℂ⟦X⟧) - 1) * ((u : ℂ⟦X⟧) + 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · left; exact Units.ext (sub_eq_zero.mp h1)
    · right; exact Units.ext (eq_neg_of_add_eq_zero_left hm1)
  · rintro (rfl | rfl) <;> simp

/-- When `f = -X`, the subgroup of admissible `g`'s is finite. -/
theorem pseudoInvolutionGSubgroup_neg_X_finite :
    (pseudoInvolutionGSubgroup (-X : ℂ⟦X⟧) (by simp) (by simp)
      (by rw [isCompositionalInvolution_iff, neg_neg, PowerSeries.X_subst]) :
      Set ℂ⟦X⟧ˣ).Finite := by
  rw [pseudoInvolutionGSubgroup_neg_X_eq_pair]; exact Set.toFinite _

/-! ### 2. Subsection 6.1: Fibonacci-Type Pseudo-Involutions (`main.tex:399–488`) -/

private def fibFList : List ℤ := [0, 1, 3, 9, 32, 126, 538, 2429, 11412, 55201, 272993]

private theorem coeff_fibPseudoInvolutionF_lt11 :
    ∀ n < 11, PowerSeries.coeff n (fibPseudoInvolutionF ℂ) = (fibFList.getD n 0 : ℂ) := by
  let P : ℂ⟦X⟧ := PowerSeries.mk fun m ↦ (fibFList.getD m 0 : ℂ)
  have hP : ∀ m, PowerSeries.coeff m P = (fibFList.getD m 0 : ℂ) := fun m ↦ PowerSeries.coeff_mk m _
  have hD : ∀ m, PowerSeries.coeff m (1 - X - X ^ 2 : ℂ⟦X⟧) =
      (([1, -1, -1] : List ℤ).getD m 0 : ℂ) := fun m ↦ by
    rcases m with _ | _ | _ | m <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have hC : ∀ m, PowerSeries.coeff m (X + X ^ 2 : ℂ⟦X⟧) =
      (([0, 1, 1] : List ℤ).getD m 0 : ℂ) := fun m ↦ by
    rcases m with _ | _ | _ | m <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  refine coeff_eq_of_mul_sub_zero (U := (1 - X - X ^ 2) * (fibPseudoInvolutionF ℂ + P - 1)) ?_ ?_
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [constantCoeff_fibPseudoInvolutionF, show PowerSeries.constantCoeff P = 0 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hP]; simp [fibFList]]
  · intro n hn
    have halg : (1 - X - X ^ 2) * (fibPseudoInvolutionF ℂ + P - 1) * (fibPseudoInvolutionF ℂ - P) =
        ((1 - X - X ^ 2) * fibPseudoInvolutionF ℂ ^ 2 -
          (1 - X - X ^ 2) * fibPseudoInvolutionF ℂ + (X + X ^ 2)) -
        ((1 - X - X ^ 2) * P ^ 2 - (1 - X - X ^ 2) * P + (X + X ^ 2)) := by ring
    rw [halg, fibPseudoInvolutionF_quad, zero_sub, map_neg, map_add, map_sub,
      show P ^ 2 = P * P from sq P, coeff_mul_eq_convMul (fun m _ ↦ hD m)
        (fun m _ ↦ coeff_mul_eq_convMul (fun j _ ↦ hP j) (fun j _ ↦ hP j)),
      coeff_mul_eq_convMul (fun m _ ↦ hD m) (fun m _ ↦ hP m), hC]
    have hdec : ∀ i : Fin 11,
        convMul (fun k ↦ ([1, -1, -1] : List ℤ).getD k 0)
          (convMul (fun k ↦ fibFList.getD k 0) (fun k ↦ fibFList.getD k 0)) i.1 -
        convMul (fun k ↦ ([1, -1, -1] : List ℤ).getD k 0) (fun k ↦ fibFList.getD k 0) i.1 +
        ([0, 1, 1] : List ℤ).getD i.1 0 = 0 := by decide
    have hcast := congrArg (Int.cast (R := ℂ)) (hdec ⟨n, hn⟩)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_zero] at hcast; rw [hcast, neg_zero]

/-- `-fibPseudoInvolutionF ℂ` has exact compositional order `2`. -/
theorem fibPseudoInvolutionF_hasCompositionalOrderTwo :
    HasCompositionalOrderTwo (-fibPseudoInvolutionF ℂ) := by
  rw [hasCompositionalOrderTwo_iff]
  have hpi := (corollary12_repaired fibPseudoInvolution).mp fibPseudoInvolution_isPseudoInvolution
  rw [fibPseudoInvolution_f] at hpi
  refine ⟨hpi.2, fun heq ↦ ?_⟩
  have h2 := congrArg (PowerSeries.coeff 2) heq
  rw [map_neg, coeff_fibPseudoInvolutionF_lt11 2 (by omega), PowerSeries.coeff_X] at h2
  norm_num [fibFList] at h2

/-! #### 2.1 Array 1: Associated (Lagrange) Subgroup `(1, f)` (`main.tex:404–419`) -/

/-- The Fibonacci-type pseudo-involution `(1, f(z))` in the Associated (Lagrange) subgroup. -/
noncomputable def fibAssociatedPI : RiordanArray ℂ :=
  RiordanArray.lagrangeOf (fibPseudoInvolutionF ℂ) constantCoeff_fibPseudoInvolutionF
    (by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one)

/-- Unfolding identity for `fibAssociatedPI`. -/
theorem fibAssociatedPI_def :
    fibAssociatedPI =
      RiordanArray.lagrangeOf (fibPseudoInvolutionF ℂ) constantCoeff_fibPseudoInvolutionF
        (by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one) := by rfl

/-- First generating series of `fibAssociatedPI`. -/
@[simp]
theorem fibAssociatedPI_g : fibAssociatedPI.g = 1 := by rfl

/-- Second generating series of `fibAssociatedPI`. -/
@[simp]
theorem fibAssociatedPI_f : fibAssociatedPI.f = fibPseudoInvolutionF ℂ := by rfl

/-- `fibAssociatedPI` belongs to the Associated (Lagrange) subgroup. -/
theorem fibAssociatedPI_mem_lagrangeSubgroup :
    fibAssociatedPI ∈ RiordanArray.lagrangeSubgroup ℂ := by
  rw [fibAssociatedPI_def]; exact RiordanArray.lagrangeOf_mem _ _ _

/-- `fibAssociatedPI` is a pseudo-involution. -/
theorem fibAssociatedPI_isPseudoInvolution : IsPseudoInvolution fibAssociatedPI := by
  rw [proposition17 fibAssociatedPI_mem_lagrangeSubgroup, fibAssociatedPI_f,
    isCompositionalInvolution_iff]
  exact (hasCompositionalOrderTwo_iff.mp fibPseudoInvolutionF_hasCompositionalOrderTwo).1

/-- Displayed 10×10 lower-triangular entries of `fibAssociatedPI`. -/
def fibAssociatedDisplayedEntries : List (List ℤ) :=
  [ [1], [0, 1], [0, 3, 1], [0, 9, 6, 1], [0, 32, 27, 9, 1],
    [0, 126, 118, 54, 12, 1], [0, 538, 525, 285, 90, 15, 1],
    [0, 2429, 2408, 1440, 560, 135, 18, 1],
    [0, 11412, 11378, 7203, 3195, 970, 189, 21, 1],
    [0, 55201, 55146, 36162, 17488, 6195, 1542, 252, 24, 1] ]

/-- Verification of all 55 displayed lower-triangular entries (rows `0..9`) of
`fibAssociatedPI`. -/
theorem fibAssociatedPI_entries_10x10 (n : Fin 10) (k : Fin (n.1 + 1)) :
    fibAssociatedPI.entry n.1 k.1 =
      (((fibAssociatedDisplayedEntries.getD n.1 []).getD k.1 0 : ℤ) : ℂ) := by
  rw [RiordanArray.entry_def, fibAssociatedPI_g, fibAssociatedPI_f, one_mul,
    coeff_pow_eq_convPow (fun m hm ↦ coeff_fibPseudoInvolutionF_lt11 m (by omega)) k.1 n.1 le_rfl]
  congr 1
  have hdec : ∀ (i : Fin 10) (j : Fin (i.1 + 1)),
      convPow (fun m ↦ fibFList.getD m 0) j.1 i.1 =
        (fibAssociatedDisplayedEntries.getD i.1 []).getD j.1 0 := by decide
  exact hdec n k

/-! #### 2.2 Array 2: Bell Subgroup `(f(z)/z, f(z))` (`main.tex:423–441`) -/

/-- The Fibonacci-type pseudo-involution `(f(z)/z, f(z))` in the Bell subgroup. -/
noncomputable def fibBellPI : RiordanArray ℂ where
  g := PowerSeries.shift (fibPseudoInvolutionF ℂ)
  f := fibPseudoInvolutionF ℂ
  isUnit_constantCoeff_g :=
    isUnit_constantCoeff_shift (by rw [coeff_one_fibPseudoInvolutionF]; exact one_ne_zero)
  constantCoeff_f := constantCoeff_fibPseudoInvolutionF
  isUnit_coeff_one_f := by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one

/-- First generating series of `fibBellPI`. -/
@[simp]
theorem fibBellPI_g : fibBellPI.g = PowerSeries.shift (fibPseudoInvolutionF ℂ) := by rfl

/-- Second generating series of `fibBellPI`. -/
@[simp]
theorem fibBellPI_f : fibBellPI.f = fibPseudoInvolutionF ℂ := by rfl

/-- `fibBellPI` belongs to the Bell subgroup. -/
theorem fibBellPI_mem_bellSubgroup : fibBellPI ∈ RiordanArray.bellSubgroup ℂ := by
  rw [RiordanArray.mem_bellSubgroup, fibBellPI_g, fibBellPI_f,
    X_mul_shift_eq constantCoeff_fibPseudoInvolutionF]

/-- `fibBellPI` is a pseudo-involution. -/
theorem fibBellPI_isPseudoInvolution : IsPseudoInvolution fibBellPI := by
  rw [proposition16 fibBellPI_mem_bellSubgroup, fibBellPI_f, isCompositionalInvolution_iff]
  exact (hasCompositionalOrderTwo_iff.mp fibPseudoInvolutionF_hasCompositionalOrderTwo).1

private theorem fibPseudoInvolutionF_cleared :
    (2 - 2 * X - 2 * X ^ 2) * fibPseudoInvolutionF ℂ =
      1 - X - X ^ 2 - sqrtSeries (fibRadicand ℂ) := by
  have hd : IsUnit (PowerSeries.constantCoeff (2 - 2 * X - 2 * X ^ 2 : ℂ⟦X⟧)) := by
    rw [isUnit_iff_ne_zero]
    simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.constantCoeff_X]; norm_num
  rw [fibPseudoInvolutionF_def, mul_comm (2 - 2 * X - 2 * X ^ 2), mul_assoc,
    ringInverse_mul_of_isUnit_constantCoeff hd, mul_one]

/-- Closed-form identity for `f(z)/z` in cleared-denominator form:
`2(z - z^2 - z^3) (f(z)/z) = 1 - z - z^2 - \sqrt{1 - 6z - z^2 + 10z^3 + 5z^4}`. -/
theorem fibBellPI_g_eq :
    2 * (X - X ^ 2 - X ^ 3) * fibBellPI.g =
      1 - X - X ^ 2 - sqrtSeries (fibRadicand ℂ) := by
  rw [fibBellPI_g]
  linear_combination (2 - 2 * X - 2 * X ^ 2) *
    X_mul_shift_eq constantCoeff_fibPseudoInvolutionF + fibPseudoInvolutionF_cleared

/-- Each entry `(n, k)` of `fibBellPI` equals the shifted entry `(n + 1, k + 1)` of
`fibAssociatedPI`. -/
theorem fibBellPI_entry_eq_associated (n k : ℕ) :
    fibBellPI.entry n k = fibAssociatedPI.entry (n + 1) (k + 1) := by
  rw [RiordanArray.entry_def, RiordanArray.entry_def, fibBellPI_g, fibBellPI_f,
    fibAssociatedPI_g, fibAssociatedPI_f, one_mul, pow_succ']
  have hmul : fibPseudoInvolutionF ℂ * fibPseudoInvolutionF ℂ ^ k =
      X * (PowerSeries.shift (fibPseudoInvolutionF ℂ) * fibPseudoInvolutionF ℂ ^ k) := by
    rw [← mul_assoc, X_mul_shift_eq constantCoeff_fibPseudoInvolutionF]
  rw [hmul, PowerSeries.coeff_succ_X_mul]

/-- Displayed 10×10 lower-triangular entries of `fibBellPI`. -/
def fibBellDisplayedEntries : List (List ℤ) :=
  [ [1], [3, 1], [9, 6, 1], [32, 27, 9, 1], [126, 118, 54, 12, 1],
    [538, 525, 285, 90, 15, 1], [2429, 2408, 1440, 560, 135, 18, 1],
    [11412, 11378, 7203, 3195, 970, 189, 21, 1],
    [55201, 55146, 36162, 17488, 6195, 1542, 252, 24, 1],
    [272993, 272904, 183132, 93926, 37043, 10926, 2303, 324, 27, 1] ]

/-- Verification of all 55 displayed lower-triangular entries (rows `0..9`) of `fibBellPI`. -/
theorem fibBellPI_entries_10x10 (n : Fin 10) (k : Fin (n.1 + 1)) :
    fibBellPI.entry n.1 k.1 =
      (((fibBellDisplayedEntries.getD n.1 []).getD k.1 0 : ℤ) : ℂ) := by
  rw [fibBellPI_entry_eq_associated, RiordanArray.entry_def, fibAssociatedPI_g, fibAssociatedPI_f,
    one_mul,
    coeff_pow_eq_convPow (fun m hm ↦ coeff_fibPseudoInvolutionF_lt11 m (by omega))
      (k.1 + 1) (n.1 + 1) le_rfl]
  congr 1
  have hdec : ∀ (i : Fin 10) (j : Fin (i.1 + 1)),
      convPow (fun m ↦ fibFList.getD m 0) (j.1 + 1) (i.1 + 1) =
        (fibBellDisplayedEntries.getD i.1 []).getD j.1 0 := by decide
  exact hdec n k

/-! #### 2.3 Derivative Identity and Array 3: Derivative Subgroup `(f', f)` (`main.tex:445–464`) -/

/-- Closed-form derivative identity for `fibPseudoInvolutionF ℂ`:
`f'(z) = (-2z - 1) / ((z^2 + z - 1) \sqrt{1 - 6z - z^2 + 10z^3 + 5z^4})`. -/
theorem derivative_fibPseudoInvolutionF :
    PowerSeries.derivative (fibPseudoInvolutionF ℂ) =
      (-2 * X - 1) * Ring.inverse ((X ^ 2 + X - 1) * sqrtSeries (fibRadicand ℂ)) := by
  set f := fibPseudoInvolutionF ℂ
  set s := sqrtSeries (fibRadicand ℂ)
  have hR1 : (2 - 2 * X - 2 * X ^ 2) * f = 1 - X - X ^ 2 - s := fibPseudoInvolutionF_cleared
  have hd2 : PowerSeries.derivative (2 : ℂ⟦X⟧) = 0 := derivative_natCast_eq_zero 2
  have hd5 : PowerSeries.derivative (5 : ℂ⟦X⟧) = 0 := derivative_natCast_eq_zero 5
  have hd6 : PowerSeries.derivative (6 : ℂ⟦X⟧) = 0 := derivative_natCast_eq_zero 6
  have hd10 : PowerSeries.derivative (10 : ℂ⟦X⟧) = 0 := derivative_natCast_eq_zero 10
  have hR2 : (-2 - 4 * X) * f + (2 - 2 * X - 2 * X ^ 2) * PowerSeries.derivative f =
      -1 - 2 * X - PowerSeries.derivative s := by
    have hdiff := congrArg (PowerSeries.derivative (R := ℂ)) hR1
    simp only [Derivation.leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
      hd2, derivative_X_pow, smul_eq_mul, pow_one] at hdiff
    push_cast at hdiff; linear_combination hdiff
  have hR3 : s ^ 2 = 1 - 6 * X - X ^ 2 + 10 * X ^ 3 + 5 * X ^ 4 := by
    rw [sqrtSeries_sq (constantCoeff_fibRadicand ℂ), fibRadicand_def]
  have hR4 : 2 * s * PowerSeries.derivative s = -6 - 2 * X + 30 * X ^ 2 + 20 * X ^ 3 := by
    have h := two_mul_sqrtSeries_mul_derivative (constantCoeff_fibRadicand ℂ)
    change 2 * s * PowerSeries.derivative s = PowerSeries.derivative (fibRadicand ℂ) at h
    rw [fibRadicand_def] at h
    simp only [map_add, map_sub, Derivation.leibniz, PowerSeries.derivative_one,
      PowerSeries.derivative_X, hd5, hd6, hd10, derivative_X_pow, smul_eq_mul, pow_one] at h
    push_cast at h; linear_combination h
  have hu4 : IsUnit (4 * (X ^ 2 + X - 1 : ℂ⟦X⟧)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat,
      PowerSeries.constantCoeff_X]; norm_num
  have hkey : (X ^ 2 + X - 1) * s * PowerSeries.derivative f = -2 * X - 1 :=
    sub_eq_zero.mp (hu4.mul_left_cancel (by
      rw [mul_zero]
      linear_combination 2 * s * (1 - X - X ^ 2) * hR2 + 2 * s * (1 + 2 * X) * hR1 -
        (1 - X - X ^ 2) * hR4 - 2 * (1 + 2 * X) * hR3))
  have huden : IsUnit (PowerSeries.constantCoeff ((X ^ 2 + X - 1) * s)) := by
    rw [map_mul, constantCoeff_sqrtSeries (constantCoeff_fibRadicand ℂ), mul_one,
      isUnit_iff_ne_zero]
    simp only [map_sub, map_add, map_pow, map_one, PowerSeries.constantCoeff_X]; norm_num
  linear_combination Ring.inverse ((X ^ 2 + X - 1) * s) * hkey -
    PowerSeries.derivative f * mul_ringInverse_of_isUnit_constantCoeff huden

/-- The Fibonacci-type pseudo-involution `(f'(z), f(z))` in the Derivative subgroup. -/
noncomputable def fibDerivativePI : RiordanArray ℂ :=
  RiordanArray.derivativeOf (fibPseudoInvolutionF ℂ) constantCoeff_fibPseudoInvolutionF
    (by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one)

/-- Unfolding identity for `fibDerivativePI`. -/
theorem fibDerivativePI_def :
    fibDerivativePI =
      RiordanArray.derivativeOf (fibPseudoInvolutionF ℂ) constantCoeff_fibPseudoInvolutionF
        (by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one) := by rfl

/-- First generating series of `fibDerivativePI`. -/
@[simp]
theorem fibDerivativePI_g :
    fibDerivativePI.g = PowerSeries.derivative (fibPseudoInvolutionF ℂ) := by rfl

/-- Second generating series of `fibDerivativePI`. -/
@[simp]
theorem fibDerivativePI_f : fibDerivativePI.f = fibPseudoInvolutionF ℂ := by rfl

/-- `fibDerivativePI` belongs to the Derivative subgroup. -/
theorem fibDerivativePI_mem_derivativeSubgroup :
    fibDerivativePI ∈ RiordanArray.derivativeSubgroup ℂ := by
  rw [fibDerivativePI_def]; exact RiordanArray.derivativeOf_mem _ _ _

/-- `fibDerivativePI` is a pseudo-involution. -/
theorem fibDerivativePI_isPseudoInvolution : IsPseudoInvolution fibDerivativePI := by
  rw [proposition18 fibDerivativePI_mem_derivativeSubgroup, fibDerivativePI_f,
    isCompositionalInvolution_iff]
  exact (hasCompositionalOrderTwo_iff.mp fibPseudoInvolutionF_hasCompositionalOrderTwo).1

/-- Entry relation `(k + 1) * fibDerivativePI.entry n k =
(n + 1) * fibAssociatedPI.entry (n + 1) (k + 1)`. -/
theorem fibDerivativePI_entry_mul (n k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * fibDerivativePI.entry n k =
      ((n + 1 : ℕ) : ℂ) * fibAssociatedPI.entry (n + 1) (k + 1) := by
  rw [RiordanArray.entry_def, RiordanArray.entry_def, fibDerivativePI_g, fibDerivativePI_f,
    fibAssociatedPI_g, fibAssociatedPI_f, one_mul]
  have hder : PowerSeries.derivative (fibPseudoInvolutionF ℂ ^ (k + 1)) =
      ((k + 1 : ℕ) : ℂ) • (PowerSeries.derivative (fibPseudoInvolutionF ℂ) *
        fibPseudoInvolutionF ℂ ^ k) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul,
      Algebra.smul_def, PowerSeries.algebraMap_eq, map_natCast]
    ring
  have h := congrArg (PowerSeries.coeff n) hder
  rw [PowerSeries.coeff_derivative, map_smul, smul_eq_mul] at h
  rw [← h]; push_cast; ring

/-- Displayed 10×10 lower-triangular entries of `fibDerivativePI`. -/
def fibDerivativeDisplayedEntries : List (List ℤ) :=
  [ [1], [6, 1], [27, 9, 1], [128, 54, 12, 1], [630, 295, 90, 15, 1],
    [3228, 1575, 570, 135, 18, 1], [17003, 8428, 3360, 980, 189, 21, 1],
    [91296, 45512, 19208, 6390, 1552, 252, 24, 1],
    [496809, 248157, 108486, 39348, 11151, 2313, 324, 27, 1],
    [2729930, 1364520, 610440, 234815, 74086, 18210, 3290, 405, 30, 1] ]

/-- Verification of all 55 displayed lower-triangular entries (rows `0..9`) of
`fibDerivativePI`. -/
theorem fibDerivativePI_entries_10x10 (n : Fin 10) (k : Fin (n.1 + 1)) :
    fibDerivativePI.entry n.1 k.1 =
      (((fibDerivativeDisplayedEntries.getD n.1 []).getD k.1 0 : ℤ) : ℂ) := by
  have hk0 : ((k.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.1)
  refine mul_left_cancel₀ hk0 ?_
  rw [fibDerivativePI_entry_mul, RiordanArray.entry_def, fibAssociatedPI_g, fibAssociatedPI_f,
    one_mul,
    coeff_pow_eq_convPow (fun m hm ↦ coeff_fibPseudoInvolutionF_lt11 m (by omega))
      (k.1 + 1) (n.1 + 1) le_rfl]
  have hdec : ∀ (i : Fin 10) (j : Fin (i.1 + 1)),
      ((i.1 + 1 : ℕ) : ℤ) * convPow (fun m ↦ fibFList.getD m 0) (j.1 + 1) (i.1 + 1) =
        ((j.1 + 1 : ℕ) : ℤ) * (fibDerivativeDisplayedEntries.getD i.1 []).getD j.1 0 := by decide
  have hcast := congrArg (Int.cast (R := ℂ)) (hdec n k)
  simpa only [Int.cast_mul, Int.cast_natCast] using hcast

/-! #### 2.4 Array 4: Hitting-Time Subgroup `(z f'(z)/f(z), f(z))` (`main.tex:469–484`) -/

/-- The Fibonacci-type pseudo-involution `(z f'(z)/f(z), f(z))` in the Hitting-Time subgroup. -/
noncomputable def fibHittingTimePI : RiordanArray ℂ where
  g := PowerSeries.derivative (fibPseudoInvolutionF ℂ) *
    Ring.inverse (PowerSeries.shift (fibPseudoInvolutionF ℂ))
  f := fibPseudoInvolutionF ℂ
  isUnit_constantCoeff_g := by
    have h1 : PowerSeries.coeff 1 (fibPseudoInvolutionF ℂ) ≠ 0 := by
      rw [coeff_one_fibPseudoInvolutionF]; exact one_ne_zero
    rw [map_mul]
    exact (isUnit_constantCoeff_derivative h1).mul
      (isUnit_constantCoeff_ringInverse (isUnit_constantCoeff_shift h1))
  constantCoeff_f := constantCoeff_fibPseudoInvolutionF
  isUnit_coeff_one_f := by rw [coeff_one_fibPseudoInvolutionF]; exact isUnit_one

/-- First generating series of `fibHittingTimePI`. -/
@[simp]
theorem fibHittingTimePI_g :
    fibHittingTimePI.g =
      PowerSeries.derivative (fibPseudoInvolutionF ℂ) *
        Ring.inverse (PowerSeries.shift (fibPseudoInvolutionF ℂ)) := by rfl

/-- Second generating series of `fibHittingTimePI`. -/
@[simp]
theorem fibHittingTimePI_f : fibHittingTimePI.f = fibPseudoInvolutionF ℂ := by rfl

/-- `fibHittingTimePI` belongs to the Hitting-Time subgroup. -/
theorem fibHittingTimePI_mem_hittingTimeSubgroup :
    fibHittingTimePI ∈ RiordanArray.hittingTimeSubgroup ℂ := by
  rw [RiordanArray.mem_hittingTimeSubgroup, fibHittingTimePI_g, fibHittingTimePI_f]
  have hsh := isUnit_constantCoeff_shift (f := fibPseudoInvolutionF ℂ)
    (by rw [coeff_one_fibPseudoInvolutionF]; exact one_ne_zero)
  linear_combination PowerSeries.derivative (fibPseudoInvolutionF ℂ) *
    Ring.inverse (PowerSeries.shift (fibPseudoInvolutionF ℂ)) *
      (X_mul_shift_eq constantCoeff_fibPseudoInvolutionF).symm +
    X * PowerSeries.derivative (fibPseudoInvolutionF ℂ) *
      ringInverse_mul_of_isUnit_constantCoeff hsh

/-- `fibHittingTimePI` is a pseudo-involution. -/
theorem fibHittingTimePI_isPseudoInvolution : IsPseudoInvolution fibHittingTimePI := by
  rw [proposition19_repaired fibHittingTimePI_mem_hittingTimeSubgroup, fibHittingTimePI_f,
    isCompositionalInvolution_iff]
  exact (hasCompositionalOrderTwo_iff.mp fibPseudoInvolutionF_hasCompositionalOrderTwo).1

/-- For `k ≥ 1`, entry `(n + 1, k + 1)` of `fibHittingTimePI` equals entry `(n, k)` of
`fibDerivativePI`. -/
theorem fibHittingTimePI_entry_succ_succ (n k : ℕ) :
    fibHittingTimePI.entry (n + 1) (k + 1) = fibDerivativePI.entry n k := by
  have hHT : fibHittingTimePI.g * fibPseudoInvolutionF ℂ =
      X * PowerSeries.derivative (fibPseudoInvolutionF ℂ) := by
    simpa only [RiordanArray.mem_hittingTimeSubgroup, fibHittingTimePI_f] using
      fibHittingTimePI_mem_hittingTimeSubgroup
  rw [RiordanArray.entry_def, RiordanArray.entry_def, fibHittingTimePI_f, fibDerivativePI_g,
    fibDerivativePI_f, pow_succ', ← mul_assoc, hHT, mul_assoc, PowerSeries.coeff_succ_X_mul]

/-- Displayed 10×10 lower-triangular entries of `fibHittingTimePI`. -/
def fibHittingTimeDisplayedEntries : List (List ℤ) :=
  [ [1], [3, 1], [9, 6, 1], [42, 27, 9, 1], [201, 128, 54, 12, 1],
    [1043, 630, 295, 90, 15, 1], [5544, 3228, 1575, 570, 135, 18, 1],
    [30012, 17003, 8428, 3360, 980, 189, 21, 1],
    [164281, 91296, 45512, 19208, 6390, 1552, 252, 24, 1],
    [906693, 496809, 248157, 108486, 39348, 11151, 2313, 324, 27, 1] ]

private def fibShiftList : List ℤ := [1, 3, 9, 32, 126, 538, 2429, 11412, 55201, 272993]
private def fibHTGList : List ℤ := [1, 3, 9, 42, 201, 1043, 5544, 30012, 164281, 906693]

private theorem coeff_fibHittingTimePI_g_lt10 :
    ∀ n < 10, PowerSeries.coeff n fibHittingTimePI.g = (fibHTGList.getD n 0 : ℂ) := by
  have hsh := isUnit_constantCoeff_shift (f := fibPseudoInvolutionF ℂ)
    (by rw [coeff_one_fibPseudoInvolutionF]; exact one_ne_zero)
  have hmul : PowerSeries.shift (fibPseudoInvolutionF ℂ) * fibHittingTimePI.g =
      PowerSeries.derivative (fibPseudoInvolutionF ℂ) := by
    rw [fibHittingTimePI_g, mul_comm (PowerSeries.derivative _), ← mul_assoc,
      mul_ringInverse_of_isUnit_constantCoeff hsh, one_mul]
  have hS : ∀ m < 10, PowerSeries.coeff m (PowerSeries.shift (fibPseudoInvolutionF ℂ)) =
      (fibShiftList.getD m 0 : ℂ) := fun m hm ↦ by
    rw [PowerSeries.coeff_shift, coeff_fibPseudoInvolutionF_lt11 (m + 1) (by omega)]; rfl
  refine coeff_eq_of_mul_sub_zero (U := PowerSeries.shift (fibPseudoInvolutionF ℂ))
    (by rw [hS 0 (by omega)]; norm_num [fibShiftList]) fun n hn ↦ ?_
  rw [mul_sub, map_sub, hmul, PowerSeries.coeff_derivative,
    coeff_fibPseudoInvolutionF_lt11 (n + 1) (by omega),
    coeff_mul_eq_convMul (fun m hm ↦ hS m (by omega)) (fun m _ ↦ PowerSeries.coeff_mk m _)]
  have hdec : ∀ i : Fin 10,
      ((i.1 + 1 : ℕ) : ℤ) * fibFList.getD (i.1 + 1) 0 -
        convMul (fun k ↦ fibShiftList.getD k 0) (fun k ↦ fibHTGList.getD k 0) i.1 = 0 := by decide
  have hcast := congrArg (Int.cast (R := ℂ)) (hdec ⟨n, hn⟩)
  push_cast at hcast; linear_combination hcast

/-- Verification of all 55 displayed lower-triangular entries (rows `0..9`) of
`fibHittingTimePI`. -/
theorem fibHittingTimePI_entries_10x10 (n : Fin 10) (k : Fin (n.1 + 1)) :
    fibHittingTimePI.entry n.1 k.1 =
      (((fibHittingTimeDisplayedEntries.getD n.1 []).getD k.1 0 : ℤ) : ℂ) := by
  rcases n with ⟨n, hn⟩; rcases k with ⟨k, hk⟩; dsimp only at hk
  cases k with
  | zero =>
    rw [RiordanArray.entry_def, pow_zero, mul_one, coeff_fibHittingTimePI_g_lt10 n hn]
    congr 1
    have hdec : ∀ i : Fin 10,
        fibHTGList.getD i.1 0 = (fibHittingTimeDisplayedEntries.getD i.1 []).getD 0 0 := by decide
    exact hdec ⟨n, hn⟩
  | succ k' =>
    cases n with
    | zero => omega
    | succ n' =>
      rw [fibHittingTimePI_entry_succ_succ,
        fibDerivativePI_entries_10x10 ⟨n', by omega⟩ ⟨k', Nat.lt_of_succ_lt_succ hk⟩]
      congr 1
      have hdec : ∀ (i : Fin 9) (j : Fin (i.1 + 1)),
          (fibDerivativeDisplayedEntries.getD i.1 []).getD j.1 0 =
            (fibHittingTimeDisplayedEntries.getD (i.1 + 1) []).getD (j.1 + 1) 0 := by decide
      exact hdec ⟨n', by omega⟩ ⟨k', Nat.lt_of_succ_lt_succ hk⟩

/-! #### 2.5 Six Distinct Fibonacci-Type Pseudo-Involutions (`main.tex:487`) -/

/-- The six Fibonacci-type Riordan pseudo-involutions constructed in Sections 5 and 6 are pairwise
distinct, share the same second generating series `fibPseudoInvolutionF ℂ`, and are all
pseudo-involutions. -/
theorem six_fib_pseudoInvolutions_distinct :
    let L : List (RiordanArray ℂ) :=
      [fibPseudoInvolution, convolvedFibPseudoInvolution 2, fibAssociatedPI, fibBellPI,
        fibDerivativePI, fibHittingTimePI]
    L.Nodup ∧ (∀ D ∈ L, D.f = fibPseudoInvolutionF ℂ) ∧ (∀ D ∈ L, IsPseudoInvolution D) := by
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.of_map (fun D : RiordanArray ℂ ↦ (D.entry 1 0, D.entry 3 0)) ?_
    have hfib_lt4 : ∀ m ≤ 3, PowerSeries.coeff m (fibSeries ℂ) =
        (([1, 1, 2, 3] : List ℤ).getD m 0 : ℂ) := by
      have h2 : fibSeq 2 = 2 := by rw [fibSeq_add_two 0]; simp
      have h3 : fibSeq 3 = 3 := by rw [fibSeq_add_two 1, h2]; simp
      intro m hm; rw [coeff_fibSeries]; interval_cases m <;> simp [h2, h3]
    have hcf : ∀ n ≤ 3, (convolvedFibPseudoInvolution 2).entry n 0 =
        (convMul (fun m ↦ ([1, 1, 2, 3] : List ℤ).getD m 0)
          (fun m ↦ ([1, 1, 2, 3] : List ℤ).getD m 0) n : ℂ) := fun n hn ↦ by
      rw [RiordanArray.entry_def, pow_zero, mul_one, convolvedFibPseudoInvolution_g, sq]
      exact coeff_mul_eq_convMul (fun m hm ↦ hfib_lt4 m (by omega))
        (fun m hm ↦ hfib_lt4 m (by omega))
    have h1 : (fibPseudoInvolution.entry 1 0, fibPseudoInvolution.entry 3 0) = (1, 3) := by
      simp [RiordanArray.entry_def, fibPseudoInvolution_g, hfib_lt4 1 (by omega),
        hfib_lt4 3 (by omega)]
    have h2 : ((convolvedFibPseudoInvolution 2).entry 1 0,
        (convolvedFibPseudoInvolution 2).entry 3 0) = (2, 10) := by
      rw [hcf 1 (by omega), hcf 3 (by omega)]; norm_num [convMul, Finset.sum_range_succ]
    have h3 : (fibAssociatedPI.entry 1 0, fibAssociatedPI.entry 3 0) = (0, 0) := by
      rw [fibAssociatedPI_entries_10x10 ⟨1, by omega⟩ ⟨0, by omega⟩,
        fibAssociatedPI_entries_10x10 ⟨3, by omega⟩ ⟨0, by omega⟩]
      norm_num [fibAssociatedDisplayedEntries]
    have h4 : (fibBellPI.entry 1 0, fibBellPI.entry 3 0) = (3, 32) := by
      rw [fibBellPI_entries_10x10 ⟨1, by omega⟩ ⟨0, by omega⟩,
        fibBellPI_entries_10x10 ⟨3, by omega⟩ ⟨0, by omega⟩]; norm_num [fibBellDisplayedEntries]
    have h5 : (fibDerivativePI.entry 1 0, fibDerivativePI.entry 3 0) = (6, 128) := by
      rw [fibDerivativePI_entries_10x10 ⟨1, by omega⟩ ⟨0, by omega⟩,
        fibDerivativePI_entries_10x10 ⟨3, by omega⟩ ⟨0, by omega⟩]
      norm_num [fibDerivativeDisplayedEntries]
    have h6 : (fibHittingTimePI.entry 1 0, fibHittingTimePI.entry 3 0) = (3, 42) := by
      rw [fibHittingTimePI_entries_10x10 ⟨1, by omega⟩ ⟨0, by omega⟩,
        fibHittingTimePI_entries_10x10 ⟨3, by omega⟩ ⟨0, by omega⟩]
      norm_num [fibHittingTimeDisplayedEntries]
    simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]; norm_num
  · intro D hD; simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fibPseudoInvolution_f, convolvedFibPseudoInvolution_f, fibAssociatedPI_f,
        fibBellPI_f, fibDerivativePI_f, fibHittingTimePI_f]
  · intro D hD; simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fibPseudoInvolution_isPseudoInvolution
    · exact convolvedFibPseudoInvolution_isPseudoInvolution 2
    · exact fibAssociatedPI_isPseudoInvolution
    · exact fibBellPI_isPseudoInvolution
    · exact fibDerivativePI_isPseudoInvolution
    · exact fibHittingTimePI_isPseudoInvolution

end Papers.arxiv_2105_12671
