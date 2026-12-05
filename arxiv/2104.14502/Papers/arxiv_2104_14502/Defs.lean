module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian R. La Cour, James E. Troupe, Hans M.
   Mark, "Classical Simulated Annealing Using Quantum Analogues", arXiv:2104.14502,
   https://arxiv.org/abs/2104.14502, DOI: https://doi.org/10.1007/s10955-016-1570-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat

/-!
# Core Ising Model, QUBO Conversion, and Acceptance Probabilities (`arXiv:2104.14502`)

This module formalizes the foundational definitions and Section 2 / Section 3.6 properties of
Brian R. La Cour, James E. Troupe, and Hans M. Mark, *Classical Simulated Annealing Using Quantum
Analogues* (`arXiv:2104.14502`, `paper.md`, lines 46–70 and
141–155):

* The discrete spin state space `SpinConfig n := Fin n → ℤˣ` representing `{-1, +1}^n` of
  cardinality `N = 2^n`, together with single-spin and multi-spin flip operators.
* The general Ising model `IsingInstance n` and its energy cost function `IsingInstance.energy`
  (Eq. (1), `paper.md:49`), global and single-spin-flip local minima, and existence of global
  minima on the finite state space.
* The affine spin-to-bit bijection `spinToBit : SpinConfig n ≃ Cslib.BitString n`
  (`x_i = (s_i + 1) / 2`), the MSB-first integer encoding `spinToNat : SpinConfig n ≃ Fin (2^n)`
  (`paper.md:54`), and the exact Ising-to-QUBO reduction (`energy_eq_quboEnergy`,
  `isGlobalMin_iff_quboMin`).
* The initial temperature upper bound `IsingInstance.initialTemp` (`T_0 ≥ E(s)`, Eq. (2),
  `paper.md:59`), its linear/quadratic scaling in `n`, and the fast annealing schedule
  `fastSchedule T₀ k = T₀ / k` (`paper.md:56`).
* The Boltzmann acceptance probability (Eq. (3), `paper.md:66–69`) and the quantum-like tunneling
  acceptance probability (Eq. (4), `paper.md:144`), together with their range, temperature
  monotonicity, and exact barrier-comparison threshold.
-/

public section

namespace Papers.arxiv_2104_14502

open Cslib Cslib.BitString

/-- A configuration of `n` spin-`1/2` particles taking values in `{-1, +1}` (`paper.md:46`). -/
abbrev SpinConfig (n : ℕ) : Type := Fin n → ℤˣ

/-- The all-spin-down configuration `s_i = -1` for every `i` (`paper.md:80`). -/
def allDown (n : ℕ) : SpinConfig n := fun _ ↦ -1

/-- The all-spin-up configuration `s_i = +1` for every `i` (`paper.md:80`). -/
def allUp (n : ℕ) : SpinConfig n := fun _ ↦ 1

/-- Flipping a single spin at index `i` (`paper.md:62`). -/
def flipSpin {n : ℕ} (s : SpinConfig n) (i : Fin n) : SpinConfig n :=
  Function.update s i (-s i)

/-- Simultaneously flipping all spins in the finite subset `A ⊆ Fin n` (`paper.md:70`). -/
def flipSpinSet {n : ℕ} (A : Finset (Fin n)) (s : SpinConfig n) : SpinConfig n :=
  fun i ↦ if i ∈ A then -s i else s i

/-- The number of spin configurations on `n` spins is `N = 2^n` (`paper.md:46`). -/
theorem card_spinConfig (n : ℕ) : Fintype.card (SpinConfig n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card ℤˣ = 2 := by decide
  rw [hcard]

/-- Each entry of a spin configuration equals `1` or `-1` as a real number. -/
theorem spin_val_eq_one_or_neg_one (u : ℤˣ) : (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every spin entry has unit absolute value in `ℝ`. -/
@[simp]
theorem abs_spin_val (u : ℤˣ) : |(u : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Every spin entry squares to `1` in `ℝ`. -/
@[simp]
theorem spin_val_mul_self (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

/-- Negating a spin negates its real value. -/
theorem neg_spin_val (u : ℤˣ) : ((-u : ℤˣ) : ℝ) = -(u : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Negating a spin always produces a distinct spin. -/
theorem neg_spin_ne_self (u : ℤˣ) : -u ≠ u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Pointwise evaluation of `allDown`. -/
@[simp]
theorem allDown_apply (n : ℕ) (i : Fin n) : allDown n i = -1 := by
  rfl

/-- Pointwise evaluation of `allUp`. -/
@[simp]
theorem allUp_apply (n : ℕ) (i : Fin n) : allUp n i = 1 := by
  rfl

/-- When `n ≥ 1`, `allDown n` and `allUp n` are distinct configurations. -/
theorem allDown_ne_allUp {n : ℕ} (hn : 0 < n) : allDown n ≠ allUp n := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp only [allDown_apply, allUp_apply] at h0
  exact neg_spin_ne_self 1 h0

/-- Pointwise evaluation of `flipSpin` at the flipped coordinate. -/
@[simp]
theorem flipSpin_self {n : ℕ} (s : SpinConfig n) (i : Fin n) :
    flipSpin s i i = -s i := by
  simp [flipSpin]

/-- Pointwise evaluation of `flipSpin` away from the flipped coordinate. -/
theorem flipSpin_of_ne {n : ℕ} (s : SpinConfig n) {i j : Fin n} (hji : j ≠ i) :
    flipSpin s i j = s j := by
  simp [flipSpin, hji]

/-- Flipping the same spin twice recovers the original configuration. -/
@[simp]
theorem flipSpin_flipSpin {n : ℕ} (s : SpinConfig n) (i : Fin n) :
    flipSpin (flipSpin s i) i = s := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipSpin]
  · simp [flipSpin, hji]

/-- Flipping a single spin changes the configuration at Hamming distance `1`. -/
@[simp]
theorem hammingDist_flipSpin {n : ℕ} (s : SpinConfig n) (i : Fin n) :
    hammingDist (flipSpin s i) s = 1 := by
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun j ↦ flipSpin s i j ≠ s j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [flipSpin_of_ne s hji, hji]
  rw [hfilt, Finset.card_singleton]

/-- `flipSpin s` is injective in the flipped coordinate `i`. -/
theorem flipSpin_injective {n : ℕ} (s : SpinConfig n) :
    Function.Injective (flipSpin s) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  rw [flipSpin_self, flipSpin_of_ne s hne] at hi
  exact neg_spin_ne_self (s i) hi

/-- Pointwise evaluation of `flipSpinSet`. -/
theorem flipSpinSet_apply {n : ℕ} (A : Finset (Fin n)) (s : SpinConfig n) (i : Fin n) :
    flipSpinSet A s i = if i ∈ A then -s i else s i := by
  rfl

/-- Flipping an empty set of spins leaves the configuration unchanged. -/
@[simp]
theorem flipSpinSet_empty {n : ℕ} (s : SpinConfig n) : flipSpinSet ∅ s = s := by
  funext i; simp [flipSpinSet]

/-- Flipping a singleton set agrees with `flipSpin`. -/
@[simp]
theorem flipSpinSet_singleton {n : ℕ} (i : Fin n) (s : SpinConfig n) :
    flipSpinSet {i} s = flipSpin s i := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipSpinSet, flipSpin]
  · simp [flipSpinSet, flipSpin, hji]

/-- Flipping the same subset twice recovers the original configuration. -/
@[simp]
theorem flipSpinSet_flipSpinSet {n : ℕ} (A : Finset (Fin n)) (s : SpinConfig n) :
    flipSpinSet A (flipSpinSet A s) = s := by
  funext i
  by_cases hi : i ∈ A <;> simp [flipSpinSet, hi]

/-- The set of coordinates where `flipSpinSet A s` differs from `s` is exactly `A`,
so their Hamming distance equals `A.card`. -/
@[simp]
theorem hammingDist_flipSpinSet {n : ℕ} (A : Finset (Fin n)) (s : SpinConfig n) :
    hammingDist (flipSpinSet A s) s = A.card := by
  rw [hammingDist]
  have hfilt : (Finset.univ.filter fun i ↦ flipSpinSet A s i ≠ s i) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ A
    · simp [flipSpinSet, hi]
    · simp [flipSpinSet, hi]
  rw [hfilt]

/-- Flipping the disagreement set of `s` and `s'` sends `s` to `s'`. -/
theorem flipSpinSet_filter_ne {n : ℕ} (s s' : SpinConfig n) :
    flipSpinSet (Finset.univ.filter fun i ↦ s i ≠ s' i) s = s' := by
  funext i
  by_cases hi : s i = s' i
  · simp [flipSpinSet, hi]
  · have hmem : i ∈ Finset.univ.filter (fun j ↦ s j ≠ s' j) := by
      simp [hi]
    rw [flipSpinSet_apply, ite_eq_left hmem]
    rcases Int.units_eq_one_or (s i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (s' i) with h2 | h2 <;>
      simp_all

/-- `flipSpinSet · s` is injective in the flipped subset `A`. -/
theorem flipSpinSet_injective {n : ℕ} (s : SpinConfig n) :
    Function.Injective (fun A : Finset (Fin n) ↦ flipSpinSet A s) := by
  intro A B hAB
  ext i
  have hi := congrFun hAB i
  simp only [flipSpinSet] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
  · simp [hA, hB]
  · simp only [hA, hB, ite_true, ite_false] at hi
    exact absurd hi (neg_spin_ne_self (s i))
  · simp only [hA, hB, ite_true, ite_false] at hi
    exact absurd hi.symm (neg_spin_ne_self (s i))
  · simp [hA, hB]

/-- Exact characterization of `flipSpinSet A s = s'`. -/
theorem flipSpinSet_eq_iff {n : ℕ} (A : Finset (Fin n)) (s s' : SpinConfig n) :
    flipSpinSet A s = s' ↔ A = Finset.univ.filter fun i ↦ s i ≠ s' i := by
  constructor
  · intro h
    exact flipSpinSet_injective s (h.trans (flipSpinSet_filter_ne s s').symm)
  · rintro rfl
    exact flipSpinSet_filter_ne s s'

/-! ### Spin-to-Bit and Binary Integer Encodings (`paper.md:54`) -/

/-- Bijection between `{-1, +1}` and `Bool` sending `-1 ↦ false` (`0`) and `+1 ↦ true` (`1`). -/
def unitToBool : ℤˣ ≃ Bool where
  toFun u := decide (u = 1)
  invFun b := if b then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv b := by
    cases b <;> decide

/-- Coordinatewise bijection `SpinConfig n ≃ Cslib.BitString n` corresponding to
`x_i = (s_i + 1) / 2` (`paper.md:54`). -/
def spinToBit {n : ℕ} : SpinConfig n ≃ BitString n :=
  Equiv.piCongrRight fun _ ↦ unitToBool

/-- Under `spinToBit`, `x_i = (s_i + 1) / 2` in `ℝ` (`paper.md:54`). -/
theorem bitVal_spinToBit {n : ℕ} (s : SpinConfig n) (i : Fin n) :
    bitVal ℝ (spinToBit s i) = ((s i : ℝ) + 1) / 2 := by
  change bitVal ℝ (unitToBool (s i)) = _
  rcases Int.units_eq_one_or (s i) with h | h <;> rw [h]
  · simp [unitToBool, bitVal_true]
  · simp only [unitToBool, Equiv.coe_fn_mk, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    have hfalse : decide ((-1 : ℤˣ) = 1) = false := by decide
    rw [hfalse, bitVal_false]
    norm_num

/-- Inverse affine formula `s_i = 2 x_i - 1` in `ℝ` (`paper.md:54`). -/
theorem spin_eq_two_mul_bitVal_sub_one {n : ℕ} (s : SpinConfig n) (i : Fin n) :
    (s i : ℝ) = 2 * bitVal ℝ (spinToBit s i) - 1 := by
  rw [bitVal_spinToBit]
  ring

/-- `spinToBit` intertwines `flipSpinSet` with `Cslib.BitString.flipOn`. -/
theorem spinToBit_flipSpinSet {n : ℕ} (A : Finset (Fin n)) (s : SpinConfig n) :
    spinToBit (flipSpinSet A s) = flipOn A (spinToBit s) := by
  funext i
  change unitToBool (flipSpinSet A s i) = flipOn A (spinToBit s) i
  rw [flipSpinSet_apply, flipOn_apply]
  change unitToBool (if i ∈ A then -s i else s i) =
    if i ∈ A then !unitToBool (s i) else unitToBool (s i)
  by_cases hi : i ∈ A
  · simp only [hi, ite_true]
    rcases Int.units_eq_one_or (s i) with h | h <;> rw [h] <;> decide
  · simp [hi]

/-- `spinToBit` preserves Hamming distance. -/
@[simp]
theorem hammingDist_spinToBit {n : ℕ} (s' s : SpinConfig n) :
    hammingDist (spinToBit s') (spinToBit s) = hammingDist s' s :=
  hammingDist_comp (fun _ ↦ unitToBool) (fun _ ↦ unitToBool.injective)

/-- `spinToBit` sends `allDown n` to the all-`false` bit string (`0, ..., 0`). -/
@[simp]
theorem spinToBit_allDown (n : ℕ) : spinToBit (allDown n) = fun _ ↦ false := by
  funext i
  change unitToBool (-1 : ℤˣ) = false
  decide

/-- `spinToBit` sends `allUp n` to the all-`true` bit string (`1, ..., 1`). -/
@[simp]
theorem spinToBit_allUp (n : ℕ) : spinToBit (allUp n) = fun _ ↦ true := by
  funext i
  change unitToBool (1 : ℤˣ) = true
  decide

/-- Reversing the coordinate order of a bit string to convert between MSB-first and LSB-first. -/
private def revBitString (n : ℕ) : BitString n ≃ BitString n :=
  Equiv.piCongrLeft' (fun _ ↦ Bool) Fin.revPerm

/-- MSB-first binary integer encoding `SpinConfig n ≃ Fin (2^n)` given by
`x = ∑ i, x_i * 2^(n - 1 - i)` (`paper.md:54`). -/
def spinToNat (n : ℕ) : SpinConfig n ≃ Fin (2 ^ n) :=
  (spinToBit.trans (revBitString n)).trans (BitString.equivFin n)

/-- Explicit MSB-first binary expansion of `spinToNat` (`paper.md:54`). -/
theorem val_spinToNat_eq_sum {n : ℕ} (s : SpinConfig n) :
    (spinToNat n s : ℕ) = ∑ i : Fin n, (spinToBit s i).toNat * 2 ^ (n - 1 - (i : ℕ)) := by
  change (BitString.equivFin n (revBitString n (spinToBit s)) : ℕ) = _
  rw [BitString.val_equivFin_eq_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hrev : revBitString n (spinToBit s) i = spinToBit s i.rev := by
    simp [revBitString, Equiv.piCongrLeft'_apply, Fin.revPerm_symm]
  have hexp : n - 1 - (i.rev : ℕ) = (i : ℕ) := by
    have := i.isLt
    simp only [Fin.val_rev]
    omega
  rw [hrev, Fin.revPerm_apply, hexp]

/-- Under `spinToNat`, the all-spin-down configuration encodes `0` (`paper.md:80`). -/
@[simp]
theorem val_spinToNat_allDown (n : ℕ) : (spinToNat n (allDown n) : ℕ) = 0 := by
  rw [val_spinToNat_eq_sum]
  simp [spinToBit_allDown]

/-- Under `spinToNat`, the all-spin-up configuration encodes `2^n - 1` (`paper.md:80`). -/
@[simp]
theorem val_spinToNat_allUp (n : ℕ) : (spinToNat n (allUp n) : ℕ) = 2 ^ n - 1 := by
  rw [val_spinToNat_eq_sum]
  simp only [spinToBit_allUp, Bool.toNat_true, one_mul]
  have hrev : ∑ i : Fin n, 2 ^ (n - 1 - (i : ℕ)) = ∑ i : Fin n, 2 ^ (i : ℕ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
    have := i.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hrev, Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom n
  omega

/-! ### General Ising Model and QUBO Equivalence (`paper.md:46–61`) -/

/-- A general `n`-spin Ising instance with external magnetic fields `h_i` and couplings `J_{ij}`
(`paper.md:46–52`). -/
@[ext]
structure IsingInstance (n : ℕ) where
  /-- External magnetic field `h_i ∈ ℝ` applied to spin `i`. -/
  field : Fin n → ℝ
  /-- Coupling matrix `J_{ij} ∈ ℝ` between spins `i` and `j`. -/
  coupling : Matrix (Fin n) (Fin n) ℝ

namespace IsingInstance

variable {n : ℕ}

/-- The Ising energy cost function (Eq. (1), `paper.md:49`):
`E(s) = -(∑_i h_i s_i + ∑_i ∑_j J_{ij} s_i s_j)`. -/
def energy (I : IsingInstance n) (s : SpinConfig n) : ℝ :=
  -(∑ i : Fin n, I.field i * (s i : ℝ) +
    ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ))

/-- Evaluation of `energy` on an explicit field and coupling matrix. -/
theorem energy_mk (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (s : SpinConfig n) :
    (IsingInstance.mk h J).energy s =
      -(∑ i : Fin n, h i * (s i : ℝ) +
        ∑ i : Fin n, ∑ j : Fin n, J i j * (s i : ℝ) * (s j : ℝ)) := by
  rfl

/-- For any Ising instance, the quadratic couplings cancel between `allUp n` and `allDown n`,
leaving `E(allUp) - E(allDown) = -2 ∑_i h_i`. -/
theorem energy_allUp_sub_allDown (I : IsingInstance n) :
    I.energy (allUp n) - I.energy (allDown n) = -2 * ∑ i : Fin n, I.field i := by
  unfold energy
  have hup : ∀ i : Fin n, (allUp n i : ℝ) = 1 := fun _ ↦ by simp
  have hdn : ∀ i : Fin n, (allDown n i : ℝ) = -1 := fun _ ↦ by simp
  simp only [hup, hdn, mul_one, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
  ring

/-- `s` is a global minimizer of `I.energy` over `SpinConfig n` (`paper.md:52`). -/
def IsGlobalMin (I : IsingInstance n) (s : SpinConfig n) : Prop :=
  ∀ s' : SpinConfig n, I.energy s ≤ I.energy s'

/-- Characterization of `IsGlobalMin`. -/
theorem isGlobalMin_iff (I : IsingInstance n) (s : SpinConfig n) :
    I.IsGlobalMin s ↔ ∀ s' : SpinConfig n, I.energy s ≤ I.energy s' :=
  Iff.rfl

/-- Applying global optimality to an arbitrary spin configuration `s'`. -/
theorem IsGlobalMin.le {I : IsingInstance n} {s : SpinConfig n}
    (hs : I.IsGlobalMin s) (s' : SpinConfig n) : I.energy s ≤ I.energy s' :=
  hs s'

/-- `s` is a local minimizer under single-spin flips. -/
def IsLocalMin (I : IsingInstance n) (s : SpinConfig n) : Prop :=
  ∀ i : Fin n, I.energy s ≤ I.energy (flipSpin s i)

/-- Characterization of `IsLocalMin`. -/
theorem isLocalMin_iff (I : IsingInstance n) (s : SpinConfig n) :
    I.IsLocalMin s ↔ ∀ i : Fin n, I.energy s ≤ I.energy (flipSpin s i) :=
  Iff.rfl

/-- Applying local optimality to a single-spin flip at coordinate `i`. -/
theorem IsLocalMin.le {I : IsingInstance n} {s : SpinConfig n}
    (hs : I.IsLocalMin s) (i : Fin n) : I.energy s ≤ I.energy (flipSpin s i) :=
  hs i

/-- `s` is a strict local minimizer under single-spin flips. -/
def IsStrictLocalMin (I : IsingInstance n) (s : SpinConfig n) : Prop :=
  ∀ i : Fin n, I.energy s < I.energy (flipSpin s i)

/-- Characterization of `IsStrictLocalMin`. -/
theorem isStrictLocalMin_iff (I : IsingInstance n) (s : SpinConfig n) :
    I.IsStrictLocalMin s ↔ ∀ i : Fin n, I.energy s < I.energy (flipSpin s i) :=
  Iff.rfl

/-- Applying strict local optimality to a single-spin flip at coordinate `i`. -/
theorem IsStrictLocalMin.lt {I : IsingInstance n} {s : SpinConfig n}
    (hs : I.IsStrictLocalMin s) (i : Fin n) : I.energy s < I.energy (flipSpin s i) :=
  hs i

/-- Every global minimizer is a local minimizer. -/
theorem IsGlobalMin.isLocalMin {I : IsingInstance n} {s : SpinConfig n}
    (hs : I.IsGlobalMin s) : I.IsLocalMin s :=
  fun i ↦ hs (flipSpin s i)

/-- Every strict local minimizer is a local minimizer. -/
theorem IsStrictLocalMin.isLocalMin {I : IsingInstance n} {s : SpinConfig n}
    (hs : I.IsStrictLocalMin s) : I.IsLocalMin s :=
  fun i ↦ le_of_lt (hs i)

/-- Every finite Ising instance admits at least one global minimizer (`paper.md:52`). -/
theorem exists_globalMin (I : IsingInstance n) : ∃ s : SpinConfig n, I.IsGlobalMin s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image Finset.univ I.energy Finset.univ_nonempty
  exact ⟨s, fun s' ↦ hs s' (Finset.mem_univ s')⟩

/-- Exact single-spin-flip energy change for a symmetric coupling matrix `J` with zero diagonal:
`E(flipSpin s k) - E(s) = 2 h_k s_k + 4 s_k ∑_j J_{kj} s_j`. -/
theorem energy_flipSpin_sub_of_symm (I : IsingInstance n) (hsymm : I.coupling.IsSymm)
    (hdiag : ∀ i, I.coupling i i = 0) (s : SpinConfig n) (k : Fin n) :
    I.energy (flipSpin s k) - I.energy s =
      2 * I.field k * (s k : ℝ) +
        4 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ) := by
  classical
  have hsymm' : ∀ x : Fin n, I.coupling x k = I.coupling k x := fun x ↦ by
    have h := congrFun (congrFun hsymm.eq k) x
    simpa [Matrix.transpose_apply] using h
  have hfield :
      ∑ i : Fin n, I.field i * (flipSpin s k i : ℝ) - ∑ i : Fin n, I.field i * (s i : ℝ) =
        -2 * I.field k * (s k : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp only [flipSpin_self, neg_spin_val]; ring
    · intro i _ hik; simp [flipSpin_of_ne s hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hcoup :
      ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * (flipSpin s k i : ℝ) * (flipSpin s k j : ℝ) -
        ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ) =
        -4 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, I.coupling i j * (flipSpin s k i : ℝ) * (flipSpin s k j : ℝ)) -
          (∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ)) =
        if i = k then -2 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ)
        else -2 * I.coupling i k * (s i : ℝ) * (s k : ℝ) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl]
        have hterm : ∀ j : Fin n,
            I.coupling i j * (flipSpin s i i : ℝ) * (flipSpin s i j : ℝ) -
              I.coupling i j * (s i : ℝ) * (s j : ℝ) =
              -2 * (s i : ℝ) * (I.coupling i j * (s j : ℝ)) := by
          intro j
          by_cases hji : j = i
          · subst hji; simp [hdiag j]
          · simp only [flipSpin_self, flipSpin_of_ne s hji, neg_spin_val]; ring
        simp_rw [hterm, ← Finset.mul_sum]
      · rw [ite_eq_right hik, Finset.sum_eq_single k]
        · simp only [flipSpin_of_ne s hik, flipSpin_self, neg_spin_val]; ring
        · intro j _ hjk
          simp [flipSpin_of_ne s hik, flipSpin_of_ne s hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl]
    have hrest :
        ∑ x ∈ Finset.univ.erase k,
            (if x = k then -2 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ)
              else -2 * I.coupling x k * (s x : ℝ) * (s k : ℝ)) =
          -2 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ) := by
      calc
        ∑ x ∈ Finset.univ.erase k,
            (if x = k then -2 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ)
              else -2 * I.coupling x k * (s x : ℝ) * (s k : ℝ))
            = ∑ x ∈ Finset.univ.erase k, (-2 * I.coupling x k * (s x : ℝ) * (s k : ℝ)) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              exact ite_eq_right (Finset.ne_of_mem_erase hx)
        _ = ∑ x : Fin n, (-2 * I.coupling x k * (s x : ℝ) * (s k : ℝ)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
              simp [hdiag k]
        _ = -2 * (s k : ℝ) * ∑ j : Fin n, I.coupling k j * (s j : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hsymm' j]; ring
    rw [hrest]
    ring
  unfold energy
  linarith

/-- Quadratic objective `∑_{i,j} Q_{ij} x_i x_j` for a QUBO instance on `Cslib.BitString n`
(`paper.md:54`). -/
def quboEnergy (Q : Matrix (Fin n) (Fin n) ℝ) (x : BitString n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j)

/-- The equivalent QUBO matrix obtained from `I` under `x_i = (s_i + 1) / 2` (`paper.md:54`). -/
def quboMatrix (I : IsingInstance n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    -4 * I.coupling i j +
      if i = j then -2 * I.field i + 2 * ∑ k : Fin n, (I.coupling i k + I.coupling k i) else 0

/-- The constant energy offset between the Ising objective `I.energy` and `quboEnergy`
(`paper.md:54`). -/
def quboOffset (I : IsingInstance n) : ℝ :=
  ∑ i : Fin n, I.field i - ∑ i : Fin n, ∑ j : Fin n, I.coupling i j

/-- Exact Ising-to-QUBO energy identity (`paper.md:54`):
`E(s) = quboOffset I + ∑_{i,j} (quboMatrix I)_{ij} x_i x_j`. -/
theorem energy_eq_quboEnergy (I : IsingInstance n) (s : SpinConfig n) :
    I.energy s = I.quboOffset + quboEnergy I.quboMatrix (spinToBit s) := by
  classical
  set x : Fin n → ℝ := fun i ↦ bitVal ℝ (spinToBit s i)
  have hx_sq : ∀ i : Fin n, x i * x i = x i := fun i ↦ by
    simpa [x, sq] using bitVal_pow (R := ℝ) (spinToBit s i) (k := 2) (by decide)
  have hs : ∀ i : Fin n, (s i : ℝ) = 2 * x i - 1 := fun i ↦
    spin_eq_two_mul_bitVal_sub_one s i
  have h1 : ∑ i : Fin n, I.field i * (s i : ℝ) =
      2 * ∑ i : Fin n, I.field i * x i - ∑ i : Fin n, I.field i := by
    calc
      ∑ i : Fin n, I.field i * (s i : ℝ)
          = ∑ i : Fin n, (2 * (I.field i * x i) - I.field i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hs i]; ring
      _ = 2 * ∑ i : Fin n, I.field i * x i - ∑ i : Fin n, I.field i := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ) =
      4 * (∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x i * x j) -
        2 * (∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x i) -
        2 * (∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x j) +
        ∑ i : Fin n, ∑ j : Fin n, I.coupling i j := by
    have hterm : ∀ i j : Fin n,
        I.coupling i j * (s i : ℝ) * (s j : ℝ) =
          4 * (I.coupling i j * x i * x j) - 2 * (I.coupling i j * x i) -
            2 * (I.coupling i j * x j) + I.coupling i j := by
      intro i j; rw [hs i, hs j]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap :
      ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x j =
        ∑ i : Fin n, ∑ j : Fin n, I.coupling j i * x i := by
    rw [Finset.sum_comm]
  have hq : quboEnergy I.quboMatrix (spinToBit s) =
      -4 * (∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x i * x j) +
        (-2 * ∑ i : Fin n, I.field i * x i +
          2 * ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x i +
          2 * ∑ i : Fin n, ∑ j : Fin n, I.coupling j i * x i) := by
    let D : Fin n → ℝ := fun i ↦
      -2 * I.field i + 2 * ∑ k : Fin n, (I.coupling i k + I.coupling k i)
    have hsplit : ∀ i j : Fin n,
        I.quboMatrix i j * x i * x j =
          -4 * (I.coupling i j * x i * x j) + if j = i then D i * (x i * x i) else 0 := by
      intro i j
      unfold quboMatrix
      simp only [Matrix.of_apply]
      by_cases hij : j = i
      · subst hij; simp only [ite_true, D]; ring
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ite_false]; ring
    have hq0 : quboEnergy I.quboMatrix (spinToBit s) =
        ∑ i : Fin n, ∑ j : Fin n, I.quboMatrix i j * x i * x j := rfl
    have hq1 : quboEnergy I.quboMatrix (spinToBit s) =
        (∑ i : Fin n, ∑ j : Fin n, -4 * (I.coupling i j * x i * x j)) +
          ∑ i : Fin n, D i * x i := by
      rw [hq0]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ,
        ite_true, hx_sq]
    have hquad :
        (∑ i : Fin n, ∑ j : Fin n, -4 * (I.coupling i j * x i * x j)) =
          -4 * ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * x i * x j := by
      simp_rw [← Finset.mul_sum]
    have hdiag :
        ∑ i : Fin n, D i * x i =
          -2 * ∑ i : Fin n, I.field i * x i +
            2 * ∑ i : Fin n, ∑ k : Fin n, I.coupling i k * x i +
            2 * ∑ i : Fin n, ∑ k : Fin n, I.coupling k i * x i := by
      calc
        ∑ i : Fin n, D i * x i
            = ∑ i : Fin n,
                ((-2 * (I.field i * x i) +
                  2 * ∑ k : Fin n, I.coupling i k * x i) +
                  2 * ∑ k : Fin n, I.coupling k i * x i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [D, Finset.sum_add_distrib, add_mul, mul_assoc]
              rw [mul_comm (∑ k : Fin n, I.coupling i k) (x i),
                mul_comm (∑ k : Fin n, I.coupling k i) (x i),
                Finset.mul_sum, Finset.mul_sum]
              have hcomm1 : ∑ k : Fin n, x i * I.coupling i k =
                  ∑ k : Fin n, I.coupling i k * x i :=
                Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
              have hcomm2 : ∑ k : Fin n, x i * I.coupling k i =
                  ∑ k : Fin n, I.coupling k i * x i :=
                Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
              rw [hcomm1, hcomm2]
              ring
        _ = -2 * ∑ i : Fin n, I.field i * x i +
              2 * ∑ i : Fin n, ∑ k : Fin n, I.coupling i k * x i +
              2 * ∑ i : Fin n, ∑ k : Fin n, I.coupling k i * x i := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hq1, hquad, hdiag]
  unfold energy quboOffset
  rw [h1, h2, hswap, hq]
  ring

/-- Global optimality in the Ising model is equivalent to global optimality in the converted
QUBO problem (`paper.md:54`). -/
theorem isGlobalMin_iff_quboMin (I : IsingInstance n) (s : SpinConfig n) :
    I.IsGlobalMin s ↔
      ∀ x : BitString n, quboEnergy I.quboMatrix (spinToBit s) ≤ quboEnergy I.quboMatrix x := by
  constructor
  · intro hs x
    have hle := hs (spinToBit.symm x)
    rw [I.energy_eq_quboEnergy s, I.energy_eq_quboEnergy (spinToBit.symm x),
      Equiv.apply_symm_apply] at hle
    linarith
  · intro hx s'
    rw [I.energy_eq_quboEnergy s, I.energy_eq_quboEnergy s']
    linarith [hx (spinToBit s')]

/-! ### Initial Temperature `T_0` and Fast Annealing Schedule (Eq. (2), `paper.md:56–61`) -/

/-- The initial temperature upper bound (Eq. (2), `paper.md:59`):
`T_0 = ∑_i |h_i| + ∑_i ∑_j |J_{ij}|`. -/
def initialTemp (I : IsingInstance n) : ℝ :=
  ∑ i : Fin n, |I.field i| + ∑ i : Fin n, ∑ j : Fin n, |I.coupling i j|

/-- Evaluation of `initialTemp` on an explicit field and coupling matrix. -/
theorem initialTemp_mk (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    (IsingInstance.mk h J).initialTemp =
      ∑ i : Fin n, |h i| + ∑ i : Fin n, ∑ j : Fin n, |J i j| := by
  rfl

/-- `T_0` is always nonnegative. -/
theorem initialTemp_nonneg (I : IsingInstance n) : 0 ≤ I.initialTemp := by
  unfold initialTemp
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Strong energy bound `|E(s)| ≤ T_0` for every spin configuration `s`. -/
theorem abs_energy_le_initialTemp (I : IsingInstance n) (s : SpinConfig n) :
    |I.energy s| ≤ I.initialTemp := by
  unfold energy initialTemp
  rw [abs_neg]
  calc
    |∑ i : Fin n, I.field i * (s i : ℝ) +
        ∑ i : Fin n, ∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ)|
      ≤ |∑ i : Fin n, I.field i * (s i : ℝ)| +
          |∑ i : Fin n, ∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ)| :=
        abs_add_le _ _
    _ ≤ ∑ i : Fin n, |I.field i * (s i : ℝ)| +
          ∑ i : Fin n, |∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, |I.field i| +
          ∑ i : Fin n, ∑ j : Fin n, |I.coupling i j| := by
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_spin_val, mul_one]
        · calc
            |∑ j : Fin n, I.coupling i j * (s i : ℝ) * (s j : ℝ)|
              ≤ ∑ j : Fin n, |I.coupling i j * (s i : ℝ) * (s j : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, |I.coupling i j| := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [abs_mul, abs_mul, abs_spin_val, abs_spin_val, mul_one, mul_one]

/-- Eq. (2) (`paper.md:59`): `E(s) ≤ T_0` for every spin configuration `s`. -/
theorem energy_le_initialTemp (I : IsingInstance n) (s : SpinConfig n) :
    I.energy s ≤ I.initialTemp :=
  (le_abs_self _).trans (I.abs_energy_le_initialTemp s)

/-- `T_0 = 0` if and only if both the external field and all couplings vanish identically. -/
theorem initialTemp_eq_zero_iff (I : IsingInstance n) :
    I.initialTemp = 0 ↔ I.field = 0 ∧ I.coupling = 0 := by
  constructor
  · intro h
    unfold initialTemp at h
    have h1 : ∑ i : Fin n, |I.field i| = 0 := by
      have ha : 0 ≤ ∑ i : Fin n, |I.field i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hb : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |I.coupling i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have h2 : ∑ i : Fin n, ∑ j : Fin n, |I.coupling i j| = 0 := by
      have ha : 0 ≤ ∑ i : Fin n, |I.field i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hb : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |I.coupling i j| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    constructor
    · funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (I.field j))).mp h1 i
        (Finset.mem_univ i)
      exact abs_eq_zero.mp hi
    · ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (I.coupling a b))).mp h2 i
        (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ abs_nonneg (I.coupling i b))).mp hi j
        (Finset.mem_univ j)
      exact abs_eq_zero.mp hj
  · rintro ⟨hf, hc⟩
    simp [initialTemp, hf, hc]

/-- When `T_0 = 0`, the Ising energy is identically zero. -/
theorem energy_eq_zero_of_initialTemp_eq_zero {I : IsingInstance n}
    (hT : I.initialTemp = 0) (s : SpinConfig n) : I.energy s = 0 := by
  have hle := I.abs_energy_le_initialTemp s
  rw [hT] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- Linear scaling of `T_0` with `n` when `J = 0` and `|h_i| = c` (`paper.md:56`). -/
theorem initialTemp_eq_linear_of_zeroCoupling {I : IsingInstance n} {c : ℝ}
    (hJ : I.coupling = 0) (hh : ∀ i, |I.field i| = c) :
    I.initialTemp = (n : ℝ) * c := by
  simp [initialTemp, hJ, hh]

/-- Quadratic scaling of `T_0` with `n` when `h = 0` and `|J_{ij}| = c` (`paper.md:56`). -/
theorem initialTemp_eq_quadratic_of_zeroField {I : IsingInstance n} {c : ℝ}
    (hh : I.field = 0) (hJ : ∀ i j, |I.coupling i j| = c) :
    I.initialTemp = ((n : ℝ) ^ 2) * c := by
  simp only [initialTemp, hh, Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add, hJ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end IsingInstance

/-- The fast annealing temperature schedule `T(k) = T_0 / k` (`paper.md:56`). -/
noncomputable def fastSchedule (T₀ : ℝ) (k : ℕ) : ℝ := T₀ / (k : ℝ)

/-- At step `k = 1`, `T(1) = T_0`. -/
@[simp]
theorem fastSchedule_one (T₀ : ℝ) : fastSchedule T₀ 1 = T₀ := by
  simp [fastSchedule]

/-- The fast schedule stays nonnegative whenever `T_0 ≥ 0`. -/
theorem fastSchedule_nonneg {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (k : ℕ) : 0 ≤ fastSchedule T₀ k :=
  div_nonneg hT₀ (Nat.cast_nonneg k)

/-- The fast schedule is strictly positive for `T_0 > 0` and `k ≥ 1`. -/
theorem fastSchedule_pos {T₀ : ℝ} (hT₀ : 0 < T₀) {k : ℕ} (hk : 0 < k) :
    0 < fastSchedule T₀ k :=
  div_pos hT₀ (Nat.cast_pos.mpr hk)

/-- The fast schedule is decreasing in step index `k ≥ 1`. -/
theorem fastSchedule_antitone {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (h : k₁ ≤ k₂) :
    fastSchedule T₀ k₂ ≤ fastSchedule T₀ k₁ := by
  unfold fastSchedule
  exact div_le_div_of_nonneg_left hT₀ (Nat.cast_pos.mpr hk₁) (Nat.cast_le.mpr h)

/-- As `k → ∞`, the fast schedule cools to `0`. -/
theorem tendsto_fastSchedule_zero (T₀ : ℝ) :
    Filter.Tendsto (fastSchedule T₀) Filter.atTop (nhds 0) := by
  unfold fastSchedule
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-! ### Boltzmann and Quantum-like Tunneling Acceptance Probabilities (Eqs. (3)–(4)) -/

/-- The Boltzmann acceptance factor (Eq. (3), `paper.md:66–69`):
`p(s', s, T) = exp(-(E(s') - E(s)) / T)` for `T ≠ 0`, and `1` for `T = 0`. -/
noncomputable def boltzmannFactor {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) (T : ℝ) : ℝ :=
  if T = 0 then 1 else Real.exp (-(I.energy s' - I.energy s) / T)

/-- For `T ≠ 0`, `boltzmannFactor` equals `exp(-(E(s') - E(s)) / T)`. -/
theorem boltzmannFactor_of_ne_zero {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) {T : ℝ} (hT : T ≠ 0) :
    boltzmannFactor I s' s T = Real.exp (-(I.energy s' - I.energy s) / T) := by
  unfold boltzmannFactor
  exact ite_eq_right hT

/-- Full Metropolis Boltzmann acceptance probability (`paper.md:62–69`):
`1` when `E(s') < E(s)`, and `boltzmannFactor I s' s T` otherwise. -/
noncomputable def boltzmannAcceptProb {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) (T : ℝ) : ℝ :=
  if I.energy s' < I.energy s then 1 else boltzmannFactor I s' s T

/-- For `T > 0`, the Boltzmann acceptance probability equals `min 1 (exp(-(E(s') - E(s)) / T))`. -/
theorem boltzmannAcceptProb_eq_min {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) {T : ℝ} (hT : 0 < T) :
    boltzmannAcceptProb I s' s T = min 1 (Real.exp (-(I.energy s' - I.energy s) / T)) := by
  unfold boltzmannAcceptProb boltzmannFactor
  rw [ite_eq_right (ne_of_gt hT)]
  by_cases hlt : I.energy s' < I.energy s
  · rw [ite_eq_left hlt]
    have hexp : 1 ≤ Real.exp (-(I.energy s' - I.energy s) / T) := by
      rw [Real.one_le_exp_iff]
      exact div_nonneg (by linarith) (le_of_lt hT)
    exact (min_eq_left hexp).symm
  · rw [ite_eq_right hlt]
    have hexp : Real.exp (-(I.energy s' - I.energy s) / T) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hT)
    exact (min_eq_right hexp).symm

/-- For `T ≥ 0`, `boltzmannAcceptProb` lies in `(0, 1]`. -/
theorem boltzmannAcceptProb_mem_Ioc {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) {T : ℝ} (hT : 0 ≤ T) :
    0 < boltzmannAcceptProb I s' s T ∧ boltzmannAcceptProb I s' s T ≤ 1 := by
  rcases eq_or_lt_of_le hT with rfl | hpos
  · simp [boltzmannAcceptProb, boltzmannFactor]
  · rw [boltzmannAcceptProb_eq_min I s' s hpos]
    exact ⟨lt_min zero_lt_one (Real.exp_pos _), min_le_left _ _⟩

/-- For uphill moves `E(s') ≥ E(s)`, the Boltzmann acceptance probability is monotone increasing
in temperature `T > 0` (`paper.md:44`). -/
theorem boltzmannAcceptProb_mono_temp {n : ℕ} (I : IsingInstance n)
    {s' s : SpinConfig n} (hup : I.energy s ≤ I.energy s')
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    boltzmannAcceptProb I s' s T₁ ≤ boltzmannAcceptProb I s' s T₂ := by
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT
  unfold boltzmannAcceptProb boltzmannFactor
  rw [ite_eq_right (not_lt.mpr hup), ite_eq_right (not_lt.mpr hup),
    ite_eq_right (ne_of_gt hT₁), ite_eq_right (ne_of_gt hT₂)]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hup) hT₁ hT

/-- The quantum-like tunneling acceptance factor (Eq. (4), `paper.md:144`):
`p_Q(s', s, T) = exp(-d(s', s) * √((E(s') - E(s)) / T))` for `T ≠ 0`, and `1` for `T = 0`. -/
noncomputable def quantumTunnelingFactor {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) (T : ℝ) : ℝ :=
  if T = 0 then 1
  else Real.exp (-(hammingDist s' s : ℝ) * Real.sqrt ((I.energy s' - I.energy s) / T))

/-- For `T ≠ 0`, `quantumTunnelingFactor` equals `exp(-d(s', s) * √((E(s') - E(s)) / T))`. -/
theorem quantumTunnelingFactor_of_ne_zero {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) {T : ℝ} (hT : T ≠ 0) :
    quantumTunnelingFactor I s' s T =
      Real.exp (-(hammingDist s' s : ℝ) * Real.sqrt ((I.energy s' - I.energy s) / T)) := by
  unfold quantumTunnelingFactor
  exact ite_eq_right hT

/-- Full SAQ acceptance probability (`paper.md:141–155`):
`1` when `E(s') < E(s)`, and `quantumTunnelingFactor I s' s T` otherwise. -/
noncomputable def quantumAcceptProb {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) (T : ℝ) : ℝ :=
  if I.energy s' < I.energy s then 1 else quantumTunnelingFactor I s' s T

/-- When `E(s') < E(s)`, `quantumAcceptProb` equals `1`. -/
theorem quantumAcceptProb_of_lt {n : ℕ} (I : IsingInstance n) {s' s : SpinConfig n}
    (hlt : I.energy s' < I.energy s) (T : ℝ) :
    quantumAcceptProb I s' s T = 1 := by
  simp [quantumAcceptProb, hlt]

/-- When `E(s) ≤ E(s')` and `T ≠ 0`, `quantumAcceptProb` equals the tunneling exponential. -/
theorem quantumAcceptProb_of_le {n : ℕ} (I : IsingInstance n) {s' s : SpinConfig n}
    (hle : I.energy s ≤ I.energy s') {T : ℝ} (hT : T ≠ 0) :
    quantumAcceptProb I s' s T =
      Real.exp (-(hammingDist s' s : ℝ) * Real.sqrt ((I.energy s' - I.energy s) / T)) := by
  unfold quantumAcceptProb quantumTunnelingFactor
  rw [ite_eq_right (not_lt.mpr hle), ite_eq_right hT]

/-- `quantumAcceptProb` always lies in `(0, 1]`. -/
theorem quantumAcceptProb_mem_Ioc {n : ℕ} (I : IsingInstance n)
    (s' s : SpinConfig n) (T : ℝ) :
    0 < quantumAcceptProb I s' s T ∧ quantumAcceptProb I s' s T ≤ 1 := by
  unfold quantumAcceptProb quantumTunnelingFactor
  by_cases hlt : I.energy s' < I.energy s
  · simp [hlt]
  · rw [ite_eq_right hlt]
    by_cases hT0 : T = 0
    · simp [hT0]
    · rw [ite_eq_right hT0]
      refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
      have h1 : (0 : ℝ) ≤ (hammingDist s' s : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Real.sqrt ((I.energy s' - I.energy s) / T) := Real.sqrt_nonneg _
      nlinarith

/-- For uphill moves `E(s') ≥ E(s)`, the quantum-like acceptance probability is monotone
increasing in temperature `T > 0`. -/
theorem quantumAcceptProb_mono_temp {n : ℕ} (I : IsingInstance n)
    {s' s : SpinConfig n} (hup : I.energy s ≤ I.energy s')
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    quantumAcceptProb I s' s T₁ ≤ quantumAcceptProb I s' s T₂ := by
  have hT₂ : 0 < T₂ := lt_of_lt_of_le hT₁ hT
  unfold quantumAcceptProb quantumTunnelingFactor
  rw [ite_eq_right (not_lt.mpr hup), ite_eq_right (not_lt.mpr hup),
    ite_eq_right (ne_of_gt hT₁), ite_eq_right (ne_of_gt hT₂)]
  apply Real.exp_le_exp.mpr
  have hdiv : (I.energy s' - I.energy s) / T₂ ≤ (I.energy s' - I.energy s) / T₁ :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hup) hT₁ hT
  have hsqrt : Real.sqrt ((I.energy s' - I.energy s) / T₂) ≤
      Real.sqrt ((I.energy s' - I.energy s) / T₁) :=
    Real.sqrt_le_sqrt hdiv
  have hd : (0 : ℝ) ≤ (hammingDist s' s : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Exact comparison between the quantum-like tunneling factor (Eq. (4)) and the Boltzmann factor
(Eq. (3)) for an uphill move `E(s') ≥ E(s)` at `T > 0` (`paper.md:153`):
`p(s', s, T) ≤ p_Q(s', s, T) ↔ E(s') = E(s) ∨ d(s', s)^2 * T ≤ E(s') - E(s)`. -/
theorem boltzmannFactor_le_quantumTunnelingFactor_iff {n : ℕ} (I : IsingInstance n)
    {s' s : SpinConfig n} (hup : I.energy s ≤ I.energy s') {T : ℝ} (hT : 0 < T) :
    boltzmannFactor I s' s T ≤ quantumTunnelingFactor I s' s T ↔
      I.energy s' = I.energy s ∨
        ((hammingDist s' s : ℝ) ^ 2) * T ≤ I.energy s' - I.energy s := by
  unfold boltzmannFactor quantumTunnelingFactor
  rw [ite_eq_right (ne_of_gt hT), ite_eq_right (ne_of_gt hT), Real.exp_le_exp]
  set Δ : ℝ := (I.energy s' - I.energy s) / T
  set d : ℝ := (hammingDist s' s : ℝ)
  have hΔ : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hup) (le_of_lt hT)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hrewrite : -(I.energy s' - I.energy s) / T = -Δ := by
    simp only [Δ]
    ring
  rw [hrewrite, neg_mul, neg_le_neg_iff]
  have hsq : Δ = Real.sqrt Δ * Real.sqrt Δ := (Real.mul_self_sqrt hΔ).symm
  constructor
  · intro hle
    rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
    · left
      have hsub : I.energy s' - I.energy s = 0 :=
        (div_eq_zero_iff.mp hΔ0.symm).resolve_right (ne_of_gt hT)
      linarith
    · right
      have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔpos
      have hd_le : d ≤ Real.sqrt Δ := by
        have hmul : d * Real.sqrt Δ ≤ Real.sqrt Δ * Real.sqrt Δ := by
          simpa [← hsq] using hle
        exact le_of_mul_le_mul_right hmul hsqrt_pos
      have hd2 : d ^ 2 ≤ Δ := by
        calc
          d ^ 2 = d * d := sq d
          _ ≤ Real.sqrt Δ * Real.sqrt Δ := mul_le_mul hd_le hd_le hd (le_of_lt hsqrt_pos)
          _ = Δ := Real.mul_self_sqrt hΔ
      exact (le_div_iff₀ hT).mp hd2
  · intro h
    rcases h with heq | hbar
    · have hΔ0 : Δ = 0 := by simp [Δ, heq]
      simp [hΔ0]
    · have hd2 : d ^ 2 ≤ Δ := (le_div_iff₀ hT).mpr hbar
      have hd_le : d ≤ Real.sqrt Δ := by
        calc
          d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
          _ ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hd2
      calc
        d * Real.sqrt Δ ≤ Real.sqrt Δ * Real.sqrt Δ :=
          mul_le_mul_of_nonneg_right hd_le (Real.sqrt_nonneg _)
        _ = Δ := Real.mul_self_sqrt hΔ

end Papers.arxiv_2104_14502
