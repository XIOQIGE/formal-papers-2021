module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.Criticality
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Star.Real

/-!
# Infinite-Lattice Boundary Density Matrices and Loop Operator Response

This module formalizes the steady-state boundary density matrices, the bare loop-modified branch
sums, the loop-modified recurrence `f̃_{n,z}(W, τ)`, its small-`τ` linear response around the
disordered fixed point `W = 1`, the `M`-step loop magnetization response, the two-point
correlation length phase trichotomy, and the ordered-phase loop linearization around a fixed point
`W₀` from Section 3 of Nicholas Pomata, *Order, Disorder, and Transitions in Decorated AKLT States
on Bethe Lattices* (`arXiv:2103.11819v1`).

## Main declarations

- `steadyBoundaryMat`: the `2 × 2` steady-state boundary density matrix `ρ_z(W)` (`eq:rho-inf`).
- `steadyBoundaryMat_trace`, `steadyBoundaryMat_isHermitian`, `steadyBoundaryMat_posDef`,
  `steadyBoundaryMat_inv_apply`, `steadyBoundaryMat_sz_expectation`: normalization, Hermiticity,
  positive definiteness, spin-flip pairing `ρ_z(W⁻¹)`, and spin-`z` expectation value of `ρ_z(W)`.
- `loopBareY`, `loopBareZ`, `loopBareY_eq`, `loopBareZ_eq`, `loopBareY_div_loopBareZ`: bare
  branch sums with loop-operator insertion and their exact ratio `e^{-τ} f_{0,z}(e^{-τ} Y / Z)`
  (`eq:YZwithloop`).
- `recurMap_zero_two`, `iter_recurMap_zero_two`: exact closed form for the `n`-fold iterate of
  the 1D AKLT recurrence `f_{0,2}`.
- `loopRecurMap`: the loop-operator recurrence
  `f̃_{n,z}(W, τ) = f_{0,2}^{[n]}(e^{-τ} f_{0,z}(e^{-τ} W))`.
- `deriv_loopRecurMap_tau_zero`: exact slope `∂_τ|_{τ=0} f̃_{n,z}(1, τ) = -(z + 2) / 3^{n + 1}`.
- `deriv_iter_recurMap_one`, `hasDerivAt_magnetization_one`, `deriv_loop_magnetization_tau_zero`:
  exact small-`τ` linear response of the `M`-step loop magnetization around `W = 1`.
- `twoPointInvCorrLength`, `twoPointInvCorrLength_eq`, `twoPointInvCorrLength_trichotomy`:
  effective two-point inverse correlation length `ξ'⁻¹ = ξ⁻¹ + log(z - 1) = (n + 1) log 3` and
  its disorder/criticality/order phase trichotomy.
- `orderedInvCorrLength`, `orderedInvCorrLength_exp_eq`, `hasDerivAt_iter_recurMap_fixedPoint`,
  `hasDerivAt_ordered_loop_magnetization_tau_zero`, `deriv_ordered_loop_magnetization_tau_zero`,
  `deriv_ordered_loop_magnetization_eq_exp`, `deriv_magnetization_neg`: ordered-phase loop
  linearization around a fixed point `W₀`, exact ordered inverse correlation length
  `ξ_A⁻¹ = -log(f'_{n,z}(W₀))`, and strict negativity `m'_z(W) < 0` on `[0, ∞)`.

## Source correspondence

- `steadyBoundaryMat`, `steadyBoundaryMat_trace`, `steadyBoundaryMat_one`,
  `steadyBoundaryMat_isHermitian`, `steadyBoundaryMat_posDef`, `steadyBoundaryMat_inv_apply`:
  Section 3, `eq:rho-inf`.
- `loopBareY`, `loopBareZ`, `loopBareY_eq`, `loopBareZ_eq`, `loopBareY_div_loopBareZ`,
  `recurMap_zero_two`, `iter_recurMap_zero_two`, `loopRecurMap`: Section 3, `eq:YZwithloop` and
  the unnumbered display for `f̃_{n,z}(W, τ)`.
- `deriv_loopRecurMap_tau_zero`, `deriv_iter_recurMap_one`, `hasDerivAt_magnetization_one`,
  `deriv_loop_magnetization_tau_zero`: Section 3, unnumbered small-`τ` expansions following
  `eq:loop-op-def`.
- `twoPointInvCorrLength`, `twoPointInvCorrLength_eq`, `twoPointInvCorrLength_trichotomy`:
  Section 3, unnumbered displays and trichotomy following `eq:loop-op-def`.
- `orderedInvCorrLength`, `orderedInvCorrLength_exp_eq`, `hasDerivAt_iter_recurMap_fixedPoint`,
  `hasDerivAt_ordered_loop_magnetization_tau_zero`, `deriv_ordered_loop_magnetization_tau_zero`,
  `deriv_ordered_loop_magnetization_eq_exp`, `deriv_magnetization_neg`: Section 3, ordered-phase
  loop linearization and effective correlation length (`manuscript.tex:889–901`).

## Formalization notes

In the display for `f̃_{n,z}(W, τ)` following `eq:YZwithloop`, the innermost argument is printed
as `e^{-τ W}` rather than `e^{-τ} W` (which appears in the immediately preceding sentence); we
formalize the intended `e^{-τ} W`. In the ordered-phase loop expansion (`manuscript.tex:894, 901`),
the printed linearization `m_z(f_{n,z}^M(W_∞ + α τ)) ≃ m_0 + α τ e^{-M / ξ_A}` omits the chain-rule
factor `m'_z(W_∞)` (which is strictly negative on `[0, ∞)` for `z ≥ 1`), and the printed formula
`ξ_A⁻¹ = 1 - f'_{n,z}(W_∞)` replaces the exact exponential rate `ξ_A⁻¹ = -log(f'_{n,z}(W_∞))` by
its first-order approximation around `f'_{n,z}(W_∞) = 1`; here we formalize the exact chain-rule
derivative and logarithmic rate. Counterexamples for Section 3 discrepancies live in
`Papers/arxiv_2103_11819/Errata.lean` and `Papers/arxiv_2103_11819/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2103_11819

open Asymptotics Filter Finset Matrix Topology

/-- Steady-state boundary density matrix `ρ_z(W)` associated with a fixed point `W > 0`
(`eq:rho-inf`). -/
noncomputable def steadyBoundaryMat (W : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (Real.sqrt W + (Real.sqrt W)⁻¹)) •
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (Real.sqrt W)⁻¹ else Real.sqrt W) else 0

/-- Spin-`1/2` Pauli `S_z = diag(1/2, -1/2)` matrix acting on a virtual qubit. -/
noncomputable def spinHalfSz : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (1 : ℝ) / 2 else -(1 : ℝ) / 2) else 0

private lemma steadyBoundaryMat_eq_diagonal (W : ℝ) :
    steadyBoundaryMat W =
      Matrix.diagonal fun i : Fin 2 ↦
        (1 / (Real.sqrt W + (Real.sqrt W)⁻¹)) *
          if i = 0 then (Real.sqrt W)⁻¹ else Real.sqrt W := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [steadyBoundaryMat]

/-- Trace normalization `tr(ρ_z(W)) = 1` for `W > 0` (`eq:rho-inf`). -/
theorem steadyBoundaryMat_trace {W : ℝ} (hW : 0 < W) :
    Matrix.trace (steadyBoundaryMat W) = 1 := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hden : Real.sqrt W + (Real.sqrt W)⁻¹ ≠ 0 := by positivity
  simp only [steadyBoundaryMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, ↓reduceIte, one_ne_zero, smul_eq_mul]
  field_simp [hden]
  ring

/-- The steady-state boundary matrix `ρ_z(W)` is Hermitian (`eq:rho-inf`). -/
theorem steadyBoundaryMat_isHermitian (W : ℝ) : (steadyBoundaryMat W).IsHermitian := by
  rw [steadyBoundaryMat_eq_diagonal]
  exact Matrix.isHermitian_diagonal _

/-- For `W > 0`, the steady-state boundary density matrix `ρ_z(W)` is positive definite
(`eq:rho-inf`). -/
theorem steadyBoundaryMat_posDef {W : ℝ} (hW : 0 < W) : (steadyBoundaryMat W).PosDef := by
  rw [steadyBoundaryMat_eq_diagonal]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  split_ifs <;> positivity

/-- Spin-flip inversion swaps the diagonal entries of `ρ_z(W)`:
`ρ_z(W⁻¹)_{0,0} = ρ_z(W)_{1,1}` and `ρ_z(W⁻¹)_{1,1} = ρ_z(W)_{0,0}` for `W > 0` (`eq:rho-inf`). -/
theorem steadyBoundaryMat_inv_apply {W : ℝ} (hW : 0 < W) :
    steadyBoundaryMat W⁻¹ 0 0 = steadyBoundaryMat W 1 1 ∧
      steadyBoundaryMat W⁻¹ 1 1 = steadyBoundaryMat W 0 0 := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hden : Real.sqrt W + (Real.sqrt W)⁻¹ ≠ 0 := by positivity
  simp only [steadyBoundaryMat, Matrix.smul_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero,
    smul_eq_mul, Real.sqrt_inv, inv_inv]
  constructor <;> (field_simp [hden, ne_of_gt hs]; ring)

/-- At the disordered fixed point `W = 1`, `ρ_z(1) = (1/2) I_2` (Section 3). -/
@[simp]
theorem steadyBoundaryMat_one :
    steadyBoundaryMat 1 = ((1 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [steadyBoundaryMat] <;> norm_num

/-- Virtual spin-`z` expectation value `tr(ρ_z(W) S_z) = (1 - W) / (2 (1 + W))` for `W > 0`
(`eq:rho-inf`). -/
theorem steadyBoundaryMat_sz_expectation {W : ℝ} (hW : 0 < W) :
    Matrix.trace (steadyBoundaryMat W * spinHalfSz) = (1 - W) / (2 * (1 + W)) := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hs_ne : Real.sqrt W ≠ 0 := ne_of_gt hs
  have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt (le_of_lt hW)
  have hden1 : Real.sqrt W + (Real.sqrt W)⁻¹ ≠ 0 := by positivity
  have hden2 : 2 * (1 + W) ≠ 0 := by positivity
  simp only [steadyBoundaryMat, spinHalfSz, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    smul_eq_mul, mul_zero, add_zero, zero_add]
  field_simp [hden1, hden2, hs_ne]
  nlinarith [hsq]

/-- Bare loop-modified upper branch sum `Y_1^{(0)}` after contracting the physical index with
`exp(-τ S_z)` (`eq:YZwithloop`). -/
noncomputable def loopBareY (z : ℕ) (τ Y Z : ℝ) : ℝ :=
  ((z - 1).factorial : ℝ) *
    ∑ m ∈ range z,
      ((m : ℝ) + 1) * Real.exp (-τ * ((m : ℝ) + 1 - (z : ℝ) / 2)) * Y ^ m * Z ^ (z - m - 1)

lemma loopBareY_def (z : ℕ) (τ Y Z : ℝ) :
    loopBareY z τ Y Z =
      ((z - 1).factorial : ℝ) *
        ∑ m ∈ range z,
          ((m : ℝ) + 1) * Real.exp (-τ * ((m : ℝ) + 1 - (z : ℝ) / 2)) * Y ^ m *
            Z ^ (z - m - 1) :=
  rfl

/-- Bare loop-modified lower branch sum `Z_1^{(0)}` after contracting the physical index with
`exp(-τ S_z)` (`eq:YZwithloop`). -/
noncomputable def loopBareZ (z : ℕ) (τ Y Z : ℝ) : ℝ :=
  ((z - 1).factorial : ℝ) *
    ∑ m ∈ range z,
      ((z : ℝ) - (m : ℝ)) * Real.exp (-τ * ((m : ℝ) - (z : ℝ) / 2)) * Y ^ m * Z ^ (z - m - 1)

lemma loopBareZ_def (z : ℕ) (τ Y Z : ℝ) :
    loopBareZ z τ Y Z =
      ((z - 1).factorial : ℝ) *
        ∑ m ∈ range z,
          ((z : ℝ) - (m : ℝ)) * Real.exp (-τ * ((m : ℝ) - (z : ℝ) / 2)) * Y ^ m *
            Z ^ (z - m - 1) :=
  rfl

/-- Factored form of the bare loop-modified upper branch sum `Y_1^{(0)}` (`eq:YZwithloop`). -/
theorem loopBareY_eq {z : ℕ} (hz : 1 ≤ z) (τ Y : ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    loopBareY z τ Y Z =
      ((z - 1).factorial : ℝ) * Real.exp (τ * ((z : ℝ) / 2 - 1)) * Z ^ (z - 1) *
        ∑ m ∈ range z, ((m : ℝ) + 1) * (Real.exp (-τ) * (Y / Z)) ^ m := by
  rw [loopBareY_def, mul_assoc ((z - 1).factorial : ℝ), mul_assoc ((z - 1).factorial : ℝ)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < z := mem_range.mp hm
  have hsub : z - 1 = (z - m - 1) + m := by omega
  have hexp :
      Real.exp (-τ * ((m : ℝ) + 1 - (z : ℝ) / 2)) =
        Real.exp (τ * ((z : ℝ) / 2 - 1)) * Real.exp (-τ) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hZpow : Z ^ (z - 1) * (Y / Z) ^ m = Y ^ m * Z ^ (z - m - 1) := by
    rw [hsub, pow_add, div_pow]
    have hZm : Z ^ m ≠ 0 := pow_ne_zero m hZ
    field_simp [hZm]
  rw [hexp, mul_pow]
  calc
    ((m : ℝ) + 1) * (Real.exp (τ * ((z : ℝ) / 2 - 1)) * Real.exp (-τ) ^ m) * Y ^ m *
        Z ^ (z - m - 1)
      = Real.exp (τ * ((z : ℝ) / 2 - 1)) * ((m : ℝ) + 1) * Real.exp (-τ) ^ m *
          (Y ^ m * Z ^ (z - m - 1)) := by ring
    _ = Real.exp (τ * ((z : ℝ) / 2 - 1)) * ((m : ℝ) + 1) * Real.exp (-τ) ^ m *
          (Z ^ (z - 1) * (Y / Z) ^ m) := by rw [← hZpow]
    _ = Real.exp (τ * ((z : ℝ) / 2 - 1)) * Z ^ (z - 1) *
          (((m : ℝ) + 1) * (Real.exp (-τ) ^ m * (Y / Z) ^ m)) := by ring

/-- Factored form of the bare loop-modified lower branch sum `Z_1^{(0)}` (`eq:YZwithloop`). -/
theorem loopBareZ_eq {z : ℕ} (hz : 1 ≤ z) (τ Y : ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    loopBareZ z τ Y Z =
      ((z - 1).factorial : ℝ) * Real.exp (τ * ((z : ℝ) / 2)) * Z ^ (z - 1) *
        ∑ m ∈ range z, ((z : ℝ) - (m : ℝ)) * (Real.exp (-τ) * (Y / Z)) ^ m := by
  rw [loopBareZ_def, mul_assoc ((z - 1).factorial : ℝ), mul_assoc ((z - 1).factorial : ℝ)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < z := mem_range.mp hm
  have hsub : z - 1 = (z - m - 1) + m := by omega
  have hexp :
      Real.exp (-τ * ((m : ℝ) - (z : ℝ) / 2)) =
        Real.exp (τ * ((z : ℝ) / 2)) * Real.exp (-τ) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hZpow : Z ^ (z - 1) * (Y / Z) ^ m = Y ^ m * Z ^ (z - m - 1) := by
    rw [hsub, pow_add, div_pow]
    have hZm : Z ^ m ≠ 0 := pow_ne_zero m hZ
    field_simp [hZm]
  rw [hexp, mul_pow]
  calc
    ((z : ℝ) - (m : ℝ)) * (Real.exp (τ * ((z : ℝ) / 2)) * Real.exp (-τ) ^ m) * Y ^ m *
        Z ^ (z - m - 1)
      = Real.exp (τ * ((z : ℝ) / 2)) * ((z : ℝ) - (m : ℝ)) * Real.exp (-τ) ^ m *
          (Y ^ m * Z ^ (z - m - 1)) := by ring
    _ = Real.exp (τ * ((z : ℝ) / 2)) * ((z : ℝ) - (m : ℝ)) * Real.exp (-τ) ^ m *
          (Z ^ (z - 1) * (Y / Z) ^ m) := by rw [← hZpow]
    _ = Real.exp (τ * ((z : ℝ) / 2)) * Z ^ (z - 1) *
          (((z : ℝ) - (m : ℝ)) * (Real.exp (-τ) ^ m * (Y / Z) ^ m)) := by ring

/-- Exact ratio identity `Y_1^{(0)} / Z_1^{(0)} = e^{-τ} f_{0,z}(e^{-τ} Y / Z)`
(`eq:YZwithloop`). -/
theorem loopBareY_div_loopBareZ {z : ℕ} (hz : 1 ≤ z) (τ Y : ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    loopBareY z τ Y Z / loopBareZ z τ Y Z =
      Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * (Y / Z)) := by
  rw [loopBareY_eq hz τ Y hZ, loopBareZ_eq hz τ Y hZ]
  set x : ℝ := Real.exp (-τ) * (Y / Z)
  set Snum : ℝ := ∑ m ∈ range z, ((m : ℝ) + 1) * x ^ m
  set Sden : ℝ := ∑ m ∈ range z, ((z : ℝ) - (m : ℝ)) * x ^ m
  set K : ℝ := ((z - 1).factorial : ℝ) * Real.exp (τ * ((z : ℝ) / 2)) * Z ^ (z - 1)
  have hK : K ≠ 0 := by
    have hfac : ((z - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (z - 1)
    have hexp_ne : Real.exp (τ * ((z : ℝ) / 2)) ≠ 0 := Real.exp_ne_zero _
    have hZpow : Z ^ (z - 1) ≠ 0 := pow_ne_zero (z - 1) hZ
    exact mul_ne_zero (mul_ne_zero hfac hexp_ne) hZpow
  have hexp_split : Real.exp (τ * ((z : ℝ) / 2 - 1)) =
    Real.exp (-τ) * Real.exp (τ * ((z : ℝ) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum_eq :
      ((z - 1).factorial : ℝ) * Real.exp (τ * ((z : ℝ) / 2 - 1)) * Z ^ (z - 1) * Snum =
        K * (Real.exp (-τ) * Snum) := by
    rw [hexp_split]
    dsimp [K]
    ring
  have hrecNum : recurNum 0 z x = 2 * Snum := by
    rw [recurNum_def, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [pow_zero, one_mul]
    ring
  have hrecDen : recurDen 0 z x = 2 * Sden := by
    rw [recurDen_def, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [pow_zero, one_mul]
    ring
  rw [hnum_eq, mul_div_mul_left _ _ hK, recurMap_def, hrecNum, hrecDen,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc]

/-- Closed form of the bare 1D (`z = 2, n = 0`) recurrence map:
`f_{0,2}(W) = (2 W + 1) / (W + 2)` (Section 3). -/
theorem recurMap_zero_two (W : ℝ) :
    recurMap 0 2 W = (2 * W + 1) / (W + 2) := by
  rw [recurMap_def, recurNum_def, recurDen_def, sum_range_succ, sum_range_one, sum_range_succ,
    sum_range_one]
  simp only [pow_zero, Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero, mul_one,
    Nat.cast_one, pow_one]
  by_cases hW : W + 2 = 0
  · have hW' : W = -2 := by linarith
    subst hW'
    norm_num
  · have hW2 : 2 * W + 4 ≠ 0 := by
      intro h0
      apply hW
      linarith
    have hden_eq :
        1 * (2 + 1) - 0 - 1 + 2 + (1 * (2 + 1) - 2 - 1 + 2) * W = 2 * W + 4 := by ring
    rw [hden_eq, div_eq_div_iff hW2 hW]
    ring

/-- Closed form of the `n`-fold iterate `f_{0,2}^{[n]}(W)` for `W ≥ 0`:
`f_{0,2}^{[n]}(W) = ((3^n + 1) W + (3^n - 1)) / ((3^n - 1) W + (3^n + 1))` (Section 3). -/
theorem iter_recurMap_zero_two (n : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    (recurMap 0 2)^[n] W =
      (((3 : ℝ) ^ n + 1) * W + ((3 : ℝ) ^ n - 1)) /
        (((3 : ℝ) ^ n - 1) * W + ((3 : ℝ) ^ n + 1)) := by
  induction n generalizing W with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, recurMap_zero_two, ih]
    · have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hW2 : W + 2 ≠ 0 := by linarith
      have hden2 : ((3 : ℝ) ^ (n + 1) - 1) * W + ((3 : ℝ) ^ (n + 1) + 1) ≠ 0 := by
        have h3s : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      rw [pow_succ'] at hden2 ⊢
      have hden3 :
          ((3 : ℝ) ^ n - 1) * (2 * W + 1) + ((3 : ℝ) ^ n + 1) * (W + 2) ≠ 0 := by
        convert hden2 using 1
        ring
      have hsimp :
          (((3 : ℝ) ^ n + 1) * ((2 * W + 1) / (W + 2)) + ((3 : ℝ) ^ n - 1)) /
            (((3 : ℝ) ^ n - 1) * ((2 * W + 1) / (W + 2)) + ((3 : ℝ) ^ n + 1)) =
          (((3 : ℝ) ^ n + 1) * (2 * W + 1) + ((3 : ℝ) ^ n - 1) * (W + 2)) /
            (((3 : ℝ) ^ n - 1) * (2 * W + 1) + ((3 : ℝ) ^ n + 1) * (W + 2)) := by
        field_simp [hW2]
      rw [hsimp, div_eq_div_iff hden3 hden2]
      ring
    · have h2W : 0 ≤ 2 * W + 1 := by linarith
      have hW2 : 0 ≤ W + 2 := by linarith
      exact div_nonneg h2W hW2

/-- Loop-modified recurrence map `f̃_{n,z}(W, τ) = f_{0,2}^{[n]}(e^{-τ} f_{0,z}(e^{-τ} W))`
(`eq:YZwithloop` and `eq:loop-op-def`). -/
noncomputable def loopRecurMap (n z : ℕ) (W τ : ℝ) : ℝ :=
  (recurMap 0 2)^[n] (Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * W))

lemma loopRecurMap_def (n z : ℕ) (W τ : ℝ) :
    loopRecurMap n z W τ =
      (recurMap 0 2)^[n] (Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * W)) :=
  rfl

/-- At `τ = 0` and `W = 1`, the loop-modified recurrence evaluates to `1` (`z ≥ 1`). -/
@[simp]
theorem loopRecurMap_one_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    loopRecurMap n z 1 0 = 1 := by
  rw [loopRecurMap_def]
  simp only [neg_zero, Real.exp_zero, mul_one, recurMap_one 0 hz]
  rw [iter_recurMap_zero_two n zero_le_one]
  have hden : ((3 : ℝ) ^ n - 1) * 1 + ((3 : ℝ) ^ n + 1) ≠ 0 := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  field_simp [hden]
  ring

private lemma hasDerivAt_iter_zero_two_one (n : ℕ) :
    HasDerivAt (fun x ↦ (((3 : ℝ) ^ n + 1) * x + ((3 : ℝ) ^ n - 1)) /
      (((3 : ℝ) ^ n - 1) * x + ((3 : ℝ) ^ n + 1))) ((3 : ℝ) ^ n)⁻¹ 1 := by
  have hnum : HasDerivAt (fun x : ℝ ↦ ((3 : ℝ) ^ n + 1) * x + ((3 : ℝ) ^ n - 1))
      ((3 : ℝ) ^ n + 1) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul ((3 : ℝ) ^ n + 1)).add_const ((3 : ℝ) ^ n - 1)
  have hden : HasDerivAt (fun x : ℝ ↦ ((3 : ℝ) ^ n - 1) * x + ((3 : ℝ) ^ n + 1))
      ((3 : ℝ) ^ n - 1) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul ((3 : ℝ) ^ n - 1)).add_const ((3 : ℝ) ^ n + 1)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hden_ne : ((3 : ℝ) ^ n - 1) * 1 + ((3 : ℝ) ^ n + 1) ≠ 0 := by linarith
  have h3_ne : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  convert hnum.div hden hden_ne using 1
  field_simp [hden_ne, h3_ne]
  ring

private lemma hasDerivAt_recurMap_one (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    HasDerivAt (recurMap n z) (((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) 1 := by
  have hd : HasDerivAt (recurMap n z) (deriv (recurMap n z) 1) 1 :=
    DifferentiableAt.hasDerivAt <| by
      have hmap : recurMap n z = fun W ↦ recurNum n z W / recurDen n z W :=
        funext (recurMap_def n z)
      rw [hmap]
      refine DifferentiableAt.div ?_ ?_ (ne_of_gt (recurDen_pos n hz zero_le_one))
      · rw [funext (recurNum_def n z)]; fun_prop
      · rw [funext (recurDen_def n z)]; fun_prop
  rwa [deriv_recurMap_one n hz] at hd

private lemma hasDerivAt_loopRecurMap_tau_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    HasDerivAt (fun τ ↦ loopRecurMap n z 1 τ) (-(((z : ℝ) + 2) / (3 : ℝ) ^ (n + 1))) 0 := by
  have hinner_nonneg : ∀ τ : ℝ, 0 ≤ Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * 1) := by
    intro τ
    exact mul_nonneg (Real.exp_nonneg _)
      (le_of_lt (recurMap_pos 0 hz (mul_nonneg (Real.exp_nonneg _) zero_le_one)))
  have heq : (fun τ ↦ loopRecurMap n z 1 τ) =
      fun τ ↦
        (((3 : ℝ) ^ n + 1) * (Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * 1)) +
          ((3 : ℝ) ^ n - 1)) /
        (((3 : ℝ) ^ n - 1) * (Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * 1)) +
          ((3 : ℝ) ^ n + 1)) := by
    ext τ
    rw [loopRecurMap_def, iter_recurMap_zero_two n (hinner_nonneg τ)]
  rw [heq]
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-1) 0 :=
    ((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg).congr_deriv
      (by norm_num)
  have hexp1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ) * 1) (-1) 0 :=
    (hexp.mul_const (1 : ℝ)).congr_deriv (by ring)
  have hf0z : HasDerivAt (recurMap 0 z) (((z : ℝ) - 1) / 3) 1 := by
    simpa [pow_one] using hasDerivAt_recurMap_one 0 hz
  have hf0z' : HasDerivAt (recurMap 0 z) (((z : ℝ) - 1) / 3) (Real.exp (-0) * 1) := by
    convert hf0z using 1
    norm_num
  have hfcomp := hf0z'.comp (0 : ℝ) hexp1
  have hu : HasDerivAt (fun τ ↦ Real.exp (-τ) * recurMap 0 z (Real.exp (-τ) * 1))
      (-(((z : ℝ) + 2) / 3)) 0 := by
    refine (hexp.mul hfcomp).congr_deriv ?_
    simp only [Function.comp_apply, neg_zero, Real.exp_zero, mul_one, recurMap_one 0 hz]
    ring
  have hiter' :
      HasDerivAt (fun x ↦ (((3 : ℝ) ^ n + 1) * x + ((3 : ℝ) ^ n - 1)) /
        (((3 : ℝ) ^ n - 1) * x + ((3 : ℝ) ^ n + 1))) ((3 : ℝ) ^ n)⁻¹
        (Real.exp (-0) * recurMap 0 z (Real.exp (-0) * 1)) := by
    convert hasDerivAt_iter_zero_two_one n using 1
    simp [recurMap_one 0 hz]
  have houter := hiter'.comp (0 : ℝ) hu
  refine houter.congr_deriv ?_
  rw [pow_succ']
  field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]

/-- Small-`τ` first-order perturbation of `f̃_{n,z}(1, τ)` around the disordered fixed point
`W = 1`: `∂_τ|_{τ=0} f̃_{n,z}(1, τ) = -(z + 2) / 3^{n + 1}` (Section 3). -/
theorem deriv_loopRecurMap_tau_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    deriv (fun τ ↦ loopRecurMap n z 1 τ) 0 = -(((z : ℝ) + 2) / (3 : ℝ) ^ (n + 1)) :=
  (hasDerivAt_loopRecurMap_tau_zero n hz).deriv

/-- Derivative of the `M`-fold iterate `f_{n,z}^{[M]}` at the disordered fixed point `W = 1`:
`(f_{n,z}^{[M]})'(1) = ((z - 1) / 3^{n + 1})^M` (Section 3). -/
theorem deriv_iter_recurMap_one (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (M : ℕ) :
    HasDerivAt ((recurMap n z)^[M]) ((((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) ^ M) 1 := by
  induction M with
  | zero =>
    simpa using hasDerivAt_id (1 : ℝ)
  | succ M ih =>
    rw [Function.iterate_succ']
    have hfix : ((recurMap n z)^[M]) 1 = 1 := Function.iterate_fixed (recurMap_one n hz) M
    have hstep :
        HasDerivAt (recurMap n z) (((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) (((recurMap n z)^[M]) 1) := by
      rw [hfix]
      exact hasDerivAt_recurMap_one n hz
    refine (hstep.comp (1 : ℝ) ih).congr_deriv ?_
    ring

/-- Derivative of the central-spin magnetization at the disordered fixed point `W = 1`:
`m_z'(1) = -z(z + 2) / 12` (`eq:S-order1`). -/
theorem hasDerivAt_magnetization_one (z : ℕ) :
    HasDerivAt (magnetization z) (-((z : ℝ) * ((z : ℝ) + 2) / 12)) 1 := by
  set c : ℝ := (z : ℝ) * ((z : ℝ) + 2) / 12
  have hO : (fun ε : ℝ ↦ magnetization z (1 - ε) - c * ε) =O[nhds 0] (fun ε : ℝ ↦ ε ^ 2) :=
    magnetization_linearization z
  have ho_pow : (fun ε : ℝ ↦ ε ^ 2) =o[nhds (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    have h1 : (fun ε : ℝ ↦ ε) =o[nhds (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      exact continuous_id.continuousAt.tendsto
    simpa [pow_two] using h1.mul_isBigO (isBigO_refl (fun ε : ℝ ↦ ε) (nhds 0))
  have ho0 : (fun ε : ℝ ↦ magnetization z (1 - ε) - c * ε) =o[nhds 0] (fun ε : ℝ ↦ ε) :=
    hO.trans_isLittleO ho_pow
  have htend : Tendsto (fun x : ℝ ↦ 1 - x) (nhds (1 : ℝ)) (nhds (0 : ℝ)) := by
    have h : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) - x) 1 :=
      (continuous_const.sub continuous_id).continuousAt
    simpa using h.tendsto
  have ho1 := ho0.comp_tendsto htend
  rw [hasDerivAt_iff_isLittleO]
  refine (ho1.neg_right).congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · simp only [Function.comp_apply, sub_sub_cancel, magnetization_one, sub_zero, smul_eq_mul]
    ring
  · simp only [Function.comp_apply]
    ring

/-- Exact small-`τ` linear response of the `M`-step loop magnetization around `W = 1`:
`∂_τ|_{τ=0} m_z(f_{n,z}^{[M]}(f̃_{n,z}(1, τ))) =`
`(z(z + 2)^2 / (12 · 3^{n + 1})) ((z - 1) / 3^{n + 1})^M` (Section 3). -/
theorem deriv_loop_magnetization_tau_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (M : ℕ) :
    deriv (fun τ ↦ magnetization z ((recurMap n z)^[M] (loopRecurMap n z 1 τ))) 0 =
      ((z : ℝ) * ((z : ℝ) + 2) ^ 2 / (12 * (3 : ℝ) ^ (n + 1))) *
        (((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) ^ M := by
  have hloop := hasDerivAt_loopRecurMap_tau_zero n hz
  have hiter :
      HasDerivAt ((recurMap n z)^[M]) ((((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)) ^ M)
        (loopRecurMap n z 1 0) := by
    rw [loopRecurMap_one_zero n hz]
    exact deriv_iter_recurMap_one n hz M
  have hiter_loop := hiter.comp (0 : ℝ) hloop
  have hmag :
      HasDerivAt (magnetization z) (-((z : ℝ) * ((z : ℝ) + 2) / 12))
        (((recurMap n z)^[M]) (loopRecurMap n z 1 0)) := by
    rw [loopRecurMap_one_zero n hz, Function.iterate_fixed (recurMap_one n hz) M]
    exact hasDerivAt_magnetization_one z
  have hcomp := hmag.comp (0 : ℝ) hiter_loop
  change deriv (magnetization z ∘ (((recurMap n z)^[M]) ∘ fun τ ↦ loopRecurMap n z 1 τ)) 0 = _
  rw [hcomp.deriv]
  ring

/-- Effective two-point inverse correlation length `ξ'⁻¹ = ξ⁻¹ + log(z - 1)` diagnosed by the
loop operator (Section 3). -/
noncomputable def twoPointInvCorrLength (n z : ℕ) : ℝ :=
  invCorrLength n z + Real.log ((z : ℝ) - 1)

/-- Exact cancellation of `log(z - 1)` in the two-point inverse correlation length:
`ξ'⁻¹ = (n + 1) log 3`, so `exp(-M ξ'⁻¹) = (1 / 3^{n + 1})^M` (Section 3). -/
theorem twoPointInvCorrLength_eq (n z M : ℕ) (hz : 2 ≤ z) :
    twoPointInvCorrLength n z = ((n + 1 : ℕ) : ℝ) * Real.log 3 ∧
      Real.exp (-(M : ℝ) * twoPointInvCorrLength n z) =
        (1 / (3 : ℝ) ^ (n + 1)) ^ M := by
  have hz_sub_pos : (0 : ℝ) < (z : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
    linarith
  have h1 : twoPointInvCorrLength n z = ((n + 1 : ℕ) : ℝ) * Real.log 3 := by
    unfold twoPointInvCorrLength
    rw [invCorrLength_def]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ← Real.log_pow]
  have hneg :
      -(M : ℝ) * Real.log ((3 : ℝ) ^ (n + 1)) =
        (M : ℝ) * Real.log (1 / (3 : ℝ) ^ (n + 1)) := by
    rw [one_div, Real.log_inv]
    ring
  rw [hneg, Real.exp_nat_mul, Real.exp_log (div_pos zero_lt_one (pow_pos (by norm_num) (n + 1)))]

/-- Phase trichotomy for the effective two-point inverse correlation length `ξ'⁻¹` against
`log(z - 1)`: disorder (`z < 3^{n + 1} + 1`), criticality (`z = 3^{n + 1} + 1`), and order
(`z > 3^{n + 1} + 1`) (Section 3). -/
theorem twoPointInvCorrLength_trichotomy (n : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    (Real.log ((z : ℝ) - 1) < twoPointInvCorrLength n z ↔ z < 3 ^ (n + 1) + 1) ∧
      (twoPointInvCorrLength n z = Real.log ((z : ℝ) - 1) ↔ z = 3 ^ (n + 1) + 1) ∧
      (twoPointInvCorrLength n z < Real.log ((z : ℝ) - 1) ↔ 3 ^ (n + 1) + 1 < z) := by
  have hz_sub_pos : (0 : ℝ) < (z : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz
    linarith
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  have hval : twoPointInvCorrLength n z = Real.log ((3 : ℝ) ^ (n + 1)) := by
    rw [(twoPointInvCorrLength_eq n z 0 hz).1, ← Real.log_pow]
  rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.log_lt_log_iff hz_sub_pos h3_pos]
    constructor
    · intro h
      have h' : (z : ℝ) < ((3 ^ (n + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp h'
    · intro h
      have h' : (z : ℝ) < ((3 ^ (n + 1) + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr h
      push_cast at h'
      linarith
  · rw [Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr h3_pos) (Set.mem_Ioi.mpr hz_sub_pos)]
    constructor
    · intro h
      have h' : (z : ℝ) = ((3 ^ (n + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_injective h'
    · intro h
      have h' : (z : ℝ) = ((3 ^ (n + 1) + 1 : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast at h'
      linarith
  · rw [Real.log_lt_log_iff h3_pos hz_sub_pos]
    constructor
    · intro h
      have h' : ((3 ^ (n + 1) + 1 : ℕ) : ℝ) < (z : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp h'
    · intro h
      have h' : ((3 ^ (n + 1) + 1 : ℕ) : ℝ) < (z : ℝ) := Nat.cast_lt.mpr h
      push_cast at h'
      linarith

private lemma differentiableAt_recurMap (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    DifferentiableAt ℝ (recurMap n z) W := by
  have hmap : recurMap n z = fun x ↦ recurNum n z x / recurDen n z x :=
    funext (recurMap_def n z)
  rw [hmap]
  refine DifferentiableAt.div ?_ ?_ (ne_of_gt (recurDen_pos n hz hW))
  · rw [funext (recurNum_def n z)]; fun_prop
  · rw [funext (recurDen_def n z)]; fun_prop

private lemma magnetization_den_pos (z : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    0 < ∑ i ∈ range (z + 1), W ^ i :=
  sum_pos' (fun i _ ↦ pow_nonneg hW i) ⟨0, mem_range.mpr (Nat.succ_pos z), by simp⟩

private lemma differentiableAt_magnetization (z : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    DifferentiableAt ℝ (magnetization z) W := by
  have hmap :
      magnetization z = fun x ↦
        (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * x ^ i) /
          ∑ i ∈ range (z + 1), x ^ i :=
    funext (magnetization_def z)
  rw [hmap]
  refine DifferentiableAt.div ?_ ?_ (ne_of_gt (magnetization_den_pos z hW))
  · fun_prop
  · fun_prop

/-- Exact ordered-phase inverse correlation length `ξ_A⁻¹ = -log(f'_{n,z}(W₀))` governing the
exponential decay of perturbations around an ordered fixed point `W₀` (Section 3). -/
noncomputable def orderedInvCorrLength (n z : ℕ) (W₀ : ℝ) : ℝ :=
  -Real.log (deriv (recurMap n z) W₀)

lemma orderedInvCorrLength_def (n z : ℕ) (W₀ : ℝ) :
    orderedInvCorrLength n z W₀ = -Real.log (deriv (recurMap n z) W₀) :=
  rfl

/-- Derivative of the `M`-fold iterate `f_{n,z}^{[M]}` at any nonnegative fixed point `W₀` of
`f_{n,z}`: `(f_{n,z}^{[M]})'(W₀) = (f'_{n,z}(W₀))^M` (Section 3). -/
theorem hasDerivAt_iter_recurMap_fixedPoint (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W₀ : ℝ}
    (hW₀ : 0 ≤ W₀) (hfix : recurMap n z W₀ = W₀) (M : ℕ) :
    HasDerivAt ((recurMap n z)^[M]) ((deriv (recurMap n z) W₀) ^ M) W₀ := by
  induction M with
  | zero =>
    simpa using hasDerivAt_id W₀
  | succ M ih =>
    rw [Function.iterate_succ']
    have hiter : ((recurMap n z)^[M]) W₀ = W₀ := Function.iterate_fixed hfix M
    have hstep :
        HasDerivAt (recurMap n z) (deriv (recurMap n z) W₀) (((recurMap n z)^[M]) W₀) := by
      rw [hiter]
      exact (differentiableAt_recurMap n hz hW₀).hasDerivAt
    refine (hstep.comp W₀ ih).congr_deriv ?_
    ring

/-- Small-`τ` linear response of the `M`-step magnetization around a nonnegative fixed point `W₀`:
`∂_τ|_{τ=0} m_z(f_{n,z}^{[M]}(W₀ + α τ)) = α m'_z(W₀) (f'_{n,z}(W₀))^M` (Section 3). -/
theorem hasDerivAt_ordered_loop_magnetization_tau_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W₀ : ℝ}
    (hW₀ : 0 ≤ W₀) (hfix : recurMap n z W₀ = W₀) (α : ℝ) (M : ℕ) :
    HasDerivAt (fun τ ↦ magnetization z ((recurMap n z)^[M] (W₀ + α * τ)))
      (α * deriv (magnetization z) W₀ * (deriv (recurMap n z) W₀) ^ M) 0 := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ W₀ + α * τ) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).const_add W₀
  have hiter :
      HasDerivAt ((recurMap n z)^[M]) ((deriv (recurMap n z) W₀) ^ M) (W₀ + α * 0) := by
    simpa using hasDerivAt_iter_recurMap_fixedPoint n hz hW₀ hfix M
  have hiter_lin := hiter.comp (0 : ℝ) hlin
  have hmag :
      HasDerivAt (magnetization z) (deriv (magnetization z) W₀)
        (((recurMap n z)^[M]) (W₀ + α * 0)) := by
    simp only [mul_zero, add_zero, Function.iterate_fixed hfix M]
    exact (differentiableAt_magnetization z hW₀).hasDerivAt
  have hcomp := hmag.comp (0 : ℝ) hiter_lin
  refine hcomp.congr_deriv ?_
  ring

/-- Exact small-`τ` derivative of the `M`-step magnetization around a nonnegative fixed point `W₀`:
`∂_τ|_{τ=0} m_z(f_{n,z}^{[M]}(W₀ + α τ)) = α m'_z(W₀) (f'_{n,z}(W₀))^M` (Section 3). -/
theorem deriv_ordered_loop_magnetization_tau_zero (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W₀ : ℝ}
    (hW₀ : 0 ≤ W₀) (hfix : recurMap n z W₀ = W₀) (α : ℝ) (M : ℕ) :
    deriv (fun τ ↦ magnetization z ((recurMap n z)^[M] (W₀ + α * τ))) 0 =
      α * deriv (magnetization z) W₀ * (deriv (recurMap n z) W₀) ^ M :=
  (hasDerivAt_ordered_loop_magnetization_tau_zero n hz hW₀ hfix α M).deriv

/-- Exponential form of the iterated slope at a fixed point with positive derivative:
`exp(-M ξ_A⁻¹) = (f'_{n,z}(W₀))^M` where `ξ_A⁻¹ = -log(f'_{n,z}(W₀))` (Section 3). -/
theorem orderedInvCorrLength_exp_eq (n z M : ℕ) {W₀ : ℝ} (hd : 0 < deriv (recurMap n z) W₀) :
    Real.exp (-(M : ℝ) * orderedInvCorrLength n z W₀) = (deriv (recurMap n z) W₀) ^ M := by
  rw [orderedInvCorrLength_def]
  have hmul :
      -(M : ℝ) * -Real.log (deriv (recurMap n z) W₀) =
        (M : ℝ) * Real.log (deriv (recurMap n z) W₀) := by ring
  rw [hmul, Real.exp_nat_mul, Real.exp_log hd]

/-- Exponentially decaying form of the small-`τ` ordered-phase loop response:
`∂_τ|_{τ=0} m_z(f_{n,z}^{[M]}(W₀ + α τ)) = α m'_z(W₀) exp(-M ξ_A⁻¹)` when `f'_{n,z}(W₀) > 0`
(Section 3). -/
theorem deriv_ordered_loop_magnetization_eq_exp (n : ℕ) {z : ℕ} (hz : 1 ≤ z) {W₀ : ℝ}
    (hW₀ : 0 ≤ W₀) (hfix : recurMap n z W₀ = W₀) (hd : 0 < deriv (recurMap n z) W₀)
    (α : ℝ) (M : ℕ) :
    deriv (fun τ ↦ magnetization z ((recurMap n z)^[M] (W₀ + α * τ))) 0 =
      α * deriv (magnetization z) W₀ * Real.exp (-(M : ℝ) * orderedInvCorrLength n z W₀) := by
  rw [deriv_ordered_loop_magnetization_tau_zero n hz hW₀ hfix α M,
    orderedInvCorrLength_exp_eq n z M hd]

/-- Strict negativity of the central-spin magnetization derivative `m'_z(W) < 0` for `z ≥ 1` and
`W ≥ 0` (Section 3). -/
theorem deriv_magnetization_neg {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 0 ≤ W) :
    deriv (magnetization z) W < 0 := by
  set N : ℝ := ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i
  set N' : ℝ := ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * ((i : ℝ) * W ^ (i - 1))
  set D : ℝ := ∑ i ∈ range (z + 1), W ^ i
  set D' : ℝ := ∑ i ∈ range (z + 1), (i : ℝ) * W ^ (i - 1)
  have hD_pos : 0 < D := magnetization_den_pos z hW
  have hN : HasDerivAt (fun x ↦ ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * x ^ i) N' W :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i W).const_mul ((z : ℝ) / 2 - (i : ℝ))
  have hD : HasDerivAt (fun x ↦ ∑ i ∈ range (z + 1), x ^ i) D' W :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pow i W
  have hmag : HasDerivAt (magnetization z) ((N' * D - N * D') / D ^ 2) W := by
    have hmap :
        magnetization z = fun x ↦
          (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * x ^ i) /
            ∑ i ∈ range (z + 1), x ^ i :=
      funext (magnetization_def z)
    rw [hmap]
    exact hN.div hD (ne_of_gt hD_pos)
  rw [hmag.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hD_pos)
  set S : ℝ :=
    ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1),
      ((i : ℝ) - (j : ℝ)) * ((i : ℝ) * W ^ (i - 1) * W ^ j)
  have hS_eq : N * D' - N' * D = S := by
    have h1 :
        N * D' =
          ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1),
            ((z : ℝ) / 2 - (j : ℝ)) * ((i : ℝ) * W ^ (i - 1) * W ^ j) := by
      dsimp only [N, D']
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    have h2 :
        N' * D =
          ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1),
            ((z : ℝ) / 2 - (i : ℝ)) * ((i : ℝ) * W ^ (i - 1) * W ^ j) := by
      dsimp only [N', D]
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm : ∀ i j : ℕ,
      (i : ℝ) * W ^ (i - 1) * W ^ j - (j : ℝ) * W ^ (j - 1) * W ^ i =
        ((i : ℝ) - (j : ℝ)) * W ^ (i + j - 1) := by
    intro i j
    cases i with
    | zero => simp
    | succ i' =>
      cases j with
      | zero => simp
      | succ j' =>
        have h1 : i' + (j' + 1) = i' + 1 + (j' + 1) - 1 := by omega
        have h2 : j' + (i' + 1) = i' + 1 + (j' + 1) - 1 := by omega
        simp only [Nat.add_sub_cancel]
        rw [mul_assoc, ← pow_add, h1, mul_assoc, ← pow_add, h2]
        ring
  have hswap :
      S = ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1),
        ((j : ℝ) - (i : ℝ)) * ((j : ℝ) * W ^ (j - 1) * W ^ i) := by
    dsimp only [S]
    exact sum_comm
  have h2S :
      2 * S = ∑ i ∈ range (z + 1), ∑ j ∈ range (z + 1),
        ((i : ℝ) - (j : ℝ)) ^ 2 * W ^ (i + j - 1) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    dsimp only [S]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have ht := hterm i j
    calc
      ((i : ℝ) - (j : ℝ)) * ((i : ℝ) * W ^ (i - 1) * W ^ j) +
          ((j : ℝ) - (i : ℝ)) * ((j : ℝ) * W ^ (j - 1) * W ^ i)
        = ((i : ℝ) - (j : ℝ)) *
            ((i : ℝ) * W ^ (i - 1) * W ^ j - (j : ℝ) * W ^ (j - 1) * W ^ i) := by ring
      _ = ((i : ℝ) - (j : ℝ)) * (((i : ℝ) - (j : ℝ)) * W ^ (i + j - 1)) := by rw [ht]
      _ = ((i : ℝ) - (j : ℝ)) ^ 2 * W ^ (i + j - 1) := by ring
  have hnonneg :
      ∀ i ∈ range (z + 1), ∀ j ∈ range (z + 1),
        0 ≤ ((i : ℝ) - (j : ℝ)) ^ 2 * W ^ (i + j - 1) :=
    fun _ _ _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hW _)
  have h0 : (0 : ℕ) ∈ range (z + 1) := mem_range.mpr (Nat.succ_pos z)
  have h1 : (1 : ℕ) ∈ range (z + 1) := mem_range.mpr (by omega)
  have hle1 := single_le_sum (s := range (z + 1)) (hnonneg 1 h1) h0
  have hle2 := single_le_sum (s := range (z + 1)) (fun i hi ↦ sum_nonneg (hnonneg i hi)) h1
  have h1_le : (1 : ℝ) ≤ 2 * S := by
    have hval : (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) ^ 2 * W ^ (1 + 0 - 1) = 1 := by norm_num
    linarith
  linarith

end Papers.arxiv_2103_11819
