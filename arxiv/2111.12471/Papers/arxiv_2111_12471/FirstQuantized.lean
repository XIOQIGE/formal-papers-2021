module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichi Kosugi, Yusuke Nishiya, Hirofumi
   Nishi, Yu-ichiro Matsushita, "Probabilistic imaginary-time evolution by using forward and
   backward real-time evolution with a single ancilla: first-quantized eigensolver of quantum
   chemistry for ground states", arXiv:2111.12471, https://arxiv.org/abs/2111.12471. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2111_12471.ExactPITE
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# First-Quantized Eigensolver (FQE), CQFT, Kinetic Propagator, and 1D Potentials

This module formalizes Section 2.2 (`sec:methods:PITE_for_real_space`), Appendix C
(`sec:kinetic_propagator`), Appendix D (`sec:appendix:asymmetric_pot`), and Appendix E
(`sec:applications:parabolic`) of Kosugi, Nishiya, Nishi, and Matsushita, `arXiv:2111.12471`,
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2111_12471.gridPos`, `gridMom`, `kineticEnergy`: Discretized 1D real-space
  positions, centered momenta, and kinetic energies on `N = 2^n` points (`ZMod (2^n)`).
* `Papers.arxiv_2111_12471.momentumKet`: Momentum eigenstate `|p^{(s̃)}⟩` (Eq. (6)).
* `Papers.arxiv_2111_12471.cqft`: Centered quantum Fourier transform `QFT (σ_x ⊗ I_{2^{n-1}})`
  built directly from `Cslib.Quantum.qft (2^n)`.
* `Papers.arxiv_2111_12471.kineticPhaseGate`, `kineticOp`, `potentialOp`, `potentialPhaseGate`:
  1D kinetic and potential operators and diagonal phase gates.
* `Papers.arxiv_2111_12471.kineticPropagator`: Real-space kinetic propagator `J(ℓ; λ)`
  (Appendix C, lines 1753–1766).
* `Papers.arxiv_2111_12471.fqeQubitCount`, `fqeClassicalDim`, `pairwiseIntOp`: 3D
  many-electron FQE resource counts and pairwise interaction Hamiltonian (Section 2.2.2).
* `Papers.arxiv_2111_12471.doubleWellPotential`, `parabolicPotential`, `discreteReflection`:
  Asymmetric double-well potential (Appendix D), harmonic potential (Appendix E), and discrete
  spatial reflection involution.

## Main results

* `cqft_mulVec_ket`, `orthonormal_momentumKet`: `CQFT |k⟩_n = |p^{(k̃)}⟩` and orthonormality.
* `cqft_conj_kineticPhaseGate`: Eq. (7) (`CQFT_on_kinetic_rotation`),
  `CQFT · U_kin(Δt) · CQFT† = ∑_s e^{-i E_s Δt} |p^{(s̃)}⟩⟨p^{(s̃)}| = exp(-i T̂ Δt)`.
* `exp_smul_sub_one_sub_smul_isBigO_sq`, `suzukiTrotter_firstOrder`: First-order matrix
  exponential expansion and Suzuki–Trotter `e^{-i(A+B)Δt} = e^{-iAΔt} e^{-iBΔt} + O(Δt²)`
  (line 666).
* `st1_ctrl_cqft_cancellation`: Exact cancellation of adjacent `CQFT` / `CQFT†` gates in the
  forward/backward controlled ST1 block (`C_PITE^(ST1)`, lines 674–689).
* `kineticEvolution_apply_ket`, `kineticPropagator_neg`, `sum_kineticPropagator`,
  `sum_norm_sq_kineticPropagator`, `kineticOp_apply`: Appendix C propagator formula, symmetry
  `J(-ℓ; λ) = J(ℓ; λ)`, amplitude sum `∑ J(ℓ; λ) = 1`, probability conservation `∑ |J|² = 1`,
  and kinetic matrix elements.
* `fqeClassicalDim_eq_two_pow_qubits`, `exp_pairwiseIntOp_eq_prod`, `pite1D_cost_isBigO`,
  `fqe3D_int_dominates_kin`: 3D FQE memory/qubit scaling and pairwise diagonal factorization.
* `doubleWellPotential_continuous`, `doubleWellPotential_nonneg`,
  `discreteReflection_commute_kineticOp`, `parabolic_preserves_oddParity`: Appendix D–E
  potential regularity and exact odd-parity subspace invariance.
-/

public section

noncomputable section

open Complex Matrix Cslib.Quantum Filter Asymptotics
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2111_12471

/-! ### General first-order exponential remainder and Suzuki–Trotter theorem -/

section MatrixExpFirstOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper bound: for any square complex matrix `X`,
`‖exp (t • X) - (1 + t • X)‖ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * t ^ 2` for `|t| ≤ 1`. -/
theorem norm_exp_smul_sub_one_sub_smul_le (X : Matrix ι ι ℂ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖NormedSpace.exp (t • X) - (1 + t • X)‖ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * t ^ 2 := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • X)
  have hterm : ∀ k : ℕ,
      (((k.factorial : ℂ)⁻¹) • (t • X) ^ k) =
        ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • X ^ k := by
    intro k
    rw [smul_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_inv_mul,
      mul_smul]
    congr 1
    ext i j; simp [Complex.real_smul]
  have h0 : ((0 : ℕ).factorial : ℂ)⁻¹ • (t • X) ^ 0 = 1 := by simp
  have h1 : ((1 : ℕ).factorial : ℂ)⁻¹ • (t • X) ^ 1 = t • X := by simp
  have hshift := (hasSum_nat_add_iff' 2).mpr hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1] at hshift
  have hnorm_le : ∀ k : ℕ,
      ‖(((k + 2).factorial : ℂ)⁻¹ • (t • X) ^ (k + 2))‖ ≤
        t ^ 2 * ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [hterm (k + 2), norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      Nat.abs_cast]
    have ht_pow : |t| ^ (k + 2) ≤ t ^ 2 := by
      rw [pow_add, sq_abs]
      have hk : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      calc |t| ^ k * t ^ 2 ≤ 1 * t ^ 2 := by gcongr
        _ = t ^ 2 := one_mul _
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hX_pow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (by omega)
    have hX_split : ‖X‖ ^ (k + 2) = ‖X‖ ^ 2 * ‖X‖ ^ k := by
      rw [pow_add, mul_comm]
    have hdiv : |t| ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ t ^ 2 / (k.factorial : ℝ) := by
      have hkpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hk2pos : (0 : ℝ) < ((k + 2).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
      rw [div_le_div_iff₀ hk2pos hkpos]
      calc |t| ^ (k + 2) * (k.factorial : ℝ)
          ≤ t ^ 2 * (k.factorial : ℝ) := by gcongr
        _ ≤ t ^ 2 * ((k + 2).factorial : ℝ) := by gcongr
    calc |t| ^ (k + 2) / ((k + 2).factorial : ℝ) * ‖X ^ (k + 2)‖
        ≤ (t ^ 2 / (k.factorial : ℝ)) * (‖X‖ ^ 2 * ‖X‖ ^ k) := by
          rw [← hX_split]; gcongr
      _ = t ^ 2 * ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by ring
  have hexp_sum : HasSum (fun k : ℕ ↦ t ^ 2 * ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)))
      ((‖X‖ ^ 2 * Real.exp ‖X‖) * t ^ 2) := by
    have hbase := Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
    have hbase' : HasSum (fun k : ℕ ↦ ‖X‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖X‖) := by
      simpa [div_eq_inv_mul, smul_eq_mul, mul_comm] using hbase
    have hmul := hbase'.mul_left (t ^ 2 * ‖X‖ ^ 2)
    convert hmul using 1
    ring
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(((k + 2).factorial : ℂ)⁻¹ • (t • X) ^ (k + 2))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hexp_sum.summable
  calc ‖NormedSpace.exp (t • X) - (1 + t • X)‖
      = ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ • (t • X) ^ (k + 2))‖ := by
        rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹ • (t • X) ^ (k + 2))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (t ^ 2 * ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ))) :=
        hsum_norm.tsum_le_tsum hnorm_le hexp_sum.summable
    _ = (‖X‖ ^ 2 * Real.exp ‖X‖) * t ^ 2 := hexp_sum.tsum_eq

/-- First-order matrix exponential expansion: `exp(t • X) - (1 + t • X) = O(t²)` as `t → 0`. -/
theorem exp_smul_sub_one_sub_smul_isBigO_sq (X : Matrix ι ι ℂ) :
    (fun t : ℝ ↦ NormedSpace.exp (t • X) - (1 + t • X)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖X‖ ^ 2 * Real.exp ‖X‖, Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun t ht ↦ ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at ht
  have h := norm_exp_smul_sub_one_sub_smul_le X ht.le
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using h

/-- **First-order Suzuki–Trotter theorem** (Section 2.2.1, line 666):
For any two square complex matrices `A, B`,
`exp(-i (A + B) Δt) - exp(-i A Δt) exp(-i B Δt) = O(Δt²)` as `Δt → 0`. -/
theorem suzukiTrotter_firstOrder (A B : Matrix ι ι ℂ) :
    (fun Δt : ℝ ↦
      NormedSpace.exp (-(Complex.I • (Δt • (A + B)))) -
      NormedSpace.exp (-(Complex.I • (Δt • A))) *
        NormedSpace.exp (-(Complex.I • (Δt • B)))) =O[𝓝 0]
    (fun Δt : ℝ ↦ Δt ^ 2) := by
  set X : Matrix ι ι ℂ := -(Complex.I • A)
  set Y : Matrix ι ι ℂ := -(Complex.I • B)
  have hX : ∀ Δt : ℝ, -(Complex.I • (Δt • A)) = Δt • X := fun Δt ↦ by
    ext i j; simp [X, Complex.real_smul]; ring
  have hY : ∀ Δt : ℝ, -(Complex.I • (Δt • B)) = Δt • Y := fun Δt ↦ by
    ext i j; simp [Y, Complex.real_smul]; ring
  have hXY : ∀ Δt : ℝ, -(Complex.I • (Δt • (A + B))) = Δt • (X + Y) := fun Δt ↦ by
    ext i j; simp [X, Y, Complex.real_smul]; ring
  simp_rw [hX, hY, hXY]
  set rX : ℝ → Matrix ι ι ℂ := fun t ↦ NormedSpace.exp (t • X) - (1 + t • X)
  set rY : ℝ → Matrix ι ι ℂ := fun t ↦ NormedSpace.exp (t • Y) - (1 + t • Y)
  set rXY : ℝ → Matrix ι ι ℂ := fun t ↦ NormedSpace.exp (t • (X + Y)) - (1 + t • (X + Y))
  have hrX : rX =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := exp_smul_sub_one_sub_smul_isBigO_sq X
  have hrY : rY =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := exp_smul_sub_one_sub_smul_isBigO_sq Y
  have hrXY : rXY =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := exp_smul_sub_one_sub_smul_isBigO_sq (X + Y)
  have hquad : (fun t : ℝ ↦ (t ^ 2) • (X * Y)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨‖X * Y‖, Filter.Eventually.of_forall fun t ↦ by
      rw [norm_smul, mul_comm]⟩
  have hmul_bound : ∀ {f g : ℝ → Matrix ι ι ℂ} {C : ℝ},
      (∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ ≤ C) → g =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) →
      (fun t : ℝ ↦ f t * g t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    intro f g C hf hg
    rw [Asymptotics.isBigO_iff] at hg ⊢
    obtain ⟨c, hc⟩ := hg
    refine ⟨max C 0 * c, by
      filter_upwards [hf, hc] with t hft hgt
      calc ‖f t * g t‖ ≤ ‖f t‖ * ‖g t‖ := norm_mul_le _ _
        _ ≤ max C 0 * (c * ‖t ^ 2‖) := by
            have hC : ‖f t‖ ≤ max C 0 := hft.trans (le_max_left C 0)
            gcongr
        _ = max C 0 * c * ‖t ^ 2‖ := by ring⟩
  have h1X_bdd : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(1 : Matrix ι ι ℂ) + t • X‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖X‖ := by
    refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    calc ‖(1 : Matrix ι ι ℂ) + t • X‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖t • X‖ := norm_add_le _ _
      _ = ‖(1 : Matrix ι ι ℂ)‖ + |t| * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + 1 * ‖X‖ := by gcongr
      _ = ‖(1 : Matrix ι ι ℂ)‖ + ‖X‖ := by rw [one_mul]
  have h1Y_bdd : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(1 : Matrix ι ι ℂ) + t • Y‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖Y‖ := by
    refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    calc ‖(1 : Matrix ι ι ℂ) + t • Y‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖t • Y‖ := norm_add_le _ _
      _ = ‖(1 : Matrix ι ι ℂ)‖ + |t| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + 1 * ‖Y‖ := by gcongr
      _ = ‖(1 : Matrix ι ι ℂ)‖ + ‖Y‖ := by rw [one_mul]
  have hrX_bdd : ∀ᶠ t in 𝓝 (0 : ℝ), ‖rX t‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
    refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    calc ‖rX t‖ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * t ^ 2 := norm_exp_smul_sub_one_sub_smul_le X ht.le
      _ ≤ (‖X‖ ^ 2 * Real.exp ‖X‖) * 1 := by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht.le]
          gcongr
      _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := mul_one _
  have hmul_right : ∀ {f g : ℝ → Matrix ι ι ℂ} {C : ℝ},
      f =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) → (∀ᶠ t in 𝓝 (0 : ℝ), ‖g t‖ ≤ C) →
      (fun t : ℝ ↦ f t * g t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    intro f g C hf hg
    rw [Asymptotics.isBigO_iff] at hf ⊢
    obtain ⟨c, hc⟩ := hf
    refine ⟨c * max C 0, by
      filter_upwards [hc, hg] with t hft hgt
      calc ‖f t * g t‖ ≤ ‖f t‖ * ‖g t‖ := norm_mul_le _ _
        _ ≤ (c * ‖t ^ 2‖) * max C 0 := by
            have hC : ‖g t‖ ≤ max C 0 := hgt.trans (le_max_left C 0)
            have hc0 : 0 ≤ c * ‖t ^ 2‖ := (norm_nonneg (f t)).trans hft
            gcongr
        _ = c * max C 0 * ‖t ^ 2‖ := by ring⟩
  have hcomb :
      (fun t : ℝ ↦ rXY t - (t ^ 2) • (X * Y) - ((1 + t • X) * rY t) -
        (rX t * (1 + t • Y)) - (rX t * rY t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) :=
    ((((hrXY.sub hquad).sub (hmul_bound h1X_bdd hrY)).sub
      (hmul_right hrX h1Y_bdd)).sub (hmul_bound hrX_bdd hrY))
  refine hcomb.congr' (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have hexX : NormedSpace.exp (t • X) = (1 + t • X) + rX t := by simp [rX]
  have hexY : NormedSpace.exp (t • Y) = (1 + t • Y) + rY t := by simp [rY]
  have hexXY : NormedSpace.exp (t • (X + Y)) = (1 + t • (X + Y)) + rXY t := by simp [rXY]
  have h1 : (1 + t • X) * (1 + t • Y) = 1 + t • (X + Y) + (t ^ 2) • (X * Y) := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← sq, one_pow, smul_add]
    abel
  have hprod : ((1 + t • X) + rX t) * ((1 + t • Y) + rY t) =
      (1 + t • X) * (1 + t • Y) + (1 + t • X) * rY t + rX t * (1 + t • Y) + rX t * rY t := by
    simp only [add_mul, mul_add]
    abel
  rw [hexX, hexY, hexXY, hprod, h1]
  abel

end MatrixExpFirstOrder

/-! ### 1D real-space discretization, momentum eigenstates, and CQFT (Section 2.2.1) -/

/-- Spatial grid step `Δx = L / 2^n` (Section 2.2.1, line 543). -/
def gridStep (n : ℕ) (L : ℝ) : ℝ :=
  L / (2 ^ n : ℝ)

/-- Discretized position `x^{(k)} = k Δx` for `k : ZMod (2^n)` (line 542). -/
def gridPos (n : ℕ) (L : ℝ) (k : ZMod (2 ^ n)) : ℝ :=
  (k.val : ℝ) * gridStep n L

/-- Reciprocal-space step `Δp = 2π / L` (line 569). -/
def momStep (L : ℝ) : ℝ :=
  2 * Real.pi / L

/-- Centered integer index `s̃ = s - N/2` (`N = 2^n`, `n ≥ 1`) from line 605. -/
def centeredIdx (n : ℕ) (s : ZMod (2 ^ n)) : ℤ :=
  (s.val : ℤ) - (2 ^ (n - 1) : ℤ)

/-- Discretized momentum `p^{(s̃)} = s̃ Δp` (line 562). -/
def gridMom (n : ℕ) (L : ℝ) (s : ZMod (2 ^ n)) : ℝ :=
  (centeredIdx n s : ℝ) * momStep L

/-- Discrete kinetic energy `E_s = s̃² (Δp)² / (2 m)` (line 610). -/
def kineticEnergy (n : ℕ) (L m : ℝ) (s : ZMod (2 ^ n)) : ℝ :=
  (centeredIdx n s : ℝ) ^ 2 * (momStep L) ^ 2 / (2 * m)

/-- Momentum eigenstate `|p^{(s̃)}⟩ = (1 / √N) ∑_k exp(i p^{(s̃)} x^{(k)}) |k⟩_n`
(Eq. (6), `def_mom_eigenstate`). -/
def momentumKet (n : ℕ) (L : ℝ) (s : ZMod (2 ^ n)) : EuclideanSpace ℂ (ZMod (2 ^ n)) :=
  WithLp.toLp 2 fun k ↦
    Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k : ℝ) : ℂ)) /
      (Real.sqrt (2 ^ n : ℕ) : ℂ)

/-- Highest-bit flip offset `N / 2 = 2^(n - 1)` in `ZMod (2^n)`. -/
def msbShift (n : ℕ) : ZMod (2 ^ n) :=
  ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))

/-- Highest-bit flip matrix `σ_x ⊗ I_{2^{n-1}}` acting on `ZMod (2^n)` by `k ↦ k + 2^(n - 1)`. -/
def msbFlipMatrix (n : ℕ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  Matrix.of fun j k ↦ if j = k + msbShift n then 1 else 0

/-- Centered quantum Fourier transform `CQFT = QFT (σ_x ⊗ I_{2^{n-1}})` (Section 2.2.1, line 590),
defined directly via `Cslib.Quantum.qft (2 ^ n)`. -/
def cqft (n : ℕ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  (Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ) * msbFlipMatrix n

/-- Helper: `msbShift n + msbShift n = 0` in `ZMod (2^n)` for `1 ≤ n`. -/
private lemma msbShift_add_self {n : ℕ} (hn : 1 ≤ n) : msbShift n + msbShift n = 0 := by
  unfold msbShift
  rw [← Nat.cast_add, ← two_mul, ← pow_succ', Nat.sub_add_cancel hn, ZMod.natCast_self]

/-- `msbFlipMatrix n` is unitary for `1 ≤ n`. -/
theorem msbFlipMatrix_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) :
    msbFlipMatrix n ∈ unitaryGroup (ZMod (2 ^ n)) ℂ := by
  have hinv : ∀ k : ZMod (2 ^ n), (k + msbShift n) + msbShift n = k := fun k ↦ by
    rw [add_assoc, msbShift_add_self hn, add_zero]
  rw [mem_unitaryGroup_iff]
  ext a b
  simp only [msbFlipMatrix, Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (a + msbShift n)]
  · rw [hinv a]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · intro x _ hxa
    have hne : a ≠ x + msbShift n := by
      intro h; apply hxa; rw [h, hinv x]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `cqft n` is unitary for `1 ≤ n`. -/
theorem cqft_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) :
    cqft n ∈ unitaryGroup (ZMod (2 ^ n)) ℂ :=
  mul_mem (Cslib.Quantum.qft (2 ^ n)).property (msbFlipMatrix_mem_unitaryGroup hn)

/-- Key Fourier phase identity: for `1 ≤ n`, `L ≠ 0`, and `j, k : ZMod (2^n)`,
`exp(2πi j (k + 2^(n-1)) / 2^n) = exp(i p^{(k̃)} x^{(j)})`. -/
private lemma exp_cqft_phase_eq {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0)
    (j k : ZMod (2 ^ n)) :
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * ((k + msbShift n).val : ℂ) /
        (2 ^ n : ℕ)) =
      Complex.exp (Complex.I * ((gridMom n L k * gridPos n L j : ℝ) : ℂ)) := by
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hshift_val : (msbShift n).val = 2 ^ (n - 1) := by
    unfold msbShift
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
    omega
  have hmod : ∃ q : ℤ, ((k + msbShift n).val : ℤ) =
      (k.val : ℤ) - (2 ^ (n - 1) : ℤ) + q * (2 ^ n : ℤ) := by
    have hadd : (k + msbShift n).val = (k.val + 2 ^ (n - 1)) % 2 ^ n := by
      rw [ZMod.val_add, hshift_val]
    have hdiv := Nat.div_add_mod (k.val + 2 ^ (n - 1)) (2 ^ n)
    refine ⟨1 - ((k.val + 2 ^ (n - 1)) / 2 ^ n : ℤ), ?_⟩
    have hdivZ : ((2 ^ n : ℕ) : ℤ) * (((k.val + 2 ^ (n - 1)) / 2 ^ n : ℕ) : ℤ) +
        (((k.val + 2 ^ (n - 1)) % 2 ^ n : ℕ) : ℤ) =
        (k.val : ℤ) + (2 ^ (n - 1) : ℤ) := by
      exact_mod_cast hdiv
    have hpowZ : (2 : ℤ) * (2 ^ (n - 1) : ℤ) = (2 ^ n : ℤ) := by exact_mod_cast hpow
    rw [hadd]
    push_cast at hdivZ ⊢
    linarith
  obtain ⟨q, hq⟩ := hmod
  have hdiff :
      2 * Real.pi * Complex.I * (j.val : ℂ) * ((k + msbShift n).val : ℂ) / (2 ^ n : ℕ) -
      Complex.I * ((gridMom n L k * gridPos n L j : ℝ) : ℂ) =
      ((j.val : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
    have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n))
    have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hqC : ((k + msbShift n).val : ℂ) =
        ((centeredIdx n k : ℝ) : ℂ) + (q : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
      rw [Complex.ofReal_intCast]
      unfold centeredIdx
      exact_mod_cast hq
    unfold gridMom gridPos momStep gridStep
    rw [hqC]
    push_cast
    field_simp [hNne, hLne]
    ring
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨(j.val : ℤ) * q, by
    have h := eq_add_of_sub_eq hdiff
    rw [h, add_comm]⟩

/-- **CQFT action on computational basis states** (Section 2.2.1, lines 598–602):
`CQFT |k⟩_n = |p^{(k̃)}⟩` for all `1 ≤ n`, `L ≠ 0`, and `k : ZMod (2^n)`. -/
theorem cqft_mulVec_ket {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (k : ZMod (2 ^ n)) :
    cqft n *ᵥ (ket k).ofLp = (momentumKet n L k).ofLp := by
  ext j
  have hmv : (cqft n *ᵥ (ket k).ofLp) j = cqft n j k := by
    simp only [Matrix.mulVec, dotProduct, ket_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [hxk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hmv, cqft, Matrix.mul_apply]
  rw [Finset.sum_eq_single (k + msbShift n)]
  · simp only [msbFlipMatrix, Matrix.of_apply, ite_true, mul_one]
    rw [Cslib.Quantum.qft_apply_eq_exp, exp_cqft_phase_eq hn hL j k]
    rfl
  · intro x _ hxk
    simp [msbFlipMatrix, hxk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entry formula for `cqft n` in terms of `gridMom` and `gridPos`. -/
theorem cqft_apply {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (j k : ZMod (2 ^ n)) :
    cqft n j k = (momentumKet n L k).ofLp j := by
  have h := congrFun (cqft_mulVec_ket hn hL k) j
  have hmv : (cqft n *ᵥ (ket k).ofLp) j = cqft n j k := by
    simp only [Matrix.mulVec, dotProduct, ket_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [hxk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [← hmv, h]

/-- Momentum eigenstates `{|p^{(s̃)}⟩}` form an orthonormal basis of `EuclideanSpace ℂ (ZMod (2^n))`
(used for completeness in Eq. (7), line 637). -/
theorem orthonormal_momentumKet {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) :
    Orthonormal ℂ (momentumKet n L) := by
  have hU : cqft n ∈ unitaryGroup (ZMod (2 ^ n)) ℂ := cqft_mem_unitaryGroup hn
  rw [mem_unitaryGroup_iff'] at hU
  rw [orthonormal_iff_ite]
  intro s t
  have hinner : inner ℂ (momentumKet n L s) (momentumKet n L t) =
      ((cqft n)ᴴ * cqft n) s t := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, Matrix.conjTranspose_apply, ← cqft_apply hn hL j s,
      ← cqft_apply hn hL j t, mul_comm]
  rw [hinner, ← star_eq_conjTranspose, hU, Matrix.one_apply]

/-! ### Kinetic and potential evolution operators (Eq. (7) & Section 2.2.1) -/

/-- Diagonal kinetic-phase gate `U_kin(Δt) |j⟩_n = exp(-i E_j Δt) |j⟩_n` (line 614). -/
def kineticPhaseGate (n : ℕ) (L m Δt : ℝ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  Matrix.diagonal fun j ↦ Complex.exp (-(Complex.I * ((kineticEnergy n L m j * Δt : ℝ) : ℂ)))

/-- First-quantized 1D kinetic-energy Hamiltonian `T̂ = CQFT · diag(E) · CQFT†` (line 610). -/
def kineticOp (n : ℕ) (L m : ℝ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  cqft n * Matrix.diagonal (fun s ↦ (kineticEnergy n L m s : ℂ)) * (cqft n)ᴴ

/-- Diagonal potential operator `V(x̂) |k⟩_n = V(x^{(k)}) |k⟩_n` (line 644). -/
def potentialOp (n : ℕ) (L : ℝ) (V : ℝ → ℝ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  Matrix.diagonal fun k ↦ (V (gridPos n L k) : ℂ)

/-- Diagonal potential-phase gate `U_pot(Δt) |k⟩_n = exp(-i V(x^{(k)}) Δt) |k⟩_n` (line 648). -/
def potentialPhaseGate (n : ℕ) (L : ℝ) (V : ℝ → ℝ) (Δt : ℝ) :
    Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  Matrix.diagonal fun k ↦ Complex.exp (-(Complex.I * ((V (gridPos n L k) * Δt : ℝ) : ℂ)))

/-- `kineticOp n L m` is Hermitian. -/
theorem kineticOp_isHermitian (n : ℕ) (L m : ℝ) : (kineticOp n L m).IsHermitian := by
  unfold kineticOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `potentialOp n L V` is Hermitian. -/
theorem potentialOp_isHermitian (n : ℕ) (L : ℝ) (V : ℝ → ℝ) : (potentialOp n L V).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [potentialOp]
  · simp [potentialOp, hij, Ne.symm hij]

/-- `U_pot(Δt) = exp(-i V(x̂) Δt)` (line 648). -/
theorem potentialPhaseGate_eq_exp (n : ℕ) (L : ℝ) (V : ℝ → ℝ) (Δt : ℝ) :
    potentialPhaseGate n L V Δt = NormedSpace.exp (-(Complex.I • (Δt • potentialOp n L V))) := by
  have harg : -(Complex.I • (Δt • potentialOp n L V)) =
      Matrix.diagonal (fun k ↦ -(Complex.I * ((V (gridPos n L k) * Δt : ℝ) : ℂ))) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [potentialOp, Complex.real_smul]; ring
    · simp [potentialOp, hij]
  rw [harg, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [potentialPhaseGate, Complex.exp_eq_exp_ℂ]
  · simp [potentialPhaseGate, hij]

/-- **Eq. (7) (`CQFT_on_kinetic_rotation`, lines 620–636)**:
`CQFT · U_kin(Δt) · CQFT† = ∑_s e^{-i E_s Δt} |p^{(s̃)}⟩⟨p^{(s̃)}| = exp(-i T̂ Δt)`. -/
theorem cqft_conj_kineticPhaseGate {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (m Δt : ℝ) :
    cqft n * kineticPhaseGate n L m Δt * (cqft n)ᴴ =
      ∑ s : ZMod (2 ^ n),
        Complex.exp (-(Complex.I * ((kineticEnergy n L m s * Δt : ℝ) : ℂ))) •
          pureState (momentumKet n L s) ∧
    cqft n * kineticPhaseGate n L m Δt * (cqft n)ᴴ =
      NormedSpace.exp (-(Complex.I • (Δt • kineticOp n L m))) := by
  have hU : cqft n ∈ unitaryGroup (ZMod (2 ^ n)) ℂ := cqft_mem_unitaryGroup hn
  constructor
  · ext j k
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureState_apply, kineticPhaseGate, Matrix.conjTranspose_apply, ← cqft_apply hn hL]
    have hleft :
        ∑ x : ZMod (2 ^ n),
          (∑ s : ZMod (2 ^ n), cqft n j s *
            Matrix.diagonal (fun a ↦ Complex.exp
              (-(Complex.I * ((kineticEnergy n L m a * Δt : ℝ) : ℂ)))) s x) *
          star (cqft n k x) =
        ∑ s : ZMod (2 ^ n),
          cqft n j s * Complex.exp (-(Complex.I * ((kineticEnergy n L m s * Δt : ℝ) : ℂ))) *
          star (cqft n k s) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro s _ hsx; simp [hsx]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hleft]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  · have hunit : IsUnit (cqft n) :=
      (Unitary.toUnits (⟨cqft n, hU⟩ : unitaryGroup (ZMod (2 ^ n)) ℂ)).isUnit
    have hinv : (cqft n)⁻¹ = (cqft n)ᴴ := by
      rw [Matrix.inv_eq_right_inv]
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
      exact hU
    have harg : -(Complex.I • (Δt • kineticOp n L m)) =
        cqft n *
          Matrix.diagonal (fun s ↦ -(Complex.I * ((kineticEnergy n L m s * Δt : ℝ) : ℂ))) *
          (cqft n)⁻¹ := by
      rw [hinv, kineticOp]
      have hpullC : ∀ (c : ℂ) (A B C : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ),
          c • (A * B * C) = A * (c • B) * C := fun c A B C ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      have hpullR : ∀ (r : ℝ) (A B C : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ),
          r • (A * B * C) = A * (r • B) * C := fun r A B C ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hpullR, hpullC, ← neg_mul, ← mul_neg]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.real_smul]; ring
      · simp [hij]
    rw [harg, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [kineticPhaseGate, Complex.exp_eq_exp_ℂ]
    · simp [kineticPhaseGate, hij]

/-- **CQFT cancellation in `C_PITE^(ST1)`** (Section 2.2.1, lines 674–689, Fig. 2(a)):
For any unitary `Q` (`CQFT`) and gates `U_kin, U_pot`, the forward/backward controlled
first-order Suzuki–Trotter block factors with only ONE uncontrolled `Q†` and ONE uncontrolled `Q`.
-/
theorem st1_ctrl_cqft_cancellation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q Ukin Upot : Matrix ι ι ℂ) :
    (let Urte := Q * Ukin * Qᴴ * Upot
    ctrlUnitary Urte Urteᴴ =
      ctrlUnitary 1 Upotᴴ * (Q ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        ctrlUnitary Ukin Ukinᴴ * (Qᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        ctrlUnitary Upot 1) := by
  intro Urte
  have hQ_eq : ∀ A : Matrix ι ι ℂ, A ⊗ₖ (1 : Matrix Bool Bool ℂ) = ctrlUnitary A A := fun A ↦ by
    rw [ctrlUnitary_eq, ← kronecker_add, projZero_add_projOne]
  rw [hQ_eq Q, hQ_eq Qᴴ, ctrlUnitary_mul, ctrlUnitary_mul, ctrlUnitary_mul, ctrlUnitary_mul]
  congr 1
  · simp only [Urte, Matrix.one_mul, Matrix.mul_assoc]
  · simp only [Urte, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_one, Matrix.mul_assoc]

/-! ### Appendix C: Kinetic propagator `J(ℓ; λ)` and kinetic matrix elements -/

/-- 1D real-space kinetic propagator `J(ℓ; λ)` from Appendix C (lines 1753–1766). -/
def kineticPropagator (n : ℕ) (ℓ : ℤ) (lam : ℝ) : ℂ :=
  ((2 ^ n : ℕ) : ℂ)⁻¹ * Complex.exp (-(Complex.I * Real.pi * (ℓ : ℂ))) *
    ∑ s : ZMod (2 ^ n),
      Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
        2 * Real.pi * Complex.I * (ℓ : ℂ) * (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ))

/-- Helper: `exp(i p^{(s̃)} (x^{(k')} - x^{(k)}))` equals
`exp(-iπ(k' - k)) * exp(2πi s (k' - k) / 2^n)`. -/
private lemma exp_mom_pos_diff {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0)
    (s k k' : ZMod (2 ^ n)) :
    Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k' : ℝ) : ℂ)) *
      star (Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k : ℝ) : ℂ))) =
    Complex.exp (-(Complex.I * Real.pi * (((k'.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (((k'.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) *
        (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hpow : (2 : ℂ) * (2 : ℂ) ^ (n - 1) = (2 : ℂ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n))
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  unfold gridMom gridPos momStep gridStep centeredIdx
  push_cast
  field_simp [hNne, hLne]
  rw [← hpow]
  ring

/-- **Appendix C kinetic-evolution amplitude theorem** (lines 1712–1750):
`⟨k' | exp(-i T̂ Δt) | k⟩ = J(k' - k; (Δp)² Δt / (2 m))`. -/
theorem kineticEvolution_apply_ket {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (m Δt : ℝ)
    (k k' : ZMod (2 ^ n)) :
    (NormedSpace.exp (-(Complex.I • (Δt • kineticOp n L m))) *ᵥ (ket k).ofLp) k' =
      kineticPropagator n ((k'.val : ℤ) - (k.val : ℤ)) ((momStep L) ^ 2 / (2 * m) * Δt) := by
  have hmv : ∀ A : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ, (A *ᵥ (ket k).ofLp) k' = A k' k := by
    intro A
    simp only [Matrix.mulVec, dotProduct, ket_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [hxk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hmv, ← (cqft_conj_kineticPhaseGate hn hL m Δt).2,
    (cqft_conj_kineticPhaseGate hn hL m Δt).1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply]
  unfold kineticPropagator
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmk : ∀ a : ZMod (2 ^ n), (momentumKet n L s).ofLp a =
      Complex.exp (Complex.I * ((gridMom n L s * gridPos n L a : ℝ) : ℂ)) /
        (Real.sqrt (2 ^ n : ℕ) : ℂ) := fun _ ↦ rfl
  rw [hmk k', hmk k, div_eq_mul_inv, div_eq_mul_inv, star_mul', Complex.star_def, map_inv₀,
    Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  calc _ = ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) *
        Complex.exp (-(Complex.I * ((kineticEnergy n L m s * Δt : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k' : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k : ℝ) : ℂ)))) := by
        simp only [Complex.star_def]; ring
    _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
        Complex.exp (-(Complex.I * ((kineticEnergy n L m s * Δt : ℝ) : ℂ))) *
        (Complex.exp (-(Complex.I * Real.pi * (((k'.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ))) *
         Complex.exp (2 * Real.pi * Complex.I * (((k'.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) *
           (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ))) := by
        rw [hsqrt, exp_mom_pos_diff hn hL s k k']
    _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
        Complex.exp (-(Complex.I * Real.pi * (((k'.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ))) *
        Complex.exp (-(Complex.I * (((momStep L ^ 2 / (2 * m) * Δt) *
          (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
          2 * Real.pi * Complex.I * (((k'.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) *
            (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
        rw [Complex.exp_add]
        have hE : kineticEnergy n L m s * Δt =
            momStep L ^ 2 / (2 * m) * Δt * (centeredIdx n s : ℝ) ^ 2 := by
          unfold kineticEnergy; ring
        rw [hE]
        ring

/-- **Appendix C propagator symmetry** (line 1768): `J(-ℓ; λ) = J(ℓ; λ)` for all `1 ≤ n`,
`ℓ : ℤ`, and `λ : ℝ`. -/
theorem kineticPropagator_neg {n : ℕ} (hn : 1 ≤ n) (ℓ : ℤ) (lam : ℝ) :
    kineticPropagator n (-ℓ) lam = kineticPropagator n ℓ lam := by
  unfold kineticPropagator
  have hpi : Complex.exp (-(Complex.I * Real.pi * ((-ℓ : ℤ) : ℂ))) =
      Complex.exp (-(Complex.I * Real.pi * (ℓ : ℂ))) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨ℓ, ?_⟩
    push_cast; ring
  rw [hpi]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod (2 ^ n))) _ _ fun s ↦ ?_
  simp only [Equiv.neg_apply]
  have hsq : (centeredIdx n (-s) : ℝ) ^ 2 = (centeredIdx n s : ℝ) ^ 2 := by
    have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hpowZ : (2 : ℤ) * (2 ^ (n - 1) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hpow
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hneg_val : (-s).val = 2 ^ n - s.val := by
        rw [ZMod.neg_val]; simp [hs0]
      have hle : s.val ≤ 2 ^ n := (ZMod.val_lt s).le
      have hEq : centeredIdx n (-s) = -centeredIdx n s := by
        unfold centeredIdx
        rw [hneg_val, Nat.cast_sub hle]
        linarith
      rw [hEq, Int.cast_neg, neg_sq]
  rw [hsq, Complex.exp_eq_exp_iff_exists_int]
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨0, ?_⟩
    simp
  · have hneg_val : (-s).val = 2 ^ n - s.val := by rw [ZMod.neg_val]; simp [hs0]
    have hle : s.val ≤ 2 ^ n := (ZMod.val_lt s).le
    have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n))
    refine ⟨-ℓ, ?_⟩
    rw [hneg_val, Nat.cast_sub hle]
    push_cast
    field_simp [hNne]
    ring

/-- **Appendix C propagator amplitude sum** (line 1770):
`∑_{ℓ = 0}^{2^n - 1} J(ℓ; λ) = 1` for all `1 ≤ n` and `λ : ℝ`. -/
theorem sum_kineticPropagator {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ∑ ℓ ∈ Finset.range (2 ^ n), kineticPropagator n (ℓ : ℤ) lam = 1 := by
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n))
  have hfact0 : ∀ ℓ : ℕ,
      kineticPropagator n (ℓ : ℤ) lam =
        ((2 ^ n : ℕ) : ℂ)⁻¹ *
          (Complex.exp (-(Complex.I * Real.pi * ((ℓ : ℤ) : ℂ))) *
            ∑ s : ZMod (2 ^ n),
              Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
                2 * Real.pi * Complex.I * ((ℓ : ℤ) : ℂ) * (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ))) :=
    fun ℓ ↦ mul_assoc _ _ _
  simp_rw [hfact0]
  rw [← Finset.mul_sum]
  have hpush :
      ∑ ℓ ∈ Finset.range (2 ^ n),
        Complex.exp (-(Complex.I * Real.pi * ((ℓ : ℤ) : ℂ))) *
          ∑ s : ZMod (2 ^ n),
            Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
              2 * Real.pi * Complex.I * ((ℓ : ℤ) : ℂ) * (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
      ∑ s : ZMod (2 ^ n), ∑ ℓ ∈ Finset.range (2 ^ n),
        Complex.exp (-(Complex.I * Real.pi * ((ℓ : ℤ) : ℂ))) *
          Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
            2 * Real.pi * Complex.I * ((ℓ : ℤ) : ℂ) * (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.mul_sum _ _ _
  rw [hpush]
  have hinner : ∀ s : ZMod (2 ^ n),
      ∑ ℓ ∈ Finset.range (2 ^ n),
        Complex.exp (-(Complex.I * Real.pi * ((ℓ : ℤ) : ℂ))) *
          Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
            2 * Real.pi * Complex.I * ((ℓ : ℤ) : ℂ) * (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
      if s = msbShift n then ((2 ^ n : ℕ) : ℂ) else 0 := by
    intro s
    have hshift_val : (msbShift n).val = 2 ^ (n - 1) := by
      unfold msbShift
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
      omega
    have hfact : ∀ ℓ : ℕ,
        Complex.exp (-(Complex.I * Real.pi * ((ℓ : ℤ) : ℂ))) *
          Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ)) +
            2 * Real.pi * Complex.I * ((ℓ : ℤ) : ℂ) * (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
        Complex.exp (-(Complex.I * ((lam * (centeredIdx n s : ℝ) ^ 2 : ℝ) : ℂ))) *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((centeredIdx n s : ℂ) / ((2 ^ n : ℕ) : ℂ)))) ^ ℓ := by
      intro ℓ
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hpowC : (2 : ℂ) * (2 : ℂ) ^ (n - 1) = (2 : ℂ) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      unfold centeredIdx
      push_cast
      field_simp [hNne]
      rw [← hpowC]
      ring
    simp_rw [hfact, ← Finset.mul_sum]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      ((centeredIdx n s : ℂ) / ((2 ^ n : ℕ) : ℂ)))
    by_cases hs : s = msbShift n
    · subst hs
      have hc0 : centeredIdx n (msbShift n) = 0 := by
        unfold centeredIdx; rw [hshift_val]; push_cast; ring
      have hζ1 : ζ = 1 := by simp [ζ, hc0]
      simp [hc0, hζ1]
    · simp only [hs, ite_false]
      have hc_ne : centeredIdx n s ≠ 0 := by
        intro hc0
        apply hs
        apply ZMod.val_injective
        rw [hshift_val]
        unfold centeredIdx at hc0
        have heqZ : (s.val : ℤ) = (2 ^ (n - 1) : ℤ) := by linarith
        exact_mod_cast heqZ
      have hc_lt : |centeredIdx n s| < (2 ^ n : ℤ) := by
        have hv : (s.val : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast ZMod.val_lt s
        have hpowZ : (2 : ℤ) * (2 ^ (n - 1) : ℤ) = (2 ^ n : ℤ) := by exact_mod_cast hpow
        have hposZ : (0 : ℤ) < (2 ^ (n - 1) : ℤ) := by positivity
        unfold centeredIdx
        rw [abs_lt]
        constructor <;> linarith
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq : ((centeredIdx n s : ℂ) / ((2 ^ n : ℕ) : ℂ)) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi_ne
          rw [hk]; ring
        have heqZ : centeredIdx n s = k * (2 ^ n : ℤ) := by
          have hC : (centeredIdx n s : ℂ) = (k : ℂ) * ((2 ^ n : ℕ) : ℂ) :=
            (div_eq_iff hNne).mp heq
          exact_mod_cast hC
        have hlt_abs : |(k : ℤ)| * (2 ^ n : ℤ) < (2 ^ n : ℤ) := by
          have h1 : |centeredIdx n s| = |k| * (2 ^ n : ℤ) := by
            rw [heqZ, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (2 ^ n : ℤ) by positivity)]
          linarith
        have hk0 : k = 0 := by
          by_contra hk_ne
          have hge1 : 1 ≤ |k| := Int.one_le_abs hk_ne
          have h2pos : (0 : ℤ) < 2 ^ n := by positivity
          nlinarith
        subst hk0
        rw [zero_mul] at heqZ
        exact hc_ne heqZ
      have hζ_pow : ζ ^ (2 ^ n) = 1 := by
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
        refine ⟨centeredIdx n s, ?_⟩
        field_simp [hNne]
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (msbShift n)]
  · simp
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Quantum probability conservation for the kinetic propagator:
`∑_{ℓ = 0}^{2^n - 1} ‖J(ℓ; λ)‖² = 1` for all `1 ≤ n` and `λ : ℝ`. -/
theorem sum_norm_sq_kineticPropagator {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ∑ ℓ ∈ Finset.range (2 ^ n), ‖kineticPropagator n (ℓ : ℤ) lam‖ ^ 2 = 1 := by
  let L : ℝ := 2 * Real.pi
  let m : ℝ := 1 / 2
  have hL : L ≠ 0 := by positivity
  have hlam : momStep L ^ 2 / (2 * m) * lam = lam := by
    unfold momStep L m
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  let U : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
    NormedSpace.exp (-(Complex.I • (lam • kineticOp n L m)))
  have hU_unit : U ∈ unitaryGroup (ZMod (2 ^ n)) ℂ :=
    exp_neg_I_smul_mem_unitaryGroup ((kineticOp_isHermitian n L m).smul (IsSelfAdjoint.all lam))
  have hcol : ∑ k' : ZMod (2 ^ n), ‖(U *ᵥ (ket (0 : ZMod (2 ^ n))).ofLp) k'‖ ^ 2 = 1 := by
    have hnorm : ‖unitaryEquiv ⟨U, hU_unit⟩ (ket (0 : ZMod (2 ^ n)))‖ = 1 := by
      rw [(unitaryEquiv ⟨U, hU_unit⟩).norm_map, norm_ket]
    have hsq : ‖unitaryEquiv ⟨U, hU_unit⟩ (ket (0 : ZMod (2 ^ n)))‖ ^ 2 = 1 := by
      rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [unitaryEquiv_apply] using hsq
  have hentry : ∀ k' : ZMod (2 ^ n),
      (U *ᵥ (ket (0 : ZMod (2 ^ n))).ofLp) k' = kineticPropagator n (k'.val : ℤ) lam := by
    intro k'
    have h := kineticEvolution_apply_ket hn hL m lam 0 k'
    simpa [U, hlam] using h
  simp_rw [hentry] at hcol
  rw [← hcol]
  refine Finset.sum_nbij (fun ℓ : ℕ ↦ (ℓ : ZMod (2 ^ n))) ?_ ?_ ?_ ?_
  · intro ℓ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_natCast, Nat.mod_eq_of_lt hb] at h1
    exact h1
  · intro x _
    refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)),
      ZMod.natCast_zmod_val x⟩
  · intro ℓ hℓ
    simp only [Finset.mem_range] at hℓ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hℓ]

/-- **Appendix C kinetic-energy matrix element** (lines 1778–1786):
`⟨k |_n T̂ | k'⟩_n = (e^{-iπ(k - k')} / N) ∑_s E_s exp(2πi(k - k')s / N)`. -/
theorem kineticOp_apply {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (m : ℝ)
    (k k' : ZMod (2 ^ n)) :
    kineticOp n L m k k' =
      (Complex.exp (-(Complex.I * Real.pi * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℂ))) /
        ((2 ^ n : ℕ) : ℂ)) *
      ∑ s : ZMod (2 ^ n),
        (kineticEnergy n L m s : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (k'.val : ℤ) : ℤ) : ℂ) *
            (s.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
  unfold kineticOp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hleft :
      ∑ x : ZMod (2 ^ n),
        (∑ s : ZMod (2 ^ n), cqft n k s *
          Matrix.diagonal (fun a ↦ (kineticEnergy n L m a : ℂ)) s x) *
        star (cqft n k' x) =
      ∑ s : ZMod (2 ^ n),
        cqft n k s * (kineticEnergy n L m s : ℂ) * star (cqft n k' s) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro s _ hsx; simp [hsx]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hleft, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [cqft_apply hn hL k s, cqft_apply hn hL k' s]
  have hmk : ∀ a : ZMod (2 ^ n), (momentumKet n L s).ofLp a =
      Complex.exp (Complex.I * ((gridMom n L s * gridPos n L a : ℝ) : ℂ)) /
        (Real.sqrt (2 ^ n : ℕ) : ℂ) := fun _ ↦ rfl
  rw [hmk k, hmk k', div_eq_mul_inv, div_eq_mul_inv, star_mul', Complex.star_def, map_inv₀,
    Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  calc _ = ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹ * (Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) *
        (kineticEnergy n L m s : ℂ) *
        (Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((gridMom n L s * gridPos n L k' : ℝ) : ℂ)))) := by
        simp only [Complex.star_def]; ring
    _ = _ := by
        rw [hsqrt, exp_mom_pos_diff hn hL s k' k, div_eq_mul_inv]
        ring

/-! ### Section 2.2.2: 3D interacting electrons and FQE resource scaling -/

/-- Number of 3D spatial grid points `N_grid = (2^{n_d})^3` (Section 2.2.2, line 745). -/
def fqeGridPoints (nd : ℕ) : ℕ :=
  (2 ^ nd) ^ 3

/-- Number of qubits `3 n_d n_el` encoding an `n_el`-electron 3D wave function (line 748). -/
def fqeQubitCount (nel nd : ℕ) : ℕ :=
  3 * nd * nel

/-- Classical state-space dimension `N_grid^{n_el}` (line 760). -/
def fqeClassicalDim (nel nd : ℕ) : ℕ :=
  (fqeGridPoints nd) ^ nel

/-- Exponential-vs-polynomial storage scaling identity: `N_grid^{n_el} = 2^{3 n_d n_el}`
(Section 2.2.2, lines 759–764). -/
theorem fqeClassicalDim_eq_two_pow_qubits (nel nd : ℕ) :
    fqeClassicalDim nel nd = 2 ^ fqeQubitCount nel nd := by
  unfold fqeClassicalDim fqeGridPoints fqeQubitCount
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

/-- Set of ordered distinct electron pairs `{(μ, μ') | μ' < μ}` for `n_el` electrons (line 774). -/
def electronPairs (nel : ℕ) : Finset (Fin nel × Fin nel) :=
  Finset.univ.filter fun p ↦ p.2 < p.1

/-- Number of interacting electron pairs equals `n_el * (n_el - 1) / 2`. -/
theorem card_electronPairs (nel : ℕ) :
    (electronPairs nel).card = nel.choose 2 := by
  have hbij : (electronPairs nel).card =
      ((Finset.univ : Finset (Fin nel)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin nel))) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [electronPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_gt h)⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [electronPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hmem : a₁ ∈ ({a₂, b₂} : Finset (Fin nel)) ∧ b₁ ∈ ({a₂, b₂} : Finset (Fin nel)) := by
        rw [← heq]; simp
      have hmem2 : a₂ ∈ ({a₁, b₁} : Finset (Fin nel)) ∧ b₂ ∈ ({a₁, b₁} : Finset (Fin nel)) := by
        rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
      rcases hmem.1 with rfl | rfl
      · rcases hmem.2 with rfl | rfl
        · exact absurd h₁ (lt_irrefl _)
        · rfl
      · rcases hmem2.1 with hEq | hEq
        · exact absurd (hEq ▸ h₂) (lt_irrefl _)
        · subst hEq; exact absurd (lt_trans h₁ h₂) (lt_irrefl _)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨(y, x), ?_, Finset.pair_comm y x⟩
        simp [electronPairs, hlt]
      · refine ⟨(x, y), ?_, rfl⟩
        simp [electronPairs, hgt]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- First-quantized pairwise interaction operator `V̂_int = ∑_{μ > μ'} v_int(r̂_μ, r̂_μ')`
acting diagonally on `n_el`-electron grid configurations `Fin nel → Grid` (lines 772–776). -/
def pairwiseIntOp {Grid : Type*} [DecidableEq Grid] {nel : ℕ} (v : Grid → Grid → ℝ) :
    Matrix (Fin nel → Grid) (Fin nel → Grid) ℂ :=
  Matrix.diagonal fun r ↦ ((∑ p ∈ electronPairs nel, v (r p.1) (r p.2) : ℝ) : ℂ)

/-- Single-pair interaction phase gate `U_int^{(μ, μ')}(Δt)` (lines 782–792). -/
def pairwiseIntPhaseGate {Grid : Type*} [DecidableEq Grid] {nel : ℕ} (v : Grid → Grid → ℝ)
    (p : Fin nel × Fin nel) (Δt : ℝ) :
    Matrix (Fin nel → Grid) (Fin nel → Grid) ℂ :=
  Matrix.diagonal fun r ↦ Complex.exp (-(Complex.I * ((v (r p.1) (r p.2) * Δt : ℝ) : ℂ)))

/-- Any two single-pair interaction phase gates commute (both are diagonal). -/
theorem commute_pairwiseIntPhaseGate {Grid : Type*} [Fintype Grid] [DecidableEq Grid] {nel : ℕ}
    (v : Grid → Grid → ℝ) (p q : Fin nel × Fin nel) (Δt : ℝ) :
    Commute (pairwiseIntPhaseGate v p Δt) (pairwiseIntPhaseGate v q Δt) := by
  rw [Commute, SemiconjBy, pairwiseIntPhaseGate, pairwiseIntPhaseGate,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext r; exact mul_comm _ _

/-- Exact factorization of the pairwise interaction evolution operator into commuting pair gates
(Section 2.2.2, lines 780–799):
`exp(-i V̂_int Δt) = ∏_{μ > μ'} U_int^{(μ, μ')}(Δt)`. -/
theorem exp_pairwiseIntOp_eq_prod {Grid : Type*} [Fintype Grid] [DecidableEq Grid] {nel : ℕ}
    (v : Grid → Grid → ℝ) (Δt : ℝ) :
    NormedSpace.exp (-(Complex.I • (Δt • pairwiseIntOp (nel := nel) v))) =
      (electronPairs nel).noncommProd (fun p ↦ pairwiseIntPhaseGate v p Δt)
        (fun p _ q _ _ ↦ commute_pairwiseIntPhaseGate v p q Δt) := by
  have harg : -(Complex.I • (Δt • pairwiseIntOp (nel := nel) v)) =
      Matrix.diagonal (fun r : Fin nel → Grid ↦
        ∑ p ∈ electronPairs nel, -(Complex.I * ((v (r p.1) (r p.2) * Δt : ℝ) : ℂ))) := by
    ext r r'
    by_cases hrr' : r = r'
    · subst hrr'
      simp only [Matrix.neg_apply, Matrix.smul_apply, pairwiseIntOp, Matrix.diagonal_apply_eq,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      push_cast; ring
    · simp [pairwiseIntOp, hrr']
  have hprod_diag : ∀ (s : Finset (Fin nel × Fin nel))
      (f : Fin nel × Fin nel → (Fin nel → Grid) → ℂ)
      (hcomm : (s : Set (Fin nel × Fin nel)).Pairwise
        (Function.onFun Commute fun p ↦ Matrix.diagonal (f p))),
      s.noncommProd (fun p ↦ Matrix.diagonal (f p)) hcomm =
        Matrix.diagonal (fun r ↦ ∏ p ∈ s, f p r) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty =>
      intro hcomm
      rw [Finset.noncommProd_empty]
      ext r r'
      by_cases h : r = r'
      · subst h; simp
      · simp [h]
    | cons a t hat ih =>
      intro hcomm
      have hcomm_t : (t : Set (Fin nel × Fin nel)).Pairwise
          (Function.onFun Commute fun p ↦ Matrix.diagonal (f p)) :=
        hcomm.mono fun x hx ↦ Finset.mem_cons.mpr (Or.inr hx)
      rw [Finset.noncommProd_cons, ih hcomm_t, Matrix.diagonal_mul_diagonal]
      congr 1; ext r; rw [Finset.prod_cons]
  rw [harg, Matrix.exp_diagonal]
  have hprod_eq := hprod_diag (electronPairs nel)
    (fun p r ↦ Complex.exp (-(Complex.I * ((v (r p.1) (r p.2) * Δt : ℝ) : ℂ))))
    (fun p _ q _ _ ↦ commute_pairwiseIntPhaseGate v p q Δt)
  change _ = (electronPairs nel).noncommProd (fun p ↦ Matrix.diagonal _) _
  rw [hprod_eq]
  ext r r'
  by_cases hrr' : r = r'
  · subst hrr'
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Complex.exp_sum, Complex.exp_eq_exp_ℂ]
    simp
  · simp [hrr']

/-- 1D PITE step gate-count asymptotic scaling (Section 2.2.1, lines 692–710):
if `cCQFT = O(n²)`, `cKin = O(n²)`, and `cPot = O(n^p)`, then the total step gate count
`2 (cCQFT n + α cKin n + α' cPot n)` is `O(max(n², n^p))` as `n → ∞`. -/
theorem pite1D_cost_isBigO (cCQFT cKin cPot : ℕ → ℝ) (α α' : ℝ) (p : ℕ)
    (h1 : cCQFT =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2))
    (h2 : cKin =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2))
    (h3 : cPot =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ p)) :
    (fun n : ℕ ↦ 2 * (cCQFT n + α * cKin n + α' * cPot n)) =O[atTop]
      (fun n : ℕ ↦ max ((n : ℝ) ^ 2) ((n : ℝ) ^ p)) := by
  have hm2 : (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ max ((n : ℝ) ^ 2) ((n : ℝ) ^ p)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (le_trans (sq_nonneg _) (le_max_left _ _))]
    exact le_max_left _ _
  have hmp : (fun n : ℕ ↦ (n : ℝ) ^ p) =O[atTop]
      (fun n : ℕ ↦ max ((n : ℝ) ^ 2) ((n : ℝ) ^ p)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (le_trans (sq_nonneg _) (le_max_left _ _))]
    exact le_max_right _ _
  have h1' := h1.trans hm2
  have h2' := (h2.const_mul_left α).trans hm2
  have h3' := (h3.const_mul_left α').trans hmp
  exact ((h1'.add h2').add h3').const_mul_left 2

/-- 3D FQE step gate-count dominance bound (Section 2.2.2, lines 798–837):
when `p' ≥ 2`, `n_el ≥ 1`, `n_d ≥ 1`, the pairwise interaction cost `n_el² n_d^{p'}` dominates
the one-electron kinetic/CQFT cost `n_el n_d²`. -/
theorem fqe3D_int_dominates_kin {nel nd p' : ℕ} (hnel : 1 ≤ nel) (hnd : 1 ≤ nd) (hp : 2 ≤ p') :
    nel * nd ^ 2 ≤ nel ^ 2 * nd ^ p' := by
  have h1 : nel ≤ nel ^ 2 := by nlinarith
  have h2 : nd ^ 2 ≤ nd ^ p' := Nat.pow_le_pow_right hnd hp
  exact Nat.mul_le_mul h1 h2

/-! ### Appendix D & E: Asymmetric double-well, parabolic potential, and discrete parity -/

/-- Asymmetric double-well potential `V(x)` from Appendix D (lines 1810–1838). -/
def doubleWellPotential (L d Δ V₀ x : ℝ) : ℝ :=
  if x ≤ (L - d) / 2 then
    (x - L / 2 + d / 2) ^ 2 / 2 + Δ
  else if x ≤ L / 2 then
    V₀ / 2 * (1 + Real.cos (2 * Real.pi / d * (x - L / 2))) + Δ
  else if x ≤ (L + d) / 2 then
    (V₀ + Δ) / 2 * (1 + Real.cos (2 * Real.pi / d * (x - L / 2)))
  else
    (x - L / 2 - d / 2) ^ 2 / 2

/-- Value at the higher (left) minimum `x = (L - d) / 2`: `V((L - d)/2) = Δ`. -/
theorem doubleWellPotential_left_min (L d Δ V₀ : ℝ) :
    doubleWellPotential L d Δ V₀ ((L - d) / 2) = Δ := by
  unfold doubleWellPotential
  simp only [le_refl, ite_true]
  ring

/-- Value at the barrier peak `x = L / 2`: `V(L/2) = V₀ + Δ` (for `d > 0`). -/
theorem doubleWellPotential_barrier {L d Δ V₀ : ℝ} (hd : 0 < d) :
    doubleWellPotential L d Δ V₀ (L / 2) = V₀ + Δ := by
  unfold doubleWellPotential
  have h1 : ¬ L / 2 ≤ (L - d) / 2 := by linarith
  simp only [h1, ite_false, le_refl, ite_true, sub_self, mul_zero, Real.cos_zero]
  ring

/-- Value at the global (right) minimum `x = (L + d) / 2`: `V((L + d)/2) = 0` (for `d > 0`). -/
theorem doubleWellPotential_right_min {L d Δ V₀ : ℝ} (hd : 0 < d) :
    doubleWellPotential L d Δ V₀ ((L + d) / 2) = 0 := by
  unfold doubleWellPotential
  have h1 : ¬ (L + d) / 2 ≤ (L - d) / 2 := by linarith
  have h2 : ¬ (L + d) / 2 ≤ L / 2 := by linarith
  simp only [h1, h2, ite_false, le_refl, ite_true]
  have harg : 2 * Real.pi / d * ((L + d) / 2 - L / 2) = Real.pi := by
    have hdne : d ≠ 0 := ne_of_gt hd
    field_simp [hdne]
    ring
  rw [harg, Real.cos_pi]
  ring

/-- `doubleWellPotential` is everywhere nonnegative for `Δ ≥ 0`, `V₀ ≥ 0`. -/
theorem doubleWellPotential_nonneg {L d Δ V₀ : ℝ} (hΔ : 0 ≤ Δ) (hV₀ : 0 ≤ V₀) (x : ℝ) :
    0 ≤ doubleWellPotential L d Δ V₀ x := by
  unfold doubleWellPotential
  have hcos : ∀ u : ℝ, 0 ≤ 1 + Real.cos u := fun u ↦ by linarith [Real.neg_one_le_cos u]
  split_ifs
  · positivity
  · have h1 := hcos (2 * Real.pi / d * (x - L / 2))
    nlinarith
  · have h1 := hcos (2 * Real.pi / d * (x - L / 2))
    nlinarith
  · positivity

/-- `doubleWellPotential` is continuous on `ℝ` for `d > 0`. -/
theorem doubleWellPotential_continuous {L d Δ V₀ : ℝ} (hd : 0 < d) :
    Continuous (doubleWellPotential L d Δ V₀) := by
  have hdne : d ≠ 0 := ne_of_gt hd
  let f₁ : ℝ → ℝ := fun x ↦ (x - L / 2 + d / 2) ^ 2 / 2 + Δ
  let f₂ : ℝ → ℝ := fun x ↦ V₀ / 2 * (1 + Real.cos (2 * Real.pi / d * (x - L / 2))) + Δ
  let f₃ : ℝ → ℝ := fun x ↦ (V₀ + Δ) / 2 * (1 + Real.cos (2 * Real.pi / d * (x - L / 2)))
  let f₄ : ℝ → ℝ := fun x ↦ (x - L / 2 - d / 2) ^ 2 / 2
  have hf1 : Continuous f₁ := by unfold f₁; fun_prop
  have hf2 : Continuous f₂ := by unfold f₂; fun_prop
  have hf3 : Continuous f₃ := by unfold f₃; fun_prop
  have hf4 : Continuous f₄ := by unfold f₄; fun_prop
  let g₃ : ℝ → ℝ := fun x ↦ if x ≤ (L + d) / 2 then f₃ x else f₄ x
  have hg3 : Continuous g₃ := by
    refine Continuous.if_le hf3 hf4 continuous_id continuous_const fun x hx ↦ ?_
    subst hx
    dsimp only [f₃, f₄]
    have harg : 2 * Real.pi / d * ((L + d) / 2 - L / 2) = Real.pi := by
      field_simp [hdne]; ring
    rw [harg, Real.cos_pi]; ring
  let g₂ : ℝ → ℝ := fun x ↦ if x ≤ L / 2 then f₂ x else g₃ x
  have hg2 : Continuous g₂ := by
    refine Continuous.if_le hf2 hg3 continuous_id continuous_const fun x hx ↦ ?_
    subst hx
    dsimp only [f₂, g₃, f₃]
    have hle : L / 2 ≤ (L + d) / 2 := by linarith
    simp only [hle, ite_true, sub_self, mul_zero, Real.cos_zero]
    ring
  have hg1 : Continuous (fun x ↦ if x ≤ (L - d) / 2 then f₁ x else g₂ x) := by
    refine Continuous.if_le hf1 hg2 continuous_id continuous_const fun x hx ↦ ?_
    subst hx
    dsimp only [f₁, g₂, f₂]
    have hle : (L - d) / 2 ≤ L / 2 := by linarith
    simp only [hle, ite_true]
    have harg : 2 * Real.pi / d * ((L - d) / 2 - L / 2) = -Real.pi := by
      field_simp [hdne]; ring
    rw [harg, Real.cos_neg, Real.cos_pi]
    ring
  exact hg1

/-- Parabolic (harmonic) potential `V(x) = m ω² (x - L / 2)² / 2` from Appendix E (line 1848). -/
def parabolicPotential (L m ω x : ℝ) : ℝ :=
  m * ω ^ 2 * (x - L / 2) ^ 2 / 2

/-- Discrete spatial reflection involution `P |k⟩_n = |-k mod N⟩_n` on `ZMod (2^n)`. -/
def discreteReflection (n : ℕ) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ :=
  Matrix.of fun j k ↦ if j = -k then 1 else 0

/-- `discreteReflection n` is an involution (`P * P = 1`). -/
theorem discreteReflection_mul_self (n : ℕ) :
    discreteReflection n * discreteReflection n = 1 := by
  ext j k
  simp only [discreteReflection, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-j)]
  · simp
  · intro x _ hxj
    have hne : j ≠ -x := by intro h; apply hxj; rw [h, neg_neg]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `discreteReflection n` is Hermitian (`Pᴴ = P`). -/
theorem discreteReflection_isHermitian (n : ℕ) : (discreteReflection n).IsHermitian := by
  ext j k
  simp only [discreteReflection, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : k = -j
  · subst h; simp
  · have h2 : j ≠ -k := by intro heq; apply h; rw [heq, neg_neg]
    simp [h, h2]

/-- Discrete reflection commutes with the 1D kinetic operator `T̂` (from `J(-ℓ) = J(ℓ)`). -/
theorem discreteReflection_commute_kineticOp {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (m : ℝ) :
    Commute (discreteReflection n) (kineticOp n L m) := by
  rw [Commute, SemiconjBy]
  ext j k
  have hlhs : (discreteReflection n * kineticOp n L m) j k = kineticOp n L m (-j) k := by
    simp only [discreteReflection, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (-j)]
    · simp
    · intro x _ hxj
      have hne : j ≠ -x := by intro h; apply hxj; rw [h, neg_neg]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (kineticOp n L m * discreteReflection n) j k = kineticOp n L m j (-k) := by
    simp only [discreteReflection, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (-k)]
    · simp
    · intro x _ hxk
      simp [hxk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs, kineticOp_apply hn hL m (-j) k, kineticOp_apply hn hL m j (-k)]
  have hdiff_mod :
      ∃ q : ℤ, (((-j).val : ℤ) - (k.val : ℤ)) =
        -(((j.val : ℤ) - ((-k).val : ℤ))) + q * (2 ^ n : ℤ) := by
    have h1 : (((((-j).val : ℤ) - (k.val : ℤ) + ((j.val : ℤ) - ((-k).val : ℤ))) : ℤ) :
        ZMod (2 ^ n)) = 0 := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨q, hq⟩ := h1
    push_cast at hq
    exact ⟨q, by linarith⟩
  obtain ⟨q, hq⟩ := hdiff_mod
  have hNne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos n))
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hpi :
      Complex.exp (-(Complex.I * Real.pi * ((((-j).val : ℤ) - (k.val : ℤ) : ℤ) : ℂ))) =
      Complex.exp (-(Complex.I * Real.pi * (((j.val : ℤ) - ((-k).val : ℤ) : ℤ) : ℂ))) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨((j.val : ℤ) - ((-k).val : ℤ)) - q * (2 ^ (n - 1) : ℤ), ?_⟩
    have hqC : ((((-j).val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) =
        -(((j.val : ℤ) - ((-k).val : ℤ) : ℤ) : ℂ) + (q : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
      exact_mod_cast hq
    have hpowC : (2 : ℂ) * (2 : ℂ) ^ (n - 1) = (2 : ℂ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hqC]
    push_cast
    rw [← hpowC]
    ring
  rw [hpi]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod (2 ^ n))) _ _ fun s ↦ ?_
  simp only [Equiv.neg_apply]
  have hE : kineticEnergy n L m (-s) = kineticEnergy n L m s := by
    have hpowZ : (2 : ℤ) * (2 ^ (n - 1) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hpow
    unfold kineticEnergy
    congr 2
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hneg_val : (-s).val = 2 ^ n - s.val := by rw [ZMod.neg_val]; simp [hs0]
      have hle : s.val ≤ 2 ^ n := (ZMod.val_lt s).le
      have hEq : centeredIdx n (-s) = -centeredIdx n s := by
        unfold centeredIdx; rw [hneg_val, Nat.cast_sub hle]; linarith
      rw [hEq, Int.cast_neg, neg_sq]
  rw [hE]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hqC : ((((-j).val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) =
      -(((j.val : ℤ) - ((-k).val : ℤ) : ℤ) : ℂ) + (q : ℂ) * ((2 ^ n : ℕ) : ℂ) := by
    exact_mod_cast hq
  by_cases hs0 : s = 0
  · subst hs0; refine ⟨0, by simp⟩
  · have hneg_val : (-s).val = 2 ^ n - s.val := by rw [ZMod.neg_val]; simp [hs0]
    have hle : s.val ≤ 2 ^ n := (ZMod.val_lt s).le
    refine ⟨q * (s.val : ℤ) - ((j.val : ℤ) - ((-k).val : ℤ)), ?_⟩
    rw [hqC, hneg_val, Nat.cast_sub hle]
    push_cast
    field_simp [hNne]
    ring

/-- Discrete reflection commutes with the discretized parabolic potential `V(x̂)` (Appendix E). -/
theorem discreteReflection_commute_parabolicPotentialOp (n : ℕ) (L m ω : ℝ) :
    Commute (discreteReflection n) (potentialOp n L (parabolicPotential L m ω)) := by
  have hsym : ∀ k : ZMod (2 ^ n),
      parabolicPotential L m ω (gridPos n L (-k)) =
      parabolicPotential L m ω (gridPos n L k) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hneg_val : (-k).val = 2 ^ n - k.val := by rw [ZMod.neg_val]; simp [hk0]
      have hle : k.val ≤ 2 ^ n := (ZMod.val_lt k).le
      have hNne : (2 ^ n : ℝ) ≠ 0 := by positivity
      unfold parabolicPotential gridPos gridStep
      rw [hneg_val, Nat.cast_sub hle]
      push_cast
      have hsub : ((2 ^ n : ℝ) - (k.val : ℝ)) * (L / (2 ^ n : ℝ)) - L / 2 =
          -((k.val : ℝ) * (L / (2 ^ n : ℝ)) - L / 2) := by
        field_simp [hNne]
        ring
      rw [hsub, neg_sq]
  rw [Commute, SemiconjBy]
  ext j k
  simp only [discreteReflection, potentialOp, Matrix.mul_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (-j), Finset.sum_eq_single j]
  · by_cases hjk : -j = k
    · subst hjk; simp [hsym j]
    · have h2 : j ≠ -k := by intro h; apply hjk; rw [h, neg_neg]
      simp [hjk, h2]
  · intro x _ hxj; simp [Ne.symm hxj]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hxj
    have hne : j ≠ -x := by intro h; apply hxj; rw [h, neg_neg]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Appendix E odd-parity invariance theorem** (line 1900):
For the 1D discretized harmonic oscillator `H = T̂ + V(x̂)`, any odd-parity state `P |ψ⟩ = -|ψ⟩`
remains in the odd-parity subspace under BOTH exact imaginary-time evolution `M = m₀ exp(-H Δτ)`
AND the first-order Suzuki–Trotter real-time evolution `exp(-i T̂ Δt) exp(-i V(x̂) Δt)`. -/
theorem parabolic_preserves_oddParity {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : L ≠ 0) (m ω m₀ Δτ Δt : ℝ)
    {ψ : ZMod (2 ^ n) → ℂ} (hodd : discreteReflection n *ᵥ ψ = -ψ) :
    (let H := kineticOp n L m + potentialOp n L (parabolicPotential L m ω)
    let Ust :=
      NormedSpace.exp (-(Complex.I • (Δt • kineticOp n L m))) *
      NormedSpace.exp (-(Complex.I • (Δt • potentialOp n L (parabolicPotential L m ω))))
    discreteReflection n *ᵥ (iteOp H m₀ Δτ *ᵥ ψ) = -(iteOp H m₀ Δτ *ᵥ ψ) ∧
    discreteReflection n *ᵥ (Ust *ᵥ ψ) = -(Ust *ᵥ ψ)) := by
  intro H Ust
  have hP_T : Commute (discreteReflection n) (kineticOp n L m) :=
    discreteReflection_commute_kineticOp hn hL m
  have hP_V : Commute (discreteReflection n) (potentialOp n L (parabolicPotential L m ω)) :=
    discreteReflection_commute_parabolicPotentialOp n L m ω
  have hP_H : Commute (discreteReflection n) H := hP_T.add_right hP_V
  have hodd' : discreteReflection n *ᵥ ψ = (-1 : ℂ) • ψ := by simpa using hodd
  constructor
  · have h := iteOp_preserves_eigenspace hP_H m₀ Δτ hodd'
    simpa using h
  · have hP_eT : Commute (discreteReflection n)
        (NormedSpace.exp (-(Complex.I • (Δt • kineticOp n L m)))) :=
      (((hP_T.smul_right Δt).smul_right Complex.I).neg_right).exp_right
    have hP_eV : Commute (discreteReflection n)
        (NormedSpace.exp (-(Complex.I • (Δt • potentialOp n L (parabolicPotential L m ω))))) :=
      (((hP_V.smul_right Δt).smul_right Complex.I).neg_right).exp_right
    have hP_prod : Commute (discreteReflection n) Ust := hP_eT.mul_right hP_eV
    rw [Matrix.mulVec_mulVec, hP_prod.eq, ← Matrix.mulVec_mulVec, hodd, Matrix.mulVec_neg]

end Papers.arxiv_2111_12471

end
