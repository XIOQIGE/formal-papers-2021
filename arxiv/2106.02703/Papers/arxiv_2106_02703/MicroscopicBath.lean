module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2106_02703.QuantumSearch
public import Papers.arxiv_2106_02703.RelaxationScaling

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Microscopic System-Bath Derivation and Glauber Bath Correlator

Formalizes Appendix A (`app:s1`) and Appendix A.1 (`app:s11`) of A. E. Allahverdyan and
D. Petrosyan, *Dissipative search of an unstructured database*, arXiv:2106.02703:

* Exact reduced system-population transition matrix `Q_{kl}(t)` (Eqs. `bora`, `me`, `mesh`),
  column-stochasticity without the rotating-wave approximation, and exact diagonal population
  evolution.
* Bath Heisenberg correlation function `K(t₁, t₂) = tr_B[B(t₁) B(t₂) ρ_B]`: stationarity under
  `[H_B, ρ_B] = 0`, conjugation symmetry `K*(t) = K(-t)`, finite-bath thermal eigenexpansion,
  KMS periodicity `K(z - i β) = K(-z)`, and discrete spectral detailed balance (Eqs. `grr`, `aa2`).
* Second-order Dyson kernel `q_{kl}(t)` (Eqs. `gret`–`greta`) and its exact time derivative
  `q̇_{kl}(t)` (Eq. `k2`), together with the Markov-limit combination into the full Fourier
  correlator `κ_{kl}` and master-equation generator (Eqs. `master`–`master3`).
* Exact evaluation of the regularized Glauber bath correlator integral (Appendix A.1, Eq. `ga2`)
  via analytic continuation from `TauCeti.integral_rpow_div_add`, plus a finite-regulator witness
  showing that the `π T` factor on `ζ` cannot be omitted before taking `ζ → 0⁺`, and the
  logarithmic bandwidth validity equivalence `a ζ ln N < 1 ↔ N < exp(1 / (a ζ))` (Eq. `tarzan`).
* Joint concrete ground non-vacuity witness on a non-degenerate database (`N = 4`).

## Main definitions

* `systemBathTransitionMatrix`: exact transition matrix `Q_{kl}(t)` (Eq. `mesh`).
* `bathHeisenberg`, `bathCorr`: bath Heisenberg evolution and two-time correlation function.
* `bathCorrThermal`, `bathSpectralWeight`: finite thermal-bath complex correlator and spectral
  weight `κ_{kl}` (Eq. `grr`).
* `sysInteractionOp`, `bathRatePlus`, `bathRateMinus`, `dysonSecondOrder`: interaction-picture
  system operator and second-order perturbation expansion (Eqs. `gre`–`k2`).

## Main results

* `systemBathTransitionMatrix_mem_colStochastic`, `systemBath_diagonal_evolution`: Eqs. `me`–`mesh`.
* `bathCorr_stationary`, `bathCorr_conj_neg`, `bathCorr_thermal_eq`, `bathCorr_thermal_kms`,
  `bathSpectralWeight_nonneg`, `bathSpectralWeight_detailed_balance`: bath symmetries and
  Eqs. `grr`–`aa2`.
* `hasDerivAt_dysonSecondOrder`, `dysonSecondOrder_deriv_col_sum_zero`, `markov_rate_combination`:
  exact second-order derivative (Eq. `k2`) and Markov limit (Eqs. `master`–`master3`).
* `glauber_bath_correlator_integral`: exact Eq. `ga2` integral for `T > 0`, `0 < ζ < 1 / T`.
* `not_ga2_unscaled_regulator`: formalization-note witness for the missing `π T` factor on finite
  `ζ` in Eq. `ga2` (`main.tex:548`).
* `bandwidth_validity_iff`: Eq. `tarzan` bandwidth bound.
* `joint_nonvacuity_witness`: simultaneous ground witness across the paper's main theorems.
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix ComplexOrder Kronecker
open MeasureTheory Filter Topology

section SystemBathExact

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Exact reduced population transition matrix `Q_{kl}(t)` obtained from a joint system-bath
unitary `U` and initial bath density matrix `ρ_B` (Appendix A, Eq. `mesh`):
`Q_{kl} = ⟨ε_k | tr_B [ U (|ε_l⟩⟨ε_l| ⊗ ρ_B) U† ] | ε_k⟩`. -/
noncomputable def systemBathTransitionMatrix (U : Matrix (ι × κ) (ι × κ) ℂ)
    (ρ_B : Matrix κ κ ℂ) : Matrix ι ι ℝ :=
  fun k l ↦
    ((Cslib.Quantum.partialTraceRight
      (U * (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) * Uᴴ))
      k k).re

/-- Entrywise formula for `systemBathTransitionMatrix`. -/
theorem systemBathTransitionMatrix_apply (U : Matrix (ι × κ) (ι × κ) ℂ)
    (ρ_B : Matrix κ κ ℂ) (k l : ι) :
    systemBathTransitionMatrix U ρ_B k l =
      ((Cslib.Quantum.partialTraceRight
        (U * (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) * Uᴴ))
        k k).re := by
  rfl

private lemma isDensityMatrix_pureState_single (l : ι) :
    Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ) : ι → ℂ))) := by
  refine Cslib.Quantum.isDensityMatrix_pureState ?_
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : ι, ‖(WithLp.toLp 2 (Pi.single l (1 : ℂ) : ι → ℂ)).ofLp i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hsum, Real.sqrt_one]

/-- Every entry of `Q_{kl}(t)` is nonnegative for unitary `U` and density matrix `ρ_B`
(Appendix A, Eq. `mesh`). -/
theorem systemBathTransitionMatrix_nonneg [DecidableEq κ] {U : Matrix (ι × κ) (ι × κ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × κ) ℂ) {ρ_B : Matrix κ κ ℂ}
    (hρB : Cslib.Quantum.IsDensityMatrix ρ_B) (k l : ι) :
    0 ≤ systemBathTransitionMatrix U ρ_B k l := by
  have hρS := isDensityMatrix_pureState_single l
  have hprod : Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) :=
    ⟨hρS.posSemidef.kronecker hρB.posSemidef, by
      rw [Matrix.trace_kronecker, hρS.trace_eq_one, hρB.trace_eq_one, mul_one]⟩
  have hred := (hprod.conj_unitary hU).partialTraceRight
  have hdiag : (0 : ℂ) ≤ (Cslib.Quantum.partialTraceRight
      (U * (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) * Uᴴ)) k k :=
    hred.posSemidef.diag_nonneg
  exact (Complex.le_def.mp hdiag).1

/-- Each column of `Q_{kl}(t)` sums to `1` for unitary `U` and density matrix `ρ_B`
(Appendix A, Eq. `mesh`). -/
theorem systemBathTransitionMatrix_col_sum [DecidableEq κ] {U : Matrix (ι × κ) (ι × κ) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × κ) ℂ) {ρ_B : Matrix κ κ ℂ}
    (hρB : Cslib.Quantum.IsDensityMatrix ρ_B) (l : ι) :
    ∑ k : ι, systemBathTransitionMatrix U ρ_B k l = 1 := by
  have hρS := isDensityMatrix_pureState_single l
  have hprod : Cslib.Quantum.IsDensityMatrix
      (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) :=
    ⟨hρS.posSemidef.kronecker hρB.posSemidef, by
      rw [Matrix.trace_kronecker, hρS.trace_eq_one, hρB.trace_eq_one, mul_one]⟩
  have hred := (hprod.conj_unitary hU).partialTraceRight
  calc ∑ k : ι, systemBathTransitionMatrix U ρ_B k l
      = (∑ k : ι, (Cslib.Quantum.partialTraceRight
          (U * (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) *
            Uᴴ)) k k).re := by
        rw [Complex.re_sum]; rfl
    _ = ((Cslib.Quantum.partialTraceRight
          (U * (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) *
            Uᴴ)).trace).re := rfl
    _ = (1 : ℂ).re := by rw [hred.trace_eq_one]
    _ = 1 := Complex.one_re

/-- The exact reduced transition matrix `Q(t)` is column-stochastic (Appendix A, Eq. `mesh`). -/
theorem systemBathTransitionMatrix_mem_colStochastic [DecidableEq κ]
    {U : Matrix (ι × κ) (ι × κ) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι × κ) ℂ)
    {ρ_B : Matrix κ κ ℂ} (hρB : Cslib.Quantum.IsDensityMatrix ρ_B) :
    systemBathTransitionMatrix U ρ_B ∈ Matrix.colStochastic ℝ ι := by
  refine ⟨fun k l ↦ systemBathTransitionMatrix_nonneg hU hρB k l, ?_⟩
  ext l
  simpa [Matrix.vecMul, dotProduct] using systemBathTransitionMatrix_col_sum hU hρB l

/-- Exact diagonal population evolution (Appendix A, Eq. `me`): starting from a diagonal initial
system density matrix `ρ_S = diag(p)` (commutative with `H_S`, Eq. `bora`), the time-evolved
diagonal populations satisfy `p_k(t) = ∑_l Q_{kl}(t) p_l(0)` without invoking the rotating-wave
approximation. -/
theorem systemBath_diagonal_evolution (U : Matrix (ι × κ) (ι × κ) ℂ) (ρ_B : Matrix κ κ ℂ)
    (p : ι → ℝ) (k : ι) :
    ((Cslib.Quantum.partialTraceRight
      (U * (Matrix.diagonal (fun l ↦ (p l : ℂ)) ⊗ₖ ρ_B) * Uᴴ)) k k).re =
      ∑ l : ι, systemBathTransitionMatrix U ρ_B k l * p l := by
  have hdiag : Matrix.diagonal (fun l ↦ (p l : ℂ)) =
      ∑ l : ι, (p l : ℂ) • Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Cslib.Quantum.pureState_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro l _ hli
      simp [Pi.single_eq_of_ne (Ne.symm hli)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hkron : Matrix.diagonal (fun l ↦ (p l : ℂ)) ⊗ₖ ρ_B =
      ∑ l : ι, (p l : ℂ) •
        (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) := by
    rw [hdiag]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply]
  have hconj : U * (Matrix.diagonal (fun l ↦ (p l : ℂ)) ⊗ₖ ρ_B) * Uᴴ =
      ∑ l : ι, (p l : ℂ) •
        (U * (Cslib.Quantum.pureState (WithLp.toLp 2 (Pi.single l (1 : ℂ))) ⊗ₖ ρ_B) * Uᴴ) := by
    rw [hkron, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Cslib.Quantum.partialTraceRight_sum]
  simp only [Cslib.Quantum.partialTraceRight_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [systemBathTransitionMatrix_apply, mul_comm]

end SystemBathExact

section BathCorrelatorAndKMS

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
private lemma smul_diagonal_complex [DecidableEq κ] (c : ℂ) (d : κ → ℂ) :
    c • Matrix.diagonal d = Matrix.diagonal fun i ↦ c * d i := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Bath operator `B(t) = e^{i t H_B} B e^{-i t H_B}` in the Heisenberg picture. -/
noncomputable def bathHeisenberg [DecidableEq κ] (H_B B : Matrix κ κ ℂ) (t : ℝ) : Matrix κ κ ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H_B) * B *
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_B)

/-- Two-time bath correlation function `K(t₁, t₂) = tr_B[B(t₁) B(t₂) ρ_B]` (Appendix A,
line 478). -/
noncomputable def bathCorr [DecidableEq κ] (H_B B ρ_B : Matrix κ κ ℂ) (t₁ t₂ : ℝ) : ℂ :=
  (bathHeisenberg H_B B t₁ * bathHeisenberg H_B B t₂ * ρ_B).trace

private lemma exp_smul_add [DecidableEq κ] (H : Matrix κ κ ℂ) (a b : ℂ) :
    NormedSpace.exp (a • H) * NormedSpace.exp (b • H) = NormedSpace.exp ((a + b) • H) := by
  have hcomm : Commute (a • H) (b • H) := (Commute.refl H).smul_left a |>.smul_right b
  open scoped Matrix.Norms.Operator in
  have h := NormedSpace.exp_add_of_commute hcomm
  rw [← add_smul] at h
  exact h.symm

private lemma exp_smul_commute_of_commute [DecidableEq κ] {H ρ : Matrix κ κ ℂ} (h : Commute H ρ)
    (c : ℂ) : Commute (NormedSpace.exp (c • H)) ρ := by
  open scoped Matrix.Norms.Operator in
  exact (h.smul_left c).exp_left

/-- Stationarity of the bath correlation function (Appendix A, Eq. `bora` & line 478): whenever
`[H_B, ρ_B] = 0`, `K(t₁, t₂) = K(t₁ - t₂, 0)`. -/
theorem bathCorr_stationary [DecidableEq κ] {H_B B ρ_B : Matrix κ κ ℂ} (hcomm : Commute H_B ρ_B)
    (t₁ t₂ : ℝ) : bathCorr H_B B ρ_B t₁ t₂ = bathCorr H_B B ρ_B (t₁ - t₂) 0 := by
  unfold bathCorr bathHeisenberg
  set e1p := NormedSpace.exp ((Complex.I * (t₁ : ℂ)) • H_B)
  set e1m := NormedSpace.exp ((-Complex.I * (t₁ : ℂ)) • H_B)
  set e2p := NormedSpace.exp ((Complex.I * (t₂ : ℂ)) • H_B)
  set e2m := NormedSpace.exp ((-Complex.I * (t₂ : ℂ)) • H_B)
  have hc2m : e2m * ρ_B = ρ_B * e2m :=
    exp_smul_commute_of_commute hcomm (-Complex.I * (t₂ : ℂ))
  have hmul1 : e2m * e1p = NormedSpace.exp ((Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) • H_B) := by
    rw [exp_smul_add]; congr 2; push_cast; ring
  have hmul2 : e1m * e2p = NormedSpace.exp ((-Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) • H_B) := by
    rw [exp_smul_add]; congr 2; push_cast; ring
  have he0 : NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) • H_B) = 1 ∧
      NormedSpace.exp ((-Complex.I * ((0 : ℝ) : ℂ)) • H_B) = 1 := by
    simp [NormedSpace.exp_zero]
  rw [he0.1, he0.2, Matrix.one_mul, Matrix.mul_one]
  calc (e1p * B * e1m * (e2p * B * e2m) * ρ_B).trace
      = (e1p * B * (e1m * e2p) * B * (e2m * ρ_B)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (e1p * B * (e1m * e2p) * B * ρ_B * e2m).trace := by
        rw [hc2m]; simp only [Matrix.mul_assoc]
    _ = (e2m * (e1p * B * (e1m * e2p) * B * ρ_B)).trace :=
        Matrix.trace_mul_comm _ e2m
    _ = ((e2m * e1p) * B * (e1m * e2p) * B * ρ_B).trace := by
        simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp ((Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) • H_B) * B *
          NormedSpace.exp ((-Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) • H_B) * B * ρ_B).trace := by
        rw [hmul1, hmul2]

/-- Conjugation symmetry `K*(t) = K(-t)` of the bath correlation function for Hermitian `H_B`, `B`,
`ρ_B` with `[H_B, ρ_B] = 0` (Appendix A, line 478). -/
theorem bathCorr_conj_neg [DecidableEq κ] {H_B B ρ_B : Matrix κ κ ℂ} (hH : H_B.IsHermitian)
    (hB : B.IsHermitian) (hρ : ρ_B.IsHermitian) (hcomm : Commute H_B ρ_B) (t : ℝ) :
    star (bathCorr H_B B ρ_B t 0) = bathCorr H_B B ρ_B (-t) 0 := by
  have hBtH : (bathHeisenberg H_B B t)ᴴ = bathHeisenberg H_B B t := by
    unfold bathHeisenberg
    have h1 := (exp_neg_I_smul_mem_unitaryGroup hH t).2
    have h2 : (NormedSpace.exp ((Complex.I * (t : ℂ)) • H_B))ᴴ =
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_B) := by
      rw [← h1, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, h2, hB.eq, Matrix.mul_assoc]
  have hB0 : bathHeisenberg H_B B 0 = B := by
    unfold bathHeisenberg; simp [NormedSpace.exp_zero]
  have hstat := bathCorr_stationary (B := B) hcomm 0 t
  rw [zero_sub] at hstat
  rw [← hstat]
  unfold bathCorr
  rw [← Matrix.trace_conjTranspose, hB0, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hρ.eq, hB.eq, hBtH, Matrix.mul_assoc, ← Matrix.mul_assoc B]
  exact Matrix.trace_mul_comm ρ_B (B * bathHeisenberg H_B B t)

/-- Complex-time bath correlator `K_β(z)` for a finite thermal bath `H_B = diag(E_B)` at inverse
temperature `β` (Appendix A, Eqs. `grr`–`aa2`). -/
noncomputable def bathCorrThermal (E_B : κ → ℝ) (B : Matrix κ κ ℂ) (β : ℝ) (z : ℂ) : ℂ :=
  (gibbsPartition E_B β : ℂ)⁻¹ *
    ∑ i : κ, ∑ j : κ,
      Complex.exp (-(β : ℂ) * (E_B i : ℂ)) * (B i j * B j i) *
        Complex.exp (Complex.I * z * ((E_B i : ℂ) - (E_B j : ℂ)))

/-- For real times `t`, `bathCorr` of a diagonal thermal bath `H_B = diag(E_B)` with
`ρ_B = gibbsDensity E_B β` equals `bathCorrThermal E_B B β t`. -/
theorem bathCorr_thermal_eq [DecidableEq κ] (E_B : κ → ℝ) (B : Matrix κ κ ℂ) (β t : ℝ) :
    bathCorr (Matrix.diagonal fun i ↦ (E_B i : ℂ)) B (gibbsDensity E_B β) t 0 =
      bathCorrThermal E_B B β (t : ℂ) := by
  unfold bathCorr bathHeisenberg bathCorrThermal
  have h0 : NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) •
        Matrix.diagonal fun i ↦ (E_B i : ℂ)) = 1 ∧
      NormedSpace.exp ((-Complex.I * ((0 : ℝ) : ℂ)) •
        Matrix.diagonal fun i ↦ (E_B i : ℂ)) = 1 := by
    simp [NormedSpace.exp_zero]
  rw [h0.1, h0.2, Matrix.one_mul, Matrix.mul_one]
  set dp : κ → ℂ := fun i ↦ Complex.exp (Complex.I * (t : ℂ) * (E_B i : ℂ))
  set dm : κ → ℂ := fun i ↦ Complex.exp (-Complex.I * (t : ℂ) * (E_B i : ℂ))
  have hexp_pos : NormedSpace.exp ((Complex.I * (t : ℂ)) •
        Matrix.diagonal fun i ↦ (E_B i : ℂ)) = Matrix.diagonal dp := by
    rw [smul_diagonal_complex]
    open scoped Matrix.Norms.Operator in
    rw [Matrix.exp_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ, dp]
  have hexp_neg : NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        Matrix.diagonal fun i ↦ (E_B i : ℂ)) = Matrix.diagonal dm := by
    rw [smul_diagonal_complex]
    open scoped Matrix.Norms.Operator in
    rw [Matrix.exp_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ, dm]
  rw [hexp_pos, hexp_neg, gibbsDensity_eq_diagonal, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (Matrix.diagonal dp * B * Matrix.diagonal dm * B *
      Matrix.diagonal (fun k ↦ (gibbsProb E_B β k : ℂ))) i i =
      (∑ j : κ, dp i * B i j * dm j * B j i) * (gibbsProb E_B β i : ℂ) := by
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Matrix.diag_apply, hentry, gibbsProb_eq_inv_mul_exp, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hphase : dp i * dm j = Complex.exp (Complex.I * (t : ℂ) * ((E_B i : ℂ) - (E_B j : ℂ))) := by
    dsimp only [dp, dm]
    rw [← Complex.exp_add]; congr 1; ring
  have hboltz : Complex.exp (-((β : ℂ) * (E_B i : ℂ))) =
      Complex.exp (-(β : ℂ) * (E_B i : ℂ)) := by
    congr 1; ring
  rw [hboltz]
  calc dp i * B i j * dm j * B j i *
        ((gibbsPartition E_B β : ℂ)⁻¹ * Complex.exp (-(β : ℂ) * (E_B i : ℂ)))
      = (gibbsPartition E_B β : ℂ)⁻¹ *
          (Complex.exp (-(β : ℂ) * (E_B i : ℂ)) * (B i j * B j i) * (dp i * dm j)) := by ring
    _ = (gibbsPartition E_B β : ℂ)⁻¹ *
          (Complex.exp (-(β : ℂ) * (E_B i : ℂ)) * (B i j * B j i) *
            Complex.exp (Complex.I * (t : ℂ) * ((E_B i : ℂ) - (E_B j : ℂ)))) := by rw [hphase]

/-- Kubo–Martin–Schwinger (KMS) analytic periodicity of the finite thermal bath correlator
(Appendix A, line 532): `K_β(z - i β) = K_β(-z)`. -/
theorem bathCorr_thermal_kms (E_B : κ → ℝ) (B : Matrix κ κ ℂ) (β : ℝ) (z : ℂ) :
    bathCorrThermal E_B B β (z - Complex.I * (β : ℂ)) = bathCorrThermal E_B B β (-z) := by
  unfold bathCorrThermal
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : Complex.exp (-(β : ℂ) * (E_B i : ℂ)) *
      Complex.exp (Complex.I * (z - Complex.I * (β : ℂ)) * ((E_B i : ℂ) - (E_B j : ℂ))) =
      Complex.exp (-(β : ℂ) * (E_B j : ℂ)) *
        Complex.exp (Complex.I * -z * ((E_B j : ℂ) - (E_B i : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  calc Complex.exp (-(β : ℂ) * (E_B i : ℂ)) * (B i j * B j i) *
        Complex.exp (Complex.I * (z - Complex.I * (β : ℂ)) * ((E_B i : ℂ) - (E_B j : ℂ)))
      = (B i j * B j i) * (Complex.exp (-(β : ℂ) * (E_B i : ℂ)) *
          Complex.exp (Complex.I * (z - Complex.I * (β : ℂ)) * ((E_B i : ℂ) - (E_B j : ℂ)))) := by
        ring
    _ = (B i j * B j i) * (Complex.exp (-(β : ℂ) * (E_B j : ℂ)) *
          Complex.exp (Complex.I * -z * ((E_B j : ℂ) - (E_B i : ℂ)))) := by rw [hexp]
    _ = Complex.exp (-(β : ℂ) * (E_B j : ℂ)) * (B j i * B i j) *
          Complex.exp (Complex.I * -z * ((E_B j : ℂ) - (E_B i : ℂ))) := by ring

/-- Discrete bath spectral weight at transition frequency `ω` (Appendix A, Eq. `grr`):
`κ(ω) = Z⁻¹ ∑_{i, j : E_i - E_j = ω} e^{-β E_i} ‖B_{ij}‖²`. -/
noncomputable def bathSpectralWeight (E_B : κ → ℝ) (B : Matrix κ κ ℂ) (β ω : ℝ) : ℝ :=
  (gibbsPartition E_B β)⁻¹ *
    ∑ i : κ, ∑ j : κ,
      if E_B i - E_B j = ω then Real.exp (-(β * E_B i)) * ‖B i j‖ ^ 2 else 0

private lemma single_mul_apply [DecidableEq κ] (i : κ) (M : Matrix κ κ ℂ) (a b : κ) :
    (Matrix.single i i (1 : ℂ) * M) a b = if a = i then M i b else 0 := by
  rw [Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [Ne.symm hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp only [ha, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm ha]

private lemma mul_single_apply [DecidableEq κ] (M : Matrix κ κ ℂ) (i : κ) (a b : κ) :
    (M * Matrix.single i i (1 : ℂ)) a b = if b = i then M a i else 0 := by
  rw [Matrix.mul_apply]
  by_cases hb : b = i
  · subst hb
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · simp only [hb, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hb]

/-- Trace-projector identification for Eq. `grr`: for Hermitian `B` and rank-1 eigenprojectors
`P_i = |i⟩⟨i|`, `tr_B(P_i B P_j B P_i) = ‖B_{ij}‖²`. -/
theorem trace_proj_mul_bath_eq_norm_sq [DecidableEq κ] {B : Matrix κ κ ℂ} (hB : B.IsHermitian)
    (i j : κ) :
    ((Matrix.single i i (1 : ℂ) * B * Matrix.single j j (1 : ℂ) * B *
        Matrix.single i i (1 : ℂ)).trace) = ((‖B i j‖ ^ 2 : ℝ) : ℂ) := by
  have hji : B j i = star (B i j) := by
    have := congr_fun (congr_fun hB.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, mul_single_apply]
    simp only [↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mul_single_apply, single_mul_apply]
      simp only [↓reduceIte]
      rw [hji, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    · intro k _ hkj
      rw [mul_single_apply]
      simp [hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro m _ hmi
    rw [Matrix.diag_apply, mul_single_apply]
    simp [hmi]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Nonnegativity of the discrete bath spectral weight `κ(ω) ≥ 0` (Appendix A, Eq. `grr`). -/
theorem bathSpectralWeight_nonneg (E_B : κ → ℝ) (B : Matrix κ κ ℂ) (β ω : ℝ) :
    0 ≤ bathSpectralWeight E_B B β ω := by
  unfold bathSpectralWeight
  refine mul_nonneg (inv_nonneg.mpr ?_) ?_
  · rw [gibbsPartition_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · positivity
    · exact le_rfl

/-- Microscopic detailed balance for the bath spectral weight (Appendix A, Eq. `aa2`):
for Hermitian `B`, `κ(ε_k - ε_l) = κ(ε_l - ε_k) * exp(β (ε_l - ε_k))`. -/
theorem bathSpectralWeight_detailed_balance (E_B : κ → ℝ) {B : Matrix κ κ ℂ} (hB : B.IsHermitian)
    (β ε_k ε_l : ℝ) :
    bathSpectralWeight E_B B β (ε_k - ε_l) =
      bathSpectralWeight E_B B β (ε_l - ε_k) * Real.exp (β * (ε_l - ε_k)) := by
  unfold bathSpectralWeight
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : ‖B i j‖ = ‖B j i‖ := by
    have hji : B j i = star (B i j) := by
      have := congr_fun (congr_fun hB.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hji, norm_star]
  by_cases hcond : E_B i - E_B j = ε_k - ε_l
  · have hcond' : E_B j - E_B i = ε_l - ε_k := by linarith
    simp only [hcond, hcond', ↓reduceIte, hnorm]
    rw [mul_right_comm, ← Real.exp_add]
    congr 2
    linear_combination -β * hcond
  · have hcond' : E_B j - E_B i ≠ ε_l - ε_k := fun h ↦ hcond (by linarith)
    simp [hcond, hcond']

end BathCorrelatorAndKMS

section SecondOrderPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Interaction-picture system operator `S(-t) = e^{-i t H_S} S e^{i t H_S}` for diagonal
`H_S = diag(ε)` (Appendix A, Eq. `k7` & Eqs. `gre`–`greta`). -/
noncomputable def sysInteractionOp (ε : ι → ℝ) (S : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • Matrix.diagonal fun k ↦ (ε k : ℂ)) * S *
    NormedSpace.exp ((Complex.I * (t : ℂ)) • Matrix.diagonal fun k ↦ (ε k : ℂ))

/-- Matrix element formula `⟨ε_k | S(-t) | ε_l⟩ = S_{kl} e^{-i t (ε_k - ε_l)}`. -/
theorem sysInteractionOp_apply (ε : ι → ℝ) (S : Matrix ι ι ℂ) (t : ℝ) (k l : ι) :
    sysInteractionOp ε S t k l =
      S k l * Complex.exp (-Complex.I * (t : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) := by
  unfold sysInteractionOp
  set dm : ι → ℂ := fun j ↦ Complex.exp (-Complex.I * (t : ℂ) * (ε j : ℂ))
  set dp : ι → ℂ := fun j ↦ Complex.exp (Complex.I * (t : ℂ) * (ε j : ℂ))
  have hexp_neg : NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        Matrix.diagonal fun j ↦ (ε j : ℂ)) = Matrix.diagonal dm := by
    rw [smul_diagonal_complex]
    open scoped Matrix.Norms.Operator in
    rw [Matrix.exp_diagonal]
    ext a b
    simp [Matrix.diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ, dm]
  have hexp_pos : NormedSpace.exp ((Complex.I * (t : ℂ)) •
        Matrix.diagonal fun j ↦ (ε j : ℂ)) = Matrix.diagonal dp := by
    rw [smul_diagonal_complex]
    open scoped Matrix.Norms.Operator in
    rw [Matrix.exp_diagonal]
    ext a b
    simp [Matrix.diagonal_apply, Pi.exp_def, Complex.exp_eq_exp_ℂ, dp]
  rw [hexp_neg, hexp_pos, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hphase : dm k * dp l = Complex.exp (-Complex.I * (t : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) := by
    dsimp only [dm, dp]
    rw [← Complex.exp_add]; congr 1; ring
  calc dm k * S k l * dp l = S k l * (dm k * dp l) := by ring
    _ = S k l * Complex.exp (-Complex.I * (t : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) := by rw [hphase]

/-- Finite-time positive-lag transition integral
`κ_{kl}^{(+)}(t) = ∫_0^t e^{i u (ε_k - ε_l)} K(u) du` (Appendix A, Eq. `k2`). -/
noncomputable def bathRatePlus (ε : ι → ℝ) (K : ℝ → ℂ) (k l : ι) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * (u : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) * K u

/-- Finite-time negative-lag transition integral
`κ_{kl}^{(-)}(t) = ∫_0^t e^{i u (ε_k - ε_l)} K(-u) du` (Appendix A, Eq. `k2`). -/
noncomputable def bathRateMinus (ε : ι → ℝ) (K : ℝ → ℂ) (k l : ι) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, Complex.exp (Complex.I * (u : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) * K (-u)

/-- Second-order Dyson kernel `q_{kl}(t)` (Appendix A, Eqs. `gre`–`greta`):
`q_{kl}(t) = -g² δ_{kl} ∫_0^t dt₁ ∫_0^{t₁} dt₂ [ (S(-t₂) S(-t₁))_{kk} K(t₁ - t₂) +
  (S(-t₁) S(-t₂))_{kk} K(t₂ - t₁) ] + g² ∫_0^t dt₁ ∫_0^t dt₂ S(-t₁)_{kl} S(-t₂)_{lk} K(t₁ - t₂)`.
-/
noncomputable def dysonSecondOrder (ε : ι → ℝ) (S : Matrix ι ι ℂ) (K : ℝ → ℂ) (g : ℝ)
    (t : ℝ) : Matrix ι ι ℂ :=
  fun k l ↦
    -(if k = l then (g : ℂ) ^ 2 else 0) *
      (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t₁,
        ((sysInteractionOp ε S t₂ * sysInteractionOp ε S t₁) k k * K (t₁ - t₂) +
          (sysInteractionOp ε S t₁ * sysInteractionOp ε S t₂) k k * K (t₂ - t₁))) +
    (g : ℂ) ^ 2 *
      (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..t,
        sysInteractionOp ε S t₁ k l * sysInteractionOp ε S t₂ l k * K (t₁ - t₂))

private lemma intervalIntegral_finset_sum {α : Type*} (s : Finset α)
    (f : α → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have h1 : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have h2 : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
      have hsub : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih h1 hj hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s' hm ih' =>
        simp_rw [Finset.sum_insert hm]
        exact (hsub m (Finset.mem_insert_self m s')).add
          (ih' fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add h1 h2,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_complex {α : Type*} (s : Finset α)
    (f : α → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : ℝ ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_double_diff_integral {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..s, f (t₁ - t₂))
      ((∫ u in (0 : ℝ)..t, f u) + (∫ u in (0 : ℝ)..t, f (-u))) t := by
  let P : ℝ → ℂ := fun u ↦ ∫ r in (0 : ℝ)..u, f r
  have hP_cont : Continuous P :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0
  have hrew : ∀ s : ℝ, (∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..s, f (t₁ - t₂)) =
      ∫ r in (0 : ℝ)..s, (P r - P (-r)) := by
    intro s
    have hinner : ∀ t₁ : ℝ, (∫ t₂ in (0 : ℝ)..s, f (t₁ - t₂)) = P t₁ - P (t₁ - s) := by
      intro t₁
      rw [intervalIntegral.integral_comp_sub_left (f := f) t₁, sub_zero]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 (t₁ - s))
        (hf.intervalIntegrable (μ := volume) (t₁ - s) t₁)
      dsimp only [P]
      exact eq_sub_of_add_eq' hadd
    simp_rw [hinner]
    have hPsub : Continuous fun t₁ : ℝ ↦ P (t₁ - s) := by fun_prop
    have hPneg : Continuous fun r : ℝ ↦ P (-r) := by fun_prop
    rw [intervalIntegral.integral_sub (hP_cont.intervalIntegrable 0 s)
      (hPsub.intervalIntegrable 0 s)]
    have hsub : (∫ t₁ in (0 : ℝ)..s, P (t₁ - s)) = ∫ r in (0 : ℝ)..s, P (-r) := by
      have h1 := intervalIntegral.integral_comp_sub_left (f := fun r ↦ P (-r)) s (a := 0) (b := s)
      simp only [sub_self, sub_zero, neg_sub] at h1
      exact h1
    rw [hsub, ← intervalIntegral.integral_sub (hP_cont.intervalIntegrable 0 s)
      (hPneg.intervalIntegrable 0 s)]
  have hfun : (fun s : ℝ ↦ ∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..s, f (t₁ - t₂)) =
      fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, (P r - P (-r)) :=
    funext hrew
  rw [hfun]
  have hcont : Continuous (fun r : ℝ ↦ P r - P (-r)) :=
    hP_cont.sub (hP_cont.comp continuous_neg)
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hval : P t - P (-t) = (∫ u in (0 : ℝ)..t, f u) + ∫ u in (0 : ℝ)..t, f (-u) := by
    dsimp only [P]
    have hneg : -(∫ r in (0 : ℝ)..(-t), f r) = ∫ u in (0 : ℝ)..t, f (-u) := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := t)
      rw [neg_zero, intervalIntegral.integral_symm 0 (-t)] at h
      exact h.symm
    rw [sub_eq_add_neg, hneg]
  rwa [hval] at hderiv

/-- Exact time derivative of the second-order Dyson kernel (Appendix A, Eq. `k2`):
`q̇_{kl}(t) = -δ_{kl} g² ∑_m (S_{km} S_{mk} κ_{km}^{(+)}(t) + S_{km} S_{mk} κ_{mk}^{(-)}(t))`
`  + g² (S_{kl} S_{lk} κ_{kl}^{(-)}(t) + S_{kl} S_{lk} κ_{lk}^{(+)}(t))`. -/
theorem hasDerivAt_dysonSecondOrder (ε : ι → ℝ) (S : Matrix ι ι ℂ) {K : ℝ → ℂ}
    (hK : Continuous K) (g t : ℝ) (k l : ι) :
    HasDerivAt (fun s ↦ dysonSecondOrder ε S K g s k l)
      (-(if k = l then (g : ℂ) ^ 2 else 0) *
          (∑ m : ι, (S k m * S m k * bathRatePlus ε K k m t +
            S k m * S m k * bathRateMinus ε K m k t)) +
        (g : ℂ) ^ 2 *
          (S k l * S l k * bathRateMinus ε K k l t +
            S k l * S l k * bathRatePlus ε K l k t)) t := by
  have hdiag_inner : ∀ t₁ : ℝ,
      (∫ t₂ in (0 : ℝ)..t₁,
        ((sysInteractionOp ε S t₂ * sysInteractionOp ε S t₁) k k * K (t₁ - t₂) +
          (sysInteractionOp ε S t₁ * sysInteractionOp ε S t₂) k k * K (t₂ - t₁))) =
      ∑ m : ι, (S k m * S m k * bathRatePlus ε K k m t₁ +
        S k m * S m k * bathRateMinus ε K m k t₁) := by
    intro t₁
    have hpt : ∀ t₂ : ℝ,
        (sysInteractionOp ε S t₂ * sysInteractionOp ε S t₁) k k * K (t₁ - t₂) +
          (sysInteractionOp ε S t₁ * sysInteractionOp ε S t₂) k k * K (t₂ - t₁) =
        ∑ m : ι, (S k m * S m k *
            (Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
              K (t₁ - t₂)) +
          S k m * S m k *
            (Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) *
              K (-(t₁ - t₂)))) := by
      intro t₂
      simp only [Matrix.mul_apply, sysInteractionOp_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hp1 : Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
          Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) =
          Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hp2 : Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
          Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) =
          Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hneg : t₂ - t₁ = -(t₁ - t₂) := by ring
      rw [hneg]
      calc S k m * Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
            (S m k * Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε m : ℂ) - (ε k : ℂ)))) *
            K (t₁ - t₂) +
          S k m * Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
            (S m k * Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε m : ℂ) - (ε k : ℂ)))) *
            K (-(t₁ - t₂))
          = S k m * S m k *
              ((Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
                Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε m : ℂ) - (ε k : ℂ)))) * K (t₁ - t₂)) +
            S k m * S m k *
              ((Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
                Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε m : ℂ) - (ε k : ℂ)))) *
                K (-(t₁ - t₂))) := by ring
        _ = _ := by rw [hp1, hp2]
    simp_rw [hpt]
    have hcont_term : ∀ m : ι, Continuous fun t₂ : ℝ ↦
        S k m * S m k *
          (Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) * K (t₁ - t₂)) +
        S k m * S m k *
          (Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) *
            K (-(t₁ - t₂))) := fun m ↦ by fun_prop
    rw [intervalIntegral_finset_sum Finset.univ _ 0 t₁ fun m _ ↦
      (hcont_term m).intervalIntegrable 0 t₁]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc1 : Continuous fun t₂ : ℝ ↦ S k m * S m k *
        (Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) *
          K (t₁ - t₂)) := by fun_prop
    have hc2 : Continuous fun t₂ : ℝ ↦ S k m * S m k *
        (Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) *
          K (-(t₁ - t₂))) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 t₁) (hc2.intervalIntegrable 0 t₁),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hs1 := intervalIntegral.integral_comp_sub_left
      (f := fun u ↦ Complex.exp (Complex.I * (u : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) * K u)
      t₁ (a := 0) (b := t₁)
    have hs2 := intervalIntegral.integral_comp_sub_left
      (f := fun u ↦ Complex.exp (Complex.I * (u : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) * K (-u))
      t₁ (a := 0) (b := t₁)
    simp only [sub_self, sub_zero] at hs1 hs2
    rw [hs1, hs2]; rfl
  have hdiag_cont : Continuous fun t₁ : ℝ ↦
      ∑ m : ι, (S k m * S m k * bathRatePlus ε K k m t₁ +
        S k m * S m k * bathRateMinus ε K m k t₁) := by
    refine continuous_finset_sum_complex Finset.univ _ fun m _ ↦ ?_
    have hc1 : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * (u : ℂ) * ((ε k : ℂ) - (ε m : ℂ))) * K u := by fun_prop
    have hc2 : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * (u : ℂ) * ((ε m : ℂ) - (ε k : ℂ))) * K (-u) := by fun_prop
    exact (continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hc1.intervalIntegrable a b) 0)).add
      (continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hc2.intervalIntegrable a b) 0))
  have hderiv1 : HasDerivAt
      (fun s : ℝ ↦ -(if k = l then (g : ℂ) ^ 2 else 0) *
        ∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..t₁,
          ((sysInteractionOp ε S t₂ * sysInteractionOp ε S t₁) k k * K (t₁ - t₂) +
            (sysInteractionOp ε S t₁ * sysInteractionOp ε S t₂) k k * K (t₂ - t₁)))
      (-(if k = l then (g : ℂ) ^ 2 else 0) *
        ∑ m : ι, (S k m * S m k * bathRatePlus ε K k m t +
          S k m * S m k * bathRateMinus ε K m k t)) t := by
    simp_rw [hdiag_inner]
    exact (intervalIntegral.integral_hasDerivAt_right
      (hdiag_cont.intervalIntegrable 0 t) (hdiag_cont.stronglyMeasurableAtFilter _ _)
      hdiag_cont.continuousAt).const_mul _
  let f : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (u : ℂ) * ((ε l : ℂ) - (ε k : ℂ))) * K u
  have hf_cont : Continuous f := by fun_prop
  have hoff_eq : ∀ s : ℝ,
      (∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..s,
        sysInteractionOp ε S t₁ k l * sysInteractionOp ε S t₂ l k * K (t₁ - t₂)) =
      S k l * S l k * ∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..s, f (t₁ - t₂) := by
    intro s
    have hpt : ∀ t₁ t₂ : ℝ,
        sysInteractionOp ε S t₁ k l * sysInteractionOp ε S t₂ l k * K (t₁ - t₂) =
        S k l * S l k * f (t₁ - t₂) := by
      intro t₁ t₂
      rw [sysInteractionOp_apply, sysInteractionOp_apply]
      dsimp only [f]
      have hph : Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) *
          Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε l : ℂ) - (ε k : ℂ))) =
          Complex.exp (Complex.I * ((t₁ - t₂ : ℝ) : ℂ) * ((ε l : ℂ) - (ε k : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc S k l * Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) *
            (S l k * Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε l : ℂ) - (ε k : ℂ)))) *
            K (t₁ - t₂)
          = S k l * S l k *
              ((Complex.exp (-Complex.I * (t₁ : ℂ) * ((ε k : ℂ) - (ε l : ℂ))) *
                Complex.exp (-Complex.I * (t₂ : ℂ) * ((ε l : ℂ) - (ε k : ℂ)))) *
                K (t₁ - t₂)) := by ring
        _ = _ := by rw [hph]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hderiv2 : HasDerivAt
      (fun s : ℝ ↦ (g : ℂ) ^ 2 *
        ∫ t₁ in (0 : ℝ)..s, ∫ t₂ in (0 : ℝ)..s,
          sysInteractionOp ε S t₁ k l * sysInteractionOp ε S t₂ l k * K (t₁ - t₂))
      ((g : ℂ) ^ 2 *
        (S k l * S l k * bathRateMinus ε K k l t +
          S k l * S l k * bathRatePlus ε K l k t)) t := by
    simp_rw [hoff_eq]
    have hd := ((hasDerivAt_double_diff_integral hf_cont t).const_mul (S k l * S l k)).const_mul
      ((g : ℂ) ^ 2)
    convert hd using 1
    have hneg : (∫ u in (0 : ℝ)..t, f (-u)) = bathRateMinus ε K k l t := by
      unfold bathRateMinus
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [f]
      congr 2; push_cast; ring
    have hpos : (∫ u in (0 : ℝ)..t, f u) = bathRatePlus ε K l k t := rfl
    rw [hneg, hpos]
    ring
  exact hderiv1.fun_add hderiv2

/-- Column-sum conservation of the second-order Dyson kernel derivative `∑_k q̇_{kl}(t) = 0`
(preserving probability normalization at second order, Appendix A, Eq. `k2`). -/
theorem dysonSecondOrder_deriv_col_sum_zero (ε : ι → ℝ) (S : Matrix ι ι ℂ) (K : ℝ → ℂ)
    (g t : ℝ) (l : ι) :
    ∑ k : ι,
      (-(if k = l then (g : ℂ) ^ 2 else 0) *
          (∑ m : ι, (S k m * S m k * bathRatePlus ε K k m t +
            S k m * S m k * bathRateMinus ε K m k t)) +
        (g : ℂ) ^ 2 *
          (S k l * S l k * bathRateMinus ε K k l t +
            S k l * S l k * bathRatePlus ε K l k t)) = 0 := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ k : ι, -(if k = l then (g : ℂ) ^ 2 else 0) *
      (∑ m : ι, (S k m * S m k * bathRatePlus ε K k m t +
        S k m * S m k * bathRateMinus ε K m k t)) =
      -(g : ℂ) ^ 2 * ∑ m : ι, (S l m * S m l * bathRatePlus ε K l m t +
        S l m * S m l * bathRateMinus ε K m l t) := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl; simp [hkl]
    · intro h; exact absurd (Finset.mem_univ l) h
  have h2 : ∑ k : ι, (g : ℂ) ^ 2 *
      (S k l * S l k * bathRateMinus ε K k l t +
        S k l * S l k * bathRatePlus ε K l k t) =
      (g : ℂ) ^ 2 * ∑ m : ι, (S l m * S m l * bathRatePlus ε K l m t +
        S l m * S m l * bathRateMinus ε K m l t) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2]
  ring

/-- Markov-limit rate combination (Appendix A, Eqs. `k3`, `master`–`master3`): for an integrable
bath correlator `K : ℝ → ℂ`, the half-line Markov integrals combine into the full-line Fourier
integral `κ_{kl} = ∫_{-∞}^∞ K(u) e^{-i u (ε_k - ε_l)} du`. -/
theorem markov_rate_combination {K : ℝ → ℂ} (hK : Integrable K) (ε_k ε_l : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ))) * K (-u)) +
      (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (u : ℂ) * ((ε_l : ℂ) - (ε_k : ℂ))) * K u) =
      ∫ u : ℝ, K u * Complex.exp (-Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ))) := by
  let g : ℝ → ℂ := fun u ↦ K u * Complex.exp (-Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ)))
  have hg_int : Integrable g := by
    refine hK.norm.mono' (hK.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun u ↦ ?_)
    have hnorm : ‖Complex.exp (-Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ)))‖ = 1 := by
      have heq : -Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ)) =
          ((-(u * (ε_k - ε_l)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    dsimp only [g]
    rw [norm_mul, hnorm, mul_one]
  have hneg : (∫ u in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ))) * K (-u)) =
      ∫ u in Set.Iic (0 : ℝ), g u := by
    have hrew : (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * ((ε_k : ℂ) - (ε_l : ℂ))) *
        K (-u)) = fun u : ℝ ↦ g (-u) := by
      ext u; dsimp only [g]; rw [mul_comm]; congr 2; push_cast; ring
    rw [hrew, integral_comp_neg_Ioi, neg_zero]
  have hpos : (∫ u in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (u : ℂ) * ((ε_l : ℂ) - (ε_k : ℂ))) * K u) =
      ∫ u in Set.Ioi (0 : ℝ), g u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [g]; rw [mul_comm]; congr 2; ring
  rw [hneg, hpos, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]

end SecondOrderPerturbation

section GlauberCorrelatorAndBandwidth

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ Real.exp (-c * |u|)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * |u|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun ?_ measurableSet_Ioi
    intro u hu
    dsimp only
    rw [abs_of_pos hu]
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * |u|)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := c) hc 0).congr_fun ?_ measurableSet_Iic
    intro u hu
    dsimp only
    rw [abs_of_nonpos hu]
    congr 1; ring
  have hunion : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * |u|)) (Set.Iic 0 ∪ Set.Ioi 0) :=
    integrableOn_union.mpr ⟨h2, h1⟩
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

private lemma integrable_abs_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ |u| * Real.exp (-c * |u|)) := by
  have hdom : Integrable (fun u : ℝ ↦ (2 / c) * Real.exp (-(c / 2) * |u|)) :=
    (integrable_exp_neg_mul_abs (by linarith : 0 < c / 2)).const_mul (2 / c)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg u) (Real.exp_pos _).le)]
  have hexp : (c / 2) * |u| ≤ Real.exp ((c / 2) * |u|) := by
    linarith [Real.add_one_le_exp ((c / 2) * |u|)]
  calc |u| * Real.exp (-c * |u|)
      = (2 / c) * ((c / 2) * |u|) * Real.exp (-c * |u|) := by field_simp [hc.ne']
    _ ≤ (2 / c) * Real.exp ((c / 2) * |u|) * Real.exp (-c * |u|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 / c) * Real.exp (-(c / 2) * |u|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma continuous_glauber_integrand (z : ℂ) :
    Continuous fun u : ℝ ↦ Complex.exp (-z * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ)) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun u ↦ ?_
  have hpos : (0 : ℝ) < 1 + Real.exp (-u) := by positivity
  have hcast : (1 + (Real.exp (-u) : ℂ)) = ((1 + Real.exp (-u) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma glauber_strip_integrand_bound {w : ℂ} {ε : ℝ} (hlo : ε ≤ w.re) (hhi : w.re ≤ 1 - ε)
    (u : ℝ) :
    ‖Complex.exp (-w * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))‖ ≤ Real.exp (-ε * |u|) := by
  have hden : (1 + (Real.exp (-u) : ℂ)) = ((1 + Real.exp (-u) : ℝ) : ℂ) := by push_cast; rfl
  have hden_pos : 0 < 1 + Real.exp (-u) := by positivity
  rw [norm_div, hden, Complex.norm_of_nonneg hden_pos.le, Complex.norm_exp]
  have hre : (-w * (u : ℂ)).re = -w.re * u := by simp
  rw [hre]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, div_le_iff₀ hden_pos]
    have h1 : Real.exp (-w.re * u) ≤ Real.exp (-ε * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : 1 ≤ 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    nlinarith [Real.exp_pos (-ε * u)]
  · push Not at hu
    rw [abs_of_neg hu, div_le_iff₀ hden_pos]
    have h1 : Real.exp (-u) ≤ 1 + Real.exp (-u) := by linarith
    have h2 : Real.exp (-w.re * u) ≤ Real.exp (-ε * -u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-ε * -u)]

private lemma glauber_strip_integral_real {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ u : ℝ, Complex.exp (-(s : ℂ) * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s : ℂ)) := by
  have hbeta := TauCeti.integral_rpow_div_add s 1 hs0 hs1 zero_lt_one
  rw [Real.one_rpow, one_mul] at hbeta
  have hexp_sub := MeasureTheory.integral_comp_exp (fun y : ℝ ↦ y ^ (s - 1) / (y + 1))
  have hsimp_exp : (fun x : ℝ ↦ Real.exp x • ((Real.exp x) ^ (s - 1) / (Real.exp x + 1))) =
      fun x : ℝ ↦ Real.exp (s * x) / (Real.exp x + 1) := by
    ext x
    rw [smul_eq_mul, mul_div_assoc', Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp,
      ← Real.exp_add]
    congr 2; ring
  rw [hsimp_exp] at hexp_sub
  have hneg := MeasureTheory.Measure.integral_comp_mul_left
    (fun x : ℝ ↦ Real.exp (s * x) / (Real.exp x + 1)) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
  have hreal : (∫ u : ℝ, Real.exp (-(s * u)) / (1 + Real.exp (-u))) =
      Real.pi / Real.sin (Real.pi * s) := by
    calc (∫ u : ℝ, Real.exp (-(s * u)) / (1 + Real.exp (-u)))
        = ∫ u : ℝ, Real.exp (s * -u) / (Real.exp (-u) + 1) := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          rw [mul_neg, add_comm]
      _ = ∫ x : ℝ, Real.exp (s * x) / (Real.exp x + 1) := hneg
      _ = ∫ y in Set.Ioi (0 : ℝ), y ^ (s - 1) / (y + 1) := hexp_sub
      _ = Real.pi / Real.sin (Real.pi * s) := hbeta
  have hlhs : (fun u : ℝ ↦ Complex.exp (-(s : ℂ) * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))) =
      fun u : ℝ ↦ ((Real.exp (-(s * u)) / (1 + Real.exp (-u)) : ℝ) : ℂ) := by
    ext u
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast; ring
  rw [hlhs]
  have hlift : (∫ u : ℝ, ((Real.exp (-(s * u)) / (1 + Real.exp (-u)) : ℝ) : ℂ)) =
      ((∫ u : ℝ, Real.exp (-(s * u)) / (1 + Real.exp (-u)) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun u : ℝ ↦ Real.exp (-(s * u)) / (1 + Real.exp (-u)))
  rw [hlift, hreal, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul]

private lemma glauber_strip_integral {w : ℂ} (hw0 : 0 < w.re) (hw1 : w.re < 1) :
    (∫ u : ℝ, Complex.exp (-w * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
  let F : ℂ → ℂ := fun z ↦ ∫ u : ℝ, Complex.exp (-z * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))
  let G : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have h1 : 0 < a ∨ 0 < b := by
      by_contra h; push Not at h; linarith
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases h1 with ha' | hb' <;> nlinarith [hx.1, hy.1]
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases h1 with ha' | hb' <;> nlinarith [hx.2, hy.2]
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    let ε : ℝ := min (z₀.re / 2) ((1 - z₀.re) / 2)
    have hε : 0 < ε := lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2])
    have hball_re : ∀ z ∈ Metric.ball z₀ ε, ε ≤ z.re ∧ z.re ≤ 1 - ε := by
      intro z hz
      have hdist : |z.re - z₀.re| < ε := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
          _ = dist z z₀ := (dist_eq_norm z z₀).symm
          _ < ε := Metric.mem_ball.mp hz
      have hε1 : ε ≤ z₀.re / 2 := min_le_left _ _
      have hε2 : ε ≤ (1 - z₀.re) / 2 := min_le_right _ _
      rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
      exact ⟨by linarith, by linarith⟩
    have hF_int : Integrable (fun u : ℝ ↦
        Complex.exp (-z₀ * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))) := by
      refine (integrable_exp_neg_mul_abs hε).mono'
        (continuous_glauber_integrand z₀).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      have h0 := hball_re z₀ (Metric.mem_ball_self hε)
      exact glauber_strip_integrand_bound h0.1 h0.2 u
    have hF'_meas : AEStronglyMeasurable (fun u : ℝ ↦
        (-(u : ℂ)) * (Complex.exp (-z₀ * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ)))) volume :=
      ((Complex.continuous_ofReal.neg).mul (continuous_glauber_integrand z₀)).aestronglyMeasurable
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z u ↦ Complex.exp (-z * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ)))
      (F' := fun z u ↦ (-(u : ℂ)) * (Complex.exp (-z * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))))
      (bound := fun u : ℝ ↦ |u| * Real.exp (-ε * |u|))
      (Metric.ball_mem_nhds z₀ hε)
      (Eventually.of_forall fun z ↦ (continuous_glauber_integrand z).aestronglyMeasurable)
      hF_int
      hF'_meas
      (ae_of_all _ fun u z hz ↦ by
        have hre := hball_re z hz
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (glauber_strip_integrand_bound hre.1 hre.2 u)
          (abs_nonneg u))
      (integrable_abs_mul_exp_neg_mul_abs hε)
      (ae_of_all _ fun u z _ ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ -w * (u : ℂ)) (-(u : ℂ)) z := by
          simpa using ((hasDerivAt_id z).neg).mul_const (u : ℂ)
        have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (u : ℂ)))
            (Complex.exp (-z * (u : ℂ)) * -(u : ℂ)) z := h1.cexp
        have h3 := h2.div_const (1 + (Real.exp (-u) : ℂ))
        convert h3 using 1; ring)
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro hzero
      rcases Complex.sin_eq_zero_iff.mp hzero with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hz_eq : z = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        simpa [mul_comm] using hk
      have hre : z.re = (k : ℝ) := by rw [hz_eq]; simp
      have hk0 : (0 : ℝ) < (k : ℝ) := hre ▸ hz.1
      have hk1 : (k : ℝ) < 1 := hre ▸ hz.2
      have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
      have hk1' : k < (1 : ℤ) := by exact_mod_cast hk1
      omega
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) z := by fun_prop
    exact ((differentiableAt_const (Real.pi : ℂ)).div h1 hsin_ne).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hz0 : ((1 / 2 : ℝ) : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    rcases hs with ⟨δ, hδ, hsub⟩
    let t : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
    have hmin_pos : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    have ht0 : 0 < t := by dsimp only [t]; linarith
    have ht1 : t < 1 := by
      have : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      dsimp only [t]; linarith
    have hmem_ball : (t : ℂ) ∈ Metric.ball ((1 / 2 : ℝ) : ℂ) δ := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : t - 1 / 2 = min (δ / 2) (1 / 4) := by dsimp only [t]; ring
      rw [this, abs_of_pos hmin_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hne : (t : ℂ) ∈ ({((1 / 2 : ℝ) : ℂ)}ᶜ : Set ℂ) := by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have hre := congr_arg Complex.re heq
      simp only [Complex.ofReal_re] at hre
      dsimp only [t] at hre
      linarith
    exact ⟨(t : ℂ), hsub ⟨hmem_ball, hne⟩, glauber_strip_integral_real ht0 ht1⟩
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conv.isPreconnected hz0 hfreq
    ⟨hw0, hw1⟩

/-- **Exact Glauber Bath Correlator Integral (Appendix A.1, Eq. `ga2`)**:
for any temperature `T > 0`, regulator `0 < ζ < 1 / T`, and real time `t : ℝ`,
`∫ (dω / 2π) e^{-i ω (t - i ζ)} / (1 + e^{-ω / T}) = T / (2 i sinh(π T (t - i ζ)))`. -/
theorem glauber_bath_correlator_integral {T ζ : ℝ} (hT : 0 < T) (hζ0 : 0 < ζ)
    (hζ1 : ζ < T⁻¹) (t : ℝ) :
    (∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹) *
        (Complex.exp (-Complex.I * (ω : ℂ) * ((t : ℂ) - Complex.I * (ζ : ℂ))) /
          (1 + (Real.exp (-(ω / T)) : ℂ)))) =
      (T : ℂ) /
        (2 * Complex.I * Complex.sinh ((Real.pi * T : ℂ) * ((t : ℂ) - Complex.I * (ζ : ℂ)))) := by
  let w : ℂ := (T : ℂ) * ((ζ : ℂ) + Complex.I * (t : ℂ))
  have hw0 : 0 < w.re := by
    have : w.re = T * ζ := by simp [w]
    rw [this]; positivity
  have hw1 : w.re < 1 := by
    have : w.re = T * ζ := by simp [w]
    rw [this]
    calc T * ζ < T * T⁻¹ := mul_lt_mul_of_pos_left hζ1 hT
      _ = 1 := mul_inv_cancel₀ hT.ne'
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (-w * (u : ℂ)) / (1 + (Real.exp (-u) : ℂ))) T⁻¹
  have habs : |(T⁻¹)⁻¹| = T := by rw [inv_inv, abs_of_pos hT]
  rw [habs, Complex.real_smul] at hcomp
  have hrew : (fun ω : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * ((t : ℂ) - Complex.I * (ζ : ℂ))) /
        (1 + (Real.exp (-(ω / T)) : ℂ))) =
      fun ω : ℝ ↦ Complex.exp (-w * ((T⁻¹ * ω : ℝ) : ℂ)) / (1 + (Real.exp (-(T⁻¹ * ω)) : ℂ)) := by
    ext ω
    congr 1
    · congr 1
      dsimp only [w]
      have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      push_cast
      field_simp [hTne]
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [div_eq_inv_mul]
  rw [integral_const_mul, hrew, hcomp, glauber_strip_integral hw0 hw1]
  have hsin : Complex.sin ((Real.pi : ℂ) * w) =
      Complex.sinh ((Real.pi * T : ℂ) * ((t : ℂ) - Complex.I * (ζ : ℂ))) * Complex.I := by
    have harg : (Real.pi : ℂ) * w =
        ((Real.pi * T : ℂ) * ((t : ℂ) - Complex.I * (ζ : ℂ))) * Complex.I := by
      dsimp only [w]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [harg, Complex.sin_mul_I]
  rw [hsin]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Formalization-note witness for Appendix A.1, Eq. `ga2` (`main.tex:548`): for finite regulator
`ζ = 1/2`, `T = 1`, `t = 0`, the exact regularized integral equals `1 / 2`, whereas omitting the
`π T` factor on `ζ` in `T / (2 i sinh(π t T - i ζ))` yields `1 / (2 sin(1/2)) ≠ 1 / 2`.
(In the distributional limit `ζ → 0⁺`, rescaling `ζ ↦ π T ζ` leaves the limit unchanged.) -/
theorem not_ga2_unscaled_regulator :
    let T : ℝ := 1
    let ζ : ℝ := 1 / 2
    let t : ℝ := 0
    (∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹) *
        (Complex.exp (-Complex.I * (ω : ℂ) * ((t : ℂ) - Complex.I * (ζ : ℂ))) /
          (1 + (Real.exp (-(ω / T)) : ℂ)))) = (1 / 2 : ℂ) ∧
      (T : ℂ) / (2 * Complex.I * Complex.sinh ((Real.pi * t * T : ℂ) - Complex.I * (ζ : ℂ))) ≠
        (1 / 2 : ℂ) := by
  dsimp only
  have hint := glauber_bath_correlator_integral (T := 1) (ζ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) 0
  have hsinh_pi : Complex.sinh (((Real.pi : ℂ) * (1 : ℂ)) * ((0 : ℂ) - Complex.I * (1 / 2 : ℂ))) =
      -Complex.I := by
    have harg : ((Real.pi : ℂ) * (1 : ℂ)) * ((0 : ℂ) - Complex.I * (1 / 2 : ℂ)) =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    simp
  have hlhs : (∫ ω : ℝ, ((2 * Real.pi : ℂ)⁻¹) *
      (Complex.exp (-Complex.I * (ω : ℂ) * (((0 : ℝ) : ℂ) - Complex.I * ((1 / 2 : ℝ) : ℂ))) /
        (1 + (Real.exp (-(ω / 1)) : ℂ)))) = (1 / 2 : ℂ) := by
    rw [hint]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hsinh_pi]
    have hden : 2 * Complex.I * -Complex.I = (2 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hden]
  refine ⟨by simpa using hlhs, ?_⟩
  intro heq
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at heq
  have hsinh_half : Complex.sinh ((Real.pi : ℂ) * 0 * 1 - Complex.I * ((1 / 2 : ℝ) : ℂ)) =
      -((Real.sin (1 / 2) : ℝ) : ℂ) * Complex.I := by
    have harg : (Real.pi : ℂ) * 0 * 1 - Complex.I * ((1 / 2 : ℝ) : ℂ) =
        -(((1 / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [harg, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    ring
  rw [hsinh_half] at heq
  have hden : 2 * Complex.I * (-((Real.sin (1 / 2) : ℝ) : ℂ) * Complex.I) =
      2 * ((Real.sin (1 / 2) : ℝ) : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hden] at heq
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hne_c : ((Real.sin (1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have h1 : (1 : ℂ) = ((Real.sin (1 / 2) : ℝ) : ℂ) := by
    have hmul := congr_arg (fun z : ℂ ↦ z * (2 * ((Real.sin (1 / 2) : ℝ) : ℂ))) heq
    have h2 : (2 : ℂ) * ((Real.sin (1 / 2) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) hne_c
    simp only [div_mul_cancel₀ _ h2] at hmul
    linear_combination hmul
  have hre := congr_arg Complex.re h1
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  linarith

/-- Logarithmic-spectrum bath bandwidth validity equivalence (Appendix A.1, Eq. `tarzan`):
for `a > 0`, `ζ > 0`, and `N ≥ 1`, `a ζ ln N < 1 ↔ N < exp(1 / (a ζ))`. -/
theorem bandwidth_validity_iff {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) {N : ℕ} (hN : 1 ≤ N) :
    a * ζ * Real.log (N : ℝ) < 1 ↔ (N : ℝ) < Real.exp (1 / (a * ζ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have haζ : 0 < a * ζ := mul_pos ha hζ
  rw [← Real.log_lt_iff_lt_exp hNpos, lt_div_iff₀' haζ]

end GlauberCorrelatorAndBandwidth

section JointNonVacuity

/-- Concrete ground non-vacuity witness on a non-degenerate database (`N = 4`, `a = 2`, `b = 3`,
`β = 1`, `v = 1`, target `ℓ = 3`) simultaneously verifying the hypotheses and conclusions of the
paper's equilibrium, spectral-gap, uniform-start, analog quantum search, and bath theorems. -/
theorem joint_nonvacuity_witness :
    let N : ℕ := 4
    let a : ℝ := 2
    let b : ℝ := 3
    let β : ℝ := 1
    let v : ℝ := 1
    let ℓ : Fin N := ⟨3, by omega⟩
    let ε := totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ
    let hdb := glauberRate_detailedBalance ε β v
    (∀ k : Fin N, k ≠ ℓ → ε ℓ < ε k) ∧
    (∀ k : Fin N, exitRate (glauberRate ε β v) k ≤ 3 / 2) ∧
    errorProb ε β ℓ ≤ 1 / 2 ∧
    relaxationTime hdb (by decide) ≤ supercriticalRelaxConst 2 ∧
    (NormedSpace.exp ((1 : ℝ) • glauberMatrix ε β v) *ᵥ (fun _ ↦ (N : ℝ)⁻¹)) ℓ *
        Real.log (N : ℝ) - 1 ≤ 1 ∧
    ‖(NormedSpace.exp ((-Complex.I * ((Real.pi * Real.sqrt 4 / 2 : ℝ) : ℂ)) •
        farhiGutmannHamiltonian 4 (-1) ℓ) *ᵥ uniformSuperposition 4) ℓ‖ ^ 2 = 1 ∧
    (2 : ℝ) * (1 / 4) * Real.log (4 : ℝ) < 1 := by
  intro N a b β v ℓ ε hdb
  have hN1 : (1 : ℕ) ≤ 4 := by omega
  have hN2 : (2 : ℕ) ≤ 4 := by omega
  have ha : (0 : ℝ) < 2 := by norm_num
  have hab : (2 : ℝ) < 3 := by norm_num
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hv : (0 : ℝ) < 1 := by norm_num
  have hgt1 : (1 : ℝ) < 2 * 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hcond := logSpectrum_satisfies_cond (N := 4) hN2 ha hab
    have hεneg : logTargetShift 4 3 < 0 := by
      rw [logTargetShift_eq]
      have hlog : 0 < Real.log ((4 : ℕ) : ℝ) := Real.log_pos (by norm_num)
      linarith
    have hgap := unique_ground_state_of_spectrum_cond hεneg hcond.2.2.1 ℓ
    linarith [hgap.1, hgap.2 k hk]
  · intro k
    have hbd := exitRate_log_unsorted_uniform_bound (N := 4) hN2 ha hab hβ hv ℓ k
    linarith [show (1 : ℝ) * (1 + (2 * 1 : ℝ)⁻¹) = 3 / 2 by norm_num]
  · have herr := errorProb_log_supercritical_bound (N := 4) hN1 (a := 2) (b := 3) (β := 1)
      ha hβ hgt1 ℓ
    have hsimp : (1 + (2 * 1 - 1 : ℝ)⁻¹) * (4 : ℝ) ^ (-((3 - 2 : ℝ) * 1)) = 1 / 2 := by
      have h4 : (4 : ℝ) ^ (-((3 - 2 : ℝ) * 1)) = (4 : ℝ)⁻¹ := by
        rw [show -((3 - 2 : ℝ) * 1) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      rw [h4]; norm_num
    linarith
  · simpa [hdb, ε, N, a, b, β, v] using
      relaxationTime_log_supercritical_le (N := 4) hN2 ha hab hβ hv hgt1 ℓ
  · simpa [ε, N, a, b, β, v] using
      uniform_search_lyapunov_lower (N := 4) hN2 (β := 1) ha hab hv ℓ (t := 1) (by norm_num)
  · have hfg := farhiGutmann_hitting_time (N := 4) hN1 (ε := -1) (by norm_num) ℓ
    simpa [abs_neg, abs_one, mul_one] using hfg
  · have hbw := (bandwidth_validity_iff (a := 2) (ζ := 1 / 4) (by norm_num) (by norm_num) hN1).mpr
    have h4lt : ((4 : ℕ) : ℝ) < Real.exp (1 / (2 * (1 / 4))) := by
      have h2 : (1 : ℝ) / (2 * (1 / 4)) = 2 := by norm_num
      rw [h2]
      have he : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at hsq
      simpa using hsq
    simpa using hbw h4lt

end JointNonVacuity

end Papers.arxiv_2106_02703
