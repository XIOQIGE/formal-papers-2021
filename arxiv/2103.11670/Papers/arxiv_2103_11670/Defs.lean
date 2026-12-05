module
/- Source paper attribution (adapted work):
   Authors: Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Title: "Absolute stability and absolute hyperbolicity in systems with discrete time-delays".
   Source: arXiv:2103.11670 (arXiv:2103.11670v1), https://arxiv.org/abs/2103.11670
   (published in Journal of Differential Equations, https://doi.org/10.1016/j.jde.2022.02.026).
   Copyright (c) 2021-2022 Serhiy Yanchuk, Matthias Wolfrum, Tiago Pereira, Dmitry Turaev.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code (including Section 5 Disclaimer of Warranties, provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
   paper; the original authors do not endorse this adaptation (no endorsement implied). -/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.DelayStability
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Foundational Definitions for Discrete-Delay Linear Systems

This module establishes the foundational spectral, differential, and asymptotic definitions and
bridge theorems for autonomous linear systems of delay differential equations (DDEs) with multiple
discrete time-delays, formalizing the core objects of Serhiy Yanchuk, Matthias Wolfrum,
Tiago Pereira, and Dmitry Turaev, *Absolute stability and absolute hyperbolicity in systems with
discrete time-delays* (`arXiv:2103.11670v1`):

1. **Complex matrix Hurwitz, almost-Hurwitz, and discrete exponential stability**
   (`Papers.arxiv_2103_11670.Matrix`): characteristic-determinant, characteristic-polynomial, and
   eigenvector characterizations of `spectrum ℂ A`; Hurwitz stability (`Matrix.IsHurwitz`),
   almost-Hurwitz stability allowing at most a zero eigenvalue (`Matrix.IsAlmostHurwitz`), bridge
   to real Hurwitz stability (`Matrix.isHurwitz_map_ofReal_iff`), and discrete-time exponential
   stability (`Matrix.IsDiscreteExpStable`) with its exact Gelfand-formula equivalence to
   `spectralRadius ℂ M < 1` (`Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one`).
2. **Linear discrete-delay DDEs, torus feedback matrices, and characteristic quasipolynomials**
   (`Papers.arxiv_2103_11670.ODE`): classical solutions `ODE.IsLinearDelaySol` of
   $x'(t) = A_0 x(t) + \sum_{k=1}^m A_k x(t - \tau_k)$, the phase-parametrized feedback family
   $S(\Phi) = A_0 + \sum_{k=1}^m e^{i\varphi_k} A_k$ (`ODE.feedbackMatrix`) on `(Fin m →
   Real.Angle)` together with its diagonal torus shift identity (`ODE.feedbackMatrix_add_const`),
   the characteristic matrix `ODE.delayCharMatrix` and quasipolynomial `ODE.delayCharQuasipoly`,
   and the exact exponential-ansatz bridge (`ODE.isLinearDelaySol_exp_iff`,
   `ODE.delayCharQuasipoly_eq_zero_iff_exists_exp_sol`).
3. **Absolute stability, absolute hyperbolicity, single-delay bridge, hierarchical delays, and
   asymptotic spectra** (`Papers.arxiv_2103_11670.ODE`): delay-independent stability
   (`ODE.IsAbsolutelyStable`) and hyperbolicity (`ODE.IsAbsolutelyHyperbolic`), exact bridges
   connecting single-delay real systems to `PaperLib.Analysis.ODE.DelayStability`
   (`ODE.delayCharMatrix_map_ofReal_singleDelay`, `ODE.delayCharQuasipoly_map_ofReal_singleDelay`,
   `ODE.isDelayAsympStable_iff_delayCharQuasipoly`,
   `ODE.isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable`), hierarchical delay
   scales (`ODE.IsHierarchicalScale`, `ODE.hierarchicalDelay`) and their consecutive ratio law
   (`ODE.hierarchicalDelay_div_succ`), the single-delay extended singular matrix
   (`ODE.extendedSingularMatrix`) and asymptotic continuous spectrum
   (`ODE.asymptoticContinuousSpectrum`), the multi-delay hierarchical spectral sets
   (`ODE.hierarchicalSpectralSet`) and single-delay compatibility
   (`ODE.hierarchicalSpectralSet_fin_one`), and scalar DDE specializations (`ODE.scalarMatrix`,
   `ODE.IsScalarAbsolutelyStable`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_11670`:

* `Matrix.mem_spectrum_complex_iff_det_eq_zero`,
  `Matrix.mem_spectrum_complex_iff_isRoot_charpoly`,
  `Matrix.mem_spectrum_complex_iff_exists_eigenvector`,
  `Matrix.notMem_spectrum_complex_iff_isUnit`,
  `Matrix.zero_mem_spectrum_complex_iff_not_isUnit`,
  `Matrix.zero_mem_spectrum_complex_iff_det_eq_zero`.
* `Matrix.IsHurwitz`, `Matrix.isHurwitz_def`, `Matrix.isHurwitz_iff`,
  `Matrix.IsAlmostHurwitz`, `Matrix.isAlmostHurwitz_def`, `Matrix.isAlmostHurwitz_iff`,
  `Matrix.IsHurwitz.isAlmostHurwitz`, `Matrix.IsHurwitz.zero_notMem_spectrum`,
  `Matrix.IsHurwitz.det_ne_zero`, `Matrix.IsHurwitz.isUnit`,
  `Matrix.IsHurwitz.imag_notMem_spectrum`, `Matrix.IsHurwitz.isUnit_imag_sub`,
  `Matrix.isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum`,
  `Matrix.isHurwitz_iff_isAlmostHurwitz_and_isUnit`,
  `Matrix.isHurwitz_of_isEmpty`, `Matrix.isAlmostHurwitz_of_isEmpty`,
  `Matrix.isHurwitz_diagonal_iff`, `Matrix.isAlmostHurwitz_diagonal_iff`,
  `Matrix.isHurwitz_smul_one_iff`, `Matrix.isHurwitz_map_ofReal_iff`.
* `Matrix.IsDiscreteExpStable`, `Matrix.isDiscreteExpStable_def`,
  `Matrix.isDiscreteExpStable_iff`, `Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one`,
  `Matrix.isDiscreteExpStable_iff_forall_mem_spectrum_norm_lt_one`.
* `ODE.IsLinearDelaySol`, `ODE.isLinearDelaySol_def`, `ODE.isLinearDelaySol_iff`,
  `ODE.isLinearDelaySol_zero`, `ODE.IsLinearDelaySol.add`, `ODE.IsLinearDelaySol.neg`,
  `ODE.IsLinearDelaySol.sub`, `ODE.IsLinearDelaySol.smul`.
* `ODE.feedbackMatrix`, `ODE.feedbackMatrix_def`, `ODE.feedbackMatrix_apply`,
  `ODE.feedbackMatrix_zero`, `ODE.feedbackMatrix_fin_zero`, `ODE.feedbackMatrix_fin_one`,
  `ODE.feedbackMatrix_add_const`.
* `ODE.delayCharMatrix`, `ODE.delayCharMatrix_def`, `ODE.delayCharMatrix_zero_right`,
  `ODE.delayCharMatrix_zero_delays`, `ODE.delayCharMatrix_fin_zero`,
  `ODE.delayCharMatrix_imag_eq`, `ODE.delayCharQuasipoly`, `ODE.delayCharQuasipoly_def`,
  `ODE.delayCharQuasipoly_zero_right`, `ODE.delayCharQuasipoly_zero_delays`,
  `ODE.delayCharQuasipoly_zero_eq_zero_iff`,
  `ODE.delayCharQuasipoly_zero_eq_zero_iff_mem_spectrum`,
  `ODE.delayCharQuasipoly_zero_delays_eq_zero_iff`,
  `ODE.delayCharQuasipoly_imag_eq_zero_iff`,
  `ODE.isLinearDelaySol_exp_iff`, `ODE.delayCharQuasipoly_eq_zero_iff_exists_exp_sol`.
* `ODE.IsAbsolutelyStable`, `ODE.isAbsolutelyStable_def`, `ODE.isAbsolutelyStable_iff`,
  `ODE.IsAbsolutelyHyperbolic`, `ODE.isAbsolutelyHyperbolic_def`,
  `ODE.isAbsolutelyHyperbolic_iff`, `ODE.IsAbsolutelyStable.isAbsolutelyHyperbolic`,
  `ODE.IsAbsolutelyStable.isHurwitz_feedbackMatrix_zero`,
  `ODE.IsAbsolutelyHyperbolic.isUnit_feedbackMatrix_zero`.
* `ODE.delayCharMatrix_map_ofReal_singleDelay`,
  `ODE.delayCharQuasipoly_map_ofReal_singleDelay`,
  `ODE.delayCharQuasipoly_map_ofReal_singleDelay_eq_zero_iff`,
  `ODE.isDelayAsympStable_iff_delayCharQuasipoly`,
  `ODE.isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable`.
* `ODE.IsHierarchicalScale`, `ODE.isHierarchicalScale_def`, `ODE.isHierarchicalScale_iff`,
  `ODE.IsHierarchicalScale.apply_zero`, `ODE.IsHierarchicalScale.one_le`,
  `ODE.IsHierarchicalScale.pos`, `ODE.IsHierarchicalScale.lt_one_add_pow`,
  `ODE.isHierarchicalScale_const_one`, `ODE.hierarchicalDelay`, `ODE.hierarchicalDelay_def`,
  `ODE.hierarchicalDelay_apply`, `ODE.IsHierarchicalScale.hierarchicalDelay_eq_inv`,
  `ODE.hierarchicalDelay_zero`, `ODE.IsHierarchicalScale.hierarchicalDelay_pos`,
  `ODE.IsHierarchicalScale.hierarchicalDelay_nonneg`, `ODE.hierarchicalDelay_div_succ`.
* `ODE.extendedSingularMatrix`, `ODE.extendedSingularMatrix_def`,
  `ODE.extendedSingularMatrix_zero_angle`, `ODE.extendedSingularMatrix_zero_freq`,
  `ODE.extendedSingularMatrix_zero_zero`, `ODE.extendedSingularMatrix_eq_smul_zero_angle`,
  `ODE.asymptoticContinuousSpectrum`, `ODE.asymptoticContinuousSpectrum_def`,
  `ODE.mem_asymptoticContinuousSpectrum_iff`, `ODE.hierarchicalSpectralSet`,
  `ODE.hierarchicalSpectralSet_def`, `ODE.mem_hierarchicalSpectralSet_iff`,
  `ODE.hierarchicalSpectralSet_fin_one`,
  `ODE.asymptoticContinuousSpectrum_eq_hierarchicalSpectralSet`.
* `ODE.scalarMatrix`, `ODE.scalarMatrix_def`, `ODE.scalarMatrix_apply`, `ODE.det_scalarMatrix`,
  `ODE.isUnit_scalarMatrix_iff`, `ODE.spectrum_scalarMatrix`, `ODE.isHurwitz_scalarMatrix_iff`,
  `ODE.isAlmostHurwitz_scalarMatrix_iff`, `ODE.feedbackMatrix_scalarMatrix`,
  `ODE.delayCharMatrix_scalarMatrix`, `ODE.delayCharQuasipoly_scalarMatrix`,
  `ODE.IsScalarAbsolutelyStable`, `ODE.isScalarAbsolutelyStable_def`,
  `ODE.isScalarAbsolutelyStable_iff`, `ODE.isScalarAbsolutelyStable_iff_forall_roots`.

## Source correspondence

- Source file: `as-v15.tex` (`arXiv:2103.11670v1`).
- Linear discrete-delay DDE `` and characteristic quasipolynomial
  ``: `ODE.IsLinearDelaySol`, `ODE.delayCharMatrix`, `ODE.delayCharQuasipoly`,
  `ODE.isLinearDelaySol_exp_iff`, `ODE.delayCharQuasipoly_eq_zero_iff_exists_exp_sol`.
- Section 2 notation (`\sigma(A)`, `\rho(A)`, Hurwitz, almost-Hurwitz, feedback family $S(\Phi)$,
  and absolute stability / absolute hyperbolicity): `Matrix.IsHurwitz`, `Matrix.IsAlmostHurwitz`,
  `ODE.feedbackMatrix`, `ODE.IsAbsolutelyStable`, `ODE.IsAbsolutelyHyperbolic`.
- Hierarchical delays `` and ratio identity (`as-v15.tex`, line 841):
  `ODE.IsHierarchicalScale`, `ODE.hierarchicalDelay`, `ODE.hierarchicalDelay_zero`,
  `ODE.hierarchicalDelay_div_succ`.
- Extended singular discrete dynamical system ``:
  `Matrix.IsDiscreteExpStable`, `Matrix.isDiscreteExpStable_iff_spectralRadius_lt_one`,
  `ODE.extendedSingularMatrix`.
- Scalar DDEs ``, ``, ``:
  `ODE.scalarMatrix`, `ODE.IsScalarAbsolutelyStable`,
  `ODE.isScalarAbsolutelyStable_iff_forall_roots`.
- Single-delay and multi-delay asymptotic continuous spectra ``, ``,
  ``, ``, ``:
  `ODE.asymptoticContinuousSpectrum`, `ODE.hierarchicalSpectralSet`,
  `ODE.hierarchicalSpectralSet_fin_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_11670

open Polynomial Set
open scoped ENNReal Matrix NNReal

namespace Matrix

/-! ### Complex Matrix Spectrum, Hurwitz, Almost-Hurwitz, and Discrete Stability -/

section ComplexSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over `ℂ`, a scalar `s` belongs to `spectrum ℂ A` if and only if the characteristic matrix
`s • 1 - A` has zero determinant. -/
theorem mem_spectrum_complex_iff_det_eq_zero {A : Matrix ι ι ℂ} {s : ℂ} :
    s ∈ spectrum ℂ A ↔ (s • (1 : Matrix ι ι ℂ) - A).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- Over `ℂ`, a scalar `s` belongs to `spectrum ℂ A` if and only if `s` is a root of the
characteristic polynomial `A.charpoly`. -/
theorem mem_spectrum_complex_iff_isRoot_charpoly {A : Matrix ι ι ℂ} {s : ℂ} :
    s ∈ spectrum ℂ A ↔ A.charpoly.IsRoot s :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

/-- Over `ℂ`, a scalar `s` belongs to `spectrum ℂ A` if and only if there exists a nonzero right
eigenvector `v : ι → ℂ` satisfying `A *ᵥ v = s • v`. -/
theorem mem_spectrum_complex_iff_exists_eigenvector {A : Matrix ι ι ℂ} {s : ℂ} :
    s ∈ spectrum ℂ A ↔ ∃ v : ι → ℂ, v ≠ 0 ∧ A *ᵥ v = s • v := by
  rw [mem_spectrum_complex_iff_det_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- A scalar `s : ℂ` is outside `spectrum ℂ A` if and only if `s • 1 - A` is invertible. -/
theorem notMem_spectrum_complex_iff_isUnit {A : Matrix ι ι ℂ} {s : ℂ} :
    s ∉ spectrum ℂ A ↔ IsUnit (s • (1 : Matrix ι ι ℂ) - A) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]

/-- Zero belongs to `spectrum ℂ A` if and only if `A` is not a unit. -/
theorem zero_mem_spectrum_complex_iff_not_isUnit {A : Matrix ι ι ℂ} :
    (0 : ℂ) ∈ spectrum ℂ A ↔ ¬ IsUnit A := by
  rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff]

/-- Zero belongs to `spectrum ℂ A` if and only if `A.det = 0`. -/
theorem zero_mem_spectrum_complex_iff_det_eq_zero {A : Matrix ι ι ℂ} :
    (0 : ℂ) ∈ spectrum ℂ A ↔ A.det = 0 := by
  rw [zero_mem_spectrum_complex_iff_not_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- A complex square matrix `A : Matrix ι ι ℂ` is **Hurwitz** if every eigenvalue `s ∈ spectrum ℂ A`
has strictly negative real part (`s.re < 0`). -/
def IsHurwitz (A : Matrix ι ι ℂ) : Prop :=
  ∀ s ∈ spectrum ℂ A, s.re < 0

/-- Definitional unfolding of `Matrix.IsHurwitz`. -/
theorem isHurwitz_def (A : Matrix ι ι ℂ) :
    IsHurwitz A = (∀ s ∈ spectrum ℂ A, s.re < 0) := by rfl

/-- Characterization of `Matrix.IsHurwitz`. -/
@[grind =]
theorem isHurwitz_iff {A : Matrix ι ι ℂ} :
    IsHurwitz A ↔ ∀ s ∈ spectrum ℂ A, s.re < 0 := by rfl

/-- A complex square matrix `A : Matrix ι ι ℂ` is **almost Hurwitz** if every nonzero eigenvalue
`s ∈ spectrum ℂ A` has strictly negative real part (`s ≠ 0 → s.re < 0`). -/
def IsAlmostHurwitz (A : Matrix ι ι ℂ) : Prop :=
  ∀ s ∈ spectrum ℂ A, s ≠ 0 → s.re < 0

/-- Definitional unfolding of `Matrix.IsAlmostHurwitz`. -/
theorem isAlmostHurwitz_def (A : Matrix ι ι ℂ) :
    IsAlmostHurwitz A = (∀ s ∈ spectrum ℂ A, s ≠ 0 → s.re < 0) := by rfl

/-- Characterization of `Matrix.IsAlmostHurwitz`. -/
@[grind =]
theorem isAlmostHurwitz_iff {A : Matrix ι ι ℂ} :
    IsAlmostHurwitz A ↔ ∀ s ∈ spectrum ℂ A, s ≠ 0 → s.re < 0 := by rfl

/-- Every Hurwitz complex matrix is almost Hurwitz. -/
theorem IsHurwitz.isAlmostHurwitz {A : Matrix ι ι ℂ} (hA : IsHurwitz A) : IsAlmostHurwitz A :=
  fun s hs _ ↦ hA s hs

/-- Zero is never in the spectrum of a Hurwitz matrix. -/
theorem IsHurwitz.zero_notMem_spectrum {A : Matrix ι ι ℂ} (hA : IsHurwitz A) :
    (0 : ℂ) ∉ spectrum ℂ A := by
  intro h0
  have hlt := hA 0 h0
  simp at hlt

/-- Every Hurwitz complex matrix has nonzero determinant. -/
theorem IsHurwitz.det_ne_zero {A : Matrix ι ι ℂ} (hA : IsHurwitz A) : A.det ≠ 0 :=
  fun hdet ↦ hA.zero_notMem_spectrum (zero_mem_spectrum_complex_iff_det_eq_zero.2 hdet)

/-- Every Hurwitz complex matrix is nonsingular (`IsUnit A`). -/
theorem IsHurwitz.isUnit {A : Matrix ι ι ℂ} (hA : IsHurwitz A) : IsUnit A :=
  by_contra fun hnu ↦ hA.zero_notMem_spectrum (zero_mem_spectrum_complex_iff_not_isUnit.2 hnu)

/-- No purely imaginary number `Complex.I * ω` lies in the spectrum of a Hurwitz matrix. -/
theorem IsHurwitz.imag_notMem_spectrum {A : Matrix ι ι ℂ} (hA : IsHurwitz A) (ω : ℝ) :
    Complex.I * (ω : ℂ) ∉ spectrum ℂ A := by
  intro hω
  have hlt := hA (Complex.I * (ω : ℂ)) hω
  simp at hlt

/-- For any Hurwitz matrix `A` and real frequency `ω`, the shifted matrix `(Complex.I * ω) • 1 - A`
is invertible. -/
theorem IsHurwitz.isUnit_imag_sub {A : Matrix ι ι ℂ} (hA : IsHurwitz A) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) :=
  notMem_spectrum_complex_iff_isUnit.1 (hA.imag_notMem_spectrum ω)

/-- A complex matrix is Hurwitz if and only if it is almost Hurwitz and `0 ∉ spectrum ℂ A`. -/
theorem isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum {A : Matrix ι ι ℂ} :
    IsHurwitz A ↔ IsAlmostHurwitz A ∧ (0 : ℂ) ∉ spectrum ℂ A := by
  refine ⟨fun hA ↦ ⟨hA.isAlmostHurwitz, hA.zero_notMem_spectrum⟩, fun ⟨hah, h0⟩ s hs ↦ ?_⟩
  refine hah s hs ?_
  rintro rfl
  exact h0 hs

/-- A complex matrix is Hurwitz if and only if it is almost Hurwitz and nonsingular (`IsUnit A`). -/
theorem isHurwitz_iff_isAlmostHurwitz_and_isUnit {A : Matrix ι ι ℂ} :
    IsHurwitz A ↔ IsAlmostHurwitz A ∧ IsUnit A := by
  rw [isHurwitz_iff_isAlmostHurwitz_and_zero_notMem_spectrum,
    zero_mem_spectrum_complex_iff_not_isUnit, not_not]

/-- Every complex matrix on an empty index type is vacuously Hurwitz. -/
theorem isHurwitz_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) : IsHurwitz A :=
  fun _ hs ↦ (hs (isUnit_of_subsingleton _)).elim

/-- Every complex matrix on an empty index type is vacuously almost Hurwitz. -/
theorem isAlmostHurwitz_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) : IsAlmostHurwitz A :=
  (isHurwitz_of_isEmpty A).isAlmostHurwitz

private lemma mem_spectrum_diagonal_iff (d : ι → ℂ) (s : ℂ) :
    s ∈ spectrum ℂ (Matrix.diagonal d) ↔ ∃ i : ι, d i = s := by
  rw [mem_spectrum_complex_iff_det_eq_zero]
  have hdiag : s • (1 : Matrix ι ι ℂ) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ s - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- A diagonal complex matrix `Matrix.diagonal d` is Hurwitz if and only if every diagonal entry has
strictly negative real part. -/
theorem isHurwitz_diagonal_iff (d : ι → ℂ) :
    IsHurwitz (Matrix.diagonal d) ↔ ∀ i : ι, (d i).re < 0 := by
  rw [isHurwitz_iff]
  constructor
  · intro hd i
    exact hd (d i) ((mem_spectrum_diagonal_iff d (d i)).2 ⟨i, rfl⟩)
  · rintro hd s hs
    obtain ⟨i, rfl⟩ := (mem_spectrum_diagonal_iff d s).1 hs
    exact hd i

/-- A diagonal complex matrix `Matrix.diagonal d` is almost Hurwitz if and only if every nonzero
diagonal entry has strictly negative real part. -/
theorem isAlmostHurwitz_diagonal_iff (d : ι → ℂ) :
    IsAlmostHurwitz (Matrix.diagonal d) ↔ ∀ i : ι, d i ≠ 0 → (d i).re < 0 := by
  rw [isAlmostHurwitz_iff]
  constructor
  · intro hd i hi
    exact hd (d i) ((mem_spectrum_diagonal_iff d (d i)).2 ⟨i, rfl⟩) hi
  · rintro hd s hs hs0
    obtain ⟨i, rfl⟩ := (mem_spectrum_diagonal_iff d s).1 hs
    exact hd i hs0

/-- On a nonempty finite index type, a scalar multiple `c • 1` of the identity matrix is Hurwitz if
and only if `c.re < 0`. -/
theorem isHurwitz_smul_one_iff [Nonempty ι] (c : ℂ) :
    IsHurwitz (c • (1 : Matrix ι ι ℂ)) ↔ c.re < 0 := by
  have heq : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq, isHurwitz_diagonal_iff]
  exact ⟨fun h ↦ h (Classical.arbitrary ι), fun hc _ ↦ hc⟩

/-- Bridge between complex `Matrix.IsHurwitz` and real `Matrix.IsHurwitzStable`: the complexified
matrix `M.map (algebraMap ℝ ℂ)` is Hurwitz if and only if `M` is Hurwitz stable. -/
theorem isHurwitz_map_ofReal_iff (M : Matrix ι ι ℝ) :
    IsHurwitz (M.map (algebraMap ℝ ℂ)) ↔ _root_.Matrix.IsHurwitzStable M := by
  rw [isHurwitz_iff, _root_.Matrix.isHurwitzStable_iff]
  refine forall_congr' fun s ↦ ?_
  rw [mem_spectrum_complex_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

end ComplexSpectrum

section DiscreteExpStability

variable {ι : Type*} [Fintype ι]

/-- A complex square matrix `M : Matrix ι ι ℂ` is **exponentially asymptotically stable in discrete
time** if there exist constants `C > 0` and `α > 0` such that every trajectory `x : ℕ → ι → ℂ` of
the linear recurrence `x (k + 1) = M *ᵥ x k` satisfies
`‖x k‖ ≤ C * Real.exp (-α * k) * ‖x 0‖` for all `k : ℕ`. -/
def IsDiscreteExpStable (M : Matrix ι ι ℂ) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ x : ℕ → ι → ℂ, (∀ k : ℕ, x (k + 1) = M *ᵥ x k) →
    ∀ k : ℕ, ‖x k‖ ≤ C * Real.exp (-α * (k : ℝ)) * ‖x 0‖

/-- Definitional unfolding of `Matrix.IsDiscreteExpStable`. -/
theorem isDiscreteExpStable_def (M : Matrix ι ι ℂ) :
    IsDiscreteExpStable M =
      (∃ C > 0, ∃ α > 0, ∀ x : ℕ → ι → ℂ, (∀ k : ℕ, x (k + 1) = M *ᵥ x k) →
        ∀ k : ℕ, ‖x k‖ ≤ C * Real.exp (-α * (k : ℝ)) * ‖x 0‖) := by rfl

/-- Characterization of `Matrix.IsDiscreteExpStable`. -/
@[grind =]
theorem isDiscreteExpStable_iff {M : Matrix ι ι ℂ} :
    IsDiscreteExpStable M ↔
      ∃ C > 0, ∃ α > 0, ∀ x : ℕ → ι → ℂ, (∀ k : ℕ, x (k + 1) = M *ᵥ x k) →
        ∀ k : ℕ, ‖x k‖ ≤ C * Real.exp (-α * (k : ℝ)) * ‖x 0‖ := by rfl

private lemma mulVec_pow_of_succ_eq [DecidableEq ι] (M : Matrix ι ι ℂ) {x : ℕ → ι → ℂ}
    (hx : ∀ k : ℕ, x (k + 1) = M *ᵥ x k) (k : ℕ) :
    x k = (M ^ k) *ᵥ x 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [hx k, ih, Matrix.mulVec_mulVec, ← pow_succ']

open scoped Matrix.Norms.Operator in
private lemma isDiscreteExpStable_iff_spectralRadius_lt_one_nonempty [Nonempty ι]
    (M : Matrix ι ι ℂ) :
    IsDiscreteExpStable M ↔ spectralRadius ℂ M < 1 := by
  classical
  constructor
  · rintro ⟨C, hC, α, hα, hdecay⟩
    obtain ⟨μ, hμ_mem, hμ_sr⟩ := spectrum.exists_nnNorm_eq_spectralRadius M
    rw [← hμ_sr]
    suffices hlt : ‖μ‖ < 1 by
      exact_mod_cast hlt
    by_contra! hge
    obtain ⟨v, hv_ne, hMv⟩ := mem_spectrum_complex_iff_exists_eigenvector.1 hμ_mem
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    let x : ℕ → ι → ℂ := fun k ↦ (μ ^ k) • v
    have hx_rec : ∀ k : ℕ, x (k + 1) = M *ᵥ x k := fun k ↦ by
      simp only [x, Matrix.mulVec_smul, hMv, smul_smul, pow_succ]
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log C / α)
    have hk' : Real.log C < (k : ℝ) * α := (div_lt_iff₀ hα).1 hk
    have hbound := hdecay x hx_rec k
    have hx0 : x 0 = v := by simp [x]
    have hxk_ge : ‖v‖ ≤ ‖x k‖ := by
      simp only [x, norm_smul, norm_pow]
      exact le_mul_of_one_le_left hv_pos.le (one_le_pow₀ hge)
    rw [hx0] at hbound
    have h1_le : 1 ≤ C * Real.exp (-α * (k : ℝ)) := by
      have hmul : 1 * ‖v‖ ≤ C * Real.exp (-α * (k : ℝ)) * ‖v‖ := by
        simpa only [one_mul] using hxk_ge.trans hbound
      exact le_of_mul_le_mul_right hmul hv_pos
    have hexp_lt : Real.exp (-α * (k : ℝ)) < C⁻¹ := by
      rw [← Real.exp_log (inv_pos.2 hC), Real.log_inv, Real.exp_lt_exp]
      linarith
    have hprod_lt : C * Real.exp (-α * (k : ℝ)) < 1 := by
      calc
        C * Real.exp (-α * (k : ℝ)) < C * C⁻¹ := mul_lt_mul_of_pos_left hexp_lt hC
        _ = 1 := mul_inv_cancel₀ hC.ne'
    linarith
  · intro hsr
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
    have hgr : gelfandRadius M < 1 := ENNReal.ofReal_lt_one.1 hsr
    have hgr_nn : 0 ≤ gelfandRadius M := gelfandRadius_nonneg M
    let r : ℝ := (gelfandRadius M + 1) / 2
    have hr_gt : gelfandRadius M < r := by dsimp [r]; linarith
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M hr_gt
    refine ⟨C, hC, -Real.log r, neg_pos.2 (Real.log_neg hr_pos hr_lt), fun x hx k ↦ ?_⟩
    have hr_pow : r ^ k = Real.exp (-(-Real.log r) * (k : ℝ)) := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr_pos]
    rw [mulVec_pow_of_succ_eq M hx k, ← hr_pow]
    calc
      ‖(M ^ k) *ᵥ x 0‖ ≤ ‖M ^ k‖ * ‖x 0‖ := Matrix.linfty_opNorm_mulVec (M ^ k) (x 0)
      _ ≤ C * r ^ k * ‖x 0‖ := mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _)

/-- **Spectral-radius criterion for discrete-time matrix exponential stability.** A complex square
matrix `M : Matrix ι ι ℂ` is exponentially asymptotically stable in discrete time if and only if
`spectralRadius ℂ M < 1`. -/
theorem isDiscreteExpStable_iff_spectralRadius_lt_one (M : Matrix ι ι ℂ) :
    IsDiscreteExpStable M ↔ spectralRadius ℂ M < 1 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨fun _ ↦ by simp, fun _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ k ↦ ?_⟩⟩
    have hx0 : x 0 = 0 := Subsingleton.elim _ _
    have hxk : x k = 0 := Subsingleton.elim _ _
    simp [hx0, hxk]
  · exact isDiscreteExpStable_iff_spectralRadius_lt_one_nonempty M

open scoped Matrix.Norms.Operator in
/-- **Eigenvalue modulus criterion for discrete-time matrix exponential stability.** A complex
square matrix `M : Matrix ι ι ℂ` is exponentially asymptotically stable in discrete time if and
only if every `μ ∈ spectrum ℂ M` satisfies `‖μ‖ < 1`. -/
theorem isDiscreteExpStable_iff_forall_mem_spectrum_norm_lt_one [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    IsDiscreteExpStable M ↔ ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1 := by
  rw [isDiscreteExpStable_iff_spectralRadius_lt_one]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨fun _ _ hμ ↦ (hμ (isUnit_of_subsingleton _)).elim, fun _ ↦ by simp⟩
  · constructor
    · intro hsr μ hμ
      rw [spectralRadius_eq_of_unital] at hsr
      have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ⨆ k ∈ spectrum ℂ M, (‖k‖₊ : ℝ≥0∞) :=
        le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
      have hlt : (‖μ‖₊ : ℝ≥0∞) < 1 := hle.trans_lt hsr
      exact_mod_cast hlt
    · intro hall
      obtain ⟨μ, hμ_mem, hμ_sr⟩ := spectrum.exists_nnNorm_eq_spectralRadius M
      rw [← hμ_sr]
      exact_mod_cast hall μ hμ_mem

end DiscreteExpStability

end Matrix

namespace ODE

/-! ### Linear Discrete-Delay DDEs, Torus Feedback Family, and Characteristic Quasipolynomial -/

section LinearDelaySol

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- A trajectory `x : ℝ → ι → ℂ` is a classical global solution of the autonomous linear DDE
$x'(t) = A_0 x(t) + \sum_{k=1}^m A_k x(t - \tau_k)$ with instantaneous matrix `A₀`, delay
matrices `A : Fin m → Matrix ι ι ℂ`, and discrete delays `τ : Fin m → ℝ` if `x` has derivative
`A₀ *ᵥ x t + ∑ k, A k *ᵥ x (t - τ k)` at every `t : ℝ`. -/
def IsLinearDelaySol (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ)
    (x : ℝ → ι → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A₀ *ᵥ x t + ∑ k : Fin m, A k *ᵥ x (t - τ k)) t

/-- Definitional unfolding of `ODE.IsLinearDelaySol`. -/
theorem isLinearDelaySol_def (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ)
    (x : ℝ → ι → ℂ) :
    IsLinearDelaySol A₀ A τ x =
      (∀ t : ℝ, HasDerivAt x (A₀ *ᵥ x t + ∑ k : Fin m, A k *ᵥ x (t - τ k)) t) := by rfl

/-- Characterization of `ODE.IsLinearDelaySol`. -/
@[grind =]
theorem isLinearDelaySol_iff {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {τ : Fin m → ℝ}
    {x : ℝ → ι → ℂ} :
    IsLinearDelaySol A₀ A τ x ↔
      ∀ t : ℝ, HasDerivAt x (A₀ *ᵥ x t + ∑ k : Fin m, A k *ᵥ x (t - τ k)) t := by rfl

/-- The identically zero trajectory solves every linear discrete-delay DDE. -/
@[simp]
theorem isLinearDelaySol_zero (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) :
    IsLinearDelaySol A₀ A τ 0 := fun _ ↦ by simp

/-- Solutions of a linear discrete-delay DDE are closed under pointwise addition. -/
theorem IsLinearDelaySol.add {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {τ : Fin m → ℝ}
    {x y : ℝ → ι → ℂ} (hx : IsLinearDelaySol A₀ A τ x) (hy : IsLinearDelaySol A₀ A τ y) :
    IsLinearDelaySol A₀ A τ (x + y) := by
  intro t
  convert (hx t).add (hy t) using 1
  simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib]
  abel

/-- Solutions of a linear discrete-delay DDE are closed under negation. -/
theorem IsLinearDelaySol.neg {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {τ : Fin m → ℝ}
    {x : ℝ → ι → ℂ} (hx : IsLinearDelaySol A₀ A τ x) :
    IsLinearDelaySol A₀ A τ (-x) := by
  intro t
  convert (hx t).neg using 1
  simp only [Pi.neg_apply, Matrix.mulVec_neg, Finset.sum_neg_distrib]
  abel

/-- Solutions of a linear discrete-delay DDE are closed under subtraction. -/
theorem IsLinearDelaySol.sub {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {τ : Fin m → ℝ}
    {x y : ℝ → ι → ℂ} (hx : IsLinearDelaySol A₀ A τ x) (hy : IsLinearDelaySol A₀ A τ y) :
    IsLinearDelaySol A₀ A τ (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

/-- Solutions of a linear discrete-delay DDE are closed under complex scalar multiplication. -/
theorem IsLinearDelaySol.smul {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} {τ : Fin m → ℝ}
    {x : ℝ → ι → ℂ} (c : ℂ) (hx : IsLinearDelaySol A₀ A τ x) :
    IsLinearDelaySol A₀ A τ (c • x) := by
  intro t
  convert (hx t).const_smul c using 1
  simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_add, Finset.smul_sum]

end LinearDelaySol

section FeedbackMatrix

variable {ι : Type*} {m : ℕ}

/-- The torus-parametrized **feedback matrix** $S(\Phi) = A_0 + \sum_{k=1}^m e^{i\varphi_k} A_k$
associated with instantaneous matrix `A₀`, delay matrices `A : Fin m → Matrix ι ι ℂ`, and phase
vector `Φ : Fin m → Real.Angle`. -/
noncomputable def feedbackMatrix (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (Φ : Fin m → Real.Angle) : Matrix ι ι ℂ :=
  A₀ + ∑ k : Fin m, ((Φ k).toCircle : ℂ) • A k

/-- Definitional unfolding of `ODE.feedbackMatrix`. -/
theorem feedbackMatrix_def (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (Φ : Fin m → Real.Angle) :
    feedbackMatrix A₀ A Φ = A₀ + ∑ k : Fin m, ((Φ k).toCircle : ℂ) • A k := by rfl

/-- Entrywise evaluation of `ODE.feedbackMatrix`. -/
@[simp, grind =]
theorem feedbackMatrix_apply (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (Φ : Fin m → Real.Angle) (i j : ι) :
    feedbackMatrix A₀ A Φ i j = A₀ i j + ∑ k : Fin m, ((Φ k).toCircle : ℂ) * A k i j := by
  simp [feedbackMatrix, Matrix.sum_apply]

/-- At zero phase `Φ = 0`, `ODE.feedbackMatrix` equals the unshifted matrix sum `A₀ + ∑ k, A k`. -/
@[simp, grind =]
theorem feedbackMatrix_zero (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    feedbackMatrix A₀ A 0 = A₀ + ∑ k : Fin m, A k := by
  simp [feedbackMatrix]

/-- With `m = 0` delay terms, `ODE.feedbackMatrix` reduces to `A₀`. -/
@[simp, grind =]
theorem feedbackMatrix_fin_zero (A₀ : Matrix ι ι ℂ) (A : Fin 0 → Matrix ι ι ℂ)
    (Φ : Fin 0 → Real.Angle) :
    feedbackMatrix A₀ A Φ = A₀ := by
  simp [feedbackMatrix]

/-- With a single delay (`m = 1`), `ODE.feedbackMatrix` equals `A₀ + e^{i Φ 0} • A 0`. -/
@[grind =]
theorem feedbackMatrix_fin_one (A₀ : Matrix ι ι ℂ) (A : Fin 1 → Matrix ι ι ℂ)
    (Φ : Fin 1 → Real.Angle) :
    feedbackMatrix A₀ A Φ = A₀ + ((Φ 0).toCircle : ℂ) • A 0 := by
  simp [feedbackMatrix]

/-- **Diagonal torus shift identity for `ODE.feedbackMatrix`.** Translating every phase component
`Φ k` by a common angle `ψ` factors `e^{i ψ}` out of the delayed feedback sum:
$S(\Phi + \psi \mathbf{1}) = A_0 + e^{i\psi} \sum_{k=1}^m e^{i\varphi_k} A_k$. -/
theorem feedbackMatrix_add_const (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (Φ : Fin m → Real.Angle) (ψ : Real.Angle) :
    feedbackMatrix A₀ A (fun k ↦ Φ k + ψ) =
      A₀ + (ψ.toCircle : ℂ) • ∑ k : Fin m, ((Φ k).toCircle : ℂ) • A k := by
  rw [feedbackMatrix_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.Angle.toCircle_add, Circle.coe_mul, mul_comm, mul_smul]

end FeedbackMatrix

section CharacteristicQuasipolynomial

/-- The **characteristic matrix** $s I - A_0 - \sum_{k=1}^m e^{-s \tau_k} A_k$ of a linear
discrete-delay DDE at complex spectral parameter `s : ℂ`. -/
noncomputable def delayCharMatrix {ι : Type*} [DecidableEq ι] {m : ℕ}
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) (s : ℂ) : Matrix ι ι ℂ :=
  s • 1 - A₀ - ∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • A k

/-- Definitional unfolding of `ODE.delayCharMatrix`. -/
theorem delayCharMatrix_def {ι : Type*} [DecidableEq ι] {m : ℕ}
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) (s : ℂ) :
    delayCharMatrix A₀ A τ s =
      s • 1 - A₀ - ∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • A k := by rfl

/-- At `s = 0`, `ODE.delayCharMatrix` equals `-feedbackMatrix A₀ A 0` independently of the delays
`τ`. -/
@[simp, grind =]
theorem delayCharMatrix_zero_right {ι : Type*} [DecidableEq ι] {m : ℕ}
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) :
    delayCharMatrix A₀ A τ 0 = -feedbackMatrix A₀ A 0 := by
  simp [delayCharMatrix, feedbackMatrix, sub_eq_add_neg, add_comm]

/-- At zero delays `τ = 0`, `ODE.delayCharMatrix` reduces to the ODE characteristic pencil
`s • 1 - feedbackMatrix A₀ A 0`. -/
@[simp, grind =]
theorem delayCharMatrix_zero_delays {ι : Type*} [DecidableEq ι] {m : ℕ}
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (s : ℂ) :
    delayCharMatrix A₀ A 0 s = s • 1 - feedbackMatrix A₀ A 0 := by
  simp [delayCharMatrix, feedbackMatrix, sub_sub]

/-- With `m = 0` delay terms, `ODE.delayCharMatrix` reduces to `s • 1 - A₀`. -/
@[simp, grind =]
theorem delayCharMatrix_fin_zero {ι : Type*} [DecidableEq ι]
    (A₀ : Matrix ι ι ℂ) (A : Fin 0 → Matrix ι ι ℂ) (τ : Fin 0 → ℝ) (s : ℂ) :
    delayCharMatrix A₀ A τ s = s • 1 - A₀ := by
  simp [delayCharMatrix]

/-- **Imaginary-axis identity for `ODE.delayCharMatrix`.** Evaluating the characteristic matrix at
`s = Complex.I * ω` identifies it with the resolvent pencil of the feedback matrix at phases
`Φ k = (-ω * τ k : Real.Angle)`. -/
theorem delayCharMatrix_imag_eq {ι : Type*} [DecidableEq ι] {m : ℕ}
    (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) (ω : ℝ) :
    delayCharMatrix A₀ A τ (Complex.I * (ω : ℂ)) =
      (Complex.I * (ω : ℂ)) • 1 -
        feedbackMatrix A₀ A (fun k ↦ ((-ω * τ k : ℝ) : Real.Angle)) := by
  rw [delayCharMatrix_def, feedbackMatrix_def, sub_sub]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [Real.Angle.toCircle_coe, Circle.coe_exp]
  congr 1
  push_cast
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The **characteristic quasipolynomial**
$Q(s) = \det\bigl(s I - A_0 - \sum_{k=1}^m e^{-s \tau_k} A_k\bigr)$ of a linear discrete-delay
DDE. -/
noncomputable def delayCharQuasipoly (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (τ : Fin m → ℝ) (s : ℂ) : ℂ :=
  (delayCharMatrix A₀ A τ s).det

/-- Definitional unfolding of `ODE.delayCharQuasipoly`. -/
theorem delayCharQuasipoly_def (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (τ : Fin m → ℝ) (s : ℂ) :
    delayCharQuasipoly A₀ A τ s = (delayCharMatrix A₀ A τ s).det := by rfl

/-- At `s = 0`, `ODE.delayCharQuasipoly` equals `(-feedbackMatrix A₀ A 0).det` for every delay
vector `τ`. -/
@[simp, grind =]
theorem delayCharQuasipoly_zero_right (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (τ : Fin m → ℝ) :
    delayCharQuasipoly A₀ A τ 0 = (-feedbackMatrix A₀ A 0).det := by
  simp [delayCharQuasipoly]

/-- At zero delays `τ = 0`, `ODE.delayCharQuasipoly` equals `(s • 1 - feedbackMatrix A₀ A 0).det`.
-/
@[simp, grind =]
theorem delayCharQuasipoly_zero_delays (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (s : ℂ) :
    delayCharQuasipoly A₀ A 0 s = (s • 1 - feedbackMatrix A₀ A 0).det := by
  simp [delayCharQuasipoly]

/-- `s = 0` is a characteristic root (`delayCharQuasipoly A₀ A τ 0 = 0`) if and only if `S(0) =
feedbackMatrix A₀ A 0` is singular (`¬ IsUnit (feedbackMatrix A₀ A 0)`). -/
theorem delayCharQuasipoly_zero_eq_zero_iff (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (τ : Fin m → ℝ) :
    delayCharQuasipoly A₀ A τ 0 = 0 ↔ ¬ IsUnit (feedbackMatrix A₀ A 0) := by
  rw [delayCharQuasipoly_zero_right, ← IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- `s = 0` is a characteristic root (`delayCharQuasipoly A₀ A τ 0 = 0`) if and only if `0` lies in
`spectrum ℂ (feedbackMatrix A₀ A 0)`. -/
theorem delayCharQuasipoly_zero_eq_zero_iff_mem_spectrum (A₀ : Matrix ι ι ℂ)
    (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) :
    delayCharQuasipoly A₀ A τ 0 = 0 ↔ (0 : ℂ) ∈ spectrum ℂ (feedbackMatrix A₀ A 0) := by
  rw [delayCharQuasipoly_zero_eq_zero_iff, Matrix.zero_mem_spectrum_complex_iff_not_isUnit]

/-- For zero delays `τ = 0`, `s` is a root of `delayCharQuasipoly A₀ A 0` if and only if
`s ∈ spectrum ℂ (feedbackMatrix A₀ A 0)`. -/
theorem delayCharQuasipoly_zero_delays_eq_zero_iff (A₀ : Matrix ι ι ℂ)
    (A : Fin m → Matrix ι ι ℂ) (s : ℂ) :
    delayCharQuasipoly A₀ A 0 s = 0 ↔ s ∈ spectrum ℂ (feedbackMatrix A₀ A 0) := by
  rw [delayCharQuasipoly_zero_delays, Matrix.mem_spectrum_complex_iff_det_eq_zero]

/-- On the imaginary axis `s = Complex.I * ω`, `delayCharQuasipoly A₀ A τ (Complex.I * ω) = 0`
holds if and only if `Complex.I * ω` lies in the spectrum of the feedback matrix at phases
`Φ k = (-ω * τ k : Real.Angle)`. -/
theorem delayCharQuasipoly_imag_eq_zero_iff (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (τ : Fin m → ℝ) (ω : ℝ) :
    delayCharQuasipoly A₀ A τ (Complex.I * (ω : ℂ)) = 0 ↔
      Complex.I * (ω : ℂ) ∈
        spectrum ℂ (feedbackMatrix A₀ A (fun k ↦ ((-ω * τ k : ℝ) : Real.Angle))) := by
  rw [delayCharQuasipoly_def, delayCharMatrix_imag_eq, Matrix.mem_spectrum_complex_iff_det_eq_zero]

private lemma hasDerivAt_cexp_mul_ofReal (s : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (s * (r : ℂ))) (Complex.exp (s * (t : ℂ)) * s) t := by
  have hcast : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hlin : HasDerivAt (fun r : ℝ ↦ s * (r : ℂ)) s t := by
    simpa using hcast.const_mul s
  exact hlin.cexp

/-- **Exponential-ansatz characterization for linear discrete-delay DDEs.** For any spectral
parameter `s : ℂ` and vector `v : ι → ℂ`, the exponential mode `t ↦ Complex.exp (s * t) • v`
solves $x'(t) = A_0 x(t) + \sum_{k=1}^m A_k x(t - \tau_k)$ if and only if
`delayCharMatrix A₀ A τ s *ᵥ v = 0`. -/
theorem isLinearDelaySol_exp_iff (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ)
    (s : ℂ) (v : ι → ℂ) :
    IsLinearDelaySol A₀ A τ (fun t ↦ Complex.exp (s * (t : ℂ)) • v) ↔
      delayCharMatrix A₀ A τ s *ᵥ v = 0 := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ Complex.exp (s * (r : ℂ)) • v)
        (Complex.exp (s * (t : ℂ)) • (s • v)) t := by
    intro t
    simpa [mul_smul] using (hasDerivAt_cexp_mul_ofReal s t).smul_const v
  have hrhs : ∀ t : ℝ,
      A₀ *ᵥ (Complex.exp (s * (t : ℂ)) • v) +
        ∑ k : Fin m, A k *ᵥ (Complex.exp (s * ((t - τ k : ℝ) : ℂ)) • v) =
      Complex.exp (s * (t : ℂ)) •
        (A₀ *ᵥ v + ∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • (A k *ᵥ v)) := by
    intro t
    rw [Matrix.mulVec_smul, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (s * ((t - τ k : ℝ) : ℂ)) =
        Complex.exp (s * (t : ℂ)) * Complex.exp (-s * (τ k : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Matrix.mulVec_smul, hexp, mul_smul]
  have hchar : delayCharMatrix A₀ A τ s *ᵥ v =
      s • v - (A₀ *ᵥ v + ∑ k : Fin m, Complex.exp (-s * (τ k : ℂ)) • (A k *ᵥ v)) := by
    simp [delayCharMatrix, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, sub_sub]
  rw [isLinearDelaySol_iff, hchar, sub_eq_zero]
  constructor
  · intro hsol
    have heq := (hderiv 0).unique (hrhs 0 ▸ hsol 0)
    simpa using heq
  · intro heq t
    rw [hrhs t, ← heq]
    exact hderiv t

/-- **Characteristic-root bridge to nontrivial exponential DDE solutions.** A complex number `s` is
a root of `delayCharQuasipoly A₀ A τ` if and only if the linear discrete-delay DDE admits a
nontrivial exponential solution `t ↦ Complex.exp (s * t) • v` with `v ≠ 0`. -/
theorem delayCharQuasipoly_eq_zero_iff_exists_exp_sol (A₀ : Matrix ι ι ℂ)
    (A : Fin m → Matrix ι ι ℂ) (τ : Fin m → ℝ) (s : ℂ) :
    delayCharQuasipoly A₀ A τ s = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ IsLinearDelaySol A₀ A τ (fun t ↦ Complex.exp (s * (t : ℂ)) • v) := by
  rw [delayCharQuasipoly_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [isLinearDelaySol_exp_iff]

end CharacteristicQuasipolynomial

/-! ### Absolute Stability and Absolute Hyperbolicity -/

section AbsoluteStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The linear discrete-delay system $(A_0, A)$ is **absolutely stable** if for all nonnegative
delay vectors $\tau_k \ge 0$, every root $s \in \mathbb{C}$ of the characteristic quasipolynomial
`delayCharQuasipoly A₀ A τ` has strictly negative real part (`s.re < 0`). -/
def IsAbsolutelyStable (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) : Prop :=
  ∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) → ∀ s : ℂ, delayCharQuasipoly A₀ A τ s = 0 → s.re < 0

/-- Definitional unfolding of `ODE.IsAbsolutelyStable`. -/
theorem isAbsolutelyStable_def (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyStable A₀ A =
      (∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) →
        ∀ s : ℂ, delayCharQuasipoly A₀ A τ s = 0 → s.re < 0) := by rfl

/-- Characterization of `ODE.IsAbsolutelyStable`. -/
@[grind =]
theorem isAbsolutelyStable_iff {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} :
    IsAbsolutelyStable A₀ A ↔
      ∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) →
        ∀ s : ℂ, delayCharQuasipoly A₀ A τ s = 0 → s.re < 0 := by rfl

/-- The linear discrete-delay system $(A_0, A)$ is **absolutely hyperbolic** if for all nonnegative
delay vectors $\tau_k \ge 0$, every root $s \in \mathbb{C}$ of the characteristic quasipolynomial
`delayCharQuasipoly A₀ A τ` has nonzero real part (`s.re ≠ 0`). -/
def IsAbsolutelyHyperbolic (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) : Prop :=
  ∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) → ∀ s : ℂ, delayCharQuasipoly A₀ A τ s = 0 → s.re ≠ 0

/-- Definitional unfolding of `ODE.IsAbsolutelyHyperbolic`. -/
theorem isAbsolutelyHyperbolic_def (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ) :
    IsAbsolutelyHyperbolic A₀ A =
      (∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) →
        ∀ s : ℂ, delayCharQuasipoly A₀ A τ s = 0 → s.re ≠ 0) := by rfl

/-- Characterization of `ODE.IsAbsolutelyHyperbolic`. -/
@[grind =]
theorem isAbsolutelyHyperbolic_iff {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ} :
    IsAbsolutelyHyperbolic A₀ A ↔
      ∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) →
        ∀ s : ℂ, delayCharQuasipoly A₀ A τ s = 0 → s.re ≠ 0 := by rfl

/-- Every absolutely stable discrete-delay system is absolutely hyperbolic. -/
theorem IsAbsolutelyStable.isAbsolutelyHyperbolic {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    (h : IsAbsolutelyStable A₀ A) : IsAbsolutelyHyperbolic A₀ A :=
  fun τ hτ s hs ↦ (h τ hτ s hs).ne

/-- If $(A_0, A)$ is absolutely stable, then the zero-delay feedback matrix `feedbackMatrix A₀ A 0`
is Hurwitz. -/
theorem IsAbsolutelyStable.isHurwitz_feedbackMatrix_zero {A₀ : Matrix ι ι ℂ}
    {A : Fin m → Matrix ι ι ℂ} (h : IsAbsolutelyStable A₀ A) :
    Matrix.IsHurwitz (feedbackMatrix A₀ A 0) := by
  rw [Matrix.isHurwitz_iff]
  intro s hs
  exact h 0 (fun _ ↦ le_rfl) s ((delayCharQuasipoly_zero_delays_eq_zero_iff A₀ A s).2 hs)

/-- If $(A_0, A)$ is absolutely hyperbolic, then the zero-phase feedback matrix
`feedbackMatrix A₀ A 0` is nonsingular (`IsUnit`). -/
theorem IsAbsolutelyHyperbolic.isUnit_feedbackMatrix_zero {A₀ : Matrix ι ι ℂ}
    {A : Fin m → Matrix ι ι ℂ} (h : IsAbsolutelyHyperbolic A₀ A) :
    IsUnit (feedbackMatrix A₀ A 0) := by
  by_contra hnu
  have h0 : delayCharQuasipoly A₀ A 0 0 = 0 :=
    (delayCharQuasipoly_zero_eq_zero_iff A₀ A 0).2 hnu
  exact h 0 (fun _ ↦ le_rfl) 0 h0 Complex.zero_re

end AbsoluteStability

/-! ### Bridge to `PaperLib.Analysis.ODE.DelayStability` -/

section DelayStabilityBridge

/-- For a single real delay system `(A₀, A₁)` embedded in `ℂ`, `ODE.delayCharMatrix` coincides
up to sign with `_root_.ODE.delayCharMatrix`. -/
theorem delayCharMatrix_map_ofReal_singleDelay {ι : Type*} [DecidableEq ι]
    (A₀ A₁ : Matrix ι ι ℝ) (τ : ℝ) (s : ℂ) :
    delayCharMatrix (A₀.map (algebraMap ℝ ℂ)) (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ))
      (fun _ ↦ τ) s = -_root_.ODE.delayCharMatrix A₀ A₁ τ s := by
  rw [delayCharMatrix_def, _root_.ODE.delayCharMatrix_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  abel

/-- For a single real delay system `(A₀, A₁)` embedded in `ℂ`, `ODE.delayCharQuasipoly` differs
from `_root_.ODE.delayCharQuasipoly` by the sign factor `(-1 : ℂ) ^ Fintype.card ι`. -/
theorem delayCharQuasipoly_map_ofReal_singleDelay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ A₁ : Matrix ι ι ℝ) (τ : ℝ) (s : ℂ) :
    delayCharQuasipoly (A₀.map (algebraMap ℝ ℂ)) (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ))
      (fun _ ↦ τ) s =
      (-1 : ℂ) ^ Fintype.card ι * _root_.ODE.delayCharQuasipoly A₀ A₁ τ s := by
  rw [delayCharQuasipoly_def, _root_.ODE.delayCharQuasipoly_def,
    delayCharMatrix_map_ofReal_singleDelay, Matrix.det_neg]

/-- Zero-locus equivalence between `ODE.delayCharQuasipoly` and `_root_.ODE.delayCharQuasipoly`
for a single real delay system `(A₀, A₁)` embedded in `ℂ`. -/
theorem delayCharQuasipoly_map_ofReal_singleDelay_eq_zero_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A₀ A₁ : Matrix ι ι ℝ) (τ : ℝ) (s : ℂ) :
    delayCharQuasipoly (A₀.map (algebraMap ℝ ℂ)) (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ))
      (fun _ ↦ τ) s = 0 ↔ _root_.ODE.delayCharQuasipoly A₀ A₁ τ s = 0 := by
  rw [delayCharQuasipoly_map_ofReal_singleDelay, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num))]

/-- Equivalence between `_root_.ODE.IsDelayAsympStable` and left-half-plane roots of
`ODE.delayCharQuasipoly` for a single real delay system `(A₀, A₁)`. -/
theorem isDelayAsympStable_iff_delayCharQuasipoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ A₁ : Matrix ι ι ℝ) (τ : ℝ) :
    _root_.ODE.IsDelayAsympStable A₀ A₁ τ ↔
      ∀ s : ℂ, delayCharQuasipoly (A₀.map (algebraMap ℝ ℂ))
        (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ)) (fun _ ↦ τ) s = 0 → s.re < 0 := by
  rw [_root_.ODE.isDelayAsympStable_iff]
  simp only [delayCharQuasipoly_map_ofReal_singleDelay_eq_zero_iff]

/-- Equivalence between `ODE.IsAbsolutelyStable` for a single real delay system `(A₀, A₁)`
embedded in `ℂ` and `_root_.ODE.IsDelayIndepStable A₀ A₁`. -/
theorem isAbsolutelyStable_map_ofReal_singleDelay_iff_isDelayIndepStable {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A₀ A₁ : Matrix ι ι ℝ) :
    IsAbsolutelyStable (A₀.map (algebraMap ℝ ℂ)) (fun _ : Fin 1 ↦ A₁.map (algebraMap ℝ ℂ)) ↔
      _root_.ODE.IsDelayIndepStable A₀ A₁ := by
  rw [isAbsolutelyStable_iff, _root_.ODE.isDelayIndepStable_iff]
  constructor
  · intro h τ hτ
    rw [isDelayAsympStable_iff_delayCharQuasipoly]
    exact h (fun _ ↦ τ) (fun _ ↦ hτ)
  · intro h τ hτ
    have hτ_eq : τ = fun _ : Fin 1 ↦ τ 0 := funext fun k ↦ by rw [Fin.eq_zero k]
    rw [hτ_eq]
    exact (isDelayAsympStable_iff_delayCharQuasipoly A₀ A₁ (τ 0)).1 (h (τ 0) (hτ 0))

end DelayStabilityBridge

/-! ### Hierarchical Time-Delays -/

section HierarchicalDelays

variable {m : ℕ}

/-- A coefficient tuple `ν : Fin m → ℝ` is a **hierarchical delay scale** at small parameter `ε`
(representing 1-indexed $\tau_1 = \varepsilon^{-1}$ and $\tau_k = \nu_k \varepsilon^{-k}$ with
$\nu_k \in [1, 1 + \varepsilon^{k-1})$ for $k = 2, \dots, m$) if `ν k = 1` when `k.val = 0` and
`ν k ∈ Set.Ico 1 (1 + ε ^ k.val)` when `0 < k.val`. -/
def IsHierarchicalScale (ε : ℝ) (ν : Fin m → ℝ) : Prop :=
  (∀ k : Fin m, k.val = 0 → ν k = 1) ∧
    (∀ k : Fin m, 0 < k.val → ν k ∈ Set.Ico (1 : ℝ) (1 + ε ^ k.val))

/-- Definitional unfolding of `ODE.IsHierarchicalScale`. -/
theorem isHierarchicalScale_def (ε : ℝ) (ν : Fin m → ℝ) :
    IsHierarchicalScale ε ν =
      ((∀ k : Fin m, k.val = 0 → ν k = 1) ∧
        (∀ k : Fin m, 0 < k.val → ν k ∈ Set.Ico (1 : ℝ) (1 + ε ^ k.val))) := by rfl

/-- Characterization of `ODE.IsHierarchicalScale`. -/
@[grind =]
theorem isHierarchicalScale_iff {ε : ℝ} {ν : Fin m → ℝ} :
    IsHierarchicalScale ε ν ↔
      (∀ k : Fin m, k.val = 0 → ν k = 1) ∧
        (∀ k : Fin m, 0 < k.val → ν k ∈ Set.Ico (1 : ℝ) (1 + ε ^ k.val)) := by rfl

/-- At index `k.val = 0` (1-indexed $k = 1$), a hierarchical scale satisfies `ν k = 1`. -/
theorem IsHierarchicalScale.apply_zero {ε : ℝ} {ν : Fin m → ℝ} (h : IsHierarchicalScale ε ν)
    (k : Fin m) (hk : k.val = 0) : ν k = 1 :=
  h.1 k hk

/-- Every component of a hierarchical scale satisfies `1 ≤ ν k`. -/
theorem IsHierarchicalScale.one_le {ε : ℝ} {ν : Fin m → ℝ} (h : IsHierarchicalScale ε ν)
    (k : Fin m) : 1 ≤ ν k := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [h.1 k hk0]
  · exact (h.2 k hkpos).1

/-- Every component of a hierarchical scale is strictly positive (`0 < ν k`). -/
theorem IsHierarchicalScale.pos {ε : ℝ} {ν : Fin m → ℝ} (h : IsHierarchicalScale ε ν)
    (k : Fin m) : 0 < ν k :=
  zero_lt_one.trans_le (h.one_le k)

/-- For `0 < k.val`, a hierarchical scale satisfies `ν k < 1 + ε ^ k.val`. -/
theorem IsHierarchicalScale.lt_one_add_pow {ε : ℝ} {ν : Fin m → ℝ} (h : IsHierarchicalScale ε ν)
    {k : Fin m} (hk : 0 < k.val) : ν k < 1 + ε ^ k.val :=
  (h.2 k hk).2

/-- For every `ε > 0`, the constant unit scale `fun _ ↦ 1` satisfies `ODE.IsHierarchicalScale`. -/
theorem isHierarchicalScale_const_one {ε : ℝ} (hε : 0 < ε) :
    IsHierarchicalScale ε (fun _ : Fin m ↦ (1 : ℝ)) :=
  ⟨fun _ _ ↦ rfl, fun k _ ↦ ⟨le_rfl, lt_add_of_pos_right 1 (pow_pos hε k.val)⟩⟩

/-- The **hierarchical delay vector** $\tau_k = \nu_k \varepsilon^{-(k+1)}$ indexed by
0-based `k : Fin m` (corresponding to 1-indexed $k' = k + 1 \in \{1, \dots, m\}$). -/
noncomputable def hierarchicalDelay (ε : ℝ) (ν : Fin m → ℝ) (k : Fin m) : ℝ :=
  ν k * (ε ^ (k.val + 1))⁻¹

/-- Definitional unfolding of `ODE.hierarchicalDelay`. -/
theorem hierarchicalDelay_def (ε : ℝ) (ν : Fin m → ℝ) :
    hierarchicalDelay ε ν = fun k : Fin m ↦ ν k * (ε ^ (k.val + 1))⁻¹ := by rfl

/-- Componentwise evaluation of `ODE.hierarchicalDelay`. -/
@[simp, grind =]
theorem hierarchicalDelay_apply (ε : ℝ) (ν : Fin m → ℝ) (k : Fin m) :
    hierarchicalDelay ε ν k = ν k * (ε ^ (k.val + 1))⁻¹ := by rfl

/-- Under `IsHierarchicalScale ε ν`, any index with `k.val = 0` has delay `ε⁻¹` ($\tau_1 =
\varepsilon^{-1}$). -/
theorem IsHierarchicalScale.hierarchicalDelay_eq_inv {ε : ℝ} {ν : Fin m → ℝ}
    (h : IsHierarchicalScale ε ν) {k : Fin m} (hk : k.val = 0) :
    hierarchicalDelay ε ν k = ε⁻¹ := by
  rw [hierarchicalDelay_apply, h.apply_zero k hk, hk, zero_add, pow_one, one_mul]

/-- Under `IsHierarchicalScale ε ν`, the first delay (`0 : Fin (n + 1)`) equals `ε⁻¹`. -/
theorem hierarchicalDelay_zero {n : ℕ} {ε : ℝ} {ν : Fin (n + 1) → ℝ}
    (h : IsHierarchicalScale ε ν) :
    hierarchicalDelay ε ν 0 = ε⁻¹ :=
  h.hierarchicalDelay_eq_inv rfl

/-- For `0 < ε` and `IsHierarchicalScale ε ν`, every hierarchical delay is strictly positive. -/
theorem IsHierarchicalScale.hierarchicalDelay_pos {ε : ℝ} {ν : Fin m → ℝ}
    (h : IsHierarchicalScale ε ν) (hε : 0 < ε) (k : Fin m) :
    0 < hierarchicalDelay ε ν k :=
  mul_pos (h.pos k) (inv_pos.2 (pow_pos hε (k.val + 1)))

/-- For `0 ≤ ε` and `IsHierarchicalScale ε ν`, every hierarchical delay is nonnegative. -/
theorem IsHierarchicalScale.hierarchicalDelay_nonneg {ε : ℝ} {ν : Fin m → ℝ}
    (h : IsHierarchicalScale ε ν) (hε : 0 ≤ ε) (k : Fin m) :
    0 ≤ hierarchicalDelay ε ν k :=
  mul_nonneg (h.pos k).le (inv_nonneg.2 (pow_nonneg hε (k.val + 1)))

/-- **Consecutive hierarchical delay ratio identity.** For any `0 < ε`, the ratio of consecutive
hierarchical delays satisfies $\tau_j / \tau_{j+1} = \varepsilon (\nu_j / \nu_{j+1})$. -/
theorem hierarchicalDelay_div_succ {ε : ℝ} (hε : 0 < ε) (ν : Fin m → ℝ) {j : ℕ}
    (hj : j < m) (hj' : j + 1 < m) :
    hierarchicalDelay ε ν ⟨j, hj⟩ / hierarchicalDelay ε ν ⟨j + 1, hj'⟩ =
      ε * (ν ⟨j, hj⟩ / ν ⟨j + 1, hj'⟩) := by
  rw [hierarchicalDelay_apply, hierarchicalDelay_apply]
  have hpow_ne : ε ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hε.ne'
  have hinv : (ε ^ (j + 1))⁻¹ / (ε ^ (j + 1 + 1))⁻¹ = ε := by
    rw [pow_succ ε (j + 1), mul_inv, div_mul_eq_div_div, div_self (inv_ne_zero hpow_ne), one_div,
      inv_inv]
  rw [mul_div_mul_comm, hinv, mul_comm]

end HierarchicalDelays

/-! ### Extended Singular Matrix, Asymptotic Continuous Spectrum, and Hierarchical Spectral Sets -/

section AsymptoticSpectra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **extended singular map matrix** $(i\omega I - A_0)^{-1} (e^{i\varphi} A_1)$ governing the
large-delay discrete dynamical system associated with a single-delay DDE. -/
noncomputable def extendedSingularMatrix (A₀ A₁ : Matrix ι ι ℂ) (ω : ℝ) (φ : Real.Angle) :
    Matrix ι ι ℂ :=
  ((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * ((φ.toCircle : ℂ) • A₁)

/-- Definitional unfolding of `ODE.extendedSingularMatrix`. -/
theorem extendedSingularMatrix_def (A₀ A₁ : Matrix ι ι ℂ) (ω : ℝ) (φ : Real.Angle) :
    extendedSingularMatrix A₀ A₁ ω φ =
      ((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * ((φ.toCircle : ℂ) • A₁) := by rfl

/-- At zero phase `φ = 0`, `ODE.extendedSingularMatrix` reduces to
`((Complex.I * ω) • 1 - A₀)⁻¹ * A₁`. -/
@[simp, grind =]
theorem extendedSingularMatrix_zero_angle (A₀ A₁ : Matrix ι ι ℂ) (ω : ℝ) :
    extendedSingularMatrix A₀ A₁ ω 0 = ((Complex.I * (ω : ℂ)) • 1 - A₀)⁻¹ * A₁ := by
  simp [extendedSingularMatrix]

/-- At zero frequency `ω = 0`, `ODE.extendedSingularMatrix` reduces to
`(-A₀)⁻¹ * (e^{i φ} • A₁)`. -/
@[simp, grind =]
theorem extendedSingularMatrix_zero_freq (A₀ A₁ : Matrix ι ι ℂ) (φ : Real.Angle) :
    extendedSingularMatrix A₀ A₁ 0 φ = (-A₀)⁻¹ * ((φ.toCircle : ℂ) • A₁) := by
  simp [extendedSingularMatrix]

/-- Phase-factorization identity `extendedSingularMatrix A₀ A₁ ω φ = e^{i φ} •
extendedSingularMatrix A₀ A₁ ω 0`. -/
theorem extendedSingularMatrix_eq_smul_zero_angle (A₀ A₁ : Matrix ι ι ℂ) (ω : ℝ)
    (φ : Real.Angle) :
    extendedSingularMatrix A₀ A₁ ω φ =
      (φ.toCircle : ℂ) • extendedSingularMatrix A₀ A₁ ω 0 := by
  rw [extendedSingularMatrix_def, extendedSingularMatrix_zero_angle, Algebra.mul_smul_comm]

/-- At `ω = 0` and `φ = 0`, `ODE.extendedSingularMatrix A₀ A₁ 0 0` equals `-A₀⁻¹ * A₁` (recovers
the classical singular map matrix $-A_0^{-1} A_1$). -/
theorem extendedSingularMatrix_zero_zero (A₀ A₁ : Matrix ι ι ℂ) :
    extendedSingularMatrix A₀ A₁ 0 0 = -A₀⁻¹ * A₁ := by
  have hinv : (-A₀)⁻¹ = -A₀⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
    by_cases hA₀ : IsUnit A₀
    · obtain ⟨u, rfl⟩ := hA₀
      have hneg : (-↑u : Matrix ι ι ℂ) = ↑(-u) := (Units.val_neg u).symm
      have hun : (-u)⁻¹ = -u⁻¹ := inv_eq_of_mul_eq_one_right (by simp)
      rw [hneg, Ring.inverse_unit, Ring.inverse_unit, hun, Units.val_neg]
    · have hneg : ¬ IsUnit (-A₀) := by rwa [IsUnit.neg_iff]
      rw [Ring.inverse_non_unit _ hneg, Ring.inverse_non_unit _ hA₀, neg_zero]
  rw [extendedSingularMatrix_zero_angle]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_sub, hinv]

/-- The **asymptotic continuous spectrum** of a single-delay system $(A_0, A_1)$ at delay scale
`τ : ℝ`, consisting of all points $(-\ln |Y|) / \tau + i\omega$ where $Y \in \mathbb{C} \setminus
\{0\}$ solves the spectral polynomial $\det(i\omega I - A_0 - Y A_1) = 0$. -/
def asymptoticContinuousSpectrum (A₀ A₁ : Matrix ι ι ℂ) (τ : ℝ) : Set ℂ :=
  {z : ℂ | ∃ ω : ℝ, ∃ Y : ℂ, Y ≠ 0 ∧
    ((Complex.I * (ω : ℂ)) • 1 - A₀ - Y • A₁).det = 0 ∧
    z = (((-Real.log ‖Y‖) / τ : ℝ) : ℂ) + Complex.I * (ω : ℂ)}

/-- Definitional unfolding of `ODE.asymptoticContinuousSpectrum`. -/
theorem asymptoticContinuousSpectrum_def (A₀ A₁ : Matrix ι ι ℂ) (τ : ℝ) :
    asymptoticContinuousSpectrum A₀ A₁ τ =
      {z : ℂ | ∃ ω : ℝ, ∃ Y : ℂ, Y ≠ 0 ∧
        ((Complex.I * (ω : ℂ)) • 1 - A₀ - Y • A₁).det = 0 ∧
        z = (((-Real.log ‖Y‖) / τ : ℝ) : ℂ) + Complex.I * (ω : ℂ)} := by rfl

/-- Membership characterization for `ODE.asymptoticContinuousSpectrum`. -/
@[simp, grind =]
theorem mem_asymptoticContinuousSpectrum_iff {A₀ A₁ : Matrix ι ι ℂ} {τ : ℝ} {z : ℂ} :
    z ∈ asymptoticContinuousSpectrum A₀ A₁ τ ↔
      ∃ ω : ℝ, ∃ Y : ℂ, Y ≠ 0 ∧
        ((Complex.I * (ω : ℂ)) • 1 - A₀ - Y • A₁).det = 0 ∧
        z = (((-Real.log ‖Y‖) / τ : ℝ) : ℂ) + Complex.I * (ω : ℂ) := by rfl

/-- The **hierarchical asymptotic spectral set** at timescale level `k : Fin m` and small parameter
`ε : ℝ` for a multi-delay system $(A_0, A)$, consisting of all points
$(-\ln |Y|) \varepsilon^{k+1} + i\omega$ where $Y \in \mathbb{C} \setminus \{0\}$ solves the
level-`k` spectral polynomial
$\det\bigl(i\omega I - A_0 - \sum_{l < k} e^{i\varphi_l} A_l - Y A_k\bigr) = 0$ for some phase
vector $\Phi \in \mathbb{T}^m$. -/
def hierarchicalSpectralSet {m : ℕ} (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (ε : ℝ) (k : Fin m) : Set ℂ :=
  {z : ℂ | ∃ (ω : ℝ) (Φ : Fin m → Real.Angle) (Y : ℂ), Y ≠ 0 ∧
    ((Complex.I * (ω : ℂ)) • 1 - A₀ -
      (∑ l ∈ Finset.univ.filter (· < k), ((Φ l).toCircle : ℂ) • A l) -
      Y • A k).det = 0 ∧
    z = (((-Real.log ‖Y‖) * ε ^ (k.val + 1) : ℝ) : ℂ) + Complex.I * (ω : ℂ)}

/-- Definitional unfolding of `ODE.hierarchicalSpectralSet`. -/
theorem hierarchicalSpectralSet_def {m : ℕ} (A₀ : Matrix ι ι ℂ) (A : Fin m → Matrix ι ι ℂ)
    (ε : ℝ) (k : Fin m) :
    hierarchicalSpectralSet A₀ A ε k =
      {z : ℂ | ∃ (ω : ℝ) (Φ : Fin m → Real.Angle) (Y : ℂ), Y ≠ 0 ∧
        ((Complex.I * (ω : ℂ)) • 1 - A₀ -
          (∑ l ∈ Finset.univ.filter (· < k), ((Φ l).toCircle : ℂ) • A l) -
          Y • A k).det = 0 ∧
        z = (((-Real.log ‖Y‖) * ε ^ (k.val + 1) : ℝ) : ℂ) + Complex.I * (ω : ℂ)} := by rfl

/-- Membership characterization for `ODE.hierarchicalSpectralSet`. -/
@[simp, grind =]
theorem mem_hierarchicalSpectralSet_iff {m : ℕ} {A₀ : Matrix ι ι ℂ} {A : Fin m → Matrix ι ι ℂ}
    {ε : ℝ} {k : Fin m} {z : ℂ} :
    z ∈ hierarchicalSpectralSet A₀ A ε k ↔
      ∃ (ω : ℝ) (Φ : Fin m → Real.Angle) (Y : ℂ), Y ≠ 0 ∧
        ((Complex.I * (ω : ℂ)) • 1 - A₀ -
          (∑ l ∈ Finset.univ.filter (· < k), ((Φ l).toCircle : ℂ) • A l) -
          Y • A k).det = 0 ∧
        z = (((-Real.log ‖Y‖) * ε ^ (k.val + 1) : ℝ) : ℂ) + Complex.I * (ω : ℂ) := by rfl

/-- **Single-delay compatibility of `ODE.hierarchicalSpectralSet`.** When `m = 1` and `k = 0`, the
hierarchical spectral set at parameter `ε` coincides with the single-delay asymptotic continuous
spectrum `asymptoticContinuousSpectrum A₀ (A 0) ε⁻¹`. -/
theorem hierarchicalSpectralSet_fin_one (A₀ : Matrix ι ι ℂ) (A : Fin 1 → Matrix ι ι ℂ) (ε : ℝ) :
    hierarchicalSpectralSet A₀ A ε 0 = asymptoticContinuousSpectrum A₀ (A 0) ε⁻¹ := by
  ext z
  have hempty : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by
    ext l
    simp
  simp only [mem_hierarchicalSpectralSet_iff, mem_asymptoticContinuousSpectrum_iff, hempty,
    Finset.sum_empty, sub_zero, Fin.val_zero, zero_add, pow_one, div_inv_eq_mul]
  exact ⟨fun ⟨ω, _, Y, hY⟩ ↦ ⟨ω, Y, hY⟩, fun ⟨ω, Y, hY⟩ ↦ ⟨ω, 0, Y, hY⟩⟩

/-- Symmetric single-delay compatibility: for any delay `τ : ℝ`,
`asymptoticContinuousSpectrum A₀ A₁ τ` coincides with
`hierarchicalSpectralSet A₀ (fun _ : Fin 1 ↦ A₁) τ⁻¹ 0`. -/
theorem asymptoticContinuousSpectrum_eq_hierarchicalSpectralSet (A₀ A₁ : Matrix ι ι ℂ) (τ : ℝ) :
    asymptoticContinuousSpectrum A₀ A₁ τ =
      hierarchicalSpectralSet A₀ (fun _ : Fin 1 ↦ A₁) τ⁻¹ 0 := by
  rw [hierarchicalSpectralSet_fin_one, inv_inv]

end AsymptoticSpectra

/-! ### Scalar Discrete-Delay Specialization -/

section ScalarDDE

/-- Embedding of a complex scalar `a : ℂ` as a `1 × 1` complex matrix `Matrix (Fin 1) (Fin 1) ℂ`.
-/
def scalarMatrix (a : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ a

/-- Definitional unfolding of `ODE.scalarMatrix`. -/
theorem scalarMatrix_def (a : ℂ) :
    scalarMatrix a = Matrix.of fun (_ _ : Fin 1) ↦ a := by rfl

/-- Entrywise evaluation of `ODE.scalarMatrix`. -/
@[simp, grind =]
theorem scalarMatrix_apply (a : ℂ) (i j : Fin 1) :
    scalarMatrix a i j = a := by rfl

/-- The determinant of `scalarMatrix a` is `a`. -/
@[grind =]
theorem det_scalarMatrix (a : ℂ) : (scalarMatrix a).det = a := by
  simp

/-- `scalarMatrix a` is invertible (`IsUnit`) if and only if `a ≠ 0`. -/
@[simp, grind =]
theorem isUnit_scalarMatrix_iff {a : ℂ} : IsUnit (scalarMatrix a) ↔ a ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_scalarMatrix, isUnit_iff_ne_zero]

/-- The complex spectrum of `scalarMatrix a` is the singleton `{a}`. -/
@[simp, grind =]
theorem spectrum_scalarMatrix (a : ℂ) : spectrum ℂ (scalarMatrix a) = {a} := by
  ext s
  rw [Matrix.mem_spectrum_complex_iff_det_eq_zero, Set.mem_singleton_iff]
  have hsub : s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - scalarMatrix a = scalarMatrix (s - a) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  rw [hsub, det_scalarMatrix, sub_eq_zero]

/-- `scalarMatrix a` is Hurwitz if and only if `a.re < 0`. -/
@[simp, grind =]
theorem isHurwitz_scalarMatrix_iff {a : ℂ} : Matrix.IsHurwitz (scalarMatrix a) ↔ a.re < 0 := by
  simp [Matrix.isHurwitz_iff]

/-- `scalarMatrix a` is almost Hurwitz if and only if `a ≠ 0 → a.re < 0`. -/
@[simp, grind =]
theorem isAlmostHurwitz_scalarMatrix_iff {a : ℂ} :
    Matrix.IsAlmostHurwitz (scalarMatrix a) ↔ (a ≠ 0 → a.re < 0) := by
  simp [Matrix.isAlmostHurwitz_iff]

/-- On `1 × 1` scalar matrices, `ODE.feedbackMatrix` evaluates to
`scalarMatrix (a₀ + ∑ k, e^{i Φ k} * a k)`. -/
@[simp]
theorem feedbackMatrix_scalarMatrix {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) (Φ : Fin m → Real.Angle) :
    feedbackMatrix (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k)) Φ =
      scalarMatrix (a₀ + ∑ k : Fin m, ((Φ k).toCircle : ℂ) * a k) := by
  ext i j
  simp

/-- On `1 × 1` scalar matrices, `ODE.delayCharMatrix` evaluates to
`scalarMatrix (s - a₀ - ∑ k, a k * exp (-s * τ k))`. -/
@[simp]
theorem delayCharMatrix_scalarMatrix {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) (τ : Fin m → ℝ) (s : ℂ) :
    delayCharMatrix (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k)) τ s =
      scalarMatrix (s - a₀ - ∑ k : Fin m, a k * Complex.exp (-s * (τ k : ℂ))) := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp [delayCharMatrix, Matrix.sum_apply, mul_comm]

/-- On `1 × 1` scalar matrices, `ODE.delayCharQuasipoly` evaluates to the scalar characteristic
quasipolynomial $s - a_0 - \sum_{k=1}^m a_k e^{-s \tau_k}$. -/
@[simp]
theorem delayCharQuasipoly_scalarMatrix {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) (τ : Fin m → ℝ)
    (s : ℂ) :
    delayCharQuasipoly (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k)) τ s =
      s - a₀ - ∑ k : Fin m, a k * Complex.exp (-s * (τ k : ℂ)) := by
  rw [delayCharQuasipoly_def, delayCharMatrix_scalarMatrix, det_scalarMatrix]

/-- **Absolute stability for scalar linear discrete-delay DDEs**
$\dot{x}(t) = a_0 x(t) + \sum_{k=1}^m a_k x(t - \tau_k)$, defined as `ODE.IsAbsolutelyStable` of
the associated `1 × 1` matrix system. -/
def IsScalarAbsolutelyStable {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) : Prop :=
  IsAbsolutelyStable (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k))

/-- Definitional unfolding of `ODE.IsScalarAbsolutelyStable`. -/
theorem isScalarAbsolutelyStable_def {m : ℕ} (a₀ : ℂ) (a : Fin m → ℂ) :
    IsScalarAbsolutelyStable a₀ a =
      IsAbsolutelyStable (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k)) := by rfl

/-- Equivalence between `ODE.IsScalarAbsolutelyStable` and `1 × 1` matrix `ODE.IsAbsolutelyStable`.
-/
@[simp, grind =]
theorem isScalarAbsolutelyStable_iff {m : ℕ} {a₀ : ℂ} {a : Fin m → ℂ} :
    IsScalarAbsolutelyStable a₀ a ↔
      IsAbsolutelyStable (scalarMatrix a₀) (fun k ↦ scalarMatrix (a k)) := by rfl

/-- **Scalar characteristic-root characterization of `ODE.IsScalarAbsolutelyStable`.** A scalar DDE
with coefficients `(a₀, a)` is absolutely stable if and only if for all nonnegative delays
`τ k ≥ 0`, every complex root `s` of $s - a_0 - \sum_{k=1}^m a_k e^{-s \tau_k} = 0$ satisfies
`s.re < 0`. -/
theorem isScalarAbsolutelyStable_iff_forall_roots {m : ℕ} {a₀ : ℂ} {a : Fin m → ℂ} :
    IsScalarAbsolutelyStable a₀ a ↔
      ∀ τ : Fin m → ℝ, (∀ k, 0 ≤ τ k) →
        ∀ s : ℂ, s - a₀ - ∑ k : Fin m, a k * Complex.exp (-s * (τ k : ℂ)) = 0 → s.re < 0 := by
  rw [isScalarAbsolutelyStable_iff, isAbsolutelyStable_iff]
  simp only [delayCharQuasipoly_scalarMatrix]

end ScalarDDE

end ODE

end Papers.arxiv_2103_11670
