module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Jonas Sjöstrand, Ferdi Aryasetiawan,
   "Magnon-phonon coupling from a crossing symmetric screened interaction", arXiv:2111.00908
   (v1), https://arxiv.org/abs/2111.00908. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2111_00908.Propagators
public import TauCeti.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Schwinger Functional-Derivative Formalism and Four-Point Field Jacobians

Formal many-body Schwinger functional-derivative theory in imaginary time and Dyson resolvent /
four-point Fréchet Jacobian calculus for Sjöstrand and Aryasetiawan (`arXiv:2111.00908v1`,
Sec. II.C and Jacobian foundations for Sec. II.D-II.F). All results in this module are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.00908».fockExp`, `diracAnnihilate`, `diracCreate`,
  `neg_deriv_diracAnnihilate`, `diracAnnihilate_comm_grandCanonicalHamiltonian`: finite-mode
  Fock-space operator exponential, imaginary-time Dirac-picture creation and annihilation
  operators, and the Heisenberg equation of motion.
* `Papers.«arxiv-2111.00908».timeOrderFermion`, `thermalGreenFreeSource`,
  `thermalGreenFreeSource_jump`, `thermalGreenFreeSource_sub_beta`,
  `neg_deriv_thermalGreenFreeSource_eq`: imaginary-time fermionic Green's function, equal-time
  canonical jump discontinuity, KMS $\beta$-antiperiodicity, and smooth equation of motion.
* `Papers.«arxiv-2111.00908».schwingerGreen`, `schwingerSourceExp`, `schwinger_twoParticle_eq`,
  `schwinger_twoParticle_sourceExp_zero`: Schwinger source functional variation of the Green's
  function into disconnected and functional-derivative parts, instantiated at zero source.
* `Papers.«arxiv-2111.00908».greenOfTotalField`, `totalField`, `jacobianFourPoint`,
  `jacobianFourPoint_comp`: Dyson resolvent, total field decomposition, and four-point Fréchet
  Jacobian chain-rule calculus.

## Source correspondence

* `arXiv:2111.00908v1`, Sec. II.C (`\label{secc2}`): imaginary-time Green's function
  `\label{eqG}`, Schwinger source `\label{eqSa}`, Heisenberg equation `\label{heis}`, equation of
  motion `\label{eqomm}`, instantaneous interaction `\label{eqv0}`, two-particle Schwinger
  functional identity `\label{eqG2}`, total field `\label{fields}`, and induced field
  `\label{inducedfield}`.

-/

public section

namespace Papers.arxiv_2111_00908

open Matrix Complex
open scoped Matrix.Norms.Operator

/-! ### 1. Fock-Space Dirac Picture, Thermal Green's Function, and Schwinger Variation -/

/-- Operator exponential $\exp(\hat{A})$ on the finite-dimensional fermionic Fock space
`FockState I`, transported from `NormedSpace.exp` on continuous linear endomorphisms. -/
noncomputable def fockExp {I : Type*} [Fintype I]
    (A : Module.End ℂ (FockState I)) : Module.End ℂ (FockState I) :=
  (NormedSpace.exp (LinearMap.toContinuousLinearMap A)).toLinearMap

theorem fockExp_def {I : Type*} [Fintype I]
    (A : Module.End ℂ (FockState I)) :
    fockExp A = (NormedSpace.exp (LinearMap.toContinuousLinearMap A)).toLinearMap :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_fockExp {I : Type*} [Fintype I]
    (A : Module.End ℂ (FockState I)) :
    LinearMap.toContinuousLinearMap (fockExp A) =
      NormedSpace.exp (LinearMap.toContinuousLinearMap A) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

@[simp]
theorem fockExp_zero {I : Type*} [Fintype I] :
    fockExp (0 : Module.End ℂ (FockState I)) = 1 :=
  LinearMap.ext fun ψ ↦ by simp [fockExp_def, NormedSpace.exp_zero]

/-- Exponential addition law $\exp(\hat{A} + \hat{B}) = \exp(\hat{A}) \exp(\hat{B})$ for
commuting Fock-space operators. -/
theorem fockExp_add_of_commute {I : Type*} [Fintype I]
    {A B : Module.End ℂ (FockState I)} (hAB : Commute A B) :
    fockExp (A + B) = fockExp A * fockExp B := by
  let +nondep : NormedAlgebra ℚ (FockState I →L[ℂ] FockState I) :=
    .restrictScalars ℚ ℂ (FockState I →L[ℂ] FockState I)
  have hcomm : Commute (LinearMap.toContinuousLinearMap A) (LinearMap.toContinuousLinearMap B) :=
    ContinuousLinearMap.ext fun ψ ↦ DFunLike.congr_fun hAB ψ
  refine LinearMap.ext fun ψ ↦ ?_
  change NormedSpace.exp (LinearMap.toContinuousLinearMap A + LinearMap.toContinuousLinearMap B) ψ =
    (NormedSpace.exp (LinearMap.toContinuousLinearMap A) *
      NormedSpace.exp (LinearMap.toContinuousLinearMap B)) ψ
  rw [NormedSpace.exp_add_of_commute hcomm]

/-- One-parameter subgroup law $\exp((s + t)\hat{K}) = \exp(s\hat{K}) \exp(t\hat{K})$. -/
theorem fockExp_add_smul {I : Type*} [Fintype I]
    (s t : ℝ) (K : Module.End ℂ (FockState I)) :
    fockExp ((s + t) • K) = fockExp (s • K) * fockExp (t • K) := by
  rw [add_smul]
  exact fockExp_add_of_commute (((Commute.refl K).smul_left s).smul_right t)

@[simp]
theorem fockExp_smul_mul_neg {I : Type*} [Fintype I]
    (t : ℝ) (K : Module.End ℂ (FockState I)) :
    fockExp (t • K) * fockExp ((-t) • K) = 1 := by
  rw [← fockExp_add_smul, add_neg_cancel, zero_smul, fockExp_zero]

@[simp]
theorem fockExp_neg_smul_mul {I : Type*} [Fintype I]
    (t : ℝ) (K : Module.End ℂ (FockState I)) :
    fockExp ((-t) • K) * fockExp (t • K) = 1 := by
  rw [← fockExp_add_smul, neg_add_cancel, zero_smul, fockExp_zero]

/-- Any Fock-space operator commutes with its real-rescaled exponential $\exp(t\hat{K})$. -/
theorem fockExp_smul_comm {I : Type*} [Fintype I]
    (t : ℝ) (K : Module.End ℂ (FockState I)) :
    fockExp (t • K) * K = K * fockExp (t • K) := by
  let Kc : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap K
  have h := (hasDerivAt_exp_smul_const Kc t).unique (hasDerivAt_exp_smul_const' Kc t)
  exact LinearMap.ext fun ψ ↦ DFunLike.congr_fun h ψ

/-- Imaginary-time Dirac-picture annihilation operator
$\hat{c}_\sigma(i, \tau) = e^{\tau \hat{K}} \hat{c}_\sigma(i) e^{-\tau \hat{K}}$
(`\label{secc2}`). -/
noncomputable def diracAnnihilate {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) (τ : ℝ) :
    Module.End ℂ (FockState I) :=
  fockExp (τ • K) * fockAnnihilate i σ * fockExp ((-τ) • K)

theorem diracAnnihilate_def {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) (τ : ℝ) :
    diracAnnihilate K i σ τ =
      fockExp (τ • K) * fockAnnihilate i σ * fockExp ((-τ) • K) :=
  (rfl)

@[simp]
theorem diracAnnihilate_zero {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) :
    diracAnnihilate K i σ 0 = fockAnnihilate i σ := by
  simp [diracAnnihilate_def]

/-- Imaginary-time Dirac-picture creation operator
$\hat{c}_\sigma^\dagger(i, \tau) = e^{\tau \hat{K}} \hat{c}_\sigma^\dagger(i) e^{-\tau \hat{K}}$
(`\label{secc2}`). -/
noncomputable def diracCreate {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) (τ : ℝ) :
    Module.End ℂ (FockState I) :=
  fockExp (τ • K) * fockCreate i σ * fockExp ((-τ) • K)

theorem diracCreate_def {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) (τ : ℝ) :
    diracCreate K i σ τ =
      fockExp (τ • K) * fockCreate i σ * fockExp ((-τ) • K) :=
  (rfl)

@[simp]
theorem diracCreate_zero {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) :
    diracCreate K i σ 0 = fockCreate i σ := by
  simp [diracCreate_def]

/-- Equal-imaginary-time canonical anticommutation relation in the Dirac picture. -/
theorem diracCreate_mul_diracAnnihilate_add_swap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i j : I) (σ σ' : Spin) (τ : ℝ) :
    diracCreate K i σ τ * diracAnnihilate K j σ' τ +
        diracAnnihilate K j σ' τ * diracCreate K i σ τ =
      if i = j ∧ σ = σ' then 1 else 0 := by
  have h1 : diracCreate K i σ τ * diracAnnihilate K j σ' τ =
      fockExp (τ • K) * (fockCreate i σ * fockAnnihilate j σ') * fockExp ((-τ) • K) := by
    calc
      diracCreate K i σ τ * diracAnnihilate K j σ' τ
        = fockExp (τ • K) * fockCreate i σ *
            (fockExp ((-τ) • K) * fockExp (τ • K)) *
            fockAnnihilate j σ' * fockExp ((-τ) • K) := by
          simp only [diracCreate_def, diracAnnihilate_def, mul_assoc]
      _ = fockExp (τ • K) * (fockCreate i σ * fockAnnihilate j σ') * fockExp ((-τ) • K) := by
          rw [fockExp_neg_smul_mul, mul_one]
          simp only [mul_assoc]
  have h2 : diracAnnihilate K j σ' τ * diracCreate K i σ τ =
      fockExp (τ • K) * (fockAnnihilate j σ' * fockCreate i σ) * fockExp ((-τ) • K) := by
    calc
      diracAnnihilate K j σ' τ * diracCreate K i σ τ
        = fockExp (τ • K) * fockAnnihilate j σ' *
            (fockExp ((-τ) • K) * fockExp (τ • K)) *
            fockCreate i σ * fockExp ((-τ) • K) := by
          simp only [diracCreate_def, diracAnnihilate_def, mul_assoc]
      _ = fockExp (τ • K) * (fockAnnihilate j σ' * fockCreate i σ) * fockExp ((-τ) • K) := by
          rw [fockExp_neg_smul_mul, mul_one]
          simp only [mul_assoc]
  rw [h1, h2, ← add_mul, ← mul_add, fockCreate_mul_fockAnnihilate_add_swap]
  split_ifs
  · rw [mul_one, fockExp_smul_mul_neg]
  · simp only [mul_zero, zero_mul]

private lemma toCLM_mul {I : Type*} [Finite I]
    (A B : Module.End ℂ (FockState I)) :
    LinearMap.toContinuousLinearMap (A * B) =
      LinearMap.toContinuousLinearMap A * LinearMap.toContinuousLinearMap B :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma toCLM_real_smul {I : Type*} [Finite I]
    (t : ℝ) (A : Module.End ℂ (FockState I)) :
    LinearMap.toContinuousLinearMap (t • A) = t • LinearMap.toContinuousLinearMap A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Imaginary-time derivative of the Dirac annihilation operator on `FockState I`
(`\label{heis}`). -/
theorem hasDerivAt_diracAnnihilate {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) (τ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ LinearMap.toContinuousLinearMap (diracAnnihilate K i σ u))
      (LinearMap.toContinuousLinearMap
        (K * diracAnnihilate K i σ τ - diracAnnihilate K i σ τ * K)) τ := by
  let Kc : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap K
  let cc : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap (fockAnnihilate i σ)
  have hleft : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Kc) * cc)
      (Kc * NormedSpace.exp (τ • Kc) * cc) τ := by
    simpa [mul_assoc] using (hasDerivAt_exp_smul_const' Kc τ).mul_const cc
  have hright : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • Kc))
      (-(NormedSpace.exp ((-τ) • Kc) * Kc)) τ := by
    have h0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-Kc)))
        (NormedSpace.exp (τ • (-Kc)) * (-Kc)) τ :=
      hasDerivAt_exp_smul_const (-Kc) τ
    have hfn : (fun u : ℝ ↦ NormedSpace.exp (u • (-Kc))) =
        fun u : ℝ ↦ NormedSpace.exp ((-u) • Kc) :=
      funext fun u ↦ by rw [smul_neg, neg_smul]
    have hdr : NormedSpace.exp (τ • (-Kc)) * (-Kc) = -(NormedSpace.exp ((-τ) • Kc) * Kc) := by
      rw [smul_neg, neg_smul, mul_neg]
    rwa [hfn, hdr] at h0
  have hprod := hleft.mul hright
  have heq : (fun u : ℝ ↦ LinearMap.toContinuousLinearMap (diracAnnihilate K i σ u)) =
      fun u : ℝ ↦ (NormedSpace.exp (u • Kc) * cc) * NormedSpace.exp ((-u) • Kc) :=
    funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  refine hprod.congr_deriv (ContinuousLinearMap.ext fun ψ ↦ ?_)
  simp only [diracAnnihilate_def, map_sub, toCLM_mul, toContinuousLinearMap_fockExp,
    toCLM_real_smul, Kc, cc, mul_neg, ← sub_eq_add_neg, mul_assoc]

/-- Heisenberg equation of motion
$-\partial_\tau \hat{c}_\sigma(i, \tau) = [\hat{c}_\sigma(i, \tau), \hat{K}]$ in the Dirac picture
(`\label{heis}`). -/
theorem neg_deriv_diracAnnihilate {I : Type*} [Fintype I] [DecidableEq I]
    (K : Module.End ℂ (FockState I)) (i : I) (σ : Spin) (τ : ℝ) :
    -deriv (fun u : ℝ ↦ LinearMap.toContinuousLinearMap (diracAnnihilate K i σ u)) τ =
      LinearMap.toContinuousLinearMap
        (diracAnnihilate K i σ τ * K - K * diracAnnihilate K i σ τ) := by
  rw [(hasDerivAt_diracAnnihilate K i σ τ).deriv, ← map_neg, neg_sub]

/-- Exact Dirac-picture commutator $[\hat{c}_{\sigma_1}(i_1, \tau), \hat{K}]$ for the grand
canonical Hamiltonian $\hat{K}$, propagating `fockAnnihilate_comm_grandCanonicalHamiltonian` to
arbitrary imaginary time $\tau$ (`\label{heis}` and `\label{eqomm}`). -/
theorem diracAnnihilate_comm_grandCanonicalHamiltonian {I : Type*} [Fintype I] [DecidableEq I]
    (h : I → I → ℂ) (μ : ℝ) {v : I → I → I → I → ℂ}
    (hv : ∀ a b c d, v a b c d = v d c b a) (i₁ : I) (σ₁ : Spin) (τ : ℝ) :
    diracAnnihilate (grandCanonicalHamiltonian h μ v) i₁ σ₁ τ *
        grandCanonicalHamiltonian h μ v -
      grandCanonicalHamiltonian h μ v *
        diracAnnihilate (grandCanonicalHamiltonian h μ v) i₁ σ₁ τ =
      (∑ i₃ : I, (h i₁ i₃ - (if i₁ = i₃ then (μ : ℂ) else 0)) •
          diracAnnihilate (grandCanonicalHamiltonian h μ v) i₃ σ₁ τ) +
        ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
          crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ •
            (diracCreate (grandCanonicalHamiltonian h μ v) i₅ σ₅ τ *
              diracAnnihilate (grandCanonicalHamiltonian h μ v) i₄ σ₄ τ *
              diracAnnihilate (grandCanonicalHamiltonian h μ v) i₃ σ₃ τ) := by
  set K := grandCanonicalHamiltonian h μ v
  have hconj :
      diracAnnihilate K i₁ σ₁ τ * K - K * diracAnnihilate K i₁ σ₁ τ =
        fockExp (τ • K) * (fockAnnihilate i₁ σ₁ * K - K * fockAnnihilate i₁ σ₁) *
          fockExp ((-τ) • K) := by
    have hc1 : fockExp ((-τ) • K) * K = K * fockExp ((-τ) • K) := fockExp_smul_comm (-τ) K
    have hc2 : K * fockExp (τ • K) = fockExp (τ • K) * K := (fockExp_smul_comm τ K).symm
    simp only [diracAnnihilate_def, mul_sub, sub_mul, mul_assoc]
    rw [hc1, ← mul_assoc K (fockExp (τ • K)), hc2]
    simp only [mul_assoc]
  rw [hconj, fockAnnihilate_comm_grandCanonicalHamiltonian h μ hv i₁ σ₁, mul_add, add_mul]
  congr 1
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, diracAnnihilate_def,
      mul_assoc]
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦
      Finset.sum_congr rfl fun i₅ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦
      Finset.sum_congr rfl fun σ₄ _ ↦ Finset.sum_congr rfl fun σ₅ _ ↦ ?_
    refine congrArg (_ • ·) ?_
    symm
    calc
      diracCreate K i₅ σ₅ τ * diracAnnihilate K i₄ σ₄ τ * diracAnnihilate K i₃ σ₃ τ
        = fockExp (τ • K) * fockCreate i₅ σ₅ * (fockExp ((-τ) • K) * fockExp (τ • K)) *
            fockAnnihilate i₄ σ₄ * (fockExp ((-τ) • K) * fockExp (τ • K)) *
            fockAnnihilate i₃ σ₃ * fockExp ((-τ) • K) := by
          simp only [diracCreate_def, diracAnnihilate_def, mul_assoc]
      _ = fockExp (τ • K) *
            (fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄ * fockAnnihilate i₃ σ₃) *
            fockExp ((-τ) • K) := by
          rw [fockExp_neg_smul_mul, mul_one, mul_one]
          simp only [mul_assoc]

/-- Fermionic imaginary-time ordering $\hat{\mathcal{T}}(\hat{A}(\tau_1)\hat{B}(\tau_2))$ placing
earlier imaginary times to the right with a fermionic sign flip (`\label{eqG}`). -/
noncomputable def timeOrderFermion {I : Type*}
    (A B : Module.End ℂ (FockState I)) (τ₁ τ₂ : ℝ) : Module.End ℂ (FockState I) :=
  if τ₂ ≤ τ₁ then A * B else -(B * A)

theorem timeOrderFermion_def {I : Type*}
    (A B : Module.End ℂ (FockState I)) (τ₁ τ₂ : ℝ) :
    timeOrderFermion A B τ₁ τ₂ = if τ₂ ≤ τ₁ then A * B else -(B * A) :=
  (rfl)

@[simp]
theorem timeOrderFermion_of_le {I : Type*}
    (A B : Module.End ℂ (FockState I)) {τ₁ τ₂ : ℝ} (h : τ₂ ≤ τ₁) :
    timeOrderFermion A B τ₁ τ₂ = A * B := by
  simp [timeOrderFermion_def, h]

@[simp]
theorem timeOrderFermion_of_lt {I : Type*}
    (A B : Module.End ℂ (FockState I)) {τ₁ τ₂ : ℝ} (h : τ₁ < τ₂) :
    timeOrderFermion A B τ₁ τ₂ = -(B * A) := by
  simp [timeOrderFermion_def, not_le.mpr h]

/-- Zero-source thermal one-electron Green's function
$\mathcal{G}_{\sigma_1 \sigma_2}(i_1 \tau_1, i_2 \tau_2) =
-\mathrm{Tr}(e^{-\beta \hat{K}} \hat{\mathcal{T}} \hat{c}_{\sigma_1}(i_1, \tau_1)
\hat{c}_{\sigma_2}^\dagger(i_2, \tau_2)) / \mathrm{Tr}(e^{-\beta \hat{K}})$ (`\label{eqG}`). -/
noncomputable def thermalGreenFreeSource {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (K : Module.End ℂ (FockState I)) (i₁ i₂ : I) (σ₁ σ₂ : Spin) (τ₁ τ₂ : ℝ) : ℂ :=
  -LinearMap.trace ℂ (FockState I)
      (fockExp ((-β) • K) *
        timeOrderFermion (diracAnnihilate K i₁ σ₁ τ₁) (diracCreate K i₂ σ₂ τ₂) τ₁ τ₂) /
    LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K))

theorem thermalGreenFreeSource_def {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (K : Module.End ℂ (FockState I)) (i₁ i₂ : I) (σ₁ σ₂ : Spin) (τ₁ τ₂ : ℝ) :
    thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ τ₁ τ₂ =
      -LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) *
            timeOrderFermion (diracAnnihilate K i₁ σ₁ τ₁) (diracCreate K i₂ σ₂ τ₂) τ₁ τ₂) /
        LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K)) :=
  (rfl)

/-- Equal-time jump discontinuity across $\tau_1 = \tau_2$: the $\tau_1 > \tau_2$ branch minus the
$\tau_1 < \tau_2$ branch evaluated at $\tau_1 = \tau_2 = \tau$ equals
$-\delta_{i_1 i_2} \delta_{\sigma_1 \sigma_2}$, producing $+\delta(\tau_1 - \tau_2)
\delta_{i_1 i_2} \delta_{\sigma_1 \sigma_2}$ under $-\partial_{\tau_1}$ (`\label{eqomm}`). -/
theorem thermalGreenFreeSource_jump {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (K : Module.End ℂ (FockState I))
    (hZ : LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K)) ≠ 0)
    (i₁ i₂ : I) (σ₁ σ₂ : Spin) (τ : ℝ) :
    thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ τ τ -
        (LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) * (diracCreate K i₂ σ₂ τ * diracAnnihilate K i₁ σ₁ τ)) /
          LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K))) =
      -(if i₁ = i₂ ∧ σ₁ = σ₂ then (1 : ℂ) else 0) := by
  rw [thermalGreenFreeSource_def, timeOrderFermion_of_le _ _ le_rfl, ← sub_div, ← neg_add',
    ← map_add, ← mul_add, add_comm (diracAnnihilate K i₁ σ₁ τ * _),
    diracCreate_mul_diracAnnihilate_add_swap]
  simp only [eq_comm (a := i₂), eq_comm (a := σ₂)]
  split_ifs
  · rw [mul_one, neg_div, div_self hZ]
  · simp

/-- KMS $\beta$-antiperiodicity
$\mathcal{G}_{\sigma_1 \sigma_2}(i_1 (\tau_1 - \beta), i_2 \tau_2) =
-\mathcal{G}_{\sigma_1 \sigma_2}(i_1 \tau_1, i_2 \tau_2)$ whenever
$\tau_1 - \beta < \tau_2 \le \tau_1$, proved by cyclicity of `LinearMap.trace` (`\label{eqG}`). -/
theorem thermalGreenFreeSource_sub_beta {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (K : Module.End ℂ (FockState I)) (i₁ i₂ : I) (σ₁ σ₂ : Spin)
    {τ₁ τ₂ : ℝ} (h₁ : τ₂ ≤ τ₁) (h₂ : τ₁ - β < τ₂) :
    thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ (τ₁ - β) τ₂ =
      -thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ τ₁ τ₂ := by
  rw [thermalGreenFreeSource_def, thermalGreenFreeSource_def,
    timeOrderFermion_of_lt _ _ h₂, timeOrderFermion_of_le _ _ h₁]
  have hshift :
      diracAnnihilate K i₁ σ₁ (τ₁ - β) =
        fockExp ((-β) • K) * diracAnnihilate K i₁ σ₁ τ₁ * fockExp (β • K) := by
    have h1 : (τ₁ - β) • K = (-β + τ₁) • K := by rw [sub_eq_add_neg, add_comm]
    have h2 : (-(τ₁ - β)) • K = (-τ₁ + β) • K := by rw [neg_sub, sub_eq_add_neg, add_comm]
    rw [diracAnnihilate_def, diracAnnihilate_def, h1, h2, fockExp_add_smul, fockExp_add_smul]
    simp only [mul_assoc]
  have htr :
      LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) * -(diracCreate K i₂ σ₂ τ₂ * diracAnnihilate K i₁ σ₁ (τ₁ - β))) =
        -LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) * (diracAnnihilate K i₁ σ₁ τ₁ * diracCreate K i₂ σ₂ τ₂)) := by
    rw [mul_neg, map_neg, neg_inj, hshift]
    calc
      LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) *
            (diracCreate K i₂ σ₂ τ₂ *
              (fockExp ((-β) • K) * diracAnnihilate K i₁ σ₁ τ₁ * fockExp (β • K))))
        = LinearMap.trace ℂ (FockState I)
            ((fockExp ((-β) • K) * diracCreate K i₂ σ₂ τ₂ * fockExp ((-β) • K) *
              diracAnnihilate K i₁ σ₁ τ₁) * fockExp (β • K)) := by
          simp only [mul_assoc]
      _ = LinearMap.trace ℂ (FockState I)
            ((fockExp (β • K) * fockExp ((-β) • K)) * diracCreate K i₂ σ₂ τ₂ *
              (fockExp ((-β) • K) * diracAnnihilate K i₁ σ₁ τ₁)) := by
          rw [LinearMap.trace_mul_comm]
          simp only [mul_assoc]
      _ = LinearMap.trace ℂ (FockState I)
            (diracCreate K i₂ σ₂ τ₂ * (fockExp ((-β) • K) * diracAnnihilate K i₁ σ₁ τ₁)) := by
          rw [fockExp_smul_mul_neg, one_mul]
      _ = LinearMap.trace ℂ (FockState I)
            (fockExp ((-β) • K) * (diracAnnihilate K i₁ σ₁ τ₁ * diracCreate K i₂ σ₂ τ₂)) := by
          rw [LinearMap.trace_mul_comm, mul_assoc]
  rw [htr]
  ring

/-- Specialization of KMS $\beta$-antiperiodicity at $\tau_2 = 0$ for $0 \le \tau < \beta$. -/
theorem thermalGreenFreeSource_sub_beta_zero {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (K : Module.End ℂ (FockState I)) (i₁ i₂ : I) (σ₁ σ₂ : Spin)
    {τ : ℝ} (h₀ : 0 ≤ τ) (hβ : τ < β) :
    thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ (τ - β) 0 =
      -thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ τ 0 :=
  thermalGreenFreeSource_sub_beta β K i₁ i₂ σ₁ σ₂ h₀ (sub_neg.mpr hβ)

private lemma hasDerivAt_trace_mul_dirac {I : Type*} [Fintype I] [DecidableEq I]
    (L R K : Module.End ℂ (FockState I)) (i₁ : I) (σ₁ : Spin) (τ₁ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ LinearMap.trace ℂ (FockState I) (L * diracAnnihilate K i₁ σ₁ t * R))
      (LinearMap.trace ℂ (FockState I)
        (L * (K * diracAnnihilate K i₁ σ₁ τ₁ - diracAnnihilate K i₁ σ₁ τ₁ * K) * R)) τ₁ := by
  let trCLM : (FockState I →L[ℂ] FockState I) →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ (FockState I)).comp
        ((Module.End.toContinuousLinearMap (FockState I)).symm.toLinearMap))).restrictScalars ℝ
  let Lc : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap L
  let Rc : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap R
  have hmid := ((hasDerivAt_diracAnnihilate K i₁ σ₁ τ₁).const_mul Lc).mul_const Rc
  have htr := trCLM.hasFDerivAt.comp_hasDerivAt τ₁ hmid
  have hfun :
      (trCLM ∘ fun t : ℝ ↦ Lc * LinearMap.toContinuousLinearMap (diracAnnihilate K i₁ σ₁ t) * Rc) =
        fun t : ℝ ↦ LinearMap.trace ℂ (FockState I) (L * diracAnnihilate K i₁ σ₁ t * R) := by
    ext t
    simp only [Function.comp_apply, trCLM, Lc, Rc, ← toCLM_mul]
    rfl
  rw [← hfun]
  refine htr.congr_deriv ?_
  simp only [trCLM, Lc, Rc, ← toCLM_mul]
  rfl

/-- Smooth equation of motion for the zero-source thermal Green's function on $\tau_1 \neq \tau_2$
(`\label{eqomm}` at $\varphi^{\mathrm{ext}} = 0$):
$-\partial_{\tau_1} \mathcal{G}_{12} = \sum_{i_3} k(i_1, i_3) \mathcal{G}_{32} -
\sum v^{\sigma_1 \sigma_3}_{\sigma_4 \sigma_5}(i_1 i_3, i_4 i_5)\, \mathrm{Tr}(\dots)/Z$. -/
theorem neg_deriv_thermalGreenFreeSource_eq {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (h : I → I → ℂ) (μ : ℝ) {v : I → I → I → I → ℂ}
    (hv : ∀ a b c d, v a b c d = v d c b a) (i₁ i₂ : I) (σ₁ σ₂ : Spin)
    {τ₁ τ₂ : ℝ} (hne : τ₁ ≠ τ₂) :
    -deriv (fun t ↦ thermalGreenFreeSource β (grandCanonicalHamiltonian h μ v)
        i₁ i₂ σ₁ σ₂ t τ₂) τ₁ =
      (∑ i₃ : I, (h i₁ i₃ - (if i₁ = i₃ then (μ : ℂ) else 0)) *
          thermalGreenFreeSource β (grandCanonicalHamiltonian h μ v) i₃ i₂ σ₁ σ₂ τ₁ τ₂) -
      ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
        crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ *
          (LinearMap.trace ℂ (FockState I)
            (fockExp ((-β) • grandCanonicalHamiltonian h μ v) *
              timeOrderFermion
                (diracCreate (grandCanonicalHamiltonian h μ v) i₅ σ₅ τ₁ *
                  diracAnnihilate (grandCanonicalHamiltonian h μ v) i₄ σ₄ τ₁ *
                  diracAnnihilate (grandCanonicalHamiltonian h μ v) i₃ σ₃ τ₁)
                (diracCreate (grandCanonicalHamiltonian h μ v) i₂ σ₂ τ₂) τ₁ τ₂) /
            LinearMap.trace ℂ (FockState I)
              (fockExp ((-β) • grandCanonicalHamiltonian h μ v))) := by
  set K := grandCanonicalHamiltonian h μ v
  set Z := LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K))
  set C := diracAnnihilate K i₁ σ₁ τ₁ * K - K * diracAnnihilate K i₁ σ₁ τ₁
  have hnegC : K * diracAnnihilate K i₁ σ₁ τ₁ - diracAnnihilate K i₁ σ₁ τ₁ * K = -C :=
    (neg_sub _ _).symm
  have hcomm : C =
      (∑ i₃ : I, (h i₁ i₃ - (if i₁ = i₃ then (μ : ℂ) else 0)) • diracAnnihilate K i₃ σ₁ τ₁) +
        ∑ i₃ : I, ∑ i₄ : I, ∑ i₅ : I, ∑ σ₃ : Spin, ∑ σ₄ : Spin, ∑ σ₅ : Spin,
          crossingInteraction v σ₁ σ₃ σ₄ σ₅ i₁ i₃ i₄ i₅ •
            (diracCreate K i₅ σ₅ τ₁ * diracAnnihilate K i₄ σ₄ τ₁ *
              diracAnnihilate K i₃ σ₃ τ₁) :=
    diracAnnihilate_comm_grandCanonicalHamiltonian h μ hv i₁ σ₁ τ₁
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun t ↦ thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ t τ₂) =ᶠ[nhds τ₁]
        fun t ↦ (LinearMap.trace ℂ (FockState I)
          ((fockExp ((-β) • K) * diracCreate K i₂ σ₂ τ₂) * diracAnnihilate K i₁ σ₁ t * 1)) *
          Z⁻¹ := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      simp only [thermalGreenFreeSource_def, Z, timeOrderFermion_of_lt _ _ ht, mul_neg, map_neg,
        neg_neg, div_eq_mul_inv, mul_one, mul_assoc]
    have hd := ((hasDerivAt_trace_mul_dirac (fockExp ((-β) • K) * diracCreate K i₂ σ₂ τ₂) 1 K
      i₁ σ₁ τ₁).mul_const Z⁻¹).congr_of_eventuallyEq hev
    rw [hd.deriv, mul_one, hnegC, mul_neg, map_neg, neg_mul, neg_neg, hcomm,
      mul_add, map_add, add_mul, sub_eq_add_neg]
    congr 1
    · simp only [thermalGreenFreeSource_def, Z, timeOrderFermion_of_lt _ _ hlt, Finset.mul_sum,
        map_sum, Finset.sum_mul, mul_smul_comm, map_smul, smul_eq_mul, div_eq_mul_inv, mul_neg,
        map_neg, neg_neg, mul_assoc]
    · simp only [timeOrderFermion_of_lt _ _ hlt, Finset.mul_sum, map_sum, Finset.sum_mul,
        mul_smul_comm, map_smul, smul_eq_mul, div_eq_mul_inv, mul_neg, map_neg,
        ← Finset.sum_neg_distrib, mul_assoc]
      refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦
        Finset.sum_congr rfl fun i₅ _ ↦ Finset.sum_congr rfl fun σ₃ _ ↦
        Finset.sum_congr rfl fun σ₄ _ ↦ Finset.sum_congr rfl fun σ₅ _ ↦ by ring
  · have hev : (fun t ↦ thermalGreenFreeSource β K i₁ i₂ σ₁ σ₂ t τ₂) =ᶠ[nhds τ₁]
        fun t ↦ -(LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) * diracAnnihilate K i₁ σ₁ t * diracCreate K i₂ σ₂ τ₂) * Z⁻¹) := by
      filter_upwards [lt_mem_nhds hgt] with t ht
      simp only [thermalGreenFreeSource_def, Z, timeOrderFermion_of_le _ _ ht.le,
        div_eq_mul_inv, neg_mul, mul_assoc]
    have hd := ((hasDerivAt_trace_mul_dirac (fockExp ((-β) • K)) (diracCreate K i₂ σ₂ τ₂) K
      i₁ σ₁ τ₁).mul_const Z⁻¹).neg.congr_of_eventuallyEq hev
    rw [hd.deriv, neg_neg, hnegC, mul_neg, neg_mul, map_neg, neg_mul, hcomm,
      mul_add, add_mul, map_add, add_mul, neg_add, sub_eq_add_neg]
    congr 1
    · simp only [thermalGreenFreeSource_def, Z, timeOrderFermion_of_le _ _ hgt.le, Finset.mul_sum,
        Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
        div_eq_mul_inv, ← Finset.sum_neg_distrib, mul_assoc]
      refine Finset.sum_congr rfl fun i₃ _ ↦ by ring
    · simp only [timeOrderFermion_of_le _ _ hgt.le, Finset.mul_sum, Finset.sum_mul, map_sum,
        mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, div_eq_mul_inv,
        ← Finset.sum_neg_distrib, mul_assoc]

/-- Sourced partition trace $\mathrm{Tr}(e^{-\beta \hat{K}} \hat{\mathcal{S}})$ in the Schwinger
external-field formalism (`\label{eqG}` and `\label{eqSa}`). -/
noncomputable def schwingerPartitionTrace {I : Type*} [Fintype I]
    (β : ℝ) (K S : Module.End ℂ (FockState I)) : ℂ :=
  LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * S)

theorem schwingerPartitionTrace_def {I : Type*} [Fintype I]
    (β : ℝ) (K S : Module.End ℂ (FockState I)) :
    schwingerPartitionTrace β K S =
      LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * S) :=
  (rfl)

/-- Sourced thermal Green's function ratio
$-\mathrm{Tr}(e^{-\beta \hat{K}} \hat{N}_{32}) / \mathrm{Tr}(e^{-\beta \hat{K}} \hat{\mathcal{S}})$
for a time-ordered two-fermion insertion $\hat{N}_{32}$ (`\label{eqG}`). -/
noncomputable def schwingerGreen {I : Type*} [Fintype I]
    (β : ℝ) (K S N₃₂ : Module.End ℂ (FockState I)) : ℂ :=
  -LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * N₃₂) /
    schwingerPartitionTrace β K S

theorem schwingerGreen_def {I : Type*} [Fintype I]
    (β : ℝ) (K S N₃₂ : Module.End ℂ (FockState I)) :
    schwingerGreen β K S N₃₂ =
      -LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * N₃₂) /
        schwingerPartitionTrace β K S :=
  (rfl)

/-- Schwinger functional-derivative decomposition of the two-electron Green's function into the
disconnected Hartree-like product $-\mathcal{G}_{32} \mathcal{G}_{45}$ and the external-field
Fréchet variation $\delta \mathcal{G}_{32} / \delta \varphi^{\mathrm{ext}}_{54}$ (`\label{eqG2}`).
Here `M₅₄` denotes $\hat{\mathcal{T}}[\hat{\mathcal{S}}(\varphi) \hat{c}_{\sigma_5}^\dagger(5^+)
\hat{c}_{\sigma_4}(4)] = -\hat{\mathcal{T}}[\hat{\mathcal{S}}(\varphi) \hat{c}_{\sigma_4}(4)
\hat{c}_{\sigma_5}^\dagger(5^+)]$. -/
theorem schwinger_twoParticle_eq {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : ℝ) (K : Module.End ℂ (FockState I))
    (S N₃₂ : E → Module.End ℂ (FockState I))
    (M₅₄ Q₅₄₃₂ : Module.End ℂ (FockState I)) (φ δφ : E)
    (hZ : schwingerPartitionTrace β K (S φ) ≠ 0)
    (hS : DifferentiableAt ℂ (fun ψ ↦ schwingerPartitionTrace β K (S ψ)) φ)
    (hS_deriv : fderiv ℂ (fun ψ ↦ schwingerPartitionTrace β K (S ψ)) φ δφ =
      -LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * M₅₄))
    (hN : DifferentiableAt ℂ
      (fun ψ ↦ LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * N₃₂ ψ)) φ)
    (hN_deriv : fderiv ℂ
      (fun ψ ↦ LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * N₃₂ ψ)) φ δφ =
      -LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * Q₅₄₃₂)) :
    LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * Q₅₄₃₂) /
        schwingerPartitionTrace β K (S φ) =
      -schwingerGreen β K (S φ) (N₃₂ φ) * schwingerGreen β K (S φ) (-M₅₄) +
        fderiv ℂ (fun ψ ↦ schwingerGreen β K (S ψ) (N₃₂ ψ)) φ δφ := by
  let a : E → ℂ := fun ψ ↦ LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * N₃₂ ψ)
  let z : E → ℂ := fun ψ ↦ schwingerPartitionTrace β K (S ψ)
  have hz_inv : HasFDerivAt (fun ψ ↦ (z ψ)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℂ ℂ (z φ)⁻¹ (z φ)⁻¹).comp (fderiv ℂ z φ)) φ :=
    (hasFDerivAt_inv' hZ).comp φ hS.hasFDerivAt
  have hquot : HasFDerivAt (fun ψ ↦ -(a ψ * (z ψ)⁻¹)) _ φ := (hN.hasFDerivAt.mul hz_inv).neg
  have hfun : (fun ψ ↦ schwingerGreen β K (S ψ) (N₃₂ ψ)) = fun ψ ↦ -(a ψ * (z ψ)⁻¹) := by
    ext ψ
    simp only [schwingerGreen_def, a, z, div_eq_mul_inv, neg_mul]
  rw [hfun, hquot.fderiv]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, z, hN_deriv, hS_deriv,
    schwingerGreen_def, mul_neg, map_neg, neg_neg]
  field_simp [hZ]
  ring

/-- Concrete exponential Schwinger source operator
$\hat{\mathcal{S}}(\varphi) = \exp\bigl(-\sum_{3, 4} \varphi_{\sigma_3 \sigma_4}(i_3, i_4)
\hat{c}_{\sigma_3}^\dagger(i_3) \hat{c}_{\sigma_4}(i_4)\bigr)$ (`\label{eqSa}`). -/
noncomputable def schwingerSourceExp {I : Type*} [Fintype I] [DecidableEq I]
    (φ : TwoPointField I) : Module.End ℂ (FockState I) :=
  fockExp (-∑ p₃ : I × Spin, ∑ p₄ : I × Spin,
    φ p₃ p₄ • (fockCreate p₃.1 p₃.2 * fockAnnihilate p₄.1 p₄.2))

theorem schwingerSourceExp_def {I : Type*} [Fintype I] [DecidableEq I] (φ : TwoPointField I) :
    schwingerSourceExp φ =
      fockExp (-∑ p₃ : I × Spin, ∑ p₄ : I × Spin,
        φ p₃ p₄ • (fockCreate p₃.1 p₃.2 * fockAnnihilate p₄.1 p₄.2)) :=
  (rfl)

@[simp]
theorem schwingerSourceExp_zero {I : Type*} [Fintype I] [DecidableEq I] :
    schwingerSourceExp (0 : TwoPointField I) = 1 := by
  simp [schwingerSourceExp_def]

/-- The zero-Hamiltonian partition trace $\mathrm{Tr}(e^0) = 2^{2|I|}$ on `FockState I` is
unconditionally nonzero, witnessing non-vacuity of the partition-trace hypothesis `hZ`. -/
theorem trace_fockExp_zero_ne_zero (I : Type*) [Fintype I] :
    LinearMap.trace ℂ (FockState I) (fockExp (0 : Module.End ℂ (FockState I))) ≠ 0 := by
  classical
  rw [fockExp_zero]
  let oneMat : Matrix (Finset (I × Spin)) (Finset (I × Spin)) ℂ := 1
  have hone : (1 : Module.End ℂ (FockState I)) = oneMat.toLin' := by
    rw [Matrix.toLin'_one]
    rfl
  rw [hone, Matrix.trace_toLin'_eq, Matrix.trace_one]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma hasFDerivAt_schwingerSourceExp_zero {I : Type*} [Fintype I] [DecidableEq I] :
    ∃ L : TwoPointField I →L[ℂ] (FockState I →L[ℂ] FockState I),
      HasFDerivAt (fun φ ↦ LinearMap.toContinuousLinearMap (schwingerSourceExp φ)) L 0 ∧
        ∀ p₅ p₄ : I × Spin,
          L (Matrix.single p₅ p₄ 1) =
            -LinearMap.toContinuousLinearMap
              (fockCreate p₅.1 p₅.2 * fockAnnihilate p₄.1 p₄.2) := by
  let linArg : TwoPointField I →ₗ[ℂ] (FockState I →L[ℂ] FockState I) :=
    { toFun := fun φ ↦ LinearMap.toContinuousLinearMap
        (-∑ p₃ : I × Spin, ∑ p₄ : I × Spin,
          φ p₃ p₄ • (fockCreate p₃.1 p₃.2 * fockAnnihilate p₄.1 p₄.2))
      map_add' := fun φ ψ ↦ by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, neg_add, map_add]
      map_smul' := fun c φ ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_neg,
          map_smul, RingHom.id_apply] }
  let L : TwoPointField I →L[ℂ] (FockState I →L[ℂ] FockState I) :=
    LinearMap.toContinuousLinearMap linArg
  refine ⟨L, ?_, ?_⟩
  · have hexp : HasFDerivAt NormedSpace.exp
        (1 : (FockState I →L[ℂ] FockState I) →L[ℂ] (FockState I →L[ℂ] FockState I)) (L 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have hcomp := (hexp.comp (0 : TwoPointField I) L.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hfun : (NormedSpace.exp ∘ L) =
        fun φ : TwoPointField I ↦ LinearMap.toContinuousLinearMap (schwingerSourceExp φ) :=
      funext fun φ ↦ ContinuousLinearMap.ext fun ψ ↦ by simp [schwingerSourceExp_def, L, linArg]
    rw [← hfun]
    exact hcomp
  · intro p₅ p₄
    change LinearMap.toContinuousLinearMap
      (-∑ q₃ : I × Spin, ∑ q₄ : I × Spin,
        (Matrix.single p₅ p₄ (1 : ℂ) q₃ q₄) •
          (fockCreate q₃.1 q₃.2 * fockAnnihilate q₄.1 q₄.2)) = _
    rw [map_neg, neg_inj]
    refine congrArg LinearMap.toContinuousLinearMap ?_
    rw [Finset.sum_eq_single p₅]
    · rw [Finset.sum_eq_single p₄]
      · simp
      · intro q₄ _ hne
        simp [Matrix.single, hne.symm]
      · simp
    · intro q₃ _ hne
      refine Finset.sum_eq_zero fun q₄ _ ↦ ?_
      simp [Matrix.single, hne.symm]
    · simp

/-- Unconditional zero-source instantiation of `schwinger_twoParticle_eq` on the genuine
exponential source `schwingerSourceExp` (`\label{eqSa}` and `\label{eqG2}`). -/
theorem schwinger_twoParticle_sourceExp_zero {I : Type*} [Fintype I] [DecidableEq I]
    (β : ℝ) (K : Module.End ℂ (FockState I))
    (hZ : LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K)) ≠ 0)
    (i₂ i₃ i₄ i₅ : I) (σ₂ σ₃ σ₄ σ₅ : Spin) (τ₂ τ₃ : ℝ) :
    let B₃₂ := diracAnnihilate K i₃ σ₃ τ₃ * diracCreate K i₂ σ₂ τ₂
    let C₅₄ := fockCreate i₅ σ₅ * fockAnnihilate i₄ σ₄
    LinearMap.trace ℂ (FockState I) (fockExp ((-β) • K) * (C₅₄ * B₃₂)) /
        schwingerPartitionTrace β K (schwingerSourceExp 0) =
      -schwingerGreen β K (schwingerSourceExp 0) (schwingerSourceExp 0 * B₃₂) *
          schwingerGreen β K (schwingerSourceExp 0) (-C₅₄) +
        fderiv ℂ
          (fun ψ ↦ schwingerGreen β K (schwingerSourceExp ψ) (schwingerSourceExp ψ * B₃₂))
          (0 : TwoPointField I) (Matrix.single (i₅, σ₅) (i₄, σ₄) 1) := by
  intro B₃₂ C₅₄
  obtain ⟨L, hL_deriv, hL_single⟩ := hasFDerivAt_schwingerSourceExp_zero (I := I)
  let trCLM : (FockState I →L[ℂ] FockState I) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ (FockState I)).comp
        ((Module.End.toContinuousLinearMap (FockState I)).symm.toLinearMap))
  let Ec : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap (fockExp ((-β) • K))
  let Bc : FockState I →L[ℂ] FockState I := LinearMap.toContinuousLinearMap B₃₂
  have hS_fderiv : HasFDerivAt (fun ψ ↦ schwingerPartitionTrace β K (schwingerSourceExp ψ))
      (trCLM.comp ((ContinuousLinearMap.mul ℂ (FockState I →L[ℂ] FockState I) Ec).comp L)) 0 := by
    have h1 := ((ContinuousLinearMap.mul ℂ (FockState I →L[ℂ] FockState I) Ec).hasFDerivAt).comp
      0 hL_deriv
    have h2 := trCLM.hasFDerivAt.comp 0 h1
    have hfun : (trCLM ∘ (fun X ↦ Ec * X) ∘
        fun ψ ↦ LinearMap.toContinuousLinearMap (schwingerSourceExp ψ)) =
        fun ψ ↦ schwingerPartitionTrace β K (schwingerSourceExp ψ) := by
      ext ψ
      simp only [Function.comp_apply, schwingerPartitionTrace_def, Ec, trCLM, ← toCLM_mul]
      rfl
    rw [← hfun]
    exact h2
  let mulEB : (FockState I →L[ℂ] FockState I) →L[ℂ] (FockState I →L[ℂ] FockState I) :=
    (ContinuousLinearMap.mul ℂ (FockState I →L[ℂ] FockState I)).flip Bc |>.comp
      (ContinuousLinearMap.mul ℂ (FockState I →L[ℂ] FockState I) Ec)
  have hN_fderiv : HasFDerivAt
      (fun ψ ↦ LinearMap.trace ℂ (FockState I)
        (fockExp ((-β) • K) * (schwingerSourceExp ψ * B₃₂)))
      (trCLM.comp (mulEB.comp L)) 0 := by
    have h1 := (trCLM.comp mulEB).hasFDerivAt.comp 0 hL_deriv
    have hfun : ((trCLM.comp mulEB) ∘
        fun ψ ↦ LinearMap.toContinuousLinearMap (schwingerSourceExp ψ)) =
        fun ψ ↦ LinearMap.trace ℂ (FockState I)
          (fockExp ((-β) • K) * (schwingerSourceExp ψ * B₃₂)) := by
      ext ψ
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, mulEB,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Ec, Bc, trCLM,
        ← toCLM_mul, mul_assoc]
      rfl
    rw [← hfun]
    exact h1
  have hZ0 : schwingerPartitionTrace β K (schwingerSourceExp 0) ≠ 0 := by
    simpa [schwingerPartitionTrace_def] using hZ
  refine schwinger_twoParticle_eq β K schwingerSourceExp (fun ψ ↦ schwingerSourceExp ψ * B₃₂)
    C₅₄ (C₅₄ * B₃₂) 0 (Matrix.single (i₅, σ₅) (i₄, σ₄) 1) hZ0 hS_fderiv.differentiableAt ?_
    hN_fderiv.differentiableAt ?_
  · refine (DFunLike.congr_fun hS_fderiv.fderiv _).trans ?_
    simp only [ContinuousLinearMap.comp_apply, hL_single, ContinuousLinearMap.mul_apply',
      map_neg, neg_inj, Ec, C₅₄, trCLM, ← toCLM_mul]
    rfl
  · refine (DFunLike.congr_fun hN_fderiv.fderiv _).trans ?_
    simp only [ContinuousLinearMap.comp_apply, hL_single, mulEB, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', map_neg, neg_inj, Ec, Bc, C₅₄, trCLM,
      ← toCLM_mul, mul_assoc]
    rfl

/-! ### 2. Dyson Resolvent, Total Field, and Four-Point Fréchet Jacobians -/

/-- Total two-point spin potential $\varphi^{\mathrm{tot}} = \varphi^{\mathrm{ext}} +
\varphi^{\mathrm{ind}}$ (`\label{fields}`). -/
def totalField {X : Type*} (φext φind : TwoPointField X) : TwoPointField X :=
  φext + φind

theorem totalField_def {X : Type*} (φext φind : TwoPointField X) :
    totalField φext φind = φext + φind :=
  (rfl)

@[simp]
theorem totalField_apply {X : Type*} (φext φind : TwoPointField X) (p₁ p₂ : X × Spin) :
    totalField φext φind p₁ p₂ = φext p₁ p₂ + φind p₁ p₂ :=
  (rfl)

/-- Interacting Green's function matrix $\mathcal{G}(\varphi^{\mathrm{tot}}) =
(\mathcal{G}_0^{-1} - \varphi^{\mathrm{tot}})^{-1}$ associated to Dyson's equation (Sec. II.C). -/
noncomputable def greenOfTotalField {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv φtot : TwoPointField X) : TwoPointField X :=
  (G₀inv - φtot)⁻¹

theorem greenOfTotalField_def {X : Type*} [Fintype X] [DecidableEq X]
    (G₀inv φtot : TwoPointField X) :
    greenOfTotalField G₀inv φtot = (G₀inv - φtot)⁻¹ :=
  (rfl)

/-- Left Dyson resolvent identity $(\mathcal{G}_0^{-1} - \varphi^{\mathrm{tot}}) \mathcal{G} = 1$
when $\mathcal{G}_0^{-1} - \varphi^{\mathrm{tot}}$ is invertible. -/
theorem mul_greenOfTotalField {X : Type*} [Fintype X] [DecidableEq X]
    {G₀inv φtot : TwoPointField X} (hU : IsUnit (G₀inv - φtot)) :
    (G₀inv - φtot) * greenOfTotalField G₀inv φtot = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)

/-- Right Dyson resolvent identity $\mathcal{G} (\mathcal{G}_0^{-1} - \varphi^{\mathrm{tot}}) = 1$
when $\mathcal{G}_0^{-1} - \varphi^{\mathrm{tot}}$ is invertible. -/
theorem greenOfTotalField_mul {X : Type*} [Fintype X] [DecidableEq X]
    {G₀inv φtot : TwoPointField X} (hU : IsUnit (G₀inv - φtot)) :
    greenOfTotalField G₀inv φtot * (G₀inv - φtot) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)

/-- Four-point Fréchet Jacobian kernel
$J_F\big|^{\sigma_1 \sigma_2}_{\sigma_3 \sigma_4}(12, 34) =
\delta F_{\sigma_1 \sigma_2}(12) / \delta \varphi_{\sigma_3 \sigma_4}(34)$ of a map between
two-point spacetime-spin fields (`\label{sfi}`). -/
noncomputable def jacobianFourPoint {X : Type*} [Finite X] [DecidableEq X]
    (F : TwoPointField X → TwoPointField X) (φ : TwoPointField X) : FourPointKernel X :=
  let _ : Fintype X := Fintype.ofFinite X
  Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦ fderiv ℂ F φ (Matrix.single p₃ p₄ 1) p₁ p₂

theorem jacobianFourPoint_def {X : Type*} [Finite X] [DecidableEq X]
    (F : TwoPointField X → TwoPointField X) (φ : TwoPointField X) :
    jacobianFourPoint F φ =
      Matrix.of fun ⟨p₁, p₂⟩ ⟨p₃, p₄⟩ ↦ fderiv ℂ F φ (Matrix.single p₃ p₄ 1) p₁ p₂ :=
  (rfl)

@[simp]
theorem jacobianFourPoint_apply {X : Type*} [Finite X] [DecidableEq X]
    (F : TwoPointField X → TwoPointField X) (φ : TwoPointField X) (p₁ p₂ p₃ p₄ : X × Spin) :
    jacobianFourPoint F φ (p₁, p₂) (p₃, p₄) =
      fderiv ℂ F φ (Matrix.single p₃ p₄ 1) p₁ p₂ :=
  (rfl)

/-- The four-point Fréchet Jacobian of the identity map is the four-point identity matrix. -/
@[simp]
theorem jacobianFourPoint_id {X : Type*} [Finite X] [DecidableEq X] (φ : TwoPointField X) :
    jacobianFourPoint (id : TwoPointField X → TwoPointField X) φ = 1 := by
  let _ : Fintype X := Fintype.ofFinite X
  ext ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  rw [jacobianFourPoint_apply, fderiv_id, ContinuousLinearMap.id_apply, Matrix.one_apply]
  by_cases h1 : p₁ = p₃ <;> by_cases h2 : p₂ = p₄ <;>
    simp [Matrix.single, h1, h2, eq_comm]

/-- Four-point Fréchet Jacobian of a sum of differentiable two-point field maps. -/
theorem jacobianFourPoint_add {X : Type*} [Finite X] [DecidableEq X]
    {F H : TwoPointField X → TwoPointField X} {φ : TwoPointField X}
    (hF : DifferentiableAt ℂ F φ) (hH : DifferentiableAt ℂ H φ) :
    jacobianFourPoint (fun ψ ↦ F ψ + H ψ) φ =
      jacobianFourPoint F φ + jacobianFourPoint H φ := by
  let _ : Fintype X := Fintype.ofFinite X
  ext ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  simp only [jacobianFourPoint_apply, Matrix.add_apply]
  have hadd : fderiv ℂ (fun ψ ↦ F ψ + H ψ) φ = fderiv ℂ F φ + fderiv ℂ H φ :=
    fderiv_fun_add hF hH
  rw [hadd]
  rfl

/-- Four-point Fréchet chain rule: the Jacobian of a composition $F \circ H$ equals the matrix
product of the four-point Jacobians `jacobianFourPoint F (H φ) * jacobianFourPoint H φ`. -/
theorem jacobianFourPoint_comp {X : Type*} [Fintype X] [DecidableEq X]
    {F H : TwoPointField X → TwoPointField X} {φ : TwoPointField X}
    (hF : DifferentiableAt ℂ F (H φ)) (hH : DifferentiableAt ℂ H φ) :
    jacobianFourPoint (F ∘ H) φ = jacobianFourPoint F (H φ) * jacobianFourPoint H φ := by
  ext ⟨p₁, p₂⟩ ⟨p₃, p₄⟩
  rw [jacobianFourPoint_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hcomp : fderiv ℂ (F ∘ H) φ = (fderiv ℂ F (H φ)).comp (fderiv ℂ H φ) :=
    fderiv_comp φ hF hH
  rw [hcomp, ContinuousLinearMap.comp_apply]
  set M : TwoPointField X := fderiv ℂ H φ (Matrix.single p₃ p₄ 1)
  have hM : M = ∑ p₅ : X × Spin, ∑ p₆ : X × Spin, M p₅ p₆ • Matrix.single p₅ p₆ (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun p₅ _ ↦ Finset.sum_congr rfl fun p₆ _ ↦ ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hM, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    jacobianFourPoint_apply, M]
  refine Finset.sum_congr rfl fun p₅ _ ↦ Finset.sum_congr rfl fun p₆ _ ↦ mul_comm _ _

end Papers.arxiv_2111_00908
