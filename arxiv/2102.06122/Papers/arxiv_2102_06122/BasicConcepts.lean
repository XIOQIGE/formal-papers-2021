module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Gujrati, "A Novel Trick to Overcome
   the Phase Space Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the
   Free Expansion", arXiv:2102.06122 (v1), https://arxiv.org/abs/2102.06122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Basic Concepts: Internal Variables, Hamiltonian Trajectories, and Internal Equilibrium

This module formalizes Section 2 of P. D. Gujrati, *A Novel Trick to Overcome the Phase Space
Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the Free Expansion*
(`arXiv:2102.06122v1`).

## Main declarations

- `Papers.arxiv_2102_06122.twoLevelAvgEnergy`,
  `Papers.arxiv_2102_06122.twoLevel_deriv_zero_of_const_energies`,
  `Papers.arxiv_2102_06122.twoLevel_internal_var_balance`,
  `Papers.arxiv_2102_06122.multiLevelMicroEnergy`: necessity of time-varying internal variables
  for probability relaxation in an isolated two-level or multi-level system at constant energy.
- `Papers.arxiv_2102_06122.compositeEntropy`, `Papers.arxiv_2102_06122.compositeTemp`,
  `Papers.arxiv_2102_06122.compositeAffinity`,
  `Papers.arxiv_2102_06122.compositeEntropy_ieqTemp_eq`,
  `Papers.arxiv_2102_06122.compositeEntropy_affinity_eq`: two-subsystem diathermal relaxation,
  harmonic-mean internal-equilibrium temperature, and thermal-imbalance affinity.
- `Papers.arxiv_2102_06122.IsHamiltonianStep`,
  `Papers.arxiv_2102_06122.hamiltonian_symplectic_cancel`,
  `Papers.arxiv_2102_06122.hasDerivAt_hamiltonian_along_trajectory`,
  `Papers.arxiv_2102_06122.genMicroForce`, `Papers.arxiv_2102_06122.genMicroWorkRate`,
  `Papers.arxiv_2102_06122.temporalMappingEquiv`: symplectic cancellation along Hamilton's
  equations, parameter microwork rate $dE_k = -dW_k$, and invertible temporal trajectory bijections.
- `Papers.arxiv_2102_06122.ieqInvTemp`, `Papers.arxiv_2102_06122.ieqTemp`,
  `Papers.arxiv_2102_06122.obsForce`, `Papers.arxiv_2102_06122.affinity`,
  `Papers.arxiv_2102_06122.affinity_eq_zero_of_isLocalMax`: internal-equilibrium state-function
  temperature, generalized observable force, affinity covector, and vanishing of affinities at
  constrained entropy maxima.

## Source correspondence

In `FreeExpansion-ClassicalGas-2021-11.tex` (`arXiv:2102.06122v1`):
- Subsection 2.A (lines 613–703): `twoLevelAvgEnergy`,
  `twoLevel_deriv_zero_of_const_energies`, `twoLevel_internal_var_balance`,
  `twoLevel_internal_deriv_ne_zero`, `multiLevelMicroEnergy`, `compositeSubEnergyLeft`,
  `compositeSubEnergyRight`, `compositeEntropy`, `compositeTemp`, `compositeAffinity`,
  `hasDerivAt_compositeEntropy_isoenergetic`.
- Subsections 2.B–2.C (Eqs. (7a)–(7c) and Eq. (8), lines 704–832): `IsHamiltonianStep`,
  `hamiltonian_symplectic_cancel`, `hasDerivAt_hamiltonian_along_trajectory`,
  `hasDerivAt_hamiltonian_const_param`, `genMicroForce`, `genMicroWorkRate`,
  `hasDerivAt_microEnergy_neg_genMicroWorkRate`, `temporalMappingEquiv`, `scalingPhaseEquiv`.
- Subsection 2.E (Eq. (9), lines 923–954): `ieqInvTemp`, `ieqTemp`, `obsForce`,
  `affinity`, `affinity_eq_zero_of_isLocalMax`, `compositeEntropy_ieqTemp_eq`,
  `compositeEntropy_affinity_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2102_06122

noncomputable section

open scoped BigOperators RealInnerProductSpace
open InnerProductSpace

/-! ### 1. Necessity of internal variables in isolated relaxation -/

section InternalVariables

/-- Average single-particle energy $e = \rho_1 e_1 + \rho_2 e_2$ of a two-level system. -/
def twoLevelAvgEnergy (ρ₁ ρ₂ e₁ e₂ : ℝ) : ℝ :=
  ρ₁ * e₁ + ρ₂ * e₂

lemma twoLevelAvgEnergy_def (ρ₁ ρ₂ e₁ e₂ : ℝ) :
    twoLevelAvgEnergy ρ₁ ρ₂ e₁ e₂ = ρ₁ * e₁ + ρ₂ * e₂ := rfl

/-- In an isolated two-level system with time-independent distinct level energies $e_1 \neq e_2$,
probability conservation ($\rho_1' + \rho_2' = 0$) and constant average energy ($e' = 0$) force
$\rho_1' = 0$ and $\rho_2' = 0$, preventing non-equilibrium probability relaxation. -/
theorem twoLevel_deriv_zero_of_const_energies {ρ₁ ρ₂ : ℝ → ℝ} {ρ₁' ρ₂' e₁ e₂ t : ℝ}
    (hρ₁ : HasDerivAt ρ₁ ρ₁' t) (hρ₂ : HasDerivAt ρ₂ ρ₂' t)
    (hsum : ρ₁' + ρ₂' = 0) (hne : e₁ ≠ e₂)
    (he : HasDerivAt (fun s ↦ twoLevelAvgEnergy (ρ₁ s) (ρ₂ s) e₁ e₂) 0 t) :
    ρ₁' = 0 ∧ ρ₂' = 0 := by
  have hderiv : HasDerivAt (fun s ↦ twoLevelAvgEnergy (ρ₁ s) (ρ₂ s) e₁ e₂)
      (ρ₁' * e₁ + ρ₂' * e₂) t := by
    simpa [twoLevelAvgEnergy] using (hρ₁.mul_const e₁).fun_add (hρ₂.mul_const e₂)
  have hzero : ρ₁' * e₁ + ρ₂' * e₂ = 0 := hderiv.unique he
  have hρ₂' : ρ₂' = -ρ₁' := eq_neg_of_add_eq_zero_right hsum
  rw [hρ₂'] at hzero
  have hmul : ρ₁' * (e₁ - e₂) = 0 := by linear_combination hzero
  rcases mul_eq_zero.mp hmul with h1 | hdiff
  · exact ⟨h1, by simp [hρ₂', h1]⟩
  · exact absurd (sub_eq_zero.mp hdiff) hne

/-- When the two level energies $e_1(\xi), e_2(\xi)$ depend smoothly on an internal variable
$\xi(t)$, the derivative of the average energy decomposes into population-relaxation and
internal-variable terms $e_1 \rho_1' + e_2 \rho_2' + (\rho_1 e_1' + \rho_2 e_2') \xi'$. -/
theorem hasDerivAt_twoLevelAvgEnergy_internal {ρ₁ ρ₂ e₁ e₂ ξ : ℝ → ℝ}
    {ρ₁' ρ₂' de₁ de₂ ξ' t : ℝ}
    (hρ₁ : HasDerivAt ρ₁ ρ₁' t) (hρ₂ : HasDerivAt ρ₂ ρ₂' t)
    (hξ : HasDerivAt ξ ξ' t)
    (he₁ : HasDerivAt e₁ de₁ (ξ t)) (he₂ : HasDerivAt e₂ de₂ (ξ t)) :
    HasDerivAt (fun s ↦ twoLevelAvgEnergy (ρ₁ s) (ρ₂ s) (e₁ (ξ s)) (e₂ (ξ s)))
      (e₁ (ξ t) * ρ₁' + e₂ (ξ t) * ρ₂' + (ρ₁ t * de₁ + ρ₂ t * de₂) * ξ') t := by
  have hce₁ : HasDerivAt (fun s ↦ e₁ (ξ s)) (de₁ * ξ') t := he₁.comp t hξ
  have hce₂ : HasDerivAt (fun s ↦ e₂ (ξ s)) (de₂ * ξ') t := he₂.comp t hξ
  have hprod := (hρ₁.fun_mul hce₁).fun_add (hρ₂.fun_mul hce₂)
  change HasDerivAt (fun i ↦ ρ₁ i * e₁ (ξ i) + ρ₂ i * e₂ (ξ i)) _ t
  convert hprod using 1
  ring

/-- Conservation of average energy ($e' = 0$) and probability ($\rho_1' + \rho_2' = 0$) in a
two-level isolated system with internal variable $\xi(t)$ couples $\rho_1'$ and $\xi'$ via
$(e_1(\xi) - e_2(\xi)) \rho_1' + (\rho_1 e_1'(\xi) + \rho_2 e_2'(\xi)) \xi' = 0$. -/
theorem twoLevel_internal_var_balance {ρ₁ ρ₂ e₁ e₂ ξ : ℝ → ℝ}
    {ρ₁' ρ₂' de₁ de₂ ξ' t : ℝ}
    (hρ₁ : HasDerivAt ρ₁ ρ₁' t) (hρ₂ : HasDerivAt ρ₂ ρ₂' t)
    (hξ : HasDerivAt ξ ξ' t)
    (he₁ : HasDerivAt e₁ de₁ (ξ t)) (he₂ : HasDerivAt e₂ de₂ (ξ t))
    (hsum : ρ₁' + ρ₂' = 0)
    (hconst : HasDerivAt (fun s ↦ twoLevelAvgEnergy (ρ₁ s) (ρ₂ s) (e₁ (ξ s)) (e₂ (ξ s))) 0 t) :
    (e₁ (ξ t) - e₂ (ξ t)) * ρ₁' + (ρ₁ t * de₁ + ρ₂ t * de₂) * ξ' = 0 := by
  have htot := (hasDerivAt_twoLevelAvgEnergy_internal hρ₁ hρ₂ hξ he₁ he₂).unique hconst
  have hρ₂' : ρ₂' = -ρ₁' := eq_neg_of_add_eq_zero_right hsum
  rw [hρ₂'] at htot
  linear_combination htot

/-- Nonzero population relaxation ($\rho_1' \neq 0$) between distinct levels
$e_1(\xi(t)) \neq e_2(\xi(t))$ at constant average energy forces $\xi'(t) \neq 0$. -/
theorem twoLevel_internal_deriv_ne_zero {ρ₁ ρ₂ e₁ e₂ ξ : ℝ → ℝ}
    {ρ₁' ρ₂' de₁ de₂ ξ' t : ℝ}
    (hρ₁ : HasDerivAt ρ₁ ρ₁' t) (hρ₂ : HasDerivAt ρ₂ ρ₂' t)
    (hξ : HasDerivAt ξ ξ' t)
    (he₁ : HasDerivAt e₁ de₁ (ξ t)) (he₂ : HasDerivAt e₂ de₂ (ξ t))
    (hsum : ρ₁' + ρ₂' = 0)
    (hconst : HasDerivAt (fun s ↦ twoLevelAvgEnergy (ρ₁ s) (ρ₂ s) (e₁ (ξ s)) (e₂ (ξ s))) 0 t)
    (hne : e₁ (ξ t) ≠ e₂ (ξ t)) (hρ₁_ne : ρ₁' ≠ 0) :
    ξ' ≠ 0 := by
  intro hξ0
  have hbal := twoLevel_internal_var_balance hρ₁ hρ₂ hξ he₁ he₂ hsum hconst
  rw [hξ0, mul_zero, add_zero] at hbal
  rcases mul_eq_zero.mp hbal with hdiff | h0
  · exact hne (sub_eq_zero.mp hdiff)
  · exact hρ₁_ne h0

/-- Microstate energy $E_k = \sum_l N_l e_l$ of a particle distribution across single-particle
levels indexed by a finite type $\iota$. -/
def multiLevelMicroEnergy {ι : Type*} [Fintype ι] (occ : ι → ℕ) (levelEnergy : ι → ℝ) : ℝ :=
  ∑ l : ι, (occ l : ℝ) * levelEnergy l

lemma multiLevelMicroEnergy_def {ι : Type*} [Fintype ι] (occ : ι → ℕ) (levelEnergy : ι → ℝ) :
    multiLevelMicroEnergy occ levelEnergy = ∑ l : ι, (occ l : ℝ) * levelEnergy l := rfl

/-- Time derivative of `multiLevelMicroEnergy` when single-particle levels depend smoothly on an
internal variable $\xi(t)$ at fixed occupation numbers $N_l$. -/
theorem hasDerivAt_multiLevelMicroEnergy {ι : Type*} [Fintype ι] (occ : ι → ℕ)
    {levelEnergy : ι → ℝ → ℝ} {dLevel : ι → ℝ} {ξ : ℝ → ℝ} {ξ' t : ℝ}
    (hξ : HasDerivAt ξ ξ' t)
    (hl : ∀ l : ι, HasDerivAt (levelEnergy l) (dLevel l) (ξ t)) :
    HasDerivAt (fun s ↦ multiLevelMicroEnergy occ (fun l ↦ levelEnergy l (ξ s)))
      ((∑ l : ι, (occ l : ℝ) * dLevel l) * ξ') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ l : ι, (occ l : ℝ) * levelEnergy l (ξ s))
      (∑ l : ι, (occ l : ℝ) * (dLevel l * ξ')) t :=
    HasDerivAt.fun_sum fun l _ ↦ ((hl l).comp t hξ).const_mul (occ l : ℝ)
  change HasDerivAt (fun s ↦ ∑ l : ι, (occ l : ℝ) * levelEnergy l (ξ s)) _ t
  convert hsum using 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end InternalVariables

/-! ### 2. Composite two-subsystem diathermal relaxation -/

section CompositeTwoSubsystem

/-- Left subsystem energy $E_1 = (E + \xi) / 2$ parameterized by total energy $E = E_1 + E_2$ and
energy imbalance $\xi = E_1 - E_2$. -/
def compositeSubEnergyLeft (E ξ : ℝ) : ℝ :=
  (E + ξ) / 2

/-- Right subsystem energy $E_2 = (E - \xi) / 2$ parameterized by total energy $E = E_1 + E_2$ and
energy imbalance $\xi = E_1 - E_2$. -/
def compositeSubEnergyRight (E ξ : ℝ) : ℝ :=
  (E - ξ) / 2

@[simp, grind =]
lemma compositeSubEnergy_add (E ξ : ℝ) :
    compositeSubEnergyLeft E ξ + compositeSubEnergyRight E ξ = E := by
  simp only [compositeSubEnergyLeft, compositeSubEnergyRight]
  ring

@[simp, grind =]
lemma compositeSubEnergy_sub (E ξ : ℝ) :
    compositeSubEnergyLeft E ξ - compositeSubEnergyRight E ξ = ξ := by
  simp only [compositeSubEnergyLeft, compositeSubEnergyRight]
  ring

/-- Additive internal-equilibrium entropy $S(E, \xi) = S_1((E + \xi)/2) + S_2((E - \xi)/2)$ of a
composite isolated system formed by two diathermally coupled subsystems. -/
def compositeEntropy (S₁ S₂ : ℝ → ℝ) (E ξ : ℝ) : ℝ :=
  S₁ (compositeSubEnergyLeft E ξ) + S₂ (compositeSubEnergyRight E ξ)

lemma compositeEntropy_def (S₁ S₂ : ℝ → ℝ) (E ξ : ℝ) :
    compositeEntropy S₁ S₂ E ξ =
      S₁ (compositeSubEnergyLeft E ξ) + S₂ (compositeSubEnergyRight E ξ) := rfl

/-- Harmonic-mean internal-equilibrium temperature $T = 2 T_1 T_2 / (T_1 + T_2)$ of two
diathermally coupled subsystems at temperatures $T_1$ and $T_2$. -/
def compositeTemp (T₁ T₂ : ℝ) : ℝ :=
  2 * T₁ * T₂ / (T₁ + T₂)

lemma compositeTemp_def (T₁ T₂ : ℝ) :
    compositeTemp T₁ T₂ = 2 * T₁ * T₂ / (T₁ + T₂) := rfl

/-- Affinity $A = (T_2 - T_1) / (T_1 + T_2)$ conjugate to the energy imbalance $\xi = E_1 - E_2$
between two diathermally coupled subsystems at temperatures $T_1$ and $T_2$. -/
def compositeAffinity (T₁ T₂ : ℝ) : ℝ :=
  (T₂ - T₁) / (T₁ + T₂)

lemma compositeAffinity_def (T₁ T₂ : ℝ) :
    compositeAffinity T₁ T₂ = (T₂ - T₁) / (T₁ + T₂) := rfl

@[simp, grind =]
lemma compositeTemp_self {T : ℝ} (hT : T ≠ 0) :
    compositeTemp T T = T := by
  have h2T : T + T ≠ 0 := by
    intro h
    apply hT
    linarith
  rw [compositeTemp_def]
  field_simp
  ring

@[simp, grind =]
lemma compositeAffinity_self {T : ℝ} (hT : T ≠ 0) :
    compositeAffinity T T = 0 := by
  have h2T : T + T ≠ 0 := by
    intro h
    apply hT
    linarith
  rw [compositeAffinity_def, div_eq_iff h2T]
  ring

/-- Partial derivative $\partial S / \partial E = (T_1^{-1} + T_2^{-1}) / 2$ of the two-subsystem
entropy $S(E, \xi)$. -/
theorem hasDerivAt_compositeEntropy_energy {S₁ S₂ : ℝ → ℝ} {E ξ T₁ T₂ : ℝ}
    (hS₁ : HasDerivAt S₁ T₁⁻¹ (compositeSubEnergyLeft E ξ))
    (hS₂ : HasDerivAt S₂ T₂⁻¹ (compositeSubEnergyRight E ξ)) :
    HasDerivAt (fun e ↦ compositeEntropy S₁ S₂ e ξ) ((T₁⁻¹ + T₂⁻¹) / 2) E := by
  have hL : HasDerivAt (fun e ↦ compositeSubEnergyLeft e ξ) (1 / 2) E := by
    simpa [compositeSubEnergyLeft] using ((hasDerivAt_id E).add_const ξ).div_const 2
  have hR : HasDerivAt (fun e ↦ compositeSubEnergyRight e ξ) (1 / 2) E := by
    simpa [compositeSubEnergyRight] using ((hasDerivAt_id E).sub_const ξ).div_const 2
  have hadd := (hS₁.comp E hL).fun_add (hS₂.comp E hR)
  convert hadd using 1
  · rfl
  · ring

/-- Partial derivative $\partial S / \partial \xi = (T_1^{-1} - T_2^{-1}) / 2$ of the two-subsystem
entropy $S(E, \xi)$ with respect to $\xi = E_1 - E_2$. -/
theorem hasDerivAt_compositeEntropy_internal {S₁ S₂ : ℝ → ℝ} {E ξ T₁ T₂ : ℝ}
    (hS₁ : HasDerivAt S₁ T₁⁻¹ (compositeSubEnergyLeft E ξ))
    (hS₂ : HasDerivAt S₂ T₂⁻¹ (compositeSubEnergyRight E ξ)) :
    HasDerivAt (fun u ↦ compositeEntropy S₁ S₂ E u) ((T₁⁻¹ - T₂⁻¹) / 2) ξ := by
  have hL : HasDerivAt (fun u ↦ compositeSubEnergyLeft E u) (1 / 2) ξ := by
    simpa [compositeSubEnergyLeft] using ((hasDerivAt_id ξ).const_add E).div_const 2
  have hR : HasDerivAt (fun u ↦ compositeSubEnergyRight E u) (-(1 / 2)) ξ := by
    have hsub : HasDerivAt (fun u ↦ E - u) (-1) ξ := (hasDerivAt_id ξ).const_sub E
    convert hsub.div_const 2 using 1
    · ext u
      simp [compositeSubEnergyRight, div_eq_mul_inv]
    · ring
  have hadd := (hS₁.comp ξ hL).fun_add (hS₂.comp ξ hR)
  convert hadd using 1
  · rfl
  · ring

/-- Isoenergetic entropy rate $S'(t) = (A / T) \xi'(t) = \frac{T_2 - T_1}{2 T_1 T_2} \xi'(t)$
during diathermal relaxation at constant total energy $E$. -/
theorem hasDerivAt_compositeEntropy_isoenergetic {S₁ S₂ ξ : ℝ → ℝ} {E T₁ T₂ ξ' t : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hsum : T₁ + T₂ ≠ 0)
    (hξ : HasDerivAt ξ ξ' t)
    (hS₁ : HasDerivAt S₁ T₁⁻¹ (compositeSubEnergyLeft E (ξ t)))
    (hS₂ : HasDerivAt S₂ T₂⁻¹ (compositeSubEnergyRight E (ξ t))) :
    HasDerivAt (fun s ↦ compositeEntropy S₁ S₂ E (ξ s))
      (compositeAffinity T₁ T₂ / compositeTemp T₁ T₂ * ξ') t := by
  have hcomp : HasDerivAt (fun s ↦ compositeEntropy S₁ S₂ E (ξ s))
      ((T₁⁻¹ - T₂⁻¹) / 2 * ξ') t :=
    (hasDerivAt_compositeEntropy_internal hS₁ hS₂).comp t hξ
  convert hcomp using 1
  rw [compositeAffinity_def, compositeTemp_def]
  field_simp

end CompositeTwoSubsystem

/-! ### 3. Parameterized Hamiltonian trajectories and temporal bijections -/

section HamiltonianStepDef

/-- Hamilton's canonical velocity relation $\dot{q} = \nabla_p \mathcal{H}$,
$\dot{p} = -\nabla_q \mathcal{H}$ on a phase space $Q \times Q$. -/
def IsHamiltonianStep {Q : Type*} [Neg Q] (gradQ gradP q' p' : Q) : Prop :=
  q' = gradP ∧ p' = -gradQ

lemma isHamiltonianStep_def {Q : Type*} [Neg Q] (gradQ gradP q' p' : Q) :
    IsHamiltonianStep gradQ gradP q' p' ↔ q' = gradP ∧ p' = -gradQ := Iff.rfl

end HamiltonianStepDef

section HamiltonianSymplectic

variable {Q Z : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Symplectic cancellation: along any velocity $(q', p')$ obeying Hamilton's equations
`IsHamiltonianStep gradQ gradP q' p'`, the phase-space directional derivative
$\langle \nabla_q \mathcal{H}, q' \rangle + \langle \nabla_p \mathcal{H}, p' \rangle$ vanishes
identically. -/
theorem hamiltonian_symplectic_cancel {gradQ gradP q' p' : Q}
    (hStep : IsHamiltonianStep gradQ gradP q' p') :
    ⟪gradQ, q'⟫_ℝ + ⟪gradP, p'⟫_ℝ = 0 := by
  rcases hStep with ⟨rfl, rfl⟩
  rw [inner_neg_right, real_inner_comm q' gradQ, add_neg_cancel]

/-- Along any solution $(q(t), p(t))$ of Hamilton's equations for a parameterized Hamiltonian
$\mathcal{H}((q, p), Z^E(t))$, the phase-space derivative cancels and only the parameter variation
$(\partial \mathcal{H} / \partial Z^E) \cdot (Z^E)'(t)$ contributes to $d\mathcal{H}/dt$. -/
theorem hasDerivAt_hamiltonian_along_trajectory {H : (Q × Q) × Z → ℝ}
    {q p : ℝ → Q} {zParam : ℝ → Z} {gradQ gradP q' p' : Q}
    {dZ : Z →L[ℝ] ℝ} {zParam' : Z} {t : ℝ}
    (hH : HasFDerivAt H
      (((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)).coprod dZ)
      ((q t, p t), zParam t))
    (hq : HasDerivAt q q' t) (hp : HasDerivAt p p' t)
    (hStep : IsHamiltonianStep gradQ gradP q' p')
    (hz : HasDerivAt zParam zParam' t) :
    HasDerivAt (fun s ↦ H ((q s, p s), zParam s)) (dZ zParam') t := by
  have hqp : HasDerivAt (fun s ↦ (q s, p s)) (q', p') t := hq.prodMk hp
  have hfull : HasDerivAt (fun s ↦ ((q s, p s), zParam s)) ((q', p'), zParam') t :=
    hqp.prodMk hz
  have hcomp : HasDerivAt (fun s ↦ H ((q s, p s), zParam s))
      ((((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)).coprod dZ) ((q', p'), zParam')) t :=
    hH.comp_hasDerivAt t hfull
  convert hcomp using 1
  rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, innerSL_apply_apply, hamiltonian_symplectic_cancel hStep, zero_add]

/-- At fixed work parameter ($(Z^E)'(t) = 0$), the Hamiltonian energy remains constant along any
Hamiltonian trajectory. -/
theorem hasDerivAt_hamiltonian_const_param {H : (Q × Q) × Z → ℝ}
    {q p : ℝ → Q} {z₀ : Z} {gradQ gradP q' p' : Q} {dZ : Z →L[ℝ] ℝ} {t : ℝ}
    (hH : HasFDerivAt H
      (((innerSL ℝ gradQ).coprod (innerSL ℝ gradP)).coprod dZ)
      ((q t, p t), z₀))
    (hq : HasDerivAt q q' t) (hp : HasDerivAt p p' t)
    (hStep : IsHamiltonianStep gradQ gradP q' p') :
    HasDerivAt (fun s ↦ H ((q s, p s), z₀)) 0 t := by
  simpa using hasDerivAt_hamiltonian_along_trajectory hH hq hp hStep (hasDerivAt_const t z₀)

end HamiltonianSymplectic

section ScalingPhaseEquiv

/-- Concrete canonical symplectic rescaling bijection
$(q, p) \mapsto ((L_2 / L_1) q, (L_1 / L_2) p)$ on phase space $Q \times Q$ between nonzero
length scales $L_1, L_2$. -/
def scalingPhaseEquiv (Q : Type*) [AddCommGroup Q] [Module ℝ Q]
    {L₁ L₂ : ℝ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) : (Q × Q) ≃ (Q × Q) where
  toFun qp := ((L₂ / L₁) • qp.1, (L₁ / L₂) • qp.2)
  invFun qp := ((L₁ / L₂) • qp.1, (L₂ / L₁) • qp.2)
  left_inv qp := by
    ext <;> simp [smul_smul, div_mul_div_cancel₀ hL₁, div_mul_div_cancel₀ hL₂,
      div_self hL₁, div_self hL₂]
  right_inv qp := by
    ext <;> simp [smul_smul, div_mul_div_cancel₀ hL₁, div_mul_div_cancel₀ hL₂,
      div_self hL₁, div_self hL₂]

/-- The symplectic scaling map `scalingPhaseEquiv` preserves the canonical pairing
$\langle q, p \rangle_{\mathbb{R}}$ on $Q \times Q$. -/
theorem scalingPhaseEquiv_inner_invariant {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {L₁ L₂ : ℝ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (qp : Q × Q) :
    ⟪(scalingPhaseEquiv Q hL₁ hL₂ qp).1, (scalingPhaseEquiv Q hL₁ hL₂ qp).2⟫_ℝ =
      ⟪qp.1, qp.2⟫_ℝ := by
  simp only [scalingPhaseEquiv, Equiv.coe_fn_mk, real_inner_smul_left, real_inner_smul_right]
  have hcancel : (L₂ / L₁) * (L₁ / L₂) = 1 := by field_simp
  linear_combination ⟪qp.1, qp.2⟫_ℝ * hcancel

end ScalingPhaseEquiv

section MicroForceWork

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Generalized microforce covector $\mathbf{F}_k^E = -\partial E_k / \partial \mathbf{Z}^E$
associated with a parameterized microstate energy function $E_k : Z \to \mathbb{R}$. -/
def genMicroForce (microEnergy : Z → ℝ) (z : Z) : Z →L[ℝ] ℝ :=
  -fderiv ℝ microEnergy z

lemma genMicroForce_def (microEnergy : Z → ℝ) (z : Z) :
    genMicroForce microEnergy z = -fderiv ℝ microEnergy z := rfl

/-- Generalized microwork rate $dW_k = \mathbf{F}_k^E \cdot d\mathbf{Z}^E$ performed by a
microstate along a parameter velocity $z' \in Z$. -/
def genMicroWorkRate (microEnergy : Z → ℝ) (z z' : Z) : ℝ :=
  genMicroForce microEnergy z z'

lemma genMicroWorkRate_def (microEnergy : Z → ℝ) (z z' : Z) :
    genMicroWorkRate microEnergy z z' = genMicroForce microEnergy z z' := rfl

@[simp, grind =]
lemma genMicroWorkRate_zero_right (microEnergy : Z → ℝ) (z : Z) :
    genMicroWorkRate microEnergy z 0 = 0 := by
  simp [genMicroWorkRate_def]

/-- Along any differentiable parameter trajectory $z(t)$, the microenergy rate equals the negative
of the generalized microwork rate: $dE_k / dt = -dW_k / dt$. -/
theorem hasDerivAt_microEnergy_neg_genMicroWorkRate {microEnergy : Z → ℝ} {zParam : ℝ → Z}
    {zParam' : Z} {t : ℝ}
    (hE : DifferentiableAt ℝ microEnergy (zParam t))
    (hz : HasDerivAt zParam zParam' t) :
    HasDerivAt (fun s ↦ microEnergy (zParam s))
      (-genMicroWorkRate microEnergy (zParam t) zParam') t := by
  have hcomp : HasDerivAt (fun s ↦ microEnergy (zParam s))
      ((fderiv ℝ microEnergy (zParam t)) zParam') t :=
    hE.hasFDerivAt.comp_hasDerivAt t hz
  convert hcomp using 1
  simp [genMicroWorkRate_def, genMicroForce_def]

end MicroForceWork

section TemporalMapping

/-- Invertible temporal trajectory bijection $\mathcal{T} : \alpha \simeq \alpha$ induced by a
reversible parameter-evolution propagator `flow` between $z_{\mathrm{in}}$ and
$z_{\mathrm{fin}}$. -/
def temporalMappingEquiv {Z α : Type*} (flow : Z → Z → α → α) (zIn zFin : Z)
    (hLeft : ∀ m, flow zFin zIn (flow zIn zFin m) = m)
    (hRight : ∀ m, flow zIn zFin (flow zFin zIn m) = m) : α ≃ α where
  toFun := flow zIn zFin
  invFun := flow zFin zIn
  left_inv := hLeft
  right_inv := hRight

@[simp, grind =]
lemma temporalMappingEquiv_apply {Z α : Type*} (flow : Z → Z → α → α) (zIn zFin : Z)
    (hLeft : ∀ m, flow zFin zIn (flow zIn zFin m) = m)
    (hRight : ∀ m, flow zIn zFin (flow zFin zIn m) = m) (m : α) :
    temporalMappingEquiv flow zIn zFin hLeft hRight m = flow zIn zFin m := rfl

@[simp, grind =]
lemma temporalMappingEquiv_symm_apply {Z α : Type*} (flow : Z → Z → α → α) (zIn zFin : Z)
    (hLeft : ∀ m, flow zFin zIn (flow zIn zFin m) = m)
    (hRight : ∀ m, flow zIn zFin (flow zFin zIn m) = m) (m : α) :
    (temporalMappingEquiv flow zIn zFin hLeft hRight).symm m = flow zFin zIn m := rfl

end TemporalMapping

/-! ### 4. Internal-equilibrium (IEQ) state-function derivatives -/

section IEQTemp

/-- Inverse internal-equilibrium temperature $\beta = \partial S / \partial E$ of a state-space
entropy function $S(E, x, \xi)$ at fixed observable $x \in X$ and internal variable
$\xi \in \Xi$. -/
def ieqInvTemp {X Ξ : Type*} (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) : ℝ :=
  deriv (fun e ↦ S (e, x, ξ)) E

lemma ieqInvTemp_def {X Ξ : Type*} (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) :
    ieqInvTemp S E x ξ = deriv (fun e ↦ S (e, x, ξ)) E := rfl

/-- Internal-equilibrium temperature $T = (\partial S / \partial E)^{-1}$ in the enlarged state
space $\mathbb{R} \times X \times \Xi$. -/
def ieqTemp {X Ξ : Type*} (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) : ℝ :=
  (ieqInvTemp S E x ξ)⁻¹

lemma ieqTemp_def {X Ξ : Type*} (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) :
    ieqTemp S E x ξ = (ieqInvTemp S E x ξ)⁻¹ := rfl

@[simp, grind =]
lemma ieqTemp_mul_ieqInvTemp {X Ξ : Type*} {S : ℝ × X × Ξ → ℝ} {E : ℝ} {x : X} {ξ : Ξ}
    (hβ : ieqInvTemp S E x ξ ≠ 0) :
    ieqTemp S E x ξ * ieqInvTemp S E x ξ = 1 :=
  inv_mul_cancel₀ hβ

end IEQTemp

section IEQForces

/-- Generalized observable force covector $T (\partial S / \partial \mathbf{X}^E)$ on the external
work-observable space $X$. -/
def obsForce {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) : X →L[ℝ] ℝ :=
  ieqTemp S E x ξ • fderiv ℝ (fun x' ↦ S (E, x', ξ)) x

lemma obsForce_def {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) :
    obsForce S E x ξ = ieqTemp S E x ξ • fderiv ℝ (fun x' ↦ S (E, x', ξ)) x := rfl

/-- Affinity covector $\mathbf{A} = T (\partial S / \partial \boldsymbol{\xi})$ conjugate to the
internal variables $\boldsymbol{\xi} \in \Xi$. -/
def affinity {X Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) : Ξ →L[ℝ] ℝ :=
  ieqTemp S E x ξ • fderiv ℝ (fun ξ' ↦ S (E, x, ξ')) ξ

lemma affinity_def {X Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    (S : ℝ × X × Ξ → ℝ) (E : ℝ) (x : X) (ξ : Ξ) :
    affinity S E x ξ = ieqTemp S E x ξ • fderiv ℝ (fun ξ' ↦ S (E, x, ξ')) ξ := rfl

/-- At an equilibrium point $\xi_{\mathrm{eq}}$ where the state-function entropy $S(E, x, \cdot)$
attains a local maximum, the affinity covector $\mathbf{A}$ vanishes identically. -/
theorem affinity_eq_zero_of_isLocalMax {X Ξ : Type*} [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    {S : ℝ × X × Ξ → ℝ} {E : ℝ} {x : X} {ξeq : Ξ}
    (hMax : IsLocalMax (fun ξ' ↦ S (E, x, ξ')) ξeq) :
    affinity S E x ξeq = 0 := by
  rw [affinity_def, hMax.fderiv_eq_zero, smul_zero]

/-- On the two-subsystem diathermal entropy `compositeEntropy`, `ieqTemp` recovers the harmonic
mean temperature `compositeTemp T₁ T₂ = 2 T₁ T₂ / (T₁ + T₂)`. -/
theorem compositeEntropy_ieqTemp_eq {S₁ S₂ : ℝ → ℝ} {E ξ T₁ T₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hsum : T₁ + T₂ ≠ 0)
    (hS₁ : HasDerivAt S₁ T₁⁻¹ (compositeSubEnergyLeft E ξ))
    (hS₂ : HasDerivAt S₂ T₂⁻¹ (compositeSubEnergyRight E ξ)) :
    ieqTemp (fun p : ℝ × Unit × ℝ ↦ compositeEntropy S₁ S₂ p.1 p.2.2) E () ξ =
      compositeTemp T₁ T₂ := by
  rw [ieqTemp_def, ieqInvTemp_def, (hasDerivAt_compositeEntropy_energy hS₁ hS₂).deriv,
    compositeTemp_def]
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp
  ring

/-- On the two-subsystem diathermal entropy `compositeEntropy`, evaluating `affinity` at $1$
recovers `compositeAffinity T₁ T₂ = (T₂ - T₁) / (T₁ + T₂)`. -/
theorem compositeEntropy_affinity_eq {S₁ S₂ : ℝ → ℝ} {E ξ T₁ T₂ : ℝ}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) (hsum : T₁ + T₂ ≠ 0)
    (hS₁ : HasDerivAt S₁ T₁⁻¹ (compositeSubEnergyLeft E ξ))
    (hS₂ : HasDerivAt S₂ T₂⁻¹ (compositeSubEnergyRight E ξ)) :
    affinity (fun p : ℝ × Unit × ℝ ↦ compositeEntropy S₁ S₂ p.1 p.2.2) E () ξ 1 =
      compositeAffinity T₁ T₂ := by
  have hd : HasDerivAt
      (fun ξ' ↦ (fun p : ℝ × Unit × ℝ ↦ compositeEntropy S₁ S₂ p.1 p.2.2) (E, (), ξ'))
      ((T₁⁻¹ - T₂⁻¹) / 2) ξ :=
    hasDerivAt_compositeEntropy_internal hS₁ hS₂
  rw [affinity_def, smul_apply, smul_eq_mul,
    compositeEntropy_ieqTemp_eq hT₁ hT₂ hsum hS₁ hS₂, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    compositeTemp_def, compositeAffinity_def]
  field_simp

end IEQForces

end

end Papers.arxiv_2102_06122
