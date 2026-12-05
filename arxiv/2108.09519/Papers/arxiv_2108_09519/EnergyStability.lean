module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, Jeffrey W. Banks, William D.
   Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman,
   "High-order accurate schemes for Maxwell's equations with nonlinear active media and material
   interfaces", arXiv:2108.09519, https://arxiv.org/abs/2108.09519, DOI:
   https://doi.org/10.1016/j.jcp.2022.111051. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09519.GoverningEquations
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-Time $L^2$-Energy Stability of the Paired-Transition Maxwell–MLA System

Formalization of Appendix B (`tex/stability.tex`, Theorem 1) proving that the total $L^2$
energy $\mathcal{E}(t) = \mathcal{E}_0(t) + \mathcal{E}_{PN}(t)$ of the paired-transition
Maxwell–MLA initial-boundary-value problem admits bounded exponential growth
$\mathcal{E}(t) \le K_1 e^{K_2 t}$ for all $t \ge 0$.

## Main declarations

* `Papers.arxiv_2108_09519.TransitionPair`, `Papers.arxiv_2108_09519.sigmaCoeff`,
  `Papers.arxiv_2108_09519.PairedMaxwellMLAParams`: paired-transition active medium
  formulation (Appendix B).
* `Papers.arxiv_2108_09519.FourLevelActiveParams.toPairedParams`: canonical embedding of the
  four-level active medium into `PairedMaxwellMLAParams 4` with $\mathcal{T} = \{(3,0), (2,1)\}$.
* `Papers.arxiv_2108_09519.kappaOmegaSum`, `Papers.arxiv_2108_09519.energyScaleDelta`:
  energy scaling weights $\mathcal{K}$ and $\delta_{ji}$ (`tex/stability.tex`, lines 242–245).
* `Papers.arxiv_2108_09519.emEnergy`, `Papers.arxiv_2108_09519.pnEnergy`,
  `Papers.arxiv_2108_09519.totalEnergy`: electromagnetic energy $\mathcal{E}_0(t)$,
  polarization–population energy $\mathcal{E}_{PN}(t)$, and total energy $\mathcal{E}(t)$.
* `Papers.arxiv_2108_09519.pnEnergy_exp_bound`: exponential bound
  $\mathcal{E}_{PN}(t) \le \mathcal{E}_{PN}(0) e^{C_\alpha t}$.
* `Papers.arxiv_2108_09519.totalPolarization_deriv_normSq_le`: sharp polarization-rate bound
  $\|\partial_t \mathbf{P}(t)\|_{L^2}^2 \le K_p \mathcal{E}_{PN}(t)$ with
  $K_p = 2 |\mathcal{T}| \sum_{ji \in \mathcal{T}} \delta_{ji}^{-1}$.
* `Papers.arxiv_2108_09519.totalEnergy_inhomogeneous_bound`: integrated inhomogeneous energy
  estimate (`tex/stability.tex`, line 341) for $C_\alpha \ne 1$ and $C_\alpha = 1$.
* `Papers.arxiv_2108_09519.maxwellMLA_longTime_energy_stability`: main theorem (Appendix B,
  Theorem 1, `tex/stability.tex`, lines 348–362) establishing $\exists K_1 > 0, \exists K_2 > 0,
  \forall t \ge 0, \mathcal{E}(t) \le K_1 e^{K_2 t}$.

## Source correspondence

* Appendix B (`tex/stability.tex`, paired-transition system, energy identities, and Theorem 1 at
  lines 348–362)

## Formalization notes

* The intermediate polarization-rate inequality in Appendix B (`tex/stability.tex`, lines 295–296)
  states $\|\partial_t \mathbf{P}\|^2 = \sum_{ji \in \mathcal{T}} \|\partial_t \mathbf{P}_{ji}\|^2
  \le (\min_{ji \in \mathcal{T}} \delta_{ji}^{-1}) \mathcal{E}_{PN}$; for $|\mathcal{T}| \ge 2$
  or unequal weights $\delta_{ji}$, the valid bound uses
  $K_p = 2 |\mathcal{T}| \sum_{ji \in \mathcal{T}} \delta_{ji}^{-1}$ (proved in
  `totalPolarization_deriv_normSq_le`; counterexample in `ExamplesAndCounterexamples.lean`),
  preserving Theorem 1 verbatim.
-/

public section

namespace Papers.arxiv_2108_09519

open MeasureTheory Set

/-- An ordered atomic transition pair $(j, i)$ with $0 \le i < j < \mathcal{N}_n$
(`tex/stability.tex`, line 170). -/
@[ext]
structure TransitionPair (Nn : ℕ) where
  /-- Upper atomic energy level $j$. -/
  upper : Fin Nn
  /-- Lower atomic energy level $i$. -/
  lower : Fin Nn
  /-- Strict level ordering $i < j$. -/
  lower_lt_upper : lower < upper
  deriving DecidableEq

/-- Signed incidence coefficient $\sigma_{\ell, (j,i)} \in \{+1, -1, 0\}$ (`tex/stability.tex`,
`\eqref{eq:Nelleqn}`, lines 188–191). -/
def sigmaCoeff {Nn : ℕ} (pair : TransitionPair Nn) (ℓ : Fin Nn) : ℝ :=
  if ℓ = pair.upper then 1 else if ℓ = pair.lower then -1 else 0

/-- Summing $\sigma_{\ell, (j,i)} N_\ell$ over $\ell \in \mathrm{Fin}\,\mathcal{N}_n$ extracts
$N_j - N_i = -(N_i - N_j)$. -/
lemma sum_sigmaCoeff_mul {Nn : ℕ} (pair : TransitionPair Nn) (f : Fin Nn → ℝ) :
    ∑ ℓ : Fin Nn, sigmaCoeff pair ℓ * f ℓ = f pair.upper - f pair.lower := by
  have hne : pair.lower ≠ pair.upper := ne_of_lt pair.lower_lt_upper
  have hsplit : ∀ ℓ : Fin Nn,
      sigmaCoeff pair ℓ * f ℓ =
        (if ℓ = pair.upper then f pair.upper else 0) +
        (if ℓ = pair.lower then -f pair.lower else 0) := by
    intro ℓ
    by_cases hu : ℓ = pair.upper
    · subst hu
      simp [sigmaCoeff, Ne.symm hne]
    · by_cases hl : ℓ = pair.lower
      · subst hl
        simp [sigmaCoeff, hne]
      · simp [sigmaCoeff, hu, hl]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
  ring

/-- Parameters for the paired-transition Maxwell–MLA system (`tex/stability.tex`,
`\eqref{eqn:paired-system}`, `\eqref{eq:Pjieqn}`, `\eqref{eq:Nelleqn}`). -/
@[ext]
structure PairedMaxwellMLAParams (Nn : ℕ) where
  /-- Vacuum permittivity $\varepsilon_0 > 0$. -/
  eps0 : ℝ
  /-- Vacuum permeability $\mu_0 > 0$. -/
  mu0 : ℝ
  /-- Reduced Planck constant $\hbar > 0$. -/
  hbar : ℝ
  /-- Nonempty finite set $\mathcal{T}$ of active transition pairs $(j, i)$ with $i < j$. -/
  transitions : Finset (TransitionPair Nn)
  /-- Polarization damping coefficients $\gamma_{ji} \ge 0$. -/
  gamma : TransitionPair Nn → ℝ
  /-- Transition frequencies $\omega_{ji} > 0$. -/
  omega : TransitionPair Nn → ℝ
  /-- Polarization coupling strengths $\kappa_{ji} > 0$. -/
  kappa : TransitionPair Nn → ℝ
  /-- Linear population relaxation matrix $\alpha_{\ell k}$. -/
  alpha : Matrix (Fin Nn) (Fin Nn) ℝ
  /-- Positivity of $\varepsilon_0$. -/
  eps0_pos : 0 < eps0
  /-- Positivity of $\mu_0$. -/
  mu0_pos : 0 < mu0
  /-- Positivity of $\hbar$. -/
  hbar_pos : 0 < hbar
  /-- Nonemptiness of the active transition set $\mathcal{T}$. -/
  transitions_nonempty : transitions.Nonempty
  /-- Non-negativity of damping $\gamma_{ji} \ge 0$. -/
  gamma_nonneg : ∀ pair ∈ transitions, 0 ≤ gamma pair
  /-- Positivity of transition frequency $\omega_{ji} > 0$. -/
  omega_pos : ∀ pair ∈ transitions, 0 < omega pair
  /-- Positivity of coupling constant $\kappa_{ji} > 0$. -/
  kappa_pos : ∀ pair ∈ transitions, 0 < kappa pair

/-- Canonical embedding of `FourLevelActiveParams` into `PairedMaxwellMLAParams 4` with
$\mathcal{T} = \{(3, 0), (2, 1)\}$ (`tex/stability.tex`, line 176). -/
@[expose] noncomputable def FourLevelActiveParams.toPairedParams (q : FourLevelActiveParams) :
    PairedMaxwellMLAParams 4 where
  eps0 := q.eps0
  mu0 := q.mu0
  hbar := q.hbar
  transitions := {⟨3, 0, by decide⟩, ⟨2, 1, by decide⟩}
  gamma := fun p ↦ if p.upper = 3 then q.gamma30 else q.gamma21
  omega := fun p ↦ if p.upper = 3 then q.omega30 else q.omega21
  kappa := fun p ↦ if p.upper = 3 then q.kappa30 else q.kappa21
  alpha := Matrix.of
    ![![0, q.tau10⁻¹, 0, q.tau30⁻¹],
      ![0, -q.tau10⁻¹, q.tau21⁻¹, 0],
      ![0, 0, -q.tau21⁻¹, q.tau32⁻¹],
      ![0, 0, 0, -q.tau30⁻¹ - q.tau32⁻¹]]
  eps0_pos := q.eps0_pos
  mu0_pos := q.mu0_pos
  hbar_pos := q.hbar_pos
  transitions_nonempty := ⟨⟨3, 0, by decide⟩, by simp⟩
  gamma_nonneg := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simpa using q.gamma30_nonneg
    · simpa using q.gamma21_nonneg
  omega_pos := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simpa using q.omega30_pos
    · simpa using q.omega21_pos
  kappa_pos := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simpa using q.kappa30_pos
    · simpa using q.kappa21_pos

lemma FourLevelActiveParams.toPairedParams_transitions (q : FourLevelActiveParams) :
    q.toPairedParams.transitions = {⟨3, 0, by decide⟩, ⟨2, 1, by decide⟩} := rfl

@[simp] lemma FourLevelActiveParams.toPairedParams_gamma (q : FourLevelActiveParams)
    (p : TransitionPair 4) :
    q.toPairedParams.gamma p = if p.upper = 3 then q.gamma30 else q.gamma21 := rfl

@[simp] lemma FourLevelActiveParams.toPairedParams_omega (q : FourLevelActiveParams)
    (p : TransitionPair 4) :
    q.toPairedParams.omega p = if p.upper = 3 then q.omega30 else q.omega21 := rfl

@[simp] lemma FourLevelActiveParams.toPairedParams_kappa (q : FourLevelActiveParams)
    (p : TransitionPair 4) :
    q.toPairedParams.kappa p = if p.upper = 3 then q.kappa30 else q.kappa21 := rfl

/-- Total energy scaling constant $\mathcal{K} := \sum_{(j,i) \in \mathcal{T}}
\kappa_{ji} \hbar \omega_{ji}$ (`tex/stability.tex`, line 243). -/
@[expose] noncomputable def kappaOmegaSum {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) : ℝ :=
  ∑ pair ∈ p.transitions, p.kappa pair * p.hbar * p.omega pair

lemma kappaOmegaSum_def {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) :
    kappaOmegaSum p = ∑ pair ∈ p.transitions, p.kappa pair * p.hbar * p.omega pair := rfl

/-- Positivity $\mathcal{K} > 0$. -/
theorem kappaOmegaSum_pos {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) :
    0 < kappaOmegaSum p := by
  refine Finset.sum_pos (fun pair hpair ↦ ?_) p.transitions_nonempty
  exact mul_pos (mul_pos (p.kappa_pos pair hpair) p.hbar_pos) (p.omega_pos pair hpair)

/-- Pair-specific energy weight $\delta_{ji} := \frac{\mathcal{K}}{\kappa_{ji} \hbar \omega_{ji}}$
(`tex/stability.tex`, line 244). -/
@[expose] noncomputable def energyScaleDelta {Nn : ℕ} (p : PairedMaxwellMLAParams Nn)
    (pair : TransitionPair Nn) : ℝ :=
  kappaOmegaSum p / (p.kappa pair * p.hbar * p.omega pair)

lemma energyScaleDelta_def {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (pair : TransitionPair Nn) :
    energyScaleDelta p pair = kappaOmegaSum p / (p.kappa pair * p.hbar * p.omega pair) := rfl

/-- Positivity $\delta_{ji} > 0$ for every $(j, i) \in \mathcal{T}$. -/
theorem energyScaleDelta_pos {Nn : ℕ} (p : PairedMaxwellMLAParams Nn)
    {pair : TransitionPair Nn} (hpair : pair ∈ p.transitions) :
    0 < energyScaleDelta p pair :=
  div_pos (kappaOmegaSum_pos p)
    (mul_pos (mul_pos (p.kappa_pos pair hpair) p.hbar_pos) (p.omega_pos pair hpair))

/-- Key cancellation identity $\delta_{ji} \kappa_{ji} = \frac{\mathcal{K}}{\hbar \omega_{ji}}$
(`tex/stability.tex`, line 249). -/
lemma energyScaleDelta_mul_kappa {Nn : ℕ} (p : PairedMaxwellMLAParams Nn)
    {pair : TransitionPair Nn} (hpair : pair ∈ p.transitions) :
    energyScaleDelta p pair * p.kappa pair = kappaOmegaSum p / (p.hbar * p.omega pair) := by
  have hk : p.kappa pair ≠ 0 := ne_of_gt (p.kappa_pos pair hpair)
  have hh : p.hbar ≠ 0 := ne_of_gt p.hbar_pos
  have ho : p.omega pair ≠ 0 := ne_of_gt (p.omega_pos pair hpair)
  unfold energyScaleDelta
  field_simp [hk, hh, ho]

/-- Spatial $L^2(\Omega)$ inner product $\langle \mathbf{f}, \mathbf{g} \rangle_\Omega =
\int_\Omega \mathbf{f}(\mathbf{x}) \cdot \mathbf{g}(\mathbf{x}) \, d\mathbf{x}$
(`tex/stability.tex`, line 210). -/
@[expose] noncomputable def domainInnerVec (Ω : Set Euclid3) (f g : Euclid3 → Euclid3) : ℝ :=
  ∫ x in Ω, inner ℝ (f x) (g x)

lemma domainInnerVec_def (Ω : Set Euclid3) (f g : Euclid3 → Euclid3) :
    domainInnerVec Ω f g = ∫ x in Ω, inner ℝ (f x) (g x) := rfl

/-- Spatial $L^2(\Omega)$ inner product $\langle f, g \rangle_\Omega =
\int_\Omega f(\mathbf{x}) g(\mathbf{x}) \, d\mathbf{x}$ (`tex/stability.tex`, line 205). -/
@[expose] noncomputable def domainInnerScalar (Ω : Set Euclid3) (f g : Euclid3 → ℝ) : ℝ :=
  ∫ x in Ω, f x * g x

lemma domainInnerScalar_def (Ω : Set Euclid3) (f g : Euclid3 → ℝ) :
    domainInnerScalar Ω f g = ∫ x in Ω, f x * g x := rfl

/-- Spatial $L^2(\Omega)$ squared norm $\|\mathbf{f}\|_{L^2(\Omega)}^2 =
\int_\Omega \|\mathbf{f}(\mathbf{x})\|^2 \, d\mathbf{x}$. -/
@[expose] noncomputable def domainNormSqVec (Ω : Set Euclid3) (f : Euclid3 → Euclid3) : ℝ :=
  ∫ x in Ω, ‖f x‖ ^ 2

lemma domainNormSqVec_def (Ω : Set Euclid3) (f : Euclid3 → Euclid3) :
    domainNormSqVec Ω f = ∫ x in Ω, ‖f x‖ ^ 2 := rfl

/-- Spatial $L^2(\Omega)$ squared norm $\|f\|_{L^2(\Omega)}^2 =
\int_\Omega |f(\mathbf{x})|^2 \, d\mathbf{x}$. -/
@[expose] noncomputable def domainNormSqScalar (Ω : Set Euclid3) (f : Euclid3 → ℝ) : ℝ :=
  ∫ x in Ω, (f x) ^ 2

lemma domainNormSqScalar_def (Ω : Set Euclid3) (f : Euclid3 → ℝ) :
    domainNormSqScalar Ω f = ∫ x in Ω, (f x) ^ 2 := rfl

lemma domainNormSqVec_nonneg (Ω : Set Euclid3) (f : Euclid3 → Euclid3) :
    0 ≤ domainNormSqVec Ω f :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

lemma domainNormSqScalar_nonneg (Ω : Set Euclid3) (f : Euclid3 → ℝ) :
    0 ≤ domainNormSqScalar Ω f :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Electromagnetic field energy $\mathcal{E}_0(t) := \frac{\varepsilon_0}{2}
\|\mathbf{E}(t)\|_{L^2(\Omega)}^2 + \frac{\mu_0}{2} \|\mathbf{H}(t)\|_{L^2(\Omega)}^2$
(`tex/stability.tex`, line 224). -/
@[expose] noncomputable def emEnergy {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (E H : Euclid3 → ℝ → Euclid3) (t : ℝ) : ℝ :=
  (p.eps0 / 2) * domainNormSqVec Ω (fun x ↦ E x t) +
    (p.mu0 / 2) * domainNormSqVec Ω (fun x ↦ H x t)

lemma emEnergy_def {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (E H : Euclid3 → ℝ → Euclid3) (t : ℝ) :
    emEnergy p Ω E H t = (p.eps0 / 2) * domainNormSqVec Ω (fun x ↦ E x t) +
      (p.mu0 / 2) * domainNormSqVec Ω (fun x ↦ H x t) := rfl

/-- Polarization–population energy $\mathcal{E}_{PN}(t)$ (`tex/stability.tex`, `\eqref{eq:EPNdef}`,
lines 280–281). -/
@[expose] noncomputable def pnEnergy {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N : Fin Nn → Euclid3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ pair ∈ p.transitions, energyScaleDelta p pair *
    ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t) +
      ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x t))) +
  kappaOmegaSum p * (1 / 2) * ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x t)

lemma pnEnergy_def {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N : Fin Nn → Euclid3 → ℝ → ℝ) (t : ℝ) :
    pnEnergy p Ω P dP N t = (∑ pair ∈ p.transitions, energyScaleDelta p pair *
      ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t) +
        ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x t))) +
      kappaOmegaSum p * (1 / 2) * ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x t) := rfl

/-- Total $L^2$ energy $\mathcal{E}(t) := \mathcal{E}_0(t) + \mathcal{E}_{PN}(t)$
(`tex/stability.tex`, line 323 and Theorem lines 351–356). -/
@[expose] noncomputable def totalEnergy {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (E H : Euclid3 → ℝ → Euclid3)
    (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N : Fin Nn → Euclid3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  emEnergy p Ω E H t + pnEnergy p Ω P dP N t

lemma totalEnergy_def {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (E H : Euclid3 → ℝ → Euclid3) (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N : Fin Nn → Euclid3 → ℝ → ℝ) (t : ℝ) :
    totalEnergy p Ω E H P dP N t = emEnergy p Ω E H t + pnEnergy p Ω P dP N t := rfl

lemma emEnergy_nonneg {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (E H : Euclid3 → ℝ → Euclid3) (t : ℝ) :
    0 ≤ emEnergy p Ω E H t := by
  unfold emEnergy
  have he := p.eps0_pos
  have hm := p.mu0_pos
  have h1 := domainNormSqVec_nonneg Ω (fun x ↦ E x t)
  have h2 := domainNormSqVec_nonneg Ω (fun x ↦ H x t)
  positivity

private lemma pnEnergy_P_nonneg {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3) (t : ℝ) :
    0 ≤ ∑ pair ∈ p.transitions, energyScaleDelta p pair *
      ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t) +
        ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x t)) := by
  refine Finset.sum_nonneg fun pair hpair ↦ ?_
  have hd := energyScaleDelta_pos p hpair
  have ha := domainNormSqVec_nonneg Ω (fun x ↦ dP pair x t)
  have hb := domainNormSqVec_nonneg Ω (fun x ↦ P pair x t)
  positivity

private lemma pnEnergy_damping_nonneg {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3) (t : ℝ) :
    0 ≤ ∑ pair ∈ p.transitions, energyScaleDelta p pair * p.gamma pair *
      domainNormSqVec Ω (fun x ↦ dP pair x t) := by
  refine Finset.sum_nonneg fun pair hpair ↦ ?_
  have hd := energyScaleDelta_pos p hpair
  have hg := p.gamma_nonneg pair hpair
  have hn := domainNormSqVec_nonneg Ω (fun x ↦ dP pair x t)
  positivity

lemma pnEnergy_nonneg {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N : Fin Nn → Euclid3 → ℝ → ℝ) (t : ℝ) :
    0 ≤ pnEnergy p Ω P dP N t := by
  unfold pnEnergy
  have h1 := pnEnergy_P_nonneg p Ω P dP t
  have hK := kappaOmegaSum_pos p
  have h2 : 0 ≤ ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x t) :=
    Finset.sum_nonneg fun ℓ _ ↦ domainNormSqScalar_nonneg Ω (fun x ↦ N ℓ x t)
  positivity

lemma totalEnergy_nonneg {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) (Ω : Set Euclid3)
    (E H : Euclid3 → ℝ → Euclid3)
    (P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N : Fin Nn → Euclid3 → ℝ → ℝ) (t : ℝ) :
    0 ≤ totalEnergy p Ω E H P dP N t :=
  add_nonneg (emEnergy_nonneg p Ω E H t) (pnEnergy_nonneg p Ω P dP N t)

/-- Classical $L^2(\Omega)$-regular solution of the paired-transition Maxwell–MLA system on
$t \in [0, \infty)$ (`tex/stability.tex`, `\eqref{eqn:paired-system}`, `\eqref{eq:Pjieqn}`,
`\eqref{eq:Nelleqn}`), equipped with dissipative/conservative boundary flux
`boundaryFlux t ≤ 0` and differentiation-under-the-integral regularity for the $L^2$ energy
densities. -/
structure IsPairedMaxwellMLASolution {Nn : ℕ} (p : PairedMaxwellMLAParams Nn)
    (Ω : Set Euclid3)
    (E dE H dH : Euclid3 → ℝ → Euclid3)
    (P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3)
    (N dN : Fin Nn → Euclid3 → ℝ → ℝ)
    (boundaryFlux : ℝ → ℝ) : Prop where
  /-- Measurability of the spatial domain $\Omega \subseteq \mathbb{R}^3$. -/
  measurableSet_Ω : MeasurableSet Ω
  /-- Ampère–Maxwell equation `\eqref{eqn:ps_e}`:
  $\varepsilon_0 \partial_t \mathbf{E} = \nabla \times \mathbf{H} -
  \sum_{(j,i) \in \mathcal{T}} \partial_t \mathbf{P}_{ji}$. -/
  eq_E : ∀ x ∈ Ω, ∀ t ≥ (0 : ℝ),
    p.eps0 • dE x t = curlReal (fun y ↦ H y t) x - ∑ pair ∈ p.transitions, dP pair x t
  /-- Faraday's law `\eqref{eqn:ps_h}`:
  $\mu_0 \partial_t \mathbf{H} = -\nabla \times \mathbf{E}$. -/
  eq_H : ∀ x ∈ Ω, ∀ t ≥ (0 : ℝ),
    p.mu0 • dH x t = -curlReal (fun y ↦ E y t) x
  /-- Paired polarization oscillator ODE `\eqref{eq:Pjieqn}`. -/
  eq_P : ∀ pair ∈ p.transitions, ∀ x ∈ Ω, ∀ t ≥ (0 : ℝ),
    ddP pair x t + p.gamma pair • dP pair x t + (p.omega pair) ^ 2 • P pair x t =
      (p.kappa pair * (N pair.lower x t - N pair.upper x t)) • E x t
  /-- Population density rate ODE `\eqref{eq:Nelleqn}`. -/
  eq_N : ∀ ℓ : Fin Nn, ∀ x ∈ Ω, ∀ t ≥ (0 : ℝ),
    dN ℓ x t = (∑ k : Fin Nn, p.alpha ℓ k * N k x t) +
      ∑ pair ∈ p.transitions, sigmaCoeff pair ℓ * (p.hbar * p.omega pair)⁻¹ *
        inner ℝ (E x t) (dP pair x t)
  /-- Poynting boundary flux identity
  $\int_\Omega (\mathbf{E} \cdot (\nabla \times \mathbf{H}) -
  \mathbf{H} \cdot (\nabla \times \mathbf{E})) \, d\mathbf{x} = BT.s(t)$. -/
  poynting_flux_eq : ∀ t ≥ (0 : ℝ),
    domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ curlReal (fun y ↦ H y t) x) -
      domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ curlReal (fun y ↦ E y t) x) =
      boundaryFlux t
  /-- Boundary conditions ensure non-positive boundary energy flux $BT.s(t) \le 0$
  (`tex/stability.tex`, line 230). -/
  boundaryFlux_nonpos : ∀ t ≥ (0 : ℝ), boundaryFlux t ≤ 0
  /-- Spatial $L^2(\Omega)$ integrability of $\mathbf{E}, \mathbf{H}, \partial_t \mathbf{P}_{ji},
  N_\ell$ at all times $t \ge 0$. -/
  memLp_E : ∀ t ≥ (0 : ℝ), MemLp (fun x ↦ E x t) 2 (volume.restrict Ω)
  memLp_H : ∀ t ≥ (0 : ℝ), MemLp (fun x ↦ H x t) 2 (volume.restrict Ω)
  memLp_dP : ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    MemLp (fun x ↦ dP pair x t) 2 (volume.restrict Ω)
  memLp_N : ∀ ℓ : Fin Nn, ∀ t ≥ (0 : ℝ), MemLp (fun x ↦ N ℓ x t) 2 (volume.restrict Ω)
  /-- Spatial integrability of energy-rate inner products. -/
  integrable_E_curlH : ∀ t ≥ (0 : ℝ),
    IntegrableOn (fun x ↦ inner ℝ (E x t) (curlReal (fun y ↦ H y t) x)) Ω volume
  integrable_E_dP : ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    IntegrableOn (fun x ↦ inner ℝ (E x t) (dP pair x t)) Ω volume
  integrable_dP_ddP : ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    IntegrableOn (fun x ↦ inner ℝ (dP pair x t) (ddP pair x t)) Ω volume
  integrable_P_dP : ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    IntegrableOn (fun x ↦ inner ℝ (P pair x t) (dP pair x t)) Ω volume
  integrable_N_mul : ∀ ℓ k : Fin Nn, ∀ t ≥ (0 : ℝ),
    IntegrableOn (fun x ↦ N ℓ x t * N k x t) Ω volume
  integrable_N_E_dP : ∀ ℓ : Fin Nn, ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    IntegrableOn (fun x ↦ N ℓ x t * inner ℝ (E x t) (dP pair x t)) Ω volume
  /-- Time derivative of $\|\mathbf{E}(t)\|_{L^2(\Omega)}^2$ under the integral sign. -/
  hasDerivAt_normSq_E : ∀ t ≥ (0 : ℝ),
    HasDerivAt (fun s ↦ domainNormSqVec Ω (fun x ↦ E x s))
      (2 * domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dE x t)) t
  /-- Time derivative of $\|\mathbf{H}(t)\|_{L^2(\Omega)}^2$ under the integral sign. -/
  hasDerivAt_normSq_H : ∀ t ≥ (0 : ℝ),
    HasDerivAt (fun s ↦ domainNormSqVec Ω (fun x ↦ H x s))
      (2 * domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ dH x t)) t
  /-- Time derivative of $\|\mathbf{P}_{ji}(t)\|_{L^2(\Omega)}^2$ under the integral sign. -/
  hasDerivAt_normSq_P : ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    HasDerivAt (fun s ↦ domainNormSqVec Ω (fun x ↦ P pair x s))
      (2 * domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t)) t
  /-- Time derivative of $\|\partial_t \mathbf{P}_{ji}(t)\|_{L^2(\Omega)}^2$ under the
  integral sign. -/
  hasDerivAt_normSq_dP : ∀ pair ∈ p.transitions, ∀ t ≥ (0 : ℝ),
    HasDerivAt (fun s ↦ domainNormSqVec Ω (fun x ↦ dP pair x s))
      (2 * domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t)) t
  /-- Time derivative of $\|N_\ell(t)\|_{L^2(\Omega)}^2$ under the integral sign. -/
  hasDerivAt_normSq_N : ∀ ℓ : Fin Nn, ∀ t ≥ (0 : ℝ),
    HasDerivAt (fun s ↦ domainNormSqScalar Ω (fun x ↦ N ℓ x s))
      (2 * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ dN ℓ x t)) t

section EnergyHelpers

private lemma integrableOn_finset_sum {ι : Type*} (S : Finset ι)
    {Ω : Set Euclid3} {f : ι → Euclid3 → ℝ}
    (hf : ∀ i ∈ S, IntegrableOn (f i) Ω volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) Ω volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum {ι : Type*} (S : Finset ι)
    {Ω : Set Euclid3} {f : ι → Euclid3 → ℝ}
    (hf : ∀ i ∈ S, IntegrableOn (f i) Ω volume) :
    (∫ x in Ω, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in Ω, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int := hf a (Finset.mem_insert_self a s)
      have hs_int : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) Ω volume :=
        integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add ha_int hs_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum {ι : Type*} (S : Finset ι)
    {Ω : Set Euclid3} {F : ι → Euclid3 → Euclid3}
    (hF : ∀ i ∈ S, MemLp (F i) 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ ∑ i ∈ S, F i x) 2 (volume.restrict Ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact MeasureTheory.MemLp.zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_normSq_of_memLp {Ω : Set Euclid3} {f : Euclid3 → Euclid3}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) Ω volume := by
  have h1 := hf.norm.integrable_mul hf.norm
  refine h1.congr ?_
  filter_upwards with x
  simp [sq]

private lemma integrableOn_sq_of_memLp {Ω : Set Euclid3} {f : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    IntegrableOn (fun x ↦ (f x) ^ 2) Ω volume := by
  have h1 := hf.norm.integrable_mul hf.norm
  refine h1.congr ?_
  filter_upwards with x
  simp [Real.norm_eq_abs, sq]

private lemma abs_domainInnerVec_le {Ω : Set Euclid3} {f g : Euclid3 → Euclid3}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    |domainInnerVec Ω f g| ≤ (1 / 2) * domainNormSqVec Ω f + (1 / 2) * domainNormSqVec Ω g := by
  have hint_f : IntegrableOn (fun x ↦ (1 / 2) * ‖f x‖ ^ 2) Ω volume :=
    (integrableOn_normSq_of_memLp hf).const_mul (1 / 2)
  have hint_g : IntegrableOn (fun x ↦ (1 / 2) * ‖g x‖ ^ 2) Ω volume :=
    (integrableOn_normSq_of_memLp hg).const_mul (1 / 2)
  calc
    |domainInnerVec Ω f g|
      ≤ ∫ x in Ω, |inner ℝ (f x) (g x)| := by
        simpa [domainInnerVec, Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun x ↦ inner ℝ (f x) (g x))
    _ ≤ ∫ x in Ω, ((1 / 2) * ‖f x‖ ^ 2 + (1 / 2) * ‖g x‖ ^ 2) := by
        refine MeasureTheory.integral_mono_of_nonneg ?_ (hint_f.add hint_g) ?_
        · filter_upwards with x
          exact abs_nonneg _
        · filter_upwards with x
          have hcs : |inner ℝ (f x) (g x)| ≤ ‖f x‖ * ‖g x‖ := abs_real_inner_le_norm _ _
          have ham : ‖f x‖ * ‖g x‖ ≤ (1 / 2) * ‖f x‖ ^ 2 + (1 / 2) * ‖g x‖ ^ 2 := by
            nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
          linarith
    _ = (1 / 2) * domainNormSqVec Ω f + (1 / 2) * domainNormSqVec Ω g := by
        rw [MeasureTheory.integral_add hint_f hint_g,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        rfl

private lemma abs_domainInnerScalar_le {Ω : Set Euclid3} {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    |domainInnerScalar Ω f g| ≤
      (1 / 2) * domainNormSqScalar Ω f + (1 / 2) * domainNormSqScalar Ω g := by
  have hint_f : IntegrableOn (fun x ↦ (1 / 2) * (f x) ^ 2) Ω volume :=
    (integrableOn_sq_of_memLp hf).const_mul (1 / 2)
  have hint_g : IntegrableOn (fun x ↦ (1 / 2) * (g x) ^ 2) Ω volume :=
    (integrableOn_sq_of_memLp hg).const_mul (1 / 2)
  calc
    |domainInnerScalar Ω f g|
      ≤ ∫ x in Ω, |f x * g x| := by
        simpa [domainInnerScalar, Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun x ↦ f x * g x)
    _ ≤ ∫ x in Ω, ((1 / 2) * (f x) ^ 2 + (1 / 2) * (g x) ^ 2) := by
        refine MeasureTheory.integral_mono_of_nonneg ?_ (hint_f.add hint_g) ?_
        · filter_upwards with x
          exact abs_nonneg _
        · filter_upwards with x
          have habs : |f x * g x| = |f x| * |g x| := abs_mul _ _
          have ham : |f x| * |g x| ≤ (1 / 2) * (f x) ^ 2 + (1 / 2) * (g x) ^ 2 := by
            nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
          linarith
    _ = (1 / 2) * domainNormSqScalar Ω f + (1 / 2) * domainNormSqScalar Ω g := by
        rw [MeasureTheory.integral_add hint_f hint_g,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        rfl

private lemma domainNormSqVec_sum_le {ι : Type*} (S : Finset ι) {Ω : Set Euclid3}
    {F : ι → Euclid3 → Euclid3} (hF : ∀ i ∈ S, MemLp (F i) 2 (volume.restrict Ω)) :
    domainNormSqVec Ω (fun x ↦ ∑ i ∈ S, F i x) ≤
      (S.card : ℝ) * ∑ i ∈ S, domainNormSqVec Ω (F i) := by
  have hint_sum : IntegrableOn (fun x ↦ (S.card : ℝ) * ∑ i ∈ S, ‖F i x‖ ^ 2) Ω volume :=
    (integrableOn_finset_sum S fun i hi ↦
      integrableOn_normSq_of_memLp (hF i hi)).const_mul (S.card : ℝ)
  calc
    domainNormSqVec Ω (fun x ↦ ∑ i ∈ S, F i x)
      ≤ ∫ x in Ω, (S.card : ℝ) * ∑ i ∈ S, ‖F i x‖ ^ 2 := by
        refine MeasureTheory.integral_mono_of_nonneg ?_ hint_sum ?_
        · filter_upwards with x
          exact sq_nonneg _
        · filter_upwards with x
          have htri : ‖∑ i ∈ S, F i x‖ ≤ ∑ i ∈ S, ‖F i x‖ := norm_sum_le S _
          have hsq1 : ‖∑ i ∈ S, F i x‖ ^ 2 ≤ (∑ i ∈ S, ‖F i x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          have hsq2 : (∑ i ∈ S, ‖F i x‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖F i x‖ ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖F i x‖)
          linarith
    _ = (S.card : ℝ) * ∑ i ∈ S, domainNormSqVec Ω (F i) := by
        rw [MeasureTheory.integral_const_mul,
          setIntegral_finset_sum S fun i hi ↦ integrableOn_normSq_of_memLp (hF i hi)]
        rfl

end EnergyHelpers

/-- Time derivative of the electromagnetic energy `\eqref{eq:EE-EH}` (`tex/stability.tex`,
line 226):
$\frac{d}{dt}\mathcal{E}_0(t) = -\sum_{(j,i) \in \mathcal{T}} \langle \mathbf{E},
\partial_t \mathbf{P}_{ji} \rangle_\Omega + BT.s(t)$. -/
theorem emEnergy_hasDerivAt {Nn : ℕ} {p : PairedMaxwellMLAParams Nn} {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (emEnergy p Ω E H)
      (-(∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t)) +
        boundaryFlux t) t := by
  have h1 := (hsol.hasDerivAt_normSq_E t ht).const_mul (p.eps0 / 2)
  have h2 := (hsol.hasDerivAt_normSq_H t ht).const_mul (p.mu0 / 2)
  have hsum : HasDerivAt (emEnergy p Ω E H)
      ((p.eps0 / 2) * (2 * domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dE x t)) +
       (p.mu0 / 2) * (2 * domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ dH x t))) t :=
    h1.add h2
  have hE_eq : (p.eps0 / 2) * (2 * domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dE x t)) =
      domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ curlReal (fun y ↦ H y t) x) -
        ∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t) := by
    have hpt : EqOn
        (fun x ↦ inner ℝ (E x t) (p.eps0 • dE x t))
        (fun x ↦ inner ℝ (E x t) (curlReal (fun y ↦ H y t) x) -
          ∑ pair ∈ p.transitions, inner ℝ (E x t) (dP pair x t)) Ω := by
      intro x hx
      dsimp only
      rw [hsol.eq_E x hx t ht, inner_sub_right, inner_sum]
    have hint_sum : IntegrableOn
        (fun x ↦ ∑ pair ∈ p.transitions, inner ℝ (E x t) (dP pair x t)) Ω volume :=
      integrableOn_finset_sum p.transitions fun pair hpair ↦
        hsol.integrable_E_dP pair hpair t ht
    have hint_eq : ∫ x in Ω, inner ℝ (E x t) (p.eps0 • dE x t) =
        domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ curlReal (fun y ↦ H y t) x) -
        ∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t) := by
      rw [MeasureTheory.setIntegral_congr_fun hsol.measurableSet_Ω hpt,
        MeasureTheory.integral_sub (hsol.integrable_E_curlH t ht) hint_sum,
        setIntegral_finset_sum p.transitions fun pair hpair ↦
          hsol.integrable_E_dP pair hpair t ht]
      rfl
    have hscale : (p.eps0 / 2) * (2 * domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dE x t)) =
        ∫ x in Ω, inner ℝ (E x t) (p.eps0 • dE x t) := by
      simp only [domainInnerVec, inner_smul_right, MeasureTheory.integral_const_mul]
      ring
    rw [hscale, hint_eq]
  have hH_eq : (p.mu0 / 2) * (2 * domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ dH x t)) =
      -domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ curlReal (fun y ↦ E y t) x) := by
    have hpt : EqOn
        (fun x ↦ inner ℝ (H x t) (p.mu0 • dH x t))
        (fun x ↦ -inner ℝ (H x t) (curlReal (fun y ↦ E y t) x)) Ω := by
      intro x hx
      dsimp only
      rw [hsol.eq_H x hx t ht, inner_neg_right]
    have hscale : (p.mu0 / 2) * (2 * domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ dH x t)) =
        ∫ x in Ω, inner ℝ (H x t) (p.mu0 • dH x t) := by
      simp only [domainInnerVec, inner_smul_right, MeasureTheory.integral_const_mul]
      ring
    rw [hscale, MeasureTheory.setIntegral_congr_fun hsol.measurableSet_Ω hpt,
      MeasureTheory.integral_neg]
    rfl
  have htot : (p.eps0 / 2) * (2 * domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dE x t)) +
      (p.mu0 / 2) * (2 * domainInnerVec Ω (fun x ↦ H x t) (fun x ↦ dH x t)) =
      -(∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t)) +
        boundaryFlux t := by
    rw [hE_eq, hH_eq, ← hsol.poynting_flux_eq t ht]
    ring
  rwa [htot] at hsum

/-- Time derivative of the polarization–population energy `\eqref{eq:E-PNbound}`
(`tex/stability.tex`, line 300), establishing exact cancellation of all nonlinear
$\mathbf{E} \cdot \partial_t \mathbf{P}_{ji}$ coupling terms:
$\frac{d}{dt}\mathcal{E}_{PN}(t) = -\sum_{(j,i) \in \mathcal{T}} \delta_{ji} \gamma_{ji}
\|\partial_t \mathbf{P}_{ji}(t)\|_{L^2(\Omega)}^2 +
\mathcal{K} \sum_{\ell, k} \alpha_{\ell k} \langle N_\ell(t), N_k(t) \rangle_\Omega$. -/
theorem pnEnergy_hasDerivAt {Nn : ℕ} {p : PairedMaxwellMLAParams Nn} {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (pnEnergy p Ω P dP N)
      (-(∑ pair ∈ p.transitions, energyScaleDelta p pair * p.gamma pair *
          domainNormSqVec Ω (fun x ↦ dP pair x t)) +
        kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
          p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t)) t := by
  have hP_term : ∀ pair ∈ p.transitions,
      HasDerivAt (fun s ↦ energyScaleDelta p pair *
        ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x s) +
          ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x s)))
        (energyScaleDelta p pair *
          (domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t) +
            (p.omega pair) ^ 2 *
              domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t))) t := by
    intro pair hpair
    have hd1 := (hsol.hasDerivAt_normSq_dP pair hpair t ht).const_mul (1 / 2)
    have hd2 := (hsol.hasDerivAt_normSq_P pair hpair t ht).const_mul ((p.omega pair) ^ 2 / 2)
    have hd12 := (hd1.add hd2).const_mul (energyScaleDelta p pair)
    convert hd12 using 1
    ring
  have hP_sum : HasDerivAt
      (fun s ↦ ∑ pair ∈ p.transitions, energyScaleDelta p pair *
        ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x s) +
          ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x s)))
      (∑ pair ∈ p.transitions, energyScaleDelta p pair *
        (domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t) +
          (p.omega pair) ^ 2 * domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t))) t := by
    have hfun : (fun s ↦ ∑ pair ∈ p.transitions, energyScaleDelta p pair *
        ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x s) +
          ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x s))) =
        ∑ pair ∈ p.transitions, fun s ↦ energyScaleDelta p pair *
          ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x s) +
            ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x s)) := by
      ext s
      simp
    rw [hfun]
    exact HasDerivAt.sum hP_term
  have hN_sum : HasDerivAt
      (fun s ↦ kappaOmegaSum p * (1 / 2) *
        ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x s))
      (kappaOmegaSum p * ∑ ℓ : Fin Nn,
        domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ dN ℓ x t)) t := by
    have hfun : (fun s ↦ ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x s)) =
        ∑ ℓ : Fin Nn, fun s ↦ domainNormSqScalar Ω (fun x ↦ N ℓ x s) := by
      ext s
      simp
    have h1 : HasDerivAt
        (fun s ↦ ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x s))
        (∑ ℓ : Fin Nn, 2 * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ dN ℓ x t)) t := by
      rw [hfun]
      exact HasDerivAt.sum fun ℓ _ ↦ hsol.hasDerivAt_normSq_N ℓ t ht
    convert h1.const_mul (kappaOmegaSum p * (1 / 2)) using 1
    rw [← Finset.mul_sum]
    ring
  have htot := hP_sum.add hN_sum
  have hP_eval : ∀ pair ∈ p.transitions,
      energyScaleDelta p pair *
        (domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t) +
          (p.omega pair) ^ 2 * domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t)) =
      -(energyScaleDelta p pair * p.gamma pair *
        domainNormSqVec Ω (fun x ↦ dP pair x t)) +
      (kappaOmegaSum p / (p.hbar * p.omega pair)) *
        (domainInnerScalar Ω (fun x ↦ N pair.lower x t)
          (fun x ↦ inner ℝ (E x t) (dP pair x t)) -
         domainInnerScalar Ω (fun x ↦ N pair.upper x t)
          (fun x ↦ inner ℝ (E x t) (dP pair x t))) := by
    intro pair hpair
    have hpt : EqOn
        (fun x ↦ inner ℝ (dP pair x t) (ddP pair x t) +
          (p.omega pair) ^ 2 * inner ℝ (P pair x t) (dP pair x t))
        (fun x ↦ -p.gamma pair * ‖dP pair x t‖ ^ 2 +
          p.kappa pair * (N pair.lower x t * inner ℝ (E x t) (dP pair x t) -
            N pair.upper x t * inner ℝ (E x t) (dP pair x t))) Ω := by
      intro x hx
      dsimp only
      have hpde := congr_arg (fun v : Euclid3 ↦ inner ℝ (dP pair x t) v)
        (hsol.eq_P pair hpair x hx t ht)
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (P pair x t) (dP pair x t),
        real_inner_comm (E x t) (dP pair x t)] at hpde
      linarith
    have hint1 : IntegrableOn (fun x ↦ -p.gamma pair * ‖dP pair x t‖ ^ 2) Ω volume :=
      (integrableOn_normSq_of_memLp (hsol.memLp_dP pair hpair t ht)).const_mul (-p.gamma pair)
    have hint2 : IntegrableOn
        (fun x ↦ p.kappa pair * (N pair.lower x t * inner ℝ (E x t) (dP pair x t) -
          N pair.upper x t * inner ℝ (E x t) (dP pair x t))) Ω volume :=
      ((hsol.integrable_N_E_dP pair.lower pair hpair t ht).sub
        (hsol.integrable_N_E_dP pair.upper pair hpair t ht)).const_mul (p.kappa pair)
    have hint_eq : domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t) +
        (p.omega pair) ^ 2 * domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t) =
        -p.gamma pair * domainNormSqVec Ω (fun x ↦ dP pair x t) +
        p.kappa pair * (domainInnerScalar Ω (fun x ↦ N pair.lower x t)
          (fun x ↦ inner ℝ (E x t) (dP pair x t)) -
         domainInnerScalar Ω (fun x ↦ N pair.upper x t)
          (fun x ↦ inner ℝ (E x t) (dP pair x t))) := by
      calc
        domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t) +
            (p.omega pair) ^ 2 * domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t)
          = ∫ x in Ω, (inner ℝ (dP pair x t) (ddP pair x t) +
              (p.omega pair) ^ 2 * inner ℝ (P pair x t) (dP pair x t)) := by
              unfold domainInnerVec
              rw [← MeasureTheory.integral_const_mul,
                ← MeasureTheory.integral_add (hsol.integrable_dP_ddP pair hpair t ht)
                  ((hsol.integrable_P_dP pair hpair t ht).const_mul _)]
        _ = ∫ x in Ω, (-p.gamma pair * ‖dP pair x t‖ ^ 2 +
              p.kappa pair * (N pair.lower x t * inner ℝ (E x t) (dP pair x t) -
                N pair.upper x t * inner ℝ (E x t) (dP pair x t))) :=
              MeasureTheory.setIntegral_congr_fun hsol.measurableSet_Ω hpt
        _ = -p.gamma pair * domainNormSqVec Ω (fun x ↦ dP pair x t) +
            p.kappa pair * (domainInnerScalar Ω (fun x ↦ N pair.lower x t)
              (fun x ↦ inner ℝ (E x t) (dP pair x t)) -
             domainInnerScalar Ω (fun x ↦ N pair.upper x t)
              (fun x ↦ inner ℝ (E x t) (dP pair x t))) := by
              rw [MeasureTheory.integral_add hint1 hint2,
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                MeasureTheory.integral_sub
                  (hsol.integrable_N_E_dP pair.lower pair hpair t ht)
                  (hsol.integrable_N_E_dP pair.upper pair hpair t ht)]
              rfl
    rw [hint_eq, mul_add, ← mul_assoc, ← mul_assoc, energyScaleDelta_mul_kappa p hpair]
    ring
  have hN_eval : ∀ ℓ : Fin Nn,
      domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ dN ℓ x t) =
      (∑ k : Fin Nn, p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t)) +
      ∑ pair ∈ p.transitions, sigmaCoeff pair ℓ * (p.hbar * p.omega pair)⁻¹ *
        domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ inner ℝ (E x t) (dP pair x t)) := by
    intro ℓ
    have hpt : EqOn
        (fun x ↦ N ℓ x t * dN ℓ x t)
        (fun x ↦ (∑ k : Fin Nn, p.alpha ℓ k * (N ℓ x t * N k x t)) +
          ∑ pair ∈ p.transitions, sigmaCoeff pair ℓ * (p.hbar * p.omega pair)⁻¹ *
            (N ℓ x t * inner ℝ (E x t) (dP pair x t))) Ω := by
      intro x hx
      dsimp only
      rw [hsol.eq_N ℓ x hx t ht, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun pair _ ↦ by ring
    have hintA : IntegrableOn
        (fun x ↦ ∑ k : Fin Nn, p.alpha ℓ k * (N ℓ x t * N k x t)) Ω volume :=
      integrableOn_finset_sum Finset.univ fun k _ ↦
        (hsol.integrable_N_mul ℓ k t ht).const_mul (p.alpha ℓ k)
    have hintB : IntegrableOn
        (fun x ↦ ∑ pair ∈ p.transitions, sigmaCoeff pair ℓ * (p.hbar * p.omega pair)⁻¹ *
          (N ℓ x t * inner ℝ (E x t) (dP pair x t))) Ω volume :=
      integrableOn_finset_sum p.transitions fun pair hpair ↦
        (hsol.integrable_N_E_dP ℓ pair hpair t ht).const_mul _
    rw [domainInnerScalar, MeasureTheory.setIntegral_congr_fun hsol.measurableSet_Ω hpt,
      MeasureTheory.integral_add hintA hintB,
      setIntegral_finset_sum Finset.univ fun k _ ↦
        (hsol.integrable_N_mul ℓ k t ht).const_mul (p.alpha ℓ k),
      setIntegral_finset_sum p.transitions fun pair hpair ↦
        (hsol.integrable_N_E_dP ℓ pair hpair t ht).const_mul _]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      rfl
    · refine Finset.sum_congr rfl fun pair hpair ↦ ?_
      rw [MeasureTheory.integral_const_mul]
      rfl
  have hcancel :
      (∑ pair ∈ p.transitions, energyScaleDelta p pair *
        (domainInnerVec Ω (fun x ↦ dP pair x t) (fun x ↦ ddP pair x t) +
          (p.omega pair) ^ 2 * domainInnerVec Ω (fun x ↦ P pair x t) (fun x ↦ dP pair x t))) +
      kappaOmegaSum p * ∑ ℓ : Fin Nn,
        domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ dN ℓ x t) =
      -(∑ pair ∈ p.transitions, energyScaleDelta p pair * p.gamma pair *
          domainNormSqVec Ω (fun x ↦ dP pair x t)) +
        kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
          p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t) := by
    rw [Finset.sum_congr rfl hP_eval, Finset.sum_congr rfl fun ℓ _ ↦ hN_eval ℓ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    have hswap :
        (kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ pair ∈ p.transitions,
          sigmaCoeff pair ℓ * (p.hbar * p.omega pair)⁻¹ *
            domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ inner ℝ (E x t) (dP pair x t))) =
        ∑ pair ∈ p.transitions, (kappaOmegaSum p / (p.hbar * p.omega pair)) *
          (domainInnerScalar Ω (fun x ↦ N pair.upper x t)
            (fun x ↦ inner ℝ (E x t) (dP pair x t)) -
           domainInnerScalar Ω (fun x ↦ N pair.lower x t)
            (fun x ↦ inner ℝ (E x t) (dP pair x t))) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pair _ ↦ ?_
      have hterm : ∀ ℓ : Fin Nn,
          kappaOmegaSum p * (sigmaCoeff pair ℓ * (p.hbar * p.omega pair)⁻¹ *
            domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ inner ℝ (E x t) (dP pair x t))) =
          (kappaOmegaSum p / (p.hbar * p.omega pair)) *
            (sigmaCoeff pair ℓ *
              domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ inner ℝ (E x t) (dP pair x t))) := by
        intro ℓ
        rw [div_eq_mul_inv]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_sigmaCoeff_mul]
    rw [hswap]
    have hpair_zero :
        (∑ pair ∈ p.transitions, (kappaOmegaSum p / (p.hbar * p.omega pair)) *
          (domainInnerScalar Ω (fun x ↦ N pair.lower x t)
            (fun x ↦ inner ℝ (E x t) (dP pair x t)) -
           domainInnerScalar Ω (fun x ↦ N pair.upper x t)
            (fun x ↦ inner ℝ (E x t) (dP pair x t)))) +
        (∑ pair ∈ p.transitions, (kappaOmegaSum p / (p.hbar * p.omega pair)) *
          (domainInnerScalar Ω (fun x ↦ N pair.upper x t)
            (fun x ↦ inner ℝ (E x t) (dP pair x t)) -
           domainInnerScalar Ω (fun x ↦ N pair.lower x t)
            (fun x ↦ inner ℝ (E x t) (dP pair x t)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun pair _ ↦ by ring
    rw [Finset.sum_neg_distrib]
    linarith
  rwa [hcancel] at htot

/-- Relaxation growth constant $C_\alpha := 2 \sum_{\ell, k} |\alpha_{\ell k}| \ge 0$
(`tex/stability.tex`, line 306). -/
def alphaGrowthRate {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) : ℝ :=
  2 * ∑ ℓ : Fin Nn, ∑ k : Fin Nn, |p.alpha ℓ k|

lemma alphaGrowthRate_nonneg {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) :
    0 ≤ alphaGrowthRate p := by
  unfold alphaGrowthRate
  have h1 : 0 ≤ ∑ ℓ : Fin Nn, ∑ k : Fin Nn, |p.alpha ℓ k| :=
    Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  linarith

private lemma alpha_bilinear_le_pnEnergy {Nn : ℕ} {p : PairedMaxwellMLAParams Nn}
    {Ω : Set Euclid3}
    {P dP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N : Fin Nn → Euclid3 → ℝ → ℝ} {t : ℝ}
    (hN : ∀ ℓ : Fin Nn, MemLp (fun x ↦ N ℓ x t) 2 (volume.restrict Ω)) :
    kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
        p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t) ≤
      alphaGrowthRate p * pnEnergy p Ω P dP N t := by
  let NsqSum := ∑ m : Fin Nn, domainNormSqScalar Ω (fun x ↦ N m x t)
  have hN_each : ∀ m : Fin Nn, domainNormSqScalar Ω (fun x ↦ N m x t) ≤ NsqSum := fun m ↦
    Finset.single_le_sum (fun i _ ↦ domainNormSqScalar_nonneg Ω (fun x ↦ N i x t))
      (Finset.mem_univ m)
  have hinner_le : ∀ ℓ k : Fin Nn,
      p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t) ≤
      |p.alpha ℓ k| * NsqSum := by
    intro ℓ k
    have habs : p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t) ≤
        |p.alpha ℓ k| * |domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t)| := by
      rw [← abs_mul]; exact le_abs_self _
    have hcs := abs_domainInnerScalar_le (hN ℓ) (hN k)
    have h1 := hN_each ℓ
    have h2 := hN_each k
    have hsum2 : (1 / 2) * domainNormSqScalar Ω (fun x ↦ N ℓ x t) +
        (1 / 2) * domainNormSqScalar Ω (fun x ↦ N k x t) ≤ NsqSum := by linarith
    nlinarith [abs_nonneg (p.alpha ℓ k)]
  have hsum_le : ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
      p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t) ≤
      (∑ ℓ : Fin Nn, ∑ k : Fin Nn, |p.alpha ℓ k|) * NsqSum := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ hinner_le ℓ k
  have hN_le_E : kappaOmegaSum p * (1 / 2) * NsqSum ≤ pnEnergy p Ω P dP N t := by
    unfold pnEnergy
    linarith [pnEnergy_P_nonneg p Ω P dP t]
  calc
    kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
        p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t)
      ≤ kappaOmegaSum p * ((∑ ℓ : Fin Nn, ∑ k : Fin Nn, |p.alpha ℓ k|) * NsqSum) :=
          mul_le_mul_of_nonneg_left hsum_le (le_of_lt (kappaOmegaSum_pos p))
    _ = alphaGrowthRate p * (kappaOmegaSum p * (1 / 2) * NsqSum) := by
          unfold alphaGrowthRate; ring
    _ ≤ alphaGrowthRate p * pnEnergy p Ω P dP N t :=
          mul_le_mul_of_nonneg_left hN_le_E (alphaGrowthRate_nonneg p)

/-- Exponential Gronwall bound for the polarization–population energy `\eqref{eq:EPNdef}`
(`tex/stability.tex`, line 313):
$\mathcal{E}_{PN}(t) \le \mathcal{E}_{PN}(0) e^{C_\alpha t}$ for all $t \ge 0$. -/
theorem pnEnergy_exp_bound {Nn : ℕ} {p : PairedMaxwellMLAParams Nn} {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux)
    {t : ℝ} (ht : 0 ≤ t) :
    pnEnergy p Ω P dP N t ≤ pnEnergy p Ω P dP N 0 * Real.exp (alphaGrowthRate p * t) := by
  have hbound : ∀ s ≥ (0 : ℝ),
      -(∑ pair ∈ p.transitions, energyScaleDelta p pair * p.gamma pair *
          domainNormSqVec Ω (fun x ↦ dP pair x s)) +
        kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
          p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x s) (fun x ↦ N k x s) ≤
      -(-alphaGrowthRate p) * pnEnergy p Ω P dP N s := fun s hs ↦ by
    have hdamp := pnEnergy_damping_nonneg p Ω dP s
    have halpha := alpha_bilinear_le_pnEnergy (p := p) (P := P) (dP := dP)
      fun ℓ ↦ hsol.memLp_N ℓ s hs
    rw [neg_neg]
    linarith
  simpa using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
    (fun s hs ↦ pnEnergy_hasDerivAt hsol hs) hbound ht

/-- Polarization-rate bound constant
$K_p := 2 |\mathcal{T}| \sum_{(j,i) \in \mathcal{T}} \delta_{ji}^{-1} > 0$
(repairing `\eqref{eq:PtvBound}`, `tex/stability.tex`, lines 295–296). -/
noncomputable def polarizationRateConst {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) : ℝ :=
  2 * (p.transitions.card : ℝ) * ∑ pair ∈ p.transitions, (energyScaleDelta p pair)⁻¹

theorem polarizationRateConst_pos {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) :
    0 < polarizationRateConst p := by
  unfold polarizationRateConst
  have hcard : 0 < (p.transitions.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos p.transitions_nonempty)
  have hsum : 0 < ∑ pair ∈ p.transitions, (energyScaleDelta p pair)⁻¹ :=
    Finset.sum_pos (fun pair hpair ↦ inv_pos.mpr (energyScaleDelta_pos p hpair))
      p.transitions_nonempty
  positivity

/-- Sharp bound on the total polarization rate $\|\partial_t \mathbf{P}(t)\|_{L^2(\Omega)}^2 \le
K_p \mathcal{E}_{PN}(t)$ (`tex/stability.tex`, `\eqref{eq:PtvBound}`). -/
theorem totalPolarization_deriv_normSq_le {Nn : ℕ} {p : PairedMaxwellMLAParams Nn}
    {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux)
    {t : ℝ} (ht : 0 ≤ t) :
    domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) ≤
      polarizationRateConst p * pnEnergy p Ω P dP N t := by
  have heach : ∀ pair ∈ p.transitions,
      domainNormSqVec Ω (fun x ↦ dP pair x t) ≤
        2 * (energyScaleDelta p pair)⁻¹ * pnEnergy p Ω P dP N t := by
    intro pair hpair
    have hd := energyScaleDelta_pos p hpair
    have hterm_le : energyScaleDelta p pair *
        ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t) +
          ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x t)) ≤
        pnEnergy p Ω P dP N t := by
      unfold pnEnergy
      have hsingle : energyScaleDelta p pair *
          ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t) +
            ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x t)) ≤
          ∑ q ∈ p.transitions, energyScaleDelta p q *
            ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP q x t) +
              ((p.omega q) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P q x t)) := by
        refine Finset.single_le_sum
          (f := fun q ↦ energyScaleDelta p q *
            ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP q x t) +
              ((p.omega q) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P q x t)))
          (fun q hq ↦ ?_) hpair
        have hdq := energyScaleDelta_pos p hq
        have ha := domainNormSqVec_nonneg Ω (fun x ↦ dP q x t)
        have hb := domainNormSqVec_nonneg Ω (fun x ↦ P q x t)
        positivity
      have hK := kappaOmegaSum_pos p
      have hN : 0 ≤ ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x t) :=
        Finset.sum_nonneg fun ℓ _ ↦ domainNormSqScalar_nonneg Ω (fun x ↦ N ℓ x t)
      have hKN : 0 ≤ kappaOmegaSum p * (1 / 2) *
          ∑ ℓ : Fin Nn, domainNormSqScalar Ω (fun x ↦ N ℓ x t) := by
        positivity
      linarith
    have hP_nonneg : 0 ≤ ((p.omega pair) ^ 2 / 2) * domainNormSqVec Ω (fun x ↦ P pair x t) := by
      have ha := domainNormSqVec_nonneg Ω (fun x ↦ P pair x t)
      positivity
    have hmul : (1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t) ≤
        (energyScaleDelta p pair)⁻¹ * pnEnergy p Ω P dP N t := by
      have h1 : energyScaleDelta p pair * ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t)) ≤
          pnEnergy p Ω P dP N t := by nlinarith
      calc
        (1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t)
          = (energyScaleDelta p pair)⁻¹ *
              (energyScaleDelta p pair * ((1 / 2) * domainNormSqVec Ω (fun x ↦ dP pair x t))) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hd), one_mul]
        _ ≤ (energyScaleDelta p pair)⁻¹ * pnEnergy p Ω P dP N t :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hd))
    linarith
  have hsum_dP := domainNormSqVec_sum_le p.transitions
    (fun pair hpair ↦ hsol.memLp_dP pair hpair t ht)
  have hcard_nonneg : 0 ≤ (p.transitions.card : ℝ) := Nat.cast_nonneg _
  calc
    domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t)
      ≤ (p.transitions.card : ℝ) * ∑ pair ∈ p.transitions,
          domainNormSqVec Ω (fun x ↦ dP pair x t) := hsum_dP
    _ ≤ (p.transitions.card : ℝ) * ∑ pair ∈ p.transitions,
          (2 * (energyScaleDelta p pair)⁻¹ * pnEnergy p Ω P dP N t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum heach) hcard_nonneg
    _ = polarizationRateConst p * pnEnergy p Ω P dP N t := by
          unfold polarizationRateConst
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring

/-- Coupling constant $C_2 := \frac{K_p}{2 \varepsilon_0} + C_\alpha > 0$ in the total-energy
differential inequality `\eqref{eq:EcBoundI}` (`tex/stability.tex`, line 334). -/
noncomputable def totalEnergyCouplingConst {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) : ℝ :=
  polarizationRateConst p / (2 * p.eps0) + alphaGrowthRate p

theorem totalEnergyCouplingConst_pos {Nn : ℕ} (p : PairedMaxwellMLAParams Nn) :
    0 < totalEnergyCouplingConst p := by
  unfold totalEnergyCouplingConst
  have hKp := polarizationRateConst_pos p
  have he := p.eps0_pos
  have hCa := alphaGrowthRate_nonneg p
  positivity

/-- Differential inequality `\eqref{eq:EcBoundI}` (`tex/stability.tex`, line 334):
$\frac{d}{dt}\mathcal{E}(t) \le \mathcal{E}(t) + C_2 \mathcal{E}_{PN}(0) e^{C_\alpha t}$
for all $t \ge 0$. -/
theorem totalEnergy_deriv_le {Nn : ℕ} {p : PairedMaxwellMLAParams Nn} {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ dEdt : ℝ,
      HasDerivAt (fun s ↦ totalEnergy p Ω E H P dP N s) dEdt t ∧
      dEdt ≤ totalEnergy p Ω E H P dP N t +
        totalEnergyCouplingConst p * pnEnergy p Ω P dP N 0 *
          Real.exp (alphaGrowthRate p * t) := by
  have hd0 := emEnergy_hasDerivAt hsol ht
  have hdPN := pnEnergy_hasDerivAt hsol ht
  refine ⟨_, hd0.add hdPN, ?_⟩
  have hmem_sum : MemLp (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) 2 (volume.restrict Ω) :=
    memLp_finset_sum p.transitions fun pair hpair ↦ hsol.memLp_dP pair hpair t ht
  have hinner_eq :
      ∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t) =
      domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) := by
    unfold domainInnerVec
    rw [← setIntegral_finset_sum p.transitions fun pair hpair ↦
      hsol.integrable_E_dP pair hpair t ht]
    refine MeasureTheory.setIntegral_congr_fun hsol.measurableSet_Ω fun x _ ↦ ?_
    rw [inner_sum]
  have he := p.eps0_pos
  have he_ne : p.eps0 ≠ 0 := ne_of_gt he
  have hyoung : -(∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t)) ≤
      (p.eps0 / 2) * domainNormSqVec Ω (fun x ↦ E x t) +
      (2 * p.eps0)⁻¹ * domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) := by
    rw [hinner_eq]
    have hcs' := abs_domainInnerVec_le
      ((hsol.memLp_E t ht).const_smul (Real.sqrt p.eps0))
      (hmem_sum.const_smul (Real.sqrt p.eps0)⁻¹)
    have hsqrt_pos : 0 < Real.sqrt p.eps0 := Real.sqrt_pos.mpr he
    have hsqrt_ne : Real.sqrt p.eps0 ≠ 0 := ne_of_gt hsqrt_pos
    have hinner_cancel :
        domainInnerVec Ω (Real.sqrt p.eps0 • fun x ↦ E x t)
          ((Real.sqrt p.eps0)⁻¹ • fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) =
        domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) := by
      unfold domainInnerVec
      refine MeasureTheory.setIntegral_congr_fun hsol.measurableSet_Ω fun x _ ↦ ?_
      simp only [Pi.smul_apply, inner_smul_left, inner_smul_right, conj_trivial]
      rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    have hnormE : domainNormSqVec Ω (Real.sqrt p.eps0 • fun x ↦ E x t) =
        p.eps0 * domainNormSqVec Ω (fun x ↦ E x t) := by
      unfold domainNormSqVec
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_of_lt hsqrt_pos), mul_pow,
        Real.sq_sqrt (le_of_lt he), MeasureTheory.integral_const_mul]
    have hnormP : domainNormSqVec Ω
        ((Real.sqrt p.eps0)⁻¹ • fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) =
        p.eps0⁻¹ * domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) := by
      unfold domainNormSqVec
      simp only [Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsqrt_pos)),
        mul_pow, inv_pow, Real.sq_sqrt (le_of_lt he), MeasureTheory.integral_const_mul]
    rw [hinner_cancel, hnormE, hnormP] at hcs'
    have hneg : -domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) ≤
        |domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t)| :=
      neg_le_abs _
    have halg : (1 / 2) * (p.eps0 * domainNormSqVec Ω (fun x ↦ E x t)) +
        (1 / 2) * (p.eps0⁻¹ * domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t)) =
        (p.eps0 / 2) * domainNormSqVec Ω (fun x ↦ E x t) +
        (2 * p.eps0)⁻¹ * domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) := by
      field_simp [he_ne]
    linarith
  have hdamp_nonneg := pnEnergy_damping_nonneg p Ω dP t
  have halpha_sum := alpha_bilinear_le_pnEnergy (p := p) (P := P) (dP := dP)
    fun ℓ ↦ hsol.memLp_N ℓ t ht
  have hP_rate := totalPolarization_deriv_normSq_le hsol ht
  have hEPN_exp := pnEnergy_exp_bound hsol ht
  have hE0_le : (p.eps0 / 2) * domainNormSqVec Ω (fun x ↦ E x t) ≤
      totalEnergy p Ω E H P dP N t := by
    unfold totalEnergy emEnergy
    have hm := p.mu0_pos
    have hH := domainNormSqVec_nonneg Ω (fun x ↦ H x t)
    have hH_term : 0 ≤ (p.mu0 / 2) * domainNormSqVec Ω (fun x ↦ H x t) := by positivity
    have hPN := pnEnergy_nonneg p Ω P dP N t
    linarith
  have hbt := hsol.boundaryFlux_nonpos t ht
  have hC2 := totalEnergyCouplingConst_pos p
  have hC2_eq : (2 * p.eps0)⁻¹ * polarizationRateConst p + alphaGrowthRate p =
      totalEnergyCouplingConst p := by
    unfold totalEnergyCouplingConst
    ring
  calc
    -(∑ pair ∈ p.transitions, domainInnerVec Ω (fun x ↦ E x t) (fun x ↦ dP pair x t)) +
        boundaryFlux t +
      (-(∑ pair ∈ p.transitions, energyScaleDelta p pair * p.gamma pair *
          domainNormSqVec Ω (fun x ↦ dP pair x t)) +
        kappaOmegaSum p * ∑ ℓ : Fin Nn, ∑ k : Fin Nn,
          p.alpha ℓ k * domainInnerScalar Ω (fun x ↦ N ℓ x t) (fun x ↦ N k x t))
      ≤ (p.eps0 / 2) * domainNormSqVec Ω (fun x ↦ E x t) +
        (2 * p.eps0)⁻¹ * domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) +
        alphaGrowthRate p * pnEnergy p Ω P dP N t := by linarith
    _ ≤ totalEnergy p Ω E H P dP N t +
        ((2 * p.eps0)⁻¹ * polarizationRateConst p + alphaGrowthRate p) *
          pnEnergy p Ω P dP N t := by
        have h1 : (2 * p.eps0)⁻¹ *
            domainNormSqVec Ω (fun x ↦ ∑ pair ∈ p.transitions, dP pair x t) ≤
            (2 * p.eps0)⁻¹ * (polarizationRateConst p * pnEnergy p Ω P dP N t) :=
          mul_le_mul_of_nonneg_left hP_rate (inv_nonneg.mpr (by positivity))
        linarith
    _ = totalEnergy p Ω E H P dP N t +
        totalEnergyCouplingConst p * pnEnergy p Ω P dP N t := by rw [hC2_eq]
    _ ≤ totalEnergy p Ω E H P dP N t +
        totalEnergyCouplingConst p *
          (pnEnergy p Ω P dP N 0 * Real.exp (alphaGrowthRate p * t)) := by
        have hmul := mul_le_mul_of_nonneg_left hEPN_exp (le_of_lt hC2)
        linarith
    _ = totalEnergy p Ω E H P dP N t +
        totalEnergyCouplingConst p * pnEnergy p Ω P dP N 0 *
          Real.exp (alphaGrowthRate p * t) := by ring

/-- Integrated inhomogeneous energy bound (`tex/stability.tex`, line 341):
- when $C_\alpha \ne 1$, $\mathcal{E}(t) \le e^t \mathcal{E}(0) +
  \frac{C_2}{1 - C_\alpha}(e^t - e^{C_\alpha t}) \mathcal{E}_{PN}(0)$;
- when $C_\alpha = 1$, $\mathcal{E}(t) \le e^t \mathcal{E}(0) + C_2 t e^t \mathcal{E}_{PN}(0)$. -/
theorem totalEnergy_inhomogeneous_bound {Nn : ℕ} {p : PairedMaxwellMLAParams Nn}
    {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux)
    {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy p Ω E H P dP N t ≤
      if alphaGrowthRate p = 1 then
        Real.exp t * totalEnergy p Ω E H P dP N 0 +
          totalEnergyCouplingConst p * t * Real.exp t * pnEnergy p Ω P dP N 0
      else
        Real.exp t * totalEnergy p Ω E H P dP N 0 +
          (totalEnergyCouplingConst p / (1 - alphaGrowthRate p)) *
            (Real.exp t - Real.exp (alphaGrowthRate p * t)) * pnEnergy p Ω P dP N 0 := by
  let Et : ℝ → ℝ := fun s ↦ totalEnergy p Ω E H P dP N s
  let C2 := totalEnergyCouplingConst p
  let Ca := alphaGrowthRate p
  let EPN0 := pnEnergy p Ω P dP N 0
  let dEt : ℝ → ℝ := fun s ↦
    if hs : 0 ≤ s then Classical.choose (totalEnergy_deriv_le hsol hs) else 0
  have hdEt : ∀ s ≥ (0 : ℝ), HasDerivAt Et (dEt s) s ∧
      dEt s ≤ Et s + C2 * EPN0 * Real.exp (Ca * s) := fun s hs ↦ by
    simpa [dEt, hs, Et, C2, EPN0, Ca] using Classical.choose_spec (totalEnergy_deriv_le hsol hs)
  split_ifs with hCa1
  · let phi : ℝ → ℝ := fun s ↦ Real.exp (-s) * Et s - C2 * EPN0 * s
    let phi' : ℝ → ℝ := fun s ↦ Real.exp (-s) * (dEt s - Et s) - C2 * EPN0
    have hphi_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt phi (phi' s) s := by
      intro s hs
      have hspec := (hdEt s hs).1
      have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
      have hprod := hexp.mul hspec
      have hlin : HasDerivAt (fun r ↦ C2 * EPN0 * r) (C2 * EPN0) s := by
        simpa using (hasDerivAt_id s).const_mul (C2 * EPN0)
      convert hprod.sub hlin using 1
      dsimp only [phi']
      ring
    have hphi_bound : ∀ s ≥ (0 : ℝ), phi' s ≤ -(0 : ℝ) * phi s := by
      intro s hs
      have hspec := (hdEt s hs).2
      have hdiff : dEt s - Et s ≤ C2 * EPN0 * Real.exp s := by
        have h1 : dEt s - Et s ≤ C2 * EPN0 * Real.exp (Ca * s) := by linarith
        simpa [Ca, hCa1] using h1
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
      rw [neg_zero, zero_mul]
      dsimp only [phi']
      calc
        Real.exp (-s) * (dEt s - Et s) - C2 * EPN0
          ≤ Real.exp (-s) * (C2 * EPN0 * Real.exp s) - C2 * EPN0 := by
              nlinarith
        _ = C2 * EPN0 * (Real.exp (-s) * Real.exp s) - C2 * EPN0 := by ring
        _ = 0 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    have hle0 : phi t ≤ phi 0 := by
      simpa using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hphi_deriv hphi_bound ht
    dsimp [phi] at hle0
    simp only [neg_zero, Real.exp_zero, one_mul, mul_zero, sub_zero] at hle0
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-t) * Et t ≤ Et 0 + C2 * EPN0 * t by
      linarith) (le_of_lt (Real.exp_pos t))
    have hexp_cancel : Real.exp t * (Real.exp (-t) * Et t) = Et t := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hexp_cancel] at hmul
    calc
      Et t ≤ Real.exp t * (Et 0 + C2 * EPN0 * t) := hmul
      _ = Real.exp t * Et 0 + C2 * t * Real.exp t * EPN0 := by ring
  · have h1m : 1 - Ca ≠ 0 := sub_ne_zero.mpr (Ne.symm hCa1)
    let phi : ℝ → ℝ := fun s ↦
      Real.exp (-s) * Et s - (C2 / (1 - Ca)) * (1 - Real.exp ((Ca - 1) * s)) * EPN0
    let phi' : ℝ → ℝ := fun s ↦
      Real.exp (-s) * (dEt s - Et s) - C2 * EPN0 * Real.exp ((Ca - 1) * s)
    have hphi_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt phi (phi' s) s := by
      intro s hs
      have hspec := (hdEt s hs).1
      have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
      have hprod := hexp.mul hspec
      have hexp2 : HasDerivAt (fun r ↦ Real.exp ((Ca - 1) * r))
          (Real.exp ((Ca - 1) * s) * (Ca - 1)) s := by
        have hlin : HasDerivAt (fun r ↦ (Ca - 1) * r) (Ca - 1) s := by
          simpa using (hasDerivAt_id s).const_mul (Ca - 1)
        exact (Real.hasDerivAt_exp ((Ca - 1) * s)).comp s hlin
      have hsub2 : HasDerivAt (fun r ↦ (C2 / (1 - Ca)) * (1 - Real.exp ((Ca - 1) * r)) * EPN0)
          ((C2 / (1 - Ca)) * (0 - Real.exp ((Ca - 1) * s) * (Ca - 1)) * EPN0) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub hexp2).const_mul (C2 / (1 - Ca))).mul_const EPN0
      have hcoef : (C2 / (1 - Ca)) * (0 - Real.exp ((Ca - 1) * s) * (Ca - 1)) * EPN0 =
          C2 * EPN0 * Real.exp ((Ca - 1) * s) := by
        have hneg_eq : -(Ca - 1) = 1 - Ca := by ring
        calc
          (C2 / (1 - Ca)) * (0 - Real.exp ((Ca - 1) * s) * (Ca - 1)) * EPN0
            = (C2 / (1 - Ca)) * (-(Ca - 1)) * Real.exp ((Ca - 1) * s) * EPN0 := by ring
          _ = (C2 / (1 - Ca)) * (1 - Ca) * Real.exp ((Ca - 1) * s) * EPN0 := by rw [hneg_eq]
          _ = C2 * Real.exp ((Ca - 1) * s) * EPN0 := by rw [div_mul_cancel₀ _ h1m]
          _ = C2 * EPN0 * Real.exp ((Ca - 1) * s) := by ring
      rw [hcoef] at hsub2
      convert hprod.sub hsub2 using 1
      dsimp only [phi']
      ring
    have hphi_bound : ∀ s ≥ (0 : ℝ), phi' s ≤ -(0 : ℝ) * phi s := by
      intro s hs
      have hspec := (hdEt s hs).2
      have hdiff : dEt s - Et s ≤ C2 * EPN0 * Real.exp (Ca * s) := by linarith
      have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
      rw [neg_zero, zero_mul]
      dsimp only [phi']
      calc
        Real.exp (-s) * (dEt s - Et s) - C2 * EPN0 * Real.exp ((Ca - 1) * s)
          ≤ Real.exp (-s) * (C2 * EPN0 * Real.exp (Ca * s)) -
              C2 * EPN0 * Real.exp ((Ca - 1) * s) := by nlinarith
        _ = C2 * EPN0 * (Real.exp (-s) * Real.exp (Ca * s)) -
              C2 * EPN0 * Real.exp ((Ca - 1) * s) := by ring
        _ = C2 * EPN0 * Real.exp (-s + Ca * s) - C2 * EPN0 * Real.exp ((Ca - 1) * s) := by
              rw [← Real.exp_add]
        _ = 0 := by
              have hexp_arg : -s + Ca * s = (Ca - 1) * s := by ring
              rw [hexp_arg, sub_self]
    have hle0 : phi t ≤ phi 0 := by
      simpa using TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hphi_deriv hphi_bound ht
    dsimp [phi] at hle0
    simp only [neg_zero, Real.exp_zero, one_mul, mul_zero, sub_self, zero_mul,
      sub_zero] at hle0
    have hmul := mul_le_mul_of_nonneg_left
      (show Real.exp (-t) * Et t ≤
          Et 0 + (C2 / (1 - Ca)) * (1 - Real.exp ((Ca - 1) * t)) * EPN0 by
        linarith) (le_of_lt (Real.exp_pos t))
    have hexp_cancel : Real.exp t * (Real.exp (-t) * Et t) = Et t := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hexp_cancel] at hmul
    calc
      Et t ≤ Real.exp t * (Et 0 + (C2 / (1 - Ca)) * (1 - Real.exp ((Ca - 1) * t)) * EPN0) := hmul
      _ = Real.exp t * Et 0 +
          (C2 / (1 - Ca)) * (Real.exp t - Real.exp t * Real.exp ((Ca - 1) * t)) * EPN0 := by ring
      _ = Real.exp t * Et 0 +
          (C2 / (1 - Ca)) * (Real.exp t - Real.exp (t + (Ca - 1) * t)) * EPN0 := by
            rw [← Real.exp_add]
      _ = Real.exp t * Et 0 +
          (C2 / (1 - Ca)) * (Real.exp t - Real.exp (Ca * t)) * EPN0 := by
            have hexp_arg : t + (Ca - 1) * t = Ca * t := by ring
            rw [hexp_arg]

/-- **Main Theorem** (`tex/stability.tex`, Theorem at lines 348–362):
Given appropriate boundary conditions ($BT.s(t) \le 0$), the total $L^2$ energy
$\mathcal{E}(t) = \frac{\varepsilon_0}{2}\|\mathbf{E}\|_{L^2}^2 +
\frac{\mu_0}{2}\|\mathbf{H}\|_{L^2}^2 + \sum_{(j,i) \in \mathcal{T}} \delta_{ji}
\left\{\frac{1}{2}\|\partial_t \mathbf{P}_{ji}\|_{L^2}^2 +
\frac{\omega_{ji}^2}{2}\|\mathbf{P}_{ji}\|_{L^2}^2\right\} +
\frac{\mathcal{K}}{2}\|\mathbf{N}\|_{L^2}^2$
of the paired-transition Maxwell–MLA system has bounded exponential growth in time:
there exist constants $K_1 > 0$ and $K_2 > 0$ such that
$$\mathcal{E}(t) \le K_1 e^{K_2 t} \qquad \text{for all } t \ge 0.$$ -/
theorem maxwellMLA_longTime_energy_stability {Nn : ℕ} {p : PairedMaxwellMLAParams Nn}
    {Ω : Set Euclid3}
    {E dE H dH : Euclid3 → ℝ → Euclid3}
    {P dP ddP : TransitionPair Nn → Euclid3 → ℝ → Euclid3}
    {N dN : Fin Nn → Euclid3 → ℝ → ℝ}
    {boundaryFlux : ℝ → ℝ}
    (hsol : IsPairedMaxwellMLASolution p Ω E dE H dH P dP ddP N dN boundaryFlux) :
    ∃ K1 > 0, ∃ K2 > 0, ∀ t ≥ (0 : ℝ),
      totalEnergy p Ω E H P dP N t ≤ K1 * Real.exp (K2 * t) := by
  let E0 := totalEnergy p Ω E H P dP N 0
  let EPN0 := pnEnergy p Ω P dP N 0
  let C2 := totalEnergyCouplingConst p
  let Ca := alphaGrowthRate p
  have hE0 := totalEnergy_nonneg p Ω E H P dP N 0
  have hEPN0 := pnEnergy_nonneg p Ω P dP N 0
  have hC2 := totalEnergyCouplingConst_pos p
  by_cases hCa1 : Ca = 1
  · refine ⟨E0 + C2 * EPN0 + 1, by positivity, 2, by norm_num, fun t ht ↦ ?_⟩
    have hbound := totalEnergy_inhomogeneous_bound hsol ht
    simp only [Ca, hCa1, ↓reduceIte] at hbound
    have ht_le : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_sq : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
    have h1 : C2 * t * Real.exp t * EPN0 ≤ C2 * EPN0 * Real.exp (2 * t) := by
      have hm := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ C2 * Real.exp t * EPN0)
      have heq : Real.exp t * (C2 * Real.exp t * EPN0) = C2 * EPN0 * Real.exp (2 * t) := by
        rw [← hexp_sq]; ring
      linarith
    have h2 : Real.exp t * E0 ≤ E0 * Real.exp (2 * t) := by
      nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : t ≤ 2 * t)) hE0]
    have h3 : (E0 + C2 * EPN0) * Real.exp (2 * t) ≤
        (E0 + C2 * EPN0 + 1) * Real.exp (2 * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
    linarith
  · by_cases hCa_lt : Ca < 1
    · have h1m_pos : 0 < 1 - Ca := sub_pos.mpr hCa_lt
      refine ⟨E0 + (C2 / (1 - Ca)) * EPN0 + 1, by positivity, 1, by norm_num, fun t ht ↦ ?_⟩
      have hbound := totalEnergy_inhomogeneous_bound hsol ht
      simp only [Ca, hCa1, ↓reduceIte] at hbound
      have hexp_le : Real.exp (Ca * t) ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith)
      have hcoef_nonneg : 0 ≤ (C2 / (1 - Ca)) * EPN0 := by positivity
      have h1 : (C2 / (1 - Ca)) * (Real.exp t - Real.exp (Ca * t)) * EPN0 ≤
          (C2 / (1 - Ca)) * EPN0 * Real.exp (1 * t) := by
        have hm := mul_le_mul_of_nonneg_left
          (show Real.exp t - Real.exp (Ca * t) ≤ Real.exp t by linarith [Real.exp_pos (Ca * t)])
          hcoef_nonneg
        simpa [one_mul] using by linarith
      have h2 : Real.exp t * E0 ≤ E0 * Real.exp (1 * t) := by simp [mul_comm]
      have h3 : (E0 + (C2 / (1 - Ca)) * EPN0) * Real.exp (1 * t) ≤
          (E0 + (C2 / (1 - Ca)) * EPN0 + 1) * Real.exp (1 * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
      linarith
    · have hCa_gt : 1 < Ca := lt_of_le_of_ne (not_lt.mp hCa_lt) (Ne.symm hCa1)
      have hCam1_pos : 0 < Ca - 1 := sub_pos.mpr hCa_gt
      refine ⟨E0 + (C2 / (Ca - 1)) * EPN0 + 1, by positivity, Ca, by linarith, fun t ht ↦ ?_⟩
      have hbound := totalEnergy_inhomogeneous_bound hsol ht
      simp only [Ca, hCa1, ↓reduceIte] at hbound
      have hexp_le : Real.exp t ≤ Real.exp (Ca * t) := Real.exp_le_exp.mpr (by nlinarith)
      have hflip : (C2 / (1 - Ca)) * (Real.exp t - Real.exp (Ca * t)) * EPN0 =
          (C2 / (Ca - 1)) * (Real.exp (Ca * t) - Real.exp t) * EPN0 := by
        have hdiv : C2 / (1 - Ca) = -(C2 / (Ca - 1)) := by rw [← div_neg]; congr 1; ring
        rw [hdiv]; ring
      have hcoef_nonneg : 0 ≤ (C2 / (Ca - 1)) * EPN0 := by positivity
      have h1 : (C2 / (1 - Ca)) * (Real.exp t - Real.exp (Ca * t)) * EPN0 ≤
          (C2 / (Ca - 1)) * EPN0 * Real.exp (Ca * t) := by
        rw [hflip]
        have hm := mul_le_mul_of_nonneg_left
          (show Real.exp (Ca * t) - Real.exp t ≤ Real.exp (Ca * t) by linarith [Real.exp_pos t])
          hcoef_nonneg
        linarith
      have h2 : Real.exp t * E0 ≤ E0 * Real.exp (Ca * t) := by
        nlinarith [mul_le_mul_of_nonneg_right hexp_le hE0]
      have h3 : (E0 + (C2 / (Ca - 1)) * EPN0) * Real.exp (Ca * t) ≤
          (E0 + (C2 / (Ca - 1)) * EPN0 + 1) * Real.exp (Ca * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
      linarith

end Papers.arxiv_2108_09519
