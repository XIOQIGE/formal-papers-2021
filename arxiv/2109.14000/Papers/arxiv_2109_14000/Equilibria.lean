module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C. H. Leung, María E. Gibbs, and Philip E. Paré, "The Impact of Vaccine Hesitancy on Epidemic
Spreading", arXiv:2109.14000 (v1), https://arxiv.org/abs/2109.14000. Original paper copyright (c)
2021 C. H. Leung, María E. Gibbs, and Philip E. Paré, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_14000.Invariance

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Equilibria and Reproduction Numbers of the SIRS-$V_\kappa$ Model

Equilibria, disease-free equilibrium (DFE), endemic equilibrium point (EEP), general
next-generation matrix (NGM) basic and effective reproduction numbers, strict positivity of the
EEP, uniqueness of both equilibrium classes, and the threshold existence criterion
$(1 - \kappa)\frac{\beta}{\gamma} > 1$ from Section III of C. H. Leung, María E. Gibbs, and
Philip E. Paré, *"The Impact of Vaccine Hesitancy on Epidemic Spreading"*, `arXiv:2109.14000v1`.

## Main declarations

* `Papers.arxiv_2109_14000.«sirs-v».IsEquilibrium`: admissible steady state $z \in \mathcal{S}$
  where the SIRS-$V_\kappa$ vector field vanishes.
* `Papers.arxiv_2109_14000.«sirs-v».IsDFE`, `Papers.arxiv_2109_14000.«sirs-v».IsEEP`: disease-free
  ($I^* = 0$) and endemic ($I^* > 0$) equilibria (Definitions III.1 and III.2).
* `Papers.arxiv_2109_14000.«sirs-v».infectedJacobian`,
  `Papers.arxiv_2109_14000.«sirs-v».nextGenerationMatrix`,
  `Papers.arxiv_2109_14000.«sirs-v».ngmBasicReproductionNumber`: general $m \times m$
  infected-compartment Jacobians $F, G$, next-generation matrix $F G^{-1}$, and spectral radius
  $\sigma(F G^{-1})$ (Definition III.3).
* `Papers.arxiv_2109_14000.«sirs-v».basicReproductionNumber`,
  `Papers.arxiv_2109_14000.basicReproductionNumber_eq_div`,
  `Papers.arxiv_2109_14000.«sirs-v».effectiveReproductionNumber`,
  `Papers.arxiv_2109_14000.effectiveReproductionNumber_le`: basic reproduction number
  $\mathcal{R}_0 = \sigma(F G^{-1}) = \beta / \gamma$ and upper bound
  $\mathcal{R}_t \le (1 - V)\beta / \gamma$ (Definition III.3 and Proposition 1).
* `Papers.arxiv_2109_14000.pos_and_vaccinated_eq_of_isEEP`, `Papers.arxiv_2109_14000.pos_of_isEEP`,
  `Papers.arxiv_2109_14000.vaccinated_eq_kappaBar_and_kappa_lt_one_of_isEEP`: strict positivity of
  all four EEP compartments and $V^{(e)} = \underline{\kappa} = \kappa < 1$ (Lemma III.1).
* `Papers.arxiv_2109_14000.«sirs-v».dfeState`, `Papers.arxiv_2109_14000.isDFE_iff`,
  `Papers.arxiv_2109_14000.existsUnique_isDFE`: existence and uniqueness of the DFE
  $(1 - \underline{\kappa}, 0, 0, \underline{\kappa})$ (Proposition 2).
* `Papers.arxiv_2109_14000.«sirs-v».eepState`, `Papers.arxiv_2109_14000.isEEP_iff`,
  `Papers.arxiv_2109_14000.eepState_infected_div_recovered`: closed-form uniqueness of the EEP and
  ratio $I^{(e)} / R^{(e)} = \omega / \gamma$ (Proposition 3).
* `Papers.arxiv_2109_14000.exists_isEEP_iff`,
  `Papers.arxiv_2109_14000.exists_isEEP_iff_reproduction_gt_one`: necessary and sufficient EEP
  existence condition $\kappa < 1 - \gamma/\beta$, equivalently $(1 - \kappa)\beta/\gamma > 1$
  (Lemma III.2).

## Source correspondence

* `main.tex` (`arXiv:2109.14000v1`):
  * Section III (line 869): Definition III.1 (`IsDFE`).
  * Section III (line 875): Definition III.2 (`IsEEP`).
  * Section III (line 881): Lemma III.1 (`pos_and_vaccinated_eq_of_isEEP`, `pos_of_isEEP`,
    `vaccinated_eq_kappaBar_and_kappa_lt_one_of_isEEP`).
  * Section III (lines 932–961): Definition III.3 (`infectedJacobian`, `nextGenerationMatrix`,
    `ngmBasicReproductionNumber`, `basicReproductionNumber`, `effectiveReproductionNumber`) and
    Proposition 1 (`basicReproductionNumber_eq_ngm`, `basicReproductionNumber_eq_div`,
    `effectiveReproductionNumber_le`, `effectiveReproductionNumber_le_of_sirsvSolution`).
  * Section III (line 982): Proposition 2 (`dfeState`, `isDFE_iff`, `existsUnique_isDFE`).
  * Section III (line 1053): Proposition 3 (`eepState`, `isEEP_iff`,
    `eepState_infected_div_recovered`).
  * Section III (line 1114): Lemma III.2 (`exists_isEEP_iff`,
    `exists_isEEP_iff_reproduction_gt_one`).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2109_14000

open «sirs-v»

/-! ### Admissible equilibria, DFE, and EEP (Definitions III.1 and III.2) -/

namespace «sirs-v»

/-- An admissible equilibrium of the grouped SIRS-$V_\kappa$ system: a state $z \in \mathcal{S}$
at which the vector field vanishes identically. -/
@[expose]
def IsEquilibrium (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : Prop :=
  z ∈ admissibleSimplex κ ∧ sirsvField β γ ρ κ ω z = 0

end «sirs-v»

theorem isEquilibrium_def (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    IsEquilibrium β γ ρ κ ω z ↔ z ∈ admissibleSimplex κ ∧ sirsvField β γ ρ κ ω z = 0 :=
  Iff.rfl

/-- Coordinatewise characterization of `IsEquilibrium`. -/
theorem isEquilibrium_iff_coords {β γ ρ κ ω : ℝ} {z : EuclideanSpace ℝ (Fin 4)} :
    IsEquilibrium β γ ρ κ ω z ↔
      z ∈ admissibleSimplex κ ∧
        sirsvField β γ ρ κ ω z 0 = 0 ∧ sirsvField β γ ρ κ ω z 1 = 0 ∧
        sirsvField β γ ρ κ ω z 2 = 0 ∧ sirsvField β γ ρ κ ω z 3 = 0 := by
  rw [isEquilibrium_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3⟩ ↦ state_ext h0 h1 h2 h3⟩
  exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1,
    congrFun (congrArg WithLp.ofLp h) 2, congrFun (congrArg WithLp.ofLp h) 3⟩

/-- A constant trajectory at an admissible equilibrium solves the SIRS-$V_\kappa$ ODE on all of
$\mathbb{R}$. -/
theorem isSirsvSolutionOn_const_of_isEquilibrium {β γ ρ κ ω : ℝ}
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEquilibrium β γ ρ κ ω z) :
    IsSirsvSolutionOn β γ ρ κ ω (fun _ ↦ z) univ := by
  intro t _
  simpa [hz.2] using hasDerivAt_const t z

/-- Every admissible equilibrium is a global fixed point of `sirsvFlow`. -/
theorem sirsvFlow_eq_self_of_isEquilibrium {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEquilibrium β γ ρ κ ω z) (t : ℝ) :
    sirsvFlow hβ hγ hρ hκ hω t z = z := by
  rw [sirsvFlow_eq_flowOfLipschitz hβ hγ hρ hκ hω
    (exists_lipschitzWith_sirsvCutoffField hβ hγ hρ hκ hω).choose_spec]
  refine (TauCeti.forall_flowOfLipschitz_eq_self_iff _ z).mpr ?_ t
  rw [sirsvCutoffField_eq_of_mem_admissibleSimplex hz.1, hz.2]

namespace «sirs-v»

/-- **Disease-Free Equilibrium (DFE)**: an admissible equilibrium with zero infected population
$I^{(d)} = 0$. -/
@[expose]
def IsDFE (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsEquilibrium β γ ρ κ ω z ∧ z 1 = 0

end «sirs-v»

theorem isDFE_def (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    IsDFE β γ ρ κ ω z ↔ IsEquilibrium β γ ρ κ ω z ∧ z 1 = 0 :=
  Iff.rfl

namespace «sirs-v»

/-- **Endemic Equilibrium Point (EEP)**: an admissible equilibrium with strictly positive infected
population $I^{(e)} > 0$. -/
@[expose]
def IsEEP (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : Prop :=
  IsEquilibrium β γ ρ κ ω z ∧ 0 < z 1

end «sirs-v»

theorem isEEP_def (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    IsEEP β γ ρ κ ω z ↔ IsEquilibrium β γ ρ κ ω z ∧ 0 < z 1 :=
  Iff.rfl

/-- Every admissible equilibrium in $\mathcal{S}$ is either a DFE or an EEP. -/
theorem isDFE_or_isEEP_of_isEquilibrium {β γ ρ κ ω : ℝ}
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEquilibrium β γ ρ κ ω z) :
    IsDFE β γ ρ κ ω z ∨ IsEEP β γ ρ κ ω z := by
  have hI : 0 ≤ z 1 := (mem_admissibleSimplex_iff_nonneg.mp hz.1).2.1
  rcases eq_or_lt_of_le hI with h0 | hpos
  · exact Or.inl ⟨hz, h0.symm⟩
  · exact Or.inr ⟨hz, hpos⟩

/-- No state can simultaneously be both a DFE and an EEP. -/
theorem not_isDFE_and_isEEP {β γ ρ κ ω : ℝ} {z : EuclideanSpace ℝ (Fin 4)} :
    ¬ (IsDFE β γ ρ κ ω z ∧ IsEEP β γ ρ κ ω z) := by
  rintro ⟨⟨_, h0⟩, ⟨_, hpos⟩⟩
  linarith

/-! ### General Next-Generation Matrix and Reproduction Numbers (Definition III.3, Proposition 1) -/

namespace «sirs-v»

/-- The $m \times m$ infected-compartment Jacobian matrix
$\left[\frac{\partial h_i(z_0)}{\partial z_{\mathrm{idx}(j)}}\right]_{i,j}$ of a rate map
$h : \mathbb{R}^n \to \mathbb{R}^m$ with respect to the $m$ infected compartments indexed by
`idx : Fin m → Fin n` at reference state `z₀`. -/
@[expose]
noncomputable def infectedJacobian {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (idx : Fin m → Fin n) (z₀ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun z ↦ h z i) z₀ (WithLp.toLp 2 (Pi.single (idx j) (1 : ℝ)))

end «sirs-v»

theorem infectedJacobian_apply {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (idx : Fin m → Fin n) (z₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    infectedJacobian h idx z₀ i j =
      fderiv ℝ (fun z ↦ h z i) z₀ (WithLp.toLp 2 (Pi.single (idx j) (1 : ℝ))) :=
  rfl

namespace «sirs-v»

/-- The $m \times m$ **next-generation matrix** $F G^{-1}$, where
$F = \left[\frac{\partial f_i(z_0)}{\partial z_{\mathrm{idx}(j)}}\right]$ is the Jacobian of
new-infection appearance rates and
$G = \left[\frac{\partial g_i(z_0)}{\partial z_{\mathrm{idx}(j)}}\right]$ is the Jacobian of
compartment-transfer rates at reference state $z_0$. -/
@[expose]
noncomputable def nextGenerationMatrix {n m : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (idx : Fin m → Fin n) (z₀ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  infectedJacobian f idx z₀ * (infectedJacobian g idx z₀)⁻¹

end «sirs-v»

theorem nextGenerationMatrix_def {n m : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (idx : Fin m → Fin n) (z₀ : EuclideanSpace ℝ (Fin n)) :
    nextGenerationMatrix f g idx z₀ =
      infectedJacobian f idx z₀ * (infectedJacobian g idx z₀)⁻¹ :=
  rfl

namespace «sirs-v»

/-- **General NGM basic reproduction number** (Definition III.3): the spectral radius
$\sigma(F G^{-1})$ of the $m \times m$ next-generation matrix evaluated at $z_0$. -/
@[expose]
noncomputable def ngmBasicReproductionNumber {n m : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (idx : Fin m → Fin n) (z₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (spectralRadius ℂ ((nextGenerationMatrix f g idx z₀).map Complex.ofRealHom)).toReal

end «sirs-v»

theorem ngmBasicReproductionNumber_def {n m : ℕ}
    (f g : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (idx : Fin m → Fin n) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ngmBasicReproductionNumber f g idx z₀ =
      (spectralRadius ℂ ((nextGenerationMatrix f g idx z₀).map Complex.ofRealHom)).toReal :=
  rfl

private lemma spectralRadius_fin_one_real (K : Matrix (Fin 1) (Fin 1) ℝ) :
    (spectralRadius ℂ (K.map Complex.ofRealHom)).toReal = |K 0 0| := by
  let M : Matrix (Fin 1) (Fin 1) ℂ := K.map Complex.ofRealHom
  have hM_alg : M = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (K 0 0 : ℂ) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [M, Algebra.algebraMap_eq_smul_one]
  have hspec : spectrum ℂ M = {(K 0 0 : ℂ)} := by
    ext r
    rw [spectrum.mem_iff, hM_alg, ← map_sub, Matrix.isUnit_iff_isUnit_det]
    have hdet : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (r - (K 0 0 : ℂ))).det =
        r - (K 0 0 : ℂ) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hdet, isUnit_iff_ne_zero, not_not, sub_eq_zero, Set.mem_singleton_iff]
  rw [show (spectralRadius ℂ (K.map Complex.ofRealHom)) = spectralRadius ℂ M from rfl,
    spectralRadius_eq_of_unital, hspec, iSup_singleton, ENNReal.coe_toReal, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs]

namespace «sirs-v»

/-- Rate of appearance of new infections $f(S, I) = \beta S I$ in the next-generation
decomposition $\dot{I} = f(S, I) - g(I)$. -/
@[expose]
def newInfectionRate (β S I : ℝ) : ℝ := β * S * I

/-- Rate of transfer out of the infected compartment $g(I) = \gamma I$ in the next-generation
decomposition $\dot{I} = f(S, I) - g(I)$. -/
@[expose]
def removalRate (γ I : ℝ) : ℝ := γ * I

end «sirs-v»

theorem sirsvField_apply_one_eq_sub (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 1 = newInfectionRate β (z 0) (z 1) - removalRate γ (z 1) :=
  rfl

/-- Partial derivative $\frac{\partial f}{\partial I}(S, I) = \beta S$ of the new-infection rate. -/
theorem hasDerivAt_newInfectionRate (β S I : ℝ) :
    HasDerivAt (fun x ↦ newInfectionRate β S x) (β * S) I :=
  ((hasDerivAt_id I).const_mul (β * S)).congr_deriv (mul_one _)

/-- Partial derivative $\frac{\partial g}{\partial I}(I) = \gamma$ of the infected-removal rate. -/
theorem hasDerivAt_removalRate (γ I : ℝ) :
    HasDerivAt (fun x ↦ removalRate γ x) γ I :=
  ((hasDerivAt_id I).const_mul γ).congr_deriv (mul_one _)

namespace «sirs-v»

/-- Vector-valued new-infection appearance rate $f : \mathbb{R}^4 \to \mathbb{R}^1$ for the
single infected compartment $I = z_1$ of the grouped SIRS-$V_\kappa$ system. -/
@[expose]
def sirsvNewInfection (β : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : Fin 1 → ℝ :=
  fun _ ↦ newInfectionRate β (z 0) (z 1)

/-- Vector-valued infected-removal rate $g : \mathbb{R}^4 \to \mathbb{R}^1$ for the single
infected compartment $I = z_1$ of the grouped SIRS-$V_\kappa$ system. -/
@[expose]
def sirsvRemoval (γ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : Fin 1 → ℝ :=
  fun _ ↦ removalRate γ (z 1)

/-- Infected-compartment coordinate index map for the grouped SIRS-$V_\kappa$ system ($m = 1$,
$n = 4$, selecting coordinate $1$, i.e., $I$). -/
@[expose]
def sirsvInfectedIdx : Fin 1 → Fin 4 := fun _ ↦ 1

end «sirs-v»

theorem sirsvField_apply_one_eq_ngm_sub (β γ ρ κ ω : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    sirsvField β γ ρ κ ω z 1 = sirsvNewInfection β z 0 - sirsvRemoval γ z 0 :=
  rfl

private noncomputable def coordCLM (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toContinuousLinearMap

private lemma coordCLM_apply (k : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    coordCLM k z = z k := rfl

private lemma hasFDerivAt_coord (k : Fin 4) (z₀ : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z k) (coordCLM k) z₀ :=
  (coordCLM k).hasFDerivAt

/-- Infected-compartment Jacobian $F = \left[\frac{\partial (\beta S I)}{\partial I}(z_0)\right]
= [\beta S_0]$ of the SIRS-$V_\kappa$ new-infection map. -/
theorem infectedJacobian_sirsvNewInfection (β : ℝ) (z₀ : EuclideanSpace ℝ (Fin 4)) :
    infectedJacobian (sirsvNewInfection β) sirsvInfectedIdx z₀ = Matrix.of ![![β * z₀ 0]] := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ β * z 0)
      (β • coordCLM 0) z₀ :=
    (hasFDerivAt_coord 0 z₀).const_mul β
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) (coordCLM 1) z₀ :=
    hasFDerivAt_coord 1 z₀
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ sirsvNewInfection β z 0)
      ((β * z₀ 0) • coordCLM 1 + z₀ 1 • (β • coordCLM 0)) z₀ :=
    h0.mul h1
  rw [infectedJacobian_apply, hmul.fderiv]
  simp [sirsvInfectedIdx, coordCLM_apply]

/-- Infected-compartment Jacobian $G = \left[\frac{\partial (\gamma I)}{\partial I}(z_0)\right]
= [\gamma]$ of the SIRS-$V_\kappa$ removal map. -/
theorem infectedJacobian_sirsvRemoval (γ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 4)) :
    infectedJacobian (sirsvRemoval γ) sirsvInfectedIdx z₀ = Matrix.of ![![γ]] := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ sirsvRemoval γ z 0)
      (γ • coordCLM 1) z₀ :=
    (hasFDerivAt_coord 1 z₀).const_mul γ
  rw [infectedJacobian_apply, h1.fderiv]
  simp [sirsvInfectedIdx, coordCLM_apply]

/-- When $\gamma \ne 0$, the infected-removal Jacobian $G = [\gamma]$ is invertible. -/
theorem isUnit_det_infectedJacobian_sirsvRemoval {γ : ℝ} (hγ : γ ≠ 0)
    (z₀ : EuclideanSpace ℝ (Fin 4)) :
    IsUnit (infectedJacobian (sirsvRemoval γ) sirsvInfectedIdx z₀).det := by
  rw [infectedJacobian_sirsvRemoval, Matrix.det_fin_one]
  simpa using hγ

/-- Closed-form $1 \times 1$ next-generation matrix $F G^{-1} = [\beta S_0 / \gamma]$ of the
grouped SIRS-$V_\kappa$ system at state $z_0$. -/
theorem nextGenerationMatrix_sirsv (β γ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 4)) :
    nextGenerationMatrix (sirsvNewInfection β) (sirsvRemoval γ) sirsvInfectedIdx z₀ =
      Matrix.of ![![β * z₀ 0 / γ]] := by
  rw [nextGenerationMatrix_def, infectedJacobian_sirsvNewInfection, infectedJacobian_sirsvRemoval]
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.inv_def]
  simp [div_eq_mul_inv]

/-- General NGM spectral radius $\sigma(F G^{-1}) = |\beta S_0 / \gamma|$ of the grouped
SIRS-$V_\kappa$ system at any state $z_0$. -/
theorem ngmBasicReproductionNumber_sirsv (β γ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 4)) :
    ngmBasicReproductionNumber (sirsvNewInfection β) (sirsvRemoval γ) sirsvInfectedIdx z₀ =
      |β * z₀ 0 / γ| := by
  rw [ngmBasicReproductionNumber_def, nextGenerationMatrix_sirsv, spectralRadius_fin_one_real]
  rfl

namespace «sirs-v»

/-- **Basic reproduction number** $\mathcal{R}_0 := \sigma(F G^{-1})$ of the grouped
SIRS-$V_\kappa$ model, defined via the general next-generation matrix spectral radius evaluated at
the fully susceptible state $z_0 = (1, 0, 0, 0)$. -/
@[expose]
noncomputable def basicReproductionNumber (β γ : ℝ) : ℝ :=
  ngmBasicReproductionNumber (sirsvNewInfection β) (sirsvRemoval γ)
    sirsvInfectedIdx (mkState 1 0 0 0)

end «sirs-v»

theorem basicReproductionNumber_def (β γ : ℝ) :
    basicReproductionNumber β γ =
      ngmBasicReproductionNumber (sirsvNewInfection β) (sirsvRemoval γ)
        sirsvInfectedIdx (mkState 1 0 0 0) :=
  rfl

/-- Next-generation matrix identity $\mathcal{R}_0 = \sigma(F G^{-1})$ for the grouped
SIRS-$V_\kappa$ model at the fully susceptible state $z_0 = (1, 0, 0, 0)$. -/
theorem basicReproductionNumber_eq_ngm (β γ : ℝ) :
    basicReproductionNumber β γ =
      (spectralRadius ℂ
        ((infectedJacobian (sirsvNewInfection β) sirsvInfectedIdx (mkState 1 0 0 0) *
          (infectedJacobian (sirsvRemoval γ) sirsvInfectedIdx (mkState 1 0 0 0))⁻¹).map
            Complex.ofRealHom)).toReal :=
  rfl

/-- **Proposition 1 (part 1)**: For positive parameters $\beta, \gamma > 0$ (and any fully
susceptible reference state $z_0$ with $S_0 = 1$), the next-generation spectral radius equals
$\frac{\beta}{\gamma}$. -/
theorem ngmBasicReproductionNumber_sirsv_of_susceptible {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hS : z₀ 0 = 1) :
    ngmBasicReproductionNumber (sirsvNewInfection β) (sirsvRemoval γ) sirsvInfectedIdx z₀ =
      β / γ := by
  rw [ngmBasicReproductionNumber_sirsv, hS, mul_one, abs_of_pos (div_pos hβ hγ)]

/-- **Proposition 1 (part 1)**: The basic reproduction number of the grouped SIRS-$V_\kappa$ model
is $\mathcal{R}_0 = \frac{\beta}{\gamma}$ for $\beta, \gamma > 0$. -/
theorem basicReproductionNumber_eq_div {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    basicReproductionNumber β γ = β / γ :=
  ngmBasicReproductionNumber_sirsv_of_susceptible hβ hγ rfl

namespace «sirs-v»

/-- **Effective reproduction number** $\mathcal{R}_t := S \cdot \mathcal{R}_0$. -/
@[expose]
noncomputable def effectiveReproductionNumber (β γ S : ℝ) : ℝ :=
  S * basicReproductionNumber β γ

end «sirs-v»

theorem effectiveReproductionNumber_def (β γ S : ℝ) :
    effectiveReproductionNumber β γ S = S * basicReproductionNumber β γ := rfl

/-- **Upper bound on the effective reproduction number** (Proposition 1, part 2): for any
admissible state $z \in \mathcal{S}$ and $\beta, \gamma > 0$,
$\mathcal{R}_t = S \frac{\beta}{\gamma} \le (1 - V) \frac{\beta}{\gamma}$. -/
theorem effectiveReproductionNumber_le {β γ κ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ admissibleSimplex κ) :
    effectiveReproductionNumber β γ (z 0) ≤ (1 - z 3) * (β / γ) := by
  rw [effectiveReproductionNumber_def, basicReproductionNumber_eq_div hβ hγ]
  rw [mem_admissibleSimplex_iff_nonneg] at hz
  rcases hz with ⟨_, hI, hR, _, _, hsum⟩
  have hS : z 0 ≤ 1 - z 3 := by linarith
  exact mul_le_mul_of_nonneg_right hS (div_nonneg hβ.le hγ.le)

/-- Along any SIRS-$V_\kappa$ trajectory starting in $\mathcal{S}$ at $t_0$, the effective
reproduction number satisfies $\mathcal{R}_t \le (1 - V(t)) \frac{\beta}{\gamma}$ for all
$t \ge t_0$. -/
theorem effectiveReproductionNumber_le_of_sirsvSolution {β γ ρ κ ω t₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ ∈ admissibleSimplex κ) {t : ℝ} (ht : t₀ ≤ t) :
    effectiveReproductionNumber β γ (z t 0) ≤ (1 - z t 3) * (β / γ) :=
  effectiveReproductionNumber_le hβ hγ
    (mem_admissibleSimplex_of_sirsvSolution hβ hγ hρ hκ hω hz hinit ht)

/-! ### Strictly positive EEP -/

/-- **Strictly Positive EEP**: if $z$ is an endemic equilibrium point of the grouped
SIRS-$V_\kappa$ system with positive parameters $\beta, \gamma, \rho, \kappa > 0$, then all four
compartments are strictly positive ($S^{(e)}, I^{(e)}, R^{(e)}, V^{(e)} > 0$) and
$V^{(e)} = \kappa$. -/
theorem pos_and_vaccinated_eq_of_isEEP {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEEP β γ ρ κ ω z) :
    0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ 0 < z 3 ∧ z 3 = κ := by
  rcases hz with ⟨heq, hI⟩
  rw [isEquilibrium_iff_coords] at heq
  rcases heq with ⟨hmem, _, hf1, hf2, hf3⟩
  rw [mem_admissibleSimplex_iff_nonneg] at hmem
  rcases hmem with ⟨_, _, hR0, _, _, _⟩
  have hS : 0 < z 0 := by
    simp only [sirsvField_apply_one] at hf1
    have hmul : (β * z 0 - γ) * z 1 = 0 := by linarith
    have hsub : β * z 0 - γ = 0 := (mul_eq_zero.mp hmul).resolve_right hI.ne'
    have hS_eq : z 0 = γ / β := by
      rw [eq_div_iff hβ.ne']
      linarith
    rw [hS_eq]
    exact div_pos hγ hβ
  have hR : 0 < z 2 := by
    rcases eq_or_lt_of_le hR0 with h0 | hpos
    · exfalso
      simp only [sirsvField_apply_two, ← h0, mul_zero, sub_zero] at hf2
      have hγI : 0 < γ * z 1 := mul_pos hγ hI
      linarith
    · exact hpos
  have hVk : z 3 = κ := by
    simp only [sirsvField_apply_three] at hf3
    have hSR : 0 < z 0 + z 2 := add_pos hS hR
    have h1 : 1 - z 3 / κ = 0 := by
      have hmul := (mul_eq_zero.mp hf3).resolve_right hSR.ne'
      exact (mul_eq_zero.mp hmul).resolve_left hρ.ne'
    have hdiv : z 3 / κ = 1 := by linarith
    exact (div_eq_one_iff_eq hκ.ne').mp hdiv
  refine ⟨hS, hI, hR, ?_, hVk⟩
  rw [hVk]
  exact hκ

/-- All four compartments of an endemic equilibrium are strictly positive. -/
theorem pos_of_isEEP {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEEP β γ ρ κ ω z) :
    0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ 0 < z 3 := by
  rcases pos_and_vaccinated_eq_of_isEEP hβ hγ hρ hκ hz with ⟨h0, h1, h2, h3, _⟩
  exact ⟨h0, h1, h2, h3⟩

/-- At any endemic equilibrium, $\kappa < 1$ and $V^{(e)} = \underline{\kappa} = \kappa$. -/
theorem vaccinated_eq_kappaBar_and_kappa_lt_one_of_isEEP {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEEP β γ ρ κ ω z) :
    z 3 = kappaBar κ ∧ κ < 1 := by
  rcases pos_and_vaccinated_eq_of_isEEP hβ hγ hρ hκ hz with ⟨h0, h1, h2, _, hVk⟩
  have hsum : z 0 + z 1 + z 2 + z 3 = 1 := (mem_admissibleSimplex_iff_nonneg.mp hz.1.1).2.2.2.2.2
  have hκ1 : κ < 1 := by linarith
  exact ⟨hVk.trans (kappaBar_eq_self hκ1.le).symm, hκ1⟩

/-! ### Existence and uniqueness of the DFE -/

namespace «sirs-v»

/-- Canonical disease-free equilibrium $(1 - \underline{\kappa}, 0, 0, \underline{\kappa})$. -/
@[expose]
def dfeState (κ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  mkState (1 - kappaBar κ) 0 0 (kappaBar κ)

end «sirs-v»

theorem dfeState_def (κ : ℝ) :
    dfeState κ = mkState (1 - kappaBar κ) 0 0 (kappaBar κ) := rfl

@[simp]
theorem dfeState_apply_zero (κ : ℝ) : dfeState κ 0 = 1 - kappaBar κ := rfl

@[simp]
theorem dfeState_apply_one (κ : ℝ) : dfeState κ 1 = 0 := rfl

@[simp]
theorem dfeState_apply_two (κ : ℝ) : dfeState κ 2 = 0 := rfl

@[simp]
theorem dfeState_apply_three (κ : ℝ) : dfeState κ 3 = kappaBar κ := rfl

/-- For every $\kappa > 0$, `dfeState κ` lies in the admissible simplex $\mathcal{S}$. -/
theorem dfeState_mem_admissibleSimplex {κ : ℝ} (hκ : 0 < κ) :
    dfeState κ ∈ admissibleSimplex κ := by
  rw [dfeState_def, mkState_mem_admissibleSimplex_iff]
  exact ⟨sub_nonneg.mpr (kappaBar_le_one κ), le_rfl, le_rfl, (kappaBar_pos hκ).le, le_rfl,
    by ring⟩

/-- For every $\kappa > 0$, `dfeState κ` is a disease-free equilibrium of the SIRS-$V_\kappa$
system. -/
theorem isDFE_dfeState {β γ ρ κ ω : ℝ} (hκ : 0 < κ) :
    IsDFE β γ ρ κ ω (dfeState κ) := by
  rw [isDFE_def, isEquilibrium_iff_coords]
  refine ⟨⟨dfeState_mem_admissibleSimplex hκ, ?_, ?_, ?_, ?_⟩, rfl⟩
  · have hzero : (1 - kappaBar κ / κ) * (1 - kappaBar κ) = 0 := by
      rcases le_or_gt κ 1 with hκ1 | hκ1
      · rw [kappaBar_eq_self hκ1, div_self hκ.ne', sub_self, zero_mul]
      · rw [kappaBar_eq_one hκ1.le, sub_self, mul_zero]
    simp only [dfeState_apply_zero, dfeState_apply_one, dfeState_apply_two, dfeState_apply_three,
      sirsvField_apply_zero]
    calc -β * (1 - kappaBar κ) * 0 - ρ * (1 - kappaBar κ / κ) * (1 - kappaBar κ) + ω * 0
        = -ρ * ((1 - kappaBar κ / κ) * (1 - kappaBar κ)) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  · simp [sirsvField_apply_one]
  · simp [sirsvField_apply_two]
  · have hzero : (1 - kappaBar κ / κ) * (1 - kappaBar κ) = 0 := by
      rcases le_or_gt κ 1 with hκ1 | hκ1
      · rw [kappaBar_eq_self hκ1, div_self hκ.ne', sub_self, zero_mul]
      · rw [kappaBar_eq_one hκ1.le, sub_self, mul_zero]
    simp only [dfeState_apply_zero, dfeState_apply_two, dfeState_apply_three,
      sirsvField_apply_three, add_zero]
    rw [mul_assoc, hzero, mul_zero]

/-- Characterization of disease-free equilibria: $z$ is a DFE if and only if
$z = (1 - \underline{\kappa}, 0, 0, \underline{\kappa})$. -/
theorem isDFE_iff {β γ ρ κ ω : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : EuclideanSpace ℝ (Fin 4)} :
    IsDFE β γ ρ κ ω z ↔ z = dfeState κ := by
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ isDFE_dfeState hκ⟩
  rcases hz with ⟨heq, hI⟩
  rw [isEquilibrium_iff_coords] at heq
  rcases heq with ⟨hmem, hf0, _, hf2, _⟩
  rw [mem_admissibleSimplex_iff_nonneg] at hmem
  rcases hmem with ⟨hS0, _, hR0, _, hVk, hsum⟩
  have hV_le_k : z 3 ≤ κ := hVk.trans (kappaBar_le_self κ)
  have hv_nonneg : 0 ≤ 1 - z 3 / κ := sub_nonneg.mpr ((div_le_one hκ).mpr hV_le_k)
  have hR : z 2 = 0 := by
    simp only [sirsvField_apply_two, hI, mul_zero, zero_sub] at hf2
    have hfac : -(ω + ρ * (1 - z 3 / κ)) * z 2 = 0 := by linarith
    have hpos : 0 < ω + ρ * (1 - z 3 / κ) := by positivity
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hpos.ne')
  have hV_eq : z 3 = kappaBar κ := by
    simp only [sirsvField_apply_zero, hI, hR, mul_zero, add_zero] at hf0
    have hfac : (1 - z 3 / κ) * z 0 = 0 := by
      have : ρ * ((1 - z 3 / κ) * z 0) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hρ.ne'
    rcases mul_eq_zero.mp hfac with hv | hS
    · have hz3 : z 3 = κ := (div_eq_one_iff_eq hκ.ne').mp (by linarith)
      have hκ1 : κ ≤ 1 := by linarith
      rw [hz3, kappaBar_eq_self hκ1]
    · have hz3 : z 3 = 1 := by linarith
      have h1κ : 1 ≤ κ := by linarith
      rw [hz3, kappaBar_eq_one h1κ]
  have hS_eq : z 0 = 1 - kappaBar κ := by linarith
  apply state_ext <;> simp [dfeState_def, hS_eq, hI, hR, hV_eq]

/-- **Existence and uniqueness of the DFE**: there exists a unique disease-free equilibrium of the
grouped SIRS-$V_\kappa$ system, namely $(1 - \underline{\kappa}, 0, 0, \underline{\kappa})$. -/
theorem existsUnique_isDFE {β γ ρ κ ω : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) :
    ∃! z, IsDFE β γ ρ κ ω z :=
  ⟨dfeState κ, isDFE_dfeState hκ, fun _ hz ↦ (isDFE_iff hρ hκ hω).mp hz⟩

/-! ### Existence and uniqueness of the EEP -/

namespace «sirs-v»

/-- Closed-form endemic equilibrium point
$\left(\frac{\gamma}{\beta}, \frac{1 - \kappa - \gamma/\beta}{1 + \gamma/\omega},
\frac{1 - \kappa - \gamma/\beta}{1 + \omega/\gamma}, \kappa\right)$. -/
@[expose]
noncomputable def eepState (β γ κ ω : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  mkState (γ / β) ((1 - κ - γ / β) / (1 + γ / ω))
    ((1 - κ - γ / β) / (1 + ω / γ)) κ

end «sirs-v»

theorem eepState_def (β γ κ ω : ℝ) :
    eepState β γ κ ω =
      mkState (γ / β) ((1 - κ - γ / β) / (1 + γ / ω))
        ((1 - κ - γ / β) / (1 + ω / γ)) κ := rfl

@[simp]
theorem eepState_apply_zero (β γ κ ω : ℝ) : eepState β γ κ ω 0 = γ / β := rfl

@[simp]
theorem eepState_apply_one (β γ κ ω : ℝ) :
    eepState β γ κ ω 1 = (1 - κ - γ / β) / (1 + γ / ω) := rfl

@[simp]
theorem eepState_apply_two (β γ κ ω : ℝ) :
    eepState β γ κ ω 2 = (1 - κ - γ / β) / (1 + ω / γ) := rfl

@[simp]
theorem eepState_apply_three (β γ κ ω : ℝ) : eepState β γ κ ω 3 = κ := rfl

/-- Ratio of infected to recovered compartments at `eepState`:
$I^{(e)} / R^{(e)} = \omega / \gamma$ whenever $1 - \kappa - \gamma/\beta \neq 0$. -/
theorem eepState_infected_div_recovered {β γ κ ω : ℝ}
    (hγ : 0 < γ) (hω : 0 < ω) (hne : 1 - κ - γ / β ≠ 0) :
    eepState β γ κ ω 1 / eepState β γ κ ω 2 = ω / γ := by
  simp only [eepState_apply_one, eepState_apply_two]
  have h1 : 0 < 1 + γ / ω := by positivity
  have h2 : 0 < 1 + ω / γ := by positivity
  field_simp [hγ.ne', hω.ne', hne, h1.ne', h2.ne']
  ring

/-- Uniqueness of the EEP: any endemic equilibrium of the grouped SIRS-$V_\kappa$ system coincides
with `eepState β γ κ ω` and satisfies $I^{(e)} / R^{(e)} = \omega / \gamma$. -/
theorem eq_eepState_of_isEEP {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : IsEEP β γ ρ κ ω z) :
    z = eepState β γ κ ω ∧ z 1 / z 2 = ω / γ := by
  rcases pos_and_vaccinated_eq_of_isEEP hβ hγ hρ hκ hz with ⟨_, hI, hR, _, hVk⟩
  rcases hz with ⟨heq, _⟩
  rw [isEquilibrium_iff_coords] at heq
  rcases heq with ⟨hmem, _, hf1, hf2, _⟩
  have hsum : z 0 + z 1 + z 2 + z 3 = 1 :=
    (mem_admissibleSimplex_iff_nonneg.mp hmem).2.2.2.2.2
  have hS : z 0 = γ / β := by
    simp only [sirsvField_apply_one] at hf1
    have hsub : β * z 0 - γ = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hI.ne'
    rw [eq_div_iff hβ.ne']
    linarith
  have hIR_rel : γ * z 1 = ω * z 2 := by
    simp only [sirsvField_apply_two, hVk, div_self hκ.ne', sub_self, mul_zero, zero_mul,
      sub_zero] at hf2
    linarith
  have hdiv : z 1 / z 2 = ω / γ := by
    rw [div_eq_div_iff hR.ne' hγ.ne']
    linarith
  have hIR_sum : z 1 + z 2 = 1 - κ - γ / β := by linarith
  have h1_pos : 0 < 1 + γ / ω := by positivity
  have h2_pos : 0 < 1 + ω / γ := by positivity
  have hI_eq : z 1 = (1 - κ - γ / β) / (1 + γ / ω) := by
    rw [eq_div_iff h1_pos.ne']
    have hrel' : z 2 = z 1 * (γ / ω) := by
      rw [← mul_div_assoc, eq_div_iff hω.ne']
      linarith
    calc z 1 * (1 + γ / ω) = z 1 + z 1 * (γ / ω) := by ring
      _ = z 1 + z 2 := by rw [← hrel']
      _ = 1 - κ - γ / β := hIR_sum
  have hR_eq : z 2 = (1 - κ - γ / β) / (1 + ω / γ) := by
    rw [eq_div_iff h2_pos.ne']
    have hrel' : z 1 = z 2 * (ω / γ) := by
      rw [← mul_div_assoc, eq_div_iff hγ.ne']
      linarith
    calc z 2 * (1 + ω / γ) = z 2 * (ω / γ) + z 2 := by ring
      _ = z 1 + z 2 := by rw [← hrel']
      _ = 1 - κ - γ / β := hIR_sum
  refine ⟨?_, hdiv⟩
  apply state_ext <;> simp [eepState_def, hS, hI_eq, hR_eq, hVk]

/-- Exact characterization of endemic equilibria: $z$ is an EEP if and only if
$\kappa < 1 - \gamma/\beta$ and $z = \mathrm{eepState}(\beta, \gamma, \kappa, \omega)$. -/
theorem isEEP_iff {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : EuclideanSpace ℝ (Fin 4)} :
    IsEEP β γ ρ κ ω z ↔ κ < 1 - γ / β ∧ z = eepState β γ κ ω := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hzeq := (eq_eepState_of_isEEP hβ hγ hρ hκ hω hz).1
    have hI : 0 < eepState β γ κ ω 1 := hzeq ▸ hz.2
    simp only [eepState_apply_one] at hI
    have h1_pos : 0 < 1 + γ / ω := by positivity
    have hnum : 0 < 1 - κ - γ / β := (div_pos_iff_of_pos_right h1_pos).mp hI
    exact ⟨by linarith, hzeq⟩
  · rintro ⟨hlt, rfl⟩
    have hnum : 0 < 1 - κ - γ / β := by linarith
    have h1_pos : 0 < 1 + γ / ω := by positivity
    have h2_pos : 0 < 1 + ω / γ := by positivity
    have hκ1 : κ < 1 := by
      have : 0 < γ / β := div_pos hγ hβ
      linarith
    have hmem : eepState β γ κ ω ∈ admissibleSimplex κ := by
      rw [eepState_def, mkState_mem_admissibleSimplex_iff]
      refine ⟨(div_pos hγ hβ).le, (div_pos hnum h1_pos).le, (div_pos hnum h2_pos).le, hκ.le,
        (kappaBar_eq_self hκ1.le).symm.le, ?_⟩
      have hfrac : 1 / (1 + γ / ω) + 1 / (1 + ω / γ) = 1 := by
        field_simp [hγ.ne', hω.ne']
        ring
      calc γ / β + (1 - κ - γ / β) / (1 + γ / ω) + (1 - κ - γ / β) / (1 + ω / γ) + κ
          = γ / β + (1 - κ - γ / β) * (1 / (1 + γ / ω) + 1 / (1 + ω / γ)) + κ := by ring
        _ = γ / β + (1 - κ - γ / β) * 1 + κ := by rw [hfrac]
        _ = 1 := by ring
    have hf2 : sirsvField β γ ρ κ ω (eepState β γ κ ω) 2 = 0 := by
      simp only [sirsvField_apply_two, eepState_apply_one, eepState_apply_two,
        eepState_apply_three, div_self hκ.ne', sub_self, mul_zero, zero_mul, sub_zero]
      field_simp [hγ.ne', hω.ne', h1_pos.ne', h2_pos.ne']
      ring
    have heq : IsEquilibrium β γ ρ κ ω (eepState β γ κ ω) := by
      rw [isEquilibrium_iff_coords]
      refine ⟨hmem, ?_, ?_, hf2, ?_⟩
      · simp only [sirsvField_apply_zero, eepState_apply_zero, eepState_apply_one,
          eepState_apply_two, eepState_apply_three, div_self hκ.ne', sub_self, mul_zero,
          zero_mul, sub_zero]
        have hβ_cancel : -β * (γ / β) = -γ := by
          field_simp [hβ.ne']
        rw [hβ_cancel]
        simp only [sirsvField_apply_two, eepState_apply_one, eepState_apply_two,
          eepState_apply_three, div_self hκ.ne', sub_self, mul_zero, zero_mul, sub_zero] at hf2
        linarith
      · simp only [sirsvField_apply_one, eepState_apply_zero, eepState_apply_one]
        rw [mul_div_cancel₀ γ hβ.ne', sub_self]
      · simp [sirsvField_apply_three, div_self hκ.ne']
    exact ⟨heq, div_pos hnum h1_pos⟩

/-- Algebraic equivalence between $\kappa < 1 - \frac{\gamma}{\beta}$ and
$(1 - \kappa)\frac{\beta}{\gamma} > 1$. -/
theorem kappa_lt_one_sub_div_iff {β γ κ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    κ < 1 - γ / β ↔ 1 < (1 - κ) * (β / γ) := by
  have hbg : 0 < β / γ := div_pos hβ hγ
  have hrel : (1 - κ) * (β / γ) - 1 = (1 - κ - γ / β) * (β / γ) := by
    field_simp [hγ.ne']
  constructor
  · intro hlt
    have hpos : 0 < (1 - κ - γ / β) * (β / γ) := mul_pos (by linarith) hbg
    linarith
  · intro hgt
    have hpos : 0 < (1 - κ - γ / β) * (β / γ) := by linarith
    have hnum : 0 < 1 - κ - γ / β := (mul_pos_iff_of_pos_right hbg).mp hpos
    linarith

/-- **Necessary and sufficient condition for existence of EEP**: an endemic equilibrium exists in
$\mathcal{S}$ if and only if $\kappa < 1 - \frac{\gamma}{\beta}$. -/
theorem exists_isEEP_iff {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) :
    (∃ z, IsEEP β γ ρ κ ω z) ↔ κ < 1 - γ / β := by
  constructor
  · rintro ⟨z, hz⟩
    exact ((isEEP_iff hβ hγ hρ hκ hω).mp hz).1
  · intro hlt
    exact ⟨eepState β γ κ ω, (isEEP_iff hβ hγ hρ hκ hω).mpr ⟨hlt, rfl⟩⟩

/-- **Threshold form of EEP existence**: an endemic equilibrium exists in $\mathcal{S}$ if and only
if $(1 - \kappa)\frac{\beta}{\gamma} > 1$. -/
theorem exists_isEEP_iff_reproduction_gt_one {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) :
    (∃ z, IsEEP β γ ρ κ ω z) ↔ 1 < (1 - κ) * (β / γ) :=
  (exists_isEEP_iff hβ hγ hρ hκ hω).trans (kappa_lt_one_sub_div_iff hβ hγ)

/-- When $\kappa < 1 - \gamma/\beta$, there exists a unique endemic equilibrium in $\mathcal{S}$. -/
theorem existsUnique_isEEP_of_lt {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (hlt : κ < 1 - γ / β) :
    ∃! z, IsEEP β γ ρ κ ω z :=
  ⟨eepState β γ κ ω, (isEEP_iff hβ hγ hρ hκ hω).mpr ⟨hlt, rfl⟩,
    fun _ hz ↦ ((isEEP_iff hβ hγ hρ hκ hω).mp hz).2⟩

end Papers.arxiv_2109_14000
