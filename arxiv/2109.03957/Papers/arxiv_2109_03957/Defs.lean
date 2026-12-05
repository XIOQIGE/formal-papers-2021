module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Malgorzata Anna
   Tyczynska, Santiago Schnell, "Hunting $\varepsilon$: The origin and validity of
   quasi-steady-state reductions in enzyme kinetics", arXiv:2109.03957v2,
   https://arxiv.org/abs/2109.03957, DOI: https://doi.org/10.1137/20M135073X. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Carriers and Model Definitions for the IAZA Reaction Mechanism

This module formalizes the reaction network carriers, reduced planar and three-dimensional vector
fields, equilibrium points, nullclines, positively invariant phase-plane domains, critical
submanifolds, quasi-steady-state (QSS) reduction functions, and dimensionless singular
perturbation parameters for the intermolecular autocatalytic zymogen activation (IAZA) reaction
mechanism analyzed in Eilertsen, Tyczynska, and Schnell (`arXiv:2109.03957v2`), verified under
standard Lean axioms.

## Main declarations

- **Mass-action reaction network**: `IAZASpecies`, `IAZAComplex`, `IAZAReaction`, `iazaNetwork`,
  `iazaIrreversibleNetwork`, `iazaInit4D`, `iaza4DField`, `massActionDrift_iazaNetwork`.
- **Conservation quantities, reduced ODE fields, and rate ratios**: `totalEnzyme`, `iaza3DField`,
  `iazaZCField`, `iazaWCField`, `michaelisConst`, `dissocConst`, `vanSlykeConst`,
  `michaelisConst_eq_add`.
- **Nullclines, equilibria, apex, invariant sets, and critical branches**: `nullclineDisc`,
  `nullclineDisc_eq_sum_sq`, `nullclineMinus`, `nullclinePlus`, `eqPoint1`, `eqPoint2`, `apexW`,
  `bifurcationPoint`, `muParam`, `gammaParam`, `phiParam`, `maxComplex`,
  `maxComplex_eq_piecewise`, `invariantRegionLambda`, `invariantRegionLambdaStar`, `critBranch1`,
  `critBranch2`, `critSet0`.
- **Quasi-steady-state reductions and singular perturbation qualifiers**: `classicalComplexQSS`,
  `classicalZQSSA`, `classicalWQSSA`, `standardZQSSA`, `standardZQSSASol`, `standardWQSSASol`,
  `slowWZQSSA`, `totalWQSSA`, `reverseWQSSA`, `tqssaError`, `epsTotal`, `eps1`, `eps2`,
  `epsDagger`, `epsTotal_eq_mul`.

## Source correspondence

Formalized from `sm_12-preprint.tex` (`arXiv:2109.03957v2`):
- Reaction `\label{z1}` and irreversible limit `\label{z1R}`: `iazaNetwork`,
  `iazaIrreversibleNetwork`.
- Mass-action ODEs `\label{eq:ma1}`--`\label{eq:ma4}` and initial data `\label{z3}`:
  `iaza4DField`, `iazaInit4D`, `massActionDrift_iazaNetwork`.
- Reduced `(z, c, w)` ODEs `\label{z5a}`--`\label{z5c}`, `(z, c)` subsystem, `(w, c)` phase-plane
  ODEs `\label{eq:cdotMA}`--`\label{eq:wdotMA}`, and rate constants `K_M, K_S, K`:
  `totalEnzyme`, `iaza3DField`, `iazaZCField`, `iazaWCField`, `michaelisConst`, `dissocConst`,
  `vanSlykeConst`.
- Nullclines `\label{eq_h-}`--`\label{eq_h+}`, equilibria `(z_0, 0)` and `(-e_0, 0)`, apex `w_T`,
  complex bound `\lambda_Z`, and positively invariant regions `\label{eq:curves}` (`\Lambda` and
  `\Lambda^*`): `nullclineDisc`, `nullclineMinus`, `nullclinePlus`, `eqPoint1`, `eqPoint2`,
  `apexW`, `bifurcationPoint`, `muParam`, `gammaParam`, `phiParam`, `maxComplex`,
  `invariantRegionLambda`, `invariantRegionLambdaStar`.
- Transcritical critical set `\label{tcrit}` (`\mathcal{S}_0 = \mathcal{S}_1 \cup \mathcal{S}_2`):
  `critBranch1`, `critBranch2`, `critSet0`.
- Classical, Fenichel, and reverse QSS reductions (`\label{DAEC}`, `\label{zclass}`,
  `\label{wclass}`, `\label{ZsQSSA}`, `\label{eq:sQSSAz}`--`\label{eq:sQSSAw}`, `\label{pQSSA}`,
  `\label{eq:wT}`, `\label{rQSSA}`) and error/timescale parameters (`\label{eq:tQSSA}`,
  `\label{epsL}`, `\label{epss}`): `classicalComplexQSS`, `classicalZQSSA`, `classicalWQSSA`,
  `standardZQSSA`, `standardZQSSASol`, `standardWQSSASol`, `slowWZQSSA`, `totalWQSSA`,
  `reverseWQSSA`, `tqssaError`, `epsTotal`, `eps1`, `eps2`, `epsDagger`.

## Formalization notes

None in the definitions collected in this module.
-/

public section

namespace Papers.arxiv_2109_03957

open Matrix Real Set

/-! ## 1. Mass-Action Reaction Network (`\label{z1}`, `\label{eq:ma1}`--`\label{eq:ma4}`) -/

/-- Chemical species in the intermolecular autocatalytic zymogen activation (IAZA) mechanism:
zymogen `z`, intermediate complex `c`, active enzyme `e`, and peptide product `w`. -/
inductive IAZASpecies
  | z
  | c
  | e
  | w
  deriving DecidableEq

/-- Explicit finite enumeration of `IAZASpecies`. -/
instance instFintypeIAZASpecies : Fintype IAZASpecies where
  elems := {.z, .c, .e, .w}
  complete x := by cases x <;> simp

/-- Reaction complexes in the IAZA mechanism: reactant complex `ze` (`Z + E`), intermediate
complex `comp` (`C`), and autocatalytic product complex `twoEW` (`2E + W`). -/
inductive IAZAComplex
  | ze
  | comp
  | twoEW
  deriving DecidableEq

/-- Explicit finite enumeration of `IAZAComplex`. -/
instance instFintypeIAZAComplex : Fintype IAZAComplex where
  elems := {.ze, .comp, .twoEW}
  complete x := by cases x <;> simp

/-- Elementary reactions in the IAZA mechanism: forward binding `bind` (`Z + E -> C`),
reversible unbinding `unbind` (`C -> Z + E`), and catalytic conversion `cat` (`C -> 2E + W`). -/
inductive IAZAReaction
  | bind
  | unbind
  | cat
  deriving DecidableEq

/-- Explicit finite enumeration of `IAZAReaction`. -/
instance instFintypeIAZAReaction : Fintype IAZAReaction where
  elems := {.bind, .unbind, .cat}
  complete x := by cases x <;> simp

@[simp] theorem card_iazaSpecies : Fintype.card IAZASpecies = 4 := Eq.refl _
@[simp] theorem card_iazaComplex : Fintype.card IAZAComplex = 3 := Eq.refl _
@[simp] theorem card_iazaReaction : Fintype.card IAZAReaction = 3 := Eq.refl _

/-- The Feinberg--Horn--Jackson mass-action reaction network `Z + E ⇌ C -> 2E + W` with binding
rate `k₁`, unbinding rate `km₁`, and catalytic rate `k₂`. -/
def iazaNetwork (k₁ km₁ k₂ : ℝ) :
    ODE.MassActionNetwork IAZASpecies IAZAComplex IAZAReaction ℝ where
  complexMatrix := Matrix.of fun s u ↦
    match s, u with
    | .z, .ze => 1
    | .e, .ze => 1
    | .c, .comp => 1
    | .e, .twoEW => 2
    | .w, .twoEW => 1
    | _, _ => 0
  sourceComplex := fun
    | .bind => .ze
    | .unbind => .comp
    | .cat => .comp
  targetComplex := fun
    | .bind => .comp
    | .unbind => .ze
    | .cat => .twoEW
  rate := fun
    | .bind => k₁
    | .unbind => km₁
    | .cat => k₂

theorem iazaNetwork_def (k₁ km₁ k₂ : ℝ) :
    iazaNetwork k₁ km₁ k₂ =
      { complexMatrix := Matrix.of fun s u ↦
          match s, u with
          | .z, .ze => 1 | .e, .ze => 1 | .c, .comp => 1
          | .e, .twoEW => 2 | .w, .twoEW => 1 | _, _ => 0
        sourceComplex := fun | .bind => .ze | .unbind => .comp | .cat => .comp
        targetComplex := fun | .bind => .comp | .unbind => .ze | .cat => .twoEW
        rate := fun | .bind => k₁ | .unbind => km₁ | .cat => k₂ } := Eq.refl _

@[simp, grind =] theorem iazaNetwork_complexMatrix_apply (k₁ km₁ k₂ : ℝ)
    (s : IAZASpecies) (u : IAZAComplex) :
    (iazaNetwork k₁ km₁ k₂).complexMatrix s u =
      match s, u with
      | .z, .ze => 1 | .e, .ze => 1 | .c, .comp => 1
      | .e, .twoEW => 2 | .w, .twoEW => 1 | _, _ => 0 := Eq.refl _

@[simp, grind =] theorem iazaNetwork_sourceComplex_bind (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).sourceComplex .bind = .ze := Eq.refl _
@[simp, grind =] theorem iazaNetwork_sourceComplex_unbind (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).sourceComplex .unbind = .comp := Eq.refl _
@[simp, grind =] theorem iazaNetwork_sourceComplex_cat (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).sourceComplex .cat = .comp := Eq.refl _

@[simp, grind =] theorem iazaNetwork_targetComplex_bind (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).targetComplex .bind = .comp := Eq.refl _
@[simp, grind =] theorem iazaNetwork_targetComplex_unbind (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).targetComplex .unbind = .ze := Eq.refl _
@[simp, grind =] theorem iazaNetwork_targetComplex_cat (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).targetComplex .cat = .twoEW := Eq.refl _

@[simp, grind =] theorem iazaNetwork_rate_bind (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).rate .bind = k₁ := Eq.refl _
@[simp, grind =] theorem iazaNetwork_rate_unbind (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).rate .unbind = km₁ := Eq.refl _
@[simp, grind =] theorem iazaNetwork_rate_cat (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).rate .cat = k₂ := Eq.refl _

/-- The completely irreversible IAZA reaction network `Z + E -> C -> 2E + W` obtained at zero
unbinding rate `km₁ = 0`. -/
def iazaIrreversibleNetwork (k₁ k₂ : ℝ) :
    ODE.MassActionNetwork IAZASpecies IAZAComplex IAZAReaction ℝ :=
  iazaNetwork k₁ 0 k₂

theorem iazaIrreversibleNetwork_def (k₁ k₂ : ℝ) :
    iazaIrreversibleNetwork k₁ k₂ = iazaNetwork k₁ 0 k₂ := Eq.refl _

@[simp, grind =] theorem iazaIrreversibleNetwork_complexMatrix (k₁ k₂ : ℝ) :
    (iazaIrreversibleNetwork k₁ k₂).complexMatrix = (iazaNetwork k₁ 0 k₂).complexMatrix :=
  Eq.refl _

@[simp, grind =] theorem iazaIrreversibleNetwork_sourceComplex (k₁ k₂ : ℝ) :
    (iazaIrreversibleNetwork k₁ k₂).sourceComplex = (iazaNetwork k₁ 0 k₂).sourceComplex :=
  Eq.refl _

@[simp, grind =] theorem iazaIrreversibleNetwork_targetComplex (k₁ k₂ : ℝ) :
    (iazaIrreversibleNetwork k₁ k₂).targetComplex = (iazaNetwork k₁ 0 k₂).targetComplex :=
  Eq.refl _

@[simp, grind =] theorem iazaIrreversibleNetwork_rate (k₁ k₂ : ℝ) :
    (iazaIrreversibleNetwork k₁ k₂).rate = (iazaNetwork k₁ 0 k₂).rate :=
  Eq.refl _

/-- Experimental four-species initial concentration profile `(z(0), c(0), e(0), w(0)) =
(z₀, 0, e₀, 0)`. -/
def iazaInit4D (z₀ e₀ : ℝ) : IAZASpecies → ℝ
  | .z => z₀
  | .c => 0
  | .e => e₀
  | .w => 0

theorem iazaInit4D_def (z₀ e₀ : ℝ) :
    iazaInit4D z₀ e₀ = fun | .z => z₀ | .c => 0 | .e => e₀ | .w => 0 := Eq.refl _

@[simp, grind =] theorem iazaInit4D_z (z₀ e₀ : ℝ) : iazaInit4D z₀ e₀ .z = z₀ := Eq.refl _
@[simp, grind =] theorem iazaInit4D_c (z₀ e₀ : ℝ) : iazaInit4D z₀ e₀ .c = 0 := Eq.refl _
@[simp, grind =] theorem iazaInit4D_e (z₀ e₀ : ℝ) : iazaInit4D z₀ e₀ .e = e₀ := Eq.refl _
@[simp, grind =] theorem iazaInit4D_w (z₀ e₀ : ℝ) : iazaInit4D z₀ e₀ .w = 0 := Eq.refl _

/-- Explicit four-species mass-action ODE vector field for the IAZA reaction mechanism. -/
def iaza4DField (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) : IAZASpecies → ℝ
  | .z => -k₁ * x .e * x .z + km₁ * x .c
  | .c => k₁ * x .e * x .z - (km₁ + k₂) * x .c
  | .e => -k₁ * x .e * x .z + (km₁ + 2 * k₂) * x .c
  | .w => k₂ * x .c

theorem iaza4DField_def (k₁ km₁ k₂ : ℝ) :
    iaza4DField k₁ km₁ k₂ = fun x s ↦
      match s with
      | .z => -k₁ * x .e * x .z + km₁ * x .c
      | .c => k₁ * x .e * x .z - (km₁ + k₂) * x .c
      | .e => -k₁ * x .e * x .z + (km₁ + 2 * k₂) * x .c
      | .w => k₂ * x .c := Eq.refl _

@[simp, grind =] theorem iaza4DField_z (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    iaza4DField k₁ km₁ k₂ x .z = -k₁ * x .e * x .z + km₁ * x .c := Eq.refl _

@[simp, grind =] theorem iaza4DField_c (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    iaza4DField k₁ km₁ k₂ x .c = k₁ * x .e * x .z - (km₁ + k₂) * x .c := Eq.refl _

@[simp, grind =] theorem iaza4DField_e (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    iaza4DField k₁ km₁ k₂ x .e = -k₁ * x .e * x .z + (km₁ + 2 * k₂) * x .c := Eq.refl _

@[simp, grind =] theorem iaza4DField_w (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    iaza4DField k₁ km₁ k₂ x .w = k₂ * x .c := Eq.refl _

private lemma iazaNetwork_complexMonomial_ze (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    (iazaNetwork k₁ km₁ k₂).complexMonomial x .ze = x .z * x .e := by
  rw [ODE.MassActionNetwork.complexMonomial_def]
  change ∏ s ∈ ({IAZASpecies.z, .c, .e, .w} : Finset IAZASpecies),
    x s ^ (iazaNetwork k₁ km₁ k₂).complexMatrix s .ze = x .z * x .e
  simp

private lemma iazaNetwork_complexMonomial_comp (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    (iazaNetwork k₁ km₁ k₂).complexMonomial x .comp = x .c := by
  rw [ODE.MassActionNetwork.complexMonomial_def]
  change ∏ s ∈ ({IAZASpecies.z, .c, .e, .w} : Finset IAZASpecies),
    x s ^ (iazaNetwork k₁ km₁ k₂).complexMatrix s .comp = x .c
  simp

/-- The Feinberg--Horn--Jackson mass-action drift of `iazaNetwork` coincides identically with
`iaza4DField`. -/
@[simp, grind =] theorem massActionDrift_iazaNetwork (k₁ km₁ k₂ : ℝ) (x : IAZASpecies → ℝ) :
    (iazaNetwork k₁ km₁ k₂).massActionDrift x = iaza4DField k₁ km₁ k₂ x := by
  ext s
  rw [ODE.MassActionNetwork.massActionDrift_apply]
  change ∑ j ∈ ({IAZAReaction.bind, .unbind, .cat} : Finset IAZAReaction),
    (iazaNetwork k₁ km₁ k₂).stoichiometricMatrixRing ℝ s j *
      (iazaNetwork k₁ km₁ k₂).massActionFlux x j = iaza4DField k₁ km₁ k₂ x s
  cases s <;>
    simp [ODE.MassActionNetwork.massActionFlux_def, iazaNetwork_complexMonomial_ze,
      iazaNetwork_complexMonomial_comp] <;>
    ring

/-- The mass-action drift of `iazaIrreversibleNetwork` equals `iaza4DField` at `km₁ = 0`. -/
@[simp, grind =] theorem massActionDrift_iazaIrreversibleNetwork (k₁ k₂ : ℝ)
    (x : IAZASpecies → ℝ) :
    (iazaIrreversibleNetwork k₁ k₂).massActionDrift x = iaza4DField k₁ 0 k₂ x := by
  rw [iazaIrreversibleNetwork_def, massActionDrift_iazaNetwork]

/-! ## 2. Conservation Quantities, Reduced ODE Fields, and Rate Constants -/

/-- Total conserved zymogen-plus-enzyme concentration `E_T = z₀ + e₀`. -/
def totalEnzyme (z₀ e₀ : ℝ) : ℝ := z₀ + e₀

@[grind =] theorem totalEnzyme_def (z₀ e₀ : ℝ) : totalEnzyme z₀ e₀ = z₀ + e₀ := Eq.refl _

theorem totalEnzyme_nonneg {z₀ e₀ : ℝ} (hz : 0 ≤ z₀) (he : 0 ≤ e₀) : 0 ≤ totalEnzyme z₀ e₀ :=
  add_nonneg hz he

theorem totalEnzyme_pos_of_pos_left {z₀ e₀ : ℝ} (hz : 0 < z₀) (he : 0 ≤ e₀) :
    0 < totalEnzyme z₀ e₀ :=
  add_pos_of_pos_of_nonneg hz he

theorem totalEnzyme_pos_of_pos_right {z₀ e₀ : ℝ} (hz : 0 ≤ z₀) (he : 0 < e₀) :
    0 < totalEnzyme z₀ e₀ :=
  add_pos_of_nonneg_of_pos hz he

/-- Three-dimensional reduced IAZA vector field in `(z, c, w)` coordinates obtained by
substituting `e = E_T - z - 2c`. -/
def iaza3DField (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2.1,
   k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2.1,
   k₂ * p.2.1)

theorem iaza3DField_def (k₁ km₁ k₂ E_T : ℝ) :
    iaza3DField k₁ km₁ k₂ E_T = fun p ↦
      (-k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2.1,
       k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2.1,
       k₂ * p.2.1) := Eq.refl _

@[grind =] theorem iaza3DField_apply (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    iaza3DField k₁ km₁ k₂ E_T p =
      (-k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2.1,
       k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2.1,
       k₂ * p.2.1) := Eq.refl _

@[simp, grind =] theorem iaza3DField_fst (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    (iaza3DField k₁ km₁ k₂ E_T p).1 =
      -k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2.1 := Eq.refl _

@[simp, grind =] theorem iaza3DField_snd_fst (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    (iaza3DField k₁ km₁ k₂ E_T p).2.1 =
      k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2.1 := Eq.refl _

@[simp, grind =] theorem iaza3DField_snd_snd (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    (iaza3DField k₁ km₁ k₂ E_T p).2.2 = k₂ * p.2.1 := Eq.refl _

/-- Autonomous planar IAZA vector field in `(z, c)` coordinates (`p.1 = z`, `p.2 = c`). -/
def iazaZCField (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2,
   k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2)

theorem iazaZCField_def (k₁ km₁ k₂ E_T : ℝ) :
    iazaZCField k₁ km₁ k₂ E_T = fun p ↦
      (-k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2,
       k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2) := Eq.refl _

@[grind =] theorem iazaZCField_apply (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ) :
    iazaZCField k₁ km₁ k₂ E_T p =
      (-k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2,
       k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2) := Eq.refl _

@[simp, grind =] theorem iazaZCField_fst (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ) :
    (iazaZCField k₁ km₁ k₂ E_T p).1 =
      -k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2 := Eq.refl _

@[simp, grind =] theorem iazaZCField_snd (k₁ km₁ k₂ E_T : ℝ) (p : ℝ × ℝ) :
    (iazaZCField k₁ km₁ k₂ E_T p).2 =
      k₁ * (E_T - p.1) * p.1 - (km₁ + k₂ + 2 * k₁ * p.1) * p.2 := Eq.refl _

/-- Autonomous planar IAZA vector field in `(w, c)` phase-plane coordinates (`p.1 = w`,
`p.2 = c`). -/
def iazaWCField (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (k₂ * p.2, k₁ * (e₀ + p.1 - p.2) * (z₀ - p.2 - p.1) - (km₁ + k₂) * p.2)

theorem iazaWCField_def (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    iazaWCField k₁ km₁ k₂ z₀ e₀ = fun p ↦
      (k₂ * p.2, k₁ * (e₀ + p.1 - p.2) * (z₀ - p.2 - p.1) - (km₁ + k₂) * p.2) := Eq.refl _

@[grind =] theorem iazaWCField_apply (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    iazaWCField k₁ km₁ k₂ z₀ e₀ p =
      (k₂ * p.2, k₁ * (e₀ + p.1 - p.2) * (z₀ - p.2 - p.1) - (km₁ + k₂) * p.2) := Eq.refl _

@[simp, grind =] theorem iazaWCField_fst (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    (iazaWCField k₁ km₁ k₂ z₀ e₀ p).1 = k₂ * p.2 := Eq.refl _

@[simp, grind =] theorem iazaWCField_snd (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    (iazaWCField k₁ km₁ k₂ z₀ e₀ p).2 =
      k₁ * (e₀ + p.1 - p.2) * (z₀ - p.2 - p.1) - (km₁ + k₂) * p.2 := Eq.refl _

/-- Michaelis constant `K_M = (km₁ + k₂) / k₁`. -/
noncomputable def michaelisConst (k₁ km₁ k₂ : ℝ) : ℝ := (km₁ + k₂) / k₁

@[grind =] theorem michaelisConst_def (k₁ km₁ k₂ : ℝ) :
    michaelisConst k₁ km₁ k₂ = (km₁ + k₂) / k₁ := Eq.refl _

/-- Dissociation constant `K_S = km₁ / k₁`. -/
noncomputable def dissocConst (k₁ km₁ : ℝ) : ℝ := km₁ / k₁

@[grind =] theorem dissocConst_def (k₁ km₁ : ℝ) : dissocConst k₁ km₁ = km₁ / k₁ := Eq.refl _

/-- Van Slyke--Cullen catalytic constant `K = k₂ / k₁`. -/
noncomputable def vanSlykeConst (k₁ k₂ : ℝ) : ℝ := k₂ / k₁

@[grind =] theorem vanSlykeConst_def (k₁ k₂ : ℝ) : vanSlykeConst k₁ k₂ = k₂ / k₁ := Eq.refl _

/-- Additive decomposition `K_M = K_S + K`. -/
theorem michaelisConst_eq_add (k₁ km₁ k₂ : ℝ) :
    michaelisConst k₁ km₁ k₂ = dissocConst k₁ km₁ + vanSlykeConst k₁ k₂ :=
  add_div km₁ k₂ k₁

theorem michaelisConst_nonneg {k₁ km₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) :
    0 ≤ michaelisConst k₁ km₁ k₂ :=
  div_nonneg (add_nonneg hkm₁ hk₂) hk₁

theorem michaelisConst_pos {k₁ km₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hsum : 0 < km₁ + k₂) :
    0 < michaelisConst k₁ km₁ k₂ :=
  div_pos hsum hk₁

theorem dissocConst_nonneg {k₁ km₁ : ℝ} (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) :
    0 ≤ dissocConst k₁ km₁ :=
  div_nonneg hkm₁ hk₁

theorem vanSlykeConst_nonneg {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    0 ≤ vanSlykeConst k₁ k₂ :=
  div_nonneg hk₂ hk₁

theorem vanSlykeConst_pos {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < vanSlykeConst k₁ k₂ :=
  div_pos hk₂ hk₁

/-! ## 3. Nullclines, Equilibria, Apex, Invariant Regions, and Critical Branches -/

/-- Quadratic discriminant `(K_M + E_T)^2 - 4(z₀ - w)(e₀ + w)` governing the `c`-nullclines in
`(w, c)` coordinates. -/
noncomputable def nullclineDisc (K_M z₀ e₀ w : ℝ) : ℝ :=
  (K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * (z₀ - w) * (e₀ + w)

theorem nullclineDisc_def (K_M z₀ e₀ : ℝ) :
    nullclineDisc K_M z₀ e₀ =
      fun w ↦ (K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * (z₀ - w) * (e₀ + w) := Eq.refl _

@[grind =] theorem nullclineDisc_apply (K_M z₀ e₀ w : ℝ) :
    nullclineDisc K_M z₀ e₀ w = (K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * (z₀ - w) * (e₀ + w) :=
  Eq.refl _

/-- Exact sum-of-squares completion of `nullclineDisc`, showing uniform nonnegativity across all
`w : ℝ` whenever `0 ≤ K_M` and `0 ≤ E_T`. -/
theorem nullclineDisc_eq_sum_sq (K_M z₀ e₀ w : ℝ) :
    nullclineDisc K_M z₀ e₀ w =
      K_M * (K_M + 2 * totalEnzyme z₀ e₀) + (z₀ - e₀ - 2 * w) ^ 2 := by
  rw [nullclineDisc_apply, totalEnzyme_def]
  ring

theorem nullclineDisc_nonneg {K_M z₀ e₀ : ℝ} (hKM : 0 ≤ K_M) (hET : 0 ≤ totalEnzyme z₀ e₀)
    (w : ℝ) : 0 ≤ nullclineDisc K_M z₀ e₀ w := by
  rw [nullclineDisc_eq_sum_sq]
  positivity

theorem nullclineDisc_pos {K_M z₀ e₀ : ℝ} (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀)
    (w : ℝ) : 0 < nullclineDisc K_M z₀ e₀ w := by
  rw [nullclineDisc_eq_sum_sq]
  have h1 : 0 < K_M * (K_M + 2 * totalEnzyme z₀ e₀) := mul_pos hKM (by linarith)
  linarith [sq_nonneg (z₀ - e₀ - 2 * w)]

/-- Lower `c`-nullcline branch `h^-(w) = ((K_M + E_T) - √Δ(w)) / 2`. -/
noncomputable def nullclineMinus (K_M z₀ e₀ w : ℝ) : ℝ :=
  ((K_M + totalEnzyme z₀ e₀) - Real.sqrt (nullclineDisc K_M z₀ e₀ w)) / 2

theorem nullclineMinus_def (K_M z₀ e₀ : ℝ) :
    nullclineMinus K_M z₀ e₀ =
      fun w ↦ ((K_M + totalEnzyme z₀ e₀) - Real.sqrt (nullclineDisc K_M z₀ e₀ w)) / 2 :=
  Eq.refl _

@[grind =] theorem nullclineMinus_apply (K_M z₀ e₀ w : ℝ) :
    nullclineMinus K_M z₀ e₀ w =
      ((K_M + totalEnzyme z₀ e₀) - Real.sqrt (nullclineDisc K_M z₀ e₀ w)) / 2 := Eq.refl _

/-- Upper `c`-nullcline branch `h^+(w) = ((K_M + E_T) + √Δ(w)) / 2`. -/
noncomputable def nullclinePlus (K_M z₀ e₀ w : ℝ) : ℝ :=
  ((K_M + totalEnzyme z₀ e₀) + Real.sqrt (nullclineDisc K_M z₀ e₀ w)) / 2

theorem nullclinePlus_def (K_M z₀ e₀ : ℝ) :
    nullclinePlus K_M z₀ e₀ =
      fun w ↦ ((K_M + totalEnzyme z₀ e₀) + Real.sqrt (nullclineDisc K_M z₀ e₀ w)) / 2 :=
  Eq.refl _

@[grind =] theorem nullclinePlus_apply (K_M z₀ e₀ w : ℝ) :
    nullclinePlus K_M z₀ e₀ w =
      ((K_M + totalEnzyme z₀ e₀) + Real.sqrt (nullclineDisc K_M z₀ e₀ w)) / 2 := Eq.refl _

/-- Vieta sum identity `h^-(w) + h^+(w) = K_M + E_T`. -/
theorem nullclineMinus_add_nullclinePlus (K_M z₀ e₀ w : ℝ) :
    nullclineMinus K_M z₀ e₀ w + nullclinePlus K_M z₀ e₀ w = K_M + totalEnzyme z₀ e₀ := by
  rw [nullclineMinus_apply, nullclinePlus_apply]
  ring

/-- Difference identity `h^+(w) - h^-(w) = √Δ(w)`. -/
theorem nullclinePlus_sub_nullclineMinus (K_M z₀ e₀ w : ℝ) :
    nullclinePlus K_M z₀ e₀ w - nullclineMinus K_M z₀ e₀ w =
      Real.sqrt (nullclineDisc K_M z₀ e₀ w) := by
  rw [nullclineMinus_apply, nullclinePlus_apply]
  ring

/-- Vieta product identity `h^-(w) h^+(w) = (z₀ - w)(e₀ + w)` whenever `0 ≤ Δ(w)`. -/
theorem nullclineMinus_mul_nullclinePlus {K_M z₀ e₀ w : ℝ}
    (hdisc : 0 ≤ nullclineDisc K_M z₀ e₀ w) :
    nullclineMinus K_M z₀ e₀ w * nullclinePlus K_M z₀ e₀ w = (z₀ - w) * (e₀ + w) := by
  rw [nullclineMinus_apply, nullclinePlus_apply]
  have hsq : Real.sqrt (nullclineDisc K_M z₀ e₀ w) ^ 2 =
      (K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * (z₀ - w) * (e₀ + w) := by
    rw [Real.sq_sqrt hdisc, nullclineDisc_apply]
  linear_combination -(1 / 4 : ℝ) * hsq

/-- Attracting physical equilibrium point `x^{(1)} = (z₀, 0)` in `(w, c)` coordinates. -/
def eqPoint1 (z₀ : ℝ) : ℝ × ℝ := (z₀, 0)

theorem eqPoint1_def (z₀ : ℝ) : eqPoint1 z₀ = (z₀, 0) := Eq.refl _

@[simp, grind =] theorem eqPoint1_fst (z₀ : ℝ) : (eqPoint1 z₀).1 = z₀ := Eq.refl _
@[simp, grind =] theorem eqPoint1_snd (z₀ : ℝ) : (eqPoint1 z₀).2 = 0 := Eq.refl _

/-- Nonphysical saddle equilibrium point `x^{(2)} = (-e₀, 0)` in `(w, c)` coordinates. -/
def eqPoint2 (e₀ : ℝ) : ℝ × ℝ := (-e₀, 0)

theorem eqPoint2_def (e₀ : ℝ) : eqPoint2 e₀ = (-e₀, 0) := Eq.refl _

@[simp, grind =] theorem eqPoint2_fst (e₀ : ℝ) : (eqPoint2 e₀).1 = -e₀ := Eq.refl _
@[simp, grind =] theorem eqPoint2_snd (e₀ : ℝ) : (eqPoint2 e₀).2 = 0 := Eq.refl _

/-- Apex coordinate `w_T = (z₀ - e₀) / 2` where `h^-(w)` attains its global maximum. -/
noncomputable def apexW (z₀ e₀ : ℝ) : ℝ := (z₀ - e₀) / 2

@[grind =] theorem apexW_def (z₀ e₀ : ℝ) : apexW z₀ e₀ = (z₀ - e₀) / 2 := Eq.refl _

/-- Transcritical bifurcation point `(w_T, c_T) = ((z₀ - e₀) / 2, E_T / 2)` where the singular
critical branches intersect. -/
noncomputable def bifurcationPoint (z₀ e₀ : ℝ) : ℝ × ℝ := (apexW z₀ e₀, totalEnzyme z₀ e₀ / 2)

theorem bifurcationPoint_def (z₀ e₀ : ℝ) :
    bifurcationPoint z₀ e₀ = (apexW z₀ e₀, totalEnzyme z₀ e₀ / 2) := Eq.refl _

@[simp, grind =] theorem bifurcationPoint_fst (z₀ e₀ : ℝ) :
    (bifurcationPoint z₀ e₀).1 = apexW z₀ e₀ := Eq.refl _

@[simp, grind =] theorem bifurcationPoint_snd (z₀ e₀ : ℝ) :
    (bifurcationPoint z₀ e₀).2 = totalEnzyme z₀ e₀ / 2 := Eq.refl _

/-- Auxiliary radical parameter `μ = √((K_M + E_T)^2 - 4 e₀ z₀)`. -/
noncomputable def muParam (K_M z₀ e₀ : ℝ) : ℝ :=
  Real.sqrt ((K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * e₀ * z₀)

@[grind =] theorem muParam_def (K_M z₀ e₀ : ℝ) :
    muParam K_M z₀ e₀ = Real.sqrt ((K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * e₀ * z₀) := Eq.refl _

/-- Auxiliary radical parameter `γ = √(K_M (K_M + 2 E_T))`. -/
noncomputable def gammaParam (K_M z₀ e₀ : ℝ) : ℝ :=
  Real.sqrt (K_M * (K_M + 2 * totalEnzyme z₀ e₀))

@[grind =] theorem gammaParam_def (K_M z₀ e₀ : ℝ) :
    gammaParam K_M z₀ e₀ = Real.sqrt (K_M * (K_M + 2 * totalEnzyme z₀ e₀)) := Eq.refl _

theorem muParam_eq_sqrt_nullclineDisc_zero (K_M z₀ e₀ : ℝ) :
    muParam K_M z₀ e₀ = Real.sqrt (nullclineDisc K_M z₀ e₀ 0) := by
  rw [muParam_def, nullclineDisc_apply]
  congr 1
  ring

theorem gammaParam_eq_sqrt_nullclineDisc_apexW (K_M z₀ e₀ : ℝ) :
    gammaParam K_M z₀ e₀ = Real.sqrt (nullclineDisc K_M z₀ e₀ (apexW z₀ e₀)) := by
  rw [gammaParam_def, nullclineDisc_eq_sum_sq, apexW_def]
  congr 1
  ring

theorem muParam_self (K_M z₀ : ℝ) : muParam K_M z₀ z₀ = gammaParam K_M z₀ z₀ := by
  rw [muParam_def, gammaParam_def, totalEnzyme_def]
  congr 1
  ring

/-- Spectral-gap parameter `φ`, equal to `γ` when `e₀ ≤ z₀` and `μ` when `z₀ < e₀`. -/
noncomputable def phiParam (K_M z₀ e₀ : ℝ) : ℝ :=
  if e₀ ≤ z₀ then gammaParam K_M z₀ e₀ else muParam K_M z₀ e₀

@[grind =] theorem phiParam_def (K_M z₀ e₀ : ℝ) :
    phiParam K_M z₀ e₀ = if e₀ ≤ z₀ then gammaParam K_M z₀ e₀ else muParam K_M z₀ e₀ := Eq.refl _

theorem phiParam_of_le {K_M z₀ e₀ : ℝ} (h : e₀ ≤ z₀) :
    phiParam K_M z₀ e₀ = gammaParam K_M z₀ e₀ := by
  rw [phiParam_def]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

theorem phiParam_of_lt {K_M z₀ e₀ : ℝ} (h : z₀ < e₀) :
    phiParam K_M z₀ e₀ = muParam K_M z₀ e₀ := by
  rw [phiParam_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_le.mpr h h')

/-- Maximum complex concentration bound `λ_Z` on `[0, z₀]`, equal to `h^-(w_T)` for `e₀ ≤ z₀`
and `h^-(0)` for `z₀ < e₀`. -/
noncomputable def maxComplex (K_M z₀ e₀ : ℝ) : ℝ :=
  if e₀ ≤ z₀ then nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) else nullclineMinus K_M z₀ e₀ 0

@[grind =] theorem maxComplex_def (K_M z₀ e₀ : ℝ) :
    maxComplex K_M z₀ e₀ =
      if e₀ ≤ z₀ then nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) else nullclineMinus K_M z₀ e₀ 0 :=
  Eq.refl _

theorem maxComplex_of_le {K_M z₀ e₀ : ℝ} (h : e₀ ≤ z₀) :
    maxComplex K_M z₀ e₀ = nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) := by
  rw [maxComplex_def]
  exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' h)

theorem maxComplex_of_lt {K_M z₀ e₀ : ℝ} (h : z₀ < e₀) :
    maxComplex K_M z₀ e₀ = nullclineMinus K_M z₀ e₀ 0 := by
  rw [maxComplex_def]
  exact ite_eq_right_iff.mpr fun h' ↦ False.elim (not_le.mpr h h')

theorem nullclineMinus_apexW (K_M z₀ e₀ : ℝ) :
    nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) =
      (K_M + totalEnzyme z₀ e₀ - gammaParam K_M z₀ e₀) / 2 := by
  rw [nullclineMinus_apply, ← gammaParam_eq_sqrt_nullclineDisc_apexW]

theorem nullclineMinus_zero (K_M z₀ e₀ : ℝ) :
    nullclineMinus K_M z₀ e₀ 0 = (K_M + totalEnzyme z₀ e₀ - muParam K_M z₀ e₀) / 2 := by
  rw [nullclineMinus_apply, ← muParam_eq_sqrt_nullclineDisc_zero]

theorem nullclinePlus_apexW (K_M z₀ e₀ : ℝ) :
    nullclinePlus K_M z₀ e₀ (apexW z₀ e₀) =
      (K_M + totalEnzyme z₀ e₀ + gammaParam K_M z₀ e₀) / 2 := by
  rw [nullclinePlus_apply, ← gammaParam_eq_sqrt_nullclineDisc_apexW]

theorem nullclinePlus_zero (K_M z₀ e₀ : ℝ) :
    nullclinePlus K_M z₀ e₀ 0 = (K_M + totalEnzyme z₀ e₀ + muParam K_M z₀ e₀) / 2 := by
  rw [nullclinePlus_apply, ← muParam_eq_sqrt_nullclineDisc_zero]

/-- Unified radical formula `λ_Z = (K_M + E_T - φ) / 2`. -/
theorem maxComplex_eq_sub_phiParam (K_M z₀ e₀ : ℝ) :
    maxComplex K_M z₀ e₀ = (K_M + totalEnzyme z₀ e₀ - phiParam K_M z₀ e₀) / 2 := by
  rw [maxComplex_def, phiParam_def]
  split_ifs <;> [exact nullclineMinus_apexW K_M z₀ e₀; exact nullclineMinus_zero K_M z₀ e₀]

/-- Piecewise radical representation of `λ_Z` with strict inequality `e₀ < z₀` vs `z₀ ≤ e₀`,
matching the two-branch convention via continuity `μ = γ` at `e₀ = z₀`. -/
theorem maxComplex_eq_piecewise (K_M z₀ e₀ : ℝ) :
    maxComplex K_M z₀ e₀ =
      if e₀ < z₀ then (K_M + totalEnzyme z₀ e₀ - gammaParam K_M z₀ e₀) / 2
      else (K_M + totalEnzyme z₀ e₀ - muParam K_M z₀ e₀) / 2 := by
  rw [maxComplex_eq_sub_phiParam, phiParam_def]
  split_ifs with h1 h2 h2
  · rfl
  · have heq : e₀ = z₀ := le_antisymm h1 (not_lt.mp h2)
    rw [heq, muParam_self]
  · exfalso; linarith
  · rfl

/-- Stoichiometric positively invariant polygon `Λ ⊆ ℝ²` in `(w, c)` coordinates defined by
`w ≥ 0`, `c ≥ 0`, `c ≤ E_T / 2`, `c ≤ e₀ + w`, and `c ≤ z₀ - w`. -/
def invariantRegionLambda (z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ totalEnzyme z₀ e₀ / 2 ∧ p.2 ≤ e₀ + p.1 ∧ p.2 ≤ z₀ - p.1}

theorem invariantRegionLambda_def (z₀ e₀ : ℝ) :
    invariantRegionLambda z₀ e₀ =
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ totalEnzyme z₀ e₀ / 2 ∧ p.2 ≤ e₀ + p.1 ∧ p.2 ≤ z₀ - p.1} :=
  Eq.refl _

@[simp, grind =] theorem mem_invariantRegionLambda_iff {z₀ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantRegionLambda z₀ e₀ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ totalEnzyme z₀ e₀ / 2 ∧ p.2 ≤ e₀ + p.1 ∧ p.2 ≤ z₀ - p.1 :=
  Iff.rfl

/-- Refined positively invariant trapping region `Λ* = Λ ∩ {(w, c) | c ≤ λ_Z}` in `(w, c)`
coordinates. -/
def invariantRegionLambdaStar (K_M z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  invariantRegionLambda z₀ e₀ ∩ {p | p.2 ≤ maxComplex K_M z₀ e₀}

theorem invariantRegionLambdaStar_def (K_M z₀ e₀ : ℝ) :
    invariantRegionLambdaStar K_M z₀ e₀ =
      invariantRegionLambda z₀ e₀ ∩ {p | p.2 ≤ maxComplex K_M z₀ e₀} := Eq.refl _

@[simp, grind =] theorem mem_invariantRegionLambdaStar_iff {K_M z₀ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantRegionLambdaStar K_M z₀ e₀ ↔
      p ∈ invariantRegionLambda z₀ e₀ ∧ p.2 ≤ maxComplex K_M z₀ e₀ :=
  Iff.rfl

theorem invariantRegionLambdaStar_subset_lambda (K_M z₀ e₀ : ℝ) :
    invariantRegionLambdaStar K_M z₀ e₀ ⊆ invariantRegionLambda z₀ e₀ :=
  inter_subset_left

/-- First singular critical branch `S₁ = {(w, c) ∈ ℝ≥0² | c = z₀ - w}` in `(w, c)` coordinates. -/
def critBranch1 (z₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = z₀ - p.1}

theorem critBranch1_def (z₀ : ℝ) :
    critBranch1 z₀ = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = z₀ - p.1} := Eq.refl _

@[simp, grind =] theorem mem_critBranch1_iff {z₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ critBranch1 z₀ ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = z₀ - p.1 :=
  Iff.rfl

/-- Second singular critical branch `S₂ = {(w, c) ∈ ℝ≥0² | c = e₀ + w}` in `(w, c)`
coordinates. -/
def critBranch2 (e₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = e₀ + p.1}

theorem critBranch2_def (e₀ : ℝ) :
    critBranch2 e₀ = {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = e₀ + p.1} := Eq.refl _

@[simp, grind =] theorem mem_critBranch2_iff {e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ critBranch2 e₀ ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = e₀ + p.1 :=
  Iff.rfl

/-- Full singular critical set `S₀ = S₁ ∪ S₂` at `km₁ = k₂ = 0` in `(w, c)` coordinates. -/
def critSet0 (z₀ e₀ : ℝ) : Set (ℝ × ℝ) :=
  critBranch1 z₀ ∪ critBranch2 e₀

theorem critSet0_def (z₀ e₀ : ℝ) :
    critSet0 z₀ e₀ = critBranch1 z₀ ∪ critBranch2 e₀ := Eq.refl _

@[simp, grind =] theorem mem_critSet0_iff {z₀ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ critSet0 z₀ e₀ ↔ p ∈ critBranch1 z₀ ∨ p ∈ critBranch2 e₀ :=
  Iff.rfl

/-! ## 4. QSS Reduction Functions and Dimensionless Perturbation Parameters -/

/-- Classical quasi-steady-state complex expression `c = (E_T - z) z / (K_M + 2z)` obtained by
setting the `(z, c)` complex rate to zero. -/
noncomputable def classicalComplexQSS (K_M E_T z : ℝ) : ℝ :=
  (E_T - z) * z / (K_M + 2 * z)

theorem classicalComplexQSS_def (K_M E_T : ℝ) :
    classicalComplexQSS K_M E_T = fun z ↦ (E_T - z) * z / (K_M + 2 * z) := Eq.refl _

@[grind =] theorem classicalComplexQSS_apply (K_M E_T z : ℝ) :
    classicalComplexQSS K_M E_T z = (E_T - z) * z / (K_M + 2 * z) := Eq.refl _

/-- Classical zymogen QSS scalar ODE right-hand side `-(k₂ / (K_M + 2z)) (E_T - z) z`. -/
noncomputable def classicalZQSSA (k₂ K_M E_T z : ℝ) : ℝ :=
  -(k₂ / (K_M + 2 * z)) * (E_T - z) * z

theorem classicalZQSSA_def (k₂ K_M E_T : ℝ) :
    classicalZQSSA k₂ K_M E_T = fun z ↦ -(k₂ / (K_M + 2 * z)) * (E_T - z) * z := Eq.refl _

@[grind =] theorem classicalZQSSA_apply (k₂ K_M E_T z : ℝ) :
    classicalZQSSA k₂ K_M E_T z = -(k₂ / (K_M + 2 * z)) * (E_T - z) * z := Eq.refl _

/-- Classical peptide (tQSSA) scalar ODE right-hand side `k₂ h^-(w; K_M)`. -/
noncomputable def classicalWQSSA (k₂ K_M z₀ e₀ w : ℝ) : ℝ :=
  k₂ * nullclineMinus K_M z₀ e₀ w

theorem classicalWQSSA_def (k₂ K_M z₀ e₀ : ℝ) :
    classicalWQSSA k₂ K_M z₀ e₀ = fun w ↦ k₂ * nullclineMinus K_M z₀ e₀ w := Eq.refl _

@[grind =] theorem classicalWQSSA_apply (k₂ K_M z₀ e₀ w : ℝ) :
    classicalWQSSA k₂ K_M z₀ e₀ w = k₂ * nullclineMinus K_M z₀ e₀ w := Eq.refl _

/-- Standard QSS approximation (sQSSA) scalar ODE right-hand side `-(k₂ / K_M) (E_T - z) z` for
small `k₁`. -/
noncomputable def standardZQSSA (k₂ K_M E_T z : ℝ) : ℝ :=
  -(k₂ / K_M) * (E_T - z) * z

theorem standardZQSSA_def (k₂ K_M E_T : ℝ) :
    standardZQSSA k₂ K_M E_T = fun z ↦ -(k₂ / K_M) * (E_T - z) * z := Eq.refl _

@[grind =] theorem standardZQSSA_apply (k₂ K_M E_T z : ℝ) :
    standardZQSSA k₂ K_M E_T z = -(k₂ / K_M) * (E_T - z) * z := Eq.refl _

/-- Closed-form logistic zymogen trajectory `z₀ E_T / (e₀ exp(k₂ E_T t / K_M) + z₀)` of the
standard QSSA with initial condition `z(0) = z₀`. -/
noncomputable def standardZQSSASol (k₂ K_M z₀ e₀ t : ℝ) : ℝ :=
  z₀ * totalEnzyme z₀ e₀ / (e₀ * Real.exp (k₂ * totalEnzyme z₀ e₀ * t / K_M) + z₀)

theorem standardZQSSASol_def (k₂ K_M z₀ e₀ : ℝ) :
    standardZQSSASol k₂ K_M z₀ e₀ =
      fun t ↦ z₀ * totalEnzyme z₀ e₀ /
        (e₀ * Real.exp (k₂ * totalEnzyme z₀ e₀ * t / K_M) + z₀) := Eq.refl _

@[grind =] theorem standardZQSSASol_apply (k₂ K_M z₀ e₀ t : ℝ) :
    standardZQSSASol k₂ K_M z₀ e₀ t =
      z₀ * totalEnzyme z₀ e₀ /
        (e₀ * Real.exp (k₂ * totalEnzyme z₀ e₀ * t / K_M) + z₀) := Eq.refl _

/-- Closed-form peptide trajectory `w(t) = z₀ - z(t)` associated with `standardZQSSASol`. -/
noncomputable def standardWQSSASol (k₂ K_M z₀ e₀ t : ℝ) : ℝ :=
  z₀ - standardZQSSASol k₂ K_M z₀ e₀ t

theorem standardWQSSASol_def (k₂ K_M z₀ e₀ : ℝ) :
    standardWQSSASol k₂ K_M z₀ e₀ = fun t ↦ z₀ - standardZQSSASol k₂ K_M z₀ e₀ t := Eq.refl _

@[grind =] theorem standardWQSSASol_apply (k₂ K_M z₀ e₀ t : ℝ) :
    standardWQSSASol k₂ K_M z₀ e₀ t = z₀ - standardZQSSASol k₂ K_M z₀ e₀ t := Eq.refl _

/-- Fenichel reduced zymogen ODE right-hand side for small `k₂` (slow `w`),
`-k₂ z (E_T - z) (K_S + 2z) / (K_S^2 + (E_T + 2z) K_S + 2 z^2)`. -/
noncomputable def slowWZQSSA (k₂ K_S E_T z : ℝ) : ℝ :=
  -(k₂ * z * (E_T - z) * (K_S + 2 * z)) / (K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2)

theorem slowWZQSSA_def (k₂ K_S E_T : ℝ) :
    slowWZQSSA k₂ K_S E_T = fun z ↦
      -(k₂ * z * (E_T - z) * (K_S + 2 * z)) /
        (K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2) := Eq.refl _

@[grind =] theorem slowWZQSSA_apply (k₂ K_S E_T z : ℝ) :
    slowWZQSSA k₂ K_S E_T z =
      -(k₂ * z * (E_T - z) * (K_S + 2 * z)) /
        (K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2) := Eq.refl _

/-- Total QSSA peptide ODE right-hand side `k₂ h^-(w; K_S)` obtained in the small-`k₂` standard
fast/slow limit. -/
noncomputable def totalWQSSA (k₂ K_S z₀ e₀ w : ℝ) : ℝ :=
  k₂ * nullclineMinus K_S z₀ e₀ w

theorem totalWQSSA_def (k₂ K_S z₀ e₀ : ℝ) :
    totalWQSSA k₂ K_S z₀ e₀ = fun w ↦ k₂ * nullclineMinus K_S z₀ e₀ w := Eq.refl _

@[grind =] theorem totalWQSSA_apply (k₂ K_S z₀ e₀ w : ℝ) :
    totalWQSSA k₂ K_S z₀ e₀ w = k₂ * nullclineMinus K_S z₀ e₀ w := Eq.refl _

/-- Reverse QSSA (rQSSA) linear peptide ODE right-hand side `k₂ (z₀ - w)` along `S₁`. -/
def reverseWQSSA (k₂ z₀ w : ℝ) : ℝ :=
  k₂ * (z₀ - w)

theorem reverseWQSSA_def (k₂ z₀ : ℝ) :
    reverseWQSSA k₂ z₀ = fun w ↦ k₂ * (z₀ - w) := Eq.refl _

@[grind =] theorem reverseWQSSA_apply (k₂ z₀ w : ℝ) :
    reverseWQSSA k₂ z₀ w = k₂ * (z₀ - w) := Eq.refl _

/-- Phase-plane signed deviation `E_Z(w, c) = c - h^-(w)` from the lower `c`-nullcline. -/
noncomputable def tqssaError (K_M z₀ e₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 - nullclineMinus K_M z₀ e₀ p.1

theorem tqssaError_def (K_M z₀ e₀ : ℝ) :
    tqssaError K_M z₀ e₀ = fun p ↦ p.2 - nullclineMinus K_M z₀ e₀ p.1 := Eq.refl _

@[grind =] theorem tqssaError_apply (K_M z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    tqssaError K_M z₀ e₀ p = p.2 - nullclineMinus K_M z₀ e₀ p.1 := Eq.refl _

/-- Composite dimensionless singular perturbation parameter
`ε = (E_T / (K_M + E_T)) (K / K_M) (K_M / φ)` governing global nullcline tracking on `Λ*`. -/
noncomputable def epsTotal (k₁ km₁ k₂ z₀ e₀ : ℝ) : ℝ :=
  (totalEnzyme z₀ e₀ / (michaelisConst k₁ km₁ k₂ + totalEnzyme z₀ e₀)) *
    (vanSlykeConst k₁ k₂ / michaelisConst k₁ km₁ k₂) *
    (michaelisConst k₁ km₁ k₂ / phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀)

@[grind =] theorem epsTotal_def (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    epsTotal k₁ km₁ k₂ z₀ e₀ =
      (totalEnzyme z₀ e₀ / (michaelisConst k₁ km₁ k₂ + totalEnzyme z₀ e₀)) *
        (vanSlykeConst k₁ k₂ / michaelisConst k₁ km₁ k₂) *
        (michaelisConst k₁ km₁ k₂ / phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀) := Eq.refl _

/-- First dimensionless factor `ε₁ = k₁ E_T / (km₁ + k₂ + k₁ E_T)` measuring proximity to the
small-`k₁` Tikhonov--Fenichel parameter value. -/
noncomputable def eps1 (k₁ km₁ k₂ z₀ e₀ : ℝ) : ℝ :=
  k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂ + k₁ * totalEnzyme z₀ e₀)

@[grind =] theorem eps1_def (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    eps1 k₁ km₁ k₂ z₀ e₀ =
      k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂ + k₁ * totalEnzyme z₀ e₀) := Eq.refl _

/-- Second dimensionless factor `ε₂ = k₂ / (km₁ + k₂)` measuring proximity to the small-`k₂`
Tikhonov--Fenichel parameter value. -/
noncomputable def eps2 (km₁ k₂ : ℝ) : ℝ :=
  k₂ / (km₁ + k₂)

@[grind =] theorem eps2_def (km₁ k₂ : ℝ) : eps2 km₁ k₂ = k₂ / (km₁ + k₂) := Eq.refl _

/-- Third dimensionless factor `ε_‡ = (km₁ + k₂) / (k₁ φ)` measuring proximity to the singular
limit `km₁ = k₂ = 0`. -/
noncomputable def epsDagger (k₁ km₁ k₂ z₀ e₀ : ℝ) : ℝ :=
  (km₁ + k₂) / (k₁ * phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀)

@[grind =] theorem epsDagger_def (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    epsDagger k₁ km₁ k₂ z₀ e₀ =
      (km₁ + k₂) / (k₁ * phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀) := Eq.refl _

/-- Exact three-factor decomposition `ε = ε₁ ε₂ ε_‡` for any nonzero binding rate `k₁ ≠ 0`. -/
theorem epsTotal_eq_mul {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (km₁ k₂ z₀ e₀ : ℝ) :
    epsTotal k₁ km₁ k₂ z₀ e₀ =
      eps1 k₁ km₁ k₂ z₀ e₀ * eps2 km₁ k₂ * epsDagger k₁ km₁ k₂ z₀ e₀ := by
  rw [epsTotal_def, eps1_def, eps2_def, epsDagger_def, michaelisConst_def, vanSlykeConst_def]
  set φ := phiParam ((km₁ + k₂) / k₁) z₀ e₀
  by_cases hsum : km₁ + k₂ = 0
  · simp [hsum]
  · by_cases hφ : φ = 0
    · simp [hφ]
    · by_cases hden : km₁ + k₂ + k₁ * totalEnzyme z₀ e₀ = 0
      · have h1 : (km₁ + k₂) / k₁ + totalEnzyme z₀ e₀ = 0 := by
          field_simp [hk₁]
          linarith
        simp [hden, h1]
      · have h1 : (km₁ + k₂) / k₁ + totalEnzyme z₀ e₀ ≠ 0 := by
          intro h0
          apply hden
          have hmul : ((km₁ + k₂) / k₁ + totalEnzyme z₀ e₀) * k₁ = 0 := by rw [h0, zero_mul]
          have hcancel : ((km₁ + k₂) / k₁ + totalEnzyme z₀ e₀) * k₁ =
              km₁ + k₂ + k₁ * totalEnzyme z₀ e₀ := by
            field_simp [hk₁]
          linarith
        field_simp [hk₁, hsum, hφ, hden, h1]

end Papers.arxiv_2109_03957
