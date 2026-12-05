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

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2109_03957.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass-Action Conservation Laws, Phase-Plane Geometry, and Classical QSS Reductions

This module formalizes the chemical reaction network invariants, exact conservation laws,
bidirectional coordinate reductions, phase-plane nullcline geometry, nonlinear equilibrium
stability, compact positively invariant trapping domains, global forward well-posedness, and
classical quasi-steady-state (QSS) reductions for the intermolecular autocatalytic zymogen
activation (IAZA) reaction mechanism in Section 2 of Eilertsen, Tyczynska, and Schnell
(`arXiv:2109.03957v2`), verified under standard Lean axioms.

## Main declarations

- **CRNT invariants and conservation laws**: `hasDistinctComplexes_iazaNetwork`,
  `isLoopless_iazaNetwork`, `linkageClassCount_iazaNetwork`, `stoichiometricRank_iazaNetwork`,
  `feinbergDeficiency_iazaNetwork`, `isStoichiometricFirstIntegral_zymogen`,
  `isStoichiometricFirstIntegral_enzymePeptide`, `isStoichiometricFirstIntegral_totalEnzyme`,
  `iaza_conservation_of_init4D`, `iaza_nonneg_of_init4D`.
- **Exact trajectory equivalences across 4D, 3D, `(z, c)`, and `(w, c)`**: `proj4DTo3D`,
  `lift3DTo4D`, `proj4DToWC`, `liftWCTo4D`, `isGlobalForwardODESol_iaza3D_iff_lift4D`,
  `isGlobalForwardODESol_iaza4D_to_3D`, `isGlobalForwardODESol_iaza3D_iff_zc`,
  `isGlobalForwardODESol_iazaWC_iff_lift4D`, `isGlobalForwardODESol_iaza4D_to_wc`.
- **Nullclines, equilibria, and nonlinear stability**: `iazaWCField_snd_eq_mul_nullclines`,
  `nullclineMinus_lt_nullclinePlus`, `nullclineMinus_eq_zero_iff`, `iazaWCField_eq_zero_iff`,
  `iazaJacobianWC`, `hasFDerivAt_iazaWCField`, `isLocallyAsymptoticallyStable_eqPoint1`,
  `not_isLyapunovStable_eqPoint2`, `charpoly_iazaJacobianWC_eqPoint2_saddle`.
- **Calculus and extrema of `h^-(w)`**: `hasDerivAt_nullclineMinus`,
  `deriv_nullclineMinus_eq_zero_iff`, `nullclineMinus_le_maxComplex_of_le`,
  `strictAntiOn_nullclineMinus_Icc`, `nullclineMinus_bounds_on_Icc`.
- **Compact trapping, positive invariance, and global forward flows on `Λ` and `Λ*`**:
  `isCompact_invariantRegionLambda`, `convex_invariantRegionLambda`,
  `isCompact_invariantRegionLambdaStar`, `convex_invariantRegionLambdaStar`,
  `isPositivelyInvariant_lambda`, `isPositivelyInvariant_lambdaStar`,
  `existsUnique_globalForwardODESol_lambda`, `existsUnique_globalForwardODESol_lambdaStar`.
- **Classical QSS reductions**: `iazaZCField_snd_eq_zero_iff`,
  `iazaZCField_fst_classicalComplexQSS`, `iazaWCField_fst_nullclineMinus`,
  `iazaWCField_snd_nullclineMinus`.

## Source correspondence

Formalized from `sm_12-preprint.tex` (`arXiv:2109.03957v2`),
Section `\label{sec:phase-plane}`:
- Section 2.1 (`\label{eq:ma1}`--`\label{eq:ma4}`, `\label{z3}`, `\label{eq:con1}`,
  `\label{eq:con2}`, `\label{eq:con}`, `\label{z5a}`--`\label{z5c}`, `\label{eq:Zycon}`):
  CRNT deficiency-zero structure, differential and integrated conservation laws, orthant
  nonnegativity, and exact reductions to `(z, c, w)`, `(z, c)`, and `(w, c)`.
- Section 2.2 (`\label{eq:cdotMA}`--`\label{eq:wdotMA}`, `\label{cnulls}`, `\label{eq_h-}`,
  `\label{eq_h+}`, `\label{eq:curves}`, Figures `\label{fig0}`, `\label{fig0A}`,
  `\label{invariant}`): quadratic factorization of `c'`, equilibrium classification of
  `x^{(1)} = (z₀, 0)` and `x^{(2)} = (-e₀, 0)`, derivative and maximum `λ_Z` of `h^-(w)`, and
  compactness, convexity, global well-posedness, and positive invariance of `Λ` and `Λ*`.
- Section 2.4 (`\label{DAEC}`, `\label{zclass}`, `\label{wclass}`): algebraic characterization of
  the classical `(z, c)` and `(w, c)` QSS reductions.

## Formalization notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2109_03957

open Filter Matrix Metric Real Set Topology

/-! ## 1. Mass-Action CRNT Properties and Exact Conservation Laws -/

/-- Distinct complexes in `iazaNetwork` have distinct stoichiometric columns. -/
theorem hasDistinctComplexes_iazaNetwork (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).HasDistinctComplexes := by
  rw [ODE.MassActionNetwork.hasDistinctComplexes_iff_forall]
  intro u v huv
  cases u <;> cases v <;>
    [rfl; (have h := huv .c; simp at h); (have h := huv .z; simp at h);
     (have h := huv .c; simp at h); rfl; (have h := huv .c; simp at h);
     (have h := huv .z; simp at h); (have h := huv .c; simp at h); rfl]

/-- No elementary reaction in `iazaNetwork` has equal source and target complexes. -/
theorem isLoopless_iazaNetwork (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).IsLoopless := by
  rw [ODE.MassActionNetwork.isLoopless_def]
  intro j
  cases j <;> simp

/-- Nonnegative kinetic parameters yield nonnegative reaction rates on `iazaNetwork`. -/
theorem hasNonnegRates_iazaNetwork {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) :
    (iazaNetwork k₁ km₁ k₂).HasNonnegRates := by
  rw [ODE.MassActionNetwork.hasNonnegRates_def]
  intro j
  cases j <;> simpa

/-- The undirected complex linkage graph of `iazaNetwork` has a single connected component
(`ℓ = 1`). -/
theorem linkageClassCount_iazaNetwork (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).linkageClassCount = 1 := by
  let M := iazaNetwork k₁ km₁ k₂
  have h1 : M.linkageGraph.Adj .ze .comp := by
    simpa [M] using M.linkageGraph_adj_of_reaction (j := .bind) (by simp [M])
  have h2 : M.linkageGraph.Adj .comp .twoEW := by
    simpa [M] using M.linkageGraph_adj_of_reaction (j := .cat) (by simp [M])
  have hreach (w : IAZAComplex) : M.linkageGraph.Reachable .comp w := by
    cases w
    · exact h1.symm.reachable
    · exact SimpleGraph.Reachable.refl IAZAComplex.comp
    · exact h2.reachable
  have huniq : Unique M.linkageGraph.ConnectedComponent :=
    { default := M.linkageGraph.connectedComponentMk .comp
      uniq := fun c ↦ by
        obtain ⟨u, rfl⟩ := Quot.exists_rep c
        exact (SimpleGraph.ConnectedComponent.eq.mpr (hreach u)).symm }
  rw [ODE.MassActionNetwork.linkageClassCount_def]
  exact Nat.card_unique

/-- Over any field `K`, the stoichiometric subspace of `iazaNetwork` has dimension `2`. -/
theorem stoichiometricRank_iazaNetwork_field (K : Type*) [Field K] (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).stoichiometricRank K = 2 := by
  let M := iazaNetwork k₁ km₁ k₂
  have hle : M.stoichiometricRank K ≤ 2 := by
    have h := M.stoichiometricRank_add_linkageClassCount_le_card K
    rw [linkageClassCount_iazaNetwork, card_iazaComplex] at h
    omega
  have hge : 2 ≤ M.stoichiometricRank K := by
    let v : Fin 2 → M.stoichiometricSubspace K :=
      ![⟨fun s ↦ M.stoichiometricMatrixRing K s .bind,
          M.stoichiometricCol_mem_stoichiometricSubspace .bind⟩,
        ⟨fun s ↦ M.stoichiometricMatrixRing K s .cat,
          M.stoichiometricCol_mem_stoichiometricSubspace .cat⟩]
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hz : (∑ i : Fin 2, g i • (v i : IAZASpecies → K)) .z = 0 := by
        simpa using congrFun (congrArg Subtype.val hg) .z
      have hw : (∑ i : Fin 2, g i • (v i : IAZASpecies → K)) .w = 0 := by
        simpa using congrFun (congrArg Subtype.val hg) .w
      simp [v, M, Fin.sum_univ_two] at hz hw
      intro i
      fin_cases i <;> assumption
    rw [ODE.MassActionNetwork.stoichiometricRank_def]
    simpa using hli.fintype_card_le_finrank
  exact le_antisymm hle hge

/-- Real stoichiometric rank `s = 2` of `iazaNetwork`. -/
theorem stoichiometricRank_iazaNetwork (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).stoichiometricRank ℝ = 2 :=
  stoichiometricRank_iazaNetwork_field ℝ k₁ km₁ k₂

/-- The IAZA reaction network has Feinberg deficiency zero (`δ = 3 - 1 - 2 = 0`). -/
theorem feinbergDeficiency_iazaNetwork (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).feinbergDeficiency = 0 := by
  rw [ODE.MassActionNetwork.feinbergDeficiency_def, card_iazaComplex,
    linkageClassCount_iazaNetwork, stoichiometricRank_iazaNetwork_field ℚ]

/-- Stoichiometric conservation vector `(1, 1, 0, 1)` for `z + c + w`. -/
def zymogenConservationVec : IAZASpecies → ℝ
  | .z => 1
  | .c => 1
  | .e => 0
  | .w => 1

theorem zymogenConservationVec_def :
    zymogenConservationVec = fun | .z => 1 | .c => 1 | .e => 0 | .w => 1 := Eq.refl _

@[simp, grind =] theorem zymogenConservationVec_z : zymogenConservationVec .z = 1 := Eq.refl _
@[simp, grind =] theorem zymogenConservationVec_c : zymogenConservationVec .c = 1 := Eq.refl _
@[simp, grind =] theorem zymogenConservationVec_e : zymogenConservationVec .e = 0 := Eq.refl _
@[simp, grind =] theorem zymogenConservationVec_w : zymogenConservationVec .w = 1 := Eq.refl _

/-- Stoichiometric conservation vector `(0, 1, 1, -1)` for `e + c - w`. -/
def enzymePeptideConservationVec : IAZASpecies → ℝ
  | .z => 0
  | .c => 1
  | .e => 1
  | .w => -1

theorem enzymePeptideConservationVec_def :
    enzymePeptideConservationVec = fun | .z => 0 | .c => 1 | .e => 1 | .w => -1 := Eq.refl _

@[simp, grind =] theorem enzymePeptideConservationVec_z :
    enzymePeptideConservationVec .z = 0 := Eq.refl _
@[simp, grind =] theorem enzymePeptideConservationVec_c :
    enzymePeptideConservationVec .c = 1 := Eq.refl _
@[simp, grind =] theorem enzymePeptideConservationVec_e :
    enzymePeptideConservationVec .e = 1 := Eq.refl _
@[simp, grind =] theorem enzymePeptideConservationVec_w :
    enzymePeptideConservationVec .w = -1 := Eq.refl _

/-- Stoichiometric conservation vector `(1, 2, 1, 0)` for `z + 2c + e`. -/
def totalEnzymeConservationVec : IAZASpecies → ℝ
  | .z => 1
  | .c => 2
  | .e => 1
  | .w => 0

theorem totalEnzymeConservationVec_def :
    totalEnzymeConservationVec = fun | .z => 1 | .c => 2 | .e => 1 | .w => 0 := Eq.refl _

@[simp, grind =] theorem totalEnzymeConservationVec_z :
    totalEnzymeConservationVec .z = 1 := Eq.refl _
@[simp, grind =] theorem totalEnzymeConservationVec_c :
    totalEnzymeConservationVec .c = 2 := Eq.refl _
@[simp, grind =] theorem totalEnzymeConservationVec_e :
    totalEnzymeConservationVec .e = 1 := Eq.refl _
@[simp, grind =] theorem totalEnzymeConservationVec_w :
    totalEnzymeConservationVec .w = 0 := Eq.refl _

private lemma sum_iazaSpecies (f : IAZASpecies → ℝ) :
    ∑ s : IAZASpecies, f s = f .z + f .c + f .e + f .w := by
  change ∑ s ∈ ({IAZASpecies.z, .c, .e, .w} : Finset IAZASpecies), f s = _
  simp
  ring

/-- `z + c + w` is a stoichiometric first integral of `iazaNetwork`. -/
theorem isStoichiometricFirstIntegral_zymogen (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).IsStoichiometricFirstIntegral zymogenConservationVec := by
  rw [ODE.MassActionNetwork.isStoichiometricFirstIntegral_def]
  intro j
  rw [sum_iazaSpecies]
  cases j <;> simp

/-- `e + c - w` is a stoichiometric first integral of `iazaNetwork`. -/
theorem isStoichiometricFirstIntegral_enzymePeptide (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).IsStoichiometricFirstIntegral enzymePeptideConservationVec := by
  rw [ODE.MassActionNetwork.isStoichiometricFirstIntegral_def]
  intro j
  rw [sum_iazaSpecies]
  cases j <;> simp; ring

/-- `z + e + 2c` is a stoichiometric first integral of `iazaNetwork`. -/
theorem isStoichiometricFirstIntegral_totalEnzyme (k₁ km₁ k₂ : ℝ) :
    (iazaNetwork k₁ km₁ k₂).IsStoichiometricFirstIntegral totalEnzymeConservationVec := by
  rw [ODE.MassActionNetwork.isStoichiometricFirstIntegral_def]
  intro j
  rw [sum_iazaSpecies]
  cases j <;> simp <;> ring

private lemma hasDerivWithinAt_coord_of_drift {k₁ km₁ k₂ : ℝ} {x : ℝ → IAZASpecies → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t)
    (s : IAZASpecies) :
    HasDerivWithinAt (fun r ↦ x r s) (iaza4DField k₁ km₁ k₂ (x t) s) (Ici 0) t := by
  rw [massActionDrift_iazaNetwork] at hx
  exact hasDerivWithinAt_pi.mp hx s

/-- Exact differential conservation laws `z' + c' + w' = 0`, `e' + c' - w' = 0`, and
`z' + e' + 2c' = 0` along any forward trajectory of `iazaNetwork`. -/
theorem hasDerivWithinAt_iaza_conservation {k₁ km₁ k₂ : ℝ} {x : ℝ → IAZASpecies → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t) :
    HasDerivWithinAt (fun r ↦ x r .z + x r .c + x r .w) 0 (Ici 0) t ∧
      HasDerivWithinAt (fun r ↦ x r .e + x r .c - x r .w) 0 (Ici 0) t ∧
      HasDerivWithinAt (fun r ↦ x r .z + x r .e + 2 * x r .c) 0 (Ici 0) t := by
  have hz := hasDerivWithinAt_coord_of_drift hx .z
  have hc := hasDerivWithinAt_coord_of_drift hx .c
  have he := hasDerivWithinAt_coord_of_drift hx .e
  have hw := hasDerivWithinAt_coord_of_drift hx .w
  refine ⟨?_, ?_, ?_⟩
  · exact ((hz.add hc).add hw).congr_deriv (by simp; ring)
  · exact ((he.add hc).sub hw).congr_deriv (by simp; ring)
  · exact ((hz.add he).add (hc.const_mul 2)).congr_deriv (by simp; ring)

/-- Integrated linear conservation laws along any trajectory solving the `iazaNetwork` mass-action
ODE on `[0, ∞)`. -/
theorem iaza_conservation_along_trajectory {k₁ km₁ k₂ : ℝ} {x : ℝ → IAZASpecies → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t .z + x t .e + 2 * x t .c = x 0 .z + x 0 .e + 2 * x 0 .c ∧
      x t .z + x t .c + x t .w = x 0 .z + x 0 .c + x 0 .w ∧
      x t .e + x t .c - x t .w = x 0 .e + x 0 .c - x 0 .w := by
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    ((hx s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x s)) s :=
    fun s hs ↦ (hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have htot := (iazaNetwork k₁ km₁ k₂).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (isStoichiometricFirstIntegral_totalEnzyme k₁ km₁ k₂) hcont hderiv t ⟨ht, le_rfl⟩
  have hzym := (iazaNetwork k₁ km₁ k₂).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (isStoichiometricFirstIntegral_zymogen k₁ km₁ k₂) hcont hderiv t ⟨ht, le_rfl⟩
  have henz := (iazaNetwork k₁ km₁ k₂).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (isStoichiometricFirstIntegral_enzymePeptide k₁ km₁ k₂) hcont hderiv t ⟨ht, le_rfl⟩
  simp only [dotProduct, sum_iazaSpecies, totalEnzymeConservationVec_z,
    totalEnzymeConservationVec_c, totalEnzymeConservationVec_e, totalEnzymeConservationVec_w,
    zymogenConservationVec_z, zymogenConservationVec_c, zymogenConservationVec_e,
    zymogenConservationVec_w, enzymePeptideConservationVec_z, enzymePeptideConservationVec_c,
    enzymePeptideConservationVec_e, enzymePeptideConservationVec_w] at htot hzym henz
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Integrated conservation laws `z + e + 2c = E_T`, `z + c + w = z₀`, and `e + c - w = e₀` for
any trajectory starting at experimental initial condition `iazaInit4D z₀ e₀`. -/
theorem iaza_conservation_of_init4D {k₁ km₁ k₂ z₀ e₀ : ℝ} {x : ℝ → IAZASpecies → ℝ}
    (hx0 : x 0 = iazaInit4D z₀ e₀)
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t .z + x t .e + 2 * x t .c = totalEnzyme z₀ e₀ ∧
      x t .z + x t .c + x t .w = z₀ ∧
      x t .e + x t .c - x t .w = e₀ := by
  obtain ⟨h1, h2, h3⟩ := iaza_conservation_along_trajectory hx ht
  rw [hx0] at h1 h2 h3
  simp only [iazaInit4D_z, iazaInit4D_c, iazaInit4D_e, iazaInit4D_w] at h1 h2 h3
  rw [totalEnzyme_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Forward nonnegativity of all four species concentrations along any trajectory of `iazaNetwork`
starting at `iazaInit4D z₀ e₀` with nonnegative rates and initial concentrations. -/
theorem iaza_nonneg_of_init4D {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    {x : ℝ → IAZASpecies → ℝ} (hx0 : x 0 = iazaInit4D z₀ e₀)
    (hx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t) :
    ∀ t ≥ 0, ∀ s : IAZASpecies, 0 ≤ x t s := by
  refine (iazaNetwork k₁ km₁ k₂).nonneg_along_trajectory_on_Ici
    (hasNonnegRates_iazaNetwork hk₁ hkm₁ hk₂)
    (fun t ht ↦ (hx t ht).continuousWithinAt)
    (fun t ht ↦ (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)) ?_
  intro s
  rw [hx0]
  cases s <;> simp [hz₀, he₀]

/-! ## 2. Exact Bidirectional Coordinate Equivalences (4D, 3D, `(z, c)`, and `(w, c)`) -/

/-- Stoichiometric affine conservation slice `{x | z + e + 2c = E_T ∧ z + c + w = z₀}`. -/
def iazaConservationManifold (z₀ e₀ : ℝ) : Set (IAZASpecies → ℝ) :=
  {x | x .z + x .e + 2 * x .c = totalEnzyme z₀ e₀ ∧ x .z + x .c + x .w = z₀}

theorem iazaConservationManifold_def (z₀ e₀ : ℝ) :
    iazaConservationManifold z₀ e₀ =
      {x | x .z + x .e + 2 * x .c = totalEnzyme z₀ e₀ ∧ x .z + x .c + x .w = z₀} := Eq.refl _

@[simp, grind =] theorem mem_iazaConservationManifold_iff {z₀ e₀ : ℝ} {x : IAZASpecies → ℝ} :
    x ∈ iazaConservationManifold z₀ e₀ ↔
      x .z + x .e + 2 * x .c = totalEnzyme z₀ e₀ ∧ x .z + x .c + x .w = z₀ :=
  Iff.rfl

/-- The experimental initial profile `iazaInit4D z₀ e₀` lies on
`iazaConservationManifold z₀ e₀`. -/
theorem iazaInit4D_mem_conservationManifold (z₀ e₀ : ℝ) :
    iazaInit4D z₀ e₀ ∈ iazaConservationManifold z₀ e₀ := by
  simp [totalEnzyme_def]

/-- Coordinate projection `x ↦ (z, c, w)` from 4D species space to `ℝ × ℝ × ℝ`. -/
def proj4DTo3D (x : IAZASpecies → ℝ) : ℝ × ℝ × ℝ :=
  (x .z, x .c, x .w)

theorem proj4DTo3D_def : proj4DTo3D = fun x ↦ (x .z, x .c, x .w) := Eq.refl _

@[simp, grind =] theorem proj4DTo3D_apply (x : IAZASpecies → ℝ) :
    proj4DTo3D x = (x .z, x .c, x .w) := Eq.refl _

/-- Reconstruction map `(z, c, w) ↦ (z, c, E_T - z - 2c, w)` lifting 3D coordinates to 4D species
space on the `z + e + 2c = E_T` hyperplane. -/
def lift3DTo4D (E_T : ℝ) (p : ℝ × ℝ × ℝ) : IAZASpecies → ℝ
  | .z => p.1
  | .c => p.2.1
  | .e => E_T - p.1 - 2 * p.2.1
  | .w => p.2.2

theorem lift3DTo4D_def (E_T : ℝ) :
    lift3DTo4D E_T = fun p s ↦
      match s with
      | .z => p.1 | .c => p.2.1 | .e => E_T - p.1 - 2 * p.2.1 | .w => p.2.2 := Eq.refl _

@[simp, grind =] theorem lift3DTo4D_z (E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    lift3DTo4D E_T p .z = p.1 := Eq.refl _
@[simp, grind =] theorem lift3DTo4D_c (E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    lift3DTo4D E_T p .c = p.2.1 := Eq.refl _
@[simp, grind =] theorem lift3DTo4D_e (E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    lift3DTo4D E_T p .e = E_T - p.1 - 2 * p.2.1 := Eq.refl _
@[simp, grind =] theorem lift3DTo4D_w (E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    lift3DTo4D E_T p .w = p.2.2 := Eq.refl _

/-- Projecting a lifted 3D state `(z, c, w)` back to 3D recovers `(z, c, w)`. -/
theorem proj4DTo3D_lift3DTo4D (E_T : ℝ) (p : ℝ × ℝ × ℝ) :
    proj4DTo3D (lift3DTo4D E_T p) = p := by
  rcases p with ⟨z, c, w⟩
  simp

/-- Coordinate projection `x ↦ (w, c)` from 4D species space to `(w, c)` phase-plane space. -/
def proj4DToWC (x : IAZASpecies → ℝ) : ℝ × ℝ :=
  (x .w, x .c)

theorem proj4DToWC_def : proj4DToWC = fun x ↦ (x .w, x .c) := Eq.refl _

@[simp, grind =] theorem proj4DToWC_apply (x : IAZASpecies → ℝ) :
    proj4DToWC x = (x .w, x .c) := Eq.refl _

/-- Reconstruction map `(w, c) ↦ (z₀ - c - w, c, e₀ + w - c, w)` lifting `(w, c)` phase-plane
coordinates to `iazaConservationManifold z₀ e₀`. -/
def liftWCTo4D (z₀ e₀ : ℝ) (p : ℝ × ℝ) : IAZASpecies → ℝ
  | .z => z₀ - p.2 - p.1
  | .c => p.2
  | .e => e₀ + p.1 - p.2
  | .w => p.1

theorem liftWCTo4D_def (z₀ e₀ : ℝ) :
    liftWCTo4D z₀ e₀ = fun p s ↦
      match s with
      | .z => z₀ - p.2 - p.1 | .c => p.2 | .e => e₀ + p.1 - p.2 | .w => p.1 := Eq.refl _

@[simp, grind =] theorem liftWCTo4D_z (z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    liftWCTo4D z₀ e₀ p .z = z₀ - p.2 - p.1 := Eq.refl _
@[simp, grind =] theorem liftWCTo4D_c (z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    liftWCTo4D z₀ e₀ p .c = p.2 := Eq.refl _
@[simp, grind =] theorem liftWCTo4D_e (z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    liftWCTo4D z₀ e₀ p .e = e₀ + p.1 - p.2 := Eq.refl _
@[simp, grind =] theorem liftWCTo4D_w (z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    liftWCTo4D z₀ e₀ p .w = p.1 := Eq.refl _

/-- Projecting a lifted `(w, c)` state back to `(w, c)` recovers `(w, c)`. -/
theorem proj4DToWC_liftWCTo4D (z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    proj4DToWC (liftWCTo4D z₀ e₀ p) = p := by
  rcases p with ⟨w, c⟩
  simp

/-- Every lifted `(w, c)` state lies on `iazaConservationManifold z₀ e₀`. -/
theorem liftWCTo4D_mem_conservationManifold (z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    liftWCTo4D z₀ e₀ p ∈ iazaConservationManifold z₀ e₀ := by
  rw [mem_iazaConservationManifold_iff, totalEnzyme_def]
  simp
  constructor <;> ring

/-- On `iazaConservationManifold z₀ e₀`, `liftWCTo4D z₀ e₀` is a left inverse to `proj4DToWC`. -/
theorem liftWCTo4D_proj4DToWC_of_mem {z₀ e₀ : ℝ} {x : IAZASpecies → ℝ}
    (hx : x ∈ iazaConservationManifold z₀ e₀) :
    liftWCTo4D z₀ e₀ (proj4DToWC x) = x := by
  rcases hx with ⟨htot, hzym⟩
  rw [totalEnzyme_def] at htot
  ext s
  cases s <;> [(simp; linarith); simp; (simp; linarith); simp]

/-- Exact bidirectional equivalence between 3D `(z, c, w)` trajectories of `iaza3DField` and 4D
trajectories of `iaza4DField` lifted to the hyperplane `z + e + 2c = E_T`. -/
theorem isGlobalForwardODESol_iaza3D_iff_lift4D (k₁ km₁ k₂ E_T : ℝ) (p₀ : ℝ × ℝ × ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (iaza3DField k₁ km₁ k₂ E_T) univ p₀ γ ↔
      ODE.IsGlobalForwardODESol (iaza4DField k₁ km₁ k₂) univ
        (lift3DTo4D E_T p₀) (fun t ↦ lift3DTo4D E_T (γ t)) := by
  constructor
  · intro hγ
    refine ⟨by dsimp only; rw [hγ.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hd := hγ.hasDerivWithinAt ht
    have hz : HasDerivWithinAt (fun r ↦ (γ r).1) (iaza3DField k₁ km₁ k₂ E_T (γ t)).1 (Ici 0) t :=
      hd.fst
    have hc : HasDerivWithinAt (fun r ↦ (γ r).2.1)
        (iaza3DField k₁ km₁ k₂ E_T (γ t)).2.1 (Ici 0) t := hd.snd.fst
    have hw : HasDerivWithinAt (fun r ↦ (γ r).2.2)
        (iaza3DField k₁ km₁ k₂ E_T (γ t)).2.2 (Ici 0) t := hd.snd.snd
    rw [hasDerivWithinAt_pi]
    intro s
    cases s
    · simpa [iaza3DField_fst] using hz.congr_deriv (by simp; ring)
    · simpa [iaza3DField_snd_fst] using hc.congr_deriv (by simp; ring)
    · have he := ((hasDerivWithinAt_const t (Ici 0) E_T).sub hz).sub (hc.const_mul 2)
      exact he.congr_deriv (by simp; ring)
    · simpa [iaza3DField_snd_snd] using hw
  · intro hx
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := congrArg proj4DTo3D hx.apply_zero
      simpa only [proj4DTo3D_lift3DTo4D] using h0
    · rw [iaza3DField_apply]
      have hd := hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt ht)
      have hz : HasDerivWithinAt (fun r ↦ (γ r).1)
          (-k₁ * (E_T - (γ t).1) * (γ t).1 + (km₁ + 2 * k₁ * (γ t).1) * (γ t).2.1) (Ici 0) t :=
        (hd .z).congr_deriv (by simp; ring)
      have hc : HasDerivWithinAt (fun r ↦ (γ r).2.1)
          (k₁ * (E_T - (γ t).1) * (γ t).1 -
            (km₁ + k₂ + 2 * k₁ * (γ t).1) * (γ t).2.1) (Ici 0) t :=
        (hd .c).congr_deriv (by simp; ring)
      have hw : HasDerivWithinAt (fun r ↦ (γ r).2.2) (k₂ * (γ t).2.1) (Ici 0) t :=
        (hd .w).congr_deriv (by simp)
      exact hz.prodMk (hc.prodMk hw)

/-- Any global 4D trajectory of `iaza4DField` starting on `z + e + 2c = E_T` projects to a global
3D trajectory of `iaza3DField` and is uniquely reconstructed by `lift3DTo4D E_T`. -/
theorem isGlobalForwardODESol_iaza4D_to_3D {k₁ km₁ k₂ E_T : ℝ} {x₀ : IAZASpecies → ℝ}
    {x : ℝ → IAZASpecies → ℝ}
    (hE : x₀ .z + x₀ .e + 2 * x₀ .c = E_T)
    (hx : ODE.IsGlobalForwardODESol (iaza4DField k₁ km₁ k₂) univ x₀ x) :
    ODE.IsGlobalForwardODESol (iaza3DField k₁ km₁ k₂ E_T) univ (proj4DTo3D x₀)
        (fun t ↦ proj4DTo3D (x t)) ∧
      ∀ t ≥ 0, x t = lift3DTo4D E_T (proj4DTo3D (x t)) := by
  have hdrift : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t := by
    intro t ht
    rw [massActionDrift_iazaNetwork]
    exact hx.hasDerivWithinAt ht
  have hrec : ∀ t ≥ 0, x t = lift3DTo4D E_T (proj4DTo3D (x t)) := by
    intro t ht
    have hcons := (iaza_conservation_along_trajectory hdrift ht).1
    rw [hx.apply_zero, hE] at hcons
    ext s
    cases s <;> [simp; simp; (simp; linarith); simp]
  refine ⟨?_, hrec⟩
  rw [isGlobalForwardODESol_iaza3D_iff_lift4D]
  have h0 : lift3DTo4D E_T (proj4DTo3D x₀) = x₀ := by
    rw [← hx.apply_zero]
    exact (hrec 0 le_rfl).symm
  rw [h0]
  exact hx.congr fun t ht ↦ (hrec t ht).symm

/-- Exact bidirectional equivalence between planar `(z, c)` solutions of `iazaZCField` and 3D
`(z, c, w)` solutions of `iaza3DField` on the conservation slice `z + c + w = z₀`. -/
theorem isGlobalForwardODESol_iaza3D_iff_zc (k₁ km₁ k₂ E_T z₀ z₁ c₁ : ℝ) (η : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (iazaZCField k₁ km₁ k₂ E_T) univ (z₁, c₁) η ↔
      ODE.IsGlobalForwardODESol (iaza3DField k₁ km₁ k₂ E_T) univ (z₁, c₁, z₀ - z₁ - c₁)
        (fun t ↦ ((η t).1, (η t).2, z₀ - (η t).1 - (η t).2)) := by
  constructor
  · intro hη
    refine ⟨by dsimp only; rw [hη.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [iaza3DField_apply]
    have hd := hη.hasDerivWithinAt ht
    have hz : HasDerivWithinAt (fun r ↦ (η r).1) (iazaZCField k₁ km₁ k₂ E_T (η t)).1 (Ici 0) t :=
      hd.fst
    have hc : HasDerivWithinAt (fun r ↦ (η r).2) (iazaZCField k₁ km₁ k₂ E_T (η t)).2 (Ici 0) t :=
      hd.snd
    have hw : HasDerivWithinAt (fun r ↦ z₀ - (η r).1 - (η r).2) (k₂ * (η t).2) (Ici 0) t :=
      (((hasDerivWithinAt_const t (Ici 0) z₀).sub hz).sub hc).congr_deriv (by simp; ring)
    rw [iazaZCField_fst] at hz
    rw [iazaZCField_snd] at hc
    exact hz.prodMk (hc.prodMk hw)
  · intro hγ
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := hγ.apply_zero
      exact Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.1) h0)
        (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) h0)
    · rw [iazaZCField_apply]
      have hd := hγ.hasDerivWithinAt ht
      let p3 := ((η t).1, (η t).2, z₀ - (η t).1 - (η t).2)
      have hz : HasDerivWithinAt (fun r ↦ (η r).1) (iaza3DField k₁ km₁ k₂ E_T p3).1 (Ici 0) t :=
        hd.fst
      have hc : HasDerivWithinAt (fun r ↦ (η r).2) (iaza3DField k₁ km₁ k₂ E_T p3).2.1 (Ici 0) t :=
        hd.snd.fst
      rw [iaza3DField_fst] at hz
      rw [iaza3DField_snd_fst] at hc
      exact hz.prodMk hc

/-- Every global 3D trajectory of `iaza3DField` starting on `z + c + w = z₀` projects to a global
`(z, c)` trajectory of `iazaZCField` and satisfies `w(t) = z₀ - z(t) - c(t)` for all `t ≥ 0`. -/
theorem isGlobalForwardODESol_iaza3D_to_zc {k₁ km₁ k₂ E_T z₀ : ℝ} {p₀ : ℝ × ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} (hz₀ : p₀.1 + p₀.2.1 + p₀.2.2 = z₀)
    (hγ : ODE.IsGlobalForwardODESol (iaza3DField k₁ km₁ k₂ E_T) univ p₀ γ) :
    ODE.IsGlobalForwardODESol (iazaZCField k₁ km₁ k₂ E_T) univ (p₀.1, p₀.2.1)
        (fun t ↦ ((γ t).1, (γ t).2.1)) ∧
      ∀ t ≥ 0, (γ t).2.2 = z₀ - (γ t).1 - (γ t).2.1 := by
  have hx := (isGlobalForwardODESol_iaza3D_iff_lift4D k₁ km₁ k₂ E_T p₀ γ).mp hγ
  have hdrift : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ lift3DTo4D E_T (γ r))
        ((iazaNetwork k₁ km₁ k₂).massActionDrift (lift3DTo4D E_T (γ t))) (Ici 0) t := by
    intro t ht
    rw [massActionDrift_iazaNetwork]
    exact hx.hasDerivWithinAt ht
  have hw_rec : ∀ t ≥ 0, (γ t).2.2 = z₀ - (γ t).1 - (γ t).2.1 := by
    intro t ht
    have hcons := (iaza_conservation_along_trajectory hdrift ht).2.1
    rw [hγ.apply_zero] at hcons
    simp only [lift3DTo4D_z, lift3DTo4D_c, lift3DTo4D_w] at hcons
    linarith
  refine ⟨?_, hw_rec⟩
  rw [isGlobalForwardODESol_iaza3D_iff_zc k₁ km₁ k₂ E_T z₀ p₀.1 p₀.2.1]
  have hp₀ : (p₀.1, p₀.2.1, z₀ - p₀.1 - p₀.2.1) = p₀ := by
    rcases p₀ with ⟨z₁, c₁, w₁⟩
    dsimp only at hz₀ ⊢
    exact Prod.ext rfl (Prod.ext rfl (by linarith))
  rw [hp₀]
  exact hγ.congr fun t ht ↦ Prod.ext rfl (Prod.ext rfl (hw_rec t ht).symm)

/-- Exact local forward equivalence on `[0, T]` between planar `(w, c)` solutions of `iazaWCField`
and 4D `iaza4DField` solutions reconstructed via `liftWCTo4D z₀ e₀`. -/
theorem isLocalForwardODESol_iazaWC_iff_lift4D (k₁ km₁ k₂ z₀ e₀ T : ℝ) (p₀ : ℝ × ℝ)
    (γ : ℝ → ℝ × ℝ) :
    ODE.IsLocalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ T γ ↔
      ODE.IsLocalForwardODESol (iaza4DField k₁ km₁ k₂) univ
        (liftWCTo4D z₀ e₀ p₀) T (fun t ↦ liftWCTo4D z₀ e₀ (γ t)) := by
  constructor
  · intro hγ
    refine ⟨hγ.nonneg, by dsimp only; rw [hγ.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hd := hγ.hasDerivWithinAt ht
    have hw : HasDerivWithinAt (fun r ↦ (γ r).1)
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1 (Icc 0 T) t := hd.fst
    have hc : HasDerivWithinAt (fun r ↦ (γ r).2)
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).2 (Icc 0 T) t := hd.snd
    rw [hasDerivWithinAt_pi]
    intro s
    cases s
    · exact (((hasDerivWithinAt_const t (Icc 0 T) z₀).sub hc).sub hw).congr_deriv (by simp; ring)
    · simpa [iazaWCField_snd] using hc
    · exact (((hasDerivWithinAt_const t (Icc 0 T) e₀).add hw).sub hc).congr_deriv (by simp; ring)
    · simpa [iazaWCField_fst] using hw
  · intro hx
    refine ⟨hx.nonneg, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := congrArg proj4DToWC hx.apply_zero
      simpa only [proj4DToWC_liftWCTo4D] using h0
    · rw [iazaWCField_apply]
      have hd := hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt ht)
      have hw : HasDerivWithinAt (fun r ↦ (γ r).1) (k₂ * (γ t).2) (Icc 0 T) t :=
        (hd .w).congr_deriv (by simp)
      have hc : HasDerivWithinAt (fun r ↦ (γ r).2)
          (k₁ * (e₀ + (γ t).1 - (γ t).2) * (z₀ - (γ t).2 - (γ t).1) -
            (km₁ + k₂) * (γ t).2) (Icc 0 T) t :=
        (hd .c).congr_deriv (by simp)
      exact hw.prodMk hc

/-- Exact global forward equivalence on `[0, ∞)` between planar `(w, c)` solutions of
`iazaWCField` and 4D `iaza4DField` solutions reconstructed via `liftWCTo4D z₀ e₀`. -/
theorem isGlobalForwardODESol_iazaWC_iff_lift4D (k₁ km₁ k₂ z₀ e₀ : ℝ) (p₀ : ℝ × ℝ)
    (γ : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ γ ↔
      ODE.IsGlobalForwardODESol (iaza4DField k₁ km₁ k₂) univ
        (liftWCTo4D z₀ e₀ p₀) (fun t ↦ liftWCTo4D z₀ e₀ (γ t)) := by
  constructor
  · intro hγ
    refine ⟨by dsimp only; rw [hγ.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hd := hγ.hasDerivWithinAt ht
    have hw : HasDerivWithinAt (fun r ↦ (γ r).1)
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1 (Ici 0) t := hd.fst
    have hc : HasDerivWithinAt (fun r ↦ (γ r).2)
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).2 (Ici 0) t := hd.snd
    rw [hasDerivWithinAt_pi]
    intro s
    cases s
    · exact (((hasDerivWithinAt_const t (Ici 0) z₀).sub hc).sub hw).congr_deriv (by simp; ring)
    · simpa [iazaWCField_snd] using hc
    · exact (((hasDerivWithinAt_const t (Ici 0) e₀).add hw).sub hc).congr_deriv (by simp; ring)
    · simpa [iazaWCField_fst] using hw
  · intro hx
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := congrArg proj4DToWC hx.apply_zero
      simpa only [proj4DToWC_liftWCTo4D] using h0
    · rw [iazaWCField_apply]
      have hd := hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt ht)
      have hw : HasDerivWithinAt (fun r ↦ (γ r).1) (k₂ * (γ t).2) (Ici 0) t :=
        (hd .w).congr_deriv (by simp)
      have hc : HasDerivWithinAt (fun r ↦ (γ r).2)
          (k₁ * (e₀ + (γ t).1 - (γ t).2) * (z₀ - (γ t).2 - (γ t).1) -
            (km₁ + k₂) * (γ t).2) (Ici 0) t :=
        (hd .c).congr_deriv (by simp)
      exact hw.prodMk hc

/-- Every global 4D trajectory of `iaza4DField` starting on `iazaConservationManifold z₀ e₀`
projects to a global `(w, c)` trajectory of `iazaWCField` and reconstructs `z = z₀ - c - w` and
`e = e₀ + w - c` for all `t ≥ 0`. -/
theorem isGlobalForwardODESol_iaza4D_to_wc {k₁ km₁ k₂ z₀ e₀ : ℝ} {x₀ : IAZASpecies → ℝ}
    {x : ℝ → IAZASpecies → ℝ} (hx₀ : x₀ ∈ iazaConservationManifold z₀ e₀)
    (hx : ODE.IsGlobalForwardODESol (iaza4DField k₁ km₁ k₂) univ x₀ x) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (proj4DToWC x₀)
        (fun t ↦ proj4DToWC (x t)) ∧
      ∀ t ≥ 0, x t = liftWCTo4D z₀ e₀ (proj4DToWC (x t)) := by
  have hdrift : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((iazaNetwork k₁ km₁ k₂).massActionDrift (x t)) (Ici 0) t := by
    intro t ht
    rw [massActionDrift_iazaNetwork]
    exact hx.hasDerivWithinAt ht
  have hrec : ∀ t ≥ 0, x t = liftWCTo4D z₀ e₀ (proj4DToWC (x t)) := by
    intro t ht
    obtain ⟨h1, h2, -⟩ := iaza_conservation_along_trajectory hdrift ht
    rw [mem_iazaConservationManifold_iff] at hx₀
    rw [hx.apply_zero, hx₀.1] at h1
    rw [hx.apply_zero, hx₀.2] at h2
    exact (liftWCTo4D_proj4DToWC_of_mem ⟨h1, h2⟩).symm
  refine ⟨?_, hrec⟩
  rw [isGlobalForwardODESol_iazaWC_iff_lift4D, liftWCTo4D_proj4DToWC_of_mem hx₀]
  exact hx.congr fun t ht ↦ (hrec t ht).symm

/-! ## 3. Nullcline Factorization, Equilibria, and Nonlinear Stability -/

/-- Quadratic factorization of the `c`-component of `iazaWCField` into the lower and upper
nullcline branches `h^-(w)` and `h^+(w)`. -/
theorem iazaWCField_snd_eq_mul_nullclines {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hET : 0 ≤ z₀ + e₀) (p : ℝ × ℝ) :
    (iazaWCField k₁ km₁ k₂ z₀ e₀ p).2 =
      k₁ * (p.2 - nullclineMinus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1) *
        (p.2 - nullclinePlus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1) := by
  have hET' : 0 ≤ totalEnzyme z₀ e₀ := by rwa [totalEnzyme_def]
  have hKM : 0 ≤ michaelisConst k₁ km₁ k₂ := michaelisConst_nonneg hk₁.le hkm₁ hk₂
  have hdisc : 0 ≤ nullclineDisc (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1 :=
    nullclineDisc_nonneg hKM hET' p.1
  have hsum := nullclineMinus_add_nullclinePlus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1
  have hprod := nullclineMinus_mul_nullclinePlus hdisc
  have hkKM : k₁ * michaelisConst k₁ km₁ k₂ = km₁ + k₂ := by
    rw [michaelisConst_def]
    exact mul_div_cancel₀ (km₁ + k₂) hk₁.ne'
  rw [iazaWCField_snd]
  calc k₁ * (e₀ + p.1 - p.2) * (z₀ - p.2 - p.1) - (km₁ + k₂) * p.2
    _ = k₁ * (p.2 ^ 2 - (michaelisConst k₁ km₁ k₂ + totalEnzyme z₀ e₀) * p.2 +
          (z₀ - p.1) * (e₀ + p.1)) := by
        rw [totalEnzyme_def]
        linear_combination p.2 * hkKM
    _ = k₁ * (p.2 ^ 2 -
          (nullclineMinus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1 +
            nullclinePlus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1) * p.2 +
          nullclineMinus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1 *
            nullclinePlus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1) := by
        rw [hsum, hprod]
    _ = k₁ * (p.2 - nullclineMinus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1) *
          (p.2 - nullclinePlus (michaelisConst k₁ km₁ k₂) z₀ e₀ p.1) := by
        ring

/-- Strict separation `h^-(w) < h^+(w)` across all `w : ℝ` whenever `0 < K_M` and `0 ≤ E_T`. -/
theorem nullclineMinus_lt_nullclinePlus {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) (w : ℝ) :
    nullclineMinus K_M z₀ e₀ w < nullclinePlus K_M z₀ e₀ w := by
  have hpos : 0 < Real.sqrt (nullclineDisc K_M z₀ e₀ w) :=
    Real.sqrt_pos.mpr (nullclineDisc_pos hKM hET w)
  linarith [nullclinePlus_sub_nullclineMinus K_M z₀ e₀ w]

/-- Strict positivity of the upper nullcline `h^+(w)` for `0 < K_M` and `0 ≤ E_T`. -/
theorem nullclinePlus_pos {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) (w : ℝ) :
    0 < nullclinePlus K_M z₀ e₀ w := by
  rw [nullclinePlus_apply]
  have hsqrt : 0 ≤ Real.sqrt (nullclineDisc K_M z₀ e₀ w) := Real.sqrt_nonneg _
  linarith

/-- Zero locus of the lower nullcline `h^-(w) = 0 ↔ w = z₀ ∨ w = -e₀` for `0 < K_M` and
`0 ≤ E_T`. -/
theorem nullclineMinus_eq_zero_iff {K_M z₀ e₀ w : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) :
    nullclineMinus K_M z₀ e₀ w = 0 ↔ w = z₀ ∨ w = -e₀ := by
  have hplus_ne : nullclinePlus K_M z₀ e₀ w ≠ 0 := (nullclinePlus_pos hKM hET w).ne'
  have hprod := nullclineMinus_mul_nullclinePlus (nullclineDisc_nonneg hKM.le hET w)
  calc nullclineMinus K_M z₀ e₀ w = 0
    _ ↔ nullclineMinus K_M z₀ e₀ w * nullclinePlus K_M z₀ e₀ w = 0 :=
        ⟨fun h ↦ by rw [h, zero_mul], fun h ↦ (mul_eq_zero.mp h).resolve_right hplus_ne⟩
    _ ↔ (z₀ - w) * (e₀ + w) = 0 := by rw [hprod]
    _ ↔ w = z₀ ∨ w = -e₀ := by
        rw [mul_eq_zero]
        exact ⟨fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
          fun h ↦ h.imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)⟩

/-- Equilibrium locus characterization `iazaWCField = 0 ↔ p = x^{(1)} ∨ p = x^{(2)}` whenever
`k₁ ≠ 0` and `k₂ ≠ 0`. -/
theorem iazaWCField_eq_zero_iff {k₁ km₁ k₂ z₀ e₀ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (p : ℝ × ℝ) :
    iazaWCField k₁ km₁ k₂ z₀ e₀ p = 0 ↔ p = eqPoint1 z₀ ∨ p = eqPoint2 e₀ := by
  rcases p with ⟨w, c⟩
  rw [iazaWCField_apply, eqPoint1_def, eqPoint2_def, Prod.mk_eq_zero]
  constructor
  · rintro ⟨hw, hc⟩
    have hc0 : c = 0 := (mul_eq_zero.mp hw).resolve_left hk₂
    rw [hc0] at hc
    simp only [sub_zero, mul_zero] at hc
    have hmul : (e₀ + w) * (z₀ - w) = 0 := by
      have h' : k₁ * ((e₀ + w) * (z₀ - w)) = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hk₁
    rcases mul_eq_zero.mp hmul with he | hz
    · right; ext <;> [linarith; exact hc0]
    · left; ext <;> [linarith; exact hc0]
  · rintro (h | h)
    · injection h with hw hc
      subst hw hc
      simp
    · injection h with hw hc
      subst hw hc
      simp

/-- Planar Jacobian matrix of `iazaWCField k₁ km₁ k₂ z₀ e₀` at `p = (w, c)`. -/
def iazaJacobianWC (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else k₂)
    else (if j = 0 then k₁ * (z₀ - e₀ - 2 * p.1)
          else -k₁ * (totalEnzyme z₀ e₀ - 2 * p.2) - (km₁ + k₂))

theorem iazaJacobianWC_def (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else k₂)
        else (if j = 0 then k₁ * (z₀ - e₀ - 2 * p.1)
              else -k₁ * (totalEnzyme z₀ e₀ - 2 * p.2) - (km₁ + k₂)) := Eq.refl _

@[simp, grind =] theorem iazaJacobianWC_00 (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p 0 0 = 0 := Eq.refl _
@[simp, grind =] theorem iazaJacobianWC_01 (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p 0 1 = k₂ := Eq.refl _
@[simp, grind =] theorem iazaJacobianWC_10 (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p 1 0 = k₁ * (z₀ - e₀ - 2 * p.1) := Eq.refl _
@[simp, grind =] theorem iazaJacobianWC_11 (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p 1 1 =
      -k₁ * (totalEnzyme z₀ e₀ - 2 * p.2) - (km₁ + k₂) := Eq.refl _

/-- Smoothness (`C^∞`) of the planar vector field `iazaWCField`. -/
theorem contDiff_iazaWCField (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (iazaWCField k₁ km₁ k₂ z₀ e₀) := by
  rw [iazaWCField_def]
  fun_prop

/-- Exact Fréchet derivative `ODE.prodMatrixCLM (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p)` of
`iazaWCField` at every point `p : ℝ × ℝ`. -/
theorem hasFDerivAt_iazaWCField (k₁ km₁ k₂ z₀ e₀ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (iazaWCField k₁ km₁ k₂ z₀ e₀)
      (ODE.prodMatrixCLM (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ p)) p := by
  rw [iazaWCField_def]
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt Prod.fst fst p := fst.hasFDerivAt
  have hsnd : HasFDerivAt Prod.snd snd p := snd.hasFDerivAt
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ k₂ * q.2) (k₂ • snd) p := hsnd.const_mul k₂
  have hu : HasFDerivAt (fun q : ℝ × ℝ ↦ e₀ + q.1 - q.2) (fst - snd) p :=
    (((hasFDerivAt_const e₀ p).fun_add hfst).fun_sub hsnd).congr_fderiv (by simp)
  have hv : HasFDerivAt (fun q : ℝ × ℝ ↦ z₀ - q.2 - q.1) (-snd - fst) p :=
    (((hasFDerivAt_const z₀ p).fun_sub hsnd).fun_sub hfst).congr_fderiv (by simp)
  have hf2 := ((hu.const_mul k₁).mul hv).fun_sub (hsnd.const_mul (km₁ + k₂))
  refine (hf1.prodMk hf2).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h ↦
    Prod.ext (by simp [fst, snd]) (by simp [fst, snd, totalEnzyme_def]; ring)

/-- Jacobian trace and determinant of `iazaWCField` at `x^{(1)} = (z₀, 0)`. -/
theorem trace_and_det_iazaJacobianWC_eqPoint1 (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint1 z₀)).trace =
        -k₁ * totalEnzyme z₀ e₀ - (km₁ + k₂) ∧
      (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint1 z₀)).det =
        k₁ * k₂ * totalEnzyme z₀ e₀ := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, totalEnzyme_def]
  ring

/-- Nonnegativity of the eigenvalue discriminant `trace^2 - 4 det` at `x^{(1)} = (z₀, 0)`, with
strict positivity whenever `0 < km₁` or `k₁ E_T ≠ k₂` (confirming real negative eigenvalues). -/
theorem discriminant_iazaJacobianWC_eqPoint1 (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    let M := iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint1 z₀)
    M.trace ^ 2 - 4 * M.det =
      (k₁ * totalEnzyme z₀ e₀ - k₂) ^ 2 +
        km₁ * (km₁ + 2 * k₁ * totalEnzyme z₀ e₀ + 2 * k₂) := by
  intro M
  obtain ⟨htr, hdet⟩ := trace_and_det_iazaJacobianWC_eqPoint1 k₁ km₁ k₂ z₀ e₀
  rw [htr, hdet]
  ring

/-- Local asymptotic stability of the physical equilibrium `x^{(1)} = (z₀, 0)` for `0 < k₁`,
`0 ≤ km₁`, `0 < k₂`, and `0 < E_T`. -/
theorem isLocallyAsymptoticallyStable_eqPoint1 {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (hET : 0 < totalEnzyme z₀ e₀) :
    ODE.IsLocallyAsymptoticallyStable (iazaWCField k₁ km₁ k₂ z₀ e₀) (eqPoint1 z₀) := by
  obtain ⟨htr, hdet⟩ := trace_and_det_iazaJacobianWC_eqPoint1 k₁ km₁ k₂ z₀ e₀
  have hf0 : iazaWCField k₁ km₁ k₂ z₀ e₀ (eqPoint1 z₀) = 0 :=
    (iazaWCField_eq_zero_iff hk₁.ne' hk₂.ne' (eqPoint1 z₀)).mpr (Or.inl rfl)
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0
    (hasFDerivAt_iazaWCField k₁ km₁ k₂ z₀ e₀ (eqPoint1 z₀)) ?_ ?_
  · rw [htr]
    nlinarith
  · rw [hdet]
    positivity

/-- Stable-node real eigenvalue characterization at `x^{(1)} = (z₀, 0)` whenever `0 < km₁` or
`k₁ E_T ≠ k₂`. -/
theorem charpoly_iazaJacobianWC_eqPoint1_stableNode {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (hET : 0 < totalEnzyme z₀ e₀)
    (hnode : 0 < km₁ ∨ k₁ * totalEnzyme z₀ e₀ ≠ k₂) :
    let M := iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint1 z₀)
    ∃ r₁ r₂ : ℝ, r₂ < r₁ ∧ r₁ < 0 ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  intro M
  obtain ⟨htr_eq, hdet_eq⟩ := trace_and_det_iazaJacobianWC_eqPoint1 k₁ km₁ k₂ z₀ e₀
  have htr : M.trace < 0 := by rw [htr_eq]; nlinarith
  have hdet : 0 < M.det := by rw [hdet_eq]; positivity
  have hdisc : 4 * M.det < M.trace ^ 2 := by
    have hd := discriminant_iazaJacobianWC_eqPoint1 k₁ km₁ k₂ z₀ e₀
    dsimp only at hd
    rcases hnode with hpos | hne
    · have hterm : 0 < km₁ * (km₁ + 2 * k₁ * totalEnzyme z₀ e₀ + 2 * k₂) := by positivity
      linarith [sq_nonneg (k₁ * totalEnzyme z₀ e₀ - k₂)]
    · have hsq : 0 < (k₁ * totalEnzyme z₀ e₀ - k₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hterm : 0 ≤ km₁ * (km₁ + 2 * k₁ * totalEnzyme z₀ e₀ + 2 * k₂) := by positivity
      linarith
  have hsn := ODE.charpoly_finTwo_stableNode htr hdet hdisc
  exact ⟨(M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2,
    (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2, hsn.1, hsn.2.1, hsn.2.2.2⟩

/-- Jacobian trace and determinant of `iazaWCField` at `x^{(2)} = (-e₀, 0)`. -/
theorem trace_and_det_iazaJacobianWC_eqPoint2 (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint2 e₀)).trace =
        -k₁ * totalEnzyme z₀ e₀ - (km₁ + k₂) ∧
      (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint2 e₀)).det =
        -k₁ * k₂ * totalEnzyme z₀ e₀ := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, totalEnzyme_def]
  ring

/-- Nonlinear Lyapunov instability of the nonphysical saddle equilibrium `x^{(2)} = (-e₀, 0)` for
`0 < k₁`, `0 < k₂`, and `0 < E_T`. -/
theorem not_isLyapunovStable_eqPoint2 {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hET : 0 < totalEnzyme z₀ e₀) :
    ¬ ODE.IsLyapunovStable (iazaWCField k₁ km₁ k₂ z₀ e₀) (eqPoint2 e₀) := by
  have hf0 : iazaWCField k₁ km₁ k₂ z₀ e₀ (eqPoint2 e₀) = 0 :=
    (iazaWCField_eq_zero_iff hk₁.ne' hk₂.ne' (eqPoint2 e₀)).mpr (Or.inr rfl)
  have hc1 : ContDiffAt ℝ 1 (iazaWCField k₁ km₁ k₂ z₀ e₀) (eqPoint2 e₀) :=
    ((contDiff_iazaWCField k₁ km₁ k₂ z₀ e₀).of_le (by simp)).contDiffAt
  have hdet : (iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint2 e₀)).det < 0 := by
    rw [(trace_and_det_iazaJacobianWC_eqPoint2 k₁ km₁ k₂ z₀ e₀).2]
    have hpos : 0 < k₁ * k₂ * totalEnzyme z₀ e₀ := by positivity
    linarith
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0 hc1
    (hasFDerivAt_iazaWCField k₁ km₁ k₂ z₀ e₀ (eqPoint2 e₀)) hdet

/-- Exact opposite-sign real saddle eigenvalues of the linearization at `x^{(2)} = (-e₀, 0)` for
`0 < k₁`, `0 < k₂`, and `0 < E_T`. -/
theorem charpoly_iazaJacobianWC_eqPoint2_saddle {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hET : 0 < totalEnzyme z₀ e₀) :
    let M := iazaJacobianWC k₁ km₁ k₂ z₀ e₀ (eqPoint2 e₀)
    ∃ r₁ r₂ : ℝ, r₂ < 0 ∧ 0 < r₁ ∧
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  intro M
  have hdet : M.det < 0 := by
    rw [(trace_and_det_iazaJacobianWC_eqPoint2 k₁ km₁ k₂ z₀ e₀).2]
    have hpos : 0 < k₁ * k₂ * totalEnzyme z₀ e₀ := by positivity
    linarith
  have hdisc : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
  let s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hdisc.le
  have hs_gt : |M.trace| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  let r₁ : ℝ := (M.trace + s) / 2
  let r₂ : ℝ := (M.trace - s) / 2
  refine ⟨r₁, r₂, by dsimp [r₂]; linarith [le_abs_self M.trace],
    by dsimp [r₁]; linarith [neg_le_abs M.trace], fun μ ↦ ?_⟩
  have hsum : (r₁ : ℂ) + (r₂ : ℂ) = (M.trace : ℂ) := by
    exact_mod_cast (show r₁ + r₂ = M.trace by dsimp [r₁, r₂]; ring)
  have hprod : (r₁ : ℂ) * (r₂ : ℂ) = (M.det : ℂ) := by
    exact_mod_cast (show r₁ * r₂ = M.det by
      dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hs_sq)
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two,
    show μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) by
      rw [← hsum, ← hprod]; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ## 4. Calculus of `h^-(w)` and Supremum `λ_Z` -/

private lemma hasDerivAt_nullclineDisc (K_M z₀ e₀ w : ℝ) :
    HasDerivAt (nullclineDisc K_M z₀ e₀) (-4 * (z₀ - e₀ - 2 * w)) w := by
  have hfun : nullclineDisc K_M z₀ e₀ =
      fun u ↦ K_M * (K_M + 2 * totalEnzyme z₀ e₀) + (z₀ - e₀ - 2 * u) ^ 2 :=
    funext (nullclineDisc_eq_sum_sq K_M z₀ e₀)
  rw [hfun]
  have hlin : HasDerivAt (fun u : ℝ ↦ z₀ - e₀ - 2 * u) (-2) w :=
    ((hasDerivAt_const w (z₀ - e₀)).fun_sub ((hasDerivAt_id w).const_mul 2)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun u : ℝ ↦ (z₀ - e₀ - 2 * u) ^ 2)
      ((2 : ℕ) * (z₀ - e₀ - 2 * w) ^ (2 - 1) * (-2)) w := hlin.pow 2
  exact ((hasDerivAt_const w (K_M * (K_M + 2 * totalEnzyme z₀ e₀))).fun_add hsq).congr_deriv
    (by norm_num; ring)

/-- Explicit derivative `(z₀ - e₀ - 2w) / √Δ(w)` of `nullclineMinus K_M z₀ e₀` for `0 < K_M` and
`0 ≤ E_T`. -/
theorem hasDerivAt_nullclineMinus {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) (w : ℝ) :
    HasDerivAt (nullclineMinus K_M z₀ e₀)
      ((z₀ - e₀ - 2 * w) / Real.sqrt (nullclineDisc K_M z₀ e₀ w)) w := by
  rw [nullclineMinus_def]
  have hpos : 0 < nullclineDisc K_M z₀ e₀ w := nullclineDisc_pos hKM hET w
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (nullclineDisc K_M z₀ e₀ u))
      (1 / (2 * Real.sqrt (nullclineDisc K_M z₀ e₀ w)) * (-4 * (z₀ - e₀ - 2 * w))) w :=
    (Real.hasDerivAt_sqrt hpos.ne').comp w (hasDerivAt_nullclineDisc K_M z₀ e₀ w)
  have hnum := (hasDerivAt_const w (K_M + totalEnzyme z₀ e₀)).fun_sub hsqrt
  refine (hnum.div_const 2).congr_deriv ?_
  have hsne : Real.sqrt (nullclineDisc K_M z₀ e₀ w) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsne]
  ring

/-- Unique critical point characterization `deriv (nullclineMinus K_M z₀ e₀) w = 0 ↔ w = w_T`. -/
theorem deriv_nullclineMinus_eq_zero_iff {K_M z₀ e₀ w : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) :
    deriv (nullclineMinus K_M z₀ e₀) w = 0 ↔ w = apexW z₀ e₀ := by
  rw [(hasDerivAt_nullclineMinus hKM hET w).deriv, div_eq_zero_iff]
  have hsne : Real.sqrt (nullclineDisc K_M z₀ e₀ w) ≠ 0 :=
    (Real.sqrt_pos.mpr (nullclineDisc_pos hKM hET w)).ne'
  rw [apexW_def]
  exact ⟨fun h ↦ by linarith [h.resolve_right hsne], fun h ↦ Or.inl (by linarith)⟩

/-- Pointwise global upper bound `h^-(w) ≤ h^-(w_T)` across all `w : ℝ`. -/
theorem nullclineMinus_le_apexW (K_M z₀ e₀ w : ℝ) :
    nullclineMinus K_M z₀ e₀ w ≤ nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) := by
  rw [nullclineMinus_apply, nullclineMinus_apply]
  have hle : nullclineDisc K_M z₀ e₀ (apexW z₀ e₀) ≤ nullclineDisc K_M z₀ e₀ w := by
    rw [nullclineDisc_eq_sum_sq, nullclineDisc_eq_sum_sq, apexW_def]
    have h0 : (z₀ - e₀ - 2 * ((z₀ - e₀) / 2)) ^ 2 = 0 := by ring
    linarith [sq_nonneg (z₀ - e₀ - 2 * w)]
  linarith [Real.sqrt_le_sqrt hle]

/-- When `e₀ ≤ z₀`, `h^-(w) ≤ λ_Z` globally for all `w : ℝ`, attained at `w_T ∈ [0, z₀]` when
`0 ≤ e₀`. -/
theorem nullclineMinus_le_maxComplex_of_le {K_M z₀ e₀ : ℝ} (hle : e₀ ≤ z₀) :
    (∀ w : ℝ, nullclineMinus K_M z₀ e₀ w ≤ maxComplex K_M z₀ e₀) ∧
      nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) = maxComplex K_M z₀ e₀ ∧
      (0 ≤ e₀ → apexW z₀ e₀ ∈ Icc 0 z₀) := by
  rw [maxComplex_of_le hle]
  refine ⟨nullclineMinus_le_apexW K_M z₀ e₀, rfl, fun he₀ ↦ ?_⟩
  rw [apexW_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict antitonicity of `h^-(w)` on `[0, z₀]` and attainment of `λ_Z = h^-(0)` at `w = 0` when
`z₀ < e₀`, `0 ≤ K_M`, and `0 ≤ E_T`. -/
theorem strictAntiOn_nullclineMinus_Icc {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) (hlt : z₀ < e₀) :
    StrictAntiOn (nullclineMinus K_M z₀ e₀) (Icc 0 z₀) ∧
      (∀ w ∈ Icc 0 z₀, nullclineMinus K_M z₀ e₀ w ≤ maxComplex K_M z₀ e₀) ∧
      nullclineMinus K_M z₀ e₀ 0 = maxComplex K_M z₀ e₀ := by
  have hanti : StrictAntiOn (nullclineMinus K_M z₀ e₀) (Icc 0 z₀) := by
    intro w₁ hw₁ w₂ hw₂ hw12
    rw [nullclineMinus_apply, nullclineMinus_apply]
    have hsq_lt : (z₀ - e₀ - 2 * w₁) ^ 2 < (z₀ - e₀ - 2 * w₂) ^ 2 := by
      nlinarith [hw₁.1]
    have hdisc_lt : nullclineDisc K_M z₀ e₀ w₁ < nullclineDisc K_M z₀ e₀ w₂ := by
      rw [nullclineDisc_eq_sum_sq, nullclineDisc_eq_sum_sq]
      linarith
    have hsqrt_lt :
        Real.sqrt (nullclineDisc K_M z₀ e₀ w₁) < Real.sqrt (nullclineDisc K_M z₀ e₀ w₂) :=
      Real.sqrt_lt_sqrt (nullclineDisc_nonneg hKM hET w₁) hdisc_lt
    linarith
  rw [maxComplex_of_lt hlt]
  refine ⟨hanti, fun w hw ↦ ?_, rfl⟩
  rcases hw.1.eq_or_lt with rfl | hw_pos
  · exact le_rfl
  · exact (hanti ⟨le_rfl, hw.1.trans hw.2⟩ hw hw_pos).le

/-- Nonnegativity of `h^-(w)` on `[0, z₀]` whenever `0 ≤ K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem nullclineMinus_nonneg_on_Icc {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {w : ℝ} (hw : w ∈ Icc 0 z₀) :
    0 ≤ nullclineMinus K_M z₀ e₀ w := by
  rw [nullclineMinus_apply]
  have hprod_nn : 0 ≤ (z₀ - w) * (e₀ + w) :=
    mul_nonneg (by linarith [hw.2]) (by linarith [hw.1])
  have hdisc_le : nullclineDisc K_M z₀ e₀ w ≤ (K_M + totalEnzyme z₀ e₀) ^ 2 := by
    rw [nullclineDisc_apply]
    linarith
  have hsum_nn : 0 ≤ K_M + totalEnzyme z₀ e₀ := add_nonneg hKM (totalEnzyme_nonneg hz₀ he₀)
  have hsqrt_le : Real.sqrt (nullclineDisc K_M z₀ e₀ w) ≤ K_M + totalEnzyme z₀ e₀ :=
    (Real.sqrt_le_sqrt hdisc_le).trans_eq (Real.sqrt_sq hsum_nn)
  linarith

/-- Upper bound `λ_Z ≤ E_T / 2` whenever `0 ≤ K_M`, `0 ≤ z₀`, and `0 ≤ e₀` (with `λ_Z ≤ z₀` when
`z₀ < e₀`). -/
theorem maxComplex_le_half_totalEnzyme {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    maxComplex K_M z₀ e₀ ≤ totalEnzyme z₀ e₀ / 2 ∧
      (z₀ < e₀ → maxComplex K_M z₀ e₀ ≤ z₀) := by
  have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ he₀
  have hlt_case : z₀ < e₀ → maxComplex K_M z₀ e₀ ≤ z₀ := fun hlt ↦ by
    rw [maxComplex_of_lt hlt, nullclineMinus_zero, muParam_def, totalEnzyme_def]
    have hsq : (K_M + e₀ - z₀) ^ 2 ≤ (K_M + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀ := by nlinarith
    have hpos : 0 ≤ K_M + e₀ - z₀ := by linarith
    have hsqrt : K_M + e₀ - z₀ ≤ Real.sqrt ((K_M + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀) :=
      (Real.sqrt_sq hpos).symm.trans_le (Real.sqrt_le_sqrt hsq)
    linarith
  refine ⟨?_, hlt_case⟩
  rcases le_or_gt e₀ z₀ with hle | hlt
  · rw [maxComplex_of_le hle, nullclineMinus_apexW, gammaParam_def]
    have hsq : K_M ^ 2 ≤ K_M * (K_M + 2 * totalEnzyme z₀ e₀) := by nlinarith
    have hsqrt : K_M ≤ Real.sqrt (K_M * (K_M + 2 * totalEnzyme z₀ e₀)) :=
      (Real.sqrt_sq hKM).symm.trans_le (Real.sqrt_le_sqrt hsq)
    linarith
  · exact (hlt_case hlt).trans (by rw [totalEnzyme_def]; linarith)

/-- Unified nullcline sandwich `0 ≤ h^-(w) ≤ λ_Z < h^+(w)` on `[0, z₀]` for `0 < K_M`, `0 ≤ z₀`,
and `0 ≤ e₀`. -/
theorem nullclineMinus_bounds_on_Icc {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {w : ℝ} (hw : w ∈ Icc 0 z₀) :
    0 ≤ nullclineMinus K_M z₀ e₀ w ∧
      nullclineMinus K_M z₀ e₀ w ≤ maxComplex K_M z₀ e₀ ∧
      maxComplex K_M z₀ e₀ < nullclinePlus K_M z₀ e₀ w := by
  have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ he₀
  refine ⟨nullclineMinus_nonneg_on_Icc hKM.le hz₀ he₀ hw, ?_, ?_⟩
  · rcases le_or_gt e₀ z₀ with hle | hlt
    · exact (nullclineMinus_le_maxComplex_of_le hle).1 w
    · exact (strictAntiOn_nullclineMinus_Icc hKM.le hET hlt).2.1 w hw
  · have hmax := (maxComplex_le_half_totalEnzyme hKM.le hz₀ he₀).1
    rw [nullclinePlus_apply]
    have hsqrt : 0 ≤ Real.sqrt (nullclineDisc K_M z₀ e₀ w) := Real.sqrt_nonneg _
    linarith

/-! ## 5. Compactness, Positive Invariance, and Global Well-Posedness on `Λ` and `Λ*` -/

/-- Equivalent four-inequality characterization of `invariantRegionLambda`, showing that
`c ≤ E_T / 2` follows automatically from `c ≤ e₀ + w` and `c ≤ z₀ - w`. -/
theorem mem_invariantRegionLambda_iff_nonneg4D {z₀ e₀ : ℝ} {p : ℝ × ℝ} :
    p ∈ invariantRegionLambda z₀ e₀ ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ e₀ + p.1 ∧ p.2 ≤ z₀ - p.1 := by
  rw [mem_invariantRegionLambda_iff, totalEnzyme_def]
  exact ⟨fun ⟨h1, h2, _, h4, h5⟩ ↦ ⟨h1, h2, h4, h5⟩,
    fun ⟨h1, h2, h4, h5⟩ ↦ ⟨h1, h2, by linarith, h4, h5⟩⟩

private lemma isClosed_invariantRegionLambda (z₀ e₀ : ℝ) :
    IsClosed (invariantRegionLambda z₀ e₀) := by
  rw [invariantRegionLambda_def]
  exact (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_const continuous_snd).inter <|
      (isClosed_le continuous_snd continuous_const).inter <|
        (isClosed_le continuous_snd (continuous_const.add continuous_fst)).inter
          (isClosed_le continuous_snd (continuous_const.sub continuous_fst))

/-- The stoichiometric region `Λ` is compact in `ℝ × ℝ`. -/
theorem isCompact_invariantRegionLambda (z₀ e₀ : ℝ) :
    IsCompact (invariantRegionLambda z₀ e₀) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := z₀) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := totalEnzyme z₀ e₀ / 2))).of_isClosed_subset
    (isClosed_invariantRegionLambda z₀ e₀) ?_
  intro p hp
  rw [mem_invariantRegionLambda_iff] at hp
  exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, hp.2.2.1⟩⟩

/-- The stoichiometric region `Λ` is convex over `ℝ`. -/
theorem convex_invariantRegionLambda (z₀ e₀ : ℝ) :
    Convex ℝ (invariantRegionLambda z₀ e₀) := by
  intro p hp q hq a b ha hb hab
  rw [mem_invariantRegionLambda_iff] at hp hq ⊢
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq5⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · calc a * p.2 + b * q.2
      _ ≤ a * (totalEnzyme z₀ e₀ / 2) + b * (totalEnzyme z₀ e₀ / 2) := by nlinarith
      _ = (a + b) * (totalEnzyme z₀ e₀ / 2) := by ring
      _ = totalEnzyme z₀ e₀ / 2 := by rw [hab, one_mul]
  · calc a * p.2 + b * q.2
      _ ≤ a * (e₀ + p.1) + b * (e₀ + q.1) := by nlinarith
      _ = (a + b) * e₀ + (a * p.1 + b * q.1) := by ring
      _ = e₀ + (a * p.1 + b * q.1) := by rw [hab, one_mul]
  · calc a * p.2 + b * q.2
      _ ≤ a * (z₀ - p.1) + b * (z₀ - q.1) := by nlinarith
      _ = (a + b) * z₀ - (a * p.1 + b * q.1) := by ring
      _ = z₀ - (a * p.1 + b * q.1) := by rw [hab, one_mul]

/-- Experimental initial state `(0, 0)` belongs to `Λ` whenever `0 ≤ z₀` and `0 ≤ e₀`. -/
theorem zero_mem_invariantRegionLambda {z₀ e₀ : ℝ} (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    ((0, 0) : ℝ × ℝ) ∈ invariantRegionLambda z₀ e₀ := by
  rw [mem_invariantRegionLambda_iff_nonneg4D]
  exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩

/-- The refined region `Λ*` is compact in `ℝ × ℝ`. -/
theorem isCompact_invariantRegionLambdaStar (K_M z₀ e₀ : ℝ) :
    IsCompact (invariantRegionLambdaStar K_M z₀ e₀) := by
  refine (isCompact_invariantRegionLambda z₀ e₀).of_isClosed_subset ?_
    (invariantRegionLambdaStar_subset_lambda K_M z₀ e₀)
  rw [invariantRegionLambdaStar_def]
  exact (isClosed_invariantRegionLambda z₀ e₀).inter (isClosed_le continuous_snd continuous_const)

/-- The refined region `Λ*` is convex over `ℝ`. -/
theorem convex_invariantRegionLambdaStar (K_M z₀ e₀ : ℝ) :
    Convex ℝ (invariantRegionLambdaStar K_M z₀ e₀) := by
  rw [invariantRegionLambdaStar_def]
  refine (convex_invariantRegionLambda z₀ e₀).inter ?_
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  calc a * p.2 + b * q.2
    _ ≤ a * maxComplex K_M z₀ e₀ + b * maxComplex K_M z₀ e₀ := by nlinarith
    _ = (a + b) * maxComplex K_M z₀ e₀ := by ring
    _ = maxComplex K_M z₀ e₀ := by rw [hab, one_mul]

/-- Experimental initial state `(0, 0)` belongs to `Λ*` whenever `0 ≤ K_M`, `0 ≤ z₀`, and
`0 ≤ e₀`. -/
theorem zero_mem_invariantRegionLambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    ((0, 0) : ℝ × ℝ) ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
  rw [mem_invariantRegionLambdaStar_iff]
  refine ⟨zero_mem_invariantRegionLambda hz₀ he₀, ?_⟩
  rcases le_or_gt e₀ z₀ with hle | hlt
  · exact (nullclineMinus_nonneg_on_Icc hKM hz₀ he₀ ⟨le_rfl, hz₀⟩).trans
      ((nullclineMinus_le_maxComplex_of_le hle).1 0)
  · rw [maxComplex_of_lt hlt]
    exact nullclineMinus_nonneg_on_Icc hKM hz₀ he₀ ⟨le_rfl, hz₀⟩

/-- Apex witness `(w_T, λ_Z) ∈ Λ*` whenever `0 ≤ K_M` and `0 ≤ e₀ ≤ z₀`. -/
theorem apex_mem_invariantRegionLambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (he₀ : 0 ≤ e₀) (hle : e₀ ≤ z₀) :
    (apexW z₀ e₀, maxComplex K_M z₀ e₀) ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
  have hz₀ : 0 ≤ z₀ := he₀.trans hle
  have hmax_le := (maxComplex_le_half_totalEnzyme hKM hz₀ he₀).1
  have hapex : apexW z₀ e₀ ∈ Icc 0 z₀ :=
    (nullclineMinus_le_maxComplex_of_le (K_M := K_M) hle).2.2 he₀
  have hmax_nn : 0 ≤ maxComplex K_M z₀ e₀ := by
    rw [maxComplex_of_le hle]
    exact nullclineMinus_nonneg_on_Icc hKM hz₀ he₀ hapex
  rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff_nonneg4D]
  refine ⟨⟨hapex.1, hmax_nn, ?_, ?_⟩, le_rfl⟩
  · dsimp only; rw [apexW_def]; rw [totalEnzyme_def] at hmax_le; linarith
  · dsimp only; rw [apexW_def]; rw [totalEnzyme_def] at hmax_le; linarith

/-- Boundary witness `(0, λ_Z) ∈ Λ*` whenever `0 ≤ K_M` and `0 ≤ z₀ < e₀`. -/
theorem zero_maxComplex_mem_invariantRegionLambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (hlt : z₀ < e₀) :
    (0, maxComplex K_M z₀ e₀) ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
  have he₀ : 0 ≤ e₀ := hz₀.trans hlt.le
  have hmax_z₀ := (maxComplex_le_half_totalEnzyme hKM hz₀ he₀).2 hlt
  have hmax_nn : 0 ≤ maxComplex K_M z₀ e₀ := by
    rw [maxComplex_of_lt hlt]
    exact nullclineMinus_nonneg_on_Icc hKM hz₀ he₀ ⟨le_rfl, hz₀⟩
  rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff_nonneg4D]
  exact ⟨⟨le_rfl, hmax_nn, by dsimp only; linarith, by dsimp only; linarith⟩, le_rfl⟩

private lemma localForwardODESol_mem_lambda {k₁ km₁ k₂ z₀ e₀ T : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ invariantRegionLambda z₀ e₀) {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ T γ) :
    ∀ t ∈ Icc 0 T, γ t ∈ invariantRegionLambda z₀ e₀ := by
  have hx := (isLocalForwardODESol_iazaWC_iff_lift4D k₁ km₁ k₂ z₀ e₀ T p₀ γ).mp hγ
  have hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun r ↦ liftWCTo4D z₀ e₀ (γ r))
        ((iazaNetwork k₁ km₁ k₂).massActionDrift (liftWCTo4D z₀ e₀ (γ t))) t := by
    intro t ht
    rw [massActionDrift_iazaNetwork]
    exact hx.hasDerivAt ht
  have hx0 : ∀ s : IAZASpecies, 0 ≤ liftWCTo4D z₀ e₀ (γ 0) s := by
    rw [hγ.apply_zero]
    rw [mem_invariantRegionLambda_iff_nonneg4D] at hp₀
    intro s
    cases s <;> simp <;> linarith
  have hnn := (iazaNetwork k₁ km₁ k₂).nonneg_along_trajectory_of_hasDerivAt
    (hasNonnegRates_iazaNetwork hk₁ hkm₁ hk₂) hx.continuousOn hx_deriv hx0
  intro t ht
  rw [mem_invariantRegionLambda_iff_nonneg4D]
  exact ⟨by simpa using hnn t ht .w, by simpa using hnn t ht .c,
    by have h := hnn t ht .e; simp at h; linarith,
    by have h := hnn t ht .z; simp at h; linarith⟩

/-- Positive invariance of the stoichiometric polygon `Λ` under `iazaWCField` for all nonnegative
rates `0 ≤ k₁, 0 ≤ km₁, 0 ≤ k₂`. -/
theorem isPositivelyInvariant_lambda {k₁ km₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (z₀ e₀ : ℝ) :
    ODE.IsPositivelyInvariant (iazaWCField k₁ km₁ k₂ z₀ e₀) (invariantRegionLambda z₀ e₀) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro γ hγ hp₀ t ht
  exact localForwardODESol_mem_lambda hk₁ hkm₁ hk₂ hp₀ (hγ.restrict_Icc ht) t ⟨ht, le_rfl⟩

private lemma localForwardODESol_mem_lambdaStar {k₁ km₁ k₂ z₀ e₀ T : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {γ : ℝ → ℝ × ℝ}
    (hγ : ODE.IsLocalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ T γ) :
    ∀ t ∈ Icc 0 T, γ t ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀ := by
  rw [mem_invariantRegionLambdaStar_iff] at hp₀
  set K_M := michaelisConst k₁ km₁ k₂ with hKM_def
  have hlam : ∀ t ∈ Icc 0 T, γ t ∈ invariantRegionLambda z₀ e₀ :=
    localForwardODESol_mem_lambda hk₁.le hkm₁ hk₂ hp₀.1 hγ
  intro t ht
  rw [mem_invariantRegionLambdaStar_iff]
  refine ⟨hlam t ht, ?_⟩
  rcases (add_nonneg hkm₁ hk₂).eq_or_lt with hsum0 | hsum_pos
  · have hKM0 : K_M = 0 := by rw [hKM_def, michaelisConst_def, ← hsum0, zero_div]
    rw [hKM0]
    have hmem := hlam t ht
    rw [mem_invariantRegionLambda_iff] at hmem
    rcases le_or_gt e₀ z₀ with hle | hlt
    · rw [maxComplex_of_le hle, nullclineMinus_apexW, gammaParam_def]
      simp [hmem.2.2.1]
    · rw [maxComplex_of_lt hlt, nullclineMinus_zero, muParam_def, totalEnzyme_def]
      have hsq : (0 + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀ = (e₀ - z₀) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      linarith [hmem.1, hmem.2.2.2.2]
  · have hKM_pos : 0 < K_M := by rw [hKM_def]; exact michaelisConst_pos hk₁ hsum_pos
    rcases hγ.nonneg.eq_or_lt with rfl | hT_pos
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hγ.apply_zero]
      exact hp₀.2
    · have hIco : ∀ s ∈ Ico 0 T, (γ s).2 ≤ maxComplex K_M z₀ e₀ := by
        refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt
          ((continuous_snd.comp_continuousOn hγ.continuousOn).mono Ico_subset_Icc_self)
          (fun s hs ↦ (hγ.hasDerivWithinAt_Ici hs).snd)
          (by rw [hγ.apply_zero]; exact hp₀.2) ?_
        intro s hs hgt
        have hs_lam := hlam s (Ico_subset_Icc_self hs)
        rw [mem_invariantRegionLambda_iff] at hs_lam
        have hw_Icc : (γ s).1 ∈ Icc 0 z₀ := ⟨hs_lam.1, by linarith [hs_lam.2.1, hs_lam.2.2.2.2]⟩
        have hbds := nullclineMinus_bounds_on_Icc hKM_pos hz₀ he₀ hw_Icc
        have hc_gt_minus : nullclineMinus K_M z₀ e₀ (γ s).1 < (γ s).2 := hbds.2.1.trans_lt hgt
        have hc_lt_plus : (γ s).2 < nullclinePlus K_M z₀ e₀ (γ s).1 := by
          rw [nullclinePlus_apply]
          have hsqrt : 0 ≤ Real.sqrt (nullclineDisc K_M z₀ e₀ (γ s).1) := Real.sqrt_nonneg _
          linarith [hs_lam.2.2.1]
        rw [iazaWCField_snd_eq_mul_nullclines hk₁ hkm₁ hk₂ (by linarith), ← hKM_def]
        have hf1 : 0 < k₁ * ((γ s).2 - nullclineMinus K_M z₀ e₀ (γ s).1) :=
          mul_pos hk₁ (sub_pos.mpr hc_gt_minus)
        exact mul_nonpos_of_nonneg_of_nonpos hf1.le (sub_nonpos.mpr hc_lt_plus.le)
      rcases ht.2.lt_or_eq with hltT | rfl
      · exact hIco t ⟨ht.1, hltT⟩
      · have hcont : Tendsto (fun s ↦ (γ s).2) (𝓝[<] t) (𝓝 (γ t).2) :=
          ((continuous_snd.comp_continuousOn hγ.continuousOn) t ⟨hT_pos.le, le_rfl⟩).mono_left
            (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hT_pos)
              fun s hs ↦ ⟨hs.1.le, hs.2.le⟩))
        exact le_of_tendsto hcont
          (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hIco s ⟨hs.1.le, hs.2⟩)

/-- Positive invariance of the refined region `Λ*` under `iazaWCField` for `0 < k₁`, `0 ≤ km₁`,
`0 ≤ k₂`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem isPositivelyInvariant_lambdaStar {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    ODE.IsPositivelyInvariant (iazaWCField k₁ km₁ k₂ z₀ e₀)
      (invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro γ hγ hp₀ t ht
  exact localForwardODESol_mem_lambdaStar hk₁ hkm₁ hk₂ hz₀ he₀ hp₀
    (hγ.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Global forward existence, uniqueness, and confinement in `Λ` for every initial condition
`p₀ ∈ Λ`. -/
theorem existsUnique_globalForwardODESol_lambda {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ invariantRegionLambda z₀ e₀) :
    ∃ γ : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ γ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ invariantRegionLambda z₀ e₀) ∧
      ∀ δ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ δ →
          EqOn δ γ (Ici 0) := by
  have hlip : LocallyLipschitzOn univ (iazaWCField k₁ km₁ k₂ z₀ e₀) :=
    (((contDiff_iazaWCField k₁ km₁ k₂ z₀ e₀).of_le (by simp)).locallyLipschitz).locallyLipschitzOn
  exact ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ hlip
    (isCompact_invariantRegionLambda z₀ e₀) (subset_univ _) hp₀
    (fun _ _ _ hγ ↦ localForwardODESol_mem_lambda hk₁ hkm₁ hk₂ hp₀ hγ)

/-- Global forward existence, uniqueness, and confinement in `Λ*` for every initial condition
`p₀ ∈ Λ*`. -/
theorem existsUnique_globalForwardODESol_lambdaStar {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀) :
    ∃ γ : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ γ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀) ∧
      ∀ δ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ δ →
          EqOn δ γ (Ici 0) := by
  have hlip : LocallyLipschitzOn univ (iazaWCField k₁ km₁ k₂ z₀ e₀) :=
    (((contDiff_iazaWCField k₁ km₁ k₂ z₀ e₀).of_le (by simp)).locallyLipschitz).locallyLipschitzOn
  exact ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ hlip
    (isCompact_invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀) (subset_univ _) hp₀
    (fun _ _ _ hγ ↦ localForwardODESol_mem_lambdaStar hk₁ hkm₁ hk₂ hz₀ he₀ hp₀ hγ)

/-! ## 6. Classical Quasi-Steady-State Reductions -/

/-- In `(z, c)` coordinates, the complex rate vanishes iff `c = classicalComplexQSS K_M E_T z`
whenever `k₁ ≠ 0` and `K_M + 2z ≠ 0`. -/
theorem iazaZCField_snd_eq_zero_iff {k₁ km₁ k₂ E_T z c : ℝ}
    (hk₁ : k₁ ≠ 0) (hden : michaelisConst k₁ km₁ k₂ + 2 * z ≠ 0) :
    (iazaZCField k₁ km₁ k₂ E_T (z, c)).2 = 0 ↔
      c = classicalComplexQSS (michaelisConst k₁ km₁ k₂) E_T z := by
  rw [iazaZCField_snd, classicalComplexQSS_apply]
  have hcoeff : km₁ + k₂ + 2 * k₁ * z = k₁ * (michaelisConst k₁ km₁ k₂ + 2 * z) := by
    rw [michaelisConst_def]
    field_simp [hk₁]
  rw [hcoeff]
  constructor
  · intro h
    have heq : c * (k₁ * (michaelisConst k₁ km₁ k₂ + 2 * z)) = k₁ * ((E_T - z) * z) := by linarith
    rw [eq_div_iff hden]
    exact mul_left_cancel₀ hk₁ (by linear_combination heq)
  · intro hc
    rw [hc]
    have hmul : (michaelisConst k₁ km₁ k₂ + 2 * z) *
        ((E_T - z) * z / (michaelisConst k₁ km₁ k₂ + 2 * z)) = (E_T - z) * z :=
      mul_div_cancel₀ ((E_T - z) * z) hden
    linear_combination -k₁ * hmul

/-- Substituting `c = classicalComplexQSS K_M E_T z` into the `z`-component of `iazaZCField`
yields `classicalZQSSA k₂ K_M E_T z` whenever `k₁ ≠ 0` and `K_M + 2z ≠ 0`. -/
theorem iazaZCField_fst_classicalComplexQSS {k₁ km₁ k₂ E_T z : ℝ}
    (hk₁ : k₁ ≠ 0) (hden : michaelisConst k₁ km₁ k₂ + 2 * z ≠ 0) :
    (iazaZCField k₁ km₁ k₂ E_T
        (z, classicalComplexQSS (michaelisConst k₁ km₁ k₂) E_T z)).1 =
      classicalZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z := by
  have hsnd0 : (iazaZCField k₁ km₁ k₂ E_T
      (z, classicalComplexQSS (michaelisConst k₁ km₁ k₂) E_T z)).2 = 0 :=
    (iazaZCField_snd_eq_zero_iff hk₁ hden).mpr rfl
  have hsum : (iazaZCField k₁ km₁ k₂ E_T
      (z, classicalComplexQSS (michaelisConst k₁ km₁ k₂) E_T z)).1 +
    (iazaZCField k₁ km₁ k₂ E_T
      (z, classicalComplexQSS (michaelisConst k₁ km₁ k₂) E_T z)).2 =
      -k₂ * classicalComplexQSS (michaelisConst k₁ km₁ k₂) E_T z := by
    simp [iazaZCField_fst, iazaZCField_snd]
    ring
  rw [hsnd0, add_zero] at hsum
  rw [hsum, classicalComplexQSS_apply, classicalZQSSA_apply]
  ring

/-- Along the lower nullcline `c = h^-(w; K_M)`, the `w`-component of `iazaWCField` coincides
identically with `classicalWQSSA`. -/
theorem iazaWCField_fst_nullclineMinus (k₁ km₁ k₂ z₀ e₀ w : ℝ) :
    (iazaWCField k₁ km₁ k₂ z₀ e₀ (w, nullclineMinus (michaelisConst k₁ km₁ k₂) z₀ e₀ w)).1 =
      classicalWQSSA k₂ (michaelisConst k₁ km₁ k₂) z₀ e₀ w := by
  rw [iazaWCField_fst, classicalWQSSA_apply]

/-- Along the lower nullcline `c = h^-(w; K_M)`, the `c`-component of `iazaWCField` vanishes
identically whenever `0 < k₁`, `0 ≤ km₁`, `0 ≤ k₂`, and `0 ≤ z₀ + e₀`. -/
theorem iazaWCField_snd_nullclineMinus {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hET : 0 ≤ z₀ + e₀) (w : ℝ) :
    (iazaWCField k₁ km₁ k₂ z₀ e₀ (w, nullclineMinus (michaelisConst k₁ km₁ k₂) z₀ e₀ w)).2 =
      0 := by
  rw [iazaWCField_snd_eq_mul_nullclines hk₁ hkm₁ hk₂ hET]
  simp

end Papers.arxiv_2109_03957
