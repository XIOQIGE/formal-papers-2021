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

public import Papers.arxiv_2109_03957.PhasePlane

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loss of Normal Hyperbolicity, Faux Canards, and Contraction to `S₁`

This module formalizes the singular layer problem at `km₁ = k₂ = 0`, transcritical stability
exchange along `S₀ = S₁ ∪ S₂`, irreversible faux Canard trajectories, equilibrium linearization,
global contraction toward `S₁` on `Λ*`, and the symmetric dimensionless slow-time rescaling for
`e₀ = z₀` in Sections 5.1 and 5.2 of Eilertsen, Tyczynska, and Schnell (`arXiv:2109.03957v2`),
verified under standard Lean axioms.

## Main declarations

- **Layer problem and transcritical stability exchange**: `iazaWCField_standard_form`,
  `layerFastDrift`, `layerEig1`, `layerEig2`, `deriv_layerFastDrift_apexW`,
  `deriv_layerFastDrift_branch1`, `deriv_layerFastDrift_branch2`, `critBranch2Repulsive`,
  `critBranch1Attracting`, `critBranch2Attracting`, `critBranch1Repulsive`,
  `prop2_layer_stability_exchange`, `critBranch1_uniform_attracting_of_lt`.
- **Faux Canard and equilibrium linearization**: `isPositivelyInvariant_critBranch1`,
  `fauxCanardTraj`, `fauxCanardCrossTime`, `fauxCanard_transcritical_traversal`,
  `irreversibleJacobianCW`, `hasFDerivAt_iazaCW_eqPoint1`, `mulVec_irreversibleJacobianCW_v1`,
  `mulVec_irreversibleJacobianCW_v2`, `irreversibleLinearSol`,
  `hasDerivAt_irreversibleLinearSol`.
- **Contraction to `S₁` and symmetric dimensionless scaling**: `branch1Error`,
  `prop3_counterexample_on_lambda`, `prop3_branch1Error_sq_le`,
  `prop3_branch1Error_sq_le_init_zero`, `epsStar`, `dimEqualWCField`,
  `isGlobalForwardODESol_iazaWC_iff_dimEqual`, `epsDagger_eq_sqrt_epsStar_div`,
  `epsDagger_le_half_sqrt_epsStar`, `tendsto_epsDagger_div_half_sqrt_epsStar`,
  `neg_epsStar_mul_log_lt_sqrt`, `fig8_timescale_ordering`.

## Source correspondence

Formalized from `sm_12-preprint.tex` (`arXiv:2109.03957v2`),
Section `\label{sec:rQSSA}`:
- Section 5.1 (`\label{reverse}`, `\label{stability}`, Proposition `\label{prop2}`,
  `\label{rQSSA}`, Figure `\label{fig6}`): layer problem, eigenvalues `λ₁(w)` and `λ₂(w)`,
  exchange of stability across `(w_T, c_T)`, and uniform attraction for `z₀ < e₀`.
- Section 5.2 (`\label{z1R}`, Proposition `\label{prop3}`, `\label{dimson}`, `\label{ORDERS}`,
  Figures `\label{rQSSApanels}` and `\label{times}`): faux Canard invariance, linearization at
  `x^{(1)}`, global `Z^2` decay on `Λ*`, and `ε*` vs `ε_‡` entry timescales.

## Formalization notes

Proposition 3 (`\label{prop3}`) states `(c, w) ∈ Λ`, whereas its proof uses `c ≤ λ_Z` (`Λ*`);
`prop3_counterexample_on_lambda` exhibits an explicit initial state `(0, 3/4) ∈ Λ \ Λ*` on which
the inequality fails, and `prop3_branch1Error_sq_le` proves the bound on `Λ*`.
-/

public section

namespace Papers.arxiv_2109_03957

open Filter Matrix Metric Real Set Topology

/-! ## Scalar Equilibrium Stability Helpers -/

private lemma hasDerivAt_exp_const_mul (a t : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ a * r) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  exact ((Real.hasDerivAt_exp (a * t)).comp t hlin).congr_deriv (mul_comm _ _)

private def scalarLiftMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then lam else 0) else (if j = 0 then 0 else -1)

private lemma hasFDerivAt_scalarLift {f : ℝ → ℝ} {c₀ lam : ℝ} (hd : HasDerivAt f lam c₀) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (f p.1, -p.2))
      (ODE.prodMatrixCLM (scalarLiftMat lam)) (c₀, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1)
      (lam • ContinuousLinearMap.fst ℝ ℝ ℝ) (c₀, 0) :=
    (hd.hasFDerivAt.comp (c₀, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [mul_comm])
  refine (h1.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.neg).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun p ↦ by simp [scalarLiftMat]

/-- Local asymptotic stability of a scalar equilibrium `f c₀ = 0` with negative derivative
`f'(c₀) < 0`. -/
theorem isLocallyAsymptoticallyStable_scalar_of_deriv_neg {f : ℝ → ℝ} {c₀ lam : ℝ}
    (hf0 : f c₀ = 0) (hd : HasDerivAt f lam c₀) (hlam : lam < 0) :
    ODE.IsLocallyAsymptoticallyStable f c₀ := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (f p.1, -p.2)
  have hF_las : ODE.IsLocallyAsymptoticallyStable F (c₀, 0) :=
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (by simp [F, hf0])
      (hasFDerivAt_scalarLift hd)
      (by simp [scalarLiftMat, Matrix.trace_fin_two]; linarith)
      (by simp [scalarLiftMat, Matrix.det_fin_two]; linarith)
  rw [ODE.isLocallyAsymptoticallyStable_iff] at hF_las ⊢
  rcases hF_las with ⟨hF_lyap, δ, hδ, hF_attr⟩
  rw [ODE.isLyapunovStable_iff] at hF_lyap ⊢
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, δ, hδ, fun x hx h0 ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, hstab⟩ := hF_lyap.2 ε hε
    refine ⟨δ₁, hδ₁, fun T hT x hx hinit t ht ↦ ?_⟩
    have hy : ODE.IsLocalForwardODESol F univ (x 0, 0) T (fun s ↦ (x s, 0)) :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx.hasDerivWithinAt hs).prodMk
        (by simpa using hasDerivWithinAt_const s (Icc 0 T) (0 : ℝ))⟩
    simpa [Prod.norm_def] using
      hstab T hT (fun s ↦ (x s, 0)) hy (by simpa [Prod.norm_def] using hinit) t ht
  · have hy : ODE.IsGlobalForwardODESol F univ (x 0, 0) (fun s ↦ (x s, 0)) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx.hasDerivWithinAt hs).prodMk
        (by simpa using hasDerivWithinAt_const s (Ici 0) (0 : ℝ))⟩
    exact (continuous_fst.tendsto (c₀, 0)).comp
      (hF_attr (fun s ↦ (x s, 0)) hy (by simpa [Prod.norm_def] using h0))

/-- Lyapunov instability of a `C¹` scalar equilibrium `f c₀ = 0` with positive derivative
`f'(c₀) > 0`. -/
theorem not_isLyapunovStable_scalar_of_deriv_pos {f : ℝ → ℝ} {c₀ lam : ℝ}
    (hf0 : f c₀ = 0) (hc1 : ContDiffAt ℝ 1 f c₀) (hd : HasDerivAt f lam c₀) (hlam : 0 < lam) :
    ¬ ODE.IsLyapunovStable f c₀ := by
  intro hstab
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (f p.1, -p.2)
  have hF0 : F (c₀, 0) = 0 := by simp [F, hf0]
  have hFc1 : ContDiffAt ℝ 1 F (c₀, 0) :=
    (hc1.comp (c₀, 0) contDiff_fst.contDiffAt).prodMk contDiff_snd.neg.contDiffAt
  apply ODE.not_isLyapunovStable_of_contDiffAt_det_neg hF0 hFc1 (hasFDerivAt_scalarLift hd)
    (by simp [scalarLiftMat, Matrix.det_fin_two]; linarith)
  rw [ODE.isLyapunovStable_iff] at hstab ⊢
  refine ⟨hF0, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hδs⟩ := hstab.2 ε hε
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun T hT y hy hinit t ht ↦ ?_⟩
  have hx1 : ODE.IsLocalForwardODESol f univ (y 0).1 T (fun s ↦ (y s).1) :=
    ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hy.hasDerivWithinAt hs).fst⟩
  have hinit1 : ‖(y 0).1 - c₀‖ < δ₁ :=
    (le_max_left _ _).trans_lt (hinit.trans_le (min_le_left _ _))
  have hinit2 : ‖(y 0).2‖ < ε := by
    have h2 : ‖(y 0).2 - 0‖ ≤ ‖y 0 - (c₀, 0)‖ := le_max_right _ _
    simpa using h2.trans_lt (hinit.trans_le (min_le_right _ _))
  have hb1 : ‖(y t).1 - c₀‖ < ε := hδs T hT (fun s ↦ (y s).1) hx1 hinit1 t ht
  have hb2 : ‖(y t).2‖ < ε := by
    have hcont : ContinuousOn (fun s ↦ ((y s).2) ^ 2) (Icc 0 t) :=
      ((continuous_snd.comp_continuousOn hy.continuousOn).pow 2).mono (Icc_subset_Icc_right ht.2)
    have hderiv : ∀ s ∈ Ico 0 t,
        HasDerivWithinAt (fun r ↦ ((y r).2) ^ 2) (-2 * ((y s).2) ^ 2) (Ici s) s := fun s hs ↦ by
      have hd2 : HasDerivWithinAt (fun r ↦ (y r).2) (-(y s).2) (Ici s) s :=
        (hy.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le ht.2⟩).snd
      exact (hd2.pow 2).congr_deriv (by ring)
    have hsq_le : ((y t).2) ^ 2 ≤ ((y 0).2) ^ 2 := by
      simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hderiv
        (fun s _ ↦ by nlinarith [sq_nonneg (y s).2]) ⟨ht.1, le_rfl⟩
    have habs : |(y t).2| ≤ |(y 0).2| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
    simpa [Real.norm_eq_abs] using habs.trans_lt (by simpa [Real.norm_eq_abs] using hinit2)
  simpa [Prod.norm_def] using max_lt hb1 hb2

/-! ## 1. The Layer Problem and Stability Exchange -/

/-- Standard-form fast/slow decomposition of `iazaWCField` under small unbinding and catalytic
rates `km₁ = ε * km₁Star` and `k₂ = ε * k₂Star`. -/
theorem iazaWCField_standard_form (k₁ ε km₁Star k₂Star z₀ e₀ w c : ℝ) :
    iazaWCField k₁ (ε * km₁Star) (ε * k₂Star) z₀ e₀ (w, c) =
      (0, k₁ * (e₀ + w - c) * (z₀ - c - w)) +
        ε • (k₂Star * c, -(km₁Star + k₂Star) * c) := by
  rw [iazaWCField_apply]
  ext <;> simp <;> ring

/-- Fast-fiber scalar drift `k₁ (e₀ + w - c) (z₀ - c - w)` of the singular layer problem at
`km₁ = k₂ = 0`. -/
def layerFastDrift (k₁ z₀ e₀ w c : ℝ) : ℝ :=
  k₁ * (e₀ + w - c) * (z₀ - c - w)

theorem layerFastDrift_def (k₁ z₀ e₀ w : ℝ) :
    layerFastDrift k₁ z₀ e₀ w = fun c ↦ k₁ * (e₀ + w - c) * (z₀ - c - w) := Eq.refl _

@[simp, grind =] theorem layerFastDrift_apply (k₁ z₀ e₀ w c : ℝ) :
    layerFastDrift k₁ z₀ e₀ w c = k₁ * (e₀ + w - c) * (z₀ - c - w) := Eq.refl _

/-- At `km₁ = k₂ = 0`, `iazaWCField` reduces to `(0, layerFastDrift k₁ z₀ e₀ w c)`. -/
theorem iazaWCField_singular_limit (k₁ z₀ e₀ w c : ℝ) :
    iazaWCField k₁ 0 0 z₀ e₀ (w, c) = (0, layerFastDrift k₁ z₀ e₀ w c) := by
  rw [iazaWCField_apply, layerFastDrift_apply]
  ext <;> simp

/-- Transverse layer eigenvalue `λ₁(w) = -k₁ (e₀ - z₀ + 2w)` along the first critical branch
`c = z₀ - w`. -/
def layerEig1 (k₁ z₀ e₀ w : ℝ) : ℝ :=
  -k₁ * (e₀ - z₀ + 2 * w)

theorem layerEig1_def (k₁ z₀ e₀ : ℝ) :
    layerEig1 k₁ z₀ e₀ = fun w ↦ -k₁ * (e₀ - z₀ + 2 * w) := Eq.refl _

@[simp, grind =] theorem layerEig1_apply (k₁ z₀ e₀ w : ℝ) :
    layerEig1 k₁ z₀ e₀ w = -k₁ * (e₀ - z₀ + 2 * w) := Eq.refl _

/-- Transverse layer eigenvalue `λ₂(w) = k₁ (e₀ - z₀ + 2w)` along the second critical branch
`c = e₀ + w`. -/
def layerEig2 (k₁ z₀ e₀ w : ℝ) : ℝ :=
  k₁ * (e₀ - z₀ + 2 * w)

theorem layerEig2_def (k₁ z₀ e₀ : ℝ) :
    layerEig2 k₁ z₀ e₀ = fun w ↦ k₁ * (e₀ - z₀ + 2 * w) := Eq.refl _

@[simp, grind =] theorem layerEig2_apply (k₁ z₀ e₀ w : ℝ) :
    layerEig2 k₁ z₀ e₀ w = k₁ * (e₀ - z₀ + 2 * w) := Eq.refl _

/-- Exact `c`-derivative `k₁ (2c - E_T)` of `layerFastDrift k₁ z₀ e₀ w` at every `c : ℝ`. -/
theorem hasDerivAt_layerFastDrift (k₁ z₀ e₀ w c : ℝ) :
    HasDerivAt (layerFastDrift k₁ z₀ e₀ w) (k₁ * (2 * c - totalEnzyme z₀ e₀)) c := by
  rw [layerFastDrift_def, totalEnzyme_def]
  have hu : HasDerivAt (fun x : ℝ ↦ e₀ + w - x) (-1) c :=
    ((hasDerivAt_const c (e₀ + w)).sub (hasDerivAt_id c)).congr_deriv (by ring)
  have hv : HasDerivAt (fun x : ℝ ↦ z₀ - x - w) (-1) c :=
    (((hasDerivAt_const c z₀).sub (hasDerivAt_id c)).sub_const w).congr_deriv (by ring)
  exact ((hu.const_mul k₁).mul hv).congr_deriv (by ring)

/-- Loss of normal hyperbolicity at the transcritical bifurcation point `(w_T, E_T / 2)`: the
transverse derivative of `layerFastDrift` vanishes identically. -/
theorem deriv_layerFastDrift_apexW (k₁ z₀ e₀ : ℝ) :
    deriv (layerFastDrift k₁ z₀ e₀ (apexW z₀ e₀)) (totalEnzyme z₀ e₀ / 2) = 0 := by
  rw [(hasDerivAt_layerFastDrift k₁ z₀ e₀ (apexW z₀ e₀) (totalEnzyme z₀ e₀ / 2)).deriv]
  ring

/-- Transverse derivative of `layerFastDrift` along `c = z₀ - w` equals `layerEig1`. -/
theorem deriv_layerFastDrift_branch1 (k₁ z₀ e₀ w : ℝ) :
    deriv (layerFastDrift k₁ z₀ e₀ w) (z₀ - w) = layerEig1 k₁ z₀ e₀ w := by
  rw [(hasDerivAt_layerFastDrift k₁ z₀ e₀ w (z₀ - w)).deriv, totalEnzyme_def, layerEig1_apply]
  ring

/-- Transverse derivative of `layerFastDrift` along `c = e₀ + w` equals `layerEig2`. -/
theorem deriv_layerFastDrift_branch2 (k₁ z₀ e₀ w : ℝ) :
    deriv (layerFastDrift k₁ z₀ e₀ w) (e₀ + w) = layerEig2 k₁ z₀ e₀ w := by
  rw [(hasDerivAt_layerFastDrift k₁ z₀ e₀ w (e₀ + w)).deriv, totalEnzyme_def, layerEig2_apply]
  ring

/-- At `km₁ = k₂ = 0`, the full planar Jacobian at `bifurcationPoint z₀ e₀` is identically zero
(a double zero eigenvalue). -/
theorem iazaJacobianWC_bifurcationPoint_singular (k₁ z₀ e₀ : ℝ) :
    iazaJacobianWC k₁ 0 0 z₀ e₀ (bifurcationPoint z₀ e₀) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, iazaJacobianWC_00, iazaJacobianWC_01,
      iazaJacobianWC_10, iazaJacobianWC_11, bifurcationPoint_fst, bifurcationPoint_snd,
      apexW_def, totalEnzyme_def, Matrix.zero_apply] <;> ring

/-- Repulsive super-apex segment `S₂^r = {(w, c) ∈ S₂ | w ≥ w_T + δ₁}` of the second critical
branch. -/
def critBranch2Repulsive (z₀ e₀ δ₁ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ critBranch2 e₀ | apexW z₀ e₀ + δ₁ ≤ p.1}

theorem critBranch2Repulsive_def (z₀ e₀ δ₁ : ℝ) :
    critBranch2Repulsive z₀ e₀ δ₁ = {p ∈ critBranch2 e₀ | apexW z₀ e₀ + δ₁ ≤ p.1} := Eq.refl _

@[simp, grind =] theorem mem_critBranch2Repulsive_iff {z₀ e₀ δ₁ : ℝ} {p : ℝ × ℝ} :
    p ∈ critBranch2Repulsive z₀ e₀ δ₁ ↔ p ∈ critBranch2 e₀ ∧ apexW z₀ e₀ + δ₁ ≤ p.1 := Iff.rfl

/-- Attracting super-apex segment `S₁^a = {(w, c) ∈ S₁ | w ≥ w_T + δ₂}` of the first critical
branch. -/
def critBranch1Attracting (z₀ e₀ δ₂ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ critBranch1 z₀ | apexW z₀ e₀ + δ₂ ≤ p.1}

theorem critBranch1Attracting_def (z₀ e₀ δ₂ : ℝ) :
    critBranch1Attracting z₀ e₀ δ₂ = {p ∈ critBranch1 z₀ | apexW z₀ e₀ + δ₂ ≤ p.1} := Eq.refl _

@[simp, grind =] theorem mem_critBranch1Attracting_iff {z₀ e₀ δ₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ critBranch1Attracting z₀ e₀ δ₂ ↔ p ∈ critBranch1 z₀ ∧ apexW z₀ e₀ + δ₂ ≤ p.1 := Iff.rfl

/-- Attracting sub-apex segment `S₂^a = {(w, c) ∈ S₂ | w ≤ w_T - δ₃}` of the second critical
branch. -/
def critBranch2Attracting (z₀ e₀ δ₃ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ critBranch2 e₀ | p.1 ≤ apexW z₀ e₀ - δ₃}

theorem critBranch2Attracting_def (z₀ e₀ δ₃ : ℝ) :
    critBranch2Attracting z₀ e₀ δ₃ = {p ∈ critBranch2 e₀ | p.1 ≤ apexW z₀ e₀ - δ₃} := Eq.refl _

@[simp, grind =] theorem mem_critBranch2Attracting_iff {z₀ e₀ δ₃ : ℝ} {p : ℝ × ℝ} :
    p ∈ critBranch2Attracting z₀ e₀ δ₃ ↔ p ∈ critBranch2 e₀ ∧ p.1 ≤ apexW z₀ e₀ - δ₃ := Iff.rfl

/-- Repulsive sub-apex segment `S₁^r = {(w, c) ∈ S₁ | w ≤ w_T - δ₄}` of the first critical
branch. -/
def critBranch1Repulsive (z₀ e₀ δ₄ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ critBranch1 z₀ | p.1 ≤ apexW z₀ e₀ - δ₄}

theorem critBranch1Repulsive_def (z₀ e₀ δ₄ : ℝ) :
    critBranch1Repulsive z₀ e₀ δ₄ = {p ∈ critBranch1 z₀ | p.1 ≤ apexW z₀ e₀ - δ₄} := Eq.refl _

@[simp, grind =] theorem mem_critBranch1Repulsive_iff {z₀ e₀ δ₄ : ℝ} {p : ℝ × ℝ} :
    p ∈ critBranch1Repulsive z₀ e₀ δ₄ ↔ p ∈ critBranch1 z₀ ∧ p.1 ≤ apexW z₀ e₀ - δ₄ := Iff.rfl

/-- When `0 ≤ e₀ ≤ z₀`, the critical branches `S₁` and `S₂` intersect uniquely at
`bifurcationPoint z₀ e₀`. -/
theorem critBranch1_inter_critBranch2_of_le {z₀ e₀ : ℝ} (he₀ : 0 ≤ e₀) (hle : e₀ ≤ z₀) :
    critBranch1 z₀ ∩ critBranch2 e₀ = {bifurcationPoint z₀ e₀} := by
  ext p
  rcases p with ⟨w, c⟩
  simp only [mem_inter_iff, mem_critBranch1_iff, mem_critBranch2_iff, mem_singleton_iff,
    bifurcationPoint_def, apexW_def, totalEnzyme_def, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, _, hc1⟩, ⟨_, _, hc2⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by linarith, by linarith, by ring⟩, ⟨by linarith, by linarith, by ring⟩⟩

private lemma layerFastDrift_branch1_eq_and_deriv {k₁ z₀ e₀ : ℝ} {p : ℝ × ℝ}
    (hpc : p.2 = z₀ - p.1) :
    layerFastDrift k₁ z₀ e₀ p.1 p.2 = 0 ∧
      HasDerivAt (layerFastDrift k₁ z₀ e₀ p.1) (layerEig1 k₁ z₀ e₀ p.1) p.2 :=
  ⟨by rw [layerFastDrift_apply, hpc]; ring, by
    rw [hpc]
    exact (hasDerivAt_layerFastDrift k₁ z₀ e₀ p.1 (z₀ - p.1)).congr_deriv
      (by rw [totalEnzyme_def, layerEig1_apply]; ring)⟩

private lemma layerFastDrift_branch2_eq_and_deriv {k₁ z₀ e₀ : ℝ} {p : ℝ × ℝ}
    (hpc : p.2 = e₀ + p.1) :
    layerFastDrift k₁ z₀ e₀ p.1 p.2 = 0 ∧
      HasDerivAt (layerFastDrift k₁ z₀ e₀ p.1) (layerEig2 k₁ z₀ e₀ p.1) p.2 :=
  ⟨by simp [hpc], by
    rw [hpc]
    exact (hasDerivAt_layerFastDrift k₁ z₀ e₀ p.1 (e₀ + p.1)).congr_deriv
      (by rw [totalEnzyme_def, layerEig2_apply]; ring)⟩

/-- Transcritical exchange of stability across `(w_T, c_T)` for `0 < k₁` and `0 ≤ e₀ < z₀`,
establishing `0 < w_T`, `S₁ ∩ S₂ = {(w_T, c_T)}`, the eigenvalue signs of `λ₁(w), λ₂(w)`, and
the nonlinear forward/backward stability of every fixed point in `S₂^r`, `S₁^a`, `S₂^a`, and
`S₁^r` under `layerFastDrift`. -/
theorem prop2_layer_stability_exchange {k₁ z₀ e₀ δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hk₁ : 0 < k₁) (he₀ : 0 ≤ e₀) (hlt : e₀ < z₀)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) (hδ₄ : 0 < δ₄) :
    0 < apexW z₀ e₀ ∧
    critBranch1 z₀ ∩ critBranch2 e₀ = {bifurcationPoint z₀ e₀} ∧
    ((∀ w, apexW z₀ e₀ < w → 0 < layerEig2 k₁ z₀ e₀ w) ∧
      ∀ p ∈ critBranch2Repulsive z₀ e₀ δ₁,
        layerFastDrift k₁ z₀ e₀ p.1 p.2 = 0 ∧
        ¬ ODE.IsLyapunovStable (layerFastDrift k₁ z₀ e₀ p.1) p.2 ∧
        ODE.IsLocallyAsymptoticallyStable (fun c ↦ -layerFastDrift k₁ z₀ e₀ p.1 c) p.2) ∧
    ((∀ w, apexW z₀ e₀ < w → layerEig1 k₁ z₀ e₀ w < 0) ∧
      ∀ p ∈ critBranch1Attracting z₀ e₀ δ₂,
        ODE.IsLocallyAsymptoticallyStable (layerFastDrift k₁ z₀ e₀ p.1) p.2) ∧
    ((∀ w, w < apexW z₀ e₀ → layerEig2 k₁ z₀ e₀ w < 0) ∧
      ∀ p ∈ critBranch2Attracting z₀ e₀ δ₃,
        ODE.IsLocallyAsymptoticallyStable (layerFastDrift k₁ z₀ e₀ p.1) p.2) ∧
    ((∀ w, w < apexW z₀ e₀ → 0 < layerEig1 k₁ z₀ e₀ w) ∧
      ∀ p ∈ critBranch1Repulsive z₀ e₀ δ₄,
        layerFastDrift k₁ z₀ e₀ p.1 p.2 = 0 ∧
        ¬ ODE.IsLyapunovStable (layerFastDrift k₁ z₀ e₀ p.1) p.2 ∧
        ODE.IsLocallyAsymptoticallyStable (fun c ↦ -layerFastDrift k₁ z₀ e₀ p.1 c) p.2) := by
  have heig2_pos : ∀ w, apexW z₀ e₀ < w → 0 < layerEig2 k₁ z₀ e₀ w := fun w hw ↦ by
    rw [layerEig2_apply]; rw [apexW_def] at hw; nlinarith
  have heig1_neg : ∀ w, apexW z₀ e₀ < w → layerEig1 k₁ z₀ e₀ w < 0 := fun w hw ↦ by
    rw [layerEig1_apply]; rw [apexW_def] at hw; nlinarith
  have heig2_neg : ∀ w, w < apexW z₀ e₀ → layerEig2 k₁ z₀ e₀ w < 0 := fun w hw ↦ by
    rw [layerEig2_apply]; rw [apexW_def] at hw; nlinarith
  have heig1_pos : ∀ w, w < apexW z₀ e₀ → 0 < layerEig1 k₁ z₀ e₀ w := fun w hw ↦ by
    rw [layerEig1_apply]; rw [apexW_def] at hw; nlinarith
  have hc1_drift : ∀ w c : ℝ, ContDiffAt ℝ 1 (layerFastDrift k₁ z₀ e₀ w) c := fun w c ↦ by
    rw [layerFastDrift_def]; fun_prop
  refine ⟨by rw [apexW_def]; linarith, critBranch1_inter_critBranch2_of_le he₀ hlt.le,
    ⟨heig2_pos, fun p hp ↦ ?_⟩, ⟨heig1_neg, fun p hp ↦ ?_⟩,
    ⟨heig2_neg, fun p hp ↦ ?_⟩, ⟨heig1_pos, fun p hp ↦ ?_⟩⟩
  · rw [mem_critBranch2Repulsive_iff, mem_critBranch2_iff] at hp
    obtain ⟨hf0, hd⟩ := layerFastDrift_branch2_eq_and_deriv (k₁ := k₁) (z₀ := z₀) hp.1.2.2
    have hpos := heig2_pos p.1 (by linarith [hp.2])
    exact ⟨hf0, not_isLyapunovStable_scalar_of_deriv_pos hf0 (hc1_drift p.1 p.2) hd hpos,
      isLocallyAsymptoticallyStable_scalar_of_deriv_neg (neg_eq_zero.mpr hf0) hd.neg
        (neg_lt_zero.mpr hpos)⟩
  · rw [mem_critBranch1Attracting_iff, mem_critBranch1_iff] at hp
    obtain ⟨hf0, hd⟩ := layerFastDrift_branch1_eq_and_deriv (k₁ := k₁) (e₀ := e₀) hp.1.2.2
    exact isLocallyAsymptoticallyStable_scalar_of_deriv_neg hf0 hd
      (heig1_neg p.1 (by linarith [hp.2]))
  · rw [mem_critBranch2Attracting_iff, mem_critBranch2_iff] at hp
    obtain ⟨hf0, hd⟩ := layerFastDrift_branch2_eq_and_deriv (k₁ := k₁) (z₀ := z₀) hp.1.2.2
    exact isLocallyAsymptoticallyStable_scalar_of_deriv_neg hf0 hd
      (heig2_neg p.1 (by linarith [hp.2]))
  · rw [mem_critBranch1Repulsive_iff, mem_critBranch1_iff] at hp
    obtain ⟨hf0, hd⟩ := layerFastDrift_branch1_eq_and_deriv (k₁ := k₁) (e₀ := e₀) hp.1.2.2
    have hpos := heig1_pos p.1 (by linarith [hp.2])
    exact ⟨hf0, not_isLyapunovStable_scalar_of_deriv_pos hf0 (hc1_drift p.1 p.2) hd hpos,
      isLocallyAsymptoticallyStable_scalar_of_deriv_neg (neg_eq_zero.mpr hf0) hd.neg
        (neg_lt_zero.mpr hpos)⟩

/-- When `0 ≤ z₀ < e₀` and `0 < k₁`, the bifurcation point lies strictly in the second quadrant,
`S₁` and `S₂` are disjoint in the first quadrant, `S₁` is uniformly attracting throughout the
first quadrant, and the slow `w`-drift along `S₁` reduces to `reverseWQSSA k₂ z₀ w`. -/
theorem critBranch1_uniform_attracting_of_lt {k₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hz₀ : 0 ≤ z₀) (hlt : z₀ < e₀) :
    (bifurcationPoint z₀ e₀).1 < 0 ∧
      0 < (bifurcationPoint z₀ e₀).2 ∧
      critBranch1 z₀ ∩ critBranch2 e₀ = ∅ ∧
      (∀ p ∈ critBranch1 z₀,
        layerEig1 k₁ z₀ e₀ p.1 < 0 ∧
        ODE.IsLocallyAsymptoticallyStable (layerFastDrift k₁ z₀ e₀ p.1) p.2 ∧
        (iazaWCField k₁ 0 k₂ z₀ e₀ p).1 = reverseWQSSA k₂ z₀ p.1) := by
  refine ⟨by rw [bifurcationPoint_fst, apexW_def]; linarith,
    by rw [bifurcationPoint_snd, totalEnzyme_def]; linarith, ?_, ?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨w, c⟩ hmem
    rw [mem_inter_iff, mem_critBranch1_iff, mem_critBranch2_iff] at hmem
    linarith [hmem.1.1, hmem.1.2.2, hmem.2.2.2]
  · intro p hp
    rw [mem_critBranch1_iff] at hp
    have heig : layerEig1 k₁ z₀ e₀ p.1 < 0 := by rw [layerEig1_apply]; nlinarith [hp.1]
    obtain ⟨hf0, hd⟩ := layerFastDrift_branch1_eq_and_deriv (k₁ := k₁) (e₀ := e₀) hp.2.2
    exact ⟨heig, isLocallyAsymptoticallyStable_scalar_of_deriv_neg hf0 hd heig, by
      rw [iazaWCField_fst, hp.2.2, reverseWQSSA_apply]⟩

/-! ## 2. Faux Canard Invariance and Equilibrium Linearization -/

/-- Closed-form irreversible faux Canard trajectory
`(z₀ - (z₀ - w₀) exp(-k₂ t), (z₀ - w₀) exp(-k₂ t))` evolving along the line `c = z₀ - w`. -/
noncomputable def fauxCanardTraj (k₂ z₀ w₀ t : ℝ) : ℝ × ℝ :=
  (z₀ - (z₀ - w₀) * Real.exp (-k₂ * t), (z₀ - w₀) * Real.exp (-k₂ * t))

theorem fauxCanardTraj_def (k₂ z₀ w₀ : ℝ) :
    fauxCanardTraj k₂ z₀ w₀ =
      fun t ↦ (z₀ - (z₀ - w₀) * Real.exp (-k₂ * t), (z₀ - w₀) * Real.exp (-k₂ * t)) :=
  Eq.refl _

@[grind =] theorem fauxCanardTraj_apply (k₂ z₀ w₀ t : ℝ) :
    fauxCanardTraj k₂ z₀ w₀ t =
      (z₀ - (z₀ - w₀) * Real.exp (-k₂ * t), (z₀ - w₀) * Real.exp (-k₂ * t)) := Eq.refl _

@[simp, grind =] theorem fauxCanardTraj_fst (k₂ z₀ w₀ t : ℝ) :
    (fauxCanardTraj k₂ z₀ w₀ t).1 = z₀ - (z₀ - w₀) * Real.exp (-k₂ * t) := Eq.refl _

@[simp, grind =] theorem fauxCanardTraj_snd (k₂ z₀ w₀ t : ℝ) :
    (fauxCanardTraj k₂ z₀ w₀ t).2 = (z₀ - w₀) * Real.exp (-k₂ * t) := Eq.refl _

@[simp] theorem fauxCanardTraj_zero (k₂ z₀ w₀ : ℝ) :
    fauxCanardTraj k₂ z₀ w₀ 0 = (w₀, z₀ - w₀) := by
  rw [fauxCanardTraj_apply]
  ext <;> simp

/-- Exact global forward ODE solution verification for `fauxCanardTraj` under the irreversible
planar field `iazaWCField k₁ 0 k₂ z₀ e₀`. -/
theorem isGlobalForwardODESol_fauxCanardTraj (k₁ k₂ z₀ e₀ w₀ : ℝ) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ
      (w₀, z₀ - w₀) (fauxCanardTraj k₂ z₀ w₀) := by
  refine ⟨fauxCanardTraj_zero k₂ z₀ w₀, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hexp := hasDerivAt_exp_const_mul (-k₂) t
  have hc : HasDerivAt (fun r ↦ (z₀ - w₀) * Real.exp (-k₂ * r))
      (-(k₂ * ((z₀ - w₀) * Real.exp (-k₂ * t)))) t :=
    (hexp.const_mul (z₀ - w₀)).congr_deriv (by ring)
  have hw : HasDerivAt (fun r ↦ z₀ - (z₀ - w₀) * Real.exp (-k₂ * r))
      (k₂ * ((z₀ - w₀) * Real.exp (-k₂ * t))) t :=
    ((hasDerivAt_const t z₀).fun_sub hc).congr_deriv (by ring)
  rw [fauxCanardTraj_def]
  refine (hw.prodMk hc).hasDerivWithinAt.congr_deriv ?_
  rw [iazaWCField_apply]
  ext
  · dsimp only
  · dsimp only; ring

/-- Positive invariance of `critBranch1 z₀` (`S₁ = C^ε`) under the irreversible reaction
`iazaWCField k₁ 0 k₂ z₀ e₀` for `0 ≤ k₂`. -/
theorem isPositivelyInvariant_critBranch1 {k₂ : ℝ} (k₁ z₀ e₀ : ℝ) (hk₂ : 0 ≤ k₂) :
    ODE.IsPositivelyInvariant (iazaWCField k₁ 0 k₂ z₀ e₀) (critBranch1 z₀) := by
  rw [ODE.isPositivelyInvariant_iff]
  intro γ hγ hp₀ t ht
  rw [mem_critBranch1_iff] at hp₀
  rcases hp₀ with ⟨hw₀, hc₀, hrel₀⟩
  have hinit_eq : γ 0 = ((γ 0).1, z₀ - (γ 0).1) := Prod.ext rfl hrel₀
  have hlip : LocallyLipschitzOn univ (iazaWCField k₁ 0 k₂ z₀ e₀) :=
    (((contDiff_iazaWCField k₁ 0 k₂ z₀ e₀).of_le (by simp)).locallyLipschitz).locallyLipschitzOn
  have hγ' : ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ
      ((γ 0).1, z₀ - (γ 0).1) γ := by
    rwa [← hinit_eq]
  have heq : γ t = fauxCanardTraj k₂ z₀ (γ 0).1 t :=
    ODE.eqOn_Ici_of_locallyLipschitzOn hlip hγ'
      (isGlobalForwardODESol_fauxCanardTraj k₁ k₂ z₀ e₀ (γ 0).1) ht
  rw [heq, mem_critBranch1_iff, fauxCanardTraj_fst, fauxCanardTraj_snd]
  have hzw_nn : 0 ≤ z₀ - (γ 0).1 := by linarith
  have hexp_le : Real.exp (-k₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod_le : (z₀ - (γ 0).1) * Real.exp (-k₂ * t) ≤ z₀ - (γ 0).1 :=
    mul_le_of_le_one_right hzw_nn hexp_le
  exact ⟨by linarith, mul_nonneg hzw_nn (Real.exp_pos _).le, by ring⟩

/-- Exact crossing time `t* = log ((z₀ - w₀) / (E_T / 2)) / k₂` at which `fauxCanardTraj` passes
through the transcritical bifurcation point `(w_T, c_T)`. -/
noncomputable def fauxCanardCrossTime (k₂ z₀ e₀ w₀ : ℝ) : ℝ :=
  Real.log ((z₀ - w₀) / (totalEnzyme z₀ e₀ / 2)) / k₂

theorem fauxCanardCrossTime_def (k₂ z₀ e₀ w₀ : ℝ) :
    fauxCanardCrossTime k₂ z₀ e₀ w₀ =
      Real.log ((z₀ - w₀) / (totalEnzyme z₀ e₀ / 2)) / k₂ := Eq.refl _

/-- Explicit faux Canard traversal: for `0 < k₂`, `0 ≤ e₀ < z₀`, and any initial peptide
concentration `w₀ ∈ [0, w_T)`, `fauxCanardTraj` starts on `S₁^r`, crosses `bifurcationPoint z₀ e₀`
at `t* = fauxCanardCrossTime k₂ z₀ e₀ w₀ > 0`, enters `S₁^a` for all `t > t*`, and converges to
`eqPoint1 z₀` as `t → ∞`. -/
theorem fauxCanard_transcritical_traversal {k₁ k₂ z₀ e₀ w₀ : ℝ}
    (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hlt : e₀ < z₀) (hw₀ : w₀ ∈ Ico 0 (apexW z₀ e₀)) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ
        (w₀, z₀ - w₀) (fauxCanardTraj k₂ z₀ w₀) ∧
      0 < apexW z₀ e₀ - w₀ ∧
      fauxCanardTraj k₂ z₀ w₀ 0 ∈ critBranch1Repulsive z₀ e₀ (apexW z₀ e₀ - w₀) ∧
      0 < fauxCanardCrossTime k₂ z₀ e₀ w₀ ∧
      fauxCanardTraj k₂ z₀ w₀ (fauxCanardCrossTime k₂ z₀ e₀ w₀) = bifurcationPoint z₀ e₀ ∧
      (∀ t > fauxCanardCrossTime k₂ z₀ e₀ w₀,
        ∃ δ > 0, fauxCanardTraj k₂ z₀ w₀ t ∈ critBranch1Attracting z₀ e₀ δ) ∧
      Tendsto (fauxCanardTraj k₂ z₀ w₀) atTop (𝓝 (eqPoint1 z₀)) := by
  rcases hw₀ with ⟨hw₀_nn, hw₀_lt⟩
  have hET2_pos : 0 < totalEnzyme z₀ e₀ / 2 := by rw [totalEnzyme_def]; linarith
  have hzw_gt : totalEnzyme z₀ e₀ / 2 < z₀ - w₀ := by
    rw [totalEnzyme_def]; rw [apexW_def] at hw₀_lt; linarith
  have hzw_pos : 0 < z₀ - w₀ := hET2_pos.trans hzw_gt
  have hratio_gt : 1 < (z₀ - w₀) / (totalEnzyme z₀ e₀ / 2) := (one_lt_div hET2_pos).mpr hzw_gt
  have htstar_pos : 0 < fauxCanardCrossTime k₂ z₀ e₀ w₀ :=
    div_pos (Real.log_pos hratio_gt) hk₂
  have hexp_tstar :
      Real.exp (-k₂ * fauxCanardCrossTime k₂ z₀ e₀ w₀) =
        (totalEnzyme z₀ e₀ / 2) / (z₀ - w₀) := by
    rw [fauxCanardCrossTime_def]
    have hmul : -k₂ * (Real.log ((z₀ - w₀) / (totalEnzyme z₀ e₀ / 2)) / k₂) =
        -Real.log ((z₀ - w₀) / (totalEnzyme z₀ e₀ / 2)) := by
      field_simp [hk₂.ne']
    rw [hmul, Real.exp_neg, Real.exp_log (zero_lt_one.trans hratio_gt), inv_div]
  refine ⟨isGlobalForwardODESol_fauxCanardTraj k₁ k₂ z₀ e₀ w₀, by linarith, ?_, htstar_pos,
    ?_, ?_, ?_⟩
  · rw [fauxCanardTraj_zero, mem_critBranch1Repulsive_iff, mem_critBranch1_iff]
    exact ⟨⟨hw₀_nn, hzw_pos.le, rfl⟩, by dsimp only; linarith⟩
  · rw [fauxCanardTraj_apply, hexp_tstar, bifurcationPoint_def, apexW_def, totalEnzyme_def]
    have hcancel : (z₀ - w₀) * ((z₀ + e₀) / 2 / (z₀ - w₀)) = (z₀ + e₀) / 2 :=
      mul_div_cancel₀ _ hzw_pos.ne'
    ext <;> dsimp only <;> linarith
  · intro t ht
    have hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ
        (fauxCanardTraj k₂ z₀ w₀ 0) (fauxCanardTraj k₂ z₀ w₀) := by
      rw [fauxCanardTraj_zero]
      exact isGlobalForwardODESol_fauxCanardTraj k₁ k₂ z₀ e₀ w₀
    have hmem_S1 : fauxCanardTraj k₂ z₀ w₀ t ∈ critBranch1 z₀ := by
      have hinv := isPositivelyInvariant_critBranch1 k₁ z₀ e₀ hk₂.le
      rw [ODE.isPositivelyInvariant_iff] at hinv
      exact hinv (fauxCanardTraj k₂ z₀ w₀) hsol
        (by rw [fauxCanardTraj_zero, mem_critBranch1_iff]; exact ⟨hw₀_nn, hzw_pos.le, rfl⟩)
        t (htstar_pos.trans ht).le
    have hexp_lt :
        Real.exp (-k₂ * t) < Real.exp (-k₂ * fauxCanardCrossTime k₂ z₀ e₀ w₀) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    rw [hexp_tstar] at hexp_lt
    have hc_lt : (z₀ - w₀) * Real.exp (-k₂ * t) < totalEnzyme z₀ e₀ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hexp_lt hzw_pos
      rwa [mul_div_cancel₀ _ hzw_pos.ne'] at hmul
    have hw_gt : apexW z₀ e₀ < (fauxCanardTraj k₂ z₀ w₀ t).1 := by
      rw [fauxCanardTraj_fst, apexW_def]
      rw [totalEnzyme_def] at hc_lt
      linarith
    refine ⟨(fauxCanardTraj k₂ z₀ w₀ t).1 - apexW z₀ e₀, sub_pos.mpr hw_gt, ?_⟩
    rw [mem_critBranch1Attracting_iff]
    exact ⟨hmem_S1, by linarith⟩
  · have hexp_zero : Tendsto (fun t ↦ Real.exp (-k₂ * t)) atTop (𝓝 0) :=
      ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (neg_lt_zero.mpr hk₂)
        fun t _ ↦ (hasDerivAt_exp_const_mul (-k₂) t).hasDerivWithinAt
    have hc_zero : Tendsto (fun t ↦ (z₀ - w₀) * Real.exp (-k₂ * t)) atTop (𝓝 0) := by
      simpa using hexp_zero.const_mul (z₀ - w₀)
    have hw_lim : Tendsto (fun t ↦ z₀ - (z₀ - w₀) * Real.exp (-k₂ * t)) atTop (𝓝 z₀) := by
      simpa using tendsto_const_nhds.sub hc_zero
    rw [fauxCanardTraj_def, eqPoint1_def]
    exact hw_lim.prodMk_nhds hc_zero

/-- Planar Jacobian matrix `DH(0, z₀)` in `(c, w)` coordinates for the irreversible IAZA reaction
with equal initial concentrations `e₀ = z₀`. -/
def irreversibleJacobianCW (k₁ k₂ e₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 * e₀ * k₁ - k₂ else -2 * e₀ * k₁)
    else (if j = 0 then k₂ else 0)

theorem irreversibleJacobianCW_def (k₁ k₂ e₀ : ℝ) :
    irreversibleJacobianCW k₁ k₂ e₀ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -2 * e₀ * k₁ - k₂ else -2 * e₀ * k₁)
        else (if j = 0 then k₂ else 0) := Eq.refl _

@[simp, grind =] theorem irreversibleJacobianCW_00 (k₁ k₂ e₀ : ℝ) :
    irreversibleJacobianCW k₁ k₂ e₀ 0 0 = -2 * e₀ * k₁ - k₂ := Eq.refl _
@[simp, grind =] theorem irreversibleJacobianCW_01 (k₁ k₂ e₀ : ℝ) :
    irreversibleJacobianCW k₁ k₂ e₀ 0 1 = -2 * e₀ * k₁ := Eq.refl _
@[simp, grind =] theorem irreversibleJacobianCW_10 (k₁ k₂ e₀ : ℝ) :
    irreversibleJacobianCW k₁ k₂ e₀ 1 0 = k₂ := Eq.refl _
@[simp, grind =] theorem irreversibleJacobianCW_11 (k₁ k₂ e₀ : ℝ) :
    irreversibleJacobianCW k₁ k₂ e₀ 1 1 = 0 := Eq.refl _

/-- Exact Fréchet derivative of the `(c, w)` irreversible vector field at `(0, e₀)` (`x^{(1)}`
with `e₀ = z₀`). -/
theorem hasFDerivAt_iazaCW_eqPoint1 (k₁ k₂ e₀ : ℝ) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦
        ((iazaWCField k₁ 0 k₂ e₀ e₀ (q.2, q.1)).2,
         (iazaWCField k₁ 0 k₂ e₀ e₀ (q.2, q.1)).1))
      (ODE.prodMatrixCLM (irreversibleJacobianCW k₁ k₂ e₀)) (0, e₀) := by
  let swapCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hcomp : HasFDerivAt
      (fun q : ℝ × ℝ ↦ swapCLM (iazaWCField k₁ 0 k₂ e₀ e₀ (swapCLM q)))
      (swapCLM.comp
        ((ODE.prodMatrixCLM (iazaJacobianWC k₁ 0 k₂ e₀ e₀ (e₀, 0))).comp swapCLM)) (0, e₀) := by
    have hmid : HasFDerivAt (iazaWCField k₁ 0 k₂ e₀ e₀)
        (ODE.prodMatrixCLM (iazaJacobianWC k₁ 0 k₂ e₀ e₀ (swapCLM (0, e₀))))
        (swapCLM (0, e₀)) :=
      hasFDerivAt_iazaWCField k₁ 0 k₂ e₀ e₀ (swapCLM (0, e₀))
    exact swapCLM.hasFDerivAt.comp (0, e₀) (hmid.comp (0, e₀) swapCLM.hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h ↦
    Prod.ext (by simp [swapCLM, totalEnzyme_def]; ring) (by simp [swapCLM])

/-- Slow eigenpair `DH(0, e₀) v₁ = -k₂ v₁` for `v₁ = [-1, 1]^T` along `S₁`. -/
theorem mulVec_irreversibleJacobianCW_v1 (k₁ k₂ e₀ : ℝ) :
    (irreversibleJacobianCW k₁ k₂ e₀).mulVec ![-1, 1] = (-k₂) • ![-1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Fast eigenpair `DH(0, e₀) v₂ = -2 k₁ e₀ v₂` for `v₂ = [-2 e₀ k₁ / k₂, 1]^T` when `k₂ ≠ 0`. -/
theorem mulVec_irreversibleJacobianCW_v2 {k₂ : ℝ} (k₁ e₀ : ℝ) (hk₂ : k₂ ≠ 0) :
    (irreversibleJacobianCW k₁ k₂ e₀).mulVec ![-2 * e₀ * k₁ / k₂, 1] =
      (-2 * k₁ * e₀) • ![-2 * e₀ * k₁ / k₂, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · field_simp [hk₂]
    ring
  · field_simp [hk₂]

/-- Closed-form general solution `β₁ e^{-k₂ t} v₁ + β₂ e^{-2 k₁ e₀ t} v₂` of the linearized
`(c, w)` ODE around `(0, e₀)`. -/
noncomputable def irreversibleLinearSol (k₁ k₂ e₀ β₁ β₂ t : ℝ) : Fin 2 → ℝ :=
  (β₁ * Real.exp (-k₂ * t)) • ![-1, 1] +
    (β₂ * Real.exp (-2 * k₁ * e₀ * t)) • ![-2 * e₀ * k₁ / k₂, 1]

theorem irreversibleLinearSol_def (k₁ k₂ e₀ β₁ β₂ : ℝ) :
    irreversibleLinearSol k₁ k₂ e₀ β₁ β₂ =
      fun t ↦ (β₁ * Real.exp (-k₂ * t)) • ![-1, 1] +
        (β₂ * Real.exp (-2 * k₁ * e₀ * t)) • ![-2 * e₀ * k₁ / k₂, 1] := Eq.refl _

@[simp, grind =] theorem irreversibleLinearSol_apply (k₁ k₂ e₀ β₁ β₂ t : ℝ) :
    irreversibleLinearSol k₁ k₂ e₀ β₁ β₂ t =
      (β₁ * Real.exp (-k₂ * t)) • ![-1, 1] +
        (β₂ * Real.exp (-2 * k₁ * e₀ * t)) • ![-2 * e₀ * k₁ / k₂, 1] := Eq.refl _

/-- Verification that `irreversibleLinearSol` solves `x'(t) = DH(0, e₀) x(t)` and admits the
slow-time representation `T = k₂ t` with eigenvalue ratio `ε_lin = k₂ / (2 k₁ e₀)`. -/
theorem hasDerivAt_irreversibleLinearSol {k₁ k₂ e₀ : ℝ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (he₀ : e₀ ≠ 0) (β₁ β₂ t : ℝ) :
    HasDerivAt (irreversibleLinearSol k₁ k₂ e₀ β₁ β₂)
        ((irreversibleJacobianCW k₁ k₂ e₀).mulVec
          (irreversibleLinearSol k₁ k₂ e₀ β₁ β₂ t)) t ∧
      irreversibleLinearSol k₁ k₂ e₀ β₁ β₂ t =
        (β₁ * Real.exp (-(k₂ * t))) • ![-1, 1] +
          (β₂ * Real.exp (-(k₂ * t) / (k₂ / (2 * k₁ * e₀)))) • ![-2 * e₀ * k₁ / k₂, 1] := by
  refine ⟨?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    have hexp1 : HasDerivAt (fun r ↦ β₁ * Real.exp (-k₂ * r))
        (-k₂ * (β₁ * Real.exp (-k₂ * t))) t :=
      ((hasDerivAt_exp_const_mul (-k₂) t).const_mul β₁).congr_deriv (by ring)
    have hexp2 : HasDerivAt (fun r ↦ β₂ * Real.exp (-2 * k₁ * e₀ * r))
        ((-2 * k₁ * e₀) * (β₂ * Real.exp (-2 * k₁ * e₀ * t))) t :=
      ((hasDerivAt_exp_const_mul (-2 * k₁ * e₀) t).const_mul β₂).congr_deriv (by ring)
    have hmul :
        (irreversibleJacobianCW k₁ k₂ e₀).mulVec (irreversibleLinearSol k₁ k₂ e₀ β₁ β₂ t) =
          (-k₂ * (β₁ * Real.exp (-k₂ * t))) • ![-1, 1] +
            ((-2 * k₁ * e₀) * (β₂ * Real.exp (-2 * k₁ * e₀ * t))) •
              ![-2 * e₀ * k₁ / k₂, 1] := by
      rw [irreversibleLinearSol_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, mulVec_irreversibleJacobianCW_v1,
        mulVec_irreversibleJacobianCW_v2 k₁ e₀ hk₂, smul_smul, smul_smul]
      ring_nf
    rw [hmul, irreversibleLinearSol_def]
    fin_cases i
    · exact ((hexp1.mul_const (-1 : ℝ)).fun_add
        (hexp2.mul_const (-2 * e₀ * k₁ / k₂))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ by simp) |>.congr_deriv (by simp)
    · exact ((hexp1.mul_const (1 : ℝ)).fun_add
        (hexp2.mul_const (1 : ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ by simp) |>.congr_deriv (by simp)
  · rw [irreversibleLinearSol_apply]
    have h1 : -k₂ * t = -(k₂ * t) := by ring
    have h2 : -2 * k₁ * e₀ * t = -(k₂ * t) / (k₂ / (2 * k₁ * e₀)) := by
      field_simp [hk₁, hk₂, he₀]
    rw [h1, h2]

/-! ## 3. Contraction Toward `S₁`, Counterexample on `Λ \ Λ*`, and `ε*` vs `ε_‡` Scaling -/

private lemma sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = b) :
    Real.sqrt b = a := by
  rw [← h, Real.sqrt_sq ha]

/-- Signed transverse deviation `Z(w, c) = c - (z₀ - w)` from the first critical branch `S₁`. -/
def branch1Error (z₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 - (z₀ - p.1)

theorem branch1Error_def (z₀ : ℝ) :
    branch1Error z₀ = fun p ↦ p.2 - (z₀ - p.1) := Eq.refl _

@[simp, grind =] theorem branch1Error_apply (z₀ : ℝ) (p : ℝ × ℝ) :
    branch1Error z₀ p = p.2 - (z₀ - p.1) := Eq.refl _

private lemma hasDerivWithinAt_branch1Error_sq {k₁ k₂ z₀ e₀ : ℝ} {γ : ℝ → ℝ × ℝ} {S : Set ℝ}
    {s : ℝ} (hd : HasDerivWithinAt γ (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)) S s) :
    HasDerivWithinAt (fun r ↦ (branch1Error z₀ (γ r)) ^ 2)
      (-2 * k₁ * (e₀ + (γ s).1 - (γ s).2) * (branch1Error z₀ (γ s)) ^ 2) S s := by
  simp only [branch1Error_apply]
  have hw : HasDerivWithinAt (fun r ↦ (γ r).1) (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).1 S s := hd.fst
  have hc : HasDerivWithinAt (fun r ↦ (γ r).2) (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).2 S s := hd.snd
  have hz : HasDerivWithinAt (fun r ↦ (γ r).2 - (z₀ - (γ r).1))
      (-k₁ * (e₀ + (γ s).1 - (γ s).2) * ((γ s).2 - (z₀ - (γ s).1))) S s :=
    (hc.fun_sub ((hasDerivWithinAt_const s S z₀).fun_sub hw)).congr_deriv
      (by rw [iazaWCField_fst, iazaWCField_snd]; ring)
  exact (hz.pow 2).congr_deriv (by ring)

/-- Strict positivity at a small positive time from vanishing at `0` with positive right-hand
derivative. -/
theorem exists_pos_of_hasDerivWithinAt_zero_pos {g : ℝ → ℝ} {d : ℝ}
    (hg0 : g 0 = 0) (hd : HasDerivWithinAt g d (Ici 0) 0) (hd_pos : 0 < d) :
    ∃ t > 0, 0 < g t := by
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff] at hd
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t :=
    hd.eventually (Ioi_mem_nhds hd_pos)
  obtain ⟨t, hslope, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht_pos' : 0 < t := ht_pos
  rw [slope_def_field, hg0, sub_zero, sub_zero] at hslope
  exact ⟨t, ht_pos', (div_pos_iff_of_pos_right ht_pos').mp hslope⟩

/-- Counterexample on `Λ \ Λ*`: at `k₁ = 1, km₁ = 0, k₂ = 1, z₀ = 1, e₀ = 1`, the initial point
`p₀ = (0, 3/4)` belongs to `invariantRegionLambda 1 1` (with `p₀ ∉ Λ*`), and the unique global
forward ODE trajectory starting at `p₀` strictly violates the `Z(t)^2` decay inequality for small
positive times. -/
theorem prop3_counterexample_on_lambda :
    ((0, 3 / 4) : ℝ × ℝ) ∈ invariantRegionLambda 1 1 ∧
      ((0, 3 / 4) : ℝ × ℝ) ∉ invariantRegionLambdaStar (michaelisConst 1 0 1) 1 1 ∧
      ∃ γ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField 1 0 1 1 1) univ (0, 3 / 4) γ ∧
        (∀ t ≥ 0, γ t ∈ invariantRegionLambda 1 1) ∧
        ∃ t > 0,
          (branch1Error 1 (γ 0)) ^ 2 *
              Real.exp ((epsDagger 1 0 1 1 1 - 1) * (1 * t) / epsDagger 1 0 1 1 1) <
            (branch1Error 1 (γ t)) ^ 2 := by
  have hp_lam : ((0, 3 / 4) : ℝ × ℝ) ∈ invariantRegionLambda 1 1 := by
    rw [mem_invariantRegionLambda_iff, totalEnzyme_def]
    norm_num
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← sqrt_eq_of_sq (a := 2) (b := 4) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi : phiParam (michaelisConst 1 0 1) 1 1 = Real.sqrt 5 := by
    rw [phiParam_of_le le_rfl, gammaParam_def, michaelisConst_def, totalEnzyme_def]
    norm_num
  have hp_not_star :
      ((0, 3 / 4) : ℝ × ℝ) ∉ invariantRegionLambdaStar (michaelisConst 1 0 1) 1 1 := by
    rw [mem_invariantRegionLambdaStar_iff]
    rintro ⟨_, hle⟩
    rw [maxComplex_eq_sub_phiParam, hphi, michaelisConst_def, totalEnzyme_def] at hle
    dsimp only at hle
    linarith
  obtain ⟨γ, hsol, hconf, _⟩ :=
    existsUnique_globalForwardODESol_lambda (by norm_num : (0 : ℝ) ≤ 1) le_rfl
      (by norm_num : (0 : ℝ) ≤ 1) hp_lam
  refine ⟨hp_lam, hp_not_star, γ, hsol, fun t ht ↦ hconf t ht, ?_⟩
  let rate : ℝ := (epsDagger 1 0 1 1 1 - 1) / epsDagger 1 0 1 1 1
  have hrate : rate = 1 - Real.sqrt 5 := by
    have heps : epsDagger 1 0 1 1 1 = 1 / Real.sqrt 5 := by
      rw [epsDagger_def, hphi]
      norm_num
    dsimp [rate]
    rw [heps]
    have hs5_ne : Real.sqrt 5 ≠ 0 := (zero_lt_two.trans hsqrt5_gt).ne'
    field_simp [hs5_ne]
  let g : ℝ → ℝ := fun t ↦
    (branch1Error 1 (γ t)) ^ 2 - (branch1Error 1 (γ 0)) ^ 2 * Real.exp (rate * t)
  have hg0 : g 0 = 0 := by simp [g]
  have hd_z : HasDerivWithinAt (fun r ↦ (branch1Error 1 (γ r)) ^ 2) (-1 / 32) (Ici 0) 0 := by
    refine (hasDerivWithinAt_branch1Error_sq (hsol.hasDerivWithinAt le_rfl)).congr_deriv ?_
    rw [hsol.apply_zero, branch1Error_apply]
    norm_num
  have hd_e : HasDerivWithinAt (fun r ↦ (branch1Error 1 (γ 0)) ^ 2 * Real.exp (rate * r))
      ((1 / 16 : ℝ) * (1 - Real.sqrt 5)) (Ici 0) 0 := by
    have he0 := ((hasDerivAt_exp_const_mul rate 0).const_mul
      ((branch1Error 1 (γ 0)) ^ 2)).hasDerivWithinAt (s := Ici 0)
    refine he0.congr_deriv ?_
    rw [hsol.apply_zero, branch1Error_apply, hrate]
    norm_num
  have hpos_d : 0 < (-1 / 32 : ℝ) - (1 / 16 : ℝ) * (1 - Real.sqrt 5) := by
    have h2s5 : (3 : ℝ) < 2 * Real.sqrt 5 := by
      have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  obtain ⟨t, ht_pos, hgt⟩ :=
    exists_pos_of_hasDerivWithinAt_zero_pos hg0 (hd_z.fun_sub hd_e) hpos_d
  refine ⟨t, ht_pos, ?_⟩
  have hgt' : (branch1Error 1 (γ 0)) ^ 2 * Real.exp (rate * t) < (branch1Error 1 (γ t)) ^ 2 :=
    sub_pos.mp hgt
  have hmul : (epsDagger 1 0 1 1 1 - 1) * (1 * t) / epsDagger 1 0 1 1 1 = rate * t := by
    dsimp [rate]; ring
  rwa [hmul]

/-- Global exponential decay of `(c - (z₀ - w))^2` along every irreversible trajectory starting in
`Λ*` when `0 ≤ z₀ ≤ e₀`, with slow-time decay rate `(ε_‡ - 1) / ε_‡ < 0`. -/
theorem prop3_branch1Error_sq_le {k₁ k₂ z₀ e₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hz₀ : 0 ≤ z₀) (hz_le : z₀ ≤ e₀)
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ 0 k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (branch1Error z₀ (γ t)) ^ 2 ≤
      (branch1Error z₀ (γ 0)) ^ 2 *
        Real.exp ((epsDagger k₁ 0 k₂ z₀ e₀ - 1) * (k₂ * t) / epsDagger k₁ 0 k₂ z₀ e₀) := by
  have he₀ : 0 ≤ e₀ := hz₀.trans hz_le
  have hinv := isPositivelyInvariant_lambdaStar hk₁ le_rfl hk₂.le hz₀ he₀
  rw [ODE.isPositivelyInvariant_iff] at hinv
  have hmem : ∀ s ≥ 0, γ s ∈ invariantRegionLambdaStar (michaelisConst k₁ 0 k₂) z₀ e₀ :=
    hinv γ hsol hinit
  set K := michaelisConst k₁ 0 k₂ with hK_def
  set φ := phiParam K z₀ e₀ with hφ_def
  have hK_pos : 0 < K := michaelisConst_pos hk₁ (by linarith)
  have hφ_gt_K : K ≤ φ := by
    rw [hφ_def, phiParam_def]
    split_ifs with hle
    · rw [gammaParam_def]
      have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ he₀
      exact (Real.sqrt_sq hK_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    · rw [muParam_def, totalEnzyme_def]
      have hsq : K ^ 2 ≤ (K + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀ := by
        have hid : (K + (z₀ + e₀)) ^ 2 - 4 * e₀ * z₀ =
            K ^ 2 + 2 * K * (z₀ + e₀) + (e₀ - z₀) ^ 2 := by ring
        rw [hid]
        nlinarith [sq_nonneg (e₀ - z₀)]
      exact (Real.sqrt_sq hK_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hφ_pos : 0 < φ := hK_pos.trans_le hφ_gt_K
  let V : ℝ → ℝ := fun s ↦ (branch1Error z₀ (γ s)) ^ 2
  let V' : ℝ → ℝ := fun s ↦ -2 * k₁ * (e₀ + (γ s).1 - (γ s).2) * V s
  have hV_cont : ContinuousOn V (Ici 0) := by
    have hc : ContinuousOn (fun s ↦ (γ s).2 - (z₀ - (γ s).1)) (Ici 0) :=
      (continuous_snd.comp_continuousOn hsol.continuousOn).sub
        (continuousOn_const.sub (continuous_fst.comp_continuousOn hsol.continuousOn))
    exact (hc.pow 2).congr fun s _ ↦ by dsimp [V]; rw [branch1Error_apply]
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_branch1Error_sq (hsol.hasDerivWithinAt_Ici hs)
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(k₁ * (φ - K)) * V s := by
    intro s hs
    have hs_mem := hmem s hs
    rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff] at hs_mem
    rcases hs_mem with ⟨⟨hw_nn, _, _, _, _⟩, hc_le⟩
    have h2e : 2 * (e₀ - maxComplex K z₀ e₀) = (e₀ - z₀) + (φ - K) := by
      rw [maxComplex_eq_sub_phiParam, ← hφ_def, totalEnzyme_def]
      ring
    have hgap : φ - K ≤ 2 * (e₀ + (γ s).1 - (γ s).2) := by linarith
    have hk_gap : k₁ * (φ - K) ≤ 2 * k₁ * (e₀ + (γ s).1 - (γ s).2) := by nlinarith
    have hVs_nn : 0 ≤ V s := sq_nonneg _
    dsimp [V']
    nlinarith
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le ht
  have hexp_eq :
      -(k₁ * (φ - K)) * (t - 0) =
        (epsDagger k₁ 0 k₂ z₀ e₀ - 1) * (k₂ * t) / epsDagger k₁ 0 k₂ z₀ e₀ := by
    rw [epsDagger_def, ← hK_def, ← hφ_def, hK_def, michaelisConst_def]
    field_simp [hk₁.ne', hk₂.ne', hφ_pos.ne']
    ring
  dsimp only [V] at hgr
  rwa [hexp_eq] at hgr

/-- Specialization of `prop3_branch1Error_sq_le` to experimental initial condition `(0, 0) ∈ Λ*`,
giving `(c(t) - (z₀ - w(t)))^2 ≤ z₀^2 exp((ε_‡ - 1) k₂ t / ε_‡)`. -/
theorem prop3_branch1Error_sq_le_init_zero {k₁ k₂ z₀ e₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hz₀ : 0 ≤ z₀) (hz_le : z₀ ≤ e₀)
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ (0, 0) γ)
    {t : ℝ} (ht : 0 ≤ t) :
    (branch1Error z₀ (γ t)) ^ 2 ≤
      z₀ ^ 2 *
        Real.exp ((epsDagger k₁ 0 k₂ z₀ e₀ - 1) * (k₂ * t) / epsDagger k₁ 0 k₂ z₀ e₀) := by
  have he₀ : 0 ≤ e₀ := hz₀.trans hz_le
  have h0 : γ 0 = (0, 0) := hsol.apply_zero
  have hsol' : ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ (γ 0) γ := by
    rwa [h0]
  have hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ 0 k₂) z₀ e₀ := by
    rw [h0]
    exact zero_mem_invariantRegionLambdaStar (michaelisConst_nonneg hk₁.le le_rfl hk₂.le) hz₀ he₀
  have hbd := prop3_branch1Error_sq_le hk₁ hk₂ hz₀ hz_le hsol' hinit ht
  simpa [branch1Error_apply, h0] using hbd

/-- Scaling perturbation parameter `ε* = k₂ / (k₁ e₀)` for equal initial concentrations
`e₀ = z₀`. -/
noncomputable def epsStar (k₁ k₂ e₀ : ℝ) : ℝ :=
  k₂ / (k₁ * e₀)

theorem epsStar_def (k₁ k₂ e₀ : ℝ) :
    epsStar k₁ k₂ e₀ = k₂ / (k₁ * e₀) := Eq.refl _

/-- Dimensionless slow-time planar vector field `(w̄', c̄')` for `e₀ = z₀` with parameter `ε*`. -/
noncomputable def dimEqualWCField (εs : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2, ((1 + q.1 - q.2) * (1 - q.2 - q.1) - εs * q.2) / εs)

theorem dimEqualWCField_def (εs : ℝ) :
    dimEqualWCField εs =
      fun q ↦ (q.2, ((1 + q.1 - q.2) * (1 - q.2 - q.1) - εs * q.2) / εs) := Eq.refl _

@[simp, grind =] theorem dimEqualWCField_apply (εs : ℝ) (q : ℝ × ℝ) :
    dimEqualWCField εs q =
      (q.2, ((1 + q.1 - q.2) * (1 - q.2 - q.1) - εs * q.2) / εs) := Eq.refl _

/-- Exact global forward trajectory equivalence between `iazaWCField k₁ 0 k₂ e₀ e₀` in dimensional
time `t` and `dimEqualWCField (epsStar k₁ k₂ e₀)` in dimensionless slow time `T = k₂ t`. -/
theorem isGlobalForwardODESol_iazaWC_iff_dimEqual {k₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (p₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ e₀ e₀) univ p₀ γ ↔
      ODE.IsGlobalForwardODESol (dimEqualWCField (epsStar k₁ k₂ e₀)) univ
        (p₀.1 / e₀, p₀.2 / e₀) (fun T ↦ ((γ (T / k₂)).1 / e₀, (γ (T / k₂)).2 / e₀)) := by
  constructor
  · intro hγ
    refine ⟨by simp [hγ.apply_zero], fun _ _ ↦ mem_univ _, fun T hT ↦ ?_⟩
    have hmaps : MapsTo (fun R : ℝ ↦ R / k₂) (Ici 0) (Ici 0) :=
      fun R hR ↦ div_nonneg hR hk₂.le
    have hlin : HasDerivWithinAt (fun R : ℝ ↦ R / k₂) (1 / k₂) (Ici 0) T := by
      simpa [div_eq_mul_inv] using (hasDerivWithinAt_id T (Ici 0)).div_const k₂
    have hw_in : HasDerivWithinAt (fun r ↦ (γ r).1)
        (iazaWCField k₁ 0 k₂ e₀ e₀ (γ (T / k₂))).1 (Ici 0) (T / k₂) :=
      (hγ.hasDerivWithinAt (div_nonneg hT hk₂.le)).fst
    have hc_in : HasDerivWithinAt (fun r ↦ (γ r).2)
        (iazaWCField k₁ 0 k₂ e₀ e₀ (γ (T / k₂))).2 (Ici 0) (T / k₂) :=
      (hγ.hasDerivWithinAt (div_nonneg hT hk₂.le)).snd
    have hdw := hw_in.comp T hlin hmaps
    have hdc := hc_in.comp T hlin hmaps
    refine ((hdw.div_const e₀).prodMk (hdc.div_const e₀)).congr_deriv ?_
    rw [dimEqualWCField_apply, iazaWCField_apply, epsStar_def]
    ext <;> dsimp only
    · field_simp [hk₂.ne', he₀.ne']
    · field_simp [hk₁.ne', hk₂.ne', he₀.ne']
      ring
  · intro hδ
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := hδ.apply_zero
      simp only [zero_div, Prod.mk.injEq] at h0
      exact Prod.ext ((div_left_inj₀ he₀.ne').mp h0.1) ((div_left_inj₀ he₀.ne').mp h0.2)
    · have hmaps : MapsTo (fun r : ℝ ↦ k₂ * r) (Ici 0) (Ici 0) :=
        fun r hr ↦ mul_nonneg hk₂.le hr
      have hlin : HasDerivWithinAt (fun r : ℝ ↦ k₂ * r) k₂ (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul k₂
      have hw_in : HasDerivWithinAt (fun R ↦ (γ (R / k₂)).1 / e₀)
          (dimEqualWCField (epsStar k₁ k₂ e₀)
            ((γ (k₂ * t / k₂)).1 / e₀, (γ (k₂ * t / k₂)).2 / e₀)).1 (Ici 0) (k₂ * t) :=
        (hδ.hasDerivWithinAt (mul_nonneg hk₂.le ht)).fst
      have hc_in : HasDerivWithinAt (fun R ↦ (γ (R / k₂)).2 / e₀)
          (dimEqualWCField (epsStar k₁ k₂ e₀)
            ((γ (k₂ * t / k₂)).1 / e₀, (γ (k₂ * t / k₂)).2 / e₀)).2 (Ici 0) (k₂ * t) :=
        (hδ.hasDerivWithinAt (mul_nonneg hk₂.le ht)).snd
      have hdw := (hw_in.comp t hlin hmaps).mul_const e₀
      have hdc := (hc_in.comp t hlin hmaps).mul_const e₀
      have hrec (r : ℝ) :
          (((fun R ↦ (γ (R / k₂)).1 / e₀) ∘ HMul.hMul k₂) r * e₀,
           ((fun R ↦ (γ (R / k₂)).2 / e₀) ∘ HMul.hMul k₂) r * e₀) = γ r :=
        Prod.ext (by dsimp [Function.comp]; field_simp [hk₂.ne', he₀.ne'])
          (by dsimp [Function.comp]; field_simp [hk₂.ne', he₀.ne'])
      refine ((hdw.prodMk hdc).congr (fun r _ ↦ (hrec r).symm) (hrec t).symm).congr_deriv ?_
      rw [dimEqualWCField_apply, iazaWCField_apply, epsStar_def]
      ext <;> dsimp only
      · field_simp [hk₂.ne', he₀.ne']
      · field_simp [hk₁.ne', hk₂.ne', he₀.ne']
        ring

/-- Exact relation `ε_‡ = √ε* / √(ε* + 4)` for the irreversible system at `e₀ = z₀ > 0`. -/
theorem epsDagger_eq_sqrt_epsStar_div {k₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 < e₀) :
    epsDagger k₁ 0 k₂ e₀ e₀ =
      Real.sqrt (epsStar k₁ k₂ e₀) / Real.sqrt (epsStar k₁ k₂ e₀ + 4) := by
  rcases hk₂.eq_or_lt with rfl | hk₂_pos
  · simp [epsDagger_def, epsStar_def]
  · set εs := epsStar k₁ k₂ e₀ with hεs_def
    have hεs_pos : 0 < εs := by rw [hεs_def, epsStar_def]; positivity
    have hk₂_eq : k₂ = k₁ * e₀ * εs := by
      rw [hεs_def, epsStar_def]
      field_simp [hk₁.ne', he₀.ne']
    have hphi : phiParam (michaelisConst k₁ 0 k₂) e₀ e₀ =
        e₀ * Real.sqrt εs * Real.sqrt (εs + 4) := by
      rw [phiParam_of_le le_rfl, gammaParam_def, michaelisConst_def, totalEnzyme_def]
      have harg : (0 + k₂) / k₁ * ((0 + k₂) / k₁ + 2 * (e₀ + e₀)) =
          e₀ ^ 2 * (εs * (εs + 4)) := by
        rw [hk₂_eq]
        field_simp [hk₁.ne']
        ring
      rw [harg, Real.sqrt_mul (sq_nonneg e₀), Real.sqrt_sq he₀.le,
        Real.sqrt_mul hεs_pos.le]
      ring
    rw [epsDagger_def, hphi, hk₂_eq]
    have hs1 : Real.sqrt εs ≠ 0 := (Real.sqrt_pos.mpr hεs_pos).ne'
    have hs2 : Real.sqrt (εs + 4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsq : Real.sqrt εs ^ 2 = εs := Real.sq_sqrt hεs_pos.le
    field_simp [hk₁.ne', he₀.ne', hs1, hs2]
    linear_combination k₁ * e₀ * hsq.symm

/-- Global upper bound `ε_‡ ≤ (1 / 2) √ε*` for `e₀ = z₀ > 0`. -/
theorem epsDagger_le_half_sqrt_epsStar {k₁ k₂ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 < e₀) :
    epsDagger k₁ 0 k₂ e₀ e₀ ≤ (1 / 2) * Real.sqrt (epsStar k₁ k₂ e₀) := by
  rw [epsDagger_eq_sqrt_epsStar_div hk₁ hk₂ he₀]
  have hεs_nn : 0 ≤ epsStar k₁ k₂ e₀ := by rw [epsStar_def]; positivity
  have h2_le : (2 : ℝ) ≤ Real.sqrt (epsStar k₁ k₂ e₀ + 4) := by
    rw [← sqrt_eq_of_sq (a := 2) (b := 4) (by norm_num) (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_nn : 0 ≤ Real.sqrt (epsStar k₁ k₂ e₀) := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Small-`ε*` asymptotic equivalence `(√ε* / √(ε* + 4)) / ((1 / 2) √ε*) → 1` as `ε* → 0⁺`. -/
theorem tendsto_epsDagger_div_half_sqrt_epsStar :
    Tendsto
      (fun εs : ℝ ↦ (Real.sqrt εs / Real.sqrt (εs + 4)) / ((1 / 2) * Real.sqrt εs))
      (𝓝[>] 0) (𝓝 1) := by
  have hs4 : Real.sqrt ((0 : ℝ) + 4) = 2 :=
    sqrt_eq_of_sq (by norm_num) (by norm_num)
  have hcont : ContinuousAt (fun εs : ℝ ↦ 2 / Real.sqrt (εs + 4)) 0 := by
    refine continuousAt_const.div ?_ (by rw [hs4]; norm_num)
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_id.add continuousAt_const)
  have hlim0 : Tendsto (fun εs : ℝ ↦ 2 / Real.sqrt (εs + 4)) (𝓝[>] 0) (𝓝 1) := by
    have hval : (2 : ℝ) / Real.sqrt ((0 : ℝ) + 4) = 1 := by rw [hs4]; norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with εs hεs
  have hεs' : 0 < εs := hεs
  have hs1 : Real.sqrt εs ≠ 0 := (Real.sqrt_pos.mpr hεs').ne'
  have hs2 : Real.sqrt (εs + 4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hs1, hs2]

/-- Strict slow-timescale separation `-ε* log ε* < -√ε* log ε*` across all `ε* ∈ (0, 1)`. -/
theorem neg_epsStar_mul_log_lt_sqrt {εs : ℝ} (hpos : 0 < εs) (hlt : εs < 1) :
    -εs * Real.log εs < -Real.sqrt εs * Real.log εs := by
  have hlog_neg : Real.log εs < 0 := Real.log_neg hpos hlt
  have hs_pos : 0 < Real.sqrt εs := Real.sqrt_pos.mpr hpos
  have hs_lt_one : Real.sqrt εs < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hpos.le hlt
  have hself_lt : εs < Real.sqrt εs := by
    have hsq : Real.sqrt εs * Real.sqrt εs = εs := Real.mul_self_sqrt hpos.le
    nlinarith
  nlinarith

private lemma strictMonoOn_neg_mul_log_Ioc :
    StrictMonoOn (fun x : ℝ ↦ -x * Real.log x) (Ioc 0 (1 / 4)) := by
  have hexp_quarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2)]
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by norm_num) hhalf
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hcont : ContinuousOn (fun x : ℝ ↦ -x * Real.log x) (Ioc 0 (1 / 4)) := by
    intro x hx
    exact ((continuousAt_id.neg.mul (Real.continuousAt_log hx.1.ne'))).continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 4)) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hd : HasDerivAt (fun u : ℝ ↦ -u * Real.log u) (-(Real.log x + 1)) x := by
    have h1 := ((hasDerivAt_id x).fun_neg).fun_mul (Real.hasDerivAt_log hx.1.ne')
    exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hx.1.ne']; ring)
  rw [hd.deriv]
  have hx_lt_exp : x < Real.exp (-1) := hx.2.trans_le hexp_quarter
  have hlog_lt : Real.log x < -1 := by
    simpa using Real.log_lt_log hx.1 hx_lt_exp
  linarith

/-- Concrete three-timescale ordering `0 < -ε* log ε* < -ε_‡ log ε_‡ < -√ε* log ε*` at the
benchmark parameter choice `k₁ = 1000, k₂ = 1, e₀ = z₀ = 1` (`ε* = 1 / 1000`). -/
theorem fig8_timescale_ordering :
    let εs := epsStar 1000 1 1
    let εd := epsDagger 1000 0 1 1 1
    0 < -εs * Real.log εs ∧
      -εs * Real.log εs < -εd * Real.log εd ∧
      -εd * Real.log εd < -Real.sqrt εs * Real.log εs := by
  intro εs εd
  have hεs_val : εs = 1 / 1000 := by dsimp [εs]; rw [epsStar_def]; norm_num
  have hεd_val : εd = 1 / Real.sqrt 4001 := by
    have heq := epsDagger_eq_sqrt_epsStar_div (k₁ := 1000) (k₂ := 1) (e₀ := 1)
      (by norm_num) (by norm_num) (by norm_num)
    dsimp [εd]
    rw [heq, epsStar_def]
    rw [show (1 : ℝ) / (1000 * 1) = 1 / 1000 by norm_num,
      show (1 : ℝ) / 1000 + 4 = 4001 / 1000 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hs1000_ne : Real.sqrt 1000 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs1000_ne]
  have hs4001_gt : (63 : ℝ) < Real.sqrt 4001 := by
    rw [← sqrt_eq_of_sq (a := 63) (b := 3969) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs4001_lt : Real.sqrt 4001 < 64 := by
    rw [← sqrt_eq_of_sq (a := 64) (b := 4096) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1000_lt : Real.sqrt 1000 < 32 := by
    rw [← sqrt_eq_of_sq (a := 32) (b := 1024) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs1000_gt : (31 : ℝ) < Real.sqrt 1000 := by
    rw [← sqrt_eq_of_sq (a := 31) (b := 961) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hεs_pos : 0 < εs := by rw [hεs_val]; norm_num
  have hεd_gt : εs < εd := by
    rw [hεs_val, hεd_val]
    exact (one_div_lt_one_div (by linarith) (by norm_num)).mpr (by linarith)
  have hsqrt_val : Real.sqrt εs = 1 / Real.sqrt 1000 := by
    rw [hεs_val, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hεd_lt_sqrt : εd < Real.sqrt εs := by
    rw [hεd_val, hsqrt_val]
    exact (one_div_lt_one_div (by linarith) (by linarith)).mpr (by linarith)
  have hsqrt_le_q : Real.sqrt εs ≤ 1 / 4 := by
    rw [hsqrt_val]
    have h4 : (4 : ℝ) ≤ Real.sqrt 1000 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h1 : 0 < -εs * Real.log εs := by
    have hl : Real.log εs < 0 := Real.log_neg hεs_pos (by rw [hεs_val]; norm_num)
    nlinarith
  have h2 : -εs * Real.log εs < -εd * Real.log εd :=
    strictMonoOn_neg_mul_log_Ioc ⟨hεs_pos, (hεd_gt.trans hεd_lt_sqrt).le.trans hsqrt_le_q⟩
      ⟨hεs_pos.trans hεd_gt, hεd_lt_sqrt.le.trans hsqrt_le_q⟩ hεd_gt
  have h3_half : -εd * Real.log εd < -Real.sqrt εs * Real.log (Real.sqrt εs) :=
    strictMonoOn_neg_mul_log_Ioc ⟨hεs_pos.trans hεd_gt, hεd_lt_sqrt.le.trans hsqrt_le_q⟩
      ⟨Real.sqrt_pos.mpr hεs_pos, hsqrt_le_q⟩ hεd_lt_sqrt
  have hlog_sqrt : Real.log (Real.sqrt εs) = Real.log εs / 2 := Real.log_sqrt hεs_pos.le
  have hsqrt_pos : 0 < -Real.sqrt εs * Real.log (Real.sqrt εs) := by linarith
  have h3 : -εd * Real.log εd < -Real.sqrt εs * Real.log εs := by
    have hid : -Real.sqrt εs * Real.log εs = 2 * (-Real.sqrt εs * Real.log (Real.sqrt εs)) := by
      rw [hlog_sqrt]; ring
    linarith
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2109_03957
