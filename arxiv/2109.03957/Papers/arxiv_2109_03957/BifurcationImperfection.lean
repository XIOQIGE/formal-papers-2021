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

public import Papers.arxiv_2109_03957.NormalHyperbolicity

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bifurcation Distance, Slow-Time Nullcline Tracking, and Reversibility Imperfection

This module formalizes the general dimensionless slow-time scaling for `e₀ < z₀`, the exact
separation between invariant trajectories in `Λ*` and the singular transcritical bifurcation point
`(w_T, c_T)`, the slow-time nullcline-tracking inequality for irreversible proteolysis, and the
dynamic imperfection induced by positive unbinding `km₁ > 0` in Sections 5.2 and 5.3 of
Eilertsen, Tyczynska, and Schnell (`arXiv:2109.03957v2`), verified under standard Lean axioms.

## Main declarations

- **General dimensionless scaling and bifurcation distance**: `epsHat`, `sigmaDim`, `thetaDim`,
  `dimGeneralWCField`, `isGlobalForwardODESol_iazaWC_iff_dimGeneral`, `bifurcationGap`,
  `bifurcationGap_eq_half_sub`, `prop4_unhalved_counterexample`, `prop4_bifurcation_distance`,
  `erratum_ub_slowTime_exponent_counterexample`, `scaled_tqssaError_sq_le_slowTime`,
  `epsTotal_le_sqrt_vanSlyke_div`, `tendsto_epsTotal_div_sqrt_vanSlyke`.
- **Reversibility imperfection and `S₁` proximity**: `reversibleLayerDrift`,
  `iazaWCField_zero_cat_eq_zero_iff`, `reversible_nullcline_gap`,
  `reversibleLayer_uniform_hyperbolicity`, `not_isPositivelyInvariant_critBranch1_of_pos`,
  `branch1_sub_nullclineMinus_bounds`, `fig7_intended_domain_benchmark`.

## Source correspondence

Formalized from `sm_12-preprint.tex` (`arXiv:2109.03957v2`),
Section `\label{sec:rQSSA}`:
- Section 5.2 (`\label{scaledG}`, Proposition 4, `\label{square}`, `\label{UB}`, `\label{asym}`):
  general dimensionless rescaling `(w̄, ĉ)`, `O(√ε̂)` separation from `(w_T, c_T)`, slow-time
  nullcline-tracking bound, and `ε ~ √(K / (2 E_T))` asymptotics.
- Section 5.3 (Figure `\label{fig7}`, Remark 4): disjoint normally hyperbolic branches `h^±(w)` at
  `k₂ = 0 < km₁`, destruction of `S₁` invariance, and `S₁`--`h^-(w)` gap bounds for `z₀ ≤ e₀`.

## Formalization notes

Two discrepancies in Sections 5.2 and 5.3 of `arXiv:2109.03957v2` are documented with real-ODE
counterexamples on valid positive parameters alongside the sharp repaired statements:
1. The proof of Proposition 4 (lines 1340--1350) and Equation (76) (line 1421) write
   `d_B = √(K_M^2 + 2 E_T K_M) - K_M` without the denominator `2` from `c_T - h^-(w_T)`;
   `prop4_unhalved_counterexample` refutes the unhalved lower bound at `(w_T, λ_Z) ∈ Λ*`, and
   `prop4_bifurcation_distance` proves the exact halved bound and resulting `√ε̂` dimensionless
   estimate.
2. Display `\label{UB}` (lines 1376--1382, unnumbered `align*`) rewrites `-k₁ φ t` in slow time
   `T = k₂ t` as `-T / ε` instead of `-T / ε_‡`; `erratum_ub_slowTime_exponent_counterexample`
   refutes `-T / ε` from experimental initial data `(0, 0) ∈ Λ*`, and
   `scaled_tqssaError_sq_le_slowTime` proves the `-T / ε_‡` bound.
-/

public section

namespace Papers.arxiv_2109_03957

open Filter Matrix Metric Real Set Topology

/-! ## 1. General Dimensionless Scaling, Bifurcation Separation, and Slow-Time Error Bounds -/

/-- General scaling perturbation parameter `ε̂ = 2 k₂ / (k₁ E_T)` for `e₀ < z₀`. -/
noncomputable def epsHat (k₁ k₂ z₀ e₀ : ℝ) : ℝ := 2 * k₂ / (k₁ * totalEnzyme z₀ e₀)

theorem epsHat_def (k₁ k₂ z₀ e₀ : ℝ) :
    epsHat k₁ k₂ z₀ e₀ = 2 * k₂ / (k₁ * totalEnzyme z₀ e₀) := Eq.refl _

/-- Dimensionless enzyme ratio `σ = 2 e₀ / E_T`. -/
noncomputable def sigmaDim (z₀ e₀ : ℝ) : ℝ := 2 * e₀ / totalEnzyme z₀ e₀

theorem sigmaDim_def (z₀ e₀ : ℝ) : sigmaDim z₀ e₀ = 2 * e₀ / totalEnzyme z₀ e₀ := Eq.refl _

/-- Dimensionless zymogen ratio `θ = 2 z₀ / E_T`. -/
noncomputable def thetaDim (z₀ e₀ : ℝ) : ℝ := 2 * z₀ / totalEnzyme z₀ e₀

theorem thetaDim_def (z₀ e₀ : ℝ) : thetaDim z₀ e₀ = 2 * z₀ / totalEnzyme z₀ e₀ := Eq.refl _

/-- General dimensionless slow-time planar vector field `(w̄', ĉ')` in `(w / z₀, 2c / E_T)`. -/
noncomputable def dimGeneralWCField (εh σ θ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 / θ, ((σ + θ * q.1 - q.2) * (θ - q.2 - θ * q.1) - εh * q.2) / εh)

theorem dimGeneralWCField_def (εh σ θ : ℝ) :
    dimGeneralWCField εh σ θ =
      fun q ↦ (q.2 / θ, ((σ + θ * q.1 - q.2) * (θ - q.2 - θ * q.1) - εh * q.2) / εh) := Eq.refl _

@[simp, grind =] theorem dimGeneralWCField_apply (εh σ θ : ℝ) (q : ℝ × ℝ) :
    dimGeneralWCField εh σ θ q =
      (q.2 / θ, ((σ + θ * q.1 - q.2) * (θ - q.2 - θ * q.1) - εh * q.2) / εh) := Eq.refl _

/-- Exact global forward trajectory equivalence between `iazaWCField k₁ 0 k₂ z₀ e₀` and
`dimGeneralWCField` under `(w̄(T), ĉ(T)) = (w(T / k₂) / z₀, 2 c(T / k₂) / E_T)`. -/
theorem isGlobalForwardODESol_iazaWC_iff_dimGeneral {k₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hz₀ : 0 < z₀) (hET : 0 < totalEnzyme z₀ e₀)
    (p₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ p₀ γ ↔
      ODE.IsGlobalForwardODESol
        (dimGeneralWCField (epsHat k₁ k₂ z₀ e₀) (sigmaDim z₀ e₀) (thetaDim z₀ e₀)) univ
        (p₀.1 / z₀, 2 * p₀.2 / totalEnzyme z₀ e₀)
        (fun T ↦ ((γ (T / k₂)).1 / z₀, 2 * (γ (T / k₂)).2 / totalEnzyme z₀ e₀)) := by
  constructor
  · intro hγ
    refine ⟨by simp [hγ.apply_zero], fun _ _ ↦ mem_univ _, fun T hT ↦ ?_⟩
    have hmaps : MapsTo (fun R : ℝ ↦ R / k₂) (Ici 0) (Ici 0) := fun R hR ↦ div_nonneg hR hk₂.le
    have hlin : HasDerivWithinAt (fun R : ℝ ↦ R / k₂) (1 / k₂) (Ici 0) T := by
      simpa [div_eq_mul_inv] using (hasDerivWithinAt_id T (Ici 0)).div_const k₂
    have hw_in : HasDerivWithinAt (fun r ↦ (γ r).1)
        (iazaWCField k₁ 0 k₂ z₀ e₀ (γ (T / k₂))).1 (Ici 0) (T / k₂) :=
      (hγ.hasDerivWithinAt (div_nonneg hT hk₂.le)).fst
    have hc_in : HasDerivWithinAt (fun r ↦ (γ r).2)
        (iazaWCField k₁ 0 k₂ z₀ e₀ (γ (T / k₂))).2 (Ici 0) (T / k₂) :=
      (hγ.hasDerivWithinAt (div_nonneg hT hk₂.le)).snd
    have hdw := (hw_in.comp T hlin hmaps).div_const z₀
    have hdc := ((hc_in.comp T hlin hmaps).const_mul 2).div_const (totalEnzyme z₀ e₀)
    refine (hdw.prodMk hdc).congr_deriv ?_
    rw [dimGeneralWCField_apply, iazaWCField_apply, epsHat_def, sigmaDim_def, thetaDim_def]
    ext <;> dsimp only
    · field_simp [hk₂.ne', hz₀.ne', hET.ne']
    · field_simp [hk₁.ne', hk₂.ne', hz₀.ne', hET.ne']; ring
  · intro hδ
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := hδ.apply_zero
      simp only [zero_div, Prod.mk.injEq] at h0
      have h0c := (div_left_inj₀ hET.ne').mp h0.2
      exact Prod.ext ((div_left_inj₀ hz₀.ne').mp h0.1) (by linarith)
    · have hmaps : MapsTo (fun r : ℝ ↦ k₂ * r) (Ici 0) (Ici 0) := fun r hr ↦ mul_nonneg hk₂.le hr
      have hlin : HasDerivWithinAt (fun r : ℝ ↦ k₂ * r) k₂ (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul k₂
      have hw_in : HasDerivWithinAt (fun R ↦ (γ (R / k₂)).1 / z₀)
          (dimGeneralWCField (epsHat k₁ k₂ z₀ e₀) (sigmaDim z₀ e₀) (thetaDim z₀ e₀)
            ((γ (k₂ * t / k₂)).1 / z₀, 2 * (γ (k₂ * t / k₂)).2 / totalEnzyme z₀ e₀)).1
          (Ici 0) (k₂ * t) := (hδ.hasDerivWithinAt (mul_nonneg hk₂.le ht)).fst
      have hc_in : HasDerivWithinAt (fun R ↦ 2 * (γ (R / k₂)).2 / totalEnzyme z₀ e₀)
          (dimGeneralWCField (epsHat k₁ k₂ z₀ e₀) (sigmaDim z₀ e₀) (thetaDim z₀ e₀)
            ((γ (k₂ * t / k₂)).1 / z₀, 2 * (γ (k₂ * t / k₂)).2 / totalEnzyme z₀ e₀)).2
          (Ici 0) (k₂ * t) := (hδ.hasDerivWithinAt (mul_nonneg hk₂.le ht)).snd
      have hdw := (hw_in.comp t hlin hmaps).mul_const z₀
      have hdc := (hc_in.comp t hlin hmaps).mul_const (totalEnzyme z₀ e₀ / 2)
      have hrec (r : ℝ) :
          (((fun R ↦ (γ (R / k₂)).1 / z₀) ∘ HMul.hMul k₂) r * z₀,
           ((fun R ↦ 2 * (γ (R / k₂)).2 / totalEnzyme z₀ e₀) ∘ HMul.hMul k₂) r *
             (totalEnzyme z₀ e₀ / 2)) = γ r :=
        Prod.ext (by dsimp [Function.comp]; field_simp [hk₂.ne', hz₀.ne'])
          (by dsimp [Function.comp]; field_simp [hk₂.ne', hET.ne'])
      refine ((hdw.prodMk hdc).congr (fun r _ ↦ (hrec r).symm) (hrec t).symm).congr_deriv ?_
      rw [dimGeneralWCField_apply, iazaWCField_apply, epsHat_def, sigmaDim_def, thetaDim_def]
      ext <;> dsimp only
      · field_simp [hk₂.ne', hz₀.ne', hET.ne']
      · field_simp [hk₁.ne', hk₂.ne', hz₀.ne', hET.ne']; ring

/-- Vertical separation `d_B = E_T / 2 - h^-(w_T)` between `(w_T, c_T)` and the apex of `h^-`. -/
noncomputable def bifurcationGap (K_M z₀ e₀ : ℝ) : ℝ :=
  totalEnzyme z₀ e₀ / 2 - nullclineMinus K_M z₀ e₀ (apexW z₀ e₀)

theorem bifurcationGap_def (K_M z₀ e₀ : ℝ) :
    bifurcationGap K_M z₀ e₀ = totalEnzyme z₀ e₀ / 2 - nullclineMinus K_M z₀ e₀ (apexW z₀ e₀) :=
  Eq.refl _

/-- Exact radical formula `bifurcationGap K_M z₀ e₀ = (√(K_M^2 + 2 E_T K_M) - K_M) / 2`. -/
theorem bifurcationGap_eq_half_sub (K_M z₀ e₀ : ℝ) :
    bifurcationGap K_M z₀ e₀ =
      (Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M) / 2 := by
  rw [bifurcationGap_def, nullclineMinus_apexW, gammaParam_def]
  rw [show K_M * (K_M + 2 * totalEnzyme z₀ e₀) = K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M by ring]
  ring

/-- Counterexample to the unhalved `√(K_M^2 + 2 E_T K_M) - K_M` lower bound: the apex state
`p₀ = (w_T, λ_Z) ∈ Λ*` has sup-norm and Euclidean distances to `bifurcationPoint z₀ e₀` equal to
`bifurcationGap K_M z₀ e₀ < √(K_M^2 + 2 E_T K_M) - K_M`. -/
theorem prop4_unhalved_counterexample {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 ≤ e₀) (hle : e₀ ≤ z₀) (hET : 0 < z₀ + e₀) :
    let K_M := michaelisConst k₁ km₁ k₂
    let p₀ := (apexW z₀ e₀, maxComplex K_M z₀ e₀)
    p₀ ∈ invariantRegionLambdaStar K_M z₀ e₀ ∧
      dist p₀ (bifurcationPoint z₀ e₀) = bifurcationGap K_M z₀ e₀ ∧
      Real.sqrt ((p₀.1 - (bifurcationPoint z₀ e₀).1) ^ 2 +
        (p₀.2 - (bifurcationPoint z₀ e₀).2) ^ 2) = bifurcationGap K_M z₀ e₀ ∧
      dist p₀ (bifurcationPoint z₀ e₀) <
        Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M := by
  intro K_M p₀
  have hKM_pos : 0 < K_M := michaelisConst_pos hk₁ (by linarith)
  have hET_pos : 0 < totalEnzyme z₀ e₀ := by rwa [totalEnzyme_def]
  have h2pos : 0 < 2 * totalEnzyme z₀ e₀ * K_M := by positivity
  have hrad_gt : K_M < Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) :=
    (Real.sqrt_sq hKM_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg K_M) (by linarith))
  have hgap_pos : 0 < bifurcationGap K_M z₀ e₀ := by rw [bifurcationGap_eq_half_sub]; linarith
  have hdiff : (bifurcationPoint z₀ e₀).2 - p₀.2 = bifurcationGap K_M z₀ e₀ := by
    dsimp [p₀]; rw [bifurcationPoint_snd, maxComplex_of_le hle, bifurcationGap_def]
  have h1 : p₀.1 - (bifurcationPoint z₀ e₀).1 = 0 := by
    dsimp [p₀]; rw [bifurcationPoint_fst, sub_self]
  have hdist : dist p₀ (bifurcationPoint z₀ e₀) = bifurcationGap K_M z₀ e₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, h1, abs_zero, abs_sub_comm, hdiff,
      abs_of_pos hgap_pos, max_eq_right hgap_pos.le]
  have heucl : Real.sqrt ((p₀.1 - (bifurcationPoint z₀ e₀).1) ^ 2 +
      (p₀.2 - (bifurcationPoint z₀ e₀).2) ^ 2) = bifurcationGap K_M z₀ e₀ := by
    have h2 : (p₀.2 - (bifurcationPoint z₀ e₀).2) ^ 2 = bifurcationGap K_M z₀ e₀ ^ 2 := by
      linear_combination -(p₀.2 - (bifurcationPoint z₀ e₀).2 - bifurcationGap K_M z₀ e₀) * hdiff
    rw [h1, zero_pow two_ne_zero, zero_add, h2, Real.sqrt_sq hgap_pos.le]
  refine ⟨apex_mem_invariantRegionLambdaStar hKM_pos.le he₀ hle, hdist, heucl, ?_⟩
  rw [hdist, bifurcationGap_eq_half_sub]; linarith

/-- Global lower and upper bounds on the separation from `bifurcationPoint z₀ e₀` along any
trajectory starting in `Λ*` when `0 ≤ e₀ ≤ z₀`, yielding the `√ε̂` dimensionless scaling bound. -/
theorem prop4_bifurcation_distance {k₁ km₁ k₂ z₀ e₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂)
    (he₀ : 0 ≤ e₀) (hle : e₀ ≤ z₀) (hET : 0 < z₀ + e₀)
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let K_M := michaelisConst k₁ km₁ k₂
    bifurcationGap K_M z₀ e₀ ≤ (bifurcationPoint z₀ e₀).2 - (γ t).2 ∧
      bifurcationGap K_M z₀ e₀ ≤ dist (γ t) (bifurcationPoint z₀ e₀) ∧
      bifurcationGap K_M z₀ e₀ ≤ (1 / 2) * Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) ∧
      (Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M) / totalEnzyme z₀ e₀ ≤
        1 - 2 * (γ t).2 / totalEnzyme z₀ e₀ ∧
      (km₁ = 0 →
        (Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M) / totalEnzyme z₀ e₀ ≤
          Real.sqrt (epsHat k₁ k₂ z₀ e₀)) := by
  intro K_M
  have hz₀ : 0 ≤ z₀ := he₀.trans hle
  have hET_pos : 0 < totalEnzyme z₀ e₀ := by rwa [totalEnzyme_def]
  have hKM_pos : 0 < K_M := michaelisConst_pos hk₁ (by linarith)
  have hinv := isPositivelyInvariant_lambdaStar hk₁ hkm₁ hk₂.le hz₀ he₀
  rw [ODE.isPositivelyInvariant_iff] at hinv
  have hmem := (mem_invariantRegionLambdaStar_iff.mp (hinv γ hsol hinit t ht)).2
  rw [maxComplex_of_le hle] at hmem
  have hvert : bifurcationGap K_M z₀ e₀ ≤ (bifurcationPoint z₀ e₀).2 - (γ t).2 := by
    rw [bifurcationGap_def, bifurcationPoint_snd]; linarith
  have hdist : bifurcationGap K_M z₀ e₀ ≤ dist (γ t) (bifurcationPoint z₀ e₀) := by
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    rw [Real.dist_eq, abs_sub_comm]; exact hvert.trans (le_abs_self _)
  have hsub_le :
      Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M ≤
        Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) := by
    have hs_nn : 0 ≤ K_M + Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) := by positivity
    have hsq : K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M ≤
        (K_M + Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M)) ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ 2 * totalEnzyme z₀ e₀ * K_M)
      have h2 : 0 ≤ 2 * K_M * Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) := by positivity
      nlinarith
    linarith [(Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hs_nn)]
  have hdim_vert :
      (Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M) / totalEnzyme z₀ e₀ ≤
        1 - 2 * (γ t).2 / totalEnzyme z₀ e₀ := by
    have h2v : Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M ≤
        totalEnzyme z₀ e₀ - 2 * (γ t).2 := by
      rw [bifurcationGap_eq_half_sub, bifurcationPoint_snd] at hvert; linarith
    calc (Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M) / totalEnzyme z₀ e₀
        ≤ (totalEnzyme z₀ e₀ - 2 * (γ t).2) / totalEnzyme z₀ e₀ :=
          div_le_div_of_nonneg_right h2v hET_pos.le
      _ = 1 - 2 * (γ t).2 / totalEnzyme z₀ e₀ := by rw [sub_div, div_self hET_pos.ne']
  refine ⟨hvert, hdist, by rw [bifurcationGap_eq_half_sub]; linarith, hdim_vert, fun hkm0 ↦ ?_⟩
  have hKM0 : K_M = k₂ / k₁ := by dsimp [K_M]; rw [michaelisConst_def, hkm0, zero_add]
  calc (Real.sqrt (K_M ^ 2 + 2 * totalEnzyme z₀ e₀ * K_M) - K_M) / totalEnzyme z₀ e₀
      ≤ Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) / totalEnzyme z₀ e₀ :=
        div_le_div_of_nonneg_right hsub_le hET_pos.le
    _ = Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) / Real.sqrt (totalEnzyme z₀ e₀ ^ 2) := by
        rw [Real.sqrt_sq hET_pos.le]
    _ = Real.sqrt (epsHat k₁ k₂ z₀ e₀) := by
        rw [← Real.sqrt_div (by positivity), hKM0, epsHat_def]
        congr 1; field_simp [hk₁.ne', hET_pos.ne']

private lemma sqrt_eq_of_sq_local {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = b) :
    Real.sqrt b = a := by
  rw [← h, Real.sqrt_sq ha]

private lemma le_self_of_deriv_le_one {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Icc 0 t))
    (hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt f (f' s) (Ici s) s)
    (hle1 : ∀ s ∈ Ico 0 t, f' s ≤ 1) : f t ≤ t := by
  have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun r ↦ f r - r) (f' s - 1) (Ici s) s :=
    fun s hs ↦ (hderiv s hs).fun_sub (hasDerivWithinAt_id s (Ici s))
  have hgr : f t - t ≤ (f 0 - 0) * Real.exp (-(0 * (t - 0))) := by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hcont.sub continuousOn_id) hd (fun s hs ↦ by linarith [hle1 s hs]) ⟨ht, le_rfl⟩
  rw [hf0] at hgr
  simp only [sub_self, zero_mul] at hgr
  linarith

/-- Real-ODE counterexample to the slow-time `-T / ε` decay exponent: at
`k₁ = 1, km₁ = 0, k₂ = 100, z₀ = 1, e₀ = 1` with experimental initial data `(0, 0) ∈ Λ*`, the
unique global forward trajectory `γ` strictly violates the `-T / ε` bound at `t = 1 / 1000`. -/
theorem erratum_ub_slowTime_exponent_counterexample :
    ((0, 0) : ℝ × ℝ) ∈ invariantRegionLambdaStar (michaelisConst 1 0 100) 1 1 ∧
      ∃ γ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField 1 0 100 1 1) univ (0, 0) γ ∧
        (∀ s ≥ 0, γ s ∈ invariantRegionLambdaStar (michaelisConst 1 0 100) 1 1) ∧
        let K := michaelisConst 1 0 100
        let lamZ := maxComplex K 1 1
        let t : ℝ := 1 / 1000
        ((γ 0).2 / lamZ - nullclineMinus K 1 1 (γ 0).1 / lamZ) ^ 2 *
            Real.exp (-(100 * t) / epsTotal 1 0 100 1 1) + (epsTotal 1 0 100 1 1) ^ 2 <
          ((γ t).2 / lamZ - nullclineMinus K 1 1 (γ t).1 / lamZ) ^ 2 := by
  let K := michaelisConst 1 0 100
  have hK_val : K = 100 := by dsimp [K]; rw [michaelisConst_def]; norm_num
  have hp0 : ((0, 0) : ℝ × ℝ) ∈ invariantRegionLambdaStar K 1 1 :=
    zero_mem_invariantRegionLambdaStar (by rw [hK_val]; norm_num) zero_le_one zero_le_one
  obtain ⟨γ, hsol, hconf, _⟩ := existsUnique_globalForwardODESol_lambdaStar
    zero_lt_one le_rfl (by norm_num) zero_le_one zero_le_one hp0
  refine ⟨hp0, γ, hsol, fun s hs ↦ hconf s hs, ?_⟩
  change ((γ 0).2 / maxComplex K 1 1 - nullclineMinus K 1 1 (γ 0).1 / maxComplex K 1 1) ^ 2 *
      Real.exp (-(100 * (1 / 1000)) / epsTotal 1 0 100 1 1) + (epsTotal 1 0 100 1 1) ^ 2 <
    ((γ (1 / 1000)).2 / maxComplex K 1 1 -
      nullclineMinus K 1 1 (γ (1 / 1000)).1 / maxComplex K 1 1) ^ 2
  set lamZ := maxComplex K 1 1
  have hK_pos : 0 < K := by rw [hK_val]; norm_num
  have hET1_nn : 0 ≤ totalEnzyme 1 1 := by rw [totalEnzyme_def]; norm_num
  have hs104_gt : (101 : ℝ) < Real.sqrt 10400 := by
    rw [← sqrt_eq_of_sq_local (a := 101) (b := 10201) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs104_lt : Real.sqrt 10400 < 102 := by
    rw [← sqrt_eq_of_sq_local (a := 102) (b := 10404) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_val : phiParam K 1 1 = Real.sqrt 10400 := by
    rw [phiParam_of_le le_rfl, gammaParam_def, hK_val, totalEnzyme_def]; norm_num
  have hlam_eq : lamZ = 2 / (102 + Real.sqrt 10400) := by
    have hm : lamZ = (102 - Real.sqrt 10400) / 2 := by
      dsimp [lamZ]; rw [maxComplex_eq_sub_phiParam, hphi_val, hK_val, totalEnzyme_def]; norm_num
    rw [hm]
    have hsq : Real.sqrt 10400 ^ 2 = 10400 := Real.sq_sqrt (by norm_num)
    field_simp [show (102 : ℝ) + Real.sqrt 10400 ≠ 0 by linarith]; linear_combination -hsq
  have hlam_gt : 1 / 102 < lamZ := by
    rw [hlam_eq]
    have h1 : (2 : ℝ) / (102 + 102) < 2 / (102 + Real.sqrt 10400) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    linarith
  have hlam_lt : lamZ < 2 / 203 := by
    rw [hlam_eq]; exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have hlam_pos : 0 < lamZ := (by norm_num : (0 : ℝ) < 1 / 102).trans hlam_gt
  have hc_le_t : (γ (1 / 1000)).2 ≤ 1 / 1000 :=
    le_self_of_deriv_le_one (by norm_num) (by simp [hsol.apply_zero])
      ((continuous_snd.comp_continuousOn hsol.continuousOn).mono Icc_subset_Ici_self)
      (fun s hs ↦ (hsol.hasDerivWithinAt_Ici hs.1).snd) fun s hs ↦ by
        have hms := (mem_invariantRegionLambdaStar_iff.mp (hconf s hs.1)).1
        rw [mem_invariantRegionLambda_iff, totalEnzyme_def] at hms
        rcases hms with ⟨hw0, hc0, _, _, _⟩
        rw [iazaWCField_snd]; nlinarith [sq_nonneg (γ s).1, sq_nonneg (γ s).2]
  have hw_le_t : (γ (1 / 1000)).1 ≤ 1 / 1000 :=
    le_self_of_deriv_le_one (by norm_num) (by simp [hsol.apply_zero])
      ((continuous_fst.comp_continuousOn hsol.continuousOn).mono Icc_subset_Ici_self)
      (fun s hs ↦ by
        have hw' : HasDerivWithinAt (fun r ↦ (γ r).1)
            (iazaWCField 1 0 100 1 1 (γ s)).1 (Ici s) s := (hsol.hasDerivWithinAt_Ici hs.1).fst
        rwa [iazaWCField_fst] at hw') fun s hs ↦ by
        have hms : (γ s).2 ≤ lamZ := (mem_invariantRegionLambdaStar_iff.mp (hconf s hs.1)).2
        linarith
  have hmt := mem_invariantRegionLambda_iff.mp
    (mem_invariantRegionLambdaStar_iff.mp (hconf (1 / 1000) (by norm_num))).1
  have hw_sq : ((γ (1 / 1000)).1) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [hmt.1]) hw_le_t
  have hdisc_lt : nullclineDisc K 1 1 (γ (1 / 1000)).1 < 10404 := by
    rw [nullclineDisc_eq_sum_sq, hK_val, totalEnzyme_def]; linarith
  have hplus_lt : nullclinePlus K 1 1 (γ (1 / 1000)).1 < 102 := by
    have hs_lt : Real.sqrt (nullclineDisc K 1 1 (γ (1 / 1000)).1) < 102 := by
      rw [← sqrt_eq_of_sq_local (a := 102) (b := 10404) (by norm_num) (by norm_num)]
      exact Real.sqrt_lt_sqrt (nullclineDisc_nonneg hK_pos.le hET1_nn _) hdisc_lt
    rw [nullclinePlus_apply, totalEnzyme_def]; rw [hK_val] at hs_lt ⊢; linarith
  have hplus_pos : 0 < nullclinePlus K 1 1 (γ (1 / 1000)).1 := nullclinePlus_pos hK_pos hET1_nn _
  have hminus_gt : 33 / 3400 < nullclineMinus K 1 1 (γ (1 / 1000)).1 := by
    have hprod := nullclineMinus_mul_nullclinePlus
      (nullclineDisc_nonneg hK_pos.le hET1_nn (γ (1 / 1000)).1)
    have hprod_ge :
        99 / 100 < nullclineMinus K 1 1 (γ (1 / 1000)).1 * nullclinePlus K 1 1 (γ (1 / 1000)).1 :=
      by rw [hprod]; nlinarith
    have hm_nn : 0 ≤ nullclineMinus K 1 1 (γ (1 / 1000)).1 :=
      nullclineMinus_nonneg_on_Icc hK_pos.le zero_le_one zero_le_one ⟨hmt.1, by linarith⟩
    nlinarith
  have hratio_h : 98 / 100 < nullclineMinus K 1 1 (γ (1 / 1000)).1 / lamZ := by
    rw [lt_div_iff₀ hlam_pos]; linarith
  have hratio_c : (γ (1 / 1000)).2 / lamZ < 11 / 100 := by
    rw [div_lt_iff₀ hlam_pos]; linarith
  have hlhs_gt :
      1 / 2 < ((γ (1 / 1000)).2 / lamZ - nullclineMinus K 1 1 (γ (1 / 1000)).1 / lamZ) ^ 2 := by
    nlinarith
  have heps_pos : 0 < epsTotal 1 0 100 1 1 := by
    rw [epsTotal_def]; change 0 < _ * (_ / K) * (K / phiParam K 1 1)
    rw [hphi_val, hK_val, vanSlykeConst_def, totalEnzyme_def]; positivity
  have heps_lt : epsTotal 1 0 100 1 1 < 1 / 50 := by
    rw [epsTotal_def]; change _ * (_ / K) * (K / phiParam K 1 1) < 1 / 50
    rw [hphi_val, hK_val, vanSlykeConst_def, totalEnzyme_def]
    have hk_eq : michaelisConst 1 0 100 = 100 := hK_val
    rw [hk_eq]
    have hdiv_lt : (100 : ℝ) / Real.sqrt 10400 < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hmul_lt : (2 : ℝ) / (100 + 2) * (100 / 1 / 100) * (100 / Real.sqrt 10400) <
        (2 : ℝ) / 102 * 1 * 1 := by
      nlinarith
    linarith
  have hexp_lt : Real.exp (-(100 * (1 / 1000)) / epsTotal 1 0 100 1 1) < 1 / 5 := by
    have hquot : 5 < (100 * (1 / 1000 : ℝ)) / epsTotal 1 0 100 1 1 := by
      rw [lt_div_iff₀ heps_pos]; linarith
    have hexp_m5 : Real.exp (-5) ≤ 1 / 6 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 5])
    have hlt_m5 : Real.exp (-(100 * (1 / 1000)) / epsTotal 1 0 100 1 1) < Real.exp (-5) := by
      rw [neg_div]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hinit_term : ((γ 0).2 / lamZ - nullclineMinus K 1 1 (γ 0).1 / lamZ) ^ 2 = 1 := by
    have hh0 : nullclineMinus K 1 1 0 = lamZ := by
      dsimp [lamZ]; rw [maxComplex_of_le le_rfl, show apexW 1 1 = 0 by rw [apexW_def]; ring]
    rw [hsol.apply_zero, hh0]; dsimp only
    rw [zero_div, zero_sub, neg_sq, div_self hlam_pos.ne', one_pow]
  rw [hinit_term, one_mul]; nlinarith

/-- Slow-time nullcline-tracking inequality on `Λ*` for `km₁ = 0` and `0 ≤ e₀ ≤ z₀` (`0 < z₀`),
showing `-k₁ φ t = -T / ε_‡` (`T = k₂ t`) governs transient decay while `ε^2` bounds error. -/
theorem scaled_tqssaError_sq_le_slowTime {k₁ k₂ z₀ e₀ : ℝ} {γ : ℝ → ℝ × ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hle : e₀ ≤ z₀) (hz₀ : 0 < z₀)
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ 0 k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ 0 k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let K := michaelisConst k₁ 0 k₂
    let lamZ := maxComplex K z₀ e₀
    (-k₁ * phiParam K z₀ e₀ * t = -(k₂ * t) / epsDagger k₁ 0 k₂ z₀ e₀) ∧
      ((γ t).2 / lamZ - nullclineMinus K z₀ e₀ (γ t).1 / lamZ) ^ 2 ≤
        ((γ 0).2 / lamZ - nullclineMinus K z₀ e₀ (γ 0).1 / lamZ) ^ 2 *
          Real.exp (-(k₂ * t) / epsDagger k₁ 0 k₂ z₀ e₀) +
          (epsTotal k₁ 0 k₂ z₀ e₀) ^ 2 := by
  intro K lamZ
  have hET_pos : 0 < totalEnzyme z₀ e₀ := totalEnzyme_pos_of_pos_left hz₀ he₀
  have hK_pos : 0 < K := michaelisConst_pos hk₁ (by linarith)
  set φ := phiParam K z₀ e₀ with hφ_def
  have hφ_eq : φ = gammaParam K z₀ e₀ := phiParam_of_le hle
  have hφ_pos : 0 < φ := by rw [hφ_eq, gammaParam_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hexp_id : -k₁ * φ * t = -(k₂ * t) / epsDagger k₁ 0 k₂ z₀ e₀ := by
    rw [epsDagger_def, ← hφ_def]; field_simp [hk₁.ne', hk₂.ne', hφ_pos.ne']; ring
  refine ⟨hexp_id, ?_⟩
  have hinv := isPositivelyInvariant_lambdaStar hk₁ le_rfl hk₂.le hz₀.le he₀
  rw [ODE.isPositivelyInvariant_iff] at hinv
  have hmem : ∀ s ≥ 0, γ s ∈ invariantRegionLambdaStar K z₀ e₀ := hinv γ hsol hinit
  have hlam_pos : 0 < lamZ := by
    dsimp [lamZ]; rw [maxComplex_of_le hle]
    have hprod := nullclineMinus_mul_nullclinePlus
      (nullclineDisc_nonneg hK_pos.le hET_pos.le (apexW z₀ e₀))
    have hrhs_pos : 0 < (z₀ - apexW z₀ e₀) * (e₀ + apexW z₀ e₀) := by
      rw [apexW_def]; rw [totalEnzyme_def] at hET_pos
      rw [show z₀ - (z₀ - e₀) / 2 = (z₀ + e₀) / 2 by ring,
        show e₀ + (z₀ - e₀) / 2 = (z₀ + e₀) / 2 by ring]
      positivity
    nlinarith [nullclinePlus_pos hK_pos hET_pos.le (apexW z₀ e₀)]
  let E : ℝ → ℝ := fun s ↦ (γ s).2 - nullclineMinus K z₀ e₀ (γ s).1
  let V : ℝ → ℝ := fun s ↦ (E s) ^ 2
  let dh : ℝ → ℝ := fun w ↦ (z₀ - e₀ - 2 * w) / Real.sqrt (nullclineDisc K z₀ e₀ w)
  let V' : ℝ → ℝ := fun s ↦
    2 * E s * ((iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).2 - dh (γ s).1 * (k₂ * (γ s).2))
  have hE_cont : ContinuousOn E (Ici 0) := by
    have hnh : Continuous (nullclineMinus K z₀ e₀) := by
      rw [nullclineMinus_def, nullclineDisc_def]; fun_prop
    exact (continuous_snd.comp_continuousOn hsol.continuousOn).sub
      (hnh.comp_continuousOn (continuous_fst.comp_continuousOn hsol.continuousOn))
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
    have hw : HasDerivWithinAt (fun r ↦ (γ r).1) (k₂ * (γ s).2) (Ici s) s := by
      have hw0 : HasDerivWithinAt (fun r ↦ (γ r).1)
          (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).1 (Ici s) s := (hsol.hasDerivWithinAt_Ici hs).fst
      rwa [iazaWCField_fst] at hw0
    have hc : HasDerivWithinAt (fun r ↦ (γ r).2)
        (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).2 (Ici s) s := (hsol.hasDerivWithinAt_Ici hs).snd
    have hcomp := (hasDerivAt_nullclineMinus hK_pos hET_pos.le (γ s).1).comp_hasDerivWithinAt s hw
    exact ((hc.fun_sub hcomp).pow 2).congr_deriv (by dsimp [V', E, dh]; ring)
  set C := epsTotal k₁ 0 k₂ z₀ e₀ * lamZ
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(k₁ * φ) * V s + (k₁ * φ) * C ^ 2 := by
    intro s hs
    have hs_mem := hmem s hs
    rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff] at hs_mem
    rcases hs_mem with ⟨⟨hw0, hc0, _, _, hw_z⟩, hc_lam⟩
    have hplus_gap : φ ≤ nullclinePlus K z₀ e₀ (γ s).1 - (γ s).2 := by
      have hdisc_ge : φ ^ 2 ≤ nullclineDisc K z₀ e₀ (γ s).1 := by
        rw [hφ_eq, gammaParam_def, Real.sq_sqrt (by positivity), nullclineDisc_eq_sum_sq]
        linarith [sq_nonneg (z₀ - e₀ - 2 * (γ s).1)]
      have hs_ge : φ ≤ Real.sqrt (nullclineDisc K z₀ e₀ (γ s).1) :=
        (Real.sqrt_sq hφ_pos.le).symm.trans_le (Real.sqrt_le_sqrt hdisc_ge)
      have hlam_eq : lamZ = (K + totalEnzyme z₀ e₀ - φ) / 2 := maxComplex_eq_sub_phiParam K z₀ e₀
      rw [nullclinePlus_apply]; change (γ s).2 ≤ lamZ at hc_lam; linarith
    have hdh_abs : |dh (γ s).1| ≤ totalEnzyme z₀ e₀ / (K + totalEnzyme z₀ e₀) := by
      dsimp [dh]
      have hd_pos : 0 < nullclineDisc K z₀ e₀ (γ s).1 := nullclineDisc_pos hK_pos hET_pos.le _
      have hs_pos : 0 < Real.sqrt (nullclineDisc K z₀ e₀ (γ s).1) := Real.sqrt_pos.mpr hd_pos
      rw [abs_div, abs_of_pos hs_pos, div_le_div_iff₀ hs_pos (by positivity)]
      have hu_le : |z₀ - e₀ - 2 * (γ s).1| ≤ totalEnzyme z₀ e₀ := by
        rw [abs_le, totalEnzyme_def]; exact ⟨by linarith, by linarith⟩
      have hsq : (|z₀ - e₀ - 2 * (γ s).1| * (K + totalEnzyme z₀ e₀)) ^ 2 ≤
          (totalEnzyme z₀ e₀ * Real.sqrt (nullclineDisc K z₀ e₀ (γ s).1)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hd_pos.le, nullclineDisc_eq_sum_sq]
        have hu_sq : (z₀ - e₀ - 2 * (γ s).1) ^ 2 ≤ totalEnzyme z₀ e₀ ^ 2 := by
          simpa [sq] using mul_self_le_mul_self (abs_nonneg _) hu_le
        have hK2 : 0 ≤ K * (K + 2 * totalEnzyme z₀ e₀) := by positivity
        nlinarith
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
    have hC_eq : (totalEnzyme z₀ e₀ / (K + totalEnzyme z₀ e₀)) * (k₂ * lamZ) = k₁ * φ * C := by
      have hC_def : C = (totalEnzyme z₀ e₀ / (K + totalEnzyme z₀ e₀) *
          (vanSlykeConst k₁ k₂ / K) * (K / φ)) * lamZ := by
        dsimp [C, K]; rw [epsTotal_def, ← hφ_def]
      have hK_vs : vanSlykeConst k₁ k₂ = K := by
        dsimp [K]; rw [michaelisConst_def, vanSlykeConst_def, zero_add]
      have hk₂_K : k₂ = k₁ * K := by
        dsimp [K]; rw [michaelisConst_def, zero_add]; field_simp [hk₁.ne']
      rw [hC_def, hK_vs, div_self hK_pos.ne', hk₂_K]
      field_simp [hφ_pos.ne', (show K + totalEnzyme z₀ e₀ ≠ 0 by positivity)]
    have hprod_le : |dh (γ s).1 * (k₂ * (γ s).2)| ≤ k₁ * φ * C := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hk₂.le hc0), ← hC_eq]
      exact mul_le_mul hdh_abs (mul_le_mul_of_nonneg_left hc_lam hk₂.le)
        (by positivity) (by positivity)
    have hcross : 2 * E s * (-dh (γ s).1 * (k₂ * (γ s).2)) ≤
        k₁ * φ * (E s) ^ 2 + k₁ * φ * C ^ 2 := by
      have h1 : -E s * (dh (γ s).1 * (k₂ * (γ s).2)) ≤
          |E s| * |dh (γ s).1 * (k₂ * (γ s).2)| := by
        simpa [abs_mul] using neg_le_abs (E s * (dh (γ s).1 * (k₂ * (γ s).2)))
      have h2 := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg (E s))
      have hyoung : 2 * |E s| * C ≤ (E s) ^ 2 + C ^ 2 := by
        linarith [sq_nonneg (|E s| - C), sq_abs (E s)]
      linarith [mul_le_mul_of_nonneg_left hyoung (mul_pos hk₁ hφ_pos).le]
    have hc_fac : (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).2 =
        -k₁ * (nullclinePlus K z₀ e₀ (γ s).1 - (γ s).2) * E s := by
      rw [iazaWCField_snd_eq_mul_nullclines hk₁ le_rfl hk₂.le (by linarith), ← show K = _ from rfl]
      dsimp [E]; ring
    have hdiss : 2 * E s * (iazaWCField k₁ 0 k₂ z₀ e₀ (γ s)).2 ≤ -2 * k₁ * φ * (E s) ^ 2 := by
      rw [hc_fac]; nlinarith [mul_le_mul_of_nonneg_left hplus_gap hk₁.le, sq_nonneg (E s)]
    dsimp [V', V]; linarith
  have hgr : V t ≤ V 0 * Real.exp (-(k₁ * φ) * t) +
      (k₁ * φ) * C ^ 2 / (k₁ * φ) * (1 - Real.exp (-(k₁ * φ) * t)) := by
    simpa [V] using ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (mul_pos hk₁ hφ_pos)
      (hE_cont.pow 2) hV_deriv hV_le ht
  have hC2_div : (k₁ * φ) * C ^ 2 / (k₁ * φ) * (1 - Real.exp (-(k₁ * φ) * t)) ≤ C ^ 2 := by
    rw [mul_div_cancel_left₀ _ (mul_pos hk₁ hφ_pos).ne']
    exact mul_le_of_le_one_right (sq_nonneg C) (by linarith [Real.exp_pos (-(k₁ * φ) * t)])
  have hV_bd : V t ≤ V 0 * Real.exp (-k₁ * φ * t) + C ^ 2 := by
    rw [show -k₁ * φ * t = -(k₁ * φ) * t by ring]; linarith
  have hdiv := div_le_div_of_nonneg_right hV_bd (sq_nonneg lamZ)
  have hq (s : ℝ) : V s / lamZ ^ 2 =
      ((γ s).2 / lamZ - nullclineMinus K z₀ e₀ (γ s).1 / lamZ) ^ 2 := by
    dsimp [V, E]; rw [← sub_div, div_pow]
  have hC_div : C ^ 2 / lamZ ^ 2 = (epsTotal k₁ 0 k₂ z₀ e₀) ^ 2 := by
    dsimp [C]; field_simp [hlam_pos.ne']
  rw [add_div, mul_div_right_comm, hq t, hq 0, hC_div, hexp_id] at hdiv; exact hdiv

/-- Global upper bound `ε ≤ √(K / (2 E_T))` on the nullcline-tracking parameter for `km₁ = 0` and
`e₀ ≤ z₀` with `0 < E_T`. -/
theorem epsTotal_le_sqrt_vanSlyke_div {k₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 ≤ k₂) (hle : e₀ ≤ z₀) (hET : 0 < totalEnzyme z₀ e₀) :
    epsTotal k₁ 0 k₂ z₀ e₀ ≤ Real.sqrt (vanSlykeConst k₁ k₂ / (2 * totalEnzyme z₀ e₀)) := by
  rcases hk₂.eq_or_lt with rfl | hk₂_pos
  · simp [epsTotal_def, michaelisConst_def, vanSlykeConst_def]
  · set K := vanSlykeConst k₁ k₂ with hK_def
    have hK_pos : 0 < K := vanSlykeConst_pos hk₁ hk₂_pos
    have hKM_eq : michaelisConst k₁ 0 k₂ = K := by
      rw [michaelisConst_def, hK_def, vanSlykeConst_def, zero_add]
    rw [epsTotal_def, hKM_eq, div_self hK_pos.ne', mul_one, phiParam_of_le hle, gammaParam_def]
    have h1 : totalEnzyme z₀ e₀ / (K + totalEnzyme z₀ e₀) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : K / Real.sqrt (K * (K + 2 * totalEnzyme z₀ e₀)) ≤
        Real.sqrt (K / (2 * totalEnzyme z₀ e₀)) := by
      rw [Real.sqrt_mul hK_pos.le, Real.sqrt_div hK_pos.le]
      have hsK : K / Real.sqrt K = Real.sqrt K := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hK_pos).ne', Real.mul_self_sqrt hK_pos.le]
      rw [← div_div, hsK]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg K)
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
    exact (mul_le_of_le_one_left (by positivity) h1).trans h2

/-- Small-`k₂` asymptotic equivalence `ε / √(K / (2 E_T)) → 1` as `k₂ → 0⁺` for fixed `k₁ > 0`
and `e₀ ≤ z₀` (`0 < E_T`). -/
theorem tendsto_epsTotal_div_sqrt_vanSlyke {k₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hle : e₀ ≤ z₀) (hET : 0 < totalEnzyme z₀ e₀) :
    Tendsto
      (fun k₂ : ℝ ↦
        epsTotal k₁ 0 k₂ z₀ e₀ / Real.sqrt (vanSlykeConst k₁ k₂ / (2 * totalEnzyme z₀ e₀)))
      (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := fun k₂ ↦
    (totalEnzyme z₀ e₀ / (k₂ / k₁ + totalEnzyme z₀ e₀)) *
      (Real.sqrt (2 * totalEnzyme z₀ e₀) / Real.sqrt (k₂ / k₁ + 2 * totalEnzyme z₀ e₀))
  have hg_cont : ContinuousAt g 0 := by
    have hK_cont : ContinuousAt (fun k₂ : ℝ ↦ k₂ / k₁) 0 := continuousAt_id.div_const k₁
    have hc1 : ContinuousAt (fun k₂ : ℝ ↦ totalEnzyme z₀ e₀ / (k₂ / k₁ + totalEnzyme z₀ e₀)) 0 :=
      continuousAt_const.div (hK_cont.add continuousAt_const) (by simp [hET.ne'])
    have hc2 : ContinuousAt
        (fun k₂ : ℝ ↦
          Real.sqrt (2 * totalEnzyme z₀ e₀) / Real.sqrt (k₂ / k₁ + 2 * totalEnzyme z₀ e₀)) 0 :=
      continuousAt_const.div
        (Real.continuous_sqrt.continuousAt.comp (hK_cont.add continuousAt_const))
        (by rw [zero_div, zero_add]; exact (Real.sqrt_pos.mpr (by positivity)).ne')
    exact hc1.mul hc2
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [zero_div, zero_add, zero_add, div_self hET.ne',
      div_self (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    rw [← hg0]; exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k₂ hk₂
  have hk₂' : 0 < k₂ := hk₂
  rw [epsTotal_def, michaelisConst_def, vanSlykeConst_def, zero_add]
  dsimp [g]
  set K := k₂ / k₁
  have hK_pos : 0 < K := div_pos hk₂' hk₁
  have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
  have hs2 : Real.sqrt (2 * totalEnzyme z₀ e₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : Real.sqrt (K + 2 * totalEnzyme z₀ e₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd1 : K + totalEnzyme z₀ e₀ ≠ 0 := by positivity
  rw [div_self hK_pos.ne', mul_one, phiParam_of_le hle, gammaParam_def,
    Real.sqrt_mul hK_pos.le, Real.sqrt_div hK_pos.le]
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
  field_simp [hsK, hs2, hs3, hd1]; rw [hsq]

/-! ## 2. Reversibility as a Dynamic Imperfection and Proximity to `S₁` -/

/-- Fast-fiber scalar drift `k₁ (e₀ + w - c) (z₀ - c - w) - km₁ c` for the reversible non-catalytic
(`k₂ = 0`) system. -/
def reversibleLayerDrift (k₁ km₁ z₀ e₀ w c : ℝ) : ℝ :=
  k₁ * (e₀ + w - c) * (z₀ - c - w) - km₁ * c

theorem reversibleLayerDrift_def (k₁ km₁ z₀ e₀ w : ℝ) :
    reversibleLayerDrift k₁ km₁ z₀ e₀ w =
      fun c ↦ k₁ * (e₀ + w - c) * (z₀ - c - w) - km₁ * c := Eq.refl _

@[simp, grind =] theorem reversibleLayerDrift_apply (k₁ km₁ z₀ e₀ w c : ℝ) :
    reversibleLayerDrift k₁ km₁ z₀ e₀ w c =
      k₁ * (e₀ + w - c) * (z₀ - c - w) - km₁ * c := Eq.refl _

/-- At `k₂ = 0` with `0 < k₁`, `0 ≤ km₁`, `0 ≤ z₀`, `0 ≤ e₀`, the equilibrium locus of
`iazaWCField k₁ km₁ 0 z₀ e₀` is the union of the graphs of `nullclineMinus K_S z₀ e₀` and
`nullclinePlus K_S z₀ e₀` (`K_S = dissocConst k₁ km₁`). -/
theorem iazaWCField_zero_cat_eq_zero_iff {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) (p : ℝ × ℝ) :
    iazaWCField k₁ km₁ 0 z₀ e₀ p = 0 ↔
      p.2 = nullclineMinus (dissocConst k₁ km₁) z₀ e₀ p.1 ∨
        p.2 = nullclinePlus (dissocConst k₁ km₁) z₀ e₀ p.1 := by
  have hm : michaelisConst k₁ km₁ 0 = dissocConst k₁ km₁ := by
    rw [michaelisConst_def, dissocConst_def, add_zero]
  have hfac : (iazaWCField k₁ km₁ 0 z₀ e₀ p).2 =
      k₁ * (p.2 - nullclineMinus (dissocConst k₁ km₁) z₀ e₀ p.1) *
        (p.2 - nullclinePlus (dissocConst k₁ km₁) z₀ e₀ p.1) := by
    rw [iazaWCField_snd_eq_mul_nullclines hk₁ hkm₁ le_rfl (add_nonneg hz₀ he₀), hm]
  simp only [Prod.ext_iff, iazaWCField_fst, zero_mul, Prod.fst_zero, Prod.snd_zero, true_and, hfac,
    mul_assoc, mul_eq_zero, or_iff_right hk₁.ne', sub_eq_zero]

/-- For `0 < k₁`, `0 < km₁`, `0 ≤ z₀`, `0 ≤ e₀` (`K_S = dissocConst k₁ km₁ > 0`), the `k₂ = 0`
critical manifold splits into two globally disjoint curves separated vertically by at least
`gammaParam K_S z₀ e₀ > 0`, with minimum achieved at `apexW z₀ e₀`. -/
theorem reversible_nullcline_gap {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    let K_S := dissocConst k₁ km₁
    {p : ℝ × ℝ | iazaWCField k₁ km₁ 0 z₀ e₀ p = 0} =
        {p | p.2 = nullclineMinus K_S z₀ e₀ p.1} ∪
          {p | p.2 = nullclinePlus K_S z₀ e₀ p.1} ∧
      0 < gammaParam K_S z₀ e₀ ∧
      nullclinePlus K_S z₀ e₀ (apexW z₀ e₀) -
          nullclineMinus K_S z₀ e₀ (apexW z₀ e₀) = gammaParam K_S z₀ e₀ ∧
      (∀ w, gammaParam K_S z₀ e₀ ≤
        nullclinePlus K_S z₀ e₀ w - nullclineMinus K_S z₀ e₀ w) ∧
      (∀ w, nullclineMinus K_S z₀ e₀ w < nullclinePlus K_S z₀ e₀ w) ∧
      {p : ℝ × ℝ | p.2 = nullclineMinus K_S z₀ e₀ p.1} ∩
          {p | p.2 = nullclinePlus K_S z₀ e₀ p.1} = ∅ := by
  intro K_S
  have hKS : 0 < K_S := by dsimp [K_S]; rw [dissocConst_def]; positivity
  have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ he₀
  have hgam_pos : 0 < gammaParam K_S z₀ e₀ := by
    rw [gammaParam_def]; exact Real.sqrt_pos.mpr (by positivity)
  have hdiff : ∀ w, nullclinePlus K_S z₀ e₀ w - nullclineMinus K_S z₀ e₀ w =
      Real.sqrt (nullclineDisc K_S z₀ e₀ w) := fun w ↦ by
    rw [nullclinePlus_apply, nullclineMinus_apply]; ring
  have hapex : nullclineDisc K_S z₀ e₀ (apexW z₀ e₀) = K_S * (K_S + 2 * totalEnzyme z₀ e₀) := by
    rw [nullclineDisc_eq_sum_sq, apexW_def]; ring
  have hge : ∀ w, gammaParam K_S z₀ e₀ ≤
      nullclinePlus K_S z₀ e₀ w - nullclineMinus K_S z₀ e₀ w := fun w ↦ by
    rw [hdiff, gammaParam_def]
    exact Real.sqrt_le_sqrt
      (by rw [nullclineDisc_eq_sum_sq]; linarith [sq_nonneg (z₀ - e₀ - 2 * w)])
  have hlt : ∀ w, nullclineMinus K_S z₀ e₀ w < nullclinePlus K_S z₀ e₀ w :=
    fun w ↦ by linarith [hgam_pos, hge w]
  refine ⟨Set.ext fun p ↦ iazaWCField_zero_cat_eq_zero_iff hk₁ hkm₁.le hz₀ he₀ p,
    hgam_pos, by rw [hdiff, hapex, gammaParam_def], hge, hlt,
    eq_empty_iff_forall_notMem.mpr fun p hp ↦ (hlt p.1).ne (hp.1.symm.trans hp.2)⟩

/-- Uniform normal hyperbolicity and nonlinear stability for `k₂ = 0` and `km₁ > 0`: for every
`w : ℝ`, `nullclineMinus K_S z₀ e₀ w` is locally asymptotically stable with transverse eigenvalue
`-k₁ √Δ < 0`, while `nullclinePlus K_S z₀ e₀ w` is Lyapunov unstable with eigenvalue
`+k₁ √Δ > 0`. -/
theorem reversibleLayer_uniform_hyperbolicity {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) (w : ℝ) :
    let K_S := dissocConst k₁ km₁
    let s := Real.sqrt (nullclineDisc K_S z₀ e₀ w)
    reversibleLayerDrift k₁ km₁ z₀ e₀ w (nullclineMinus K_S z₀ e₀ w) = 0 ∧
      deriv (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (nullclineMinus K_S z₀ e₀ w) = -k₁ * s ∧
      -k₁ * s < 0 ∧
      ODE.IsLocallyAsymptoticallyStable
        (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (nullclineMinus K_S z₀ e₀ w) ∧
      reversibleLayerDrift k₁ km₁ z₀ e₀ w (nullclinePlus K_S z₀ e₀ w) = 0 ∧
      deriv (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (nullclinePlus K_S z₀ e₀ w) = k₁ * s ∧
      0 < k₁ * s ∧
      ¬ ODE.IsLyapunovStable
        (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (nullclinePlus K_S z₀ e₀ w) := by
  intro K_S s
  have hKS : 0 < K_S := by dsimp [K_S]; rw [dissocConst_def]; positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (nullclineDisc_pos hKS (totalEnzyme_nonneg hz₀ he₀) w)
  have hkKS : k₁ * K_S = km₁ := by
    dsimp [K_S]; rw [dissocConst_def]; exact mul_div_cancel₀ km₁ hk₁.ne'
  have hdrift_eq : ∀ c, reversibleLayerDrift k₁ km₁ z₀ e₀ w c =
      (iazaWCField k₁ km₁ 0 z₀ e₀ (w, c)).2 := fun c ↦ by
    rw [iazaWCField_snd, reversibleLayerDrift_apply]; ring
  have hf_minus : reversibleLayerDrift k₁ km₁ z₀ e₀ w (nullclineMinus K_S z₀ e₀ w) = 0 := by
    rw [hdrift_eq]
    exact congrArg Prod.snd
      ((iazaWCField_zero_cat_eq_zero_iff hk₁ hkm₁.le hz₀ he₀ _).mpr (Or.inl rfl))
  have hf_plus : reversibleLayerDrift k₁ km₁ z₀ e₀ w (nullclinePlus K_S z₀ e₀ w) = 0 := by
    rw [hdrift_eq]
    exact congrArg Prod.snd
      ((iazaWCField_zero_cat_eq_zero_iff hk₁ hkm₁.le hz₀ he₀ _).mpr (Or.inr rfl))
  have hd_all : ∀ c, HasDerivAt (reversibleLayerDrift k₁ km₁ z₀ e₀ w)
      (k₁ * (2 * c - totalEnzyme z₀ e₀) - km₁) c := fun c ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ km₁ * x) km₁ c := by
      simpa using (hasDerivAt_id c).const_mul km₁
    exact ((hasDerivAt_layerFastDrift k₁ z₀ e₀ w c).fun_sub hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [reversibleLayerDrift_apply, layerFastDrift_apply])
  have hd_minus : HasDerivAt (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (-k₁ * s)
      (nullclineMinus K_S z₀ e₀ w) :=
    (hd_all _).congr_deriv (by rw [nullclineMinus_apply]; dsimp [s]; linear_combination hkKS)
  have hd_plus : HasDerivAt (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (k₁ * s)
      (nullclinePlus K_S z₀ e₀ w) :=
    (hd_all _).congr_deriv (by rw [nullclinePlus_apply]; dsimp [s]; linear_combination hkKS)
  have hneg : -k₁ * s < 0 := by nlinarith
  have hpos : 0 < k₁ * s := mul_pos hk₁ hs_pos
  have hc1 : ContDiffAt ℝ 1 (reversibleLayerDrift k₁ km₁ z₀ e₀ w) (nullclinePlus K_S z₀ e₀ w) := by
    rw [reversibleLayerDrift_def]; fun_prop
  exact ⟨hf_minus, hd_minus.deriv, hneg,
    isLocallyAsymptoticallyStable_scalar_of_deriv_neg hf_minus hd_minus hneg,
    hf_plus, hd_plus.deriv, hpos,
    not_isLyapunovStable_scalar_of_deriv_pos hf_plus hc1 hd_plus hpos⟩

/-- Positive unbinding `km₁ > 0` destroys the positive invariance of `critBranch1 z₀` whenever
`0 < z₀` (`0 < k₁, 0 ≤ k₂, 0 ≤ e₀`), eliminating the irreversible faux Canard line. -/
theorem not_isPositivelyInvariant_critBranch1_of_pos {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂) (hz₀ : 0 < z₀) (he₀ : 0 ≤ e₀) :
    ¬ ODE.IsPositivelyInvariant (iazaWCField k₁ km₁ k₂ z₀ e₀) (critBranch1 z₀) := by
  intro hinv
  let w₀ := max 0 (apexW z₀ e₀)
  let p₀ : ℝ × ℝ := (w₀, z₀ - w₀)
  have hw₀_nn : 0 ≤ w₀ := le_max_left 0 _
  have hw₀_ge : (z₀ - e₀) / 2 ≤ w₀ := by rw [← apexW_def]; exact le_max_right 0 _
  have hc₀_pos : 0 < z₀ - w₀ := by
    rcases le_total (apexW z₀ e₀) 0 with h | h
    · dsimp [w₀]; rw [max_eq_left h]; linarith
    · dsimp [w₀]; rw [max_eq_right h, apexW_def]; linarith
  have hp₀_lam : p₀ ∈ invariantRegionLambda z₀ e₀ := by
    rw [mem_invariantRegionLambda_iff, totalEnzyme_def]; dsimp [p₀]
    exact ⟨hw₀_nn, hc₀_pos.le, by linarith, by linarith, le_rfl⟩
  have hp₀_S1 : p₀ ∈ critBranch1 z₀ := by
    rw [mem_critBranch1_iff]; exact ⟨hw₀_nn, hc₀_pos.le, rfl⟩
  obtain ⟨γ, hsol, _, _⟩ := existsUnique_globalForwardODESol_lambda hk₁.le hkm₁.le hk₂ hp₀_lam
  rw [ODE.isPositivelyInvariant_iff] at hinv
  have hmem : ∀ t ≥ 0, γ t ∈ critBranch1 z₀ :=
    hinv γ (by rwa [hsol.apply_zero]) (by rwa [hsol.apply_zero])
  let g : ℝ → ℝ := fun s ↦ z₀ - ((γ s).1 + (γ s).2)
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hsol.apply_zero]; dsimp [p₀]; ring
  have hw0 : HasDerivWithinAt (fun s ↦ (γ s).1)
      (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ 0)).1 (Ici 0) 0 := (hsol.hasDerivWithinAt le_rfl).fst
  have hc0 : HasDerivWithinAt (fun s ↦ (γ s).2)
      (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ 0)).2 (Ici 0) 0 := (hsol.hasDerivWithinAt le_rfl).snd
  have hdg : HasDerivWithinAt g (km₁ * (z₀ - w₀)) (Ici 0) 0 :=
    ((hasDerivWithinAt_const 0 (Ici 0) z₀).fun_sub (hw0.fun_add hc0)).congr_deriv
      (by rw [hsol.apply_zero, iazaWCField_fst, iazaWCField_snd]; dsimp [p₀]; ring)
  obtain ⟨t, ht_pos, hgt⟩ :=
    exists_pos_of_hasDerivWithinAt_zero_pos hg0 hdg (mul_pos hkm₁ hc₀_pos)
  have hrel := (mem_critBranch1_iff.mp (hmem t ht_pos.le)).2.2
  dsimp [g] at hgt; linarith

/-- Nonnegativity, endpoint vanishing at `w = z₀`, and explicit rational upper bounds for the
vertical gap `(z₀ - w) - nullclineMinus K_M z₀ e₀ w` between `S₁` and `h^-(w)` on `[0, z₀]` when
`0 < K_M` and `0 ≤ z₀ ≤ e₀`. -/
theorem branch1_sub_nullclineMinus_bounds {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (hz_le : z₀ ≤ e₀) :
    nullclineMinus K_M z₀ e₀ z₀ = 0 ∧
      (∀ w ∈ Icc 0 z₀, 0 ≤ (z₀ - w) - nullclineMinus K_M z₀ e₀ w) ∧
      (∀ w ∈ Icc 0 z₀,
        (z₀ - w) - nullclineMinus K_M z₀ e₀ w ≤
          (z₀ - w) * K_M / (K_M + e₀ - z₀ + 2 * w)) ∧
      (∀ w ∈ Icc 0 z₀,
        (z₀ - w) - nullclineMinus K_M z₀ e₀ w ≤ z₀ * K_M / (K_M + e₀ - z₀)) := by
  have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ (hz₀.trans hz_le)
  have hz_end : nullclineMinus K_M z₀ e₀ z₀ = 0 := by
    have hprod := nullclineMinus_mul_nullclinePlus (nullclineDisc_nonneg hKM.le hET z₀)
    rw [sub_self, zero_mul] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right (nullclinePlus_pos hKM hET z₀).ne'
  have hbase_pos : 0 < K_M + e₀ - z₀ := by linarith
  have hpt : ∀ w ∈ Icc 0 z₀,
      0 ≤ (z₀ - w) - nullclineMinus K_M z₀ e₀ w ∧
        (z₀ - w) - nullclineMinus K_M z₀ e₀ w ≤
          (z₀ - w) * K_M / (K_M + e₀ - z₀ + 2 * w) := by
    rintro w ⟨hw0, hwz⟩
    let A := K_M + e₀ - z₀ + 2 * w
    have hA_pos : 0 < A := by dsimp [A]; linarith
    have hdisc_id : nullclineDisc K_M z₀ e₀ w = A ^ 2 + 4 * K_M * (z₀ - w) := by
      rw [nullclineDisc_eq_sum_sq, totalEnzyme_def]; dsimp [A]; ring
    have hdisc_ge : A ^ 2 ≤ nullclineDisc K_M z₀ e₀ w := by
      rw [hdisc_id]
      have h4 : 0 ≤ 4 * K_M * (z₀ - w) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hs_ge : A ≤ Real.sqrt (nullclineDisc K_M z₀ e₀ w) :=
      (Real.sqrt_sq hA_pos.le).symm.trans_le (Real.sqrt_le_sqrt hdisc_ge)
    have hgap_eq : (z₀ - w) - nullclineMinus K_M z₀ e₀ w =
        (Real.sqrt (nullclineDisc K_M z₀ e₀ w) - A) / 2 := by
      rw [nullclineMinus_apply, totalEnzyme_def]; dsimp [A]; ring
    refine ⟨by rw [hgap_eq]; linarith, ?_⟩
    rw [hgap_eq, div_le_div_iff₀ zero_lt_two hA_pos]
    have hsq_s : Real.sqrt (nullclineDisc K_M z₀ e₀ w) ^ 2 = A ^ 2 + 4 * K_M * (z₀ - w) := by
      rw [Real.sq_sqrt (nullclineDisc_nonneg hKM.le hET w), hdisc_id]
    nlinarith [sq_nonneg (Real.sqrt (nullclineDisc K_M z₀ e₀ w) - A)]
  refine ⟨hz_end, fun w hw ↦ (hpt w hw).1, fun w hw ↦ (hpt w hw).2, fun w hw ↦ ?_⟩
  rcases hw with ⟨hw0, hwz⟩
  refine ((hpt w ⟨hw0, hwz⟩).2).trans ?_
  have hA_pos : 0 < K_M + e₀ - z₀ + 2 * w := by linarith
  calc (z₀ - w) * K_M / (K_M + e₀ - z₀ + 2 * w)
      ≤ z₀ * K_M / (K_M + e₀ - z₀ + 2 * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKM.le) hA_pos.le
    _ ≤ z₀ * K_M / (K_M + e₀ - z₀) :=
        div_le_div_of_nonneg_left (mul_nonneg hz₀ hKM.le) hbase_pos (by linarith)

/-- Intended-domain verification at the benchmark parameter set `k₁ = 10, km₁ = 1/10, k₂ = 1/10,
z₀ = 10, e₀ = 5`, certifying `K_M = 1/50`, `bifurcationPoint 10 5 = (5/2, 15/2)`,
`37/100 < bifurcationGap K_M 10 5 < 38/100`, destruction of `S₁` invariance, and global forward
separation from `(5/2, 15/2)` for the experimental trajectory starting at `(0, 0) ∈ Λ*`. -/
theorem fig7_intended_domain_benchmark :
    let K_M := michaelisConst 10 (1 / 10) (1 / 10)
    K_M = 1 / 50 ∧
      bifurcationPoint 10 5 = (5 / 2, 15 / 2) ∧
      37 / 100 < bifurcationGap K_M 10 5 ∧
      bifurcationGap K_M 10 5 < 38 / 100 ∧
      ¬ ODE.IsPositivelyInvariant (iazaWCField 10 (1 / 10) (1 / 10) 10 5) (critBranch1 10) ∧
      ∃ γ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField 10 (1 / 10) (1 / 10) 10 5) univ (0, 0) γ ∧
        ∀ t ≥ 0, 37 / 100 < dist (γ t) (bifurcationPoint 10 5) := by
  intro K_M
  have hKM : K_M = 1 / 50 := by dsimp [K_M]; rw [michaelisConst_def]; norm_num
  have hbif : bifurcationPoint 10 5 = (5 / 2, 15 / 2) := by
    rw [bifurcationPoint_def, apexW_def, totalEnzyme_def]; ext <;> norm_num
  have hgap_val : bifurcationGap K_M 10 5 = (Real.sqrt 1501 - 1) / 100 := by
    rw [bifurcationGap_eq_half_sub, hKM, totalEnzyme_def]
    rw [show (1 / 50 : ℝ) ^ 2 + 2 * (10 + 5) * (1 / 50) = 1501 / 2500 by norm_num,
      Real.sqrt_div (by norm_num),
      sqrt_eq_of_sq_local (a := 50) (b := 2500) (by norm_num) (by norm_num)]
    ring
  have hs_gt : (38 : ℝ) < Real.sqrt 1501 := by
    rw [← sqrt_eq_of_sq_local (a := 38) (b := 1444) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_lt : Real.sqrt 1501 < 39 := by
    rw [← sqrt_eq_of_sq_local (a := 39) (b := 1521) (by norm_num) (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgap_gt : 37 / 100 < bifurcationGap K_M 10 5 := by rw [hgap_val]; linarith
  have hp0 : ((0, 0) : ℝ × ℝ) ∈ invariantRegionLambdaStar K_M 10 5 :=
    zero_mem_invariantRegionLambdaStar (by rw [hKM]; norm_num) (by norm_num) (by norm_num)
  obtain ⟨γ, hsol, _, _⟩ := existsUnique_globalForwardODESol_lambdaStar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp0
  refine ⟨hKM, hbif, hgap_gt, by rw [hgap_val]; linarith,
    not_isPositivelyInvariant_critBranch1_of_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    γ, hsol, fun t ht ↦ ?_⟩
  have hsol' : ODE.IsGlobalForwardODESol (iazaWCField 10 (1 / 10) (1 / 10) 10 5) univ (γ 0) γ := by
    rwa [hsol.apply_zero]
  have hp0' : γ 0 ∈ invariantRegionLambdaStar K_M 10 5 := by rwa [hsol.apply_zero]
  have hbd := (prop4_bifurcation_distance (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hsol' hp0' ht).2.1
  exact hgap_gt.trans_le hbd

end Papers.arxiv_2109_03957
