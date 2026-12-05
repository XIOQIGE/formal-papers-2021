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

public import PaperLib.Analysis.ODE.FenichelProjection
public import PaperLib.Dynamics.Flow.SlowManifold
public import Papers.arxiv_2109_03957.PhasePlane

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tikhonov--Fenichel Reductions, Layer Limits, Singular Breakdown, and Center Manifold

Formalizes the Tikhonov--Fenichel singular perturbation reductions ($\pi_1^{\star}$ and
$\pi_2^{\star}$), layer problems, closed-form logistic sQSSA solution, loss of normal
hyperbolicity at $\pi^{\ddagger}$, and small-$E_T$ transcritical center manifold reduction from
Section 3, Section 4, and the Appendix of Eilertsen, Tyczynska, and Schnell
(`arXiv:2109.03957v2`), verified under standard Lean axioms.

## Main declarations

- **Small-`k₁` TFPV `π₁*`**: `iazaZCField_smallK1_eq`, `printedPi1Perturbation`,
  `repairedPi1Perturbation`, `erratum_spf_pi1_counterexample`, `pi1FiberMatrix`,
  `pi1ConstraintGrad`, `pi1_normalHyperbolic`, `pi1_fenichelMatrixProj_entries`,
  `pi1_fenichelReducedField_eq`, `standardZQSSA_ne_classicalZQSSA`,
  `standardZQSSA_sub_classicalZQSSA`, `classicalZQSSA_div_standardZQSSA_tendsto_one`.
- **Small-`k₁` layer and logistic IVP**: `iazaZCField_k1_zero`, `smallK1_layer_solution`,
  `erratum_eq39_layer_sign_counterexample`, `standardZQSSA_zero_ic_and_sol_at_zero`,
  `standardZQSSASol_isGlobalForwardODESol`, `fig4_benchmark_small_eps1`.
- **Small-`k₂` TFPV `π₂*`, Appendix (first subsection), and layer**: `printedAppAF`, `printedAppAG`,
  `erratum_appendixA_counterexample`, `repairedAppAF`, `repairedAppAG`, `appAN`,
  `iazaZCField_smallK2_eq`, `appADf`, `hasFDerivAt_repairedAppAF`,
  `appA_fenichelReducedField_eq_slowWZQSSA`,
  `wcStandard_fenichelReducedField_eq_totalWQSSA`, `smallK2_layer_conservation`,
  `smallK2_layer_convergence`, `erratum_pqssa2_counterexample`, `fig5_top_and_bottom_benchmarks`.
- **Singular breakdown at `π‡`**: `iazaWCField_piDagger_eq_zero_iff`,
  `critBranch1_inter_critBranch2`, `piDagger_loss_of_normalHyperbolicity`.
- **Small-`E_T` normal form and Appendix (second subsection)**:
  `standardZQSSA_transcritical_normalForm`,
  `iazaZCField_smallET_zero_eq`, `iazaExtendedField`, `iazaExtendedField_eq_iazaZCField`,
  `centerManifoldQuad`, `tangencyResidual_centerManifoldQuad_eq`,
  `centerManifoldQuad_unique_coeffs`, `iazaZCField_on_centerManifold`.

## Source correspondence and formalization notes

Formalized from `sm_12-preprint.tex` (`arXiv:2109.03957v2`),
Sections `\label{GSPT}`, `\label{DTFPV}`, and the unnumbered `Appendix` subsections. Documents
and repairs four compiled-source discrepancies with physical-parameter counterexamples:
`\label{SPF}`/`\label{ingred}` (Eqs. (32)--(33)) missing factor `2` off `c = 0`
(`erratum_spf_pi1_counterexample`), Eq. (39) layer sign `+(K_S / K_M)` vs. `-(K_S / K_M)`
(`erratum_eq39_layer_sign_counterexample`), `\label{pQSSA2}` (Eq. (42a)) `z₀ - λ_Z` overshoot when
`e₀ < z₀` (`erratum_pqssa2_counterexample`), and omitted minus signs in the first Appendix
subsection (`erratum_appendixA_counterexample`).
-/

public section

namespace Papers.arxiv_2109_03957

open Filter Matrix Metric Real Set Topology

/-! ## 1. TFPV `π₁* = [0, k₂, k₋₁, E_T]` — Small `k₁` Limit -/

/-- Exact singular-perturbation decomposition of `iazaZCField (ε * k₁Star) km₁ k₂ E_T`
separating the `O(1)` fast linear fiber `(km₁ * c, -(km₁ + k₂) * c)` from the `O(ε)` slow
perturbation. -/
theorem iazaZCField_smallK1_eq (ε k₁Star km₁ k₂ E_T z c : ℝ) :
    iazaZCField (ε * k₁Star) km₁ k₂ E_T (z, c) =
      (km₁ * c, -(km₁ + k₂) * c) +
        ε • (-k₁Star * (E_T - z) * z + 2 * k₁Star * z * c,
          k₁Star * (E_T - z) * z - 2 * k₁Star * z * c) := by
  rw [iazaZCField_apply]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

/-- Perturbation vector `(-k₁Star * (E_T - z) * z + k₁Star * z * c,
k₁Star * (E_T - z) * z - k₁Star * z * c)` omitting the factor of `2` on `k₁Star * z * c`. -/
def printedPi1Perturbation (k₁Star E_T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁Star * (E_T - p.1) * p.1 + k₁Star * p.1 * p.2,
    k₁Star * (E_T - p.1) * p.1 - k₁Star * p.1 * p.2)
theorem printedPi1Perturbation_def (k₁Star E_T : ℝ) :
    printedPi1Perturbation k₁Star E_T = fun p ↦
      (-k₁Star * (E_T - p.1) * p.1 + k₁Star * p.1 * p.2,
        k₁Star * (E_T - p.1) * p.1 - k₁Star * p.1 * p.2) := Eq.refl _
@[simp, grind =] theorem printedPi1Perturbation_apply (k₁Star E_T z c : ℝ) :
    printedPi1Perturbation k₁Star E_T (z, c) =
      (-k₁Star * (E_T - z) * z + k₁Star * z * c,
        k₁Star * (E_T - z) * z - k₁Star * z * c) := Eq.refl _

/-- Exact `O(ε)` perturbation vector matching `iazaZCField (ε * k₁Star) km₁ k₂ E_T`
identically across all `(z, c) ∈ ℝ²`. -/
def repairedPi1Perturbation (k₁Star E_T : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-k₁Star * (E_T - p.1) * p.1 + 2 * k₁Star * p.1 * p.2,
    k₁Star * (E_T - p.1) * p.1 - 2 * k₁Star * p.1 * p.2)
theorem repairedPi1Perturbation_def (k₁Star E_T : ℝ) :
    repairedPi1Perturbation k₁Star E_T = fun p ↦
      (-k₁Star * (E_T - p.1) * p.1 + 2 * k₁Star * p.1 * p.2,
        k₁Star * (E_T - p.1) * p.1 - 2 * k₁Star * p.1 * p.2) := Eq.refl _
@[simp, grind =] theorem repairedPi1Perturbation_apply (k₁Star E_T z c : ℝ) :
    repairedPi1Perturbation k₁Star E_T (z, c) =
      (-k₁Star * (E_T - z) * z + 2 * k₁Star * z * c,
        k₁Star * (E_T - z) * z - 2 * k₁Star * z * c) := Eq.refl _

/-- Counterexample showing that `printedPi1Perturbation` differs from the exact rescaled field
off `c = 0` at the physical state `(z, c) = (1, 1)` (`(w, c) = (0, 1) ∈ Λ*` for `z₀ = e₀ = 2`,
where `(z, c, e, w) = (1, 1, 1, 0)`), while agreeing identically on `M₀ = {(z, c) | c = 0}`. -/
theorem erratum_spf_pi1_counterexample :
    let k₁Star : ℝ := 1; let km₁ : ℝ := 1 / 10; let k₂ : ℝ := 1 / 10
    let z₀ : ℝ := 2; let e₀ : ℝ := 2; let E_T : ℝ := totalEnzyme z₀ e₀; let ε : ℝ := 1
    let K_M := michaelisConst (ε * k₁Star) km₁ k₂
    (0, 1) ∈ invariantRegionLambdaStar K_M z₀ e₀ ∧
      liftWCTo4D z₀ e₀ (0, 1) .z = 1 ∧ liftWCTo4D z₀ e₀ (0, 1) .c = 1 ∧
      liftWCTo4D z₀ e₀ (0, 1) .e = 1 ∧
      (km₁ * 1, -(km₁ + k₂) * 1) + ε • printedPi1Perturbation k₁Star E_T (1, 1) ≠
        iazaZCField (ε * k₁Star) km₁ k₂ E_T (1, 1) ∧
      ∀ z : ℝ, printedPi1Perturbation k₁Star E_T (z, 0) =
        repairedPi1Perturbation k₁Star E_T (z, 0) := by
  intro k₁Star km₁ k₂ z₀ e₀ E_T ε K_M
  have hmem : (0, 1) ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
    rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff,
      maxComplex_of_le (by norm_num [z₀, e₀]), nullclineMinus_apexW, gammaParam_def]
    dsimp only [K_M, E_T, k₁Star, km₁, k₂, z₀, e₀, ε]
    rw [michaelisConst_def, totalEnzyme_def]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    have hs : Real.sqrt ((1 / 10 + 1 / 10) / (1 * 1) *
        ((1 / 10 + 1 / 10) / (1 * 1) + 2 * (2 + 2))) < 2 := by
      have h2 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show (1 / 10 + 1 / 10 : ℝ) / (1 * 1) *
          ((1 / 10 + 1 / 10) / (1 * 1) + 2 * (2 + 2)) = 41 / 25 by norm_num, ← h2]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num at hs ⊢; linarith
  refine ⟨hmem, by simp [z₀]; norm_num, by simp, by simp [e₀]; norm_num, fun heq ↦ ?_,
    fun z ↦ by simp⟩
  have h1 := congrArg Prod.fst heq
  dsimp only [E_T, k₁Star, km₁, k₂, z₀, e₀, ε] at h1
  rw [iazaZCField_fst, printedPi1Perturbation_apply, totalEnzyme_def] at h1; norm_num at h1

/-- Fast fiber column matrix `N = [km₁, -(km₁ + k₂)]ᵀ` for the small-`k₁` singular limit. -/
def pi1FiberMatrix (km₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then km₁ else -(km₁ + k₂)
theorem pi1FiberMatrix_def (km₁ k₂ : ℝ) :
    pi1FiberMatrix km₁ k₂ = Matrix.of fun i _ ↦ if i = 0 then km₁ else -(km₁ + k₂) := Eq.refl _
@[simp, grind =] theorem pi1FiberMatrix_00 (km₁ k₂ : ℝ) :
    pi1FiberMatrix km₁ k₂ 0 0 = km₁ := Eq.refl _
@[simp, grind =] theorem pi1FiberMatrix_10 (km₁ k₂ : ℝ) :
    pi1FiberMatrix km₁ k₂ 1 0 = -(km₁ + k₂) := Eq.refl _

/-- Critical constraint row matrix `Df = [0, 1]` for the critical manifold `c = 0`. -/
def pi1ConstraintGrad : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else 1
theorem pi1ConstraintGrad_def :
    pi1ConstraintGrad = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 0 else 1 :=
  Eq.refl _
@[simp, grind =] theorem pi1ConstraintGrad_00 : pi1ConstraintGrad 0 0 = 0 := Eq.refl _
@[simp, grind =] theorem pi1ConstraintGrad_01 : pi1ConstraintGrad 0 1 = 1 := Eq.refl _

/-- Normal hyperbolicity of `c = 0` at `π₁*` whenever `km₁ + k₂ ≠ 0`:
`(Df * N) 0 0 = -(km₁ + k₂)`, `IsUnit (Df * N).det`, and `ker Df ⊕ range N` splits `Fin 2 → ℝ`. -/
theorem pi1_normalHyperbolic {km₁ k₂ : ℝ} (hsum : km₁ + k₂ ≠ 0) :
    (pi1ConstraintGrad * pi1FiberMatrix km₁ k₂) 0 0 = -(km₁ + k₂) ∧
      IsUnit (pi1ConstraintGrad * pi1FiberMatrix km₁ k₂).det ∧
      IsCompl
        (LinearMap.ker (LinearMap.toContinuousLinearMap pi1ConstraintGrad.mulVecLin).toLinearMap)
        (LinearMap.range
          (LinearMap.toContinuousLinearMap (pi1FiberMatrix km₁ k₂).mulVecLin).toLinearMap) := by
  have h00 : (pi1ConstraintGrad * pi1FiberMatrix km₁ k₂) 0 0 = -(km₁ + k₂) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit (pi1ConstraintGrad * pi1FiberMatrix km₁ k₂).det := by
    rw [ODE.isUnit_det_mul_fin_one_iff, h00]; exact neg_ne_zero.mpr hsum
  exact ⟨h00, hunit, ODE.isCompl_ker_range_of_twoSidedInv
    (ODE.fenichelMatrix_comp_left_inv hunit) (ODE.fenichelMatrix_comp_right_inv hunit)⟩

/-- Exact entries of the oblique Fenichel projector `Π^M = I - N (Df N)⁻¹ Df` at `π₁*`, and
agreement of `Π^M 0 1 = km₁ / (km₁ + k₂)` with `K_S / K_M` whenever `k₁ ≠ 0`. -/
theorem pi1_fenichelMatrixProj_entries {km₁ k₂ : ℝ} (hsum : km₁ + k₂ ≠ 0) :
    let P := ODE.fenichelMatrixProj (pi1FiberMatrix km₁ k₂) pi1ConstraintGrad
    P 0 0 = 1 ∧ P 0 1 = km₁ / (km₁ + k₂) ∧ P 1 0 = 0 ∧ P 1 1 = 0 ∧
      ∀ {k₁ : ℝ}, k₁ ≠ 0 →
        P 0 1 = dissocConst k₁ km₁ / michaelisConst k₁ km₁ k₂ := by
  intro P
  have h00 : (pi1ConstraintGrad * pi1FiberMatrix km₁ k₂) 0 0 = -(km₁ + k₂) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hP01 : P 0 1 = km₁ / (km₁ + k₂) := by
    simp only [P, ODE.fenichelMatrixProj_fin_one_apply, h00, pi1FiberMatrix_00,
      pi1ConstraintGrad_01, inv_neg]; norm_num; ring
  have hP11 : P 1 1 = 0 := by
    simp only [P, ODE.fenichelMatrixProj_fin_one_apply, h00, pi1FiberMatrix_10,
      pi1ConstraintGrad_01, inv_neg]; norm_num; field_simp [hsum]; ring
  refine ⟨by simp [P, ODE.fenichelMatrixProj_fin_one_apply, h00], hP01,
    by simp [P, ODE.fenichelMatrixProj_fin_one_apply, h00], hP11, fun {k₁} hk₁ ↦ ?_⟩
  rw [hP01, dissocConst_def, michaelisConst_def]; field_simp [hk₁, hsum]

/-- Leading-order Fenichel reduced vector field at `(z, 0)` for `π₁*` (via both
`ODE.fenichelMatrixReducedField` and `ODE.fenichelReducedField`) equals
`(-(k₁Star * k₂ / (km₁ + k₂)) * (E_T - z) * z, 0)`, and scaling by `ε` with `k₁ = ε * k₁Star`
recovers `(standardZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z, 0)`. -/
theorem pi1_fenichelReducedField_eq {km₁ k₂ : ℝ} (hsum : km₁ + k₂ ≠ 0)
    (ε k₁Star E_T z : ℝ) :
    let N := pi1FiberMatrix km₁ k₂
    let Df := pi1ConstraintGrad
    let G₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦
      let p := repairedPi1Perturbation k₁Star E_T (x 0, x 1)
      ![p.1, p.2]
    let x₀ : Fin 2 → ℝ := ![z, 0]
    let r := ODE.fenichelMatrixReducedField (fun _ ↦ N) (fun _ ↦ Df) G₀ x₀
    let rOp := ODE.fenichelReducedField
      (fun _ ↦ LinearMap.toContinuousLinearMap N.mulVecLin)
      (fun _ ↦ LinearMap.toContinuousLinearMap Df.mulVecLin)
      (fun _ ↦ LinearMap.toContinuousLinearMap (Df * N)⁻¹.mulVecLin) G₀ x₀
    r = rOp ∧
      r 0 = -(k₁Star * k₂ / (km₁ + k₂)) * (E_T - z) * z ∧
      r 1 = 0 ∧
      (∀ {k₁ : ℝ}, k₁ = ε * k₁Star → k₁ ≠ 0 →
        ε * r 0 = standardZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z) := by
  intro N Df G₀ x₀ r rOp
  have hr_eq : r = rOp := by
    dsimp [r, rOp]
    rw [ODE.fenichelMatrixReducedField_eq_mulVec, ODE.fenichelReducedField_eq_fenichelProj,
      ← ODE.toContinuousLinearMap_fenichelMatrixProj N Df]; rfl
  obtain ⟨hP00, hP01, hP10, hP11, _⟩ := pi1_fenichelMatrixProj_entries hsum
  have hr0 : r 0 = -(k₁Star * k₂ / (km₁ + k₂)) * (E_T - z) * z := by
    dsimp [r, G₀, x₀]
    rw [ODE.fenichelMatrixReducedField_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hP00, hP01]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, repairedPi1Perturbation_apply]
    field_simp [hsum]; ring
  have hr1 : r 1 = 0 := by
    dsimp [r]
    rw [ODE.fenichelMatrixReducedField_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hP10, hP11]; simp
  refine ⟨hr_eq, hr0, hr1, fun {k₁} hk₁eq hk₁ne ↦ ?_⟩
  rw [hr0, standardZQSSA_apply, michaelisConst_def, hk₁eq]; field_simp [hsum, hk₁ne]

/-- The Fenichel standard zymogen QSSA strictly differs from the classical zymogen QSSA whenever
`k₂ ≠ 0`, `0 < K_M`, `0 < z`, and `z ≠ E_T`. -/
theorem standardZQSSA_ne_classicalZQSSA {k₂ K_M E_T z : ℝ}
    (hk₂ : k₂ ≠ 0) (hKM : 0 < K_M) (hz : 0 < z) (hzE : z ≠ E_T) :
    standardZQSSA k₂ K_M E_T z ≠ classicalZQSSA k₂ K_M E_T z := by
  rw [standardZQSSA_apply, classicalZQSSA_apply]
  have hden : K_M + 2 * z ≠ 0 := by linarith
  intro h
  have hmul : (-(k₂ / K_M) * (E_T - z) * z - -(k₂ / (K_M + 2 * z)) * (E_T - z) * z) *
      (K_M * (K_M + 2 * z)) = 0 := by rw [sub_eq_zero.mpr h, zero_mul]
  field_simp [hKM.ne', hden] at hmul
  have hprod : k₂ * (E_T - z) * z * z = 0 := by linarith
  simp only [mul_eq_zero] at hprod
  rcases hprod with (((hk | hEz) | hz0) | hz0)
  · exact hk₂ hk
  · exact hzE (by linarith)
  · exact hz.ne' hz0
  · exact hz.ne' hz0

/-- Exact algebraic difference between `standardZQSSA` and `classicalZQSSA`, showing that the
discrepancy is `O(k₁²)` as `k₁ → 0`. -/
theorem standardZQSSA_sub_classicalZQSSA {k₁ km₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hsum : km₁ + k₂ ≠ 0) (E_T z : ℝ)
    (hden : km₁ + k₂ + 2 * k₁ * z ≠ 0) :
    standardZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z -
        classicalZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z =
      -2 * k₁ ^ 2 * k₂ * z ^ 2 * (E_T - z) / ((km₁ + k₂) * (km₁ + k₂ + 2 * k₁ * z)) := by
  rw [standardZQSSA_apply, classicalZQSSA_apply, michaelisConst_def]
  have hkm : (km₁ + k₂) / k₁ + 2 * z ≠ 0 := fun h0 ↦ hden (by
    have h1 : ((km₁ + k₂) / k₁ + 2 * z) * k₁ = 0 := by rw [h0, zero_mul]
    field_simp [hk₁] at h1; linarith)
  have hL : -(k₂ / ((km₁ + k₂) / k₁)) * (E_T - z) * z =
      -(k₁ * k₂ * (E_T - z) * z) / (km₁ + k₂) := by field_simp [hk₁, hsum]
  have hR : -(k₂ / ((km₁ + k₂) / k₁ + 2 * z)) * (E_T - z) * z =
      -(k₁ * k₂ * (E_T - z) * z) / (km₁ + k₂ + 2 * k₁ * z) := by field_simp [hk₁, hkm, hden]
  rw [hL, hR, div_sub_div _ _ hsum hden]; congr 1; ring

/-- Asymptotic equivalence of `classicalZQSSA` and `standardZQSSA` as `k₁ → 0⁺`: their ratio
converges to `1`. -/
theorem classicalZQSSA_div_standardZQSSA_tendsto_one {km₁ k₂ E_T z : ℝ}
    (hsum : 0 < km₁ + k₂) (hk₂ : k₂ ≠ 0) (hz : z ≠ 0) (hzE : z ≠ E_T) :
    Tendsto
      (fun k₁ ↦ classicalZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z /
        standardZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z)
      (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun k₁ ↦ classicalZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z /
      standardZQSSA k₂ (michaelisConst k₁ km₁ k₂) E_T z) =ᶠ[𝓝[>] 0]
      (fun k₁ ↦ (km₁ + k₂) / (km₁ + k₂ + 2 * k₁ * z)) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hsum (by positivity) :
      0 < (km₁ + k₂) / (2 * (|z| + 1)))] with k₁ hk₁
    have hpos : 0 < k₁ := hk₁.1
    have hden_pos : 0 < km₁ + k₂ + 2 * k₁ * z := by
      have h1 : k₁ * (2 * (|z| + 1)) < km₁ + k₂ := (lt_div_iff₀ (by positivity)).mp hk₁.2
      nlinarith [neg_abs_le z, abs_nonneg z]
    have hkm2_ne : (km₁ + k₂) / k₁ + 2 * z ≠ 0 := fun h0 ↦ hden_pos.ne' (by
      have h1 : ((km₁ + k₂) / k₁ + 2 * z) * k₁ = 0 := by rw [h0, zero_mul]
      field_simp [hpos.ne'] at h1; linarith)
    rw [classicalZQSSA_apply, standardZQSSA_apply, michaelisConst_def]
    have hL : -(k₂ / ((km₁ + k₂) / k₁ + 2 * z)) * (E_T - z) * z =
        -(k₁ * k₂ * (E_T - z) * z) / (km₁ + k₂ + 2 * k₁ * z) := by
      field_simp [hpos.ne', hkm2_ne, hden_pos.ne']
    have hR : -(k₂ / ((km₁ + k₂) / k₁)) * (E_T - z) * z =
        -(k₁ * k₂ * (E_T - z) * z) / (km₁ + k₂) := by field_simp [hpos.ne', hsum.ne']
    rw [hL, hR]
    field_simp [hk₂, hz, sub_ne_zero.mpr hzE.symm, hpos.ne', hsum.ne', hden_pos.ne']
  refine Tendsto.congr' hev.symm ?_
  have htend : Tendsto (fun k₁ : ℝ ↦ (km₁ + k₂) / (km₁ + k₂ + 2 * k₁ * z)) (𝓝 0)
      (𝓝 ((km₁ + k₂) / (km₁ + k₂ + 2 * 0 * z))) :=
    Tendsto.div tendsto_const_nhds
      (tendsto_const_nhds.add ((tendsto_id.const_mul 2).mul_const z)) (by simpa using hsum.ne')
  simpa [div_self hsum.ne'] using htend.mono_left nhdsWithin_le_nhds

/-! ## 2. Small-`k₁` Layer Problem & Logistic Closed-Form Solution -/

private lemma hasDerivWithinAt_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun r ↦ (f r).1) f'.1 s t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun r ↦ (f r).2) f'.2 s t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma eq_of_hasDerivWithinAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt f 0 (Icc 0 t) s := fun s hs ↦
      (hf s hs.1).mono Icc_subset_Ici_self
    exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs ↦ (hd s hs).differentiableWithinAt)
      (fun s hs ↦ by
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
          (hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hpos s hs))
      ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩

/-- Exact layer vector field at `k₁ = 0`:
`iazaZCField 0 km₁ k₂ E_T (z, c) = (km₁ * c, -(km₁ + k₂) * c)`. -/
@[simp, grind =] theorem iazaZCField_k1_zero (km₁ k₂ E_T : ℝ) (p : ℝ × ℝ) :
    iazaZCField 0 km₁ k₂ E_T p = (km₁ * p.2, -(km₁ + k₂) * p.2) := by
  rw [iazaZCField_apply]; ext <;> dsimp only <;> ring

/-- Exact solution of the `k₁ = 0` layer problem on `[0, ∞)`: `c(t) = c(0) exp(-(km₁ + k₂) t)`,
`z(t) - z(0) = -(km₁ / (km₁ + k₂)) (c(t) - c(0))` (matching `-(K_S / K_M) (c(t) - c(0))` for
`k₁ > 0`), and convergence to `(z(0) + (km₁ / (km₁ + k₂)) c(0), 0)` (in particular `(z₀, 0)` when
`c(0) = 0`). -/
theorem smallK1_layer_solution {km₁ k₂ E_T : ℝ} (hsum : 0 < km₁ + k₂) {η : ℝ → ℝ × ℝ}
    (hη : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt η (iazaZCField 0 km₁ k₂ E_T (η t)) (Ici 0) t) :
    (∀ t ≥ 0, (η t).2 = (η 0).2 * Real.exp (-(km₁ + k₂) * t)) ∧
      (∀ t ≥ 0, (η t).1 - (η 0).1 = -(km₁ / (km₁ + k₂)) * ((η t).2 - (η 0).2)) ∧
      (∀ {k₁ : ℝ}, 0 < k₁ → ∀ t ≥ 0,
        (η t).1 - (η 0).1 =
          -(dissocConst k₁ km₁ / michaelisConst k₁ km₁ k₂) * ((η t).2 - (η 0).2)) ∧
      Tendsto η atTop (𝓝 ((η 0).1 + (km₁ / (km₁ + k₂)) * (η 0).2, 0)) ∧
      ((η 0).2 = 0 → Tendsto η atTop (𝓝 ((η 0).1, 0))) := by
  have hc_deriv : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ (η s).2) (-(km₁ + k₂) * (η t).2) (Ici 0) t := fun t ht ↦ by
    have hs := hasDerivWithinAt_snd (hη t ht); rwa [iazaZCField_k1_zero] at hs
  have hc_eq := ODE.eq_mul_exp_of_hasDerivWithinAt_mul hc_deriv
  have hlin_eq : ∀ t ≥ 0, (km₁ + k₂) * (η t).1 + km₁ * (η t).2 =
      (km₁ + k₂) * (η 0).1 + km₁ * (η 0).2 := fun t ht ↦
    eq_of_hasDerivWithinAt_zero_Ici (fun s hs ↦ by
      refine (((hasDerivWithinAt_fst (hη s hs)).const_mul (km₁ + k₂)).add
        ((hasDerivWithinAt_snd (hη s hs)).const_mul km₁)).congr_deriv ?_
      rw [iazaZCField_k1_zero]; ring) ht
  have hz_eq : ∀ t ≥ 0, (η t).1 - (η 0).1 = -(km₁ / (km₁ + k₂)) * ((η t).2 - (η 0).2) :=
    fun t ht ↦ by have hl := hlin_eq t ht; field_simp [hsum.ne']; linarith
  have hz_eq_k : ∀ {k₁ : ℝ}, 0 < k₁ → ∀ t ≥ 0, (η t).1 - (η 0).1 =
      -(dissocConst k₁ km₁ / michaelisConst k₁ km₁ k₂) * ((η t).2 - (η 0).2) :=
    fun {k₁} hk₁ t ht ↦ by
      rw [hz_eq t ht, dissocConst_def, michaelisConst_def]; congr 2
      field_simp [hk₁.ne', hsum.ne']
  have hc_lim := ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (neg_lt_zero.mpr hsum) hc_deriv
  have hz_lim : Tendsto (fun t ↦ (η t).1) atTop
      (𝓝 ((η 0).1 + (km₁ / (km₁ + k₂)) * (η 0).2)) := by
    have hlim_rhs : Tendsto (fun t ↦ (η 0).1 - (km₁ / (km₁ + k₂)) * ((η t).2 - (η 0).2)) atTop
        (𝓝 ((η 0).1 - (km₁ / (km₁ + k₂)) * (0 - (η 0).2))) :=
      tendsto_const_nhds.sub ((hc_lim.sub tendsto_const_nhds).const_mul (km₁ / (km₁ + k₂)))
    rw [show (η 0).1 - (km₁ / (km₁ + k₂)) * (0 - (η 0).2) =
      (η 0).1 + (km₁ / (km₁ + k₂)) * (η 0).2 by ring] at hlim_rhs
    exact hlim_rhs.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; linarith [hz_eq t ht])
  have hlim : Tendsto η atTop (𝓝 ((η 0).1 + (km₁ / (km₁ + k₂)) * (η 0).2, 0)) := by
    rw [nhds_prod_eq]; exact hz_lim.prodMk hc_lim
  exact ⟨hc_eq, hz_eq, hz_eq_k, hlim, fun hc0 ↦ by simpa [hc0] using hlim⟩

/-- Counterexample showing that the positive-sign relation
`z(t) - z(0) = (km₁ / (km₁ + k₂)) (c(t) - c(0))` fails for `c(0) > 0` in the `k₁ = 0` layer
system: starting at `(z(0), c(0)) = (1, 1)` with `E_T = 4` (`e(0) = 1 > 0`) and `km₁ = k₂ = 1`,
`z(t)` strictly increases while `c(t)` strictly decreases for every `t > 0`. -/
theorem erratum_eq39_layer_sign_counterexample :
    let η : ℝ → ℝ × ℝ := fun t ↦ (1 + (1 - Real.exp (-2 * t)) / 2, Real.exp (-2 * t))
    ODE.IsGlobalForwardODESol (iazaZCField 0 1 1 4) univ (1, 1) η ∧
      ∀ t > 0, (η t).1 - (η 0).1 ≠ (1 / (1 + 1 : ℝ)) * ((η t).2 - (η 0).2) := by
  intro η
  have hsol : ODE.IsGlobalForwardODESol (iazaZCField 0 1 1 4) univ (1, 1) η := by
    refine ⟨by simp [η], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-2)).exp
    have hz : HasDerivAt (fun s : ℝ ↦ 1 + (1 - Real.exp (-2 * s)) / 2)
        (Real.exp (-2 * t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add
        ((((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const 2))).congr_deriv (by ring)
    refine (hz.prodMk hexp).hasDerivWithinAt.congr_deriv ?_
    rw [iazaZCField_k1_zero]; ext <;> dsimp [η] <;> ring
  refine ⟨hsol, fun t ht hEq ↦ ?_⟩
  have hexp_lt : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  dsimp [η] at hEq; norm_num at hEq; linarith

/-- Any global forward solution of `z' = standardZQSSA k₂ K_M E_T z` with initial condition
`z(0) = 0` vanishes identically for all `t ≥ 0`, whereas `standardZQSSASol` satisfies
`z(0) = z₀ ≠ 0` whenever `0 < z₀` and `0 ≤ e₀`. -/
theorem standardZQSSA_zero_ic_and_sol_at_zero {k₂ K_M z₀ e₀ : ℝ} (hz₀ : 0 < z₀) (he₀ : 0 ≤ e₀) :
    (∀ z : ℝ → ℝ, ODE.IsGlobalForwardODESol (standardZQSSA k₂ K_M (totalEnzyme z₀ e₀)) univ 0 z →
      ∀ t ≥ 0, z t = 0) ∧
      standardZQSSASol k₂ K_M z₀ e₀ 0 = z₀ ∧
      standardZQSSASol k₂ K_M z₀ e₀ 0 ≠ 0 := by
  have hzero : ODE.IsGlobalForwardODESol (standardZQSSA k₂ K_M (totalEnzyme z₀ e₀)) univ 0
      (fun _ ↦ 0) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      simpa [standardZQSSA_apply] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)⟩
  have hc1 : ContDiff ℝ 1 (standardZQSSA k₂ K_M (totalEnzyme z₀ e₀)) := by
    rw [standardZQSSA_def]
    exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_id
  have hz0_eq : standardZQSSASol k₂ K_M z₀ e₀ 0 = z₀ := by
    have hET : z₀ + e₀ ≠ 0 := by linarith
    rw [standardZQSSASol_apply, mul_zero, zero_div, Real.exp_zero, mul_one, totalEnzyme_def]
    field_simp [hET]; ring
  exact ⟨fun z hz t ht ↦
    ODE.eqOn_Ici_of_locallyLipschitzOn hc1.locallyLipschitz.locallyLipschitzOn hz hzero ht,
    hz0_eq, hz0_eq.symm ▸ hz₀.ne'⟩

/-- For `0 < k₂`, `0 < K_M`, `0 < z₀`, and `0 ≤ e₀`, `standardZQSSASol k₂ K_M z₀ e₀` is the
unique global forward solution on `[0, ∞)` of `z' = standardZQSSA k₂ K_M E_T z` with `z(0) = z₀`,
stays in `(0, z₀]`, satisfies the complementary logistic ODE for `w = standardWQSSASol`, and
converges to `(0, z₀)` as `t → +∞` whenever `0 < e₀`. -/
theorem standardZQSSASol_isGlobalForwardODESol {k₂ K_M z₀ e₀ : ℝ}
    (hk₂ : 0 < k₂) (hKM : 0 < K_M) (hz₀ : 0 < z₀) (he₀ : 0 ≤ e₀) :
    let E_T := totalEnzyme z₀ e₀
    let z := standardZQSSASol k₂ K_M z₀ e₀
    let w := standardWQSSASol k₂ K_M z₀ e₀
    ODE.IsGlobalForwardODESol (standardZQSSA k₂ K_M E_T) univ z₀ z ∧
      (∀ ζ : ℝ → ℝ, ODE.IsGlobalForwardODESol (standardZQSSA k₂ K_M E_T) univ z₀ ζ →
        EqOn ζ z (Ici 0)) ∧
      (∀ t ≥ 0, z t ∈ Ioc 0 z₀) ∧
      (∀ t : ℝ, HasDerivAt w ((k₂ / K_M) * (E_T - z t) * z t) t) ∧
      (0 < e₀ → Tendsto z atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 z₀)) := by
  intro E_T z w
  have hET : 0 < E_T := totalEnzyme_pos_of_pos_left hz₀ he₀
  have hET_def : totalEnzyme z₀ e₀ = E_T := rfl
  have hET_add : E_T = z₀ + e₀ := totalEnzyme_def z₀ e₀
  have hD_pos : ∀ t : ℝ, 0 < e₀ * Real.exp (k₂ * E_T * t / K_M) + z₀ := fun t ↦ by
    nlinarith [Real.exp_pos (k₂ * E_T * t / K_M)]
  have hz_deriv : ∀ t : ℝ,
      HasDerivAt (standardZQSSASol k₂ K_M z₀ e₀)
        (standardZQSSA k₂ K_M E_T (standardZQSSASol k₂ K_M z₀ e₀ t)) t := fun t ↦ by
    have hDne : e₀ * Real.exp (k₂ * E_T * t / K_M) + z₀ ≠ 0 := (hD_pos t).ne'
    have harg : HasDerivAt (fun s : ℝ ↦ k₂ * E_T * s / K_M) (k₂ * E_T / K_M) t := by
      simpa [div_eq_mul_inv, mul_assoc] using
        ((hasDerivAt_id' t).const_mul (k₂ * E_T)).div_const K_M
    have hD_d := (harg.exp.const_mul e₀).add_const z₀
    rw [standardZQSSASol_def]
    refine ((hasDerivAt_const t (z₀ * totalEnzyme z₀ e₀)).div hD_d hDne).congr_deriv ?_
    rw [standardZQSSA_apply]; dsimp only
    rw [hET_def]; field_simp [hDne, hKM.ne']; rw [hET_add]; ring
  have hz_sol : ODE.IsGlobalForwardODESol (standardZQSSA k₂ K_M E_T) univ z₀ z :=
    ⟨(standardZQSSA_zero_ic_and_sol_at_zero hz₀ he₀).2.1, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (hz_deriv t).hasDerivWithinAt⟩
  have hc1 : ContDiff ℝ 1 (standardZQSSA k₂ K_M E_T) := by
    rw [standardZQSSA_def]
    exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_id
  have hlip := hc1.locallyLipschitz.locallyLipschitzOn (s := univ)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w ((k₂ / K_M) * (E_T - z t) * z t) t := fun t ↦ by
    change HasDerivAt (standardWQSSASol k₂ K_M z₀ e₀) _ t
    rw [standardWQSSASol_def]
    refine ((hasDerivAt_const t z₀).sub (hz_deriv t)).congr_deriv ?_
    dsimp [z]; rw [standardZQSSA_apply]; ring
  have hbounds : ∀ t ≥ 0, z t ∈ Ioc 0 z₀ := fun t ht ↦ by
    have hDp := hD_pos t
    refine ⟨by dsimp [z]; rw [standardZQSSASol_apply]; exact div_pos (mul_pos hz₀ hET) hDp, ?_⟩
    dsimp [z]; rw [standardZQSSASol_apply, div_le_iff₀ hDp]
    have hexp1 : 1 ≤ Real.exp (k₂ * E_T * t / K_M) :=
      Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg hk₂.le hET.le) ht) hKM.le)
    change z₀ * E_T ≤ z₀ * (e₀ * Real.exp (k₂ * E_T * t / K_M) + z₀)
    rw [hET_add] at hexp1 ⊢; nlinarith [mul_le_mul_of_nonneg_left hexp1 he₀]
  refine ⟨hz_sol, fun ζ hζ ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip hζ hz_sol, hbounds,
    hw_deriv, fun he_pos ↦ ?_⟩
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (k₂ * E_T * t / K_M)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (by
      simpa [mul_div_right_comm] using
        tendsto_id.const_mul_atTop (div_pos (mul_pos hk₂ hET) hKM))
  have hD_lim : Tendsto (fun t : ℝ ↦ e₀ * Real.exp (k₂ * E_T * t / K_M) + z₀) atTop atTop :=
    (hexp_lim.const_mul_atTop he_pos).atTop_add tendsto_const_nhds
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    change Tendsto (standardZQSSASol k₂ K_M z₀ e₀) atTop (𝓝 0)
    simp only [standardZQSSASol_def, hET_def]
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := z₀ * E_T)).mul (tendsto_inv_atTop_zero.comp hD_lim)
  have hw_lim : Tendsto w atTop (𝓝 z₀) := by
    change Tendsto (standardWQSSASol k₂ K_M z₀ e₀) atTop (𝓝 z₀)
    rw [standardWQSSASol_def]; simpa only [sub_zero] using tendsto_const_nhds.sub hz_lim
  exact ⟨hz_lim, hw_lim⟩

/-- Small-`ε₁` parameter benchmark (`e₀ = 9, z₀ = 1, k₁ = 2, km₁ = 500, k₂ = 500`): `E_T = 10`,
`K_M = 500`, and `ε₁ = 1 / 51 < 2 / 100`. -/
theorem fig4_benchmark_small_eps1 :
    totalEnzyme 1 9 = 10 ∧
      michaelisConst 2 500 500 = 500 ∧
      eps1 2 500 500 1 9 = 1 / 51 ∧
      eps1 2 500 500 1 9 < 2 / 100 := by
  rw [totalEnzyme_def, michaelisConst_def, eps1_def, totalEnzyme_def]; norm_num

/-! ## 3. TFPV `π₂* = [k₁, 0, k₋₁, E_T]` — Small `k₂` Limit and Appendix A -/

/-- Scalar function `f(z, c) = k₁ * (E_T - z) * z + (km₁ + 2 * k₁ * z) * c` with `+` on the
complex term in place of `-`. -/
def printedAppAF (k₁ km₁ E_T : ℝ) (p : ℝ × ℝ) : ℝ :=
  k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2
theorem printedAppAF_def (k₁ km₁ E_T : ℝ) :
    printedAppAF k₁ km₁ E_T = fun p ↦ k₁ * (E_T - p.1) * p.1 + (km₁ + 2 * k₁ * p.1) * p.2 :=
  Eq.refl _
@[simp, grind =] theorem printedAppAF_apply (k₁ km₁ E_T z c : ℝ) :
    printedAppAF k₁ km₁ E_T (z, c) = k₁ * (E_T - z) * z + (km₁ + 2 * k₁ * z) * c := Eq.refl _

/-- Perturbation vector `G(z, c) = (0, k₂Star * c)` omitting the minus sign on the second
component. -/
def printedAppAG (k₂Star : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (0, k₂Star * p.2)
theorem printedAppAG_def (k₂Star : ℝ) :
    printedAppAG k₂Star = fun p ↦ (0, k₂Star * p.2) := Eq.refl _
@[simp, grind =] theorem printedAppAG_apply (k₂Star z c : ℝ) :
    printedAppAG k₂Star (z, c) = (0, k₂Star * c) := Eq.refl _

/-- Counterexample at `z₀ = e₀ = 2` (`E_T = 4`), `k₁ = km₁ = k₂ = 1`, and physical critical point
`(z, c) = (1, 1)` (`e = E_T - z - 2c = 1 > 0`, `(w, c) = (0, 1) ∈ Λ*`) showing that
`printedAppAF` and `printedAppAG` fail to reconstruct `iazaZCField` and that `printedAppAF` does
not vanish on `c = (E_T - z) z / (K_S + 2z)`. -/
theorem erratum_appendixA_counterexample :
    (0, 1) ∈ invariantRegionLambdaStar (dissocConst 1 1) 2 2 ∧
      classicalComplexQSS (dissocConst 1 1) (totalEnzyme 2 2) 1 = 1 ∧
      printedAppAF 1 1 (totalEnzyme 2 2) (1, 1) • ((-1 : ℝ), (1 : ℝ)) +
          (1 : ℝ) • printedAppAG 1 (1, 1) ≠
        iazaZCField 1 1 1 (totalEnzyme 2 2) (1, 1) ∧
      printedAppAF 1 1 (totalEnzyme 2 2)
          (1, classicalComplexQSS (dissocConst 1 1) (totalEnzyme 2 2) 1) ≠ 0 := by
  have hmem : (0, 1) ∈ invariantRegionLambdaStar (dissocConst 1 1) 2 2 := by
    rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff,
      maxComplex_of_le le_rfl, nullclineMinus_apexW, gammaParam_def, dissocConst_def,
      totalEnzyme_def]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    rw [show (1 : ℝ) / 1 * (1 / 1 + 2 * (2 + 2)) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hmem, by rw [classicalComplexQSS_apply, dissocConst_def, totalEnzyme_def]; norm_num,
    fun heq ↦ ?_,
    by rw [printedAppAF_apply, classicalComplexQSS_apply, dissocConst_def, totalEnzyme_def];
       norm_num⟩
  have h1 := congrArg Prod.fst heq
  rw [printedAppAF_apply, printedAppAG_apply, iazaZCField_fst, totalEnzyme_def] at h1
  norm_num at h1

/-- Exact scalar fast function `f(z, c) = k₁ * (E_T - z) * z - (km₁ + 2 * k₁ * z) * c` for the
small-`k₂` singular perturbation in `(z, c)` coordinates. -/
def repairedAppAF (k₁ km₁ E_T : ℝ) (p : ℝ × ℝ) : ℝ :=
  k₁ * (E_T - p.1) * p.1 - (km₁ + 2 * k₁ * p.1) * p.2
theorem repairedAppAF_def (k₁ km₁ E_T : ℝ) :
    repairedAppAF k₁ km₁ E_T = fun p ↦ k₁ * (E_T - p.1) * p.1 - (km₁ + 2 * k₁ * p.1) * p.2 :=
  Eq.refl _
@[simp, grind =] theorem repairedAppAF_apply (k₁ km₁ E_T z c : ℝ) :
    repairedAppAF k₁ km₁ E_T (z, c) = k₁ * (E_T - z) * z - (km₁ + 2 * k₁ * z) * c := Eq.refl _

/-- Exact `O(ε)` perturbation vector `G(z, c) = (0, -k₂Star * c)` for the small-`k₂` limit. -/
def repairedAppAG (k₂Star : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (0, -k₂Star * p.2)
theorem repairedAppAG_def (k₂Star : ℝ) :
    repairedAppAG k₂Star = fun p ↦ (0, -k₂Star * p.2) := Eq.refl _
@[simp, grind =] theorem repairedAppAG_apply (k₂Star z c : ℝ) :
    repairedAppAG k₂Star (z, c) = (0, -k₂Star * c) := Eq.refl _

/-- Fast fiber column matrix `N = [-1, 1]ᵀ` for the `k₂ → 0` singular perturbation in `(z, c)`. -/
def appAN : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 1
theorem appAN_def : appAN = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then -1 else 1 :=
  Eq.refl _
@[simp, grind =] theorem appAN_00 : appAN 0 0 = -1 := Eq.refl _
@[simp, grind =] theorem appAN_10 : appAN 1 0 = 1 := Eq.refl _

/-- Exact decomposition `iazaZCField k₁ km₁ (ε * k₂Star) E_T (z, c) = f(z, c) • (-1, 1) +
ε • (0, -k₂Star * c)` for the small-`k₂` factored singular perturbation form. -/
theorem iazaZCField_smallK2_eq (k₁ km₁ ε k₂Star E_T z c : ℝ) :
    iazaZCField k₁ km₁ (ε * k₂Star) E_T (z, c) =
      repairedAppAF k₁ km₁ E_T (z, c) • ((-1 : ℝ), (1 : ℝ)) +
        ε • repairedAppAG k₂Star (z, c) := by
  rw [iazaZCField_apply, repairedAppAF_apply, repairedAppAG_apply]
  ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    ring

/-- Constraint Jacobian row matrix `Df(z, c) = [k₁ (E_T - 2 z - 2 c), -(km₁ + 2 k₁ z)]` of
`repairedAppAF`. -/
def appADf (k₁ km₁ E_T : ℝ) (p : ℝ × ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then k₁ * (E_T - 2 * p.1 - 2 * p.2) else -(km₁ + 2 * k₁ * p.1)
theorem appADf_def (k₁ km₁ E_T : ℝ) :
    appADf k₁ km₁ E_T = fun p ↦ Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
      if j = 0 then k₁ * (E_T - 2 * p.1 - 2 * p.2) else -(km₁ + 2 * k₁ * p.1) := Eq.refl _
@[simp, grind =] theorem appADf_00 (k₁ km₁ E_T : ℝ) (p : ℝ × ℝ) :
    appADf k₁ km₁ E_T p 0 0 = k₁ * (E_T - 2 * p.1 - 2 * p.2) := Eq.refl _
@[simp, grind =] theorem appADf_01 (k₁ km₁ E_T : ℝ) (p : ℝ × ℝ) :
    appADf k₁ km₁ E_T p 0 1 = -(km₁ + 2 * k₁ * p.1) := Eq.refl _

/-- Exact Fréchet derivative of `repairedAppAF k₁ km₁ E_T` at any `(z, c) ∈ ℝ²`. -/
theorem hasFDerivAt_repairedAppAF (k₁ km₁ E_T : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (repairedAppAF k₁ km₁ E_T)
      ((k₁ * (E_T - 2 * p.1 - 2 * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(km₁ + 2 * k₁ * p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rw [repairedAppAF_def]
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
  exact (((((hasFDerivAt_const E_T p).fun_sub hf).const_mul k₁).mul hf).fun_sub
    (((hasFDerivAt_const km₁ p).fun_add (hf.const_mul (2 * k₁))).mul hs)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp; ring)

/-- Strict positivity of the slow-`w` Fenichel denominator `K_S^2 + (E_T + 2z) K_S + 2z^2` and
normal hyperbolicity along `c = (E_T - z) z / (K_S + 2z)` (`z ∈ [0, E_T]`) for `0 < k₁, 0 < km₁`,
together with exact equivalence of the oblique Fenichel reduced field with `slowWZQSSA`. -/
theorem appA_fenichelReducedField_eq_slowWZQSSA {k₁ km₁ ε k₂Star E_T z : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hz0 : 0 ≤ z) (hzE : z ≤ E_T) :
    let K_S := dissocConst k₁ km₁
    let c := (E_T - z) * z / (K_S + 2 * z)
    let p := (z, c)
    let Df := appADf k₁ km₁ E_T p
    0 < K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2 ∧
      repairedAppAF k₁ km₁ E_T p = 0 ∧
      (Df * appAN) 0 0 =
        -k₁ * (K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2) / (K_S + 2 * z) ∧
      IsUnit (Df * appAN).det ∧
      ε * ODE.fenichelMatrixReducedField (fun _ ↦ appAN) (fun _ ↦ Df)
        (fun _ ↦ ![0, -k₂Star * c]) ![z, c] 0 =
        slowWZQSSA (ε * k₂Star) K_S E_T z := by
  intro K_S c p Df
  have hKS_def : K_S = km₁ / k₁ := dissocConst_def k₁ km₁
  have hKS : 0 < K_S := by rw [hKS_def]; exact div_pos hkm₁ hk₁
  have hET : 0 ≤ E_T := hz0.trans hzE
  have hden2 : 0 < K_S + 2 * z := by linarith
  have hpoly : 0 < K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2 := by positivity
  have hkm : km₁ = k₁ * K_S := by rw [hKS_def]; field_simp [hk₁.ne']
  have hcrit : repairedAppAF k₁ km₁ E_T p = 0 := by
    dsimp only [p, c]; rw [repairedAppAF_apply, hkm]
    rw [show k₁ * K_S + 2 * k₁ * z = k₁ * (K_S + 2 * z) by ring,
      mul_assoc k₁ (K_S + 2 * z), mul_div_cancel₀ _ hden2.ne']; ring
  have hDfN : (Df * appAN) 0 0 =
      -k₁ * (K_S ^ 2 + (E_T + 2 * z) * K_S + 2 * z ^ 2) / (K_S + 2 * z) := by
    simp only [Df, Matrix.mul_apply, Fin.sum_univ_two, appADf_00, appADf_01, appAN_00, appAN_10]
    dsimp only [p, c]; rw [hkm]; field_simp [hden2.ne']; ring
  have hDfN_ne : (Df * appAN) 0 0 ≠ 0 := by
    rw [hDfN]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk₁.ne') hpoly.ne') hden2.ne'
  refine ⟨hpoly, hcrit, hDfN, (ODE.isUnit_det_mul_fin_one_iff appAN Df).mpr hDfN_ne, ?_⟩
  rw [ODE.fenichelMatrixReducedField_eq_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    ODE.fenichelMatrixProj_fin_one_apply, ODE.fenichelMatrixProj_fin_one_apply, hDfN,
    slowWZQSSA_apply]
  dsimp only [Df, p, c]
  simp only [appAN_00, appADf_01, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    zero_ne_one, mul_zero, zero_sub, hkm]
  field_simp [hden2.ne', hpoly.ne', mul_ne_zero hk₁.ne' hpoly.ne']; ring

/-- Counterexample showing that the altered factor `e₀ - w - c` fails to vanish on the lower
`c`-nullcline `c = h^-(w; K_S)` for positive parameters, whereas `e₀ + w - c` vanishes. -/
theorem erratum_eq37a_wc_counterexample :
    let k₁ : ℝ := 1; let km₁ : ℝ := 1; let z₀ : ℝ := 2; let e₀ : ℝ := 1; let w : ℝ := 1
    let c := nullclineMinus (dissocConst k₁ km₁) z₀ e₀ w
    k₁ * (e₀ - w - c) * (z₀ - c - w) - km₁ * c ≠ 0 ∧
      k₁ * (e₀ + w - c) * (z₀ - c - w) - km₁ * c = 0 := by
  intro k₁ km₁ z₀ e₀ w c
  have hc : c = (4 - Real.sqrt 8) / 2 := by
    dsimp [c, k₁, km₁, z₀, e₀, w]
    rw [nullclineMinus_apply, dissocConst_def, nullclineDisc_apply, totalEnzyme_def]
    congr 2 <;> [norm_num; (congr 1; norm_num)]
  have hgood : k₁ * (e₀ + w - c) * (z₀ - c - w) - km₁ * c = 0 := by
    have h0 := iazaWCField_snd_nullclineMinus (k₁ := 1) (km₁ := 1) (k₂ := 0) (z₀ := 2) (e₀ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
    rw [show michaelisConst 1 1 0 = dissocConst 1 1 by
      rw [michaelisConst_def, dissocConst_def, add_zero], iazaWCField_snd] at h0
    simpa [k₁, km₁, z₀, e₀, w, c] using h0
  refine ⟨fun hbad ↦ ?_, hgood⟩
  have hc_eq1 : c = 1 := by dsimp [k₁, km₁, z₀, e₀, w] at hbad hgood; linarith
  rw [hc_eq1] at hc
  have hsq : (Real.sqrt 8) ^ 2 = 4 := by
    rw [show Real.sqrt 8 = 2 by linarith]; norm_num
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Standard fast/slow Fenichel reduction in `(w, c)` coordinates for small `k₂ = ε * k₂Star`:
instantiates `ODE.fenichelStandardReducedField` and proves tangency to the lower nullcline
`c = h^-(w; K_S)` together with recovery of `w' = totalWQSSA (ε * k₂Star) K_S z₀ e₀ w`. -/
theorem wcStandard_fenichelReducedField_eq_totalWQSSA {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hET : 0 ≤ totalEnzyme z₀ e₀)
    (ε k₂Star w : ℝ) :
    let K_S := dissocConst k₁ km₁
    let c := nullclineMinus K_S z₀ e₀ w
    let g : ℝ × ℝ → ℝ := fun q ↦ k₁ * (e₀ + q.1 - q.2) * (z₀ - q.2 - q.1) - km₁ * q.2
    let Dx : ℝ × ℝ → ℝ →L[ℝ] ℝ :=
      fun q ↦ (k₁ * (z₀ - e₀ - 2 * q.1)) • ContinuousLinearMap.id ℝ ℝ
    let Dy : ℝ × ℝ → ℝ →L[ℝ] ℝ :=
      fun q ↦ (-k₁ * (totalEnzyme z₀ e₀ - 2 * q.2) - km₁) • ContinuousLinearMap.id ℝ ℝ
    let DyInv : ℝ × ℝ → ℝ →L[ℝ] ℝ :=
      fun q ↦ (-k₁ * (totalEnzyme z₀ e₀ - 2 * q.2) - km₁)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let X := nullclineMinus K_S z₀ e₀
    g (w, c) = 0 ∧
      (DyInv (w, c)).comp (Dy (w, c)) = ContinuousLinearMap.id ℝ ℝ ∧
      fderiv ℝ X w = -(DyInv (w, c)).comp (Dx (w, c)) ∧
      ε • ODE.fenichelStandardReducedField Dx DyInv (fun q ↦ k₂Star * q.2) (w, c) =
        (totalWQSSA (ε * k₂Star) K_S z₀ e₀ w,
          -((-(k₁ * (z₀ - e₀ - 2 * w)) / (k₁ * (totalEnzyme z₀ e₀ - 2 * c) + km₁)) *
            totalWQSSA (ε * k₂Star) K_S z₀ e₀ w)) := by
  intro K_S c g Dx Dy DyInv X
  have hKS : 0 < K_S := by dsimp [K_S]; rw [dissocConst_def]; exact div_pos hkm₁ hk₁
  have hKM0 : michaelisConst k₁ km₁ 0 = K_S := by
    dsimp [K_S]; rw [michaelisConst_def, dissocConst_def, add_zero]
  have hg_all : ∀ u : ℝ, g (u, X u) = 0 := fun u ↦ by
    have h0 := iazaWCField_snd_nullclineMinus hk₁ hkm₁.le le_rfl (by rwa [← totalEnzyme_def]) u
    rw [iazaWCField_snd, add_zero, hKM0] at h0; exact h0
  have hDy_ne : -k₁ * (totalEnzyme z₀ e₀ - 2 * c) - km₁ ≠ 0 := by
    have hc_lt : 2 * c < K_S + totalEnzyme z₀ e₀ := by
      dsimp only [c]; rw [nullclineMinus_apply]
      linarith [Real.sqrt_pos.mpr (nullclineDisc_pos hKS hET w)]
    have hkm : km₁ = k₁ * K_S := by dsimp [K_S]; rw [dissocConst_def]; field_simp [hk₁.ne']
    exact (by rw [hkm]; nlinarith : -k₁ * (totalEnzyme z₀ e₀ - 2 * c) - km₁ < 0).ne
  have hleft : (DyInv (w, c)).comp (Dy (w, c)) = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by
      simp only [DyInv, Dy, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hDy_ne, one_mul]
  have hg_fderiv : HasFDerivAt g ((Dx (w, c)).coprod (Dy (w, c))) (w, c) := by
    rw [show g = fun q ↦ (iazaWCField k₁ km₁ 0 z₀ e₀ q).2 from
      funext fun q ↦ by rw [iazaWCField_snd, add_zero]]
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (w, c)
      (hasFDerivAt_iazaWCField k₁ km₁ 0 z₀ e₀ (w, c))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [Dx, Dy, ODE.prodMatrixCLM_apply])
  have hX_fderiv : HasFDerivAt X
      (((z₀ - e₀ - 2 * w) / Real.sqrt (nullclineDisc K_S z₀ e₀ w)) •
        ContinuousLinearMap.id ℝ ℝ) w :=
    (hasDerivAt_nullclineMinus hKS hET w).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [mul_comm])
  have hDX := ODE.implicitGraph_fderiv_eq (Filter.Eventually.of_forall hg_all)
    hg_fderiv hX_fderiv hleft
  refine ⟨hg_all w, hleft, by rw [hX_fderiv.fderiv, hDX], ?_⟩
  simp only [ODE.fenichelStandardReducedField_apply, Dx, DyInv, totalWQSSA_apply, Prod.smul_mk,
    smul_eq_mul, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
  ext
  · dsimp only [c]; ring
  · dsimp only [c]
    rw [show (-k₁ * (totalEnzyme z₀ e₀ - 2 * nullclineMinus K_S z₀ e₀ w) - km₁)⁻¹ =
      -(k₁ * (totalEnzyme z₀ e₀ - 2 * nullclineMinus K_S z₀ e₀ w) + km₁)⁻¹ by
      rw [← inv_neg]; congr 1; ring, div_eq_mul_inv]; ring

/-- Conservation laws of the `k₂ = 0` layer problem in `(z, c, w)` coordinates (`w(t) = w(0)`
and `z(t) + c(t) = z(0) + c(0)`), together with the quadratic ODE satisfied by `c(t)`. -/
theorem smallK2_layer_conservation {k₁ km₁ E_T : ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (iaza3DField k₁ km₁ 0 E_T (γ t)) (Ici 0) t) :
    (∀ t ≥ 0, (γ t).2.2 = (γ 0).2.2) ∧
      (∀ t ≥ 0, (γ t).1 + (γ t).2.1 = (γ 0).1 + (γ 0).2.1) ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ (γ s).2.1)
        (k₁ * ((E_T - (γ 0).1 - (γ 0).2.1 + (γ t).2.1) *
          ((γ 0).1 + (γ 0).2.1 - (γ t).2.1)) -
            (km₁ + 2 * k₁ * ((γ 0).1 + (γ 0).2.1 - (γ t).2.1)) * (γ t).2.1) (Ici 0) t) := by
  have hw_eq : ∀ t ≥ 0, (γ t).2.2 = (γ 0).2.2 := fun t ht ↦
    eq_of_hasDerivWithinAt_zero_Ici (fun s hs ↦
      (hasDerivWithinAt_snd (hasDerivWithinAt_snd (hγ s hs))).congr_deriv
        (by rw [iaza3DField_snd_snd, zero_mul])) ht
  have hzc_eq : ∀ t ≥ 0, (γ t).1 + (γ t).2.1 = (γ 0).1 + (γ 0).2.1 := fun t ht ↦
    eq_of_hasDerivWithinAt_zero_Ici (fun s hs ↦
      ((hasDerivWithinAt_fst (hγ s hs)).add
        (hasDerivWithinAt_fst (hasDerivWithinAt_snd (hγ s hs)))).congr_deriv
        (by rw [iaza3DField_fst, iaza3DField_snd_fst]; ring)) ht
  refine ⟨hw_eq, hzc_eq, fun t ht ↦ ?_⟩
  refine (hasDerivWithinAt_fst (hasDerivWithinAt_snd (hγ t ht))).congr_deriv ?_
  have hz : (γ t).1 = (γ 0).1 + (γ 0).2.1 - (γ t).2.1 := by linarith [hzc_eq t ht]
  rw [iaza3DField_snd_fst, hz]; ring

private lemma isGlobalForwardODESol_wc_of_k2_zero {k₁ km₁ z₀ e₀ : ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol
      (iaza3DField k₁ km₁ 0 (totalEnzyme z₀ e₀)) univ (z₀, 0, 0) γ) :
    ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ 0 z₀ e₀) univ (0, 0)
      (fun s ↦ ((γ s).2.2, (γ s).2.1)) := by
  have h0 : γ 0 = (z₀, 0, 0) := hγ.apply_zero
  have hcons := smallK2_layer_conservation fun s hs ↦ hγ.hasDerivWithinAt hs
  have hw0 : ∀ s ≥ 0, (γ s).2.2 = 0 := fun s hs ↦ by simpa [h0] using hcons.1 s hs
  have hzc : ∀ s ≥ 0, (γ s).1 = z₀ - (γ s).2.1 := fun s hs ↦ by
    have h := hcons.2.1 s hs; rw [h0] at h; linarith
  refine ⟨by simp [h0], fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
  have h2 := hasDerivWithinAt_snd (hγ.hasDerivWithinAt hs)
  refine ((hasDerivWithinAt_snd h2).prodMk (hasDerivWithinAt_fst h2)).congr_deriv ?_
  dsimp only
  rw [iazaWCField_apply, iaza3DField_snd_fst, iaza3DField_snd_snd, hzc s hs, hw0 s hs,
    totalEnzyme_def]
  exact Prod.ext (by ring) (by ring)

private lemma hasDerivWithinAt_c_of_k2_zero {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol
      (iaza3DField k₁ km₁ 0 (totalEnzyme z₀ e₀)) univ (z₀, 0, 0) γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (γ s).2.1)
      (k₁ * ((γ t).2.1 - nullclineMinus (dissocConst k₁ km₁) z₀ e₀ 0) *
        ((γ t).2.1 - nullclinePlus (dissocConst k₁ km₁) z₀ e₀ 0)) (Ici 0) t := by
  have hcons := smallK2_layer_conservation fun s hs ↦ hγ.hasDerivWithinAt hs
  have hw0 : (γ t).2.2 = 0 := by simpa [hγ.apply_zero] using hcons.1 t ht
  have hc_deriv :=
    hasDerivWithinAt_snd ((isGlobalForwardODESol_wc_of_k2_zero hγ).hasDerivWithinAt ht)
  rw [hw0, iazaWCField_snd_eq_mul_nullclines hk₁ hkm₁.le le_rfl (add_nonneg hz₀ he₀),
    show michaelisConst k₁ km₁ 0 = dissocConst k₁ km₁ by
      rw [michaelisConst_def, dissocConst_def, add_zero]] at hc_deriv
  exact hc_deriv

/-- Convergence of the `k₂ = 0` layer problem from `(z₀, 0, 0)` (`0 < k₁`, `0 < km₁`, `0 ≤ z₀`,
`0 ≤ e₀`): `c(t)` remains in `[0, h^-(0; K_S)]` and converges exponentially to `h^-(0; K_S)` while
`z(t) → z₀ - h^-(0; K_S)`; when `z₀ ≤ e₀`, `h^-(0; K_S) = maxComplex K_S z₀ e₀`. -/
theorem smallK2_layer_convergence {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ODE.IsGlobalForwardODESol
      (iaza3DField k₁ km₁ 0 (totalEnzyme z₀ e₀)) univ (z₀, 0, 0) γ) :
    let K_S := dissocConst k₁ km₁; let cInf := nullclineMinus K_S z₀ e₀ 0
    (∀ t ≥ 0, (γ t).2.1 ∈ Icc 0 cInf) ∧
      Tendsto (fun t ↦ (γ t).2.1) atTop (𝓝 cInf) ∧
      Tendsto (fun t ↦ (γ t).1) atTop (𝓝 (z₀ - cInf)) ∧
      (z₀ ≤ e₀ → cInf = maxComplex K_S z₀ e₀ ∧ Tendsto (fun t ↦ (γ t).1) atTop
        (𝓝 (z₀ - maxComplex K_S z₀ e₀))) := by
  intro K_S cInf
  have hKS : 0 < K_S := by dsimp [K_S]; rw [dissocConst_def]; exact div_pos hkm₁ hk₁
  have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ he₀
  have hc0 : (γ 0).2.1 = 0 := by rw [hγ.apply_zero]
  have hcons := smallK2_layer_conservation fun s hs ↦ hγ.hasDerivWithinAt hs
  have hzc : ∀ t ≥ 0, (γ t).1 = z₀ - (γ t).2.1 := fun t ht ↦ by
    have h := hcons.2.1 t ht; rw [hγ.apply_zero] at h; linarith
  have hKM : michaelisConst k₁ km₁ 0 = K_S := by
    dsimp [K_S]; rw [michaelisConst_def, dissocConst_def, add_zero]
  have hc_cont : ContinuousOn (fun s ↦ (γ s).2.1) (Ici 0) :=
    continuous_fst.continuousOn.comp
      (continuous_snd.continuousOn.comp hγ.continuousOn (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hstar_sol : ∀ t ≥ 0, (γ t).2.1 ∈ Icc 0 cInf := by
    have h0_mem : ((0, 0) : ℝ × ℝ) ∈
        invariantRegionLambdaStar (michaelisConst k₁ km₁ 0) z₀ e₀ := by
      rw [hKM]; exact zero_mem_invariantRegionLambdaStar hKS.le hz₀ he₀
    rcases existsUnique_globalForwardODESol_lambdaStar hk₁ hkm₁.le le_rfl hz₀ he₀ h0_mem with
      ⟨δ, _, hδ_mem, hδ_uniq⟩
    have heq := hδ_uniq (fun t ↦ ((γ t).2.2, (γ t).2.1)) (isGlobalForwardODESol_wc_of_k2_zero hγ)
    have h_lam : ∀ t ≥ 0, ((γ t).2.2, (γ t).2.1) ∈ invariantRegionLambda z₀ e₀ := fun t ht ↦ by
      have hm := hδ_mem t ht; rw [← heq ht] at hm
      exact (mem_invariantRegionLambdaStar_iff.mp hm).1
    have hplus_gt : totalEnzyme z₀ e₀ / 2 < nullclinePlus K_S z₀ e₀ 0 := by
      rw [nullclinePlus_apply]; linarith [Real.sqrt_pos.mpr (nullclineDisc_pos hKS hET 0)]
    have hc_le : ∀ t ≥ 0, (γ t).2.1 ≤ cInf := fun t ht ↦
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hc_cont
        (fun s hs ↦ (hasDerivWithinAt_c_of_k2_zero hk₁ hkm₁ hz₀ he₀ hγ hs).mono
          (Ici_subset_Ici.mpr hs))
        (by rw [hc0]; exact nullclineMinus_nonneg_on_Icc hKS.le hz₀ he₀ ⟨le_rfl, hz₀⟩)
        (fun s hs hgt_s ↦ mul_nonpos_of_nonneg_of_nonpos
          (mul_pos hk₁ (sub_pos.mpr hgt_s)).le
          (sub_nonpos.mpr
            (((mem_invariantRegionLambda_iff.mp (h_lam s hs)).2.2.1).trans_lt hplus_gt).le))
        t ht
    exact fun t ht ↦ ⟨(mem_invariantRegionLambda_iff.mp (h_lam t ht)).2.1, hc_le t ht⟩
  let α : ℝ := k₁ * (nullclinePlus K_S z₀ e₀ 0 - cInf)
  have hpos : 0 < α := mul_pos hk₁ (sub_pos.mpr (nullclineMinus_lt_nullclinePlus hKS hET 0))
  have hgron : ∀ t ≥ 0, cInf - (γ t).2.1 ≤ (cInf - (γ 0).2.1) * Real.exp (-α * t) := fun t ht ↦ by
    have hdf : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt
        (fun r ↦ (cInf - (γ r).2.1) * Real.exp (α * r))
        (-k₁ * (cInf - (γ s).2.1) ^ 2 * Real.exp (α * s)) (Ici 0) s := fun s hs ↦ by
      have hc_d := hasDerivWithinAt_c_of_k2_zero hk₁ hkm₁ hz₀ he₀ hγ hs
      have hsub : HasDerivWithinAt (fun r ↦ cInf - (γ r).2.1)
          (-(k₁ * ((γ s).2.1 - cInf) * ((γ s).2.1 - nullclinePlus K_S z₀ e₀ 0))) (Ici 0) s :=
        ((hasDerivWithinAt_const s (Ici 0) cInf).sub hc_d).congr_deriv (by ring)
      have harg : HasDerivWithinAt (fun r : ℝ ↦ α * r) α (Ici 0) s :=
        ((hasDerivAt_id' s).const_mul α).hasDerivWithinAt.congr_deriv (by ring)
      exact (hsub.mul harg.exp).congr_deriv (by dsimp only [α]; ring)
    have hcont : ContinuousOn (fun r ↦ (cInf - (γ r).2.1) * Real.exp (α * r)) (Ici 0) :=
      (continuousOn_const.sub hc_cont).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hconst_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hcont
      (fun s hs ↦ (hdf s hs).mono (Ici_subset_Ici.mpr hs)) le_rfl
      (fun s _ _ ↦
        have h : 0 ≤ k₁ * (cInf - (γ s).2.1) ^ 2 * Real.exp (α * s) := by positivity
        by linarith) t ht
    rw [mul_zero, Real.exp_zero, mul_one] at hconst_le
    have hdiv := (le_div_iff₀ (Real.exp_pos (α * t))).mpr hconst_le
    rw [div_eq_mul_inv, ← Real.exp_neg] at hdiv; simpa [neg_mul] using hdiv
  have hc_tendsto_zero : Tendsto (fun t ↦ cInf - (γ t).2.1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun t ↦ cInf * Real.exp (-α * t)) ?_ ?_ ?_
    · have h1 : Tendsto (fun t : ℝ ↦ α * t) atTop atTop := tendsto_id.const_mul_atTop hpos
      have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul] using
          Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)
      simpa using (tendsto_const_nhds (x := cInf)).mul hexp_lim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact sub_nonneg.mpr (hstar_sol t ht).2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa [hc0] using hgron t ht
  have hc_lim : Tendsto (fun t ↦ (γ t).2.1) atTop (𝓝 cInf) := by
    rw [show (fun t ↦ (γ t).2.1) = fun t ↦ cInf - (cInf - (γ t).2.1) from funext fun _ ↦ by ring]
    simpa only [sub_zero] using (tendsto_const_nhds (x := cInf)).sub hc_tendsto_zero
  have hz_lim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 (z₀ - cInf)) :=
    (tendsto_const_nhds.sub hc_lim).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hzc t ht).symm)
  refine ⟨hstar_sol, hc_lim, hz_lim, fun hze ↦ ?_⟩
  have hcInf_eq : cInf = maxComplex K_S z₀ e₀ := by
    rcases hze.lt_or_eq with hlt | rfl
    · exact (maxComplex_of_lt hlt).symm
    · dsimp [cInf]
      rw [maxComplex_of_le le_rfl, nullclineMinus_apexW, nullclineMinus_zero, muParam_self]
  exact ⟨hcInf_eq, by simpa [hcInf_eq] using hz_lim⟩

/-- Whenever `0 ≤ e₀ < z₀` and `0 < K_S`, `h^-(0; K_S) < maxComplex K_S z₀ e₀`, so
`(z₀ - maxComplex K_S z₀ e₀, maxComplex K_S z₀ e₀)` does not lie on the `k₂ = 0` critical
manifold `repairedAppAF k₁ km₁ E_T = 0`. -/
theorem erratum_pqssa2_counterexample {k₁ km₁ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 < km₁) (he₀ : 0 ≤ e₀) (hlt : e₀ < z₀) :
    let K_S := dissocConst k₁ km₁
    let lamZ := maxComplex K_S z₀ e₀
    nullclineMinus K_S z₀ e₀ 0 < lamZ ∧
      repairedAppAF k₁ km₁ (totalEnzyme z₀ e₀) (z₀ - lamZ, lamZ) ≠ 0 := by
  intro K_S lamZ
  have hKS : 0 < K_S := by dsimp [K_S]; rw [dissocConst_def]; exact div_pos hkm₁ hk₁
  have hlt_min : nullclineMinus K_S z₀ e₀ 0 < lamZ := by
    rw [show lamZ = nullclineMinus K_S z₀ e₀ (apexW z₀ e₀) from maxComplex_of_le hlt.le,
      nullclineMinus_apply, nullclineMinus_apply, nullclineDisc_eq_sum_sq,
      nullclineDisc_eq_sum_sq, apexW_def]
    have hsq : (z₀ - e₀ - 2 * ((z₀ - e₀) / 2)) ^ 2 < (z₀ - e₀ - 2 * 0) ^ 2 := by
      nlinarith [sub_pos.mpr hlt]
    have hdisc0 : 0 < nullclineDisc K_S z₀ e₀ (apexW z₀ e₀) :=
      nullclineDisc_pos hKS (totalEnzyme_nonneg (he₀.trans hlt.le) he₀) (apexW z₀ e₀)
    rw [nullclineDisc_eq_sum_sq, apexW_def] at hdisc0
    linarith [Real.sqrt_lt_sqrt hdisc0.le (by linarith :
      K_S * (K_S + 2 * totalEnzyme z₀ e₀) + (z₀ - e₀ - 2 * ((z₀ - e₀) / 2)) ^ 2 <
        K_S * (K_S + 2 * totalEnzyme z₀ e₀) + (z₀ - e₀ - 2 * 0) ^ 2)]
  refine ⟨hlt_min, fun heq ↦ ?_⟩
  rw [repairedAppAF_apply, totalEnzyme_def] at heq
  have hplus_lt : lamZ < nullclinePlus K_S z₀ e₀ 0 := by
    have hmax := (maxComplex_le_half_totalEnzyme hKS.le (he₀.trans hlt.le) he₀).1
    rw [nullclinePlus_apply]; linarith [Real.sqrt_nonneg (nullclineDisc K_S z₀ e₀ 0)]
  have hwc := iazaWCField_snd_eq_mul_nullclines hk₁ hkm₁.le le_rfl (by linarith : 0 ≤ z₀ + e₀)
    (0, lamZ)
  rw [iazaWCField_snd, show michaelisConst k₁ km₁ 0 = K_S by
    dsimp [K_S]; rw [michaelisConst_def, dissocConst_def, add_zero]] at hwc
  have hquad :
      k₁ * (lamZ - nullclineMinus K_S z₀ e₀ 0) * (lamZ - nullclinePlus K_S z₀ e₀ 0) = 0 := by
    rw [← hwc]; linear_combination heq
  simp only [mul_eq_zero] at hquad
  rcases hquad with ((hk | h1) | h2)
  · exact hk₁.ne' hk
  · exact (sub_pos.mpr hlt_min).ne' h1
  · exact (sub_neg.mpr hplus_lt).ne h2

/-- Small-`ε₂` parameter benchmarks comparing `e₀ = 1 < z₀ = 9` (`1 < maxComplex`) and
`z₀ = 3 < e₀ = 7` (`h^-(0; K_S) = maxComplex`) at `k₁ = 1, km₁ = 5, k₂ = 1 / 100`. -/
theorem fig5_top_and_bottom_benchmarks :
    eps2 5 (1 / 100) = 1 / 501 ∧
      eps2 5 (1 / 100) < 1 / 500 ∧
      1 < maxComplex (dissocConst 1 5) 9 1 ∧
      nullclineMinus (dissocConst 1 5) 3 7 0 = maxComplex (dissocConst 1 5) 3 7 := by
  refine ⟨by rw [eps2_def]; norm_num, by rw [eps2_def]; norm_num, ?_,
    (maxComplex_of_lt (by norm_num)).symm⟩
  rw [maxComplex_of_le (by norm_num), nullclineMinus_apexW, gammaParam_def, dissocConst_def,
    totalEnzyme_def]
  have hlt : Real.sqrt (5 / 1 * (5 / 1 + 2 * (9 + 1))) < 13 := by
    rw [show (13 : ℝ) = Real.sqrt (13 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num at hlt ⊢; linarith

/-! ## 4. Loss of Normal Hyperbolicity at `π‡ = [k₁, 0, 0, E_T]` -/

/-- At the singular parameter vector `π‡ = [k₁, 0, 0, E_T]` (`0 < k₁`), the first-quadrant
equilibrium set of `iazaWCField k₁ 0 0 z₀ e₀` equals `critSet0 z₀ e₀ = S₁ ∪ S₂`. -/
theorem iazaWCField_piDagger_eq_zero_iff {k₁ : ℝ} (hk₁ : 0 < k₁) (z₀ e₀ : ℝ) :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ iazaWCField k₁ 0 0 z₀ e₀ p = 0} =
      critSet0 z₀ e₀ := by
  ext ⟨w, c⟩
  simp only [mem_ofPred_eq, iazaWCField_apply, zero_mul, add_zero, sub_zero, Prod.mk_eq_zero,
    true_and, mem_critSet0_iff, mem_critBranch1_iff, mem_critBranch2_iff]
  constructor
  · rintro ⟨hw, hc, hprod⟩
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inr ⟨hw, hc, by linarith [(mul_eq_zero.mp h1).resolve_left hk₁.ne']⟩
    · exact Or.inl ⟨hw, hc, by linarith⟩
  · rintro (⟨hw, hc, h1⟩ | ⟨hw, hc, h2⟩) <;> refine ⟨hw, hc, ?_⟩
    · rw [h1]; ring
    · rw [h2]; ring

/-- For `0 ≤ e₀ ≤ z₀`, the singular critical branches `S₁` and `S₂` intersect uniquely at
`bifurcationPoint z₀ e₀ = (w_T, E_T / 2)`, which lies strictly in the open first quadrant whenever
`e₀ < z₀`. -/
theorem critBranch1_inter_critBranch2 {z₀ e₀ : ℝ} (he₀ : 0 ≤ e₀) (hle : e₀ ≤ z₀) :
    critBranch1 z₀ ∩ critBranch2 e₀ = {bifurcationPoint z₀ e₀} ∧
      (e₀ < z₀ → 0 < (bifurcationPoint z₀ e₀).1 ∧ 0 < (bifurcationPoint z₀ e₀).2) := by
  refine ⟨Set.ext fun ⟨w, c⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · simp only [mem_inter_iff, mem_critBranch1_iff, mem_critBranch2_iff, mem_singleton_iff,
      bifurcationPoint_def, apexW_def, totalEnzyme_def, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hc1⟩, ⟨_, _, hc2⟩⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨by linarith, by linarith, by ring⟩, ⟨by linarith, by linarith, by ring⟩⟩
  · simp only [bifurcationPoint_fst, bifurcationPoint_snd, apexW_def, totalEnzyme_def]
    exact ⟨by linarith, by linarith⟩

/-- Loss of normal hyperbolicity at `bifurcationPoint z₀ e₀` for `π‡ = [k₁, 0, 0, E_T]`: both the
full Fréchet derivative of `iazaWCField k₁ 0 0 z₀ e₀` and the constraint derivative `Df` vanish at
`(w_T, E_T / 2)`, `det (Df * N) = 0`, and the direct-sum splitting `ker Df ⊕ range N` fails. -/
theorem piDagger_loss_of_normalHyperbolicity (k₁ z₀ e₀ : ℝ) :
    let f : ℝ × ℝ → ℝ := fun p ↦ k₁ * (e₀ + p.1 - p.2) * (z₀ - p.2 - p.1)
    let N : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    let NMat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let DfMat : Matrix (Fin 1) (Fin 2) ℝ := 0
    let pT := bifurcationPoint z₀ e₀
    (∀ p : ℝ × ℝ, iazaWCField k₁ 0 0 z₀ e₀ p = N (f p)) ∧
      pT ∈ ODE.factoredCriticalSet f ∧
      fderiv ℝ f pT = 0 ∧
      fderiv ℝ (iazaWCField k₁ 0 0 z₀ e₀) pT = 0 ∧
      (DfMat * NMat).det = 0 ∧
      ¬ IsCompl (LinearMap.ker (fderiv ℝ f pT).toLinearMap) (LinearMap.range N.toLinearMap) ∧
      ¬ IsCompl (LinearMap.ker DfMat.mulVecLin) (LinearMap.range NMat.mulVecLin) := by
  intro f N NMat DfMat pT
  have hfact : ∀ p : ℝ × ℝ, iazaWCField k₁ 0 0 z₀ e₀ p = N (f p) := fun p ↦ by
    rw [iazaWCField_apply]; ext <;> simp [N, f]
  have hpT_crit : pT ∈ ODE.factoredCriticalSet f := by
    rw [ODE.mem_factoredCriticalSet_iff]; dsimp [f, pT]
    rw [bifurcationPoint_fst, bifurcationPoint_snd, apexW_def, totalEnzyme_def]; ring
  have hjac0 : iazaJacobianWC k₁ 0 0 z₀ e₀ pT = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, iazaJacobianWC_00, iazaJacobianWC_01,
        iazaJacobianWC_10, iazaJacobianWC_11, Matrix.zero_apply, pT, bifurcationPoint_fst,
        bifurcationPoint_snd, apexW_def] <;> ring
  have hwc_fd : HasFDerivAt (iazaWCField k₁ 0 0 z₀ e₀) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) pT :=
    (hasFDerivAt_iazaWCField k₁ 0 0 z₀ e₀ pT).congr_fderiv
      (by rw [hjac0, ODE.prodMatrixCLM_zero])
  have hf_eq : f = Prod.snd ∘ iazaWCField k₁ 0 0 z₀ e₀ :=
    funext fun p ↦ by rw [Function.comp_apply, iazaWCField_snd]; simp [f]
  have hf_fd : HasFDerivAt f (0 : ℝ × ℝ →L[ℝ] ℝ) pT := by
    rw [hf_eq]; simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp pT hwc_fd
  have hdet0 : (DfMat * NMat).det = 0 := by simp [DfMat]
  have hN_inj : Function.Injective N := fun u v huv ↦ by simpa [N] using huv
  have hNMat_inj : Function.Injective NMat.mulVec := fun u v huv ↦ by
    ext i; fin_cases i; simpa [NMat, Matrix.mulVec, dotProduct] using congrFun huv 1
  refine ⟨hfact, hpT_crit, hf_fd.fderiv, hwc_fd.fderiv, hdet0, ?_,
    ODE.not_isCompl_ker_range_of_det_eq_zero hNMat_inj hdet0⟩
  rw [hf_fd.fderiv]
  exact ODE.not_isCompl_ker_range_of_injective hN_inj ⟨1, one_ne_zero, rfl⟩

/-! ## 5. Small-`E_T` Transcritical Normal Form and Appendix B Center Manifold -/

/-- Time reparameterization `x(τ) = z(-(K_M / k₂) τ)` sending `z' = standardZQSSA k₂ K_M E_T z`
to the static transcritical bifurcation normal form `x'(τ) = E_T x(τ) - x(τ)^2`. -/
theorem standardZQSSA_transcritical_normalForm {k₂ K_M E_T : ℝ}
    (hk₂ : k₂ ≠ 0) (hKM : K_M ≠ 0) {z : ℝ → ℝ}
    (hz : ∀ t : ℝ, HasDerivAt z (standardZQSSA k₂ K_M E_T (z t)) t) :
    let x : ℝ → ℝ := fun τ ↦ z (-(K_M / k₂) * τ)
    ∀ τ : ℝ, HasDerivAt x (E_T * x τ - x τ ^ 2) τ := by
  intro x τ
  have harg : HasDerivAt (fun s : ℝ ↦ -(K_M / k₂) * s) (-(K_M / k₂)) τ :=
    ((hasDerivAt_id' τ).const_mul (-(K_M / k₂))).congr_deriv (by ring)
  refine ((hz (-(K_M / k₂) * τ)).comp τ harg).congr_deriv ?_
  dsimp only [x]; rw [standardZQSSA_apply]; field_simp [hk₂, hKM]

/-- At `E_T = 0`, `(0, 0)` is the unique equilibrium of `iazaZCField k₁ km₁ k₂ 0` (for `k₁ ≠ 0`,
`k₂ ≠ 0`) — leaving no critical manifold of equilibria — and is non-hyperbolic with linearization
eigenvalues `0` and `-(km₁ + k₂)`. -/
theorem iazaZCField_smallET_zero_eq (k₁ km₁ k₂ : ℝ) :
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then 0 else if i = 0 then km₁ else -(km₁ + k₂)
    iazaZCField k₁ km₁ k₂ 0 (0, 0) = 0 ∧
      HasFDerivAt (iazaZCField k₁ km₁ k₂ 0) (ODE.prodMatrixCLM J₀) (0, 0) ∧
      J₀.det = 0 ∧
      (∀ μ : ℂ, (J₀.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = 0 ∨ μ = (-(km₁ + k₂) : ℂ)) ∧
      (k₁ ≠ 0 → k₂ ≠ 0 →
        {p : ℝ × ℝ | iazaZCField k₁ km₁ k₂ 0 p = 0} = {(0, 0)} ∧
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ iazaZCField k₁ km₁ k₂ 0 p = 0} = {(0, 0)}) := by
  intro J₀
  have hf0 : iazaZCField k₁ km₁ k₂ 0 (0, 0) = 0 := by rw [iazaZCField_apply]; simp
  have hfd : HasFDerivAt (iazaZCField k₁ km₁ k₂ 0) (ODE.prodMatrixCLM J₀) (0, 0) := by
    rw [iazaZCField_def]
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
    have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
    have hq1 := (((hasFDerivAt_const (0 : ℝ) (0, 0)).fun_sub hf).const_mul (-k₁)).mul hf
    have hq2 := (((hasFDerivAt_const (0 : ℝ) (0, 0)).fun_sub hf).const_mul k₁).mul hf
    have hm1 := ((hasFDerivAt_const km₁ (0, 0)).fun_add (hf.const_mul (2 * k₁))).mul hs
    have hm2 := ((hasFDerivAt_const (km₁ + k₂) (0, 0)).fun_add (hf.const_mul (2 * k₁))).mul hs
    exact ((hq1.fun_add hm1).prodMk (hq2.fun_sub hm2)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [J₀, ODE.prodMatrixCLM_apply]; ring)
  have hdet : J₀.det = 0 := by simp [J₀, Matrix.det_fin_two]
  have hchar : ∀ μ : ℂ, (J₀.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 0 ∨ μ = (-(km₁ + k₂) : ℂ) := fun μ ↦ by
    rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [J₀, Matrix.of_apply, h10, ↓reduceIte, Complex.ofReal_zero, zero_add, add_zero,
      Complex.ofReal_neg, Complex.ofReal_add, mul_zero, zero_mul, sub_zero]
    rw [show μ ^ 2 - (-(km₁ + k₂ : ℂ)) * μ = μ * (μ - (-(km₁ + k₂) : ℂ)) by ring,
      mul_eq_zero, sub_eq_zero]
  refine ⟨hf0, hfd, hdet, hchar, fun hk₁ hk₂ ↦ ?_⟩
  have heq_set : {p : ℝ × ℝ | iazaZCField k₁ km₁ k₂ 0 p = 0} = {(0, 0)} := by
    ext ⟨z, c⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, iazaZCField_apply,
      Prod.mk_eq_zero, Prod.mk.injEq]
    constructor
    · rintro ⟨hz, hc⟩
      have hc0 : c = 0 := (mul_eq_zero.mp (by linarith : -k₂ * c = 0)).resolve_left
        (neg_ne_zero.mpr hk₂)
      rw [hc0] at hz
      exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : k₁ * z ^ 2 = 0)).resolve_left hk₁),
        hc0⟩
    · rintro ⟨rfl, rfl⟩; simp
  refine ⟨heq_set, Set.ext fun p ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hp⟩ ↦ mem_singleton_iff.mp (heq_set ▸ hp),
    fun h ↦ h ▸ ⟨le_rfl, le_rfl, hf0⟩⟩

/-- Extended three-dimensional vector field in `(E_T, z, c)` coordinates written in
linear-plus-nonlinear center-manifold form. -/
def iazaExtendedField (k₁ km₁ k₂ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, km₁ * q.2.2 + (2 * k₁ * q.2.1 * q.2.2 - k₁ * (q.1 - q.2.1) * q.2.1),
    -(km₁ + k₂) * q.2.2 - (2 * k₁ * q.2.1 * q.2.2 - k₁ * (q.1 - q.2.1) * q.2.1))
theorem iazaExtendedField_def (k₁ km₁ k₂ : ℝ) : iazaExtendedField k₁ km₁ k₂ = fun q ↦
  (0, km₁ * q.2.2 + (2 * k₁ * q.2.1 * q.2.2 - k₁ * (q.1 - q.2.1) * q.2.1),
    -(km₁ + k₂) * q.2.2 - (2 * k₁ * q.2.1 * q.2.2 - k₁ * (q.1 - q.2.1) * q.2.1)) := Eq.refl _
@[simp, grind =] theorem iazaExtendedField_apply (k₁ km₁ k₂ E_T z c : ℝ) :
    iazaExtendedField k₁ km₁ k₂ (E_T, z, c) =
      (0, km₁ * c + (2 * k₁ * z * c - k₁ * (E_T - z) * z),
        -(km₁ + k₂) * c - (2 * k₁ * z * c - k₁ * (E_T - z) * z)) := Eq.refl _

/-- Exact algebraic equivalence between `iazaExtendedField` on `(E_T, z, c)` and
`(0, iazaZCField k₁ km₁ k₂ E_T (z, c))`. -/
theorem iazaExtendedField_eq_iazaZCField (k₁ km₁ k₂ E_T z c : ℝ) :
    iazaExtendedField k₁ km₁ k₂ (E_T, z, c) =
      (0, (iazaZCField k₁ km₁ k₂ E_T (z, c)).1, (iazaZCField k₁ km₁ k₂ E_T (z, c)).2) := by
  rw [iazaExtendedField_apply, iazaZCField_fst, iazaZCField_snd]
  exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- Homogeneous quadratic center-manifold ansatz `h(z, E_T) = α z^2 + β E_T z + γ E_T^2` on
`U = ℝ × ℝ` (`u = (z, E_T)`). -/
def centerManifoldQuad (α β γ : ℝ) (u : ℝ × ℝ) : ℝ := α * u.1 ^ 2 + β * u.2 * u.1 + γ * u.2 ^ 2
theorem centerManifoldQuad_def (α β γ : ℝ) :
    centerManifoldQuad α β γ = fun u ↦ α * u.1 ^ 2 + β * u.2 * u.1 + γ * u.2 ^ 2 := Eq.refl _
@[simp, grind =] theorem centerManifoldQuad_apply (α β γ z E_T : ℝ) :
    centerManifoldQuad α β γ (z, E_T) = α * z ^ 2 + β * E_T * z + γ * E_T ^ 2 := Eq.refl _

private lemma hasFDerivAt_centerManifoldQuad (α β γ : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (centerManifoldQuad α β γ)
      ((2 * α * u.1 + β * u.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β * u.1 + 2 * γ * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  rw [centerManifoldQuad_def]
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
  exact (((((hf.mul hf).const_mul α).fun_add ((hs.const_mul β).mul hf)).fun_add
    ((hs.mul hs).const_mul γ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q : ℝ × ℝ ↦ by dsimp; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp; ring)

/-- Exact center-manifold invariance residual via `Dynamics.tangencyResidual` on `U = ℝ × ℝ`
(`(z, E_T)`), `V = (ℝ × ℝ) × ℝ` (`((z, E_T), c)`), and `P = Unit`, isolating the quadratic
homogeneous part and higher-order (`O(|(z, E_T)|^3)`) remainder. -/
theorem tangencyResidual_centerManifoldQuad_eq (k₁ km₁ k₂ α β γ z E_T : ℝ) :
    let F : ((ℝ × ℝ) × ℝ) × Unit → (ℝ × ℝ) × ℝ := fun ⟨⟨⟨z', ET'⟩, c'⟩, _⟩ ↦
      (((iazaZCField k₁ km₁ k₂ ET' (z', c')).1, 0), (iazaZCField k₁ km₁ k₂ ET' (z', c')).2)
    let Φ : (ℝ × ℝ) × Unit → (ℝ × ℝ) × ℝ := fun ⟨u, _⟩ ↦ (u, centerManifoldQuad α β γ u)
    let g : (ℝ × ℝ) × Unit → ℝ × ℝ := fun ⟨u, _⟩ ↦
      ((iazaZCField k₁ km₁ k₂ u.2 (u.1, centerManifoldQuad α β γ u)).1, 0)
    let R := Dynamics.tangencyResidual F Φ g (z, E_T) ()
    let h := centerManifoldQuad α β γ (z, E_T)
    R.1 = (0, 0) ∧
      R.2 = (iazaZCField k₁ km₁ k₂ E_T (z, h)).2 -
        ((2 * α * z + β * E_T) * (iazaZCField k₁ km₁ k₂ E_T (z, h)).1 +
          (β * z + 2 * γ * E_T) * 0) ∧
      R.2 = ((-k₁ - (km₁ + k₂) * α) * z ^ 2 + (k₁ - (km₁ + k₂) * β) * E_T * z -
          (km₁ + k₂) * γ * E_T ^ 2) -
        2 * k₁ * z * h - (2 * α * z + β * E_T) * (iazaZCField k₁ km₁ k₂ E_T (z, h)).1 := by
  intro F Φ g R h
  have hΦ_fd : HasFDerivAt (fun u' : ℝ × ℝ ↦ Φ (u', ())) _ (z, E_T) :=
    (hasFDerivAt_id (z, E_T)).prodMk (hasFDerivAt_centerManifoldQuad α β γ (z, E_T))
  have hR2 : R.2 = (iazaZCField k₁ km₁ k₂ E_T (z, h)).2 -
      ((2 * α * z + β * E_T) * (iazaZCField k₁ km₁ k₂ E_T (z, h)).1 +
        (β * z + 2 * γ * E_T) * 0) := by
    change (Dynamics.tangencyResidual F Φ g (z, E_T) ()).2 = _
    rw [Dynamics.tangencyResidual_apply, hΦ_fd.fderiv]; simp [F, Φ, g, h]
  refine ⟨?_, hR2, ?_⟩
  · change (Dynamics.tangencyResidual F Φ g (z, E_T) ()).1 = (0, 0)
    rw [Dynamics.tangencyResidual_apply, hΦ_fd.fderiv]; ext <;> simp [F, Φ, g]
  · rw [hR2, iazaZCField_snd]; dsimp only [h]; rw [centerManifoldQuad_apply]; ring

/-- Existence and uniqueness of the quadratic center-manifold coefficients (`k₁ ≠ 0`,
`km₁ + k₂ ≠ 0`): the quadratic homogeneous tangency residual (equivalently the `O(s^2)` limit of
`Dynamics.tangencyResidual` along rays `s • (z, E_T)`) vanishes for all `(z, E_T)` if and only if
`α = -K_M⁻¹`, `β = K_M⁻¹`, and `γ = 0`, yielding `h(z, E_T) = (E_T - z) z / K_M`. -/
theorem centerManifoldQuad_unique_coeffs {k₁ km₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hsum : km₁ + k₂ ≠ 0) (α β γ : ℝ) :
    let F : ((ℝ × ℝ) × ℝ) × Unit → (ℝ × ℝ) × ℝ := fun ⟨⟨⟨z', ET'⟩, c'⟩, _⟩ ↦
      (((iazaZCField k₁ km₁ k₂ ET' (z', c')).1, 0), (iazaZCField k₁ km₁ k₂ ET' (z', c')).2)
    let Φ : (ℝ × ℝ) × Unit → (ℝ × ℝ) × ℝ := fun ⟨u, _⟩ ↦ (u, centerManifoldQuad α β γ u)
    let g : (ℝ × ℝ) × Unit → ℝ × ℝ := fun ⟨u, _⟩ ↦
      ((iazaZCField k₁ km₁ k₂ u.2 (u.1, centerManifoldQuad α β γ u)).1, 0)
    let K_M := michaelisConst k₁ km₁ k₂
    ((∀ z E_T : ℝ, Tendsto
        (fun s : ℝ ↦ (Dynamics.tangencyResidual F Φ g (s * z, s * E_T) ()).2 / s ^ 2)
        (𝓝[≠] 0) (𝓝 0)) ↔
      (∀ z E_T : ℝ, (-k₁ - (km₁ + k₂) * α) * z ^ 2 + (k₁ - (km₁ + k₂) * β) * E_T * z -
        (km₁ + k₂) * γ * E_T ^ 2 = 0)) ∧
    ((∀ z E_T : ℝ, (-k₁ - (km₁ + k₂) * α) * z ^ 2 + (k₁ - (km₁ + k₂) * β) * E_T * z -
        (km₁ + k₂) * γ * E_T ^ 2 = 0) ↔
      (α = -K_M⁻¹ ∧ β = K_M⁻¹ ∧ γ = 0)) ∧
    (α = -K_M⁻¹ ∧ β = K_M⁻¹ ∧ γ = 0 →
      ∀ z E_T : ℝ, centerManifoldQuad α β γ (z, E_T) = (E_T - z) * z / K_M) := by
  intro F Φ g K_M
  let Q : ℝ → ℝ → ℝ := fun z E_T ↦
    (-k₁ - (km₁ + k₂) * α) * z ^ 2 + (k₁ - (km₁ + k₂) * β) * E_T * z -
      (km₁ + k₂) * γ * E_T ^ 2
  have hlim_Q : ∀ z E_T : ℝ, Tendsto
      (fun s : ℝ ↦ (Dynamics.tangencyResidual F Φ g (s * z, s * E_T) ()).2 / s ^ 2)
      (𝓝[≠] 0) (𝓝 (Q z E_T)) := fun z E_T ↦ by
    let h₀ := centerManifoldQuad α β γ (z, E_T)
    let P3 : ℝ := -2 * k₁ * z * h₀ - (2 * α * z + β * E_T) * (-k₁ * (E_T - z) * z + km₁ * h₀)
    let P4 : ℝ := -(2 * α * z + β * E_T) * (2 * k₁ * z * h₀)
    have hev : (fun s : ℝ ↦
        (Dynamics.tangencyResidual F Φ g (s * z, s * E_T) ()).2 / s ^ 2) =ᶠ[𝓝[≠] 0]
        fun s : ℝ ↦ Q z E_T + s * P3 + s ^ 2 * P4 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hres := (tangencyResidual_centerManifoldQuad_eq k₁ km₁ k₂ α β γ (s * z) (s * E_T)).2.2
      dsimp only [F, Φ, g] at hres ⊢
      rw [hres, iazaZCField_fst, centerManifoldQuad_apply]
      dsimp only [Q, P3, P4, h₀]; rw [centerManifoldQuad_apply, div_eq_iff (pow_ne_zero 2 hs)]
      ring
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous (fun s : ℝ ↦ Q z E_T + s * P3 + s ^ 2 * P4) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hiff1 : (∀ z E_T : ℝ, Tendsto
      (fun s : ℝ ↦ (Dynamics.tangencyResidual F Φ g (s * z, s * E_T) ()).2 / s ^ 2)
      (𝓝[≠] 0) (𝓝 0)) ↔ (∀ z E_T : ℝ, Q z E_T = 0) :=
    ⟨fun h z E_T ↦ tendsto_nhds_unique (hlim_Q z E_T) (h z E_T),
      fun h z E_T ↦ by simpa [h z E_T] using hlim_Q z E_T⟩
  have hKM_inv : K_M⁻¹ = k₁ / (km₁ + k₂) := by
    dsimp [K_M]; rw [michaelisConst_def, inv_div]
  have hiff2 : (∀ z E_T : ℝ, Q z E_T = 0) ↔ (α = -K_M⁻¹ ∧ β = K_M⁻¹ ∧ γ = 0) := by
    refine ⟨fun hQ ↦ ?_, ?_⟩
    · have h10 := hQ 1 0; have h01 := hQ 0 1; have h11 := hQ 1 1
      dsimp [Q] at h10 h01 h11
      have hγ : γ = 0 := (mul_eq_zero.mp (by linarith : (km₁ + k₂) * γ = 0)).resolve_left hsum
      exact ⟨by rw [hKM_inv]; field_simp [hsum]; linarith,
        by rw [hKM_inv]; rw [hγ] at h11; field_simp [hsum]; linarith, hγ⟩
    · rintro ⟨rfl, rfl, rfl⟩ z E_T
      dsimp [Q]; rw [hKM_inv]; field_simp [hsum]; ring
  refine ⟨hiff1, hiff2, fun ⟨hα, hβ, hγ⟩ z E_T ↦ ?_⟩
  subst hα hβ hγ; rw [centerManifoldQuad_apply]
  have hKM_ne : K_M ≠ 0 := by dsimp [K_M]; rw [michaelisConst_def]; exact div_ne_zero hsum hk₁
  field_simp [hKM_ne]; ring

/-- Evaluating `iazaZCField` on the quadratic center manifold `c = (E_T - z) z / K_M` recovers
`standardZQSSA` up to the explicit cubic remainder `(2 k₁ / K_M) (E_T - z) z^2`. -/
theorem iazaZCField_on_centerManifold {k₁ km₁ k₂ : ℝ}
    (hk₁ : k₁ ≠ 0) (hsum : km₁ + k₂ ≠ 0) (E_T z : ℝ) :
    let K_M := michaelisConst k₁ km₁ k₂
    (iazaZCField k₁ km₁ k₂ E_T (z, (E_T - z) * z / K_M)).1 =
      standardZQSSA k₂ K_M E_T z + (2 * k₁ / K_M) * (E_T - z) * z ^ 2 := by
  intro K_M
  have hKM_ne : K_M ≠ 0 := by dsimp [K_M]; rw [michaelisConst_def]; exact div_ne_zero hsum hk₁
  have hkm : km₁ = k₁ * K_M - k₂ := by
    dsimp [K_M]; rw [michaelisConst_def]; field_simp [hk₁]; ring
  rw [iazaZCField_fst, standardZQSSA_apply, hkm]; field_simp [hKM_ne]; ring

end Papers.arxiv_2109_03957
