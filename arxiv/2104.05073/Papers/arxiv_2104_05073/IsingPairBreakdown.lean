module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_05073.IsingMagnetization
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.StripKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Order-`R⁻¹` Ising Two-Point Function and Breakdown of Probabilistic Matching

This module formalizes the order-`R⁻¹` parallel two-point spin correlation function of the planar
Ising model on a phase-separated strip and proves the universal breakdown of the Brownian-bridge
probabilistic matching at order `R⁻¹` whenever `M ≠ 0` and `f₂ ≠ 0`, from Alessio Squarcini,
*"Multipoint correlation functions at phase separation. Exact results from field theory"*,
`arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Two-point rapidity kernels and parallel geometry**: `isingPairKernelINeg2`,
  `isingPairKernelI0`, `parallelPairConfig`, `parallelCoeffB`, `parallelCoeffE`.
* **Differential and spectral moment identities**:
  `neg_add_iteratedDeriv_parallel_eq_parallelCoeffB`, `spectralFunctional_diff_sq_sum_parallel`,
  `spectralFunctional_outer_sq_sum_parallel`.
* **Field-theoretic vs. probabilistic matching breakdown**: `isingParallelD2FieldTheory`,
  `isingParallelD2FieldTheory_eq_spectral`, `isingParallelD2Prob`,
  `isingParallelD2Prob_eq_deriv_passageProb`, `isingParallelD2FieldTheory_sub_prob_of_tau_ne_zero`,
  `isingParallelD2FieldTheory_sub_prob`, `isingParallelD2FieldTheory_eq_prob_iff`,
  `isingParallelD2FieldTheory_parallel_eq_prob_iff`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 4.2 (`(12012021_1658)`, `(12012021_1703)`): two-point kernels `I_{-2}` and `I_0`,
  parallel spin arrangement `(x, y; x, -y)`, spectral and differential identities for `B(η, τ)`
  and `E(η, τ)`, and universal non-matching iff `M ≠ 0` and `f₂ ≠ 0`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace Papers.arxiv_2104_05073

/-! ### 2. Order-`R⁻¹` Ising Two-Point Function and Breakdown of Probabilistic Matching -/

section IsingTwoPointBreakdown

/-- Leading homogeneous two-point rapidity kernel
`I_{-2}(θ) = 1 / ((θ 0 - θ 1) * (θ 1 - θ 2))` of degree `-2`. -/
def isingPairKernelINeg2 (θ : Fin 3 → ℝ) : ℂ :=
  1 / (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `isingPairKernelINeg2`. -/
theorem isingPairKernelINeg2_def (θ : Fin 3 → ℝ) :
    isingPairKernelINeg2 θ = 1 / (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ) := by
  rfl

/-- Homogeneity of degree `-2` of `isingPairKernelINeg2` under positive rapidity rescaling. -/
theorem isingPairKernelINeg2_smul {α : ℝ} (hα : 0 < α) (θ : Fin 3 → ℝ) :
    isingPairKernelINeg2 (α • θ) = ((α ^ (-2 : ℤ) : ℝ) : ℂ) * isingPairKernelINeg2 θ := by
  rw [isingPairKernelINeg2_def, isingPairKernelINeg2_def, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  by_cases h : (θ 0 - θ 1) * (θ 1 - θ 2) = 0
  · have h' : (α * θ 0 - α * θ 1) * (α * θ 1 - α * θ 2) = 0 := by
      linear_combination α ^ 2 * h
    simp [h, h']
  · have h_ne : (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
    push_cast; field_simp [hα_ne, h_ne]

/-- Subleading homogeneous two-point rapidity kernel `I_0(θ)` of degree `0` for the Ising
two-point spin correlation function. -/
def isingPairKernelI0 (f₂ : ℝ) (θ : Fin 3 → ℝ) : ℂ :=
  1 / (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ) *
    ((f₂ : ℂ) * ((θ 0 ^ 2 + θ 2 ^ 2 : ℝ) : ℂ) +
      (1 / 12 : ℂ) * (((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `isingPairKernelI0`. -/
theorem isingPairKernelI0_def (f₂ : ℝ) (θ : Fin 3 → ℝ) :
    isingPairKernelI0 f₂ θ =
      1 / (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ) *
        ((f₂ : ℂ) * ((θ 0 ^ 2 + θ 2 ^ 2 : ℝ) : ℂ) +
          (1 / 12 : ℂ) * (((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Homogeneity of degree `0` of `isingPairKernelI0` under positive rapidity rescaling. -/
theorem isingPairKernelI0_smul {α : ℝ} (hα : 0 < α) (f₂ : ℝ) (θ : Fin 3 → ℝ) :
    isingPairKernelI0 f₂ (α • θ) = isingPairKernelI0 f₂ θ := by
  rw [isingPairKernelI0_def, isingPairKernelI0_def, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  by_cases h : (θ 0 - θ 1) * (θ 1 - θ 2) = 0
  · have h' : (α * θ 0 - α * θ 1) * (α * θ 1 - α * θ 2) = 0 := by
      linear_combination α ^ 2 * h
    simp [h, h']
  · have h_ne : (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    push_cast; field_simp [hα_ne, h_ne]

/-- Pole cancellation of `isingPairKernelINeg2` under the spectral symbol
`(I * (θ 0 - θ 1)) * (I * (θ 1 - θ 2))` of `∂_{η_0} ∂_{η_1}`. -/
theorem mul_isingPairKernelINeg2 {θ : Fin 3 → ℝ} (h01 : θ 0 ≠ θ 1) (h12 : θ 1 ≠ θ 2) :
    (Complex.I * ((θ 0 - θ 1 : ℝ) : ℂ)) * (Complex.I * ((θ 1 - θ 2 : ℝ) : ℂ)) *
        isingPairKernelINeg2 θ =
      -1 := by
  rw [isingPairKernelINeg2_def]
  have h : (((θ 0 - θ 1) * (θ 1 - θ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h12))
  field_simp [h]
  push_cast; rw [Complex.I_sq]; ring

/-- Pole cancellation of `isingPairKernelI0` under the spectral symbol
`(I * (θ 0 - θ 1)) * (I * (θ 1 - θ 2))` of `∂_{η_0} ∂_{η_1}`. -/
theorem mul_isingPairKernelI0 (f₂ : ℝ) {θ : Fin 3 → ℝ} (h01 : θ 0 ≠ θ 1) (h12 : θ 1 ≠ θ 2) :
    (Complex.I * ((θ 0 - θ 1 : ℝ) : ℂ)) * (Complex.I * ((θ 1 - θ 2 : ℝ) : ℂ)) *
        isingPairKernelI0 f₂ θ =
      -(f₂ : ℂ) * ((θ 0 ^ 2 + θ 2 ^ 2 : ℝ) : ℂ) -
        (1 / 12 : ℂ) * (((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 : ℝ) : ℂ) := by
  rw [isingPairKernelI0_def, ← mul_assoc, ← isingPairKernelINeg2_def,
    mul_isingPairKernelINeg2 h01 h12]
  ring

/-- Parallel two-point strip configuration `(x, y), (x, -y)` for `0 < y < R / 2`. -/
def parallelPairConfig (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) : StripConfig 2 where
  R := R
  m := m
  x := ![x, x]
  y := ![y, -y]
  hR := hR
  hm := hm
  hy_top _ := hyR
  hy_strictAnti := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  hy_bot _ := by simp; linarith

/-- Strip width projection of `parallelPairConfig`. -/
@[simp]
theorem parallelPairConfig_R (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (parallelPairConfig R m x y hR hm hy0 hyR).R = R := by simp [parallelPairConfig]

/-- Mass projection of `parallelPairConfig`. -/
@[simp]
theorem parallelPairConfig_m (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (parallelPairConfig R m x y hR hm hy0 hyR).m = m := by simp [parallelPairConfig]

/-- Horizontal coordinate projection of `parallelPairConfig`. -/
@[simp]
theorem parallelPairConfig_x (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (parallelPairConfig R m x y hR hm hy0 hyR).x = ![x, x] := by simp [parallelPairConfig]

/-- Vertical coordinate projection of `parallelPairConfig`. -/
@[simp]
theorem parallelPairConfig_y (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (parallelPairConfig R m x y hR hm hy0 hyR).y = ![y, -y] := by simp [parallelPairConfig]

/-- Rescaled horizontal coordinate vector of `parallelPairConfig`. -/
theorem parallelPairConfig_eta (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (parallelPairConfig R m x y hR hm hy0 hyR).eta = ![rescaledX R m x, rescaledX R m x] := by
  ext i; fin_cases i <;> simp [StripConfig.eta_def]

/-- Rescaled vertical coordinate vector of `parallelPairConfig`. -/
theorem parallelPairConfig_tau (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    (parallelPairConfig R m x y hR hm hy0 hyR).tau = ![rescaledY R y, -rescaledY R y] := by
  ext i; fin_cases i <;> simp [StripConfig.tau_def, rescaledY_def, neg_div]

/-- Parallel rational coefficient `B(η, τ) = (1 - τ ^ 2 - 2 * τ * η ^ 2) / (τ * (1 - τ) ^ 2)`. -/
def parallelCoeffB (η τ : ℝ) : ℝ :=
  (1 - τ ^ 2 - 2 * τ * η ^ 2) / (τ * (1 - τ) ^ 2)

/-- Definitional unfolding of `parallelCoeffB`. -/
theorem parallelCoeffB_def (η τ : ℝ) :
    parallelCoeffB η τ = (1 - τ ^ 2 - 2 * τ * η ^ 2) / (τ * (1 - τ) ^ 2) := by
  rfl

/-- Parallel rational coefficient `E(η, τ) = (2 - 2 * τ - 2 * η ^ 2) / (1 - τ) ^ 2`. -/
def parallelCoeffE (η τ : ℝ) : ℝ :=
  (2 - 2 * τ - 2 * η ^ 2) / (1 - τ) ^ 2

/-- Definitional unfolding of `parallelCoeffE`. -/
theorem parallelCoeffE_def (η τ : ℝ) :
    parallelCoeffE η τ = (2 - 2 * τ - 2 * η ^ 2) / (1 - τ) ^ 2 := by
  rfl

private lemma quadFormB_parallel_tau (η₀ η₁ R y : ℝ) :
    let τ := rescaledY R y
    quadFormB ![η₀, η₁] ![τ, -τ] =
      (1 / 2 : ℝ) * (η₀ ^ 2 / (1 - τ) + (η₀ - η₁) ^ 2 / (2 * τ) + η₁ ^ 2 / (1 - τ)) := by
  intro τ
  rw [quadFormB_def, Fin.sum_univ_three]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, etaAug_def, deltaTau_def,
    tauAug_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Fin.val_castSucc,
    ↓reduceDIte]
  norm_num; ring

private lemma deriv1_exp_neg_quad (N a b η : ℝ) :
    (fun s => deriv (fun t =>
        N * Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / a + (t - η) ^ 2 / b + η ^ 2 / a))) s) =
      fun s => N * (-(s / a + (s - η) / b) *
        Real.exp (-(1 / 2 : ℝ) * (s ^ 2 / a + (s - η) ^ 2 / b + η ^ 2 / a))) := by
  ext s
  let q : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * (t ^ 2 / a + (t - η) ^ 2 / b + η ^ 2 / a)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / a) (2 * s / a) s := by
    simpa using (hasDerivAt_pow 2 s).div_const a
  have h2 : HasDerivAt (fun t : ℝ => (t - η) ^ 2 / b) (2 * (s - η) / b) s := by
    simpa using (((hasDerivAt_id' s).sub_const η).fun_pow 2).div_const b
  have hdq : HasDerivAt q (-(s / a + (s - η) / b)) s :=
    (((h1.add h2).add (hasDerivAt_const s (η ^ 2 / a))).const_mul (-(1 / 2 : ℝ))).congr_deriv
      (by ring)
  exact ((hdq.exp.const_mul N).congr_deriv (by ring)).deriv

private lemma deriv2_exp_neg_quad (N a b η : ℝ) :
    deriv (fun s => deriv (fun t =>
        N * Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / a + (t - η) ^ 2 / b + η ^ 2 / a))) s) η =
      N * (η ^ 2 / a ^ 2 - (1 / a + 1 / b)) *
        Real.exp (-(1 / 2 : ℝ) * (η ^ 2 / a + (η - η) ^ 2 / b + η ^ 2 / a)) := by
  rw [deriv1_exp_neg_quad]
  let q : ℝ → ℝ := fun t => -(1 / 2 : ℝ) * (t ^ 2 / a + (t - η) ^ 2 / b + η ^ 2 / a)
  let q' : ℝ → ℝ := fun t => -(t / a + (t - η) / b)
  have hdq : HasDerivAt q (q' η) η := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / a) (2 * η / a) η := by
      simpa using (hasDerivAt_pow 2 η).div_const a
    have h2 : HasDerivAt (fun t : ℝ => (t - η) ^ 2 / b) (2 * (η - η) / b) η := by
      simpa using (((hasDerivAt_id' η).sub_const η).fun_pow 2).div_const b
    exact (((h1.add h2).add (hasDerivAt_const η (η ^ 2 / a))).const_mul (-(1 / 2 : ℝ))).congr_deriv
      (by dsimp [q']; ring)
  have hdq' : HasDerivAt q' (-(1 / a + 1 / b)) η := by
    have ha' : HasDerivAt (fun t : ℝ => t / a) (1 / a) η := by
      simpa [one_div] using (hasDerivAt_id' η).div_const a
    have hb' : HasDerivAt (fun t : ℝ => (t - η) / b) (1 / b) η := by
      simpa [one_div] using ((hasDerivAt_id' η).sub_const η).div_const b
    exact (ha'.add hb').fun_neg
  have hq'η : q' η = -(η / a) := by simp [q']
  exact ((hdq'.mul hdq.exp).const_mul N).deriv.trans (by rw [hq'η]; ring)

/-- Exact parallel differential identity
`-(∂_{η_0}^2 + ∂_{η_1}^2) (N_2 * exp (-B_2))|_∥ = B(η, τ) * (N_2 * exp (-B_2))|_∥`. -/
theorem neg_add_iteratedDeriv_parallel_eq_parallelCoeffB (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    let η := rescaledX R m x;
    let τ := rescaledY R y;
    -(deriv (fun η₀ => deriv (fun η₀' => normFactorN c.tau * Real.exp (-quadFormB ![η₀', η] c.tau))
          η₀) η +
        deriv (fun η₁ =>
          deriv (fun η₁' => normFactorN c.tau * Real.exp (-quadFormB ![η, η₁'] c.tau)) η₁) η) =
      parallelCoeffB η τ * (normFactorN c.tau * Real.exp (-quadFormB c.eta c.tau)) := by
  intro c η τ
  have hτ_pos : 0 < τ := by dsimp [τ]; rw [rescaledY_def]; positivity
  have h1τ : 1 - τ ≠ 0 := by
    have hlt : τ < 1 := by dsimp [τ]; rw [rescaledY_def, div_lt_one hR]; linarith
    linarith
  have hτ_eq : c.tau = ![τ, -τ] := parallelPairConfig_tau R m x y hR hm hy0 hyR
  have he_eq : c.eta = ![η, η] := parallelPairConfig_eta R m x y hR hm hy0 hyR
  have hf0 : (fun η₀' : ℝ => normFactorN c.tau * Real.exp (-quadFormB ![η₀', η] c.tau)) =
      fun t => normFactorN c.tau *
        Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / (1 - τ) + (t - η) ^ 2 / (2 * τ) + η ^ 2 / (1 - τ))) := by
    ext t; rw [hτ_eq, quadFormB_parallel_tau, neg_mul]
  have hf1 : (fun η₁' : ℝ => normFactorN c.tau * Real.exp (-quadFormB ![η, η₁'] c.tau)) =
      fun t => normFactorN c.tau *
        Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / (1 - τ) + (t - η) ^ 2 / (2 * τ) + η ^ 2 / (1 - τ))) := by
    ext t; rw [hτ_eq, quadFormB_parallel_tau, neg_mul]; congr 2; ring
  have hB_diag : -quadFormB c.eta c.tau =
      -(1 / 2 : ℝ) * (η ^ 2 / (1 - τ) + (η - η) ^ 2 / (2 * τ) + η ^ 2 / (1 - τ)) := by
    rw [he_eq, hτ_eq, quadFormB_parallel_tau, neg_mul]
  simp_rw [hf0, hf1]
  rw [deriv2_exp_neg_quad, hB_diag, parallelCoeffB_def]
  field_simp [hτ_pos.ne', h1τ]; ring

private lemma spectralFunctional_fin3_quad (c : StripConfig 2) (a0 a1 a2 b01 b12 : ℂ) :
    spectralFunctional c.eta c.tau (fun θ =>
        a0 * (θ 0 : ℂ) ^ 2 + a1 * (θ 1 : ℂ) ^ 2 + a2 * (θ 2 : ℂ) ^ 2 +
          b01 * ((θ 0 : ℂ) * (θ 1 : ℂ)) + b12 * ((θ 1 : ℂ) * (θ 2 : ℂ))) =
      (a0 * (((deltaTau c.tau 0 - (etaAug c.eta (0 : Fin 3).succ -
            etaAug c.eta (0 : Fin 3).castSucc) ^ 2) / deltaTau c.tau 0 ^ 2 : ℝ) : ℂ) +
        a1 * (((deltaTau c.tau 1 - (etaAug c.eta (1 : Fin 3).succ -
            etaAug c.eta (1 : Fin 3).castSucc) ^ 2) / deltaTau c.tau 1 ^ 2 : ℝ) : ℂ) +
        a2 * (((deltaTau c.tau 2 - (etaAug c.eta (2 : Fin 3).succ -
            etaAug c.eta (2 : Fin 3).castSucc) ^ 2) / deltaTau c.tau 2 ^ 2 : ℝ) : ℂ) -
        b01 * (((etaAug c.eta (0 : Fin 3).succ - etaAug c.eta (0 : Fin 3).castSucc) *
            (etaAug c.eta (1 : Fin 3).succ - etaAug c.eta (1 : Fin 3).castSucc) /
            (deltaTau c.tau 0 * deltaTau c.tau 1) : ℝ) : ℂ) -
        b12 * (((etaAug c.eta (1 : Fin 3).succ - etaAug c.eta (1 : Fin 3).castSucc) *
            (etaAug c.eta (2 : Fin 3).succ - etaAug c.eta (2 : Fin 3).castSucc) /
            (deltaTau c.tau 1 * deltaTau c.tau 2) : ℝ) : ℂ)) *
        spectralFunctional c.eta c.tau (fun _ => 1) := by
  have hint_sq : ∀ k : Fin 3,
      Integrable (fun θ : Fin 3 → ℝ => (θ k : ℂ) ^ 2 * spectralKernel c.eta c.tau θ) := fun k => by
    fin_cases k
    · simpa [Fin.prod_univ_three] using integrable_monomial_spectralKernel c.eta c.tau
        c.tau_top c.tau_strictAnti c.tau_bot ![2, 0, 0] (fun i => by fin_cases i <;> simp)
    · simpa [Fin.prod_univ_three] using integrable_monomial_spectralKernel c.eta c.tau
        c.tau_top c.tau_strictAnti c.tau_bot ![0, 2, 0] (fun i => by fin_cases i <;> simp)
    · simpa [Fin.prod_univ_three] using integrable_monomial_spectralKernel c.eta c.tau
        c.tau_top c.tau_strictAnti c.tau_bot ![0, 0, 2] (fun i => by fin_cases i <;> simp)
  have hint01 : Integrable
      (fun θ : Fin 3 → ℝ => ((θ 0 : ℂ) * (θ 1 : ℂ)) * spectralKernel c.eta c.tau θ) := by
    simpa [Fin.prod_univ_three, mul_assoc] using integrable_monomial_spectralKernel c.eta c.tau
      c.tau_top c.tau_strictAnti c.tau_bot ![1, 1, 0] (fun i => by fin_cases i <;> simp)
  have hint12 : Integrable
      (fun θ : Fin 3 → ℝ => ((θ 1 : ℂ) * (θ 2 : ℂ)) * spectralKernel c.eta c.tau θ) := by
    simpa [Fin.prod_univ_three, mul_assoc] using integrable_monomial_spectralKernel c.eta c.tau
      c.tau_top c.tau_strictAnti c.tau_bot ![0, 1, 1] (fun i => by fin_cases i <;> simp)
  have hs : ∀ (α : ℂ) {f : (Fin 3 → ℝ) → ℂ},
      Integrable (fun θ => f θ * spectralKernel c.eta c.tau θ) →
      Integrable (fun θ => (α * f θ) * spectralKernel c.eta c.tau θ) := fun α {_} hf =>
    (hf.const_mul α).congr (ae_of_all _ fun _ => by dsimp only; ring)
  have h1 := hs a0 (hint_sq 0); have h2 := hs a1 (hint_sq 1); have h3 := hs a2 (hint_sq 2)
  have h4 := hs b01 hint01; have h5 := hs b12 hint12
  have ha : ∀ {f g : (Fin 3 → ℝ) → ℂ},
      Integrable (fun θ => f θ * spectralKernel c.eta c.tau θ) →
      Integrable (fun θ => g θ * spectralKernel c.eta c.tau θ) →
      Integrable (fun θ => (f θ + g θ) * spectralKernel c.eta c.tau θ) := fun {_ _} hf hg =>
    (hf.add hg).congr (ae_of_all _ fun _ => by dsimp only [Pi.add_apply]; ring)
  rw [spectralFunctional_add_of_integrable c.eta c.tau (ha (ha (ha h1 h2) h3) h4) h5,
    spectralFunctional_add_of_integrable c.eta c.tau (ha (ha h1 h2) h3) h4,
    spectralFunctional_add_of_integrable c.eta c.tau (ha h1 h2) h3,
    spectralFunctional_add_of_integrable c.eta c.tau h1 h2,
    spectralFunctional_const_mul, spectralFunctional_const_mul, spectralFunctional_const_mul,
    spectralFunctional_const_mul, spectralFunctional_const_mul,
    spectralFunctional_coord_sq c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 0,
    spectralFunctional_coord_sq c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 1,
    spectralFunctional_coord_sq c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 2,
    spectralFunctional_coord_mul_of_ne c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot
      (by decide : (0 : Fin 3) ≠ 1),
    spectralFunctional_coord_mul_of_ne c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot
      (by decide : (1 : Fin 3) ≠ 2)]
  ring

private lemma parallel_aug_params (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    let η := rescaledX R m x;
    let τ := rescaledY R y;
    deltaTau c.tau 0 = 1 - τ ∧ deltaTau c.tau 1 = 2 * τ ∧ deltaTau c.tau 2 = 1 - τ ∧
      (etaAug c.eta (0 : Fin 3).succ - etaAug c.eta (0 : Fin 3).castSucc = η) ∧
      (etaAug c.eta (1 : Fin 3).succ - etaAug c.eta (1 : Fin 3).castSucc = 0) ∧
      (etaAug c.eta (2 : Fin 3).succ - etaAug c.eta (2 : Fin 3).castSucc = -η) := by
  intro c η τ
  have hτ_eq : c.tau = ![τ, -τ] := parallelPairConfig_tau R m x y hR hm hy0 hyR
  have he_eq : c.eta = ![η, η] := parallelPairConfig_eta R m x y hR hm hy0 hyR
  refine ⟨by simp [hτ_eq, deltaTau_def, tauAug_def],
    by simp [hτ_eq, deltaTau_def, tauAug_def]; ring,
    by simp [hτ_eq, deltaTau_def, tauAug_def]; ring,
    by simp [he_eq, etaAug_def], by simp [he_eq, etaAug_def], by simp [he_eq, etaAug_def]⟩

/-- Exact parallel spectral moment identity
`Lbag (θ_0 - θ_1)^2 + (θ_1 - θ_2)^2 Rbag_∥ = B(η, τ) * Lbag 1 Rbag_∥`. -/
theorem spectralFunctional_diff_sq_sum_parallel (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    let η := rescaledX R m x;
    let τ := rescaledY R y;
    spectralFunctional c.eta c.tau (fun θ => (((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 : ℝ) : ℂ)) =
      ((parallelCoeffB η τ : ℝ) : ℂ) * spectralFunctional c.eta c.tau (fun _ => 1) := by
  intro c η τ
  have hexp : (fun θ : Fin 3 → ℝ => (((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 : ℝ) : ℂ)) =
      fun θ => 1 * (θ 0 : ℂ) ^ 2 + 2 * (θ 1 : ℂ) ^ 2 + 1 * (θ 2 : ℂ) ^ 2 +
        (-2) * ((θ 0 : ℂ) * (θ 1 : ℂ)) + (-2) * ((θ 1 : ℂ) * (θ 2 : ℂ)) := by
    ext θ; push_cast; ring
  rw [hexp, spectralFunctional_fin3_quad]
  obtain ⟨hd0, hd1, hd2, hs0, hs1, hs2⟩ := parallel_aug_params R m x y hR hm hy0 hyR
  rw [hd0, hd1, hd2, hs0, hs1, hs2]
  have hτ_pos : 0 < τ := by dsimp [τ]; rw [rescaledY_def]; positivity
  have h1τ : 1 - τ ≠ 0 := by
    have hlt : τ < 1 := by dsimp [τ]; rw [rescaledY_def, div_lt_one hR]; linarith
    linarith
  have hB : (1 - τ - η ^ 2) / (1 - τ) ^ 2 + 2 * ((2 * τ - 0 ^ 2) / (2 * τ) ^ 2) +
      (1 - τ - (-η) ^ 2) / (1 - τ) ^ 2 = parallelCoeffB η τ := by
    rw [parallelCoeffB_def]; field_simp [hτ_pos.ne', h1τ]; ring
  rw [← hB]; push_cast; ring

/-- Exact parallel outer rapidity moment identity
`Lbag θ_0 ^ 2 + θ_2 ^ 2 Rbag_∥ = E(η, τ) * Lbag 1 Rbag_∥`. -/
theorem spectralFunctional_outer_sq_sum_parallel (R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    let η := rescaledX R m x;
    let τ := rescaledY R y;
    spectralFunctional c.eta c.tau (fun θ => ((θ 0 ^ 2 + θ 2 ^ 2 : ℝ) : ℂ)) =
      ((parallelCoeffE η τ : ℝ) : ℂ) * spectralFunctional c.eta c.tau (fun _ => 1) := by
  intro c η τ
  have hexp : (fun θ : Fin 3 → ℝ => ((θ 0 ^ 2 + θ 2 ^ 2 : ℝ) : ℂ)) =
      fun θ => 1 * (θ 0 : ℂ) ^ 2 + 0 * (θ 1 : ℂ) ^ 2 + 1 * (θ 2 : ℂ) ^ 2 +
        0 * ((θ 0 : ℂ) * (θ 1 : ℂ)) + 0 * ((θ 1 : ℂ) * (θ 2 : ℂ)) := by
    ext θ; push_cast; ring
  rw [hexp, spectralFunctional_fin3_quad]
  obtain ⟨hd0, _, hd2, hs0, _, hs2⟩ := parallel_aug_params R m x y hR hm hy0 hyR
  rw [hd0, hd2, hs0, hs2]
  have hE : (1 - τ - η ^ 2) / (1 - τ) ^ 2 + (1 - τ - (-η) ^ 2) / (1 - τ) ^ 2 =
      parallelCoeffE η τ := by rw [parallelCoeffE_def]; ring
  rw [← hE]; push_cast; ring

/-- Field-theoretic mixed second horizontal derivative `∂_{x_1} ∂_{x_2} G_2|_∥` up to and
including order `R⁻¹` for the Ising model in parallel arrangement. -/
def isingParallelD2FieldTheory (M f₂ : ℝ) (c : StripConfig 2) : ℝ :=
  4 * M ^ 2 * passageProb c +
    M ^ 2 / (c.m * c.R) *
      ((2 / 3) * parallelCoeffB (c.eta 0) (c.tau 0) -
        8 * f₂ * (1 - parallelCoeffE (c.eta 0) (c.tau 0))) *
      passageProb c

/-- Definitional unfolding of `isingParallelD2FieldTheory`. -/
theorem isingParallelD2FieldTheory_def (M f₂ : ℝ) (c : StripConfig 2) :
    isingParallelD2FieldTheory M f₂ c =
      4 * M ^ 2 * passageProb c +
        M ^ 2 / (c.m * c.R) *
          ((2 / 3) * parallelCoeffB (c.eta 0) (c.tau 0) -
            8 * f₂ * (1 - parallelCoeffE (c.eta 0) (c.tau 0))) *
          passageProb c := by
  rfl

/-- Derivation of `isingParallelD2FieldTheory` on `parallelPairConfig` from the pole-canceled
spectral moments of `I_{-2}` and `I_0`. -/
theorem isingParallelD2FieldTheory_eq_spectral (M f₂ R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    -((4 * M ^ 2 * corrScale R m ^ (-2 : ℤ) : ℝ) : ℂ) *
        (-spectralFunctional c.eta c.tau (fun _ => 1) +
          ((2 / (m * R) : ℝ) : ℂ) *
            (-(f₂ : ℂ) *
                spectralFunctional c.eta c.tau (fun θ => ((θ 0 ^ 2 + θ 2 ^ 2 : ℝ) : ℂ)) -
              (1 / 12 : ℂ) *
                spectralFunctional c.eta c.tau
                  (fun θ => (((θ 0 - θ 1) ^ 2 + (θ 1 - θ 2) ^ 2 : ℝ) : ℂ)) +
              (f₂ : ℂ) * spectralFunctional c.eta c.tau (fun _ => 1))) =
      (isingParallelD2FieldTheory M f₂ c : ℂ) := by
  intro c
  rw [spectralFunctional_outer_sq_sum_parallel R m x y hR hm hy0 hyR,
    spectralFunctional_diff_sq_sum_parallel R m x y hR hm hy0 hyR,
    spectralFunctional_one_eq_passageProb c, isingParallelD2FieldTheory_def]
  have hce : c.eta 0 = rescaledX R m x := by simp [c, StripConfig.eta_def]
  have hcτ : c.tau 0 = rescaledY R y := by simp [c, StripConfig.tau_def]
  rw [parallelPairConfig_R, parallelPairConfig_m, hce, hcτ]
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hlam_ne : (corrScale R m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (corrScale_pos hR hm).ne'
  push_cast; field_simp [hm_ne, hR_ne, hlam_ne]; ring

/-- Probabilistic ansatz `∂_{x_1} ∂_{x_2} G_2^(prob.)|_∥` up to and including order `R⁻¹` for
the Ising model in parallel arrangement. -/
def isingParallelD2Prob (M f₂ : ℝ) (c : StripConfig 2) : ℝ :=
  4 * M ^ 2 * passageProb c +
    M ^ 2 / (c.m * c.R) *
      ((2 / 3) * parallelCoeffB (c.eta 0) (c.tau 0) +
        4 * f₂ * (1 + c.tau 0 ^ 2) * parallelCoeffB (c.eta 0) (c.tau 0)) *
      passageProb c

/-- Definitional unfolding of `isingParallelD2Prob`. -/
theorem isingParallelD2Prob_def (M f₂ : ℝ) (c : StripConfig 2) :
    isingParallelD2Prob M f₂ c =
      4 * M ^ 2 * passageProb c +
        M ^ 2 / (c.m * c.R) *
          ((2 / 3) * parallelCoeffB (c.eta 0) (c.tau 0) +
            4 * f₂ * (1 + c.tau 0 ^ 2) * parallelCoeffB (c.eta 0) (c.tau 0)) *
          passageProb c := by
  rfl

/-- Equivalence between the closed-form probabilistic formula `isingParallelD2Prob` and the
differential operator expression `4 M^2 P_2 + 2 M (A_1(τ_0) ∂_{x_0}^2 P_2 + A_1(τ_1) ∂_{x_1}^2 P_2)`
evaluated on `parallelPairConfig`. -/
theorem isingParallelD2Prob_eq_deriv_passageProb (M f₂ R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    isingParallelD2Prob M f₂ c =
      4 * M ^ 2 * passageProb c +
        2 * M *
          (isingStructureAmpA1 M c.m f₂ (c.tau 0) *
              deriv (fun t => deriv (fun t' => passageProb (c.updateX 0 t')) t) (c.x 0) +
            isingStructureAmpA1 M c.m f₂ (c.tau 1) *
              deriv (fun t => deriv (fun t' => passageProb (c.updateX 1 t')) t) (c.x 1)) := by
  intro c
  let η : ℝ := rescaledX R m x
  let τ : ℝ := rescaledY R y
  let lam : ℝ := corrScale R m
  have hlam_sq : lam ^ 2 = R / (2 * m) := corrScale_sq hR.le hm.le
  have hτ0 : c.tau 0 = τ := by simp [c, τ, StripConfig.tau_def]
  have hτ1 : c.tau 1 = -τ := by simp [c, τ, StripConfig.tau_def, rescaledY_def, neg_div]
  have hx0 : c.x 0 = x := by simp [c]
  have hx1 : c.x 1 = x := by simp [c]
  let g₀ : ℝ → ℝ := fun η₀ => normFactorN c.tau * Real.exp (-quadFormB ![η₀, η] c.tau)
  let g₁ : ℝ → ℝ := fun η₁ => normFactorN c.tau * Real.exp (-quadFormB ![η, η₁] c.tau)
  have hg0_eq : g₀ = fun t => normFactorN c.tau *
      Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / (1 - τ) + (t - η) ^ 2 / (2 * τ) + η ^ 2 / (1 - τ))) := by
    ext t; dsimp [g₀]; rw [parallelPairConfig_tau, quadFormB_parallel_tau, neg_mul]
  have hdiff0 : Differentiable ℝ g₀ := by rw [hg0_eq]; fun_prop
  have hdiff0' : Differentiable ℝ (deriv g₀) := by
    rw [hg0_eq]
    change Differentiable ℝ (fun s => deriv (fun t => _) s)
    rw [deriv1_exp_neg_quad]; fun_prop
  have hg1_eq : g₁ = g₀ := by
    ext t; dsimp [g₀, g₁]
    rw [parallelPairConfig_tau, quadFormB_parallel_tau, quadFormB_parallel_tau]
    congr 3; ring
  have hp0 : (fun t' : ℝ => passageProb (c.updateX 0 t')) =
      fun t' => lam ^ (-2 : ℤ) * g₀ (t' / lam) := by
    ext t'; rw [passageProb_eq_normFactor_exp (c.updateX 0 t')]
    have he : (c.updateX 0 t').eta = ![t' / lam, η] := by
      ext i; fin_cases i <;> simp [c, η, lam, StripConfig.eta_def, rescaledX_def]
    have hτ_upd : (c.updateX 0 t').tau = c.tau := by ext i; simp [StripConfig.tau_def]
    rw [StripConfig.updateX_R, StripConfig.updateX_m, hτ_upd, he]
    dsimp [c, g₀, lam]; rw [parallelPairConfig_R, parallelPairConfig_m]; ring
  have hp1 : (fun t' : ℝ => passageProb (c.updateX 1 t')) =
      fun t' => lam ^ (-2 : ℤ) * g₁ (t' / lam) := by
    ext t'; rw [passageProb_eq_normFactor_exp (c.updateX 1 t')]
    have he : (c.updateX 1 t').eta = ![η, t' / lam] := by
      ext i; fin_cases i <;> simp [c, η, lam, StripConfig.eta_def, rescaledX_def]
    have hτ_upd : (c.updateX 1 t').tau = c.tau := by ext i; simp [StripConfig.tau_def]
    rw [StripConfig.updateX_R, StripConfig.updateX_m, hτ_upd, he]
    dsimp [c, g₁, lam]; rw [parallelPairConfig_R, parallelPairConfig_m]; ring
  have hchain : ∀ (g : ℝ → ℝ) (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g)),
      deriv (fun t => deriv (fun t' => lam ^ (-2 : ℤ) * g (t' / lam)) t) x =
        lam ^ (-2 : ℤ) * lam⁻¹ ^ 2 * deriv (deriv g) η := fun g hg hg' => by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun t' => lam ^ (-2 : ℤ) * g (t' / lam))
        (lam ^ (-2 : ℤ) * (deriv g (t / lam) * lam⁻¹)) t := fun t => by
      have hlin : HasDerivAt (fun t' : ℝ => t' / lam) lam⁻¹ t := by
        simpa [one_div] using (hasDerivAt_id' t).div_const lam
      exact ((hg (t / lam)).hasDerivAt.comp t hlin).const_mul _
    rw [funext fun t => (hd1 t).deriv]
    have hlin_x : HasDerivAt (fun t : ℝ => t / lam) lam⁻¹ x := by
      simpa [one_div] using (hasDerivAt_id' x).div_const lam
    have hd2 := (((hg' (x / lam)).hasDerivAt.comp x hlin_x).mul_const lam⁻¹).const_mul
      (lam ^ (-2 : ℤ))
    have hxη : x / lam = η := rfl
    exact hd2.deriv.trans (by rw [hxη]; ring)
  rw [hx0, hx1, hp0, hp1, hchain g₀ hdiff0 hdiff0',
    hchain g₁ (hg1_eq ▸ hdiff0) (hg1_eq ▸ hdiff0'), hτ0, hτ1, isingStructureAmpA1_neg]
  have hsum_d2 := neg_add_iteratedDeriv_parallel_eq_parallelCoeffB R m x y hR hm hy0 hyR
  dsimp only at hsum_d2
  have hsum_g : deriv (deriv g₀) η + deriv (deriv g₁) η =
      -(parallelCoeffB η τ * (normFactorN c.tau * Real.exp (-quadFormB c.eta c.tau))) := by
    change deriv (fun s => deriv g₀ s) η + deriv (fun s => deriv g₁ s) η = _
    linarith [hsum_d2]
  have hP2 : passageProb c =
      lam ^ (-2 : ℤ) * normFactorN c.tau * Real.exp (-quadFormB c.eta c.tau) := by
    simpa [c, lam] using passageProb_eq_normFactor_exp c
  rw [isingParallelD2Prob_def, hτ0, show c.eta 0 = η by simp [c, η, StripConfig.eta_def],
    parallelPairConfig_m, parallelPairConfig_R, isingStructureAmpA1_def]
  have hrhs : 2 * M *
      (-(M / m ^ 2) * (1 / 6 + f₂ * (1 + τ ^ 2)) *
          (lam ^ (-2 : ℤ) * lam⁻¹ ^ 2 * deriv (deriv g₀) η) +
        -(M / m ^ 2) * (1 / 6 + f₂ * (1 + τ ^ 2)) *
          (lam ^ (-2 : ℤ) * lam⁻¹ ^ 2 * deriv (deriv g₁) η)) =
      -(2 * M ^ 2 / m ^ 2 * (1 / 6 + f₂ * (1 + τ ^ 2)) * lam⁻¹ ^ 2) *
        (lam ^ (-2 : ℤ) * (deriv (deriv g₀) η + deriv (deriv g₁) η)) := by ring
  rw [hrhs, hsum_g, show lam⁻¹ ^ 2 = 2 * m / R by rw [inv_pow, hlam_sq, inv_div], hP2]
  field_simp [hm.ne', hR.ne']; ring

/-- Exact discrepancy between the field-theoretic and probabilistic `O(R⁻¹)` parallel
two-point second derivatives for any `StripConfig 2` with `c.tau 0 ≠ 0`. -/
theorem isingParallelD2FieldTheory_sub_prob_of_tau_ne_zero (M f₂ : ℝ) {c : StripConfig 2}
    (hτ0 : c.tau 0 ≠ 0) :
    let η := c.eta 0;
    let τ := c.tau 0;
    isingParallelD2FieldTheory M f₂ c - isingParallelD2Prob M f₂ c =
      -(4 * f₂ * M ^ 2 / (c.m * c.R)) *
        ((1 + τ) / (τ * (1 - τ)) * ((1 - τ) ^ 2 + 2 * τ * η ^ 2)) *
        passageProb c := by
  intro η τ
  have hτ_ne : τ ≠ 0 := hτ0
  have h1τ : 1 - τ ≠ 0 := by linarith [(abs_lt.mp (c.abs_tau_lt_one 0)).2]
  rw [isingParallelD2FieldTheory_def, isingParallelD2Prob_def, parallelCoeffB_def,
    parallelCoeffE_def]
  change 4 * M ^ 2 * passageProb c +
      M ^ 2 / (c.m * c.R) *
        (2 / 3 * ((1 - τ ^ 2 - 2 * τ * η ^ 2) / (τ * (1 - τ) ^ 2)) -
          8 * f₂ * (1 - (2 - 2 * τ - 2 * η ^ 2) / (1 - τ) ^ 2)) *
        passageProb c -
      (4 * M ^ 2 * passageProb c +
        M ^ 2 / (c.m * c.R) *
          (2 / 3 * ((1 - τ ^ 2 - 2 * τ * η ^ 2) / (τ * (1 - τ) ^ 2)) +
            4 * f₂ * (1 + τ ^ 2) * ((1 - τ ^ 2 - 2 * τ * η ^ 2) / (τ * (1 - τ) ^ 2))) *
          passageProb c) = _
  field_simp [c.hm.ne', c.hR.ne', hτ_ne, h1τ]; ring

/-- Exact discrepancy between the field-theoretic and probabilistic `O(R⁻¹)` parallel
two-point second derivatives on `parallelPairConfig`. -/
theorem isingParallelD2FieldTheory_sub_prob (M f₂ R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    let η := rescaledX R m x;
    let τ := rescaledY R y;
    isingParallelD2FieldTheory M f₂ c - isingParallelD2Prob M f₂ c =
      -(4 * f₂ * M ^ 2 / (m * R)) *
        ((1 + τ) / (τ * (1 - τ)) * ((1 - τ) ^ 2 + 2 * τ * η ^ 2)) *
        passageProb c := by
  have hτ_pos : 0 < rescaledY R y := by rw [rescaledY_def]; positivity
  simpa [StripConfig.eta_def, StripConfig.tau_def] using
    isingParallelD2FieldTheory_sub_prob_of_tau_ne_zero M f₂
      (c := parallelPairConfig R m x y hR hm hy0 hyR)
      (by simpa [StripConfig.tau_def] using hτ_pos.ne')

/-- Universal breakdown of the probabilistic interpretation at order `R⁻¹`: for any
`c : StripConfig 2` with `0 < c.tau 0`, the field-theoretic and probabilistic `O(R⁻¹)`
parallel two-point formulas agree if and only if `M = 0 ∨ f₂ = 0`. -/
theorem isingParallelD2FieldTheory_eq_prob_iff (M f₂ : ℝ) {c : StripConfig 2}
    (hτ : 0 < c.tau 0) :
    isingParallelD2FieldTheory M f₂ c = isingParallelD2Prob M f₂ c ↔ M = 0 ∨ f₂ = 0 := by
  rw [← sub_eq_zero, isingParallelD2FieldTheory_sub_prob_of_tau_ne_zero M f₂ hτ.ne']
  have hτ1 : 0 < 1 - c.tau 0 := by linarith [(abs_lt.mp (c.abs_tau_lt_one 0)).2]
  have hgeom : 0 < (1 + c.tau 0) / (c.tau 0 * (1 - c.tau 0)) *
      ((1 - c.tau 0) ^ 2 + 2 * c.tau 0 * (c.eta 0) ^ 2) :=
    mul_pos (div_pos (by linarith) (mul_pos hτ hτ1))
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hτ1) (by positivity))
  constructor
  · intro h
    have h1 := ((mul_eq_zero.mp h).resolve_right (passageProb_pos c).ne')
    have h2 := (mul_eq_zero.mp h1).resolve_right hgeom.ne'
    have hmul : 4 * f₂ * M ^ 2 = 0 :=
      (div_eq_zero_iff.mp (neg_eq_zero.mp h2)).resolve_right (mul_pos c.hm c.hR).ne'
    rcases mul_eq_zero.mp hmul with h4f | hM2
    · exact Or.inr ((mul_eq_zero.mp h4f).resolve_left (by norm_num))
    · exact Or.inl (sq_eq_zero_iff.mp hM2)
  · rintro (rfl | rfl) <;> simp

/-- Specialization of the universal `O(R⁻¹)` breakdown theorem to every `parallelPairConfig`
with `0 < y < R / 2` and arbitrary horizontal coordinate `x`. -/
theorem isingParallelD2FieldTheory_parallel_eq_prob_iff (M f₂ R m x y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) :
    let c := parallelPairConfig R m x y hR hm hy0 hyR;
    isingParallelD2FieldTheory M f₂ c = isingParallelD2Prob M f₂ c ↔ M = 0 ∨ f₂ = 0 :=
  isingParallelD2FieldTheory_eq_prob_iff M f₂
    (by
      rw [parallelPairConfig_tau]
      simp only [Matrix.cons_val_zero, rescaledY_def]
      positivity)

end IsingTwoPointBreakdown

end Papers.arxiv_2104_05073
