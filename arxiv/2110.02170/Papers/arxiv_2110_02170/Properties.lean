module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, Aamir Hamid Dar,
   "Uncertainty Principles for Quaternion Linear Canonical S Transform", arXiv:2110.02170 (v1),
   https://arxiv.org/abs/2110.02170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02170.Defs

import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Operational Properties of the Quaternion Linear Canonical S-Transform

This module formalizes Properties 1–4 and Examples 1–2 in Section 3.2 of Bhat and Dar,
*Uncertainty Principles for Quaternion Linear Canonical S-Transform* (`arXiv:2110.02170v1`),
covering multiplication-operator reductions, marginal integration over translation, real linearity,
and parity covariance for the two-dimensional Q-LCST (`qLCST`), together with normalized Schwartz
counterexamples for quaternionic conjugation and noncommutativity:

* **Property 1 & Examples 1–2**: multiplication-operator reduction when `Ψ (u - x) w = Γ w`
  (`qLCST_of_indep_left`, `qLCST_of_indep_left_real`, `qLCST_one_window`), the `x`-dependent
  window reduction `Ψ (u - x) w = Γ x` (`qLCST_of_indep_right`, `qLCST_of_indep_right_real`),
  and normalized Schwartz conjugation witnesses (`qLCST_indep_left_ne_unconjugated_example`,
  `qLCST_indep_right_ne_unconjugated_example`).
* **Property 2**: marginal integral over the translation variable `u` recovering `twoSidedQLCT`
  (`integral_qLCST_fst`, `integral_qLCST_fst_of_integrable`,
  `integrable_qLCST_prod_of_integrable`).
* **Property 3**: finite and countable `ℝ`-linearity (`qLCST_sum`, `qLCST_tsum`) and a
  normalized Schwartz quaternionic left-scalar noncommutativity witness
  (`qLCST_smul_quat_ne_example`).
* **Property 4**: spatial-frequency parity covariance (`qLCST_parity`, `qLCST_parity_indep`).

## Main declarations

* `Papers.arxiv_2110_02170.qLCST_of_indep_left`,
  `Papers.arxiv_2110_02170.qLCST_of_indep_left_real`,
  `Papers.arxiv_2110_02170.qLCST_indep_left_ne_unconjugated_example`,
  `Papers.arxiv_2110_02170.qLCST_one_window`,
  `Papers.arxiv_2110_02170.qLCST_of_indep_right`,
  `Papers.arxiv_2110_02170.qLCST_of_indep_right_real`,
  `Papers.arxiv_2110_02170.qLCST_indep_right_ne_unconjugated_example`.
* `Papers.arxiv_2110_02170.integral_qLCST_fst`,
  `Papers.arxiv_2110_02170.integral_qLCST_fst_of_integrable`,
  `Papers.arxiv_2110_02170.integrable_qLCST_prod_of_integrable`.
* `Papers.arxiv_2110_02170.qLCST_sum`, `Papers.arxiv_2110_02170.qLCST_tsum`,
  `Papers.arxiv_2110_02170.qLCST_smul_quat_ne_example`.
* `Papers.arxiv_2110_02170.qLCST_parity`, `Papers.arxiv_2110_02170.qLCST_parity_indep`.

## Source correspondence

Corresponds to `main.tex`, Section 3.2 (Properties 1–4,
Examples 1–2):
* Property 1, eqs. (3.6)–(3.7): `qLCST_of_indep_left`, `qLCST_of_indep_left_real`,
  `qLCST_indep_left_ne_unconjugated_example`.
* Example 1, eq. (3.8): `qLCST_one_window`.
* Example 2, eq. (3.9): `qLCST_of_indep_right`, `qLCST_of_indep_right_real`,
  `qLCST_indep_right_ne_unconjugated_example`.
* Property 2, eq. (3.10): `integral_qLCST_fst`, `integral_qLCST_fst_of_integrable`,
  `integrable_qLCST_prod_of_integrable`.
* Property 3, eq. (3.11): `qLCST_sum`, `qLCST_tsum`, `qLCST_smul_quat_ne_example`.
* Property 4, eq. (3.12): `qLCST_parity`, `qLCST_parity_indep`.

## Formalization Notes

* Property 1 (eq. 3.7): `main.tex` omits the quaternion conjugate on `\Gamma(\mathbf{w})` and
  pulls `\Gamma(\mathbf{w})` to the left of `K_{M_1}^{\mu_1}(x_1, w_1) f(\mathbf{x})`, which
  requires `\overline{\Gamma(\mathbf{w})}` to commute with
  `K_{M_1}^{\mu_1}(x_1, w_1) f(\mathbf{x})` (automatic when `\Gamma(\mathbf{w}) \in \mathbb{R}`;
  refuted for general quaternion windows by `qLCST_indep_left_ne_unconjugated_example`).
* Example 2 (eq. 3.9): `main.tex` omits the quaternion conjugate on `\Gamma(\mathbf{x})` inside
  `g(\mathbf{x}) = f(\mathbf{x}) \overline{\Gamma(\mathbf{x})}` (refuted for non-constant
  quaternion-valued windows by `qLCST_indep_right_ne_unconjugated_example`).
* Property 3 (eq. 3.11): `main.tex` states left linearity for arbitrary quaternion scalars
  `\alpha_n \in \mathbb{H}`; because `K_{M_1}^{\mu_1}(x_1, w_1)` sits on the left of
  `f(\mathbf{x})` in (3.2), left scalar multiplication commutes with the transform for real
  scalars `\alpha_n \in \mathbb{R}` (or scalars commuting with `K_{M_1}^{\mu_1}`), not general
  quaternions (refuted by `qLCST_smul_quat_ne_example`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02170

open Quaternion MeasureTheory Filter
open scoped Quaternion Topology BigOperators SchwartzMap

private def leftMulQuatCLM (c : ℍ) : ℍ →L[ℝ] ℍ where
  toFun q := c * q
  map_add' p q := mul_add c p q
  map_smul' r q := by simp only [RingHom.id_apply, mul_smul_comm]
  cont := continuous_const.mul continuous_id

private lemma leftMulQuatCLM_apply (c q : ℍ) : leftMulQuatCLM c q = c * q := rfl

private def rightMulQuatCLM (c : ℍ) : ℍ →L[ℝ] ℍ where
  toFun q := q * c
  map_add' p q := add_mul p q c
  map_smul' r q := by simp only [RingHom.id_apply, smul_mul_assoc]
  cont := continuous_id.mul continuous_const

private lemma rightMulQuatCLM_apply (c q : ℍ) : rightMulQuatCLM c q = q * c := rfl

private def leftMulQuatCLE (c : ℍ) (hc : c ≠ 0) : ℍ ≃L[ℝ] ℍ where
  toFun q := c * q
  invFun q := c⁻¹ * q
  map_add' p q := mul_add c p q
  map_smul' r q := by simp only [RingHom.id_apply, mul_smul_comm]
  left_inv q := by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv q := by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma leftMulQuatCLE_apply (c : ℍ) (hc : c ≠ 0) (q : ℍ) :
    leftMulQuatCLE c hc q = c * q := rfl

private def rightMulQuatCLE (c : ℍ) (hc : c ≠ 0) : ℍ ≃L[ℝ] ℍ where
  toFun q := q * c
  invFun q := q * c⁻¹
  map_add' p q := add_mul p q c
  map_smul' r q := by simp only [RingHom.id_apply, smul_mul_assoc]
  left_inv q := by dsimp only; rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
  right_inv q := by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

private lemma rightMulQuatCLE_apply (c : ℍ) (hc : c ≠ 0) (q : ℍ) :
    rightMulQuatCLE c hc q = q * c := rfl

private def starQuatCLE : ℍ ≃L[ℝ] ℍ where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' r q := by simp only [RingHom.id_apply, Quaternion.star_smul]
  left_inv := star_star
  right_inv := star_star
  continuous_toFun := continuous_star
  continuous_invFun := continuous_star

private def imIQuatCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := QuaternionAlgebra.imI
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun q ↦ by
      rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
        normSq_def']
      exact Real.sqrt_le_sqrt (by
        change q.imI ^ 2 ≤ _
        nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK])

private lemma imIQuatCLM_apply (q : ℍ) : imIQuatCLM q = q.imI := rfl

private def coeRealQuatCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by simp [Algebra.linearMap_apply]

private lemma coeRealQuatCLM_apply (r : ℝ) : coeRealQuatCLM r = (r : ℍ) := rfl

private def gaussianSchwartz : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  (SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)).postcompCLM
    (coeRealQuatCLM.comp Complex.reCLM)

private lemma gaussianSchwartz_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianSchwartz x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  change coeRealQuatCLM (Complex.reCLM (SchwartzMap.gaussian (b := (Real.pi : ℂ)) _ x)) = _
  rw [SchwartzMap.gaussian_apply, Complex.reCLM_apply,
    show (-↑Real.pi * ↑‖x‖ ^ 2 : ℂ) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re, coeRealQuatCLM_apply]

private lemma integral_gaussianSchwartz :
    (∫ x : EuclideanSpace ℝ (Fin 2), (gaussianSchwartz x : ℍ)) = 1 := by
  have h0 := twoSidedQFT_gaussian (0 : EuclideanSpace ℝ (Fin 2))
  rw [norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, coe_one] at h0
  rw [← h0, twoSidedQFT_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [gaussianSchwartz_apply])

private lemma gaussianSchwartz_ne_ae_zero :
    ¬ ((gaussianSchwartz : EuclideanSpace ℝ (Fin 2) → ℍ) =ᵐ[volume] 0) := fun h0 ↦
  zero_ne_one ((integral_eq_zero_of_ae h0).symm.trans integral_gaussianSchwartz)

private lemma windowEnergy_gaussianSchwartz_pos :
    0 < windowEnergy (gaussianSchwartz : EuclideanSpace ℝ (Fin 2) → ℍ) :=
  windowEnergy_pos (gaussianSchwartz.memLp 2) gaussianSchwartz_ne_ae_zero

private lemma lctKernel_neg_neg (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (x w : ℝ) :
    lctKernel M hB u (-x) (-w) = lctKernel M hB u x w := by
  rw [lctKernel_def, lctKernel_def]
  congr 3
  ring

private lemma integrable_gaussian_real' {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-a * ‖x‖ ^ 2)) volume :=
  (Complex.reCLM.integrable_comp (by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simpa using ha) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [Complex.reCLM_apply, show -((a : ℂ) * ↑‖x‖ ^ 2) =
          ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re])

private lemma lctKernel_fourierMatrix_zero_I :
    lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatI 0 0 =
      (1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)) • (1 - quatI) := by
  have hcos : Real.cos (-(Real.pi / 4)) = Real.sqrt 2 / 2 := by simp [Real.cos_pi_div_four]
  have hsin : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    simp [Real.sin_neg, Real.sin_pi_div_four]
  have hc1 : ((Real.sqrt 2 / 2 : ℝ) : ℍ) = (Real.sqrt 2 / 2 : ℝ) • (1 : ℍ) :=
    (mul_one _).symm.trans (coe_mul_eq_smul _ 1)
  rw [lctKernel_fourierMatrix]
  simp only [zero_mul, zero_add]
  rw [exp_smul_quatI, hcos, hsin, hc1, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul]

private lemma lctKernel_fourierMatrix_zero_J :
    lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatJ 0 0 =
      (1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)) • (1 - quatJ) := by
  have hcos : Real.cos (-(Real.pi / 4)) = Real.sqrt 2 / 2 := by simp [Real.cos_pi_div_four]
  have hsin : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    simp [Real.sin_neg, Real.sin_pi_div_four]
  have hc1 : ((Real.sqrt 2 / 2 : ℝ) : ℍ) = (Real.sqrt 2 / 2 : ℝ) • (1 : ℍ) :=
    (mul_one _).symm.trans (coe_mul_eq_smul _ 1)
  rw [lctKernel_fourierMatrix]
  simp only [zero_mul, zero_add]
  rw [exp_smul_quatJ, hcos, hsin, hc1, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_smul]

private lemma lctKernel_fourierMatrix_zero_ne (u : ℍ) (hre : u.re = 0) (hnorm : ‖u‖ = 1) :
    lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) u 0 0 ≠ 0 := by
  intro h0
  have hn := norm_lctKernel hre hnorm
    (by simp : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0) 0 0
  rw [h0, norm_zero] at hn
  have hpos :
      0 < 1 / Real.sqrt (2 * Real.pi * |Matrix.SpecialLinearGroup.fourierMatrix 0 1|) := by
    simp only [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, abs_one, mul_one]
    positivity
  linarith

private lemma odd_coord_gaussian_integral_zero (i : Fin 2) (q : ℍ) :
    (∫ t : EuclideanSpace ℝ (Fin 2), (t i * Real.exp (-Real.pi * ‖t‖ ^ 2)) • q) = 0 := by
  let h : EuclideanSpace ℝ (Fin 2) → ℍ :=
    fun t ↦ (t i * Real.exp (-Real.pi * ‖t‖ ^ 2)) • q
  have hneg := integral_neg_eq_self h volume
  have hpt (t : EuclideanSpace ℝ (Fin 2)) : h (-t) = -h t := by
    dsimp only [h]; rw [PiLp.neg_apply, norm_neg, neg_mul, neg_smul]
  simp_rw [hpt, integral_neg] at hneg
  have h2 : (2 : ℝ) • ∫ t, h t = 0 := by
    rw [two_smul]; nth_rw 2 [← hneg]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### 1. Property 1 and Examples 1–2: Special window structures -/

/-- **Left-multiplication reduction (commuting quaternion case)**: if `Ψ (u - x) w = Γ w` is
independent of `x` and `star (Γ w)` commutes pointwise with
`lctKernel M₁ h₁ quatI (x 0) (w 0) * f x`, then `qLCST` acts as left multiplication by
`star (Γ w)` on `twoSidedQLCT M₁ M₂ h₁ h₂ f w`. -/
theorem qLCST_of_indep_left (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (Γ : EuclideanSpace ℝ (Fin 2) → ℍ)
    (hΨ : ∀ x u w, Ψ (u - x) w = Γ w)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2))
    (hcomm : ∀ x, Commute (star (Γ w)) (lctKernel M₁ h₁ quatI (x 0) (w 0) * f x)) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w = star (Γ w) * twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  by_cases h0 : star (Γ w) = 0
  · rw [qLCST_def, h0, zero_mul]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [hΨ x u w, h0, mul_zero, zero_mul]; rfl)
  · rw [qLCST_def, twoSidedQLCT_def]
    let L := leftMulQuatCLE (star (Γ w)) h0
    change _ = L (∫ x : EuclideanSpace ℝ (Fin 2),
      lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * lctKernel M₂ h₂ quatJ (x 1) (w 1))
    rw [← L.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [L]
    rw [leftMulQuatCLE_apply, hΨ x u w, ← mul_assoc (star (Γ w)), (hcomm x).eq]

/-- **Left-multiplication reduction (real-valued window)**: if `Ψ (u - x) w = (c w : ℍ)` for a
real-valued function `c`, then `qLCST` reduces unconditionally to multiplication by `(c w : ℍ)`. -/
theorem qLCST_of_indep_left_real (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hΨ : ∀ x u w, Ψ (u - x) w = (c w : ℍ))
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w = (c w : ℍ) * twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  have h := qLCST_of_indep_left Ψ (fun w ↦ (c w : ℍ)) hΨ M₁ M₂ h₁ h₂ f u w fun x ↦ by
    rw [star_coe]
    exact Algebra.commutes (c w) (lctKernel M₁ h₁ quatI (x 0) (w 0) * f x)
  rwa [star_coe] at h

/-- **Counterexample to unconjugated left multiplication for x-independent windows**: for
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix`, `f` the normalized Schwartz Gaussian, and
`Γ w = f w * quatJ`, `qLCST` at `(0, 0)` does not equal
`Γ 0 * twoSidedQLCT M₁ M₂ h₁ h₂ f 0`. -/
theorem qLCST_indep_left_ne_unconjugated_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (Γ f : EuclideanSpace ℝ (Fin 2) → ℍ),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous Γ ∧ Integrable Γ volume ∧ MemLp Γ 2 volume ∧ ¬ (Γ =ᵐ[volume] 0) ∧
      qLCST (fun _ w ↦ Γ w) M₁ M₂ h₁ h₂ f 0 0 ≠
        Γ 0 * twoSidedQLCT M₁ M₂ h₁ h₂ f 0 := by
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let Γ : EuclideanSpace ℝ (Fin 2) → ℍ := fun w ↦ gaussianSchwartz w * quatJ
  have hΓ_cont : Continuous Γ := gaussianSchwartz.continuous.mul continuous_const
  have hΓ_int : Integrable Γ volume :=
    (rightMulQuatCLM quatJ).integrable_comp gaussianSchwartz.integrable
  have hΓ_mem : MemLp Γ 2 volume :=
    (gaussianSchwartz.memLp 2).norm.mono' hΓ_cont.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by dsimp only [Γ]; rw [norm_mul, norm_quatJ, mul_one])
  have hΓ0 : Γ 0 = quatJ := by
    dsimp only [Γ]
    rw [gaussianSchwartz_apply, norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, coe_one,
      one_mul]
  have hΓ_ne : ¬ (Γ =ᵐ[volume] 0) := fun h0 ↦ by
    have hpt0 : Γ 0 = 0 := congrFun ((hΓ_cont.ae_eq_iff_eq volume continuous_const).mp h0) 0
    rw [hΓ0] at hpt0
    have him := congrArg QuaternionAlgebra.imJ hpt0
    simp at him
  have h1 : F 0 1 ≠ 0 := by simp [F]
  refine ⟨F, F, h1, h1, Γ, f,
    gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
    gaussianSchwartz_ne_ae_zero, hΓ_cont, hΓ_int, hΓ_mem, hΓ_ne, ?_⟩
  let cI : ℍ := lctKernel F h1 quatI 0 0
  let cJ : ℍ := lctKernel F h1 quatJ 0 0
  let I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖x‖ ^ 2)
  have hI₀_pos : 0 < I₀ := integral_exp_pos (integrable_gaussian_real' Real.pi_pos)
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  have hL : qLCST (fun _ w ↦ Γ w) F F h1 h1 f 0 0 =
      I₀ • (cI * (-quatJ) * cJ) := by
    rw [qLCST_def]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) * f x *
          star (Γ 0) * lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Real.exp (-Real.pi * ‖x‖ ^ 2) • (cI * (-quatJ) * cJ) := by
      intro x
      have hkI : lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
        rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
      have hkJ : lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) = cJ := by
        rw [h01]; simp [cJ, F, lctKernel_fourierMatrix]
      rw [hkI, hkJ, hΓ0, star_quatJ]
      dsimp only [f]
      rw [gaussianSchwartz_apply, show (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) =
          Real.exp (-Real.pi * ‖x‖ ^ 2) • (1 : ℍ) by ext <;> simp,
        mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc]
    simp_rw [hpt]
    rw [integral_smul_const]
  have hR : Γ 0 * twoSidedQLCT F F h1 h1 f 0 =
      I₀ • (quatJ * cI * cJ) := by
    rw [twoSidedQLCT_def]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) * f x *
          lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Real.exp (-Real.pi * ‖x‖ ^ 2) • (cI * cJ) := by
      intro x
      have hkI : lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
        rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
      have hkJ : lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) = cJ := by
        rw [h01]; simp [cJ, F, lctKernel_fourierMatrix]
      rw [hkI, hkJ]
      dsimp only [f]
      rw [gaussianSchwartz_apply, show (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) =
          Real.exp (-Real.pi * ‖x‖ ^ 2) • (1 : ℍ) by ext <;> simp,
        mul_smul_comm, mul_one, smul_mul_assoc]
    simp_rw [hpt]
    rw [integral_smul_const, hΓ0, mul_smul_comm, mul_assoc]
  let a : ℝ := 1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)
  have ha_sq : a * a = 1 / (4 * Real.pi) := by
    dsimp only [a]
    rw [show (1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)) *
        (1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)) =
        (1 / (Real.sqrt (2 * Real.pi) ^ 2)) * (Real.sqrt 2 ^ 2 / 4) by ring,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have himL : (cI * (-quatJ) * cJ).imJ = -(1 / (4 * Real.pi)) := by
    rw [show cI = a • (1 - quatI) from lctKernel_fourierMatrix_zero_I,
      show cJ = a • (1 - quatJ) from lctKernel_fourierMatrix_zero_J,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ha_sq, imJ_smul,
      show (1 - quatI) * (-quatJ) * (1 - quatJ) = ⟨-1, 1, -1, 1⟩ by ext <;> simp]
    simp
  have himR : (quatJ * cI * cJ).imJ = 1 / (4 * Real.pi) := by
    rw [show cI = a • (1 - quatI) from lctKernel_fourierMatrix_zero_I,
      show cJ = a • (1 - quatJ) from lctKernel_fourierMatrix_zero_J,
      mul_smul_comm a quatJ, smul_mul_assoc, mul_smul_comm a, smul_smul, ha_sq,
      imJ_smul, show quatJ * (1 - quatI) * (1 - quatJ) = ⟨1, 1, 1, 1⟩ by ext <;> simp]
    simp
  rw [hL, hR]
  intro hcontra
  have him := congrArg QuaternionAlgebra.imJ hcontra
  simp only [imJ_smul, himL, himR, smul_eq_mul] at him
  have hpi : 0 < 1 / (4 * Real.pi) := by positivity
  nlinarith

/-- **Constant unit window**: for the constant unit window `Ψ (u - x) w = 1`, `qLCST` reduces
directly to `twoSidedQLCT`. -/
theorem qLCST_one_window (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST (fun _ _ ↦ 1) M₁ M₂ h₁ h₂ f u w = twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  have h := qLCST_of_indep_left_real (fun _ _ ↦ 1) (fun _ ↦ 1)
    (fun _ _ _ ↦ by simp) M₁ M₂ h₁ h₂ f u w
  rwa [coe_one, one_mul] at h

/-- **Right-multiplication reduction (quaternionic)**: if `Ψ (u - x) w = Γ x` at fixed `(u, w)`,
then `qLCST` equals `twoSidedQLCT` applied to `x ↦ f x * star (Γ x)`. -/
theorem qLCST_of_indep_right (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (Γ : EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2))
    (hΨ : ∀ x, Ψ (u - x) w = Γ x) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w = twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (Γ x)) w := by
  rw [qLCST_eq_twoSidedQLCT]
  congr 1; funext x; rw [hΨ x]

/-- **Right-multiplication reduction (real-valued)**: if `Ψ (u - x) w = (c x : ℍ)` at fixed
`(u, w)` for a real-valued function `c`, then `qLCST` equals `twoSidedQLCT` applied to
`x ↦ f x * (c x : ℍ)`. -/
theorem qLCST_of_indep_right_real (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2))
    (hΨ : ∀ x, Ψ (u - x) w = (c x : ℍ)) :
    qLCST Ψ M₁ M₂ h₁ h₂ f u w = twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * (c x : ℍ)) w := by
  rw [qLCST_of_indep_right Ψ (fun x ↦ (c x : ℍ)) M₁ M₂ h₁ h₂ f u w hΨ]
  congr 1; funext x; rw [star_coe]

/-- **Counterexample to unconjugated right multiplication for u-independent windows**: for a
non-constant normalized Schwartz window `ψ` (`∫ ψ = 1`, `0 < windowEnergy ψ`) and Schwartz signal
`f`, `qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w` does not equal
`twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * Γ x) w` where `Γ x = ψ (u - x)`. -/
theorem qLCST_indep_right_ne_unconjugated_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ Γ : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      (∀ x, ψ (u - x) = Γ x) ∧ ¬ (∃ c : ℍ, ∀ x, Γ x = c) ∧
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w ≠
        twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * Γ x) w := by
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  have hx0_tg : (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 0 : ℍ)).HasTemperateGrowth :=
    (coeRealQuatCLM.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)).hasTemperateGrowth
  have h1x0_tg : (fun t : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℍ) + t 0 • quatI).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℍ)).add
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasTemperateGrowth.smul
        (Function.HasTemperateGrowth.const quatI))
  let fS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) hx0_tg gaussianSchwartz
  let ψS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) h1x0_tg gaussianSchwartz
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑fS
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑ψS
  let Γ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ ψ (0 - x)
  have hf_apply (x : EuclideanSpace ℝ (Fin 2)) :
      f x = ((x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℍ) := by
    change gaussianSchwartz x * (x 0 : ℍ) = _
    rw [gaussianSchwartz_apply, ← coe_mul, mul_comm]
  have hψ_apply (t : EuclideanSpace ℝ (Fin 2)) :
      ψ t = (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ) +
        (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI := by
    change gaussianSchwartz t * ((1 : ℍ) + t 0 • quatI) = _
    rw [gaussianSchwartz_apply, mul_add, mul_one, mul_smul_comm, coe_mul_eq_smul, smul_smul,
      mul_comm]
  have hΓ_apply (x : EuclideanSpace ℝ (Fin 2)) :
      Γ x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) -
        (x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2)) • quatI := by
    dsimp only [Γ]
    rw [hψ_apply, zero_sub, norm_neg, PiLp.neg_apply]
    simp only [neg_mul, neg_smul, sub_eq_add_neg]
  let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp0 : p₀ 0 = 1 := by simp [p₀]
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hpt : f p₀ = 0 := congrFun ((fS.continuous.ae_eq_iff_eq volume continuous_const).mp h0) p₀
    rw [hf_apply, hp0, one_mul] at hpt
    have hre := congrArg QuaternionAlgebra.re hpt
    simp at hre
  have hψ_unit : (∫ t, ψ t) = 1 := by
    have hsub : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
        (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI) volume :=
      (ψS.integrable.sub gaussianSchwartz.integrable).congr (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.sub_apply]
        change ψ t - gaussianSchwartz t = _
        rw [hψ_apply, gaussianSchwartz_apply, add_sub_cancel_left])
    rw [show ψ = fun t ↦ gaussianSchwartz t +
          (t 0 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI from funext fun t ↦ by
          rw [hψ_apply, gaussianSchwartz_apply],
      integral_add gaussianSchwartz.integrable hsub, integral_gaussianSchwartz,
      odd_coord_gaussian_integral_zero 0 quatI, add_zero]
  have hψ_ne : ¬ (ψ =ᵐ[volume] 0) := fun h0 ↦
    zero_ne_one ((integral_eq_zero_of_ae h0).symm.trans hψ_unit)
  have hΛ : 0 < windowEnergy ψ := windowEnergy_pos (ψS.memLp 2) hψ_ne
  have hΓ_nonconst : ¬ (∃ c : ℍ, ∀ x, Γ x = c) := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc p₀
    have him := congrArg QuaternionAlgebra.imI (h0.trans h1.symm)
    rw [hΓ_apply, hΓ_apply] at him
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    simp only [h00, zero_mul, zero_smul, sub_zero, imI_coe, hp0, one_mul, imI_sub,
      imI_smul, imI_quatI, smul_eq_mul, mul_one, zero_sub] at him
    linarith [Real.exp_pos (-Real.pi * ‖p₀‖ ^ 2)]
  have h1 : F 0 1 ≠ 0 := by simp [F]
  refine ⟨F, F, h1, h1, f, ψ, Γ, 0, 0,
    fS.continuous, fS.integrable, fS.memLp 2, hf_ne,
    ψS.continuous, ψS.integrable, ψS.memLp 2, hψ_ne, hψ_unit, hΛ,
    fun _ ↦ rfl, hΓ_nonconst, ?_⟩
  rw [qLCST_of_indep_right (fun t _ ↦ ψ t) Γ F F h1 h1 f 0 0 fun _ ↦ rfl]
  let cI : ℍ := lctKernel F h1 quatI 0 0
  let cJ : ℍ := lctKernel F h1 quatJ 0 0
  have hcI : cI ≠ 0 := lctKernel_fourierMatrix_zero_ne quatI re_quatI norm_quatI
  have hcJ : cJ ≠ 0 := lctKernel_fourierMatrix_zero_ne quatJ re_quatJ norm_quatJ
  let L := leftMulQuatCLE cI hcI
  let R := rightMulQuatCLE cJ hcJ
  have hqlct_factor (g : EuclideanSpace ℝ (Fin 2) → ℍ) :
      twoSidedQLCT F F h1 h1 g 0 = (L.trans R) (∫ x, g x) := by
    rw [twoSidedQLCT_def, ← (L.trans R).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
    have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
    have hkI : lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
      rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
    have hkJ : lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) = cJ := by
      rw [h01]; simp [cJ, F, lctKernel_fourierMatrix]
    dsimp only [ContinuousLinearEquiv.trans_apply, L, R]
    rw [rightMulQuatCLE_apply, leftMulQuatCLE_apply, hkI, hkJ]
  intro hcontra
  rw [hqlct_factor, hqlct_factor] at hcontra
  have hint_eq := (L.trans R).injective hcontra
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ f x * star (Γ x)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ f x * Γ x
  have hg₁_int : Integrable g₁ volume :=
    integrable_mul_star_sub_of_memLp (fS.memLp 2) (ψS.memLp 2) 0
  have hg₂_int : Integrable g₂ volume := by
    let ψstarS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
      ψS.postcompCLM starQuatCLE.toContinuousLinearMap
    refine (integrable_mul_star_sub_of_memLp (fS.memLp 2) (ψstarS.memLp 2) 0).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g₂, Γ]
    change f x * star (star (ψ (0 - x))) = f x * ψ (0 - x)
    rw [star_star]
  have hdiff_zero : ∫ x : EuclideanSpace ℝ (Fin 2), imIQuatCLM (g₁ x - g₂ x) = 0 := by
    have hcomm := imIQuatCLM.integral_comp_comm (hg₁_int.sub hg₂_int)
    dsimp only [Pi.sub_apply] at hcomm
    rw [hcomm, integral_sub hg₁_int hg₂_int, hint_eq, sub_self, map_zero]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 2 * x 0 ^ 2 * Real.exp (-2 * Real.pi * ‖x‖ ^ 2)
  have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ imIQuatCLM (g₁ x - g₂ x)) = φ := by
    funext x
    rw [imIQuatCLM_apply]
    dsimp only [g₁, g₂, φ]
    rw [hf_apply, hΓ_apply]
    have hstar : star ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) -
        (x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2)) • quatI) =
        (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) +
        (x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2)) • quatI := by
      rw [star_sub, star_coe, Quaternion.star_smul, star_quatI, smul_neg, sub_neg_eq_add]
    have hexp2 : Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
        Real.exp (-2 * Real.pi * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hstar, ← mul_sub]
    have hsub : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) +
          (x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2)) • quatI) -
        ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) -
          (x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2)) • quatI) =
        (2 * (x 0 * Real.exp (-Real.pi * ‖x‖ ^ 2))) • quatI := by
      rw [add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
    rw [hsub, mul_smul_comm, coe_mul_eq_smul, smul_smul, imI_smul, imI_quatI, smul_eq_mul,
      mul_one]
    linear_combination 2 * x 0 ^ 2 * hexp2
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    have := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    fun_prop
  have hφ_int : Integrable φ volume := by
    rw [← hpt]
    exact imIQuatCLM.integrable_comp (hg₁_int.sub hg₂_int)
  have hφ_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), φ x := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ by dsimp only [φ]; positivity) hφ_int]
    refine (isOpen_ne_fun hφ_cont continuous_const).measure_pos volume ⟨p₀, ?_⟩
    change 2 * p₀ 0 ^ 2 * Real.exp (-2 * Real.pi * ‖p₀‖ ^ 2) ≠ 0
    rw [hp0]
    positivity
  rw [hpt] at hdiff_zero
  linarith

/-! ### 2. Property 2: Marginal integral over the translation variable -/

/-- Joint product-measure integrability of the Q-LCST integrand whenever `f ∈ L¹` and
`t ↦ Ψ t w ∈ L¹`. -/
theorem integrable_qLCST_prod_of_integrable
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} {w : EuclideanSpace ℝ (Fin 2)}
    (hf_int : Integrable f volume)
    (hΨ_meas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Ψ (p.1 - p.2) w) (volume.prod volume))
    (hΨ_int : Integrable (fun t ↦ Ψ t w) volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₁ h₁ quatI (p.2 0) (w 0) * f p.2 * star (Ψ (p.1 - p.2) w) *
        lctKernel M₂ h₂ quatJ (p.2 1) (w 1)) (volume.prod volume) := by
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|) * (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|))
  have hf_snd : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      f p.2) (volume.prod volume) :=
    hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        c * (‖Ψ (p.1 - p.2) w‖ * ‖f p.2‖)) (volume.prod volume) :=
    aestronglyMeasurable_const.mul (hΨ_meas.norm.mul hf_snd.norm)
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      c * (‖Ψ (p.1 - p.2) w‖ * ‖f p.2‖)) (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have hsub : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖Ψ (u - x) w‖) volume :=
        hΨ_int.norm.comp_sub_right x
      exact (hsub.mul_const ‖f x‖).const_mul c
    · have hval : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ∫ u : EuclideanSpace ℝ (Fin 2), ‖c * (‖Ψ (u - x) w‖ * ‖f x‖)‖) =
          fun x ↦ (|c| * ∫ t : EuclideanSpace ℝ (Fin 2), ‖Ψ t w‖) * ‖f x‖ := by
        funext x
        have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖c * (‖Ψ (u - x) w‖ * ‖f x‖)‖) =
            fun u ↦ (|c| * ‖f x‖) * ‖Ψ (u - x) w‖ := by
          funext u
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          ring
        rw [heq, integral_const_mul, integral_sub_right_eq_self (fun t ↦ ‖Ψ t w‖) x]
        ring
      rw [hval]
      exact hf_int.norm.const_mul (|c| * ∫ t : EuclideanSpace ℝ (Fin 2), ‖Ψ t w‖)
  refine hprod.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
  · exact ((((continuous_lctKernel_left M₁ h₁ quatI (w 0)).comp
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd)).aestronglyMeasurable.mul
      hf_snd).mul hΨ_meas.star).mul
      (((continuous_lctKernel_left M₂ h₂ quatJ (w 1)).comp
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd)).aestronglyMeasurable)
  · dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_lctKernel re_quatI norm_quatI h₁,
      norm_lctKernel re_quatJ norm_quatJ h₂, Quaternion.norm_star]
    have hring : 1 / Real.sqrt (2 * Real.pi * |M₁ 0 1|) * ‖f p.2‖ * ‖Ψ (p.1 - p.2) w‖ *
        (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)) = c * (‖Ψ (p.1 - p.2) w‖ * ‖f p.2‖) := by
      dsimp only [c]; ring
    exact hring.le

/-- **Marginal integral over translation**: integrating the Q-LCST over the translation parameter
`u ∈ ℝ²` yields `twoSidedQLCT M₁ M₂ h₁ h₂ f w` whenever `∫ t, Ψ t w = 1`. -/
theorem integral_qLCST_fst {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} {w : EuclideanSpace ℝ (Fin 2)}
    (hInt : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₁ h₁ quatI (p.2 0) (w 0) * f p.2 * star (Ψ (p.1 - p.2) w) *
        lctKernel M₂ h₂ quatJ (p.2 1) (w 1)) (volume.prod volume))
    (hΨ_unit : ∫ t : EuclideanSpace ℝ (Fin 2), Ψ t w = 1) :
    ∫ u : EuclideanSpace ℝ (Fin 2), qLCST Ψ M₁ M₂ h₁ h₂ f u w =
      twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  have hΨ_int : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦ Ψ t w) volume := by
    by_contra hnot
    exact one_ne_zero (hΨ_unit.symm.trans (integral_undef hnot))
  simp_rw [qLCST_def]
  rw [integral_integral_swap hInt, twoSidedQLCT_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let L := leftMulQuatCLM (lctKernel M₁ h₁ quatI (x 0) (w 0) * f x)
  let R := rightMulQuatCLM (lctKernel M₂ h₂ quatJ (x 1) (w 1))
  have hΨ_sub_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ star (Ψ (u - x) w)) volume :=
    (starQuatCLE.toContinuousLinearMap.integrable_comp hΨ_int).comp_sub_right x
  have h1 : (∫ u : EuclideanSpace ℝ (Fin 2),
      lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * star (Ψ (u - x) w) *
        lctKernel M₂ h₂ quatJ (x 1) (w 1)) =
      (R.comp L) (∫ u : EuclideanSpace ℝ (Fin 2), star (Ψ (u - x) w)) := by
    rw [← (R.comp L).integral_comp_comm hΨ_sub_int]
    rfl
  have h2 : ∫ u : EuclideanSpace ℝ (Fin 2), star (Ψ (u - x) w) =
      ∫ t : EuclideanSpace ℝ (Fin 2), star (Ψ t w) :=
    integral_sub_right_eq_self (fun t ↦ star (Ψ t w)) x
  have h3 : ∫ t : EuclideanSpace ℝ (Fin 2), star (Ψ t w) =
      star (∫ t : EuclideanSpace ℝ (Fin 2), Ψ t w) :=
    starQuatCLE.integral_comp_comm (fun t ↦ Ψ t w)
  rw [h1, h2, h3, hΨ_unit, star_one]
  dsimp only [ContinuousLinearMap.comp_apply, R, L]
  rw [leftMulQuatCLM_apply, rightMulQuatCLM_apply, mul_one]

/-- **Marginal integral over translation (`w`-independent `L¹` window)**: if `f ∈ L¹(ℝ², ℍ)` and
`ψ ∈ L¹(ℝ², ℍ)` with `∫ t, ψ t = 1`, then integrating `qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w`
over `u ∈ ℝ²` equals `twoSidedQLCT M₁ M₂ h₁ h₂ f w`. -/
theorem integral_qLCST_fst_of_integrable
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_int : Integrable f volume) (hψ_int : Integrable ψ volume)
    (hψ_unit : ∫ t : EuclideanSpace ℝ (Fin 2), ψ t = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ∫ u : EuclideanSpace ℝ (Fin 2), qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w =
      twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  have hmp := measurePreserving_sub_prod
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hψ_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ψ (p.1 - p.2))
      (volume.prod volume) :=
    ((hψ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).congr (Eventually.of_forall fun _ ↦ rfl)
  exact integral_qLCST_fst (Ψ := fun t _ ↦ ψ t) M₁ M₂ h₁ h₂
    (integrable_qLCST_prod_of_integrable (Ψ := fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ hf_int hψ_meas
      hψ_int)
    hψ_unit

/-! ### 3. Property 3: Finite and countable real linearity -/

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin 2) → ℍ}
    (hg : ∀ n ∈ s, Integrable (g n) volume) :
    Integrable (fun x ↦ ∑ n ∈ s, g n x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun n hn ↦ hg n (Finset.mem_insert_of_mem hn))

/-- **Finite real linear combinations**: `qLCST` distributes over finite real linear
combinations `∑ n ∈ s, α n • f n`. -/
theorem qLCST_sum {ι : Type*} (s : Finset ι)
    (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (α : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin 2) → ℍ)
    (u w : EuclideanSpace ℝ (Fin 2))
    (hInt : ∀ n ∈ s, Integrable (fun x ↦ f n x * star (Ψ (u - x) w)) volume) :
    qLCST Ψ M₁ M₂ h₁ h₂ (fun x ↦ ∑ n ∈ s, α n • f n x) u w =
      ∑ n ∈ s, α n • qLCST Ψ M₁ M₂ h₁ h₂ (f n) u w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, qLCST_def, mul_zero, zero_mul, integral_zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (fun x ↦ (α a • f a) x * star (Ψ (u - x) w)) volume := by
      refine ((hInt a (Finset.mem_insert_self a s)).smul (α a)).congr
        (Eventually.of_forall fun x ↦ ?_)
      simp
    have hs_int : Integrable (fun x ↦ (∑ n ∈ s, α n • f n x) * star (Ψ (u - x) w)) volume := by
      simp_rw [Finset.sum_mul, smul_mul_assoc]
      exact integrable_finset_sum' s fun n hn ↦
        ((hInt n (Finset.mem_insert_of_mem hn)).smul (α n))
    have hadd_fn : (fun x ↦ α a • f a x + ∑ n ∈ s, α n • f n x) =
        (α a • f a) + fun x ↦ ∑ n ∈ s, α n • f n x := rfl
    rw [hadd_fn, qLCST_add Ψ M₁ M₂ h₁ h₂ ha_int hs_int,
      ih fun n hn ↦ hInt n (Finset.mem_insert_of_mem hn), qLCST_smul]

/-- **Countable real series**: under dominated convergence, `qLCST` commutes with countable real
series `∑' n : ℕ, α n • f n`. -/
theorem qLCST_tsum (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (α : ℕ → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ)
    (u w : EuclideanSpace ℝ (Fin 2))
    (hInt : ∀ n : ℕ, Integrable (fun x ↦
      lctKernel M₁ h₁ quatI (x 0) (w 0) * (α n • f n x) * star (Ψ (u - x) w) *
        lctKernel M₂ h₂ quatJ (x 1) (w 1)) volume)
    (bound : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hbound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖lctKernel M₁ h₁ quatI (x 0) (w 0) * (α n • f n x) *
      star (Ψ (u - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1)‖ ≤ bound n x)
    (hbound_sum : ∀ᵐ x ∂volume, Summable fun n : ℕ ↦ bound n x)
    (hbound_int : Integrable (fun x ↦ ∑' n : ℕ, bound n x) volume)
    (hsum : ∀ᵐ x ∂volume, Summable fun n : ℕ ↦ α n • f n x) :
    qLCST Ψ M₁ M₂ h₁ h₂ (fun x ↦ ∑' n : ℕ, α n • f n x) u w =
      ∑' n : ℕ, α n • qLCST Ψ M₁ M₂ h₁ h₂ (f n) u w := by
  have hhas := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun n x ↦ lctKernel M₁ h₁ quatI (x 0) (w 0) * (α n • f n x) * star (Ψ (u - x) w) *
      lctKernel M₂ h₂ quatJ (x 1) (w 1))
    (f := fun x ↦ lctKernel M₁ h₁ quatI (x 0) (w 0) * (∑' n : ℕ, α n • f n x) *
      star (Ψ (u - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1))
    bound (fun n ↦ (hInt n).aestronglyMeasurable) hbound hbound_sum hbound_int ?_
  · rw [qLCST_def, ← hhas.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [← qLCST_smul Ψ M₁ M₂ h₁ h₂ (α n) (f n) u w, qLCST_def]
    rfl
  · filter_upwards [hsum] with x hx
    let L := leftMulQuatCLM (lctKernel M₁ h₁ quatI (x 0) (w 0))
    let R := rightMulQuatCLM (star (Ψ (u - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1))
    have hpt : (fun n : ℕ ↦ lctKernel M₁ h₁ quatI (x 0) (w 0) * (α n • f n x) *
        star (Ψ (u - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1)) =
        fun n ↦ R (L (α n • f n x)) := by
      funext n; simp [L, R, leftMulQuatCLM_apply, rightMulQuatCLM_apply, mul_assoc]
    rw [hpt]
    have hcomp := (R.comp L).hasSum hx.hasSum
    simpa only [ContinuousLinearMap.comp_apply, L, R, leftMulQuatCLM_apply,
      rightMulQuatCLM_apply, mul_assoc] using hcomp

/-- **Counterexample to quaternionic left linearity**: for
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix`, `α = quatJ ∈ ℍ`, and normalized Schwartz
Gaussians `f = ψ = gaussianSchwartz`, left multiplication by `α` does not commute with `qLCST`
because `lctKernel M₁ h₁ quatI` sits on the left of `f x`. -/
theorem qLCST_smul_quat_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (α : ℍ) (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (fun x ↦ α * f x) 0 0 ≠
        α * qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f 0 0 := by
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  have h1 : F 0 1 ≠ 0 := by simp [F]
  refine ⟨F, F, h1, h1, quatJ, f, ψ,
    gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
    gaussianSchwartz_ne_ae_zero,
    gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
    gaussianSchwartz_ne_ae_zero, integral_gaussianSchwartz, windowEnergy_gaussianSchwartz_pos, ?_⟩
  let cI : ℍ := lctKernel F h1 quatI 0 0
  let cJ : ℍ := lctKernel F h1 quatJ 0 0
  let I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-2 * Real.pi * ‖x‖ ^ 2)
  have hI₀_pos : 0 < I₀ := integral_exp_pos
    ((integrable_gaussian_real' (mul_pos two_pos Real.pi_pos)).congr
      (Eventually.of_forall fun x ↦ by dsimp only; congr 1; ring))
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  have hexp_sq (x : EuclideanSpace ℝ (Fin 2)) :
      Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖0 - x‖ ^ 2) =
        Real.exp (-2 * Real.pi * ‖x‖ ^ 2) := by
    rw [zero_sub, norm_neg, ← Real.exp_add]; congr 1; ring
  have hL : qLCST (fun t _ ↦ ψ t) F F h1 h1 (fun x ↦ quatJ * f x) 0 0 =
      I₀ • (cI * quatJ * cJ) := by
    rw [qLCST_def]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) * (quatJ * f x) *
          star (ψ (0 - x)) *
          lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Real.exp (-2 * Real.pi * ‖x‖ ^ 2) • (cI * quatJ * cJ) := by
      intro x
      have hkI : lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
        rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
      have hkJ : lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) = cJ := by
        rw [h01]; simp [cJ, F, lctKernel_fourierMatrix]
      rw [hkI, hkJ]
      dsimp only [f, ψ]
      rw [gaussianSchwartz_apply, gaussianSchwartz_apply, star_coe,
        ← mul_assoc cI quatJ, mul_assoc (cI * quatJ), ← coe_mul, hexp_sq x,
        mul_coe_eq_smul, smul_mul_assoc]
    simp_rw [hpt]
    rw [integral_smul_const]
  have hR : quatJ * qLCST (fun t _ ↦ ψ t) F F h1 h1 f 0 0 =
      I₀ • (quatJ * cI * cJ) := by
    rw [qLCST_def]
    have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
        lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) * f x *
          star (ψ (0 - x)) *
          lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Real.exp (-2 * Real.pi * ‖x‖ ^ 2) • (cI * cJ) := by
      intro x
      have hkI : lctKernel F h1 quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
        rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
      have hkJ : lctKernel F h1 quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) = cJ := by
        rw [h01]; simp [cJ, F, lctKernel_fourierMatrix]
      rw [hkI, hkJ]
      dsimp only [f, ψ]
      rw [gaussianSchwartz_apply, gaussianSchwartz_apply, star_coe, mul_assoc cI,
        ← coe_mul, hexp_sq x, mul_coe_eq_smul, smul_mul_assoc]
    simp_rw [hpt]
    rw [integral_smul_const, mul_smul_comm, mul_assoc]
  let a : ℝ := 1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)
  have ha_sq : a * a = 1 / (4 * Real.pi) := by
    dsimp only [a]
    rw [show (1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)) *
        (1 / Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2)) =
        (1 / (Real.sqrt (2 * Real.pi) ^ 2)) * (Real.sqrt 2 ^ 2 / 4) by ring,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have himL : (cI * quatJ * cJ).imK = -(1 / (4 * Real.pi)) := by
    rw [show cI = a • (1 - quatI) from lctKernel_fourierMatrix_zero_I,
      show cJ = a • (1 - quatJ) from lctKernel_fourierMatrix_zero_J,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, ha_sq, imK_smul,
      show (1 - quatI) * quatJ * (1 - quatJ) = ⟨1, -1, 1, -1⟩ by ext <;> simp]
    simp
  have himR : (quatJ * cI * cJ).imK = 1 / (4 * Real.pi) := by
    rw [show cI = a • (1 - quatI) from lctKernel_fourierMatrix_zero_I,
      show cJ = a • (1 - quatJ) from lctKernel_fourierMatrix_zero_J,
      mul_smul_comm a quatJ, smul_mul_assoc, mul_smul_comm a, smul_smul, ha_sq,
      imK_smul, show quatJ * (1 - quatI) * (1 - quatJ) = ⟨1, 1, 1, 1⟩ by ext <;> simp]
    simp
  rw [hL, hR]
  intro hcontra
  have him := congrArg QuaternionAlgebra.imK hcontra
  simp only [imK_smul, himL, himR, smul_eq_mul] at him
  have hpi : 0 < 1 / (4 * Real.pi) := by positivity
  nlinarith

/-! ### 4. Property 4: Parity covariance -/

/-- **Parity covariance**: reflecting both signal and window (`(Pf)(x) = f (-x)` and
`(PΨ)(t, w) = Ψ (-t, -w)`) evaluates `qLCST` at `(-u, -w)`. -/
theorem qLCST_parity (Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST (fun t w' ↦ Ψ (-t) (-w')) M₁ M₂ h₁ h₂ (fun x ↦ f (-x)) u w =
      qLCST Ψ M₁ M₂ h₁ h₂ f (-u) (-w) := by
  rw [qLCST_def, qLCST_def]
  have hsub : ∀ x : EuclideanSpace ℝ (Fin 2), -(u - x) = -u - (-x) := fun x ↦ by abel
  simp_rw [hsub, ← lctKernel_neg_neg M₁ h₁ quatI _ (w 0),
    ← lctKernel_neg_neg M₂ h₂ quatJ _ (w 1)]
  exact integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin 2) ↦
    lctKernel M₁ h₁ quatI (y 0) ((-w) 0) * f y * star (Ψ (-u - y) (-w)) *
      lctKernel M₂ h₂ quatJ (y 1) ((-w) 1)) volume

/-- **Parity covariance (`w`-independent window)**: for a `w`-independent window `Ψ(t, w) = ψ t`,
reflecting `(Pf)(x) = f (-x)` and `(Pψ)(t) = ψ (-t)` evaluates `qLCST` at `(-u, -w)`. -/
theorem qLCST_parity_indep (ψ : EuclideanSpace ℝ (Fin 2) → ℍ)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST (fun t _ ↦ ψ (-t)) M₁ M₂ h₁ h₂ (fun x ↦ f (-x)) u w =
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f (-u) (-w) :=
  qLCST_parity (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w

end Papers.arxiv_2110_02170
