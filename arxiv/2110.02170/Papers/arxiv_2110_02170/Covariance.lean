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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Spatial Shift and Modulation Covariance for the Quaternion Linear Canonical S-Transform

This module formalizes Properties 5 and 6 in Section 3.2 of Bhat and Dar,
*Uncertainty Principles for Quaternion Linear Canonical S-Transform* (`arXiv:2110.02170v1`),
establishing spatial-translation and frequency-modulation covariance formulas for `qLCST` under
commuting quaternion windows and real-valued windows, together with four normalized Schwartz
counterexamples exhibiting the noncommutative quaternionic and kernel-argument obstructions:

* **Property 5 (Spatial shift covariance, eqs. 3.13–3.14)**:
  `shiftModSignal`, `shiftModSignal_apply`, `qLCST_translate_of_commute`, `qLCST_translate`,
  `qLCST_translate_left_only_ne_example` (refuting left-only chirp modulation even for a real
  normalized Gaussian window), and `qLCST_translate_quat_window_ne_example` (refuting unrestricted
  quaternion-valued windows).
* **Property 6 (Modulation covariance, eq. 3.15)**:
  `quatModulate`, `quatModulate_apply`, `qLCST_modulate_of_commute`,
  `qLCST_modulate_indep_of_commute`, `qLCST_modulate`,
  `qLCST_modulate_swapped_kernel_ne_example` (refuting transposed kernel arguments `(w - s B, x)`
  when `A ≠ D`), and `qLCST_modulate_quat_window_ne_example` (refuting unrestricted
  quaternion-valued windows).

## Main declarations

* `Papers.arxiv_2110_02170.shiftModSignal`,
  `Papers.arxiv_2110_02170.shiftModSignal_apply`,
  `Papers.arxiv_2110_02170.qLCST_translate_of_commute`,
  `Papers.arxiv_2110_02170.qLCST_translate`,
  `Papers.arxiv_2110_02170.qLCST_translate_left_only_ne_example`,
  `Papers.arxiv_2110_02170.qLCST_translate_quat_window_ne_example`.
* `Papers.arxiv_2110_02170.quatModulate`,
  `Papers.arxiv_2110_02170.quatModulate_apply`,
  `Papers.arxiv_2110_02170.qLCST_modulate_of_commute`,
  `Papers.arxiv_2110_02170.qLCST_modulate_indep_of_commute`,
  `Papers.arxiv_2110_02170.qLCST_modulate`,
  `Papers.arxiv_2110_02170.qLCST_modulate_swapped_kernel_ne_example`,
  `Papers.arxiv_2110_02170.qLCST_modulate_quat_window_ne_example`.

## Source correspondence

Corresponds to `main.tex`, Section 3.2 (Properties 5–6):
* Property 5, eqs. (3.13)–(3.14): `shiftModSignal`, `shiftModSignal_apply`,
  `qLCST_translate_of_commute`, `qLCST_translate`, `qLCST_translate_left_only_ne_example`,
  `qLCST_translate_quat_window_ne_example`.
* Property 6, eq. (3.15): `quatModulate`, `quatModulate_apply`, `qLCST_modulate_of_commute`,
  `qLCST_modulate_indep_of_commute`, `qLCST_modulate`,
  `qLCST_modulate_swapped_kernel_ne_example`, `qLCST_modulate_quat_window_ne_example`.

## Formalization Notes

* Property 5 (eq. 3.13): `main.tex` combines both shift-induced phase factors on the left of
  `f(\mathbf{t})` as `e^{\mu_1 A_1 t_1 \alpha_1 / B_1 + \mu_2 A_2 t_2 \alpha_2 / B_2}` and omits
  the commutation assumption between `\overline{\Psi((\mathbf{u}-\alpha)-\mathbf{t}, \mathbf{w})}`
  and `e^{\mu_2 A_2 t_2 \alpha_2 / B_2}`. In the noncommutative quaternion algebra, the second
  factor comes from `K_{M_2}^{\mu_2}` on the right (`shiftModSignal`) and requires commuting
  the window factor across `e^{\mu_2 A_2 t_2 \alpha_2 / B_2}` (`qLCST_translate_of_commute`,
  `qLCST_translate`); both left-only modulation and arbitrary noncommuting quaternion windows fail
  on normalized Schwartz witnesses (`qLCST_translate_left_only_ne_example`,
  `qLCST_translate_quat_window_ne_example`).
* Property 6 (eq. 3.15): `main.tex` transposes the kernel arguments to
  `K_{M_r}^{\mu_r}(w_r - s_r B_r, x_r)` in the final step and moves `e^{\mu_2 s_2 x_2}` past
  `\overline{\Psi(\mathbf{u}-\mathbf{x},\mathbf{w})}` without commutation assumptions. For
  commuting or real-valued windows, the exact kernel evaluation is
  `K_{M_r}^{\mu_r}(x_r, w_r - s_r B_r)` (`qLCST_modulate_of_commute`, `qLCST_modulate`); both
  the transposed kernel arguments and arbitrary noncommuting quaternion windows fail on normalized
  Schwartz witnesses (`qLCST_modulate_swapped_kernel_ne_example`,
  `qLCST_modulate_quat_window_ne_example`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02170

open Quaternion MeasureTheory Filter
open scoped Quaternion Topology SchwartzMap

private lemma exp_smul_add' (α β : ℝ) (u : ℍ) :
    NormedSpace.exp ((α + β) • u) = NormedSpace.exp (α • u) * NormedSpace.exp (β • u) := by
  have hcomm : Commute (α • u) (β • u) := ((Commute.refl u).smul_left α).smul_right β
  have hrad := (NormedSpace.expSeries_radius_eq_top ℝ ℍ).symm
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    (hrad ▸ edist_lt_top _ _) (hrad ▸ edist_lt_top _ _)

private def leftMulExpCLE (α : ℝ) (u : ℍ) : ℍ ≃L[ℝ] ℍ where
  toFun q := NormedSpace.exp (α • u) * q
  invFun q := NormedSpace.exp ((-α) • u) * q
  map_add' p q := mul_add _ p q
  map_smul' r q := by simp only [RingHom.id_apply, mul_smul_comm]
  left_inv q := by
    dsimp only; rw [← mul_assoc, ← exp_smul_add', neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul]
  right_inv q := by
    dsimp only; rw [← mul_assoc, ← exp_smul_add', add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma leftMulExpCLE_apply (α : ℝ) (u q : ℍ) :
    leftMulExpCLE α u q = NormedSpace.exp (α • u) * q := rfl

private def rightMulExpCLE (α : ℝ) (u : ℍ) : ℍ ≃L[ℝ] ℍ where
  toFun q := q * NormedSpace.exp (α • u)
  invFun q := q * NormedSpace.exp ((-α) • u)
  map_add' p q := add_mul p q _
  map_smul' r q := by simp only [RingHom.id_apply, smul_mul_assoc]
  left_inv q := by
    dsimp only; rw [mul_assoc, ← exp_smul_add', add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  right_inv q := by
    dsimp only; rw [mul_assoc, ← exp_smul_add', neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

private lemma rightMulExpCLE_apply (α : ℝ) (u q : ℍ) :
    rightMulExpCLE α u q = q * NormedSpace.exp (α • u) := rfl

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

private lemma abs_quat_coord_le (q : ℍ) :
    |q.re| ≤ ‖q‖ ∧ |q.imI| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := by
  have h (a : ℝ) (ha : a ^ 2 ≤ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) : |a| ≤ ‖q‖ := by
    rw [← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self, normSq_def']
    exact Real.sqrt_le_sqrt ha
  exact ⟨h _ (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]),
    h _ (by nlinarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK]),
    h _ (by nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ])⟩

private def reQuatCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := QuaternionAlgebra.re
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun q ↦ by rw [one_mul, Real.norm_eq_abs]; exact (abs_quat_coord_le q).1

private lemma reQuatCLM_apply (q : ℍ) : reQuatCLM q = q.re := rfl

private def imKQuatCLM : ℍ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := QuaternionAlgebra.imK
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun q ↦ by rw [one_mul, Real.norm_eq_abs]; exact (abs_quat_coord_le q).2.2

private lemma imKQuatCLM_apply (q : ℍ) : imKQuatCLM q = q.imK := rfl

private def coeRealQuatCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by simp [Algebra.linearMap_apply]

private lemma coeRealQuatCLM_apply (r : ℝ) : coeRealQuatCLM r = (r : ℍ) := rfl

private def starQuatCLM : ℍ →L[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' r q := Quaternion.star_smul r q
  cont := continuous_star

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

private def oddQuatWindowSchwartz : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  have htg : (fun t : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℍ) + t 1 • quatI).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℍ)).add
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasTemperateGrowth.smul
        (Function.HasTemperateGrowth.const quatI))
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) htg gaussianSchwartz

private lemma oddQuatWindowSchwartz_apply (t : EuclideanSpace ℝ (Fin 2)) :
    oddQuatWindowSchwartz t = (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ) +
      (t 1 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI := by
  change gaussianSchwartz t * ((1 : ℍ) + t 1 • quatI) = _
  rw [gaussianSchwartz_apply, mul_add, mul_one, mul_smul_comm, coe_mul_eq_smul, smul_smul,
    mul_comm]

private lemma integral_oddQuatWindowSchwartz :
    (∫ t : EuclideanSpace ℝ (Fin 2), (oddQuatWindowSchwartz t : ℍ)) = 1 := by
  have hsub : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
      (t 1 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI) volume :=
    (oddQuatWindowSchwartz.integrable.sub gaussianSchwartz.integrable).congr
      (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.sub_apply]
        rw [oddQuatWindowSchwartz_apply, gaussianSchwartz_apply, add_sub_cancel_left])
  rw [show (oddQuatWindowSchwartz : EuclideanSpace ℝ (Fin 2) → ℍ) =
      fun t ↦ gaussianSchwartz t + (t 1 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI from
      funext fun t ↦ by rw [oddQuatWindowSchwartz_apply, gaussianSchwartz_apply],
    integral_add gaussianSchwartz.integrable hsub, integral_gaussianSchwartz,
    odd_coord_gaussian_integral_zero 1 quatI, add_zero]

private lemma oddQuatWindowSchwartz_ne_ae_zero :
    ¬ ((oddQuatWindowSchwartz : EuclideanSpace ℝ (Fin 2) → ℍ) =ᵐ[volume] 0) := fun h0 ↦
  zero_ne_one ((integral_eq_zero_of_ae h0).symm.trans integral_oddQuatWindowSchwartz)

private lemma windowEnergy_oddQuatWindowSchwartz_pos :
    0 < windowEnergy (oddQuatWindowSchwartz : EuclideanSpace ℝ (Fin 2) → ℍ) :=
  windowEnergy_pos (oddQuatWindowSchwartz.memLp 2) oddQuatWindowSchwartz_ne_ae_zero

private lemma star_oddQuatWindowSchwartz_neg (t : EuclideanSpace ℝ (Fin 2)) :
    star (oddQuatWindowSchwartz (-t)) = (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ) +
      (t 1 * Real.exp (-Real.pi * ‖t‖ ^ 2)) • quatI := by
  rw [oddQuatWindowSchwartz_apply, norm_neg, PiLp.neg_apply, star_add, star_coe,
    Quaternion.star_smul, star_quatI]
  simp only [neg_mul, smul_neg, neg_smul, neg_neg]

private lemma hasTemperateGrowth_exp_smul_quat {θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hθ : θ.HasTemperateGrowth) {u : ℍ}
    (hexp : ∀ θ₀ : ℝ, NormedSpace.exp (θ₀ • u) = ↑(Real.cos θ₀) + Real.sin θ₀ • u) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp (θ x • u)).HasTemperateGrowth := by
  have hcos : (fun x ↦ Real.cos (θ x) • (1 : ℍ)).HasTemperateGrowth :=
    (Real.hasTemperateGrowth_cos.comp hθ).smul (Function.HasTemperateGrowth.const (1 : ℍ))
  have hsin : (fun x ↦ Real.sin (θ x) • u).HasTemperateGrowth :=
    (Real.hasTemperateGrowth_sin.comp hθ).smul (Function.HasTemperateGrowth.const u)
  have heq : (fun x ↦ NormedSpace.exp (θ x • u)) =
      (fun x ↦ Real.cos (θ x) • (1 : ℍ)) + fun x ↦ Real.sin (θ x) • u := by
    funext x; dsimp only [Pi.add_apply]; rw [hexp]; ext <;> simp
  rw [heq]; exact hcos.add hsin

private lemma hasTemperateGrowth_quad_lin (a b c : ℝ) (i : Fin 2) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x i ^ 2 - x i * b + c).HasTemperateGrowth :=
  (((Function.HasTemperateGrowth.const a).mul
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasTemperateGrowth.pow 2)).sub
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasTemperateGrowth.mul
      (Function.HasTemperateGrowth.const b))).add
    (Function.HasTemperateGrowth.const c)

private lemma hasTemperateGrowth_lctKernel_left (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0)
    {u : ℍ} (hexp : ∀ θ₀ : ℝ, NormedSpace.exp (θ₀ • u) = ↑(Real.cos θ₀) + Real.sin θ₀ • u)
    (w₀ : ℝ) (i : Fin 2) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ lctKernel M hB u (x i) w₀).HasTemperateGrowth := by
  have hθ := hasTemperateGrowth_quad_lin (M 0 0 / (2 * M 0 1)) (w₀ / M 0 1)
    (M 1 1 / (2 * M 0 1) * w₀ ^ 2 - Real.pi / 4) i
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ lctKernel M hB u (x i) w₀) =
      fun x ↦ (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) •
        NormedSpace.exp ((M 0 0 / (2 * M 0 1) * x i ^ 2 - x i * (w₀ / M 0 1) +
          (M 1 1 / (2 * M 0 1) * w₀ ^ 2 - Real.pi / 4)) • u) := by
    funext x; rw [lctKernel_def]; congr 3; ring
  rw [heq]
  exact (Function.HasTemperateGrowth.const
    (1 / Real.sqrt (2 * Real.pi * |M 0 1|))).smul (hasTemperateGrowth_exp_smul_quat hθ hexp)

private lemma hasTemperateGrowth_lctKernel_right (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0)
    {u : ℍ} (hexp : ∀ θ₀ : ℝ, NormedSpace.exp (θ₀ • u) = ↑(Real.cos θ₀) + Real.sin θ₀ • u)
    (x₀ : ℝ) (i : Fin 2) :
    (fun w : EuclideanSpace ℝ (Fin 2) ↦ lctKernel M hB u x₀ (w i)).HasTemperateGrowth := by
  have hθ := hasTemperateGrowth_quad_lin (M 1 1 / (2 * M 0 1)) (x₀ / M 0 1)
    (M 0 0 / (2 * M 0 1) * x₀ ^ 2 - Real.pi / 4) i
  have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ lctKernel M hB u x₀ (w i)) =
      fun w ↦ (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) •
        NormedSpace.exp ((M 1 1 / (2 * M 0 1) * w i ^ 2 - w i * (x₀ / M 0 1) +
          (M 0 0 / (2 * M 0 1) * x₀ ^ 2 - Real.pi / 4)) • u) := by
    funext w; rw [lctKernel_def]; congr 3; ring
  rw [heq]
  exact (Function.HasTemperateGrowth.const
    (1 / Real.sqrt (2 * Real.pi * |M 0 1|))).smul (hasTemperateGrowth_exp_smul_quat hθ hexp)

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

private lemma quatI_mul_exp_quatJ_sub_exp_quatJ_mul_quatI (y : ℝ) :
    quatI * NormedSpace.exp (y • quatJ) - NormedSpace.exp (y • quatJ) * quatI =
      (2 * Real.sin y) • quatK := by
  rw [exp_smul_quatJ]
  (ext <;> simp); ring

private lemma continuous_exp_smul_quatJ_snd :
    Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp (t 1 • quatJ) :=
  (continuous_iff_continuousAt.mpr fun q ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) q).continuousAt).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).smul continuous_const)

/-! ### 5. Property 5: Spatial shift covariance -/

/-- Two-sided chirp-modulated signal `exp((A₁ t₁ α₁ / B₁) i) f(t) exp((A₂ t₂ α₂ / B₂) j)`
appearing in the spatial-translation covariance identity for `qLCST`. -/
def shiftModSignal (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (α : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  NormedSpace.exp ((M₁ 0 0 * t 0 * α 0 / M₁ 0 1) • quatI) * f t *
    NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ)

/-- Pointwise evaluation of `shiftModSignal`. -/
@[simp] theorem shiftModSignal_apply (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (α : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    shiftModSignal M₁ M₂ h₁ h₂ α f t =
      NormedSpace.exp ((M₁ 0 0 * t 0 * α 0 / M₁ 0 1) • quatI) * f t *
        NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ) := (rfl)

private lemma lctKernel_add_left (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (u : ℍ) (t α w : ℝ) :
    lctKernel M hB u (t + α) w =
      NormedSpace.exp (((M 0 0 * α ^ 2 - 2 * α * w) / (2 * M 0 1)) • u) *
        (NormedSpace.exp ((M 0 0 * t * α / M 0 1) • u) * lctKernel M hB u t w) := by
  rw [lctKernel_def, lctKernel_def, mul_smul_comm, mul_smul_comm, ← mul_assoc,
    ← exp_smul_add', ← exp_smul_add']
  congr 4
  field_simp [hB]
  ring

private lemma lctKernel_add_left_right (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (u : ℍ) (t α w : ℝ) :
    lctKernel M hB u (t + α) w =
      (lctKernel M hB u t w * NormedSpace.exp ((M 0 0 * t * α / M 0 1) • u)) *
        NormedSpace.exp (((M 0 0 * α ^ 2 - 2 * α * w) / (2 * M 0 1)) • u) := by
  rw [lctKernel_def, lctKernel_def, smul_mul_assoc, smul_mul_assoc, mul_assoc,
    ← exp_smul_add', ← exp_smul_add']
  congr 4
  field_simp [hB]
  ring

private lemma quat_shift_reassoc (e1 eq1 k1 ft wΨ eq2 k2 e2 : ℍ)
    (hc1 : eq1 * k1 = k1 * eq1) (hc2 : k2 * eq2 = eq2 * k2) (hcw : wΨ * eq2 = eq2 * wΨ) :
    e1 * (eq1 * k1) * ft * wΨ * (k2 * eq2 * e2) =
      e1 * (k1 * (eq1 * ft * eq2) * wΨ * k2) * e2 := by
  rw [hc1, hc2]
  calc e1 * (k1 * eq1) * ft * wΨ * (eq2 * k2 * e2)
      = e1 * (k1 * (eq1 * ft * (wΨ * eq2)) * k2) * e2 := by simp only [mul_assoc]
    _ = e1 * (k1 * (eq1 * ft * eq2) * wΨ * k2) * e2 := by rw [hcw]; simp only [mul_assoc]

/-- **Spatial shift covariance (commuting quaternion window)**: whenever `star (Ψ ((u - α) - t)
w)` commutes pointwise with `NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ)`,
translating `f` by `α` shifts `u` to `u - α`, replaces `f` by `shiftModSignal M₁ M₂ h₁ h₂ α f`,
and multiplies on the left and right by quadratic-linear chirps. -/
theorem qLCST_translate_of_commute
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (α u w : EuclideanSpace ℝ (Fin 2))
    (hcomm : ∀ t, Commute (star (Ψ ((u - α) - t) w))
      (NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ))) :
    qLCST Ψ M₁ M₂ h₁ h₂ (fun x ↦ f (x - α)) u w =
      NormedSpace.exp (((M₁ 0 0 * α 0 ^ 2 - 2 * α 0 * w 0) / (2 * M₁ 0 1)) • quatI) *
        qLCST Ψ M₁ M₂ h₁ h₂ (shiftModSignal M₁ M₂ h₁ h₂ α f) (u - α) w *
        NormedSpace.exp (((M₂ 0 0 * α 1 ^ 2 - 2 * α 1 * w 1) / (2 * M₂ 0 1)) • quatJ) := by
  rw [qLCST_def, ← integral_add_right_eq_self _ α, qLCST_def]
  let p1 : ℝ := (M₁ 0 0 * α 0 ^ 2 - 2 * α 0 * w 0) / (2 * M₁ 0 1)
  let p2 : ℝ := (M₂ 0 0 * α 1 ^ 2 - 2 * α 1 * w 1) / (2 * M₂ 0 1)
  let L := leftMulExpCLE p1 quatI
  let R := rightMulExpCLE p2 quatJ
  have hLR_eq : NormedSpace.exp (p1 • quatI) *
      (∫ x, lctKernel M₁ h₁ quatI (x 0) (w 0) * shiftModSignal M₁ M₂ h₁ h₂ α f x *
        star (Ψ ((u - α) - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1)) *
      NormedSpace.exp (p2 • quatJ) =
      (L.trans R) (∫ x, lctKernel M₁ h₁ quatI (x 0) (w 0) *
        shiftModSignal M₁ M₂ h₁ h₂ α f x *
        star (Ψ ((u - α) - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1)) := rfl
  rw [hLR_eq, ← (L.trans R).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [ContinuousLinearEquiv.trans_apply, rightMulExpCLE_apply, leftMulExpCLE_apply,
    shiftModSignal_apply, PiLp.add_apply, PiLp.add_apply,
    add_sub_cancel_right, show u - (t + α) = (u - α) - t by abel,
    lctKernel_add_left M₁ h₁ quatI (t 0) (α 0) (w 0),
    lctKernel_add_left_right M₂ h₂ quatJ (t 1) (α 1) (w 1)]
  have hcommI : NormedSpace.exp ((M₁ 0 0 * t 0 * α 0 / M₁ 0 1) • quatI) *
      lctKernel M₁ h₁ quatI (t 0) (w 0) =
      lctKernel M₁ h₁ quatI (t 0) (w 0) *
        NormedSpace.exp ((M₁ 0 0 * t 0 * α 0 / M₁ 0 1) • quatI) := by
    rw [lctKernel_def, mul_smul_comm, smul_mul_assoc, ← exp_smul_quatI_add, ← exp_smul_quatI_add,
      add_comm]
  have hcommJ : lctKernel M₂ h₂ quatJ (t 1) (w 1) *
      NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ) =
      NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ) *
        lctKernel M₂ h₂ quatJ (t 1) (w 1) := by
    rw [lctKernel_def, smul_mul_assoc, mul_smul_comm, ← exp_smul_quatJ_add, ← exp_smul_quatJ_add,
      add_comm]
  exact quat_shift_reassoc
    (NormedSpace.exp (((M₁ 0 0 * α 0 ^ 2 - 2 * α 0 * w 0) / (2 * M₁ 0 1)) • quatI))
    (NormedSpace.exp ((M₁ 0 0 * t 0 * α 0 / M₁ 0 1) • quatI))
    (lctKernel M₁ h₁ quatI (t 0) (w 0)) (f t) (star (Ψ ((u - α) - t) w))
    (NormedSpace.exp ((M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ))
    (lctKernel M₂ h₂ quatJ (t 1) (w 1))
    (NormedSpace.exp (((M₂ 0 0 * α 1 ^ 2 - 2 * α 1 * w 1) / (2 * M₂ 0 1)) • quatJ))
    hcommI hcommJ (hcomm t).eq

/-- **Spatial shift covariance (real-valued window)**: for a real-valued window
`Ψ t w = (ψ t w : ℍ)`, translating `f` by `α` shifts `u` to `u - α`, replaces `f` by
`shiftModSignal M₁ M₂ h₁ h₂ α f`, and multiplies on the left and right by quadratic-linear chirps.
-/
theorem qLCST_translate {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (α u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST (fun t w' ↦ (ψ t w' : ℍ)) M₁ M₂ h₁ h₂ (fun x ↦ f (x - α)) u w =
      NormedSpace.exp (((M₁ 0 0 * α 0 ^ 2 - 2 * α 0 * w 0) / (2 * M₁ 0 1)) • quatI) *
        qLCST (fun t w' ↦ (ψ t w' : ℍ)) M₁ M₂ h₁ h₂
          (shiftModSignal M₁ M₂ h₁ h₂ α f) (u - α) w *
        NormedSpace.exp (((M₂ 0 0 * α 1 ^ 2 - 2 * α 1 * w 1) / (2 * M₂ 0 1)) • quatJ) :=
  qLCST_translate_of_commute h₁ h₂ f α u w fun t ↦ by
    rw [star_coe]
    exact Algebra.commutes (ψ ((u - α) - t) w) _

private lemma star_lctKernel_mul_lctKernel {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) (x w : ℝ) :
    star (lctKernel M hB u x w) * lctKernel M hB u x w =
      ((1 / (2 * Real.pi * |M 0 1|) : ℝ) : ℍ) := by
  have ha : 0 ≤ 2 * Real.pi * |M 0 1| := by positivity
  have hsq : 1 / Real.sqrt (2 * Real.pi * |M 0 1|) *
      (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) = 1 / (2 * Real.pi * |M 0 1|) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt ha]
  rw [star_lctKernel hre hnorm M hB, lctKernel_def, lctKernel_def, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_neg, ← neg_smul, ← exp_smul_add', neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, hsq]
  exact (coe_mul_eq_smul _ 1).symm.trans (mul_one _)

private lemma lctKernel_mul_star_lctKernel {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : M 0 1 ≠ 0) {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) (x w : ℝ) :
    lctKernel M hB u x w * star (lctKernel M hB u x w) =
      ((1 / (2 * Real.pi * |M 0 1|) : ℝ) : ℍ) := by
  have ha : 0 ≤ 2 * Real.pi * |M 0 1| := by positivity
  have hsq : 1 / Real.sqrt (2 * Real.pi * |M 0 1|) *
      (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) = 1 / (2 * Real.pi * |M 0 1|) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt ha]
  rw [star_lctKernel hre hnorm M hB, lctKernel_def, lctKernel_def, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_neg, ← neg_smul, ← exp_smul_add', add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, hsq]
  exact (coe_mul_eq_smul _ 1).symm.trans (mul_one _)

private lemma commute_star_lctKernel_quatJ_exp (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (x w α : ℝ) :
    star (lctKernel M hB quatJ x w) * NormedSpace.exp (α • quatJ) =
      NormedSpace.exp (α • quatJ) * star (lctKernel M hB quatJ x w) := by
  rw [star_lctKernel re_quatJ norm_quatJ M hB, lctKernel_def, smul_mul_assoc, mul_smul_comm,
    smul_neg, ← neg_smul, ← exp_smul_add', ← exp_smul_add', add_comm]

private lemma exp_quatJ_mul_quatK_mul_exp_quatJ (θ : ℝ) :
    NormedSpace.exp (θ • quatJ) * quatK * NormedSpace.exp (θ • quatJ) = quatK := by
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [exp_smul_quatJ]
  ext <;> simp <;> nlinarith

private lemma lctKernel_quatJ_mul_quatK_mul_lctKernel (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (x w : ℝ) :
    lctKernel M hB quatJ x w * quatK * lctKernel M hB quatJ x w =
      (1 / (2 * Real.pi * |M 0 1|)) • quatK := by
  have ha : 0 ≤ 2 * Real.pi * |M 0 1| := by positivity
  have hsq : 1 / Real.sqrt (2 * Real.pi * |M 0 1|) *
      (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) = 1 / (2 * Real.pi * |M 0 1|) := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt ha]
  rw [lctKernel_def, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hsq,
    exp_quatJ_mul_quatK_mul_exp_quatJ]

private lemma lctKernel_fourierMatrix_quatJ_neg_one (y : ℝ) :
    lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatJ y (-1) =
      NormedSpace.exp (y • quatJ) *
        lctKernel Matrix.SpecialLinearGroup.fourierMatrix (by simp) quatJ 0 0 := by
  rw [lctKernel_fourierMatrix, lctKernel_fourierMatrix, mul_smul_comm, ← exp_smul_add']
  congr 3; ring

private def exFresnelMat : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (1 : ℝ)

private lemma exFresnelMat_00 : exFresnelMat 0 0 = 1 := by
  simp [exFresnelMat, Matrix.SpecialLinearGroup.transvection_coe]

private lemma exFresnelMat_01 : exFresnelMat 0 1 = 1 := by
  simp [exFresnelMat, Matrix.SpecialLinearGroup.transvection_coe]

private lemma exFresnelMat_01_ne : exFresnelMat 0 1 ≠ 0 := by
  rw [exFresnelMat_01]; exact one_ne_zero

private def exFresnelKer (y : ℝ) : ℍ :=
  lctKernel exFresnelMat exFresnelMat_01_ne quatJ y 0

private lemma continuous_exFresnelKer : Continuous exFresnelKer :=
  continuous_lctKernel_left exFresnelMat exFresnelMat_01_ne quatJ 0

private lemma norm_exFresnelKer (y : ℝ) : ‖exFresnelKer y‖ = 1 / Real.sqrt (2 * Real.pi) := by
  dsimp only [exFresnelKer]
  rw [norm_lctKernel re_quatJ norm_quatJ exFresnelMat_01_ne, exFresnelMat_01, abs_one, mul_one]

private lemma star_exFresnelKer_mul (y : ℝ) :
    star (exFresnelKer y) * exFresnelKer y = ((1 / (2 * Real.pi) : ℝ) : ℍ) := by
  dsimp only [exFresnelKer]
  rw [star_lctKernel_mul_lctKernel exFresnelMat_01_ne re_quatJ norm_quatJ, exFresnelMat_01,
    abs_one, mul_one]

/-- **Counterexample to left-only modulation under spatial shift**: even for the real normalized
Schwartz Gaussian window `ψ = gaussianSchwartz` (`∫ ψ = 1`, `0 < windowEnergy ψ`) and a smooth
Schwartz signal `f`, the left-only chirp modulation formula fails because the second chirp phase
sits on the right of `f t` and does not commute with quaternion-valued signals. -/
theorem qLCST_translate_left_only_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ) (α u w : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      (∀ t, ψ t = ((ψ t).re : ℍ)) ∧
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (fun x ↦ f (x - α)) u w ≠
        NormedSpace.exp (((M₁ 0 0 * α 0 ^ 2 - 2 * α 0 * w 0) / (2 * M₁ 0 1)) • quatI) *
          qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂
            (fun t ↦ NormedSpace.exp ((M₁ 0 0 * t 0 * α 0 / M₁ 0 1) • quatI +
              (M₂ 0 0 * t 1 * α 1 / M₂ 0 1) • quatJ) * f t) (u - α) w *
          NormedSpace.exp (((M₂ 0 0 * α 1 ^ 2 - 2 * α 1 * w 1) / (2 * M₂ 0 1)) • quatJ) := by
  let k₂ : ℝ → ℍ := exFresnelKer
  have hk_tg : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (t 1) • (quatI * star (k₂ (t 1)))).HasTemperateGrowth := by
    have hsin :=
      Real.hasTemperateGrowth_sin.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasTemperateGrowth
    have hker := starQuatCLM.hasTemperateGrowth.comp
      (hasTemperateGrowth_lctKernel_left exFresnelMat exFresnelMat_01_ne exp_smul_quatJ 0 1)
    exact hsin.smul ((Function.HasTemperateGrowth.const quatI).mul hker)
  let fS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) hk_tg gaussianSchwartz
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑fS
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  let M₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ := F
  let M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ := exFresnelMat
  let α : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hα0 : α 0 = 0 := by simp [α]
  have hα1 : α 1 = 1 := by simp [α]
  have hM1 : M₁ 0 1 ≠ 0 := by simp [M₁, F]
  have hM2 : M₂ 0 1 ≠ 0 := exFresnelMat_01_ne
  have hf_apply (t : EuclideanSpace ℝ (Fin 2)) :
      f t = (Real.exp (-Real.pi * ‖t‖ ^ 2) * Real.sin (t 1)) • (quatI * star (k₂ (t 1))) := by
    change gaussianSchwartz t * (Real.sin (t 1) • (quatI * star (k₂ (t 1)))) = _
    rw [gaussianSchwartz_apply, coe_mul_eq_smul, smul_smul]
  let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (Real.pi / 2)
  have hp0 : p₀ 1 = Real.pi / 2 := by simp [p₀]
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hpt : f p₀ = 0 :=
      congrFun ((fS.continuous.ae_eq_iff_eq volume continuous_const).mp h0) p₀
    have hn : ‖f p₀‖ = 0 := by rw [hpt, norm_zero]
    rw [hf_apply, hp0, norm_smul, Real.sin_pi_div_two, mul_one, norm_mul, norm_quatI,
      Quaternion.norm_star, one_mul, norm_exFresnelKer,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hn
    have hpos : 0 < Real.exp (-Real.pi * ‖p₀‖ ^ 2) * (1 / Real.sqrt (2 * Real.pi)) := by
      positivity
    linarith
  have hψ_real : ∀ t, ψ t = ((ψ t).re : ℍ) := fun t ↦ by
    dsimp only [ψ]; rw [gaussianSchwartz_apply, re_coe]
  refine ⟨M₁, M₂, hM1, hM2, f, ψ, α, 0, 0, fS.continuous, fS.integrable, fS.memLp 2, hf_ne,
    gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
    gaussianSchwartz_ne_ae_zero, integral_gaussianSchwartz, windowEnergy_gaussianSchwartz_pos,
    hψ_real, ?_⟩
  intro hcontra
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  have htr := qLCST_translate (ψ := fun t _ ↦ Real.exp (-Real.pi * ‖t‖ ^ 2)) hM1 hM2 f α 0 0
  have hψ_eq : (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦
      (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ)) = fun t _ ↦ ψ t := by
    funext t _; dsimp only [ψ]; rw [gaussianSchwartz_apply]
  rw [hψ_eq] at htr
  rw [htr] at hcontra
  simp only [M₁, M₂, F, hα0, hα1, h00, h01,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, exFresnelMat_00, exFresnelMat_01,
    mul_zero, zero_mul, sub_zero, zero_div, div_one, zero_smul, zero_add,
    NormedSpace.exp_zero, one_mul, one_pow, mul_one] at hcontra
  let R := rightMulExpCLE (1 / 2) quatJ
  have hR_eq := congrArg R.symm hcontra
  change R.symm (R _) = R.symm (R _) at hR_eq
  rw [R.symm_apply_apply, R.symm_apply_apply] at hR_eq
  let cI : ℍ := lctKernel F hM1 quatI 0 0
  have hcI : cI ≠ 0 := lctKernel_fourierMatrix_zero_ne quatI re_quatI norm_quatI
  let L := leftMulQuatCLE cI hcI
  let gL : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦
    Real.exp (-Real.pi * ‖(0 - α) - t‖ ^ 2) •
      (f t * NormedSpace.exp (t 1 • quatJ) * k₂ (t 1))
  let gR : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦
    Real.exp (-Real.pi * ‖(0 - α) - t‖ ^ 2) •
      (NormedSpace.exp (t 1 • quatJ) * f t * k₂ (t 1))
  have hL_side :
      qLCST (fun t _ ↦ ψ t) F exFresnelMat hM1 hM2
          (shiftModSignal F exFresnelMat hM1 hM2 α f) (0 - α) 0 =
        L (∫ t, gL t) := by
    rw [qLCST_def, ← L.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hkI : lctKernel F hM1 quatI (t 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
      rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
    have hsm : shiftModSignal F exFresnelMat hM1 hM2 α f t =
        f t * NormedSpace.exp (t 1 • quatJ) := by
      rw [shiftModSignal_apply]
      simp [hα0, hα1, F, exFresnelMat_00, exFresnelMat_01]
    dsimp only [L, gL, ψ, k₂, exFresnelKer]
    rw [leftMulQuatCLE_apply, hkI, hsm, h01, gaussianSchwartz_apply, star_coe, mul_coe_eq_smul,
      smul_mul_assoc, mul_smul_comm, mul_assoc cI]
  have hR_side :
      qLCST (fun t _ ↦ ψ t) F exFresnelMat hM1 hM2
          (fun t ↦ NormedSpace.exp (t 1 • quatJ) * f t) (0 - α) 0 =
        L (∫ t, gR t) := by
    rw [qLCST_def, ← L.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hkI : lctKernel F hM1 quatI (t 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
      rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
    dsimp only [L, gR, ψ, k₂, exFresnelKer]
    rw [leftMulQuatCLE_apply, hkI, h01, gaussianSchwartz_apply, star_coe, mul_coe_eq_smul,
      smul_mul_assoc, mul_smul_comm, mul_assoc cI]
  rw [hL_side, hR_side] at hR_eq
  have hint_eq := L.injective hR_eq
  have ht1 : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hgL_cont : Continuous gL := (Real.continuous_exp.comp (by fun_prop)).smul
    ((fS.continuous.mul continuous_exp_smul_quatJ_snd).mul (continuous_exFresnelKer.comp ht1))
  have hgR_cont : Continuous gR := (Real.continuous_exp.comp (by fun_prop)).smul
    ((continuous_exp_smul_quatJ_snd.mul fS.continuous).mul (continuous_exFresnelKer.comp ht1))
  have hgL_int : Integrable gL volume :=
    (fS.integrable.norm.const_mul (1 / Real.sqrt (2 * Real.pi))).mono'
      hgL_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
        dsimp only [gL, k₂, f]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_mul,
          norm_exp_smul_quatJ, mul_one, norm_exFresnelKer, mul_comm ‖fS t‖, mul_comm (Real.exp _)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖(0 - α) - t‖, Real.pi_pos])))
  have hgR_int : Integrable gR volume :=
    (fS.integrable.norm.const_mul (1 / Real.sqrt (2 * Real.pi))).mono'
      hgR_cont.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
        dsimp only [gR, k₂, f]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_mul,
          norm_exp_smul_quatJ, one_mul, norm_exFresnelKer, mul_comm ‖fS t‖, mul_comm (Real.exp _)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖(0 - α) - t‖, Real.pi_pos])))
  have hdiff_zero : ∫ t : EuclideanSpace ℝ (Fin 2), imKQuatCLM (gL t - gR t) = 0 := by
    have hcomm := imKQuatCLM.integral_comp_comm (hgL_int.sub hgR_int)
    dsimp only [Pi.sub_apply] at hcomm
    rw [hcomm, integral_sub hgL_int hgR_int, hint_eq, sub_self, map_zero]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦
    1 / Real.pi * Real.exp (-Real.pi * ‖(0 - α) - t‖ ^ 2) *
      Real.exp (-Real.pi * ‖t‖ ^ 2) * Real.sin (t 1) ^ 2
  have hpt : (fun t : EuclideanSpace ℝ (Fin 2) ↦ imKQuatCLM (gL t - gR t)) = φ := by
    funext t
    rw [imKQuatCLM_apply]
    dsimp only [gL, gR, φ]
    have hkk := star_exFresnelKer_mul (t 1)
    have hL_pt : f t * NormedSpace.exp (t 1 • quatJ) * k₂ (t 1) =
        (Real.exp (-Real.pi * ‖t‖ ^ 2) * Real.sin (t 1) * (1 / (2 * Real.pi))) •
          (quatI * NormedSpace.exp (t 1 • quatJ)) := by
      rw [hf_apply, smul_mul_assoc, smul_mul_assoc, mul_assoc quatI (star (k₂ (t 1)))]
      dsimp only [k₂, exFresnelKer]
      rw [commute_star_lctKernel_quatJ_exp exFresnelMat hM2 (t 1) 0 (t 1),
        ← mul_assoc quatI (NormedSpace.exp _), mul_assoc (quatI * NormedSpace.exp _)]
      change _ • (_ * (star (exFresnelKer (t 1)) * exFresnelKer (t 1))) = _
      rw [hkk, mul_coe_eq_smul, smul_smul]
    have hR_pt : NormedSpace.exp (t 1 • quatJ) * f t * k₂ (t 1) =
        (Real.exp (-Real.pi * ‖t‖ ^ 2) * Real.sin (t 1) * (1 / (2 * Real.pi))) •
          (NormedSpace.exp (t 1 • quatJ) * quatI) := by
      rw [hf_apply, mul_smul_comm, smul_mul_assoc, ← mul_assoc (NormedSpace.exp _) quatI,
        mul_assoc (NormedSpace.exp _ * quatI)]
      dsimp only [k₂]
      rw [hkk, mul_coe_eq_smul, smul_smul]
    rw [← smul_sub, hL_pt, hR_pt, ← smul_sub,
      quatI_mul_exp_quatJ_sub_exp_quatJ_mul_quatI, smul_smul, smul_smul, imK_smul, imK_quatK,
      smul_eq_mul, mul_one]
    ring
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_int : Integrable φ volume := by
    rw [← hpt]; exact imKQuatCLM.integrable_comp (hgL_int.sub hgR_int)
  have hφ_pos : 0 < ∫ t : EuclideanSpace ℝ (Fin 2), φ t := by
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ by dsimp only [φ]; positivity) hφ_int]
    refine (isOpen_ne_fun hφ_cont continuous_const).measure_pos volume ⟨p₀, ?_⟩
    change 1 / Real.pi * Real.exp (-Real.pi * ‖(0 - α) - p₀‖ ^ 2) *
      Real.exp (-Real.pi * ‖p₀‖ ^ 2) * Real.sin (p₀ 1) ^ 2 ≠ 0
    rw [hp0, Real.sin_pi_div_two]
    positivity
  rw [hpt] at hdiff_zero
  linarith

private def exShiftOddSignal : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  have hk_tg : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      ((t 1 + 1) * Real.sin (t 1)) • exFresnelKer (t 1)).HasTemperateGrowth := by
    have hlin :
        (fun t : EuclideanSpace ℝ (Fin 2) ↦ (t 1 + 1) * Real.sin (t 1)).HasTemperateGrowth :=
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasTemperateGrowth.add
        (Function.HasTemperateGrowth.const 1)).mul
        (Real.hasTemperateGrowth_sin.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasTemperateGrowth)
    have hker :=
      hasTemperateGrowth_lctKernel_left exFresnelMat exFresnelMat_01_ne exp_smul_quatJ 0 1
    exact hlin.smul hker
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) hk_tg gaussianSchwartz

private lemma exShiftOddSignal_apply (t : EuclideanSpace ℝ (Fin 2)) :
    exShiftOddSignal t =
      ((t 1 + 1) * Real.sin (t 1) * Real.exp (-Real.pi * ‖t‖ ^ 2)) • exFresnelKer (t 1) := by
  change gaussianSchwartz t * (((t 1 + 1) * Real.sin (t 1)) • exFresnelKer (t 1)) = _
  rw [gaussianSchwartz_apply, coe_mul_eq_smul, smul_smul, mul_comm]

/-- **Counterexample to quaternion windows under spatial shift**: even with the two-sided
`shiftModSignal`, spatial shift covariance fails for general normalized quaternion-valued
Schwartz windows (`∫ ψ = 1`, `0 < windowEnergy ψ`). -/
theorem qLCST_translate_quat_window_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ) (α u w : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (fun x ↦ f (x - α)) u w ≠
        NormedSpace.exp (((M₁ 0 0 * α 0 ^ 2 - 2 * α 0 * w 0) / (2 * M₁ 0 1)) • quatI) *
          qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (shiftModSignal M₁ M₂ h₁ h₂ α f) (u - α) w *
          NormedSpace.exp (((M₂ 0 0 * α 1 ^ 2 - 2 * α 1 * w 1) / (2 * M₂ 0 1)) • quatJ) := by
  let k₂ : ℝ → ℍ := exFresnelKer
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑exShiftOddSignal
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑oddQuatWindowSchwartz
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  let M₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ := F
  let M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ := exFresnelMat
  let α : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hα0 : α 0 = 0 := by simp [α]
  have hα1 : α 1 = 1 := by simp [α]
  have hM1 : M₁ 0 1 ≠ 0 := by simp [M₁, F]
  have hM2 : M₂ 0 1 ≠ 0 := exFresnelMat_01_ne
  have hf_apply := exShiftOddSignal_apply
  let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (Real.pi / 2)
  have hp0 : p₀ 1 = Real.pi / 2 := by simp [p₀]
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hpt : f p₀ = 0 :=
      congrFun ((exShiftOddSignal.continuous.ae_eq_iff_eq volume continuous_const).mp h0) p₀
    have hn : ‖f p₀‖ = 0 := by rw [hpt, norm_zero]
    dsimp only [f] at hn
    rw [exShiftOddSignal_apply, hp0, norm_smul, Real.sin_pi_div_two, mul_one,
      norm_exFresnelKer] at hn
    have hpi_pos : (0 : ℝ) < Real.pi / 2 + 1 := by linarith [Real.pi_pos]
    have hk_pos : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
    have hpos : 0 < |(Real.pi / 2 + 1) * Real.exp (-Real.pi * ‖p₀‖ ^ 2)| *
        (1 / Real.sqrt (2 * Real.pi)) :=
      mul_pos (abs_pos.mpr (mul_pos hpi_pos (Real.exp_pos _)).ne') hk_pos
    change ‖(Real.pi / 2 + 1) * Real.exp (-Real.pi * ‖p₀‖ ^ 2)‖ * _ = 0 at hn
    rw [Real.norm_eq_abs] at hn
    linarith
  have hf_mem : MemLp f 2 volume := exShiftOddSignal.memLp 2
  have hψ_mem : MemLp ψ 2 volume := oddQuatWindowSchwartz.memLp 2
  refine ⟨M₁, M₂, hM1, hM2, f, ψ, α, 0, 0, exShiftOddSignal.continuous,
    exShiftOddSignal.integrable, hf_mem, hf_ne, oddQuatWindowSchwartz.continuous,
    oddQuatWindowSchwartz.integrable, hψ_mem, oddQuatWindowSchwartz_ne_ae_zero,
    integral_oddQuatWindowSchwartz, windowEnergy_oddQuatWindowSchwartz_pos, ?_⟩
  intro hcontra
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  simp only [M₁, M₂, F, hα0, hα1, h00, h01,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, exFresnelMat_00, exFresnelMat_01,
    mul_zero, zero_mul, sub_zero, zero_div, zero_smul, NormedSpace.exp_zero,
    one_mul, one_pow, mul_one] at hcontra
  let R := rightMulExpCLE (1 / 2) quatJ
  let cI : ℍ := lctKernel F hM1 quatI 0 0
  have hcI : cI ≠ 0 := lctKernel_fourierMatrix_zero_ne quatI re_quatI norm_quatI
  let L := leftMulQuatCLE cI hcI
  let gL : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦
    f t * star (ψ ((0 - α) - t)) * (k₂ (t 1) * NormedSpace.exp (t 1 • quatJ))
  let gR : EuclideanSpace ℝ (Fin 2) → ℍ := fun t ↦
    (f t * NormedSpace.exp (t 1 • quatJ)) * star (ψ ((0 - α) - t)) * k₂ (t 1)
  have hL_side :
      qLCST (fun t _ ↦ ψ t) F exFresnelMat hM1 hM2 (fun x ↦ f (x - α)) 0 0 =
        (L.trans R) (∫ t, gL t) := by
    rw [qLCST_def, ← integral_add_right_eq_self _ α, ← (L.trans R).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hkI : lctKernel F hM1 quatI ((t + α) 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) =
        cI := by
      rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
    have hkJ : lctKernel exFresnelMat hM2 quatJ ((t + α) 1)
        ((0 : EuclideanSpace ℝ (Fin 2)) 1) =
        (k₂ (t 1) * NormedSpace.exp (t 1 • quatJ)) * NormedSpace.exp ((1 / 2 : ℝ) • quatJ) := by
      rw [PiLp.add_apply, hα1, h01, lctKernel_add_left_right exFresnelMat hM2 quatJ (t 1) 1 0]
      simp [k₂, exFresnelKer, exFresnelMat_00, exFresnelMat_01]
    dsimp only [ContinuousLinearEquiv.trans_apply, L, R, gL]
    rw [rightMulExpCLE_apply, leftMulQuatCLE_apply, hkI, hkJ, add_sub_cancel_right,
      show (0 : EuclideanSpace ℝ (Fin 2)) - (t + α) = (0 - α) - t by abel]
    simp only [mul_assoc]
  have hR_side :
      qLCST (fun t _ ↦ ψ t) F exFresnelMat hM1 hM2
          (shiftModSignal F exFresnelMat hM1 hM2 α f) (0 - α) 0 *
          NormedSpace.exp ((1 / 2 : ℝ) • quatJ) =
        (L.trans R) (∫ t, gR t) := by
    change R (qLCST (fun t _ ↦ ψ t) F exFresnelMat hM1 hM2
      (shiftModSignal F exFresnelMat hM1 hM2 α f) (0 - α) 0) = _
    rw [ContinuousLinearEquiv.trans_apply]
    congr 1
    rw [qLCST_def, ← L.integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hkI : lctKernel F hM1 quatI (t 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
      rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
    have hsm : shiftModSignal F exFresnelMat hM1 hM2 α f t =
        f t * NormedSpace.exp (t 1 • quatJ) := by
      rw [shiftModSignal_apply]
      simp [hα0, hα1, F, exFresnelMat_00, exFresnelMat_01]
    dsimp only [L, gR]
    rw [leftMulQuatCLE_apply, hkI, h01, hsm]
    change cI * (f t * NormedSpace.exp (t 1 • quatJ)) * star (ψ ((0 - α) - t)) * k₂ (t 1) =
      cI * ((f t * NormedSpace.exp (t 1 • quatJ)) * star (ψ ((0 - α) - t)) * k₂ (t 1))
    simp only [mul_assoc]
  rw [hL_side, hR_side] at hcontra
  have hint_eq := (L.trans R).injective hcontra
  have ht1 : Continuous fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hgL_cont : Continuous gL :=
    (exShiftOddSignal.continuous.mul (oddQuatWindowSchwartz.continuous.comp
      (continuous_const.sub continuous_id)).star).mul
      ((continuous_exFresnelKer.comp ht1).mul continuous_exp_smul_quatJ_snd)
  have hgR_cont : Continuous gR :=
    ((exShiftOddSignal.continuous.mul continuous_exp_smul_quatJ_snd).mul
      (oddQuatWindowSchwartz.continuous.comp
        (continuous_const.sub continuous_id)).star).mul (continuous_exFresnelKer.comp ht1)
  have hgL_int : Integrable gL volume := by
    refine ((integrable_mul_star_sub_of_memLp hf_mem hψ_mem (0 - α)).norm.const_mul
      (1 / Real.sqrt (2 * Real.pi))).mono' hgL_cont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    calc ‖gL t‖
        = ‖f t * star (ψ ((0 - α) - t))‖ * (‖k₂ (t 1)‖ * ‖NormedSpace.exp (t 1 • quatJ)‖) := by
            dsimp only [gL]; rw [norm_mul, norm_mul (k₂ (t 1))]
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ‖f t * star (ψ ((0 - α) - t))‖ := by
            rw [norm_exFresnelKer, norm_exp_smul_quatJ, mul_one, mul_comm]
  have hgR_int : Integrable gR volume := by
    refine ((integrable_mul_star_sub_of_memLp hf_mem hψ_mem (0 - α)).norm.const_mul
      (1 / Real.sqrt (2 * Real.pi))).mono' hgR_cont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    calc ‖gR t‖
        = (‖f t‖ * ‖NormedSpace.exp (t 1 • quatJ)‖) *
            ‖star (ψ ((0 - α) - t))‖ * ‖k₂ (t 1)‖ := by
            dsimp only [gR]; rw [norm_mul, norm_mul, norm_mul]
      _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ‖f t * star (ψ ((0 - α) - t))‖ := by
            rw [norm_exp_smul_quatJ, mul_one, norm_exFresnelKer, mul_comm _ (1 / Real.sqrt _),
              ← norm_mul]
  have hdiff_zero : ∫ t : EuclideanSpace ℝ (Fin 2), imKQuatCLM (gL t - gR t) = 0 := by
    have hcomm := imKQuatCLM.integral_comp_comm (hgL_int.sub hgR_int)
    dsimp only [Pi.sub_apply] at hcomm
    rw [hcomm, integral_sub hgL_int hgR_int, hint_eq, sub_self, map_zero]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦
    1 / Real.pi * (t 1 + 1) ^ 2 * Real.sin (t 1) ^ 2 *
      Real.exp (-Real.pi * ‖t‖ ^ 2) * Real.exp (-Real.pi * ‖α + t‖ ^ 2)
  have hpt : (fun t : EuclideanSpace ℝ (Fin 2) ↦ imKQuatCLM (gL t - gR t)) = φ := by
    funext t
    rw [imKQuatCLM_apply]
    dsimp only [gL, gR, φ]
    have hcomm_k : k₂ (t 1) * NormedSpace.exp (t 1 • quatJ) =
        NormedSpace.exp (t 1 • quatJ) * k₂ (t 1) := by
      dsimp only [k₂, exFresnelKer]
      rw [lctKernel_def, smul_mul_assoc, mul_smul_comm, ← exp_smul_add', ← exp_smul_add', add_comm]
    have hneg : (0 - α) - t = -(α + t) := by abel
    have hstar : star (ψ ((0 - α) - t)) =
        (Real.exp (-Real.pi * ‖α + t‖ ^ 2) : ℍ) +
          ((t 1 + 1) * Real.exp (-Real.pi * ‖α + t‖ ^ 2)) • quatI := by
      dsimp only [ψ]
      rw [hneg, star_oddQuatWindowSchwartz_neg (α + t), PiLp.add_apply, hα1, add_comm 1 (t 1)]
    have hcomm_diff :
        star (ψ ((0 - α) - t)) * NormedSpace.exp (t 1 • quatJ) -
          NormedSpace.exp (t 1 • quatJ) * star (ψ ((0 - α) - t)) =
          ((t 1 + 1) * Real.exp (-Real.pi * ‖α + t‖ ^ 2) * (2 * Real.sin (t 1))) • quatK := by
      rw [hstar, add_mul, mul_add, coe_mul_eq_smul, mul_coe_eq_smul, add_sub_add_left_eq_sub,
        smul_mul_assoc, mul_smul_comm, ← smul_sub,
        quatI_mul_exp_quatJ_sub_exp_quatJ_mul_quatI, smul_smul]
    have hdiff_t :
        gL t - gR t =
          (1 / Real.pi * (t 1 + 1) ^ 2 * Real.sin (t 1) ^ 2 *
            Real.exp (-Real.pi * ‖t‖ ^ 2) * Real.exp (-Real.pi * ‖α + t‖ ^ 2)) • quatK := by
      dsimp only [gL, gR]
      rw [hcomm_k]
      rw [show f t * star (ψ ((0 - α) - t)) * (NormedSpace.exp (t 1 • quatJ) * k₂ (t 1)) -
          f t * NormedSpace.exp (t 1 • quatJ) * star (ψ ((0 - α) - t)) * k₂ (t 1) =
          f t * (star (ψ ((0 - α) - t)) * NormedSpace.exp (t 1 • quatJ) -
            NormedSpace.exp (t 1 • quatJ) * star (ψ ((0 - α) - t))) * k₂ (t 1) by
          simp only [mul_sub, sub_mul, mul_assoc],
        hcomm_diff]
      dsimp only [f, k₂, exFresnelKer]
      rw [exShiftOddSignal_apply, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        smul_smul]
      dsimp only [exFresnelKer]
      rw [lctKernel_quatJ_mul_quatK_mul_lctKernel exFresnelMat hM2, exFresnelMat_01, abs_one,
        mul_one, smul_smul]
      congr 1; ring
    rw [hdiff_t, imK_smul, imK_quatK, smul_eq_mul, mul_one]
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_int : Integrable φ volume := by
    rw [← hpt]; exact imKQuatCLM.integrable_comp (hgL_int.sub hgR_int)
  have hφ_pos : 0 < ∫ t : EuclideanSpace ℝ (Fin 2), φ t := by
    rw [integral_pos_iff_support_of_nonneg (fun t ↦ by dsimp only [φ]; positivity) hφ_int]
    refine (isOpen_ne_fun hφ_cont continuous_const).measure_pos volume ⟨p₀, ?_⟩
    change 1 / Real.pi * (p₀ 1 + 1) ^ 2 * Real.sin (p₀ 1) ^ 2 *
      Real.exp (-Real.pi * ‖p₀‖ ^ 2) * Real.exp (-Real.pi * ‖α + p₀‖ ^ 2) ≠ 0
    rw [hp0, Real.sin_pi_div_two]
    positivity
  rw [hpt] at hdiff_zero
  linarith

/-! ### 6. Property 6: Modulation covariance -/

/-- Two-sided frequency-modulation operator `exp(s₁ x₁ i) f(x) exp(s₂ x₂ j)`. -/
def quatModulate (s : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  NormedSpace.exp ((s 0 * x 0) • quatI) * f x * NormedSpace.exp ((s 1 * x 1) • quatJ)

/-- Pointwise evaluation of `quatModulate`. -/
@[simp] theorem quatModulate_apply (s : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    quatModulate s f x =
      NormedSpace.exp ((s 0 * x 0) • quatI) * f x * NormedSpace.exp ((s 1 * x 1) • quatJ) := (rfl)

private lemma exp_mul_lctKernel_left (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (u : ℍ) (s x w : ℝ) :
    lctKernel M hB u x w * NormedSpace.exp ((s * x) • u) =
      NormedSpace.exp ((M 1 1 / 2 * (2 * w * s - M 0 1 * s ^ 2)) • u) *
        lctKernel M hB u x (w - s * M 0 1) := by
  rw [lctKernel_def, lctKernel_def, smul_mul_assoc, mul_smul_comm, ← exp_smul_add',
    ← exp_smul_add']
  congr 3
  field_simp [hB]
  ring

private lemma exp_mul_lctKernel_right (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hB : M 0 1 ≠ 0) (u : ℍ) (s x w : ℝ) :
    NormedSpace.exp ((s * x) • u) * lctKernel M hB u x w =
      lctKernel M hB u x (w - s * M 0 1) *
        NormedSpace.exp ((M 1 1 / 2 * (2 * w * s - M 0 1 * s ^ 2)) • u) := by
  rw [lctKernel_def, lctKernel_def, mul_smul_comm, smul_mul_assoc, ← exp_smul_add',
    ← exp_smul_add']
  congr 3
  field_simp [hB]
  ring

/-- **Modulation covariance (commuting quaternion window)**: whenever
`NormedSpace.exp ((s 1 * x 1) • quatJ)` commutes pointwise with `star (Ψ (u - x) w)`,
modulating `f` by `quatModulate s f` shifts the kernel frequency parameter to
`w' := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]` while keeping the window evaluated at `w`. -/
theorem qLCST_modulate_of_commute
    {Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℍ}
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (s u w : EuclideanSpace ℝ (Fin 2))
    (hcomm : ∀ x, Commute (NormedSpace.exp ((s 1 * x 1) • quatJ)) (star (Ψ (u - x) w))) :
    let w' : EuclideanSpace ℝ (Fin 2) := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]
    qLCST Ψ M₁ M₂ h₁ h₂ (quatModulate s f) u w =
      NormedSpace.exp ((M₁ 1 1 / 2 * (2 * w 0 * s 0 - M₁ 0 1 * s 0 ^ 2)) • quatI) *
        qLCST (fun t _ ↦ Ψ t w) M₁ M₂ h₁ h₂ f u w' *
        NormedSpace.exp ((M₂ 1 1 / 2 * (2 * w 1 * s 1 - M₂ 0 1 * s 1 ^ 2)) • quatJ) := by
  intro w'
  have hw0 : w' 0 = w 0 - s 0 * M₁ 0 1 := rfl
  have hw1 : w' 1 = w 1 - s 1 * M₂ 0 1 := rfl
  rw [qLCST_def, qLCST_def, hw0, hw1]
  let L := leftMulExpCLE (M₁ 1 1 / 2 * (2 * w 0 * s 0 - M₁ 0 1 * s 0 ^ 2)) quatI
  let R := rightMulExpCLE (M₂ 1 1 / 2 * (2 * w 1 * s 1 - M₂ 0 1 * s 1 ^ 2)) quatJ
  change _ = (L.trans R) _
  rw [← (L.trans R).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [ContinuousLinearEquiv.trans_apply, L, R]
  rw [leftMulExpCLE_apply, rightMulExpCLE_apply, quatModulate_apply]
  have h1_assoc : lctKernel M₁ h₁ quatI (x 0) (w 0) *
      (NormedSpace.exp ((s 0 * x 0) • quatI) * f x * NormedSpace.exp ((s 1 * x 1) • quatJ)) *
      star (Ψ (u - x) w) * lctKernel M₂ h₂ quatJ (x 1) (w 1) =
      (lctKernel M₁ h₁ quatI (x 0) (w 0) * NormedSpace.exp ((s 0 * x 0) • quatI)) * f x *
      (NormedSpace.exp ((s 1 * x 1) • quatJ) * star (Ψ (u - x) w)) *
      lctKernel M₂ h₂ quatJ (x 1) (w 1) := by
    simp only [mul_assoc]
  rw [h1_assoc, (hcomm x).eq]
  calc (lctKernel M₁ h₁ quatI (x 0) (w 0) * NormedSpace.exp ((s 0 * x 0) • quatI)) * f x *
        (star (Ψ (u - x) w) * NormedSpace.exp ((s 1 * x 1) • quatJ)) *
        lctKernel M₂ h₂ quatJ (x 1) (w 1)
      = (lctKernel M₁ h₁ quatI (x 0) (w 0) * NormedSpace.exp ((s 0 * x 0) • quatI)) * f x *
          star (Ψ (u - x) w) *
          (NormedSpace.exp ((s 1 * x 1) • quatJ) * lctKernel M₂ h₂ quatJ (x 1) (w 1)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [exp_mul_lctKernel_left M₁ h₁ quatI (s 0) (x 0) (w 0),
          exp_mul_lctKernel_right M₂ h₂ quatJ (s 1) (x 1) (w 1)]
        simp only [mul_assoc]

/-- **Modulation covariance (`w`-independent commuting quaternion window)**: specialization of
`qLCST_modulate_of_commute` to a `w`-independent window `fun t _ ↦ ψ t`. -/
theorem qLCST_modulate_indep_of_commute
    {ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (s u w : EuclideanSpace ℝ (Fin 2))
    (hcomm : ∀ x, Commute (NormedSpace.exp ((s 1 * x 1) • quatJ)) (star (ψ (u - x)))) :
    let w' : EuclideanSpace ℝ (Fin 2) := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]
    qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (quatModulate s f) u w =
      NormedSpace.exp ((M₁ 1 1 / 2 * (2 * w 0 * s 0 - M₁ 0 1 * s 0 ^ 2)) • quatI) *
        qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w' *
        NormedSpace.exp ((M₂ 1 1 / 2 * (2 * w 1 * s 1 - M₂ 0 1 * s 1 ^ 2)) • quatJ) :=
  qLCST_modulate_of_commute h₁ h₂ f s u w hcomm

/-- **Modulation covariance (real-valued window)**: for a real-valued window
`Ψ t w = (ψ t w : ℍ)`, modulating `f` by `quatModulate s f` shifts the kernel frequency
parameter `w` to `w' := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]` while keeping `(ψ t w : ℍ)`. -/
theorem qLCST_modulate {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (s u w : EuclideanSpace ℝ (Fin 2)) :
    let w' : EuclideanSpace ℝ (Fin 2) := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]
    qLCST (fun t w₀ ↦ (ψ t w₀ : ℍ)) M₁ M₂ h₁ h₂ (quatModulate s f) u w =
      NormedSpace.exp ((M₁ 1 1 / 2 * (2 * w 0 * s 0 - M₁ 0 1 * s 0 ^ 2)) • quatI) *
        qLCST (fun t _ ↦ (ψ t w : ℍ)) M₁ M₂ h₁ h₂ f u w' *
        NormedSpace.exp ((M₂ 1 1 / 2 * (2 * w 1 * s 1 - M₂ 0 1 * s 1 ^ 2)) • quatJ) :=
  qLCST_modulate_of_commute h₁ h₂ f s u w fun x ↦ by
    rw [star_coe]
    exact (Algebra.commutes (ψ (u - x) w) _).symm

private def exMat2111 : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 1,
    by rw [Matrix.det_fin_two]; norm_num⟩

private lemma exMat2111_00 : exMat2111 0 0 = 2 := rfl
private lemma exMat2111_01 : exMat2111 0 1 = 1 := rfl
private lemma exMat2111_11 : exMat2111 1 1 = 1 := rfl
private lemma exMat2111_01_ne : exMat2111 0 1 ≠ 0 := by rw [exMat2111_01]; norm_num

private def exModSwapSignal : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  have hk₁_tg : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      star (lctKernel exMat2111 exMat2111_01_ne quatI (-1) (x 0))).HasTemperateGrowth :=
    starQuatCLM.hasTemperateGrowth.comp
      (hasTemperateGrowth_lctKernel_right exMat2111 exMat2111_01_ne exp_smul_quatI (-1) 0)
  have hk₂_tg : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      star (lctKernel exMat2111 exMat2111_01_ne quatJ 0 (x 1))).HasTemperateGrowth :=
    starQuatCLM.hasTemperateGrowth.comp
      (hasTemperateGrowth_lctKernel_right exMat2111 exMat2111_01_ne exp_smul_quatJ 0 1)
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) (hk₁_tg.mul hk₂_tg) gaussianSchwartz

private lemma exModSwapSignal_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exModSwapSignal x = Real.exp (-Real.pi * ‖x‖ ^ 2) •
      (star (lctKernel exMat2111 exMat2111_01_ne quatI (-1) (x 0)) *
        star (lctKernel exMat2111 exMat2111_01_ne quatJ 0 (x 1))) := by
  change gaussianSchwartz x *
    (star (lctKernel exMat2111 exMat2111_01_ne quatI (-1) (x 0)) *
      star (lctKernel exMat2111 exMat2111_01_ne quatJ 0 (x 1))) = _
  rw [gaussianSchwartz_apply, coe_mul_eq_smul]

/-- **Counterexample to transposed kernel arguments under modulation**: for
`M₁ = M₂ = Matrix.of (2, 1; 1, 1)` (with `A = 2 ≠ 1 = D`), real Gaussian Schwartz window
`ψ = gaussianSchwartz`, and a Schwartz signal `f`, the transposed kernel order
`K_{M_r}^{\mu_r}(w_r - s_r B_r, x_r)` fails to match
`qLCST Ψ M₁ M₂ h₁ h₂ (quatModulate s f) u w`. -/
theorem qLCST_modulate_swapped_kernel_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ) (s u w : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      (∀ t, ψ t = ((ψ t).re : ℍ)) ∧
      let w' : EuclideanSpace ℝ (Fin 2) := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (quatModulate s f) u w ≠
        NormedSpace.exp ((M₁ 1 1 / 2 * (2 * w 0 * s 0 - M₁ 0 1 * s 0 ^ 2)) • quatI) *
          (∫ x : EuclideanSpace ℝ (Fin 2),
            lctKernel M₁ h₁ quatI (w' 0) (x 0) * f x * star (ψ (u - x)) *
              lctKernel M₂ h₂ quatJ (w' 1) (x 1)) *
          NormedSpace.exp ((M₂ 1 1 / 2 * (2 * w 1 * s 1 - M₂ 0 1 * s 1 ^ 2)) • quatJ) := by
  have hM : exMat2111 0 1 ≠ 0 := exMat2111_01_ne
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑exModSwapSignal
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑gaussianSchwartz
  let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hs0 : s 0 = 1 := by simp [s]
  have hs1 : s 1 = 0 := by simp [s]
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hpt : f 0 = 0 :=
      congrFun ((exModSwapSignal.continuous.ae_eq_iff_eq volume continuous_const).mp h0) 0
    have hn : ‖f 0‖ = 0 := by rw [hpt, norm_zero]
    dsimp only [f] at hn
    rw [exModSwapSignal_apply, norm_zero, sq, mul_zero, mul_zero, Real.exp_zero, one_smul,
      norm_mul, Quaternion.norm_star, Quaternion.norm_star,
      norm_lctKernel re_quatI norm_quatI hM, norm_lctKernel re_quatJ norm_quatJ hM,
      exMat2111_01, abs_one, mul_one] at hn
    have hpos : 0 < 1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi)) := by positivity
    linarith
  have hψ_real : ∀ t, ψ t = ((ψ t).re : ℍ) := fun t ↦ by
    dsimp only [ψ]; rw [gaussianSchwartz_apply, re_coe]
  refine ⟨exMat2111, exMat2111, hM, hM, f, ψ, s, 0, 0, exModSwapSignal.continuous,
    exModSwapSignal.integrable, exModSwapSignal.memLp 2, hf_ne,
    gaussianSchwartz.continuous, gaussianSchwartz.integrable, gaussianSchwartz.memLp 2,
    gaussianSchwartz_ne_ae_zero, integral_gaussianSchwartz, windowEnergy_gaussianSchwartz_pos,
    hψ_real, ?_⟩
  dsimp only
  intro hcontra
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  have hmod := qLCST_modulate (ψ := fun t _ ↦ Real.exp (-Real.pi * ‖t‖ ^ 2))
    hM hM f s 0 0
  have hψ_eq : (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦
      (Real.exp (-Real.pi * ‖t‖ ^ 2) : ℍ)) = fun t _ ↦ ψ t := by
    funext t _; dsimp only [ψ]; rw [gaussianSchwartz_apply]
  rw [hψ_eq] at hmod
  rw [hmod] at hcontra
  simp only [exMat2111_01, exMat2111_11, hs0, hs1, h00, h01, mul_zero, sub_zero, zero_sub,
    zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, one_pow, mul_one, zero_smul,
    NormedSpace.exp_zero] at hcontra
  rw [show (1 : ℝ) / 2 * (-1) = -(1 / 2) by ring] at hcontra
  have hcontra' := congrArg (leftMulExpCLE (-(1 / 2)) quatI).symm hcontra
  change (leftMulExpCLE (-(1 / 2)) quatI).symm (leftMulExpCLE (-(1 / 2)) quatI _) =
      (leftMulExpCLE (-(1 / 2)) quatI).symm (leftMulExpCLE (-(1 / 2)) quatI _) at hcontra'
  rw [(leftMulExpCLE (-(1 / 2)) quatI).symm_apply_apply,
    (leftMulExpCLE (-(1 / 2)) quatI).symm_apply_apply] at hcontra'
  let gTrue : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦
    Real.exp (-Real.pi * ‖0 - x‖ ^ 2) •
      (lctKernel exMat2111 hM quatI (x 0) (-1) * f x * lctKernel exMat2111 hM quatJ (x 1) 0)
  let gSwap : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦
    Real.exp (-Real.pi * ‖0 - x‖ ^ 2) •
      (lctKernel exMat2111 hM quatI (-1) (x 0) * f x * lctKernel exMat2111 hM quatJ 0 (x 1))
  have hTrue_eq :
      qLCST (fun t _ ↦ ψ t) exMat2111 exMat2111 hM hM f 0 !₂[-1, 0] = ∫ x, gTrue x := by
    rw [qLCST_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [gTrue, ψ]
    have hw0 : (![-1, 0] : Fin 2 → ℝ) 0 = -1 := rfl
    have hw1 : (![-1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [hw0, hw1, gaussianSchwartz_apply, star_coe, mul_coe_eq_smul, smul_mul_assoc]
  have hSwap_eq :
      (∫ x : EuclideanSpace ℝ (Fin 2),
        lctKernel exMat2111 hM quatI (![-1, 0] 0) (x 0) * f x * star (ψ (-x)) *
          lctKernel exMat2111 hM quatJ (![-1, 0] 1) (x 1)) = ∫ x, gSwap x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [gSwap, ψ]
    have hw0 : (![-1, 0] : Fin 2 → ℝ) 0 = -1 := rfl
    have hw1 : (![-1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
    rw [hw0, hw1, show (-x : EuclideanSpace ℝ (Fin 2)) = 0 - x from (zero_sub x).symm,
      gaussianSchwartz_apply, star_coe, mul_coe_eq_smul, smul_mul_assoc]
  rw [hTrue_eq, hSwap_eq] at hcontra'
  have hx0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hx1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hgTrue_cont : Continuous gTrue := (Real.continuous_exp.comp (by fun_prop)).smul
    ((((continuous_lctKernel_left exMat2111 hM quatI (-1)).comp hx0).mul
        exModSwapSignal.continuous).mul
      ((continuous_lctKernel_left exMat2111 hM quatJ 0).comp hx1))
  have hgSwap_cont : Continuous gSwap := (Real.continuous_exp.comp (by fun_prop)).smul
    ((((continuous_lctKernel_right exMat2111 hM quatI (-1)).comp hx0).mul
        exModSwapSignal.continuous).mul
      ((continuous_lctKernel_right exMat2111 hM quatJ 0).comp hx1))
  have hg_bound (x : EuclideanSpace ℝ (Fin 2)) (a b c d : ℝ) :
      ‖Real.exp (-Real.pi * ‖0 - x‖ ^ 2) •
        (lctKernel exMat2111 hM quatI a b * f x * lctKernel exMat2111 hM quatJ c d)‖ ≤
        1 / (2 * Real.pi) * ‖f x‖ := by
    have hsq : 1 / Real.sqrt (2 * Real.pi) * ‖f x‖ * (1 / Real.sqrt (2 * Real.pi)) =
        1 / (2 * Real.pi) * ‖f x‖ := by
      rw [mul_right_comm, one_div_mul_one_div, ← sq, Real.sq_sqrt (by positivity), mul_comm]
    have hexp_le : Real.exp (-Real.pi * ‖0 - x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖0 - x‖, Real.pi_pos])
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_mul,
      norm_lctKernel re_quatI norm_quatI hM, norm_lctKernel re_quatJ norm_quatJ hM,
      exMat2111_01, abs_one, mul_one, hsq]
    exact mul_le_of_le_one_left (by positivity) hexp_le
  have hgTrue_int : Integrable gTrue volume :=
    (exModSwapSignal.integrable.norm.const_mul (1 / (2 * Real.pi))).mono'
      hgTrue_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hg_bound x (x 0) (-1) (x 1) 0)
  have hgSwap_int : Integrable gSwap volume :=
    (exModSwapSignal.integrable.norm.const_mul (1 / (2 * Real.pi))).mono'
      hgSwap_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hg_bound x (-1) (x 0) 0 (x 1))
  have hdiff_zero : ∫ x : EuclideanSpace ℝ (Fin 2), reQuatCLM (gSwap x - gTrue x) = 0 := by
    have hcomm := reQuatCLM.integral_comp_comm (hgSwap_int.sub hgTrue_int)
    dsimp only [Pi.sub_apply] at hcomm
    rw [hcomm, integral_sub hgSwap_int hgTrue_int, ← hcontra', sub_self, map_zero]
  have hgSwap_val (x : EuclideanSpace ℝ (Fin 2)) :
      gSwap x = ((Real.exp (-2 * Real.pi * ‖x‖ ^ 2) * (1 / (2 * Real.pi)) ^ 2 : ℝ) : ℍ) := by
    dsimp only [gSwap, f]
    rw [exModSwapSignal_apply, mul_smul_comm, smul_mul_assoc, smul_smul, zero_sub, norm_neg,
      ← Real.exp_add,
      show -Real.pi * ‖x‖ ^ 2 + -Real.pi * ‖x‖ ^ 2 = -2 * Real.pi * ‖x‖ ^ 2 by ring,
      ← mul_assoc (lctKernel exMat2111 hM quatI (-1) (x 0)),
      mul_assoc (lctKernel exMat2111 hM quatI (-1) (x 0) *
        star (lctKernel exMat2111 hM quatI (-1) (x 0))),
      lctKernel_mul_star_lctKernel hM re_quatI norm_quatI,
      star_lctKernel_mul_lctKernel hM re_quatJ norm_quatJ, exMat2111_01, abs_one, mul_one,
      ← coe_mul, ← coe_mul_eq_smul, ← coe_mul]
    congr 1; ring
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ reQuatCLM (gSwap x - gTrue x)
  have hφ_cont : Continuous φ := reQuatCLM.continuous.comp (hgSwap_cont.sub hgTrue_cont)
  have hφ_int : Integrable φ volume := reQuatCLM.integrable_comp (hgSwap_int.sub hgTrue_int)
  have hφ_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ φ x := by
    dsimp only [φ]
    rw [map_sub, reQuatCLM_apply, reQuatCLM_apply, hgSwap_val, re_coe]
    have hnorm_true : ‖gTrue x‖ = Real.exp (-2 * Real.pi * ‖x‖ ^ 2) * (1 / (2 * Real.pi)) ^ 2 := by
      dsimp only [gTrue, f]
      have hexp2 : Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
          Real.exp (-2 * Real.pi * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq2 : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) =
          1 / (2 * Real.pi) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by positivity)]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_mul,
        exModSwapSignal_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul,
        Quaternion.norm_star, Quaternion.norm_star, zero_sub, norm_neg]
      simp only [norm_lctKernel re_quatI norm_quatI hM, norm_lctKernel re_quatJ norm_quatJ hM,
        exMat2111_01, abs_one, mul_one]
      calc Real.exp (-Real.pi * ‖x‖ ^ 2) * (1 / Real.sqrt (2 * Real.pi) *
              (Real.exp (-Real.pi * ‖x‖ ^ 2) *
                (1 / Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi)))) *
              (1 / Real.sqrt (2 * Real.pi)))
          = (Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)) *
              (((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) *
                ((1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)))) := by ring
        _ = Real.exp (-2 * Real.pi * ‖x‖ ^ 2) * (1 / (2 * Real.pi)) ^ 2 := by
            rw [hexp2, hsq2]; ring
    have hre_le : (gTrue x).re ≤ ‖gTrue x‖ := (le_abs_self _).trans (abs_quat_coord_le (gTrue x)).1
    linarith
  have hφ_zero_pos : 0 < φ 0 := by
    dsimp only [φ]
    rw [map_sub, reQuatCLM_apply, reQuatCLM_apply, hgSwap_val, re_coe, norm_zero, sq, mul_zero,
      mul_zero, Real.exp_zero, one_mul]
    have htrue0 : (gTrue 0).re = (1 / (2 * Real.pi)) ^ 2 * Real.cos (1 / 2) := by
      dsimp only [gTrue, f]
      rw [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_smul,
        exModSwapSignal_apply, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_smul,
        h00, h01, ← mul_assoc (lctKernel exMat2111 hM quatI 0 (-1)),
        mul_assoc (lctKernel exMat2111 hM quatI 0 (-1) *
          star (lctKernel exMat2111 hM quatI (-1) 0)),
        star_lctKernel_mul_lctKernel hM re_quatJ norm_quatJ, exMat2111_01, abs_one, mul_one,
        mul_coe_eq_smul, re_smul]
      have hk_prod :
          lctKernel exMat2111 hM quatI 0 (-1) * star (lctKernel exMat2111 hM quatI (-1) 0) =
            (1 / (2 * Real.pi)) • NormedSpace.exp ((-(1 / 2 : ℝ)) • quatI) := by
        rw [star_lctKernel re_quatI norm_quatI exMat2111 hM, lctKernel_def, lctKernel_def,
          exMat2111_00, exMat2111_01, exMat2111_11, abs_one, mul_one, smul_mul_assoc,
          mul_smul_comm, smul_smul, smul_neg, ← neg_smul, ← exp_smul_add', one_div_mul_one_div,
          ← sq, Real.sq_sqrt (by positivity)]
        congr 2
        norm_num
      rw [hk_prod, re_smul, exp_smul_quatI, re_add, re_coe, re_smul, re_quatI, smul_zero,
        add_zero, Real.cos_neg, smul_eq_mul, smul_eq_mul]
      ring
    rw [htrue0]
    have hcos_lt : Real.cos (1 / 2) < 1 := by
      have h := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨by norm_num, by linarith [Real.two_le_pi]⟩ (by norm_num : (0 : ℝ) < 1 / 2)
      simpa using h
    have hsq_pos : (0 : ℝ) < (1 / (2 * Real.pi)) ^ 2 := by positivity
    nlinarith
  have hφ_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), φ x := by
    rw [integral_pos_iff_support_of_nonneg hφ_nonneg hφ_int]
    refine (isOpen_ne_fun hφ_cont continuous_const).measure_pos volume ⟨0, hφ_zero_pos.ne'⟩
  change ∫ x : EuclideanSpace ℝ (Fin 2), φ x = 0 at hdiff_zero
  linarith

/-- **Counterexample to quaternion windows under modulation**: modulation covariance fails for
general normalized quaternion-valued Schwartz windows (`∫ ψ = 1`, `0 < windowEnergy ψ`). -/
theorem qLCST_modulate_quat_window_ne_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ) (s u w : EuclideanSpace ℝ (Fin 2)),
      Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧ ¬ (f =ᵐ[volume] 0) ∧
      Continuous ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
      ¬ (ψ =ᵐ[volume] 0) ∧ (∫ t, ψ t) = 1 ∧ 0 < windowEnergy ψ ∧
      let w' : EuclideanSpace ℝ (Fin 2) := !₂[w 0 - s 0 * M₁ 0 1, w 1 - s 1 * M₂ 0 1]
      qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ (quatModulate s f) u w ≠
        NormedSpace.exp ((M₁ 1 1 / 2 * (2 * w 0 * s 0 - M₁ 0 1 * s 0 ^ 2)) • quatI) *
          qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w' *
          NormedSpace.exp ((M₂ 1 1 / 2 * (2 * w 1 * s 1 - M₂ 0 1 * s 1 ^ 2)) • quatJ) := by
  have hf_tg : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x 1 * Real.sin (x 1) : ℝ) : ℍ)).HasTemperateGrowth := by
    have hreal : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 * Real.sin (x 1)).HasTemperateGrowth :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasTemperateGrowth.mul
        (Real.hasTemperateGrowth_sin.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasTemperateGrowth)
    exact coeRealQuatCLM.hasTemperateGrowth.comp hreal
  let fS : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ) hf_tg gaussianSchwartz
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑fS
  let ψ : EuclideanSpace ℝ (Fin 2) → ℍ := ⇑oddQuatWindowSchwartz
  let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 1 := by simp [s]
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  have hM : F 0 1 ≠ 0 := by simp [F]
  have hf_apply (x : EuclideanSpace ℝ (Fin 2)) :
      f x = ((x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℍ) := by
    change gaussianSchwartz x * ((x 1 * Real.sin (x 1) : ℝ) : ℍ) = _
    rw [gaussianSchwartz_apply, ← coe_mul, mul_comm]
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hp1 : p₁ 1 = 1 := by simp [p₁]
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hf_ne : ¬ (f =ᵐ[volume] 0) := fun h0 ↦ by
    have hpt : f p₁ = 0 := congrFun ((fS.continuous.ae_eq_iff_eq volume continuous_const).mp h0) p₁
    have hre := congrArg QuaternionAlgebra.re hpt
    rw [hf_apply, hp1, one_mul, re_coe, re_zero] at hre
    have hpos : 0 < Real.sin 1 * Real.exp (-Real.pi * ‖p₁‖ ^ 2) :=
      mul_pos hsin1 (Real.exp_pos _)
    linarith
  refine ⟨F, F, hM, hM, f, ψ, s, 0, 0, fS.continuous, fS.integrable,
    fS.memLp 2, hf_ne, oddQuatWindowSchwartz.continuous, oddQuatWindowSchwartz.integrable,
    oddQuatWindowSchwartz.memLp 2, oddQuatWindowSchwartz_ne_ae_zero,
    integral_oddQuatWindowSchwartz, windowEnergy_oddQuatWindowSchwartz_pos, ?_⟩
  dsimp only
  intro hcontra
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := rfl
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := rfl
  simp only [F, Matrix.SpecialLinearGroup.fourierMatrix_apply_one_one,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, hs0, hs1, h00, h01,
    zero_div, zero_mul, mul_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, sub_zero]
    at hcontra
  let cI : ℍ := lctKernel F hM quatI 0 0
  let cJ : ℍ := lctKernel F hM quatJ 0 0
  have hcI : cI ≠ 0 := lctKernel_fourierMatrix_zero_ne quatI re_quatI norm_quatI
  have hcJ : cJ ≠ 0 := lctKernel_fourierMatrix_zero_ne quatJ re_quatJ norm_quatJ
  let L := leftMulQuatCLE cI hcI
  let R := rightMulQuatCLE cJ hcJ
  let gL : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦
    (x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2)) •
      (NormedSpace.exp (x 1 • quatJ) * star (ψ (0 - x)))
  let gR : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦
    (x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2)) •
      (star (ψ (0 - x)) * NormedSpace.exp (x 1 • quatJ))
  have hL_side :
      qLCST (fun t _ ↦ ψ t) F F hM hM (quatModulate s f) 0 0 =
        (L.trans R) (∫ x, gL x) := by
    rw [qLCST_def, ← (L.trans R).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hkI : lctKernel F hM quatI (x 0) ((0 : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
      rw [h00]; simp [cI, F, lctKernel_fourierMatrix]
    have hkJ : lctKernel F hM quatJ (x 1) ((0 : EuclideanSpace ℝ (Fin 2)) 1) = cJ := by
      rw [h01]; simp [cJ, F, lctKernel_fourierMatrix]
    dsimp only [ContinuousLinearEquiv.trans_apply, L, R, gL]
    rw [rightMulQuatCLE_apply, leftMulQuatCLE_apply, hkI, hkJ, quatModulate_apply, hs0, hs1,
      zero_mul, one_mul, zero_smul, NormedSpace.exp_zero, one_mul, hf_apply,
      coe_mul_eq_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc]
    simp only [mul_assoc]
  have hR_side :
      qLCST (fun t _ ↦ ψ t) F F hM hM f 0 (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) =
        (L.trans R) (∫ x, gR x) := by
    rw [qLCST_def, ← (L.trans R).integral_comp_comm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hw0 : (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hw1 : (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1 = -1 := rfl
    have hkI : lctKernel F hM quatI (x 0)
        ((!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 0) = cI := by
      rw [hw0]; simp [cI, F, lctKernel_fourierMatrix]
    have hkJ : lctKernel F hM quatJ (x 1)
        ((!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) 1) =
        NormedSpace.exp (x 1 • quatJ) * cJ := by
      rw [hw1]; exact lctKernel_fourierMatrix_quatJ_neg_one (x 1)
    dsimp only [ContinuousLinearEquiv.trans_apply, L, R, gR]
    rw [rightMulQuatCLE_apply, leftMulQuatCLE_apply, hkI, hkJ, hf_apply,
      mul_coe_eq_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc]
  have hpt01 : (!₂[(0 : ℝ), 0 - 1] : EuclideanSpace ℝ (Fin 2)) = !₂[0, -1] := by
    ext i; fin_cases i <;> simp
  have hR_side' :
      qLCST (fun t _ ↦ ψ t) F F hM hM f 0
          (!₂[(0 : ℝ), 0 - 1] : EuclideanSpace ℝ (Fin 2)) =
        (L.trans R) (∫ x, gR x) := by
    rw [hpt01, hR_side]
  rw [hL_side, hR_side'] at hcontra
  have hint_eq := (L.trans R).injective hcontra
  have hgL_cont : Continuous gL :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2)).smul
      (continuous_exp_smul_quatJ_snd.mul (oddQuatWindowSchwartz.continuous.comp
        (continuous_const.sub continuous_id)).star)
  have hgR_cont : Continuous gR :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2)).smul
      ((oddQuatWindowSchwartz.continuous.comp
        (continuous_const.sub continuous_id)).star.mul continuous_exp_smul_quatJ_snd)
  have hgL_int : Integrable gL volume := by
    refine (integrable_mul_star_sub_of_memLp
        (fS.memLp 2) (oddQuatWindowSchwartz.memLp 2) 0).norm.mono'
      hgL_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [gL]
    rw [norm_smul, norm_mul (NormedSpace.exp _), norm_exp_smul_quatJ, one_mul,
      show ‖x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2)‖ = ‖f x‖ by
        rw [hf_apply, norm_coe],
      norm_mul]
  have hgR_int : Integrable gR volume := by
    refine (integrable_mul_star_sub_of_memLp
        (fS.memLp 2) (oddQuatWindowSchwartz.memLp 2) 0).norm.mono'
      hgR_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp only [gR]
    rw [norm_smul, norm_mul (star (ψ (0 - x))), norm_exp_smul_quatJ, mul_one,
      show ‖x 1 * Real.sin (x 1) * Real.exp (-Real.pi * ‖x‖ ^ 2)‖ = ‖f x‖ by
        rw [hf_apply, norm_coe],
      norm_mul]
  have hdiff_zero : ∫ x : EuclideanSpace ℝ (Fin 2), imKQuatCLM (gR x - gL x) = 0 := by
    have hcomm := imKQuatCLM.integral_comp_comm (hgR_int.sub hgL_int)
    dsimp only [Pi.sub_apply] at hcomm
    rw [hcomm, integral_sub hgR_int hgL_int, hint_eq, sub_self, map_zero]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    2 * x 1 ^ 2 * Real.sin (x 1) ^ 2 * Real.exp (-2 * Real.pi * ‖x‖ ^ 2)
  have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ imKQuatCLM (gR x - gL x)) = φ := by
    funext x
    rw [imKQuatCLM_apply]
    dsimp only [gR, gL, φ]
    have hstar : star (ψ (0 - x)) =
        (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) + (x 1 * Real.exp (-Real.pi * ‖x‖ ^ 2)) • quatI := by
      dsimp only [ψ]
      rw [zero_sub, star_oddQuatWindowSchwartz_neg x]
    have hcomm_diff :
        star (ψ (0 - x)) * NormedSpace.exp (x 1 • quatJ) -
          NormedSpace.exp (x 1 • quatJ) * star (ψ (0 - x)) =
          (x 1 * Real.exp (-Real.pi * ‖x‖ ^ 2) * (2 * Real.sin (x 1))) • quatK := by
      rw [hstar, add_mul, mul_add, coe_mul_eq_smul, mul_coe_eq_smul, add_sub_add_left_eq_sub,
        smul_mul_assoc, mul_smul_comm, ← smul_sub,
        quatI_mul_exp_quatJ_sub_exp_quatJ_mul_quatI, smul_smul]
    have hexp2 : Real.exp (-Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) =
        Real.exp (-2 * Real.pi * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← smul_sub, hcomm_diff, smul_smul, imK_smul, imK_quatK, smul_eq_mul, mul_one]
    linear_combination 2 * x 1 ^ 2 * Real.sin (x 1) ^ 2 * hexp2
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_int : Integrable φ volume := by
    rw [← hpt]; exact imKQuatCLM.integrable_comp (hgR_int.sub hgL_int)
  have hφ_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), φ x := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ by dsimp only [φ]; positivity) hφ_int]
    refine (isOpen_ne_fun hφ_cont continuous_const).measure_pos volume ⟨p₁, ?_⟩
    change 2 * p₁ 1 ^ 2 * Real.sin (p₁ 1) ^ 2 * Real.exp (-2 * Real.pi * ‖p₁‖ ^ 2) ≠ 0
    rw [hp1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 one_ne_zero))
      (pow_ne_zero 2 hsin1.ne')) (Real.exp_pos _).ne'
  rw [hpt] at hdiff_zero
  linarith

end Papers.arxiv_2110_02170
