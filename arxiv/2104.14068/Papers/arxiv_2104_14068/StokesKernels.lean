module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.StokesBalance

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Sphere Cauchy Stress, Flux, Force, and Torque of Stokeslet, Rotlet, and Stresslet

Computes exact Cauchy normal tractions, spherical boundary fluxes, net hydrodynamic forces, and
net hydrodynamic torques for the 3D Stokeslet (`stokesletKernel`), rotlet (`rotletKernel`),
stresslet (`stressletKernel`), and particle completion flow (`particleCompletionV`) on any sphere
centered at the singularity (`arXiv:2104.14068v1`, Section 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set TauCeti
open TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def cross3CLM_sk (q : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 q
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right q a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c q a }

private lemma cross3CLM_sk_apply (q v : ℝ³) : cross3CLM_sk q v = cross3 q v := rfl

private lemma integrable_toSphere_of_continuous_sk {F : Type*} [NormedAddCommGroup F]
    {f : S² → F} (hf : Continuous f) : Integrable f (volume : Measure ℝ³).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma cauchyStress_comp_sub_const {u₀ : ℝ³ → ℝ³} {p₀ : ℝ³ → ℝ} {y x : ℝ³}
    (hu : DifferentiableAt ℝ u₀ (x - y)) :
    cauchyStress 1 (fun w ↦ u₀ (w - y)) (fun w ↦ p₀ (w - y)) x =
      cauchyStress 1 u₀ p₀ (x - y) := by
  have hsub : HasFDerivAt (fun w : ℝ³ ↦ w - y) (ContinuousLinearMap.id ℝ ℝ³) x :=
    ((hasFDerivAt_id x).sub (hasFDerivAt_const y x)).congr_fderiv (by ext w; simp)
  have hfd : fderiv ℝ (fun w ↦ u₀ (w - y)) x = fderiv ℝ u₀ (x - y) := by
    change fderiv ℝ (u₀ ∘ fun w ↦ w - y) x = fderiv ℝ u₀ (x - y)
    rw [(hu.hasFDerivAt.comp x hsub).fderiv, ContinuousLinearMap.comp_id]
  ext v
  rw [cauchyStress_apply, cauchyStress_apply, hfd]

private lemma inner_cauchyStress_apply_sk {ν : ℝ} {u : ℝ³ → ℝ³} {p : ℝ³ → ℝ} {x v w : ℝ³} :
    ⟪cauchyStress ν u p x v, w⟫_ℝ =
      -(p x * ⟪v, w⟫_ℝ) + ν * (⟪fderiv ℝ u x v, w⟫_ℝ + ⟪v, fderiv ℝ u x w⟫_ℝ) := by
  rw [cauchyStress_apply, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left]

/-! ### Kernel Cauchy Stress Evaluations and Sphere Flux/Force/Torque -/

section KernelStressAndMoments

private lemma hasFDerivAt_stokesletVel_sk {f w : ℝ³} (hw : w ≠ 0) :
    HasFDerivAt (stokesletVel 3 1 f)
      ((8 * Real.pi)⁻¹ • ((((-1 : ℝ) * ‖w‖ ^ (-3 : ℝ)) • innerSL ℝ w).smulRight f +
        ((‖w‖ ^ (-3 : ℝ) * ⟪w, f⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³ +
          (((-3 * ‖w‖ ^ (-5 : ℝ) * ⟪w, f⟫_ℝ) • innerSL ℝ w +
            ‖w‖ ^ (-3 : ℝ) • innerSL ℝ f)).smulRight w))) w := by
  have h1 : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ) • f)
      ((((-1 : ℝ) * ‖w‖ ^ (-3 : ℝ)) • innerSL ℝ w).smulRight f) w := by
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hw).smul_const f).congr_fderiv ?_
    ext a; simp [show (-1 : ℝ) - 2 = -3 by norm_num]
  have hin : HasFDerivAt (fun y : ℝ³ ↦ ⟪y, f⟫_ℝ) (innerSL ℝ f) w := by
    have heq : (fun y : ℝ³ ↦ ⟪y, f⟫_ℝ) = fun y ↦ ⟪f, y⟫_ℝ := funext fun y ↦ real_inner_comm _ _
    rw [heq]; exact (innerSL ℝ f).hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ³ ↦ (‖y‖ ^ (-3 : ℝ) * ⟪y, f⟫_ℝ) • y)
      ((‖w‖ ^ (-3 : ℝ) * ⟪w, f⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³ +
        (((-3 * ‖w‖ ^ (-5 : ℝ) * ⟪w, f⟫_ℝ) • innerSL ℝ w +
          ‖w‖ ^ (-3 : ℝ) • innerSL ℝ f)).smulRight w) w := by
    refine (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hw).mul hin).smul
      (hasFDerivAt_id w)).congr_fderiv ?_
    ext a i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, Pi.mul_apply, smul_eq_mul, id_eq,
      show (-3 : ℝ) - 2 = -5 by norm_num, PiLp.add_apply, PiLp.smul_apply]
    ring
  have hsum : stokesletVel 3 1 f = (8 * Real.pi)⁻¹ •
      ((fun y : ℝ³ ↦ ‖y‖ ^ (-1 : ℝ) • f) + fun y : ℝ³ ↦ (‖y‖ ^ (-3 : ℝ) * ⟪y, f⟫_ℝ) • y) := by
    ext y i
    rw [TauCeti.PDE.stokesletVel_three, mul_one]
    simp only [Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      Real.rpow_neg_one]
  rw [hsum]
  exact (h1.add h2).const_smul (8 * Real.pi)⁻¹

/-- Normal Cauchy traction of the 3D Stokeslet `stokesletKernel · y f` on `S(y, R)`:
`cauchyStress 1 (stokeslet · y f) (stokesletPress 3 f (· - y)) (y + R • z) z =`
`-(3 / (4π R²)) ⟪z, f⟫ z`. -/
theorem stokeslet_cauchyStress_normal (y f : ℝ³) {R : ℝ} (hR : 0 < R) (z : S²) :
    cauchyStress 1 (fun x ↦ stokesletKernel x y f)
        (fun x ↦ stokesletPress 3 f (x - y)) (y + R • (z : ℝ³)) (z : ℝ³) =
      -(3 / (4 * Real.pi * R ^ 2)) • (⟪(z : ℝ³), f⟫_ℝ • (z : ℝ³)) := by
  have heq : (fun x ↦ stokesletKernel x y f) = fun x ↦ stokesletVel 3 1 f (x - y) :=
    funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x y f
  rw [heq]
  have hnz : R • (z : ℝ³) ≠ 0 := smul_ne_zero hR.ne' (by
    intro h; have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn)
  have hhd := hasFDerivAt_stokesletVel_sk (f := f) hnz
  have hcs := cauchyStress_comp_sub_const (p₀ := stokesletPress 3 f) (y := y)
    (x := y + R • (z : ℝ³)) (by simpa [add_sub_cancel_left] using hhd.differentiableAt)
  rw [add_sub_cancel_left] at hcs
  rw [hcs]
  have hnRz : ‖R • (z : ℝ³)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere z, mul_one]
  have hrp : ∀ k : ℕ, ‖R • (z : ℝ³)‖ ^ (-(k : ℝ)) = (R ^ k)⁻¹ := fun k ↦ by
    rw [hnRz, Real.rpow_neg hR.le, Real.rpow_natCast]
  have hfd_eval : ∀ a : ℝ³, fderiv ℝ (stokesletVel 3 1 f) (R • (z : ℝ³)) a =
      (8 * Real.pi * R ^ 2)⁻¹ • (-(⟪(z : ℝ³), a⟫_ℝ • f) +
        (-3 * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), f⟫_ℝ + ⟪a, f⟫_ℝ) • (z : ℝ³) +
        ⟪(z : ℝ³), f⟫_ℝ • a) := fun a ↦ by
    rw [hhd.fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply,
      show (-3 : ℝ) = -(3 : ℕ) by norm_num, show (-5 : ℝ) = -(5 : ℕ) by norm_num, hrp 3, hrp 5]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      show ⟪R • (z : ℝ³), a⟫_ℝ = R * ⟪(z : ℝ³), a⟫_ℝ from real_inner_smul_left _ _ _,
      show ⟪R • (z : ℝ³), f⟫_ℝ = R * ⟪(z : ℝ³), f⟫_ℝ from real_inner_smul_left _ _ _,
      show ⟪f, a⟫_ℝ = ⟪a, f⟫_ℝ from real_inner_comm _ _]
    field_simp [hR.ne']; ring
  have hpval : stokesletPress 3 f (R • (z : ℝ³)) =
      (4 * Real.pi * R ^ 2)⁻¹ * ⟪(z : ℝ³), f⟫_ℝ := by
    rw [TauCeti.PDE.stokesletPress_three, show (-3 : ℝ) = -(3 : ℕ) by norm_num, hrp 3,
      real_inner_smul_left]
    field_simp [hR.ne']
  refine ext_inner_right ℝ fun b ↦ ?_
  rw [inner_cauchyStress_apply_sk, hpval, hfd_eval (z : ℝ³), hfd_eval b]
  have hz1 : ⟪(z : ℝ³), (z : ℝ³)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
  have hcomm_fb : ⟪f, b⟫_ℝ = ⟪b, f⟫_ℝ := real_inner_comm _ _
  simp only [one_mul, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hz1, hcomm_fb]
  field_simp [hR.ne', Real.pi_ne_zero]; ring

private lemma hasFDerivAt_rotletKernel_sk {q w : ℝ³} (hw : w ≠ 0) :
    HasFDerivAt (fun x ↦ rotletKernel x 0 q)
      ((8 * Real.pi)⁻¹ •
        (((-3 * ‖w‖ ^ (-5 : ℝ)) • innerSL ℝ w).smulRight (cross3 q w) +
          ‖w‖ ^ (-3 : ℝ) • cross3CLM_sk q)) w := by
  have heq : (fun x ↦ rotletKernel x 0 q) =
      fun x ↦ (8 * Real.pi)⁻¹ • (‖x‖ ^ (-3 : ℝ) • cross3CLM_sk q x) := funext fun x ↦ by
    simp [rotletKernel_def, cross3CLM_sk]
  rw [heq]
  have hr : HasFDerivAt (fun x : ℝ³ ↦ ‖x‖ ^ (-3 : ℝ))
      ((-3 * ‖w‖ ^ (-5 : ℝ)) • innerSL ℝ w) w := by
    simpa [show (-3 : ℝ) - 2 = -5 by norm_num] using
      TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hw
  refine (((hr.smul (cross3CLM_sk q).hasFDerivAt).const_smul
    (8 * Real.pi)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext a i
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross3CLM_sk_apply]
  ring

/-- Normal Cauchy traction of the 3D rotlet `rotletKernel · y q` on `S(y, R)`:
`cauchyStress 1 (rotletKernel · y q) 0 (y + R • z) z = -(3 / (8π R³)) (q × z)`. -/
theorem rotlet_cauchyStress_normal (y q : ℝ³) {R : ℝ} (hR : 0 < R) (z : S²) :
    cauchyStress 1 (fun x ↦ rotletKernel x y q) 0 (y + R • (z : ℝ³)) (z : ℝ³) =
      -(3 / (8 * Real.pi * R ^ 3)) • cross3 q (z : ℝ³) := by
  have heq : (fun x ↦ rotletKernel x y q) = fun x ↦ rotletKernel (x - y) 0 q := by
    ext x; simp [rotletKernel_def]
  rw [heq]
  have hnz : R • (z : ℝ³) ≠ 0 := smul_ne_zero hR.ne' (by
    intro h; have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn)
  have hhd := hasFDerivAt_rotletKernel_sk (q := q) hnz
  have hcs := cauchyStress_comp_sub_const (p₀ := (0 : ℝ³ → ℝ)) (y := y)
    (x := y + R • (z : ℝ³)) (by simpa [add_sub_cancel_left] using hhd.differentiableAt)
  rw [add_sub_cancel_left] at hcs
  change cauchyStress 1 (fun w ↦ rotletKernel (w - y) 0 q) (fun w ↦ (0 : ℝ³ → ℝ) (w - y))
      (y + R • (z : ℝ³)) (z : ℝ³) = _
  rw [hcs]
  have hnRz : ‖R • (z : ℝ³)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_eq_of_mem_sphere z, mul_one]
  have hrp : ∀ k : ℕ, ‖R • (z : ℝ³)‖ ^ (-(k : ℝ)) = (R ^ k)⁻¹ := fun k ↦ by
    rw [hnRz, Real.rpow_neg hR.le, Real.rpow_natCast]
  have hfd_eval : ∀ a : ℝ³, fderiv ℝ (fun x ↦ rotletKernel x 0 q) (R • (z : ℝ³)) a =
      (8 * Real.pi * R ^ 3)⁻¹ •
        (((-3 : ℝ) * ⟪(z : ℝ³), a⟫_ℝ) • cross3 q (z : ℝ³) + cross3 q a) :=
    fun a ↦ by
      rw [hhd.fderiv]
      simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        show (-3 : ℝ) = -(3 : ℕ) by norm_num, show (-5 : ℝ) = -(5 : ℕ) by norm_num, hrp 3, hrp 5,
        show cross3 q (R • (z : ℝ³)) = R • cross3 q (z : ℝ³) from
          InnerProductGeometry.cross3_smul_right R q (z : ℝ³),
        show ⟪R • (z : ℝ³), a⟫_ℝ = R * ⟪(z : ℝ³), a⟫_ℝ from real_inner_smul_left _ _ _]
      change (8 * Real.pi)⁻¹ • ((-3 * (R ^ 5)⁻¹ * (R * ⟪(z : ℝ³), a⟫_ℝ)) • (R • cross3 q (z : ℝ³)) +
          (R ^ 3)⁻¹ • cross3 q a) = _
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hR.ne']; ring
  refine ext_inner_right ℝ fun b ↦ ?_
  rw [inner_cauchyStress_apply_sk, Pi.zero_apply, zero_mul, neg_zero, zero_add,
    hfd_eval (z : ℝ³), hfd_eval b]
  have hz1 : ⟪(z : ℝ³), (z : ℝ³)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
  have hzz : ⟪(z : ℝ³), cross3 q (z : ℝ³)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact InnerProductGeometry.inner_cross3_right_self q (z : ℝ³)
  have hzb : ⟪(z : ℝ³), cross3 q b⟫_ℝ = -⟪cross3 q (z : ℝ³), b⟫_ℝ := by
    rw [← inner_cross3_swap, InnerProductGeometry.cross3_anticomm (z : ℝ³) q, inner_neg_left]
  simp only [one_mul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hz1, hzz, hzb]
  field_simp [hR.ne', Real.pi_ne_zero]; ring

private lemma hasFDerivAt_stressletKernel_sk {a b w : ℝ³} (hw : w ≠ 0) :
    HasFDerivAt (fun x ↦ stressletKernel x 0 a b)
      (-(3 / (4 * Real.pi)) •
        ((‖w‖ ^ (-5 : ℝ) * ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ) • ContinuousLinearMap.id ℝ ℝ³ +
          (((-5 * ‖w‖ ^ (-7 : ℝ) * ⟪w, a⟫_ℝ * ⟪w, b⟫_ℝ) • innerSL ℝ w +
            (‖w‖ ^ (-5 : ℝ) * ⟪w, b⟫_ℝ) • innerSL ℝ a +
            (‖w‖ ^ (-5 : ℝ) * ⟪w, a⟫_ℝ) • innerSL ℝ b)).smulRight w)) w := by
  have heq : (fun x ↦ stressletKernel x 0 a b) =
      fun x ↦ (-(3 / (4 * Real.pi))) •
        (((‖x‖ ^ (-5 : ℝ) * ⟪x, a⟫_ℝ) * ⟪x, b⟫_ℝ) • x) := funext fun x ↦ by
    simp only [stressletKernel_def, sub_zero, smul_smul]; ring_nf
  rw [heq]
  have ha : HasFDerivAt (fun x : ℝ³ ↦ ⟪x, a⟫_ℝ) (innerSL ℝ a) w := by
    have h : (fun x : ℝ³ ↦ ⟪x, a⟫_ℝ) = fun x ↦ ⟪a, x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
    rw [h]; exact (innerSL ℝ a).hasFDerivAt
  have hb : HasFDerivAt (fun x : ℝ³ ↦ ⟪x, b⟫_ℝ) (innerSL ℝ b) w := by
    have h : (fun x : ℝ³ ↦ ⟪x, b⟫_ℝ) = fun x ↦ ⟪b, x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
    rw [h]; exact (innerSL ℝ b).hasFDerivAt
  have hn : HasFDerivAt (fun x : ℝ³ ↦ ‖x‖ ^ (-5 : ℝ))
      ((-5 * ‖w‖ ^ (-7 : ℝ)) • innerSL ℝ w) w := by
    simpa [show (-5 : ℝ) - 2 = -7 by norm_num] using
      TauCeti.hasFDerivAt_norm_rpow_of_ne (-5 : ℝ) hw
  refine (((((hn.mul ha).mul hb).smul (hasFDerivAt_id w)).const_smul
      (-(3 / (4 * Real.pi))))).congr_fderiv ?_
  ext h i
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Pi.mul_apply, id_eq,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    show ⟪w, h⟫_ℝ = ⟪h, w⟫_ℝ from real_inner_comm _ _,
    show ⟪a, h⟫_ℝ = ⟪h, a⟫_ℝ from real_inner_comm _ _,
    show ⟪b, h⟫_ℝ = ⟪h, b⟫_ℝ from real_inner_comm _ _]
  ring

/-- Normal Cauchy traction of the 3D stresslet `stressletKernel · y a b` on `S(y, ε)`:
`cauchyStress 1 (stresslet · y a b) (stressletPress · y a b) (y + ε z) z =`
`(4π ε³)⁻¹ ((24 ⟪z, a⟫ ⟪z, b⟫ - 2 ⟪a, b⟫) z - 3 ⟪z, b⟫ a - 3 ⟪z, a⟫ b)`. -/
theorem stresslet_cauchyStress_normal (y a b : ℝ³) {ε : ℝ} (hε : 0 < ε) (z : S²) :
    cauchyStress 1 (fun x ↦ stressletKernel x y a b) (fun x ↦ stressletPress x y a b)
        (y + ε • (z : ℝ³)) (z : ℝ³) =
      (4 * Real.pi * ε ^ 3)⁻¹ •
        ((24 * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ - 2 * ⟪a, b⟫_ℝ) • (z : ℝ³) -
          (3 * ⟪(z : ℝ³), b⟫_ℝ) • a - (3 * ⟪(z : ℝ³), a⟫_ℝ) • b) := by
  have heq_u : (fun x ↦ stressletKernel x y a b) = fun x ↦ stressletKernel (x - y) 0 a b := by
    ext x; simp [stressletKernel_def]
  have heq_p : (fun x ↦ stressletPress x y a b) = fun x ↦ stressletPress (x - y) 0 a b := by
    ext x; simp [stressletPress_def]
  rw [heq_u, heq_p]
  have hnz : ε • (z : ℝ³) ≠ 0 := smul_ne_zero hε.ne' (by
    intro h; have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn)
  have hhd := hasFDerivAt_stressletKernel_sk (a := a) (b := b) hnz
  have hcs := cauchyStress_comp_sub_const (p₀ := fun w ↦ stressletPress w 0 a b) (y := y)
    (x := y + ε • (z : ℝ³)) (by simpa [add_sub_cancel_left] using hhd.differentiableAt)
  rw [add_sub_cancel_left] at hcs
  rw [hcs]
  have hnεz : ‖ε • (z : ℝ³)‖ = ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, norm_eq_of_mem_sphere z, mul_one]
  have hrp : ∀ k : ℕ, ‖ε • (z : ℝ³)‖ ^ (-(k : ℝ)) = (ε ^ k)⁻¹ := fun k ↦ by
    rw [hnεz, Real.rpow_neg hε.le, Real.rpow_natCast]
  have hfd_eval : ∀ h : ℝ³, fderiv ℝ (fun w ↦ stressletKernel w 0 a b) (ε • (z : ℝ³)) h =
      -(3 / (4 * Real.pi * ε ^ 3)) • ((⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ) • h +
        (-5 * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ * ⟪(z : ℝ³), h⟫_ℝ +
          ⟪(z : ℝ³), b⟫_ℝ * ⟪a, h⟫_ℝ + ⟪(z : ℝ³), a⟫_ℝ * ⟪b, h⟫_ℝ) • (z : ℝ³)) := fun h ↦ by
    rw [hhd.fderiv]
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply,
      show (-5 : ℝ) = -(5 : ℕ) by norm_num, show (-7 : ℝ) = -(7 : ℕ) by norm_num, hrp 5, hrp 7,
      show ⟪ε • (z : ℝ³), a⟫_ℝ = ε * ⟪(z : ℝ³), a⟫_ℝ from real_inner_smul_left _ _ _,
      show ⟪ε • (z : ℝ³), b⟫_ℝ = ε * ⟪(z : ℝ³), b⟫_ℝ from real_inner_smul_left _ _ _,
      show ⟪ε • (z : ℝ³), h⟫_ℝ = ε * ⟪(z : ℝ³), h⟫_ℝ from real_inner_smul_left _ _ _]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hε.ne']
  have hpval : stressletPress (ε • (z : ℝ³)) 0 a b =
      -(2 * Real.pi * ε ^ 3)⁻¹ *
        (3 * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ - ⟪a, b⟫_ℝ) := by
    rw [stressletPress_def, sub_zero, show (-5 : ℝ) = -(5 : ℕ) by norm_num,
      show (-3 : ℝ) = -(3 : ℕ) by norm_num, hrp 5, hrp 3,
      show ⟪ε • (z : ℝ³), a⟫_ℝ = ε * ⟪(z : ℝ³), a⟫_ℝ from real_inner_smul_left _ _ _,
      show ⟪ε • (z : ℝ³), b⟫_ℝ = ε * ⟪(z : ℝ³), b⟫_ℝ from real_inner_smul_left _ _ _]
    field_simp [hε.ne', Real.pi_ne_zero]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_cauchyStress_apply_sk, hpval, hfd_eval (z : ℝ³), hfd_eval v]
  have hz1 : ⟪(z : ℝ³), (z : ℝ³)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
  have haz : ⟪a, (z : ℝ³)⟫_ℝ = ⟪(z : ℝ³), a⟫_ℝ := real_inner_comm _ _
  have hbz : ⟪b, (z : ℝ³)⟫_ℝ = ⟪(z : ℝ³), b⟫_ℝ := real_inner_comm _ _
  simp only [one_mul, inner_add_left, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, hz1, haz, hbz]
  field_simp [hε.ne', Real.pi_ne_zero]; ring

/-- Velocity flux of `stokesletKernel · y f` across any centered sphere `S(y, R')` vanishes. -/
theorem sphereIntegral_stokeslet_inner_normal (y f : ℝ³) {R' : ℝ} (hR' : 0 < R') :
    sphereIntegral y R' (fun x ↦ ⟪stokesletKernel x y f, particleNormal y R' x⟫_ℝ) = 0 := by
  rw [sphereIntegral_def, smul_eq_mul]
  have hpt : ∀ z : S²,
      ⟪stokesletKernel (y + R' • (z : ℝ³)) y f, particleNormal y R' (y + R' • (z : ℝ³))⟫_ℝ =
        (4 * Real.pi * R')⁻¹ * ⟪(z : ℝ³), f⟫_ℝ := fun z ↦ by
    rw [stokesletKernel_apply_eq_stokesletVel, TauCeti.PDE.stokesletVel_three, mul_one,
      add_sub_cancel_left, particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne',
      norm_smul, Real.norm_of_nonneg hR'.le, norm_eq_of_mem_sphere z, mul_one,
      real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere z, one_pow,
      Real.rpow_neg hR'.le, Real.rpow_ofNat, real_inner_comm f (z : ℝ³)]
    field_simp [hR'.ne', Real.pi_ne_zero]; ring
  simp_rw [hpt]
  have hodd : ∀ z : ℝ³, (4 * Real.pi * R')⁻¹ * ⟪-z, f⟫_ℝ =
      -((4 * Real.pi * R')⁻¹ * ⟪z, f⟫_ℝ) := fun z ↦ by rw [inner_neg_left, mul_neg]
  have h0 := integral_toSphere_odd_eq_zero (f := fun z : ℝ³ ↦ (4 * Real.pi * R')⁻¹ * ⟪z, f⟫_ℝ) hodd
  rw [h0, mul_zero]

/-- Velocity flux of `rotletKernel · y q` across any centered sphere `S(y, R')` vanishes. -/
theorem sphereIntegral_rotlet_inner_normal (y q : ℝ³) {R' : ℝ} (hR' : 0 < R') :
    sphereIntegral y R' (fun x ↦ ⟪rotletKernel x y q, particleNormal y R' x⟫_ℝ) = 0 := by
  rw [sphereIntegral_def, smul_eq_mul]
  have hpt : ∀ z : S²,
      ⟪rotletKernel (y + R' • (z : ℝ³)) y q, particleNormal y R' (y + R' • (z : ℝ³))⟫_ℝ = 0 :=
    fun z ↦ by
      rw [rotletKernel_def, particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne',
        real_inner_smul_left, real_inner_smul_left, InnerProductGeometry.cross3_smul_right,
        real_inner_smul_left, InnerProductGeometry.inner_cross3_right_self, mul_zero, mul_zero,
        mul_zero]
  simp_rw [hpt, integral_zero, mul_zero]

/-- Velocity flux of `stressletKernel · y a b` across any centered sphere `S(y, ε)` equals
`-⟪a, b⟫`. -/
theorem sphereIntegral_stresslet_inner_normal (y a b : ℝ³) {ε : ℝ} (hε : 0 < ε) :
    sphereIntegral y ε (fun x ↦ ⟪stressletKernel x y a b, particleNormal y ε x⟫_ℝ) =
      -⟪a, b⟫_ℝ := by
  rw [sphereIntegral_def, smul_eq_mul]
  have hpt : ∀ z : S²,
      ⟪stressletKernel (y + ε • (z : ℝ³)) y a b, particleNormal y ε (y + ε • (z : ℝ³))⟫_ℝ =
        -(3 / (4 * Real.pi * ε ^ 2)) * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ := fun z ↦ by
    rw [stressletKernel_def, particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hε.ne',
      norm_smul, Real.norm_of_nonneg hε.le, norm_eq_of_mem_sphere z, mul_one,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow, mul_one,
      Real.rpow_neg hε.le, Real.rpow_ofNat]
    field_simp [hε.ne', Real.pi_ne_zero]
  simp_rw [hpt]
  have hcont : Continuous fun z : S² ↦ ⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³) := by fun_prop
  have hint := integrable_toSphere_of_continuous_sk hcont
  have hcomm := ((innerSL ℝ b).integral_comp_comm hint).symm
  simp only [innerSL_apply_apply] at hcomm
  have hrew : (fun z : S² ↦ -(3 / (4 * Real.pi * ε ^ 2)) * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ) =
      fun z : S² ↦ -(3 / (4 * Real.pi * ε ^ 2)) * ⟪b, ⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³)⟫_ℝ :=
    funext fun z ↦ by rw [real_inner_smul_right, real_inner_comm b (z : ℝ³)]; ring
  rw [hrew, integral_const_mul, ← hcomm, integral_toSphere_inner_self, real_inner_smul_right,
    real_inner_comm b a]
  field_simp [hε.ne', Real.pi_ne_zero]

/-- Net force of the Stokeslet `stokesletKernel · y f` across `S(y, R')` equals `-f`. -/
theorem netForce_stokeslet_sphere (y f : ℝ³) {R' : ℝ} (hR' : 0 < R') :
    netForce (cauchyStress 1 (fun x ↦ stokesletKernel x y f) (fun x ↦ stokesletPress 3 f (x - y)))
        y R' = -f := by
  rw [netForce_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cauchyStress 1 (fun x ↦ stokesletKernel x y f) (fun x ↦ stokesletPress 3 f (x - y))
          (y + R' • (z : ℝ³)) (particleNormal y R' (y + R' • (z : ℝ³))) =
        -(3 / (4 * Real.pi * R' ^ 2)) • (⟪(z : ℝ³), f⟫_ℝ • (z : ℝ³)) := fun z ↦ by
    rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
    exact stokeslet_cauchyStress_normal y f hR' z
  simp_rw [hpt, integral_smul, integral_toSphere_inner_self, smul_smul]
  rw [show R' ^ 2 * (-(3 / (4 * Real.pi * R' ^ 2)) * (4 * Real.pi / 3)) = -1 by
    field_simp [hR'.ne', Real.pi_ne_zero], neg_one_smul]

/-- Net torque of the Stokeslet `stokesletKernel · y f` about `y` across `S(y, R')` vanishes. -/
theorem netTorque_stokeslet_sphere (y f : ℝ³) {R' : ℝ} (hR' : 0 < R') :
    netTorque (cauchyStress 1 (fun x ↦ stokesletKernel x y f)
        (fun x ↦ stokesletPress 3 f (x - y))) y R' = 0 := by
  rw [netTorque_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cross3 ((y + R' • (z : ℝ³)) - y)
          (cauchyStress 1 (fun x ↦ stokesletKernel x y f) (fun x ↦ stokesletPress 3 f (x - y))
            (y + R' • (z : ℝ³)) (particleNormal y R' (y + R' • (z : ℝ³)))) = 0 := fun z ↦ by
    rw [add_sub_cancel_left, particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne',
      stokeslet_cauchyStress_normal y f hR' z, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_left,
      InnerProductGeometry.cross3_self (z : ℝ³), smul_zero, smul_zero, smul_zero]
  simp_rw [hpt, integral_zero, smul_zero]

/-- Net force of the rotlet `rotletKernel · y q` across `S(y, R')` vanishes. -/
theorem netForce_rotlet_sphere (y q : ℝ³) {R' : ℝ} (hR' : 0 < R') :
    netForce (cauchyStress 1 (fun x ↦ rotletKernel x y q) 0) y R' = 0 := by
  rw [netForce_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cauchyStress 1 (fun x ↦ rotletKernel x y q) 0 (y + R' • (z : ℝ³))
          (particleNormal y R' (y + R' • (z : ℝ³))) =
        -(3 / (8 * Real.pi * R' ^ 3)) • cross3 q (z : ℝ³) := fun z ↦ by
    rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
    exact rotlet_cauchyStress_normal y q hR' z
  simp_rw [hpt]
  have hodd : ∀ z : ℝ³, -(3 / (8 * Real.pi * R' ^ 3)) • cross3 q (-z) =
      -(-(3 / (8 * Real.pi * R' ^ 3)) • cross3 q z) := fun z ↦ by
    rw [InnerProductGeometry.cross3_neg_right, smul_neg]
  have h0 := integral_toSphere_odd_eq_zero
    (f := fun z : ℝ³ ↦ -(3 / (8 * Real.pi * R' ^ 3)) • cross3 q z) hodd
  rw [h0, smul_zero]

/-- Net torque of the rotlet `rotletKernel · y q` about `y` across `S(y, R')` equals `-q`. -/
theorem netTorque_rotlet_sphere (y q : ℝ³) {R' : ℝ} (hR' : 0 < R') :
    netTorque (cauchyStress 1 (fun x ↦ rotletKernel x y q) 0) y R' = -q := by
  rw [netTorque_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cross3 ((y + R' • (z : ℝ³)) - y)
          (cauchyStress 1 (fun x ↦ rotletKernel x y q) 0 (y + R' • (z : ℝ³))
            (particleNormal y R' (y + R' • (z : ℝ³)))) =
        -(3 / (8 * Real.pi * R' ^ 2)) • (q - ⟪(z : ℝ³), q⟫_ℝ • (z : ℝ³)) := fun z ↦ by
    rw [add_sub_cancel_left, particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne',
      rotlet_cauchyStress_normal y q hR' z, InnerProductGeometry.cross3_smul_left,
      InnerProductGeometry.cross3_smul_right, cross3_cross3_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere z, one_pow, one_smul, smul_smul]
    congr 1; field_simp [hR'.ne', Real.pi_ne_zero]
  simp_rw [hpt, integral_smul]
  have hi1 : Integrable (fun _ : S² ↦ q) (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_sk continuous_const
  have hi2 : Integrable (fun z : S² ↦ ⟪(z : ℝ³), q⟫_ℝ • (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_sk (by fun_prop)
  rw [integral_sub hi1 hi2, integral_const, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three,
    integral_toSphere_inner_self, ← sub_smul, smul_smul, smul_smul, mul_assoc (R' ^ 2)]
  rw [show R' ^ 2 * (-(3 / (8 * Real.pi * R' ^ 2)) * (4 * Real.pi - 4 * Real.pi / 3)) = -1 by
    field_simp [hR'.ne', Real.pi_ne_zero]; ring, neg_one_smul]

/-- Net force of `stressletKernel · y a b` across `S(y, ε)` vanishes. -/
theorem netForce_stresslet_sphere (y a b : ℝ³) {ε : ℝ} (hε : 0 < ε) :
    netForce (cauchyStress 1 (fun x ↦ stressletKernel x y a b) (fun x ↦ stressletPress x y a b))
        y ε = 0 := by
  rw [netForce_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cauchyStress 1 (fun x ↦ stressletKernel x y a b) (fun x ↦ stressletPress x y a b)
          (y + ε • (z : ℝ³)) (particleNormal y ε (y + ε • (z : ℝ³))) =
        (4 * Real.pi * ε ^ 3)⁻¹ •
          ((24 * ⟪(z : ℝ³), a⟫_ℝ * ⟪(z : ℝ³), b⟫_ℝ - 2 * ⟪a, b⟫_ℝ) • (z : ℝ³) -
            (3 * ⟪(z : ℝ³), b⟫_ℝ) • a - (3 * ⟪(z : ℝ³), a⟫_ℝ) • b) := fun z ↦ by
    rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hε.ne']
    exact stresslet_cauchyStress_normal y a b hε z
  simp_rw [hpt]
  have hodd : ∀ z : ℝ³,
      (4 * Real.pi * ε ^ 3)⁻¹ • ((24 * ⟪-z, a⟫_ℝ * ⟪-z, b⟫_ℝ - 2 * ⟪a, b⟫_ℝ) • (-z) -
          (3 * ⟪-z, b⟫_ℝ) • a - (3 * ⟪-z, a⟫_ℝ) • b) =
        -((4 * Real.pi * ε ^ 3)⁻¹ • ((24 * ⟪z, a⟫_ℝ * ⟪z, b⟫_ℝ - 2 * ⟪a, b⟫_ℝ) • z -
          (3 * ⟪z, b⟫_ℝ) • a - (3 * ⟪z, a⟫_ℝ) • b)) := fun z ↦ by
    simp only [inner_neg_left, neg_mul, mul_neg, neg_neg, smul_neg]
    module
  have h0 := integral_toSphere_odd_eq_zero (f := fun z : ℝ³ ↦ (4 * Real.pi * ε ^ 3)⁻¹ •
    ((24 * ⟪z, a⟫_ℝ * ⟪z, b⟫_ℝ - 2 * ⟪a, b⟫_ℝ) • z -
      (3 * ⟪z, b⟫_ℝ) • a - (3 * ⟪z, a⟫_ℝ) • b)) hodd
  rw [h0, smul_zero]

/-- Net torque of `stressletKernel · y a b` about `y` across `S(y, ε)` vanishes. -/
theorem netTorque_stresslet_sphere (y a b : ℝ³) {ε : ℝ} (hε : 0 < ε) :
    netTorque (cauchyStress 1 (fun x ↦ stressletKernel x y a b) (fun x ↦ stressletPress x y a b))
        y ε = 0 := by
  rw [netTorque_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cross3 ((y + ε • (z : ℝ³)) - y)
          (cauchyStress 1 (fun x ↦ stressletKernel x y a b) (fun x ↦ stressletPress x y a b)
            (y + ε • (z : ℝ³)) (particleNormal y ε (y + ε • (z : ℝ³)))) =
        -(3 * (4 * Real.pi * ε ^ 2)⁻¹) •
          (cross3CLM_sk (-a) (⟪(z : ℝ³), b⟫_ℝ • (z : ℝ³)) +
            cross3CLM_sk (-b) (⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³))) := fun z ↦ by
    rw [add_sub_cancel_left, particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hε.ne',
      stresslet_cauchyStress_normal y a b hε z, InnerProductGeometry.cross3_smul_left,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_sub_right,
      InnerProductGeometry.cross3_sub_right, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_self (z : ℝ³), smul_zero, zero_sub]
    have hca : cross3CLM_sk (-a) (⟪(z : ℝ³), b⟫_ℝ • (z : ℝ³)) =
        ⟪(z : ℝ³), b⟫_ℝ • cross3 (z : ℝ³) a := by
      change cross3 (-a) (⟪(z : ℝ³), b⟫_ℝ • (z : ℝ³)) = _
      rw [InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_neg_left,
        InnerProductGeometry.cross3_anticomm a (z : ℝ³), neg_neg]
    have hcb : cross3CLM_sk (-b) (⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³)) =
        ⟪(z : ℝ³), a⟫_ℝ • cross3 (z : ℝ³) b := by
      change cross3 (-b) (⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³)) = _
      rw [InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_neg_left,
        InnerProductGeometry.cross3_anticomm b (z : ℝ³), neg_neg]
    rw [hca, hcb, smul_smul]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hε.ne', Real.pi_ne_zero]; ring
  simp_rw [hpt, integral_smul]
  have ha_int : Integrable (fun z : S² ↦ ⟪(z : ℝ³), b⟫_ℝ • (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_sk (by fun_prop)
  have hb_int : Integrable (fun z : S² ↦ ⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    integrable_toSphere_of_continuous_sk (by fun_prop)
  have ha_int' : Integrable (fun z : S² ↦ cross3CLM_sk (-a) (⟪(z : ℝ³), b⟫_ℝ • (z : ℝ³)))
      (volume : Measure ℝ³).toSphere := (cross3CLM_sk (-a)).integrable_comp ha_int
  have hb_int' : Integrable (fun z : S² ↦ cross3CLM_sk (-b) (⟪(z : ℝ³), a⟫_ℝ • (z : ℝ³)))
      (volume : Measure ℝ³).toSphere := (cross3CLM_sk (-b)).integrable_comp hb_int
  rw [integral_add ha_int' hb_int', (cross3CLM_sk (-a)).integral_comp_comm ha_int,
    (cross3CLM_sk (-b)).integral_comp_comm hb_int, integral_toSphere_inner_self,
    integral_toSphere_inner_self]
  have hsum0 : cross3CLM_sk (-a) ((4 * Real.pi / 3 : ℝ) • b) +
      cross3CLM_sk (-b) ((4 * Real.pi / 3 : ℝ) • a) = 0 := by
    change cross3 (-a) ((4 * Real.pi / 3 : ℝ) • b) +
      cross3 (-b) ((4 * Real.pi / 3 : ℝ) • a) = 0
    rw [InnerProductGeometry.cross3_smul_right, InnerProductGeometry.cross3_smul_right,
      InnerProductGeometry.cross3_neg_left, InnerProductGeometry.cross3_neg_left,
      InnerProductGeometry.cross3_anticomm b a, smul_neg, neg_neg, neg_add_cancel]
  rw [hsum0, smul_zero, smul_zero]

private lemma cauchyStress_add {u₁ u₂ : ℝ³ → ℝ³} {p₁ p₂ : ℝ³ → ℝ} {x : ℝ³}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    cauchyStress 1 (u₁ + u₂) (p₁ + p₂) x = cauchyStress 1 u₁ p₁ x + cauchyStress 1 u₂ p₂ x := by
  ext v i
  simp only [add_apply, cauchyStress_apply, one_smul, Pi.add_apply, fderiv_add hu₁ hu₂,
    map_add, add_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

/-- Velocity flux of `particleCompletionV c r μk` across any centered sphere `S(c, R')` vanishes.
-/
theorem sphereIntegral_particleCompletionV_inner_normal (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³)
    {R' : ℝ} (hR' : 0 < R') :
    sphereIntegral c R' (fun x ↦ ⟪particleCompletionV c r μk x, particleNormal c R' x⟫_ℝ) = 0 := by
  let f := sphereIntegral c r μk
  let q := sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y))
  have hadd : ∀ x : ℝ³,
      ⟪particleCompletionV c r μk x, particleNormal c R' x⟫_ℝ =
        ⟪stokesletKernel x c f, particleNormal c R' x⟫_ℝ +
          ⟪rotletKernel x c q, particleNormal c R' x⟫_ℝ := fun x ↦ by
    rw [particleCompletionV_def, inner_add_left]
  simp_rw [hadd]
  have hs1 : Continuous (fun z : S² ↦ ⟪stokesletKernel (c + R' • (z : ℝ³)) c f,
      particleNormal c R' (c + R' • (z : ℝ³))⟫_ℝ) := by
    have hst : Continuous fun z : S² ↦ stokesletKernel (c + R' • (z : ℝ³)) c f := by
      have heq : (fun z : S² ↦ stokesletKernel (c + R' • (z : ℝ³)) c f) =
          fun z : S² ↦ stokesletVel 3 1 f (R' • (z : ℝ³)) :=
        funext fun z ↦ by rw [stokesletKernel_apply_eq_stokesletVel, add_sub_cancel_left]
      rw [heq]
      exact (contDiffOn_stokesletVel 3 1 f).continuousOn.comp_continuous
        (continuous_subtype_val.const_smul R') fun z h0 ↦ by
          have hn := norm_eq_of_mem_sphere z
          have hzm := congrArg norm (h0 : R' • (z : ℝ³) = 0)
          rw [norm_smul, Real.norm_of_nonneg hR'.le, hn, mul_one, norm_zero] at hzm
          exact hR'.ne' hzm
    exact hst.inner (by
      simp_rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
      exact continuous_subtype_val)
  have hs2 : Continuous (fun z : S² ↦ ⟪rotletKernel (c + R' • (z : ℝ³)) c q,
      particleNormal c R' (c + R' • (z : ℝ³))⟫_ℝ) := by
    have hrot : Continuous fun z : S² ↦ rotletKernel (c + R' • (z : ℝ³)) c q := by
      have heq : (fun z : S² ↦ rotletKernel (c + R' • (z : ℝ³)) c q) =
          fun z : S² ↦ (8 * Real.pi)⁻¹ • (R' ^ (-3 : ℝ) • cross3CLM_sk q (R' • (z : ℝ³))) :=
        funext fun z ↦ by
          rw [rotletKernel_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR'.le,
            norm_eq_of_mem_sphere z, mul_one]; rfl
      rw [heq]; fun_prop
    exact hrot.inner (by
      simp_rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
      exact continuous_subtype_val)
  rw [sphereIntegral_def, integral_add (integrable_toSphere_of_continuous_sk hs1)
    (integrable_toSphere_of_continuous_sk hs2), smul_add,
    show R' ^ 2 • ∫ z : S²,
        ⟪stokesletKernel (c + R' • (z : ℝ³)) c f, particleNormal c R' (c + R' • (z : ℝ³))⟫_ℝ
          ∂(volume : Measure ℝ³).toSphere =
      sphereIntegral c R' (fun x ↦ ⟪stokesletKernel x c f, particleNormal c R' x⟫_ℝ) by
      rw [sphereIntegral_def],
    show R' ^ 2 • ∫ z : S²,
        ⟪rotletKernel (c + R' • (z : ℝ³)) c q, particleNormal c R' (c + R' • (z : ℝ³))⟫_ℝ
          ∂(volume : Measure ℝ³).toSphere =
      sphereIntegral c R' (fun x ↦ ⟪rotletKernel x c q, particleNormal c R' x⟫_ℝ) by
      rw [sphereIntegral_def],
    sphereIntegral_stokeslet_inner_normal c f hR', sphereIntegral_rotlet_inner_normal c q hR',
    add_zero]

/-- Net force of `particleCompletionV c r μk` across any centered sphere `S(c, R')` equals
`-∫_{S(c, r)} μk`. -/
theorem netForce_particleCompletionV_sphere (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) {R' : ℝ}
    (hR' : 0 < R') :
    netForce (cauchyStress 1 (particleCompletionV c r μk) (particleCompletionPress c r μk)) c R' =
      -sphereIntegral c r μk := by
  let f := sphereIntegral c r μk
  let q := sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y))
  have hu : particleCompletionV c r μk =
      (fun x ↦ stokesletKernel x c f) + fun x ↦ rotletKernel x c q :=
    funext fun x ↦ particleCompletionV_def c r μk x
  have hp : particleCompletionPress c r μk =
      (fun x ↦ stokesletPress 3 f (x - c)) + (0 : ℝ³ → ℝ) :=
    funext fun x ↦ by rw [particleCompletionPress_def, Pi.add_apply, Pi.zero_apply, add_zero]
  have hst := (isHomogeneousStokesOn_iff.mp
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one f))
  have hrot := (isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_rotletKernel 1 c q))
  have hcs : ∀ z : S²,
      cauchyStress 1 (particleCompletionV c r μk) (particleCompletionPress c r μk)
          (c + R' • (z : ℝ³)) =
        cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) +
        cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³)) := fun z ↦ by
    have hnz : R' • (z : ℝ³) ≠ 0 := smul_ne_zero hR'.ne' (by
      intro h; have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn)
    have hxc : c + R' • (z : ℝ³) ≠ c := by simpa [sub_ne_zero] using hnz
    have hd1 : DifferentiableAt ℝ (fun x ↦ stokesletKernel x c f) (c + R' • (z : ℝ³)) := by
      have heq : (fun x ↦ stokesletKernel x c f) = fun x ↦ stokesletVel 3 1 f (x - c) :=
        funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x c f
      rw [heq]
      exact ((hst.contDiffOn_vel.differentiableOn (by simp)).differentiableAt
        (isOpen_ne.mem_nhds (by simpa [add_sub_cancel_left] using hnz))).comp (c + R' • (z : ℝ³))
        (differentiableAt_id.sub (differentiableAt_const c))
    have hd2 : DifferentiableAt ℝ (fun x ↦ rotletKernel x c q) (c + R' • (z : ℝ³)) :=
      (hrot.contDiffOn_vel.differentiableOn (by simp)).differentiableAt (isOpen_ne.mem_nhds hxc)
    rw [hu, hp]
    exact cauchyStress_add hd1 hd2
  have hσ1_cd := contDiffOn_cauchyStress_op isOpen_ne
    (isHomogeneousStokesOn_comp_sub_right
      (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one f) c)
  have hσ2_cd := contDiffOn_cauchyStress_op isOpen_ne (isHomogeneousStokesOn_rotletKernel 1 c q)
  have hne : ∀ z : S², c + R' • (z : ℝ³) ∉ ({c} : Set ℝ³) := fun z h0 ↦ by
    rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at h0
    rcases h0 with rfl | hz
    · exact hR'.ne' rfl
    · have hn := norm_eq_of_mem_sphere z; simp [hz] at hn
  have hcont1 : Continuous fun z : S² ↦
      cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
        (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))) := by
    have hst_cd : ContinuousOn
        (cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c)))
        ({c}ᶜ : Set ℝ³) := by
      have heq : (fun x ↦ stokesletKernel x c f) = fun x ↦ stokesletVel 3 1 f (x - c) :=
        funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x c f
      rw [heq]; exact hσ1_cd.continuousOn
    exact (hst_cd.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R'))
      hne).clm_apply (by
      simp_rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
      exact continuous_subtype_val)
  have hcont2 : Continuous fun z : S² ↦
      cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³))
        (particleNormal c R' (c + R' • (z : ℝ³))) :=
    (hσ2_cd.continuousOn.comp_continuous
      (continuous_const.add (continuous_subtype_val.const_smul R')) hne).clm_apply (by
      simp_rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
      exact continuous_subtype_val)
  rw [netForce_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cauchyStress 1 (particleCompletionV c r μk) (particleCompletionPress c r μk)
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))) =
        cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))) +
        cauchyStress 1 (fun x ↦ rotletKernel x c q) 0
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))) := fun z ↦ by
    rw [hcs z, add_apply]
  simp_rw [hpt]
  rw [integral_add (integrable_toSphere_of_continuous_sk hcont1)
    (integrable_toSphere_of_continuous_sk hcont2), smul_add,
    show R' ^ 2 • ∫ z : S²,
        cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³)))
          ∂(volume : Measure ℝ³).toSphere =
      netForce (cauchyStress 1 (fun x ↦ stokesletKernel x c f)
        (fun x ↦ stokesletPress 3 f (x - c))) c R' by rw [netForce_def, sphereIntegral_def],
    show R' ^ 2 • ∫ z : S²,
        cauchyStress 1 (fun x ↦ rotletKernel x c q) 0
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³)))
          ∂(volume : Measure ℝ³).toSphere =
      netForce (cauchyStress 1 (fun x ↦ rotletKernel x c q) 0) c R' by
      rw [netForce_def, sphereIntegral_def],
    netForce_stokeslet_sphere c f hR', netForce_rotlet_sphere c q hR', add_zero]

/-- Net torque of `particleCompletionV c r μk` about `c` across any centered sphere `S(c, R')`
equals `-∫_{S(c, r)} (y - c) × μk(y)`. -/
theorem netTorque_particleCompletionV_sphere (c : ℝ³) (r : ℝ) (μk : ℝ³ → ℝ³) {R' : ℝ}
    (hR' : 0 < R') :
    netTorque (cauchyStress 1 (particleCompletionV c r μk) (particleCompletionPress c r μk)) c R' =
      -sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y)) := by
  let f := sphereIntegral c r μk
  let q := sphereIntegral c r (fun y ↦ cross3 (y - c) (μk y))
  have hu : particleCompletionV c r μk =
      (fun x ↦ stokesletKernel x c f) + fun x ↦ rotletKernel x c q :=
    funext fun x ↦ particleCompletionV_def c r μk x
  have hp : particleCompletionPress c r μk =
      (fun x ↦ stokesletPress 3 f (x - c)) + (0 : ℝ³ → ℝ) :=
    funext fun x ↦ by rw [particleCompletionPress_def, Pi.add_apply, Pi.zero_apply, add_zero]
  have hst := (isHomogeneousStokesOn_iff.mp
    (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one f))
  have hrot := (isHomogeneousStokesOn_iff.mp (isHomogeneousStokesOn_rotletKernel 1 c q))
  have hcs : ∀ z : S²,
      cauchyStress 1 (particleCompletionV c r μk) (particleCompletionPress c r μk)
          (c + R' • (z : ℝ³)) =
        cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) +
        cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³)) := fun z ↦ by
    have hnz : R' • (z : ℝ³) ≠ 0 := smul_ne_zero hR'.ne' (by
      intro h; have hn := norm_eq_of_mem_sphere z; rw [h, norm_zero] at hn; norm_num at hn)
    have hxc : c + R' • (z : ℝ³) ≠ c := by simpa [sub_ne_zero] using hnz
    have hd1 : DifferentiableAt ℝ (fun x ↦ stokesletKernel x c f) (c + R' • (z : ℝ³)) := by
      have heq : (fun x ↦ stokesletKernel x c f) = fun x ↦ stokesletVel 3 1 f (x - c) :=
        funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x c f
      rw [heq]
      exact ((hst.contDiffOn_vel.differentiableOn (by simp)).differentiableAt
        (isOpen_ne.mem_nhds (by simpa [add_sub_cancel_left] using hnz))).comp (c + R' • (z : ℝ³))
        (differentiableAt_id.sub (differentiableAt_const c))
    have hd2 : DifferentiableAt ℝ (fun x ↦ rotletKernel x c q) (c + R' • (z : ℝ³)) :=
      (hrot.contDiffOn_vel.differentiableOn (by simp)).differentiableAt (isOpen_ne.mem_nhds hxc)
    rw [hu, hp]
    exact cauchyStress_add hd1 hd2
  have hσ1_cd := contDiffOn_cauchyStress_op isOpen_ne
    (isHomogeneousStokesOn_comp_sub_right
      (TauCeti.PDE.isHomogeneousStokesOn_stokeslet (by decide : 3 ≤ 3) zero_lt_one f) c)
  have hσ2_cd := contDiffOn_cauchyStress_op isOpen_ne (isHomogeneousStokesOn_rotletKernel 1 c q)
  have hne : ∀ z : S², c + R' • (z : ℝ³) ∉ ({c} : Set ℝ³) := fun z h0 ↦ by
    rw [mem_singleton_iff, add_eq_left, smul_eq_zero] at h0
    rcases h0 with rfl | hz
    · exact hR'.ne' rfl
    · have hn := norm_eq_of_mem_sphere z; simp [hz] at hn
  have hcont1 : Continuous fun z : S² ↦
      cross3 ((c + R' • (z : ℝ³)) - c)
        (cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³)))) := by
    have hst_cd : ContinuousOn
        (cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c)))
        ({c}ᶜ : Set ℝ³) := by
      have heq : (fun x ↦ stokesletKernel x c f) = fun x ↦ stokesletVel 3 1 f (x - c) :=
        funext fun x ↦ stokesletKernel_apply_eq_stokesletVel x c f
      rw [heq]; exact hσ1_cd.continuousOn
    have htr : Continuous fun z : S² ↦
        cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))) :=
      (hst_cd.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R'))
        hne).clm_apply (by
        simp_rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
        exact continuous_subtype_val)
    have hsub_c : Continuous fun z : S² ↦ (c + R' • (z : ℝ³)) - c :=
      (continuous_const.add (continuous_subtype_val.const_smul R')).sub continuous_const
    have heq : (fun z : S² ↦ cross3 ((c + R' • (z : ℝ³)) - c)
        (cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
          (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))))) =
        fun z : S² ↦ WithLp.toLp 2 (crossProduct (((c + R' • (z : ℝ³)) - c).ofLp)
          ((cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
            (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³)))).ofLp)) :=
      funext fun z ↦ InnerProductGeometry.cross3_def _ _
    rw [heq]; fun_prop
  have hcont2 : Continuous fun z : S² ↦
      cross3 ((c + R' • (z : ℝ³)) - c)
        (cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³))
          (particleNormal c R' (c + R' • (z : ℝ³)))) := by
    have htr : Continuous fun z : S² ↦
        cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³))
          (particleNormal c R' (c + R' • (z : ℝ³))) :=
      (hσ2_cd.continuousOn.comp_continuous
        (continuous_const.add (continuous_subtype_val.const_smul R')) hne).clm_apply (by
        simp_rw [particleNormal_def, add_sub_cancel_left, inv_smul_smul₀ hR'.ne']
        exact continuous_subtype_val)
    have hsub_c : Continuous fun z : S² ↦ (c + R' • (z : ℝ³)) - c :=
      (continuous_const.add (continuous_subtype_val.const_smul R')).sub continuous_const
    have heq : (fun z : S² ↦ cross3 ((c + R' • (z : ℝ³)) - c)
        (cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³))
          (particleNormal c R' (c + R' • (z : ℝ³))))) =
        fun z : S² ↦ WithLp.toLp 2 (crossProduct (((c + R' • (z : ℝ³)) - c).ofLp)
          ((cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³))
            (particleNormal c R' (c + R' • (z : ℝ³)))).ofLp)) :=
      funext fun z ↦ InnerProductGeometry.cross3_def _ _
    rw [heq]; fun_prop
  rw [netTorque_def, sphereIntegral_def]
  have hpt : ∀ z : S²,
      cross3 ((c + R' • (z : ℝ³)) - c)
          (cauchyStress 1 (particleCompletionV c r μk) (particleCompletionPress c r μk)
            (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³)))) =
        cross3 ((c + R' • (z : ℝ³)) - c)
          (cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
            (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³)))) +
        cross3 ((c + R' • (z : ℝ³)) - c)
          (cauchyStress 1 (fun x ↦ rotletKernel x c q) 0 (c + R' • (z : ℝ³))
            (particleNormal c R' (c + R' • (z : ℝ³)))) := fun z ↦ by
    rw [hcs z, add_apply, InnerProductGeometry.cross3_add_right]
  simp_rw [hpt]
  rw [integral_add (integrable_toSphere_of_continuous_sk hcont1)
    (integrable_toSphere_of_continuous_sk hcont2), smul_add,
    show R' ^ 2 • ∫ z : S²,
        cross3 ((c + R' • (z : ℝ³)) - c)
          (cauchyStress 1 (fun x ↦ stokesletKernel x c f) (fun x ↦ stokesletPress 3 f (x - c))
            (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))))
          ∂(volume : Measure ℝ³).toSphere =
      netTorque (cauchyStress 1 (fun x ↦ stokesletKernel x c f)
        (fun x ↦ stokesletPress 3 f (x - c))) c R' by rw [netTorque_def, sphereIntegral_def],
    show R' ^ 2 • ∫ z : S²,
        cross3 ((c + R' • (z : ℝ³)) - c)
          (cauchyStress 1 (fun x ↦ rotletKernel x c q) 0
            (c + R' • (z : ℝ³)) (particleNormal c R' (c + R' • (z : ℝ³))))
          ∂(volume : Measure ℝ³).toSphere =
      netTorque (cauchyStress 1 (fun x ↦ rotletKernel x c q) 0) c R' by
      rw [netTorque_def, sphereIntegral_def],
    netTorque_stokeslet_sphere c f hR', netTorque_rotlet_sphere c q hR', zero_add]

end KernelStressAndMoments

end Papers.arxiv_2104_14068

end
