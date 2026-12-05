module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic

/-!
# The Darboux Process and Theta-Function Parametrization

Formalization of Section 2 (`\eqref{Schroe}`–`\eqref{eigCrum}` and the `\theta`-potential
parametrization) built on `ODE.schrodingerOp`, `ODE.darbouxPotential`, `ODE.darbouxTransform`,
and `ODE.schrodingerOp_darbouxTransform` from `PaperLib.Analysis.ODE.CrumDarboux`.

## Main declarations

* `Papers.arxiv_2107_00688.schrodingerOpℂ`, `darbouxFactorPlus`, `darbouxFactorMinus`,
  `darbouxTransformℂ`, `darbouxEigenfn`, `thetaPotential`.
* `schrodingerOpℂ_eq_darbouxFactor`, `darbouxPotential_eq_darbouxFactor`.
* `schrodingerOpℂ_darbouxTransform`, `schrodingerOpℂ_darbouxEigenfn`,
  `darbouxPotential_thetaPotential`.
* `darbouxAdjoint_eigenfn`, `hasDerivAt_darboux_christoffel_darboux`,
  `darboux_double_step_eigenfn`, `darboux_double_step_christoffel_darboux`.

## Source correspondence

* Section 2 of `main.tex` (`arXiv:2107.00688`), lines 472–558.

## Formalization notes

* None in Section 2.
-/

public section

namespace Papers.arxiv_2107_00688

open scoped Topology ContDiff

/-! ### 1. Complex Schrödinger Operator and Darboux Factorization -/

/-- Complex-valued 1D Schrödinger operator `-D_x² + U(x)` with real potential `U : ℝ → ℝ`
acting on `ψ : ℝ → ℂ`. -/
noncomputable def schrodingerOpℂ (U : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv ψ) x + (U x : ℂ) * ψ x

theorem schrodingerOpℂ_def (U : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    schrodingerOpℂ U ψ x = -deriv (deriv ψ) x + (U x : ℂ) * ψ x := by
  simp [schrodingerOpℂ]

@[simp]
theorem schrodingerOpℂ_apply (U : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    schrodingerOpℂ U ψ x = -deriv (deriv ψ) x + (U x : ℂ) * ψ x := by
  simp [schrodingerOpℂ]

theorem schrodingerOpℂ_congr {U₁ U₂ : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ} {x : ℝ}
    (hU : U₁ x = U₂ x) (hψ : ψ₁ =ᶠ[𝓝 x] ψ₂) :
    schrodingerOpℂ U₁ ψ₁ x = schrodingerOpℂ U₂ ψ₂ x := by
  simp [hU, hψ.eq_of_nhds, hψ.deriv.deriv_eq]

theorem schrodingerOpℂ_smul (U : ℝ → ℝ) (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    schrodingerOpℂ U (fun t ↦ c * ψ t) x = c * schrodingerOpℂ U ψ x := by
  have hd : deriv (fun t ↦ c * ψ t) = fun t ↦ c * deriv ψ t :=
    funext fun _ ↦ deriv_const_mul_field c
  simp only [schrodingerOpℂ_apply, hd, deriv_const_mul_field]; ring

/-- First-order Darboux forward factor `(D_x - φ₀'(x)/φ₀(x)) ψ(x)` for a real seed `φ₀`. -/
noncomputable def darbouxFactorPlus (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x

theorem darbouxFactorPlus_def (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxFactorPlus φ₀ ψ x = deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x := by
  simp [darbouxFactorPlus]

@[simp]
theorem darbouxFactorPlus_apply (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxFactorPlus φ₀ ψ x = deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x := by
  simp [darbouxFactorPlus]

/-- First-order Darboux adjoint factor `(-D_x - φ₀'(x)/φ₀(x)) ψ(x)` for a real seed `φ₀`. -/
noncomputable def darbouxFactorMinus (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x

theorem darbouxFactorMinus_def (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxFactorMinus φ₀ ψ x = -deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x := by
  simp [darbouxFactorMinus]

@[simp]
theorem darbouxFactorMinus_apply (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxFactorMinus φ₀ ψ x = -deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x := by
  simp [darbouxFactorMinus]

/-- Complex-valued single-step Darboux transform `(D_x - φ₀'/φ₀) ψ`. -/
noncomputable def darbouxTransformℂ (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  darbouxFactorPlus φ₀ ψ x

theorem darbouxTransformℂ_def (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxTransformℂ φ₀ ψ x = darbouxFactorPlus φ₀ ψ x := by
  simp [darbouxTransformℂ]

@[simp]
theorem darbouxTransformℂ_apply (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    darbouxTransformℂ φ₀ ψ x = deriv ψ x - ((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * ψ x := by
  simp [darbouxTransformℂ]

/-- Normalized Darboux eigenfunction `(1/z) (D_x - φ₀'/φ₀) ψ`. -/
noncomputable def darbouxEigenfn (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (z : ℂ) (x : ℝ) : ℂ :=
  z⁻¹ * darbouxTransformℂ φ₀ ψ x

theorem darbouxEigenfn_def (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    darbouxEigenfn φ₀ ψ z x = z⁻¹ * darbouxTransformℂ φ₀ ψ x := by
  simp [darbouxEigenfn]

@[simp]
theorem darbouxEigenfn_apply (φ₀ : ℝ → ℝ) (ψ : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    darbouxEigenfn φ₀ ψ z x = z⁻¹ * darbouxTransformℂ φ₀ ψ x := by
  simp [darbouxEigenfn]

private theorem hasDerivAt_deriv_real {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hd : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin (by norm_num)
  exact (hd.differentiableAt (by simp)).hasDerivAt

private theorem hasDerivAt_real_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by simp)).hasDerivAt

private theorem hasDerivAt_complex_of_two {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by simp)).hasDerivAt

private theorem hasDerivAt_deriv_complex {f : ℝ → ℂ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hd : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin (by norm_num)
  exact (hd.differentiableAt (by simp)).hasDerivAt

private theorem deriv_re_eq (ψ : ℝ → ℂ) {x : ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    deriv (fun t ↦ (ψ t).re) x = (deriv ψ x).re :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hψ.hasDerivAt).deriv

private theorem deriv_im_eq (ψ : ℝ → ℂ) {x : ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    deriv (fun t ↦ (ψ t).im) x = (deriv ψ x).im :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hψ.hasDerivAt).deriv

theorem schrodingerOpℂ_eq_re_add_I_im (U : ℝ → ℝ) {ψ : ℝ → ℂ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    schrodingerOpℂ U ψ x =
      (ODE.schrodingerOp U (fun t ↦ (ψ t).re) x : ℂ) +
        Complex.I * (ODE.schrodingerOp U (fun t ↦ (ψ t).im) x : ℂ) := by
  have hev_re : deriv (fun t ↦ (ψ t).re) =ᶠ[𝓝 x] fun t ↦ (deriv ψ t).re := by
    filter_upwards [hψ.eventually (by simp)] with t ht
    exact deriv_re_eq ψ (ht.differentiableAt (by simp))
  have hev_im : deriv (fun t ↦ (ψ t).im) =ᶠ[𝓝 x] fun t ↦ (deriv ψ t).im := by
    filter_upwards [hψ.eventually (by simp)] with t ht
    exact deriv_im_eq ψ (ht.differentiableAt (by simp))
  have hd_re : deriv (deriv (fun t ↦ (ψ t).re)) x = (deriv (deriv ψ) x).re := by
    rw [hev_re.deriv_eq]
    exact deriv_re_eq (deriv ψ) (hasDerivAt_deriv_complex hψ).differentiableAt
  have hd_im : deriv (deriv (fun t ↦ (ψ t).im)) x = (deriv (deriv ψ) x).im := by
    rw [hev_im.deriv_eq]
    exact deriv_im_eq (deriv ψ) (hasDerivAt_deriv_complex hψ).differentiableAt
  simp only [schrodingerOpℂ_apply, ODE.schrodingerOp_apply]
  apply Complex.ext
  · simp [hd_re]
  · simp [hd_im]

theorem darbouxTransformℂ_eq_re_add_I_im {φ₀ : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (h0 : φ₀ x ≠ 0) (hψ : DifferentiableAt ℝ ψ x) :
    darbouxTransformℂ φ₀ ψ x =
      (ODE.darbouxTransform φ₀ (fun t ↦ (ψ t).re) x : ℂ) +
        Complex.I * (ODE.darbouxTransform φ₀ (fun t ↦ (ψ t).im) x : ℂ) := by
  simp only [darbouxTransformℂ_apply, ODE.darbouxTransform_eq_sub h0,
    deriv_re_eq ψ hψ, deriv_im_eq ψ hψ]
  apply Complex.ext
  · simp
  · simp

private theorem hasDerivAt_logDerivℂ {φ₀ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (h0 : φ₀ x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ ((deriv φ₀ t / φ₀ t : ℝ) : ℂ))
      (((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2 : ℝ) : ℂ) x := by
  have hL : HasDerivAt (fun t ↦ deriv φ₀ t / φ₀ t)
      ((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2) x :=
    ((hasDerivAt_deriv_real hφ₀).fun_div (hasDerivAt_real_of_two hφ₀) h0).congr_deriv (by ring)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hL

/-- **Zero-energy Darboux factorization** of `L = -D_x² + U(x)` via a nonvanishing zero-mode
`φ₀` (`ODE.schrodingerOp U φ₀ x = 0`). -/
theorem schrodingerOpℂ_eq_darbouxFactor {U φ₀ : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : φ₀ x ≠ 0)
    (hzero : ODE.schrodingerOp U φ₀ x = 0) :
    darbouxFactorMinus φ₀ (darbouxFactorPlus φ₀ ψ) x = schrodingerOpℂ U ψ x := by
  have hplus : HasDerivAt (darbouxFactorPlus φ₀ ψ) _ x :=
    (hasDerivAt_deriv_complex hψ).fun_sub
      ((hasDerivAt_logDerivℂ hφ₀ h0).fun_mul (hasDerivAt_complex_of_two hψ))
  have hd0 : deriv (deriv φ₀) x = U x * φ₀ x := by
    simp only [ODE.schrodingerOp_apply] at hzero
    linarith
  rw [darbouxFactorMinus_apply, darbouxFactorPlus_apply, hplus.deriv, schrodingerOpℂ_apply, hd0]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr h0]
  ring

/-- **Swapped Darboux factorization** `\tilde{L} = (D_x - φ₀'/φ₀)(-D_x - φ₀'/φ₀)`. -/
theorem darbouxPotential_eq_darbouxFactor {U φ₀ : ℝ → ℝ} {ψ : ℝ → ℂ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : φ₀ x ≠ 0)
    (hzero : ODE.schrodingerOp U φ₀ x = 0) :
    darbouxFactorPlus φ₀ (darbouxFactorMinus φ₀ ψ) x =
      schrodingerOpℂ (ODE.darbouxPotential U φ₀) ψ x := by
  have hminus : HasDerivAt (darbouxFactorMinus φ₀ ψ) _ x :=
    (hasDerivAt_deriv_complex hψ).neg.fun_sub
      ((hasDerivAt_logDerivℂ hφ₀ h0).fun_mul (hasDerivAt_complex_of_two hψ))
  have hlog : deriv (deriv (fun t ↦ Real.log |φ₀ t|)) x =
      (deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2 :=
    ODE.deriv_deriv_log_abs hφ₀ h0
  rw [darbouxFactorPlus_apply, darbouxFactorMinus_apply, hminus.deriv,
    schrodingerOpℂ_apply, ODE.darbouxPotential_def, hlog]
  have hd0 : deriv (deriv φ₀) x = U x * φ₀ x := by
    simp only [ODE.schrodingerOp_apply] at hzero
    linarith
  rw [hd0]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr h0]
  ring

/-- Linear family `φ₁(x) + t · φ₂(x)` of zero-modes of `L` (`main.tex` L491). -/
theorem schrodingerOp_linearComb_zero {U φ₁ φ₂ : ℝ → ℝ} {t x : ℝ}
    (hφ₁ : ContDiffAt ℝ 2 φ₁ x) (hφ₂ : ContDiffAt ℝ 2 φ₂ x)
    (hz₁ : ODE.schrodingerOp U φ₁ x = 0) (hz₂ : ODE.schrodingerOp U φ₂ x = 0) :
    ODE.schrodingerOp U (fun s ↦ φ₁ s + t * φ₂ s) x = 0 := by
  rw [ODE.schrodingerOp_add hφ₁ (contDiffAt_const.mul hφ₂), ODE.schrodingerOp_smul, hz₁, hz₂]
  ring

/-- **Complex Darboux isospectral theorem** (`\eqref{eigCrum}`): derived from the real
Darboux theorem `ODE.schrodingerOp_darbouxTransform` and the zero-energy Darboux factorization. -/
theorem schrodingerOpℂ_darbouxTransform {U φ₀ : ℝ → ℝ} {ψ : ℝ → ℂ} {E x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] 0)
    (heig : schrodingerOpℂ U ψ =ᶠ[𝓝 x] fun t ↦ (E : ℂ) * ψ t) :
    schrodingerOpℂ (ODE.darbouxPotential U φ₀) (darbouxTransformℂ φ₀ ψ) x =
      (E : ℂ) * darbouxTransformℂ φ₀ ψ x := by
  let L : ℝ → ℂ := fun t ↦ ((deriv φ₀ t / φ₀ t : ℝ) : ℂ)
  let ψt : ℝ → ℂ := darbouxTransformℂ φ₀ ψ
  have heig₀_re : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] fun t ↦ (0 : ℝ) * φ₀ t := by
    filter_upwards [heig₀] with t ht
    simpa [Pi.zero_apply] using ht
  have hre_ev : ODE.schrodingerOp U (fun t ↦ (ψ t).re) =ᶠ[𝓝 x] fun t ↦ E * (ψ t).re := by
    filter_upwards [heig, hψ.eventually (by simp)] with t ht hct
    have hdec := schrodingerOpℂ_eq_re_add_I_im U (hct.of_le (by simp))
    rw [ht] at hdec
    simpa using (congrArg Complex.re hdec).symm
  have him_ev : ODE.schrodingerOp U (fun t ↦ (ψ t).im) =ᶠ[𝓝 x] fun t ↦ E * (ψ t).im := by
    filter_upwards [heig, hψ.eventually (by simp)] with t ht hct
    have hdec := schrodingerOpℂ_eq_re_add_I_im U (hct.of_le (by simp))
    rw [ht] at hdec
    simpa using (congrArg Complex.im hdec).symm
  have hre_cd : ContDiffAt ℝ 2 (fun t ↦ (ψ t).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hψ
  have him_cd : ContDiffAt ℝ 2 (fun t ↦ (ψ t).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hψ
  have _hre_iso := ODE.schrodingerOp_darbouxTransform hφ₀ hre_cd h0 heig₀_re hre_ev
  have _him_iso := ODE.schrodingerOp_darbouxTransform hφ₀ him_cd h0 heig₀_re him_ev
  have hdt_deriv_ev : deriv ψt =ᶠ[𝓝 x] fun t ↦ -(L t) * ψt t - (E : ℂ) * ψ t := by
    filter_upwards [hφ₀.eventually (by simp), hψ.eventually (by simp),
      hφ₀.continuousAt.eventually_ne h0, heig₀, heig] with t h0t h1t hnt hz0 he1
    have hfac := schrodingerOpℂ_eq_darbouxFactor (h0t.of_le (by simp)) (h1t.of_le (by simp))
      hnt (by simpa [Pi.zero_apply] using hz0)
    rw [he1, darbouxFactorMinus_apply] at hfac
    change -deriv ψt t - L t * ψt t = (E : ℂ) * ψ t at hfac
    linear_combination -hfac
  have hL_C : HasDerivAt L
      (((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2 : ℝ) : ℂ) x :=
    hasDerivAt_logDerivℂ hφ₀ h0
  have hψt_diff : HasDerivAt ψt (-(L x) * ψt x - (E : ℂ) * ψ x) x := by
    have hd : HasDerivAt ψt
        (deriv (deriv ψ) x -
          ((((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2 : ℝ) : ℂ) * ψ x +
            L x * deriv ψ x)) x :=
      (hasDerivAt_deriv_complex hψ).fun_sub (hL_C.fun_mul (hasDerivAt_complex_of_two hψ))
    have heq := hdt_deriv_ev.eq_of_nhds
    rw [hd.deriv] at heq
    exact heq ▸ hd
  have hψt_dd : deriv (deriv ψt) x =
      -((((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2 : ℝ) : ℂ) * ψt x +
        L x * (-(L x) * ψt x - (E : ℂ) * ψ x)) - (E : ℂ) * deriv ψ x := by
    rw [hdt_deriv_ev.deriv_eq]
    have hd := ((hL_C.neg.fun_mul hψt_diff).fun_sub
      ((hasDerivAt_complex_of_two hψ).const_mul (E : ℂ))).deriv
    convert hd using 1
    simp only [Pi.neg_apply]
    ring
  have hlog : deriv (deriv (fun t ↦ Real.log |φ₀ t|)) x =
      (deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2 :=
    ODE.deriv_deriv_log_abs hφ₀ h0
  have hux : deriv (deriv φ₀) x = U x * φ₀ x := by
    have := heig₀.eq_of_nhds
    simp only [ODE.schrodingerOp_apply, Pi.zero_apply] at this
    linarith
  have hψd : deriv ψ x = ψt x + L x * ψ x := by
    simp only [ψt, darbouxTransformℂ_apply, L]
    ring
  rw [schrodingerOpℂ_apply, ODE.darbouxPotential_def, hlog, hψt_dd, hψd]
  change _ = (E : ℂ) * ψt x
  simp only [L]
  push_cast
  have huxC : ((deriv (deriv φ₀) x : ℝ) : ℂ) = (U x : ℂ) * (φ₀ x : ℂ) := by exact_mod_cast hux
  rw [huxC]
  field_simp [Complex.ofReal_ne_zero.mpr h0]
  ring

/-- Normalized Darboux eigenfunction `(1/z)(D_x - φ₀'/φ₀) ψ` satisfies
`\tilde{L} \tilde{ψ} = z² \tilde{ψ}` (`main.tex` L551). -/
theorem schrodingerOpℂ_darbouxEigenfn {U φ₀ : ℝ → ℝ} {ψ : ℝ → ℂ} {z x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] 0)
    (heig : schrodingerOpℂ U ψ =ᶠ[𝓝 x] fun t ↦ ((z : ℂ) ^ 2) * ψ t) :
    schrodingerOpℂ (ODE.darbouxPotential U φ₀) (darbouxEigenfn φ₀ ψ (z : ℂ)) x =
      ((z : ℂ) ^ 2) * darbouxEigenfn φ₀ ψ (z : ℂ) x := by
  have heig' : schrodingerOpℂ U ψ =ᶠ[𝓝 x] fun t ↦ ((z ^ 2 : ℝ) : ℂ) * ψ t := by
    filter_upwards [heig] with t ht
    simpa using ht
  have htr := schrodingerOpℂ_darbouxTransform hφ₀ hψ h0 heig₀ heig'
  have hfn : darbouxEigenfn φ₀ ψ (z : ℂ) = fun t ↦ (z : ℂ)⁻¹ * darbouxTransformℂ φ₀ ψ t := rfl
  rw [hfn, schrodingerOpℂ_smul, htr]
  push_cast
  ring

/-! ### 2. Theta-Function Potential Parametrization (`\eqref{potentials}`–L551) -/

/-- The `\theta`-parametrized Schrödinger potential `V(x) = -1/(4x²) - 2 ∂_x² log |θ(x)|`
(`main.tex` L537, `\eqref{potentials}`). -/
noncomputable def thetaPotential (θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -1 / (4 * x ^ 2) - 2 * deriv (deriv (fun t ↦ Real.log |θ t|)) x

theorem thetaPotential_def (θ : ℝ → ℝ) (x : ℝ) :
    thetaPotential θ x = -1 / (4 * x ^ 2) - 2 * deriv (deriv (fun t ↦ Real.log |θ t|)) x := by
  simp [thetaPotential]

@[simp]
theorem thetaPotential_apply (θ : ℝ → ℝ) (x : ℝ) :
    thetaPotential θ x = -1 / (4 * x ^ 2) - 2 * deriv (deriv (fun t ↦ Real.log |θ t|)) x := by
  simp [thetaPotential]

theorem thetaPotential_congr {θ₁ θ₂ : ℝ → ℝ} {x : ℝ} (h : θ₁ =ᶠ[𝓝 x] θ₂) :
    thetaPotential θ₁ x = thetaPotential θ₂ x := by
  have hlog : (fun t ↦ Real.log |θ₁ t|) =ᶠ[𝓝 x] fun t ↦ Real.log |θ₂ t| :=
    h.mono fun _ ht ↦ by simp [ht]
  simp only [thetaPotential_apply, hlog.deriv.deriv_eq]

/-- Darboux transformation of `thetaPotential θ` via `φ₀ = θtilde / θ` yields
`thetaPotential θtilde` (`main.tex` L537–547). -/
theorem darbouxPotential_thetaPotential {θ θtilde : ℝ → ℝ} {x : ℝ}
    (hθ : ContDiffAt ℝ 2 θ x) (hθt : ContDiffAt ℝ 2 θtilde x)
    (hθx : θ x ≠ 0) (hθtx : θtilde x ≠ 0) :
    ODE.darbouxPotential (thetaPotential θ) (fun t ↦ θtilde t / θ t) x =
      thetaPotential θtilde x := by
  rw [ODE.darbouxPotential_def, thetaPotential_apply, thetaPotential_apply,
    ODE.deriv_deriv_log_abs_div hθt hθ hθtx hθx]
  ring

/-! ### 3. Adjoint Relation and Darboux Christoffel–Darboux Kernel Telescoping -/

/-- Adjoint differential relation `D_x \tilde{ψ}(x) = -(φ₀'/φ₀) \tilde{ψ}(x) - z ψ(x)` for
the normalized Darboux eigenfunction `\tilde{ψ} = (1/z)(D_x - φ₀'/φ₀) ψ`. -/
theorem darbouxAdjoint_eigenfn {U φ₀ : ℝ → ℝ} {ψ : ℝ → ℂ} {z : ℂ} {x : ℝ}
    (hz : z ≠ 0) (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : φ₀ x ≠ 0)
    (hzero : ODE.schrodingerOp U φ₀ x = 0)
    (heig : schrodingerOpℂ U ψ x = z ^ 2 * ψ x) :
    HasDerivAt (darbouxEigenfn φ₀ ψ z)
      (-((deriv φ₀ x / φ₀ x : ℝ) : ℂ) * darbouxEigenfn φ₀ ψ z x - z * ψ x) x := by
  have hplus : HasDerivAt (darbouxTransformℂ φ₀ ψ) _ x :=
    (hasDerivAt_deriv_complex hψ).fun_sub
      ((hasDerivAt_logDerivℂ hφ₀ h0).fun_mul (hasDerivAt_complex_of_two hψ))
  have hux : deriv (deriv φ₀) x = U x * φ₀ x := by
    simp only [ODE.schrodingerOp_apply] at hzero; linarith
  have hψxx : deriv (deriv ψ) x = (U x : ℂ) * ψ x - z ^ 2 * ψ x := by
    simp only [schrodingerOpℂ_apply] at heig; linear_combination -heig
  refine (hplus.const_mul z⁻¹).congr_deriv ?_
  simp only [darbouxEigenfn_apply, darbouxTransformℂ_apply]
  rw [hψxx]
  have huxC : ((deriv (deriv φ₀) x : ℝ) : ℂ) = (U x : ℂ) * (φ₀ x : ℂ) := by exact_mod_cast hux
  push_cast
  rw [huxC]
  field_simp [hz, Complex.ofReal_ne_zero.mpr h0]
  ring

/-- **Darboux Christoffel–Darboux identity**: for any two eigenfunctions `ψ₁, ψ₂` at spectral
parameters `z₁, z₂ ≠ 0` (`z₁² ≠ z₂²`),
`d/dx [(z₁ ψ₁ \tilde{ψ}₂ - z₂ \tilde{ψ}₁ ψ₂) / (z₁² - z₂²)] = \tilde{ψ}₁ \tilde{ψ}₂`. -/
theorem hasDerivAt_darboux_christoffel_darboux {U φ₀ : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    {z₁ z₂ : ℂ} {x : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : z₁ ^ 2 - z₂ ^ 2 ≠ 0)
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x)
    (h0 : φ₀ x ≠ 0) (hzero : ODE.schrodingerOp U φ₀ x = 0)
    (heig₁ : schrodingerOpℂ U ψ₁ x = z₁ ^ 2 * ψ₁ x)
    (heig₂ : schrodingerOpℂ U ψ₂ x = z₂ ^ 2 * ψ₂ x) :
    HasDerivAt
      (fun t ↦ (z₁ * ψ₁ t * darbouxEigenfn φ₀ ψ₂ z₂ t -
        z₂ * darbouxEigenfn φ₀ ψ₁ z₁ t * ψ₂ t) / (z₁ ^ 2 - z₂ ^ 2))
      (darbouxEigenfn φ₀ ψ₁ z₁ x * darbouxEigenfn φ₀ ψ₂ z₂ x) x := by
  let L : ℂ := ((deriv φ₀ x / φ₀ x : ℝ) : ℂ)
  have h1 : HasDerivAt ψ₁ (z₁ * darbouxEigenfn φ₀ ψ₁ z₁ x + L * ψ₁ x) x := by
    refine (hasDerivAt_complex_of_two hψ₁).congr_deriv ?_
    simp only [darbouxEigenfn_apply, darbouxTransformℂ_apply, L]
    field_simp [hz₁]; ring
  have h2 : HasDerivAt ψ₂ (z₂ * darbouxEigenfn φ₀ ψ₂ z₂ x + L * ψ₂ x) x := by
    refine (hasDerivAt_complex_of_two hψ₂).congr_deriv ?_
    simp only [darbouxEigenfn_apply, darbouxTransformℂ_apply, L]
    field_simp [hz₂]; ring
  have hd1 := darbouxAdjoint_eigenfn hz₁ hφ₀ hψ₁ h0 hzero heig₁
  have hd2 := darbouxAdjoint_eigenfn hz₂ hφ₀ hψ₂ h0 hzero heig₂
  have hnum := (((h1.const_mul z₁).fun_mul hd2).fun_sub
    ((hd1.const_mul z₂).fun_mul h2))
  refine (hnum.div_const (z₁ ^ 2 - z₂ ^ 2)).congr_deriv ?_
  dsimp only [L]
  field_simp [hdiff]
  ring

/-- **Two-step Darboux eigenfunction identity**: if `\tilde{ψ} = darbouxEigenfn φ₁ ψ z`
and `\hat{ψ} = darbouxEigenfn φ₂ \tilde{ψ} z`, then
`\hat{ψ}(x) = -ψ(x) - ((φ₁'/φ₁ + φ₂'/φ₂) / z) \tilde{ψ}(x)`. -/
theorem darboux_double_step_eigenfn {U φ₁ φ₂ : ℝ → ℝ} {ψ : ℝ → ℂ} {z : ℂ} {x : ℝ}
    (hz : z ≠ 0) (hφ₁ : ContDiffAt ℝ 2 φ₁ x)
    (hψ : ContDiffAt ℝ 2 ψ x) (h1 : φ₁ x ≠ 0) (h2 : φ₂ x ≠ 0)
    (hzero : ODE.schrodingerOp U φ₁ x = 0)
    (heig : schrodingerOpℂ U ψ x = z ^ 2 * ψ x) :
    darbouxEigenfn φ₂ (darbouxEigenfn φ₁ ψ z) z x =
      -ψ x - ((deriv φ₁ x / φ₁ x + deriv φ₂ x / φ₂ x : ℝ) : ℂ) / z *
        darbouxEigenfn φ₁ ψ z x := by
  have hd := darbouxAdjoint_eigenfn hz hφ₁ hψ h1 hzero heig
  rw [darbouxEigenfn_apply, darbouxTransformℂ_apply, hd.deriv]
  push_cast
  field_simp [hz, Complex.ofReal_ne_zero.mpr h1, Complex.ofReal_ne_zero.mpr h2]
  ring

/-- Quotient log-derivative telescoping: `(φ₁'/φ₁ + φ₂'/φ₂) = (θ₂/θ₀)' / (θ₂/θ₀)` when
`φ₁ = θ₁/θ₀` and `φ₂ = θ₂/θ₁`. -/
theorem logDeriv_quotient_telescope {θ₀ θ₁ θ₂ : ℝ → ℝ} {x : ℝ}
    (hθ₀ : DifferentiableAt ℝ θ₀ x) (hθ₁ : DifferentiableAt ℝ θ₁ x)
    (hθ₂ : DifferentiableAt ℝ θ₂ x)
    (hx₀ : θ₀ x ≠ 0) (hx₁ : θ₁ x ≠ 0) (hx₂ : θ₂ x ≠ 0) :
    deriv (fun t ↦ θ₁ t / θ₀ t) x / (θ₁ x / θ₀ x) +
      deriv (fun t ↦ θ₂ t / θ₁ t) x / (θ₂ x / θ₁ x) =
      deriv (fun t ↦ θ₂ t / θ₀ t) x / (θ₂ x / θ₀ x) := by
  have hd1 := (hθ₁.hasDerivAt.fun_div hθ₀.hasDerivAt hx₀).deriv
  have hd2 := (hθ₂.hasDerivAt.fun_div hθ₁.hasDerivAt hx₁).deriv
  have hd3 := (hθ₂.hasDerivAt.fun_div hθ₀.hasDerivAt hx₀).deriv
  rw [hd1, hd2, hd3]
  field_simp [hx₀, hx₁, hx₂]
  ring

/-- **Two-step Darboux kernel telescoping identity**:
`(z₁ \tilde{ψ}₁ \hat{ψ}₂ - z₂ \hat{ψ}₁ \tilde{ψ}₂) / (z₁² - z₂²)`
equals `-(z₁ \tilde{ψ}₁ ψ₂ - z₂ ψ₁ \tilde{ψ}₂) / (z₁² - z₂²)`
minus `((φ₁'/φ₁ + φ₂'/φ₂) / (z₁ z₂)) \tilde{ψ}₁ \tilde{ψ}₂`. -/
theorem darboux_double_step_christoffel_darboux {U φ₁ φ₂ : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    {z₁ z₂ : ℂ} {x : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : z₁ ^ 2 - z₂ ^ 2 ≠ 0)
    (hφ₁ : ContDiffAt ℝ 2 φ₁ x)
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x)
    (h1 : φ₁ x ≠ 0) (h2 : φ₂ x ≠ 0)
    (hzero : ODE.schrodingerOp U φ₁ x = 0)
    (heig₁ : schrodingerOpℂ U ψ₁ x = z₁ ^ 2 * ψ₁ x)
    (heig₂ : schrodingerOpℂ U ψ₂ x = z₂ ^ 2 * ψ₂ x) :
    (z₁ * darbouxEigenfn φ₁ ψ₁ z₁ x * darbouxEigenfn φ₂ (darbouxEigenfn φ₁ ψ₂ z₂) z₂ x -
      z₂ * darbouxEigenfn φ₂ (darbouxEigenfn φ₁ ψ₁ z₁) z₁ x * darbouxEigenfn φ₁ ψ₂ z₂ x) /
        (z₁ ^ 2 - z₂ ^ 2) =
      -(z₁ * darbouxEigenfn φ₁ ψ₁ z₁ x * ψ₂ x -
        z₂ * ψ₁ x * darbouxEigenfn φ₁ ψ₂ z₂ x) / (z₁ ^ 2 - z₂ ^ 2) -
        ((deriv φ₁ x / φ₁ x + deriv φ₂ x / φ₂ x : ℝ) : ℂ) *
          darbouxEigenfn φ₁ ψ₁ z₁ x * darbouxEigenfn φ₁ ψ₂ z₂ x / (z₁ * z₂) := by
  rw [darboux_double_step_eigenfn hz₁ hφ₁ hψ₁ h1 h2 hzero heig₁,
    darboux_double_step_eigenfn hz₂ hφ₁ hψ₂ h1 h2 hzero heig₂]
  field_simp [hz₁, hz₂, hdiff]
  ring

end Papers.arxiv_2107_00688
