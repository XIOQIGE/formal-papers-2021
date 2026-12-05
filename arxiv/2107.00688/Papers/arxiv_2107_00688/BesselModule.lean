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
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.Darboux
public import Papers.arxiv_2107_00688.OperatorAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bessel Operators, Slepian Eigenfunctions, Fourier Case, and Christoffel–Darboux Kernel

Formalization of Section 1.3 (`\eqref{Bessel}`–`\eqref{commut}`) and Section 5
(`\eqref{bessel}`, `\eqref{creation1x}`–`\eqref{creation2z}`), including:
1. The Bessel Schrödinger operator `L_ν = -D_x² + (ν² - 1/4)/x²` and eigenfunctions
   `f_ν(x, z) = √(x z) J_ν(x z)` (`Real.sqrt_mul_besselJ_liouville_ode`) plus their complexified
   `z`-analytic extensions `slepianEigenfn n x z`.
2. All four Bessel creation/annihilation identities `\eqref{creation1x}`–`\eqref{creation2z}`
   and `\eqref{bessel}`.
3. The Fourier `ν = -1/2` kernel (`main.tex` L325–333), proving both the Case-1 missing-factor-2
   discrepancy in L328 and the repaired kernel commutation with `-D_z(G² - z²)D_z + z² T²`.
4. The Slepian Bessel kernel `K_n(z₁, z₂) = ∫₀ᵀ f_n(x, z₁) f_n(x, z₂) dx`, its `C^∞` smoothness
   on `{0}ᶜ × {0}ᶜ`, its Christoffel–Darboux closed forms, the Slepian differential operator
   `\mathbb{A}_ν`, and the `BivMod.slepianCommBase` commutator bridge.

## Main declarations

* `Papers.arxiv_2107_00688.besselPotential`, `besselEigenfn`, `slepianEigenfn`,
  `besselJReducedFactor`, `fourierKernel`, `fourierDiffOp`, `slepianKernel`, `slepianDiffOp`.
* `schrodingerOp_besselEigenfn`, `schrodingerOpℂ_slepianEigenfn`.
* `hasDerivAt_slepianEigenfn_x`, `hasDerivAt_slepianEigenfn_x_sub`,
  `hasDerivAt_slepianEigenfn_z`, `hasDerivAt_slepianEigenfn_z_sub`.
* `fourierKernel_closedForm`, `fourierKernel_literal_false`, `fourierKernel_commutes`.
* `slepianKernel_smooth`, `continuous_slepianKernel`, `slepianKernel_closedForm`,
  `slepianKernel_succ_closedForm`, `eval_slepian4_eq`, `slepianCommBase_spec`,
  `slepianKernel_commutes`.

## Source correspondence

* Section 1.3 (`main.tex` lines 304–345) and Section 5 (`main.tex` lines 894–983) of
  `main.tex` (`arXiv:2107.00688`).

## Formalization notes

* `main.tex` line 328: the Fourier kernel `∫_{-T}^T exp(i(z₁ - z₂)x) dx` equals
  `2 sin(T(z₁ - z₂))/(z₁ - z₂)`, missing the factor `2` in print (`fourierKernel_literal_false`).
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff Real

/-! ### 1. Bessel Schrödinger Potential and Slepian Eigenfunctions -/

/-- Bessel Schrödinger potential `(ν² - 1/4) / x²` (`\eqref{Bessel}`, `main.tex` L306). -/
noncomputable def besselPotential (ν x : ℝ) : ℝ :=
  (ν ^ 2 - 1 / 4) / x ^ 2

theorem besselPotential_def (ν x : ℝ) :
    besselPotential ν x = (ν ^ 2 - 1 / 4) / x ^ 2 := by
  simp [besselPotential]

@[simp]
theorem besselPotential_apply (ν x : ℝ) :
    besselPotential ν x = (ν ^ 2 - 1 / 4) / x ^ 2 := by
  simp [besselPotential]

/-- Real Bessel eigenfunction `f_ν(x, z) = √(x z) J_ν(x z)` (`\eqref{eigenf}`). -/
noncomputable def besselEigenfn (ν x z : ℝ) : ℝ :=
  Real.sqrt (x * z) * Real.besselJ ν (x * z)

theorem besselEigenfn_def (ν x z : ℝ) :
    besselEigenfn ν x z = Real.sqrt (x * z) * Real.besselJ ν (x * z) := by
  simp [besselEigenfn]

@[simp]
theorem besselEigenfn_apply (ν x z : ℝ) :
    besselEigenfn ν x z = Real.sqrt (x * z) * Real.besselJ ν (x * z) := by
  simp [besselEigenfn]

/-- Complexified integer-order Slepian eigenfunction `√x · z^{1/2} · J_n(x z)`, analytic on
`{z ≠ 0}` and matching `besselEigenfn n x z` for `0 ≤ x, 0 ≤ z`. -/
noncomputable def slepianEigenfn (n : ℕ) (x z : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * Complex.besselJ n ((x * z : ℝ) : ℂ)

theorem slepianEigenfn_def (n : ℕ) (x z : ℝ) :
    slepianEigenfn n x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * Complex.besselJ n ((x * z : ℝ) : ℂ) := by
  simp [slepianEigenfn]

@[simp]
theorem slepianEigenfn_apply (n : ℕ) (x z : ℝ) :
    slepianEigenfn n x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * Complex.besselJ n ((x * z : ℝ) : ℂ) := by
  simp [slepianEigenfn]

/-- Entire reduced Bessel factor `₀F̃₁(; n + 1; -(w / 2)²)` so that
`Complex.besselJ n w = (w / 2)^n * besselJReducedFactor n w`. -/
noncomputable def besselJReducedFactor (n : ℕ) (w : ℂ) : ℂ :=
  Complex.regularizedHGFun 0 {(n : ℂ) + 1} (-(w / 2) ^ 2)

theorem besselJReducedFactor_def (n : ℕ) (w : ℂ) :
    besselJReducedFactor n w = Complex.regularizedHGFun 0 {(n : ℂ) + 1} (-(w / 2) ^ 2) := by
  simp [besselJReducedFactor]

theorem complex_besselJ_eq_pow_mul_reduced (n : ℕ) (w : ℂ) :
    Complex.besselJ n w = (w / 2) ^ n * besselJReducedFactor n w := by
  rw [Complex.besselJ_def]
  dsimp only
  rw [besselJReducedFactor_def, Complex.cpow_natCast]

@[fun_prop]
theorem contDiff_besselJReducedFactor (n : ℕ) :
    ContDiff ℂ ∞ (besselJReducedFactor n) := by
  have hL : ContDiff ℂ ∞ (fun w : ℂ ↦ -(w / 2) ^ 2) :=
    ((contDiff_id.div_const 2).pow 2).neg
  have hF : AnalyticOnNhd ℂ (Complex.regularizedHGFun 0 {(n : ℂ) + 1}) Set.univ :=
    fun w _ ↦ Complex.analyticAt_regularizedHGFun_zero w
  exact hF.contDiff.comp hL

@[fun_prop]
theorem contDiff_besselJReducedFactor_real (n : ℕ) :
    ContDiff ℝ ∞ (fun w : ℝ ↦ besselJReducedFactor n (w : ℂ)) :=
  ((contDiff_besselJReducedFactor n).restrict_scalars ℝ).comp
    Complex.ofRealCLM.contDiff

private theorem ofReal_cpow_half_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    (z : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt z : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hz,
    ← Real.sqrt_eq_rpow]

theorem slepianEigenfn_eq_besselEigenfn (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    slepianEigenfn n x z = (besselEigenfn n x z : ℂ) := by
  have hbj : Complex.besselJ (n : ℂ) ((x * z : ℝ) : ℂ) =
      (Real.besselJ (n : ℝ) (x * z) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℤ) : ℂ) by norm_cast,
      show (n : ℝ) = ((n : ℤ) : ℝ) by norm_cast,
      ← Real.ofReal_besselJ_intCast (n : ℤ) (x * z)]
  rw [slepianEigenfn_apply, besselEigenfn_apply, ofReal_cpow_half_of_nonneg hz, hbj,
    Real.sqrt_mul hx]
  push_cast; rfl

theorem slepianEigenfn_zero_left (n : ℕ) (z : ℝ) : slepianEigenfn n 0 z = 0 := by
  simp [slepianEigenfn]

theorem slepianEigenfn_zero_right (n : ℕ) (x : ℝ) : slepianEigenfn n x 0 = 0 := by
  simp [slepianEigenfn]

@[fun_prop]
theorem continuous_slepianEigenfn_left (n : ℕ) (z : ℝ) :
    Continuous (fun x ↦ slepianEigenfn n x z) := by
  have hb : Continuous fun x : ℝ ↦ Complex.besselJ n ((x * z : ℝ) : ℂ) := by
    have heq : (fun x : ℝ ↦ Complex.besselJ n ((x * z : ℝ) : ℂ)) =
        fun x : ℝ ↦ (Real.besselJ ((n : ℤ) : ℝ) (x * z) : ℂ) :=
      funext fun x ↦ by
        rw [show (n : ℂ) = ((n : ℤ) : ℂ) by norm_cast,
          ← Real.ofReal_besselJ_intCast (n : ℤ) (x * z)]
    rw [heq]
    exact Complex.continuous_ofReal.comp
      ((Real.continuous_besselJ_int (n : ℤ)).comp (continuous_id.mul continuous_const))
  exact ((Complex.continuous_ofReal.comp Real.continuous_sqrt).mul continuous_const).mul hb

/-- Closed form of `(z : ℂ) ^ (1 / 2 : ℂ)` on negative reals `z < 0`. -/
theorem ofReal_cpow_half_of_neg {z : ℝ} (hz : z < 0) :
    (z : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (-z) : ℂ) * Complex.I := by
  rw [Complex.ofReal_cpow_of_nonpos hz.le, ← Complex.ofReal_neg,
    ofReal_cpow_half_of_nonneg (neg_pos.mpr hz).le]
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [he]

/-- `z ↦ (z : ℂ) ^ (1 / 2 : ℂ)` is `C^∞` on `ℝ \ {0}`. -/
theorem contDiffOn_ofReal_cpow_half :
    ContDiffOn ℝ ∞ (fun z : ℝ ↦ (z : ℂ) ^ (1 / 2 : ℂ)) ({0}ᶜ) := by
  intro z hz
  have hne : z ≠ 0 := hz
  rcases hne.lt_or_gt with hlt | hgt
  · have hev : (fun t : ℝ ↦ (t : ℂ) ^ (1 / 2 : ℂ)) =ᶠ[𝓝 z]
        fun t : ℝ ↦ (Real.sqrt (-t) : ℂ) * Complex.I := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact ofReal_cpow_half_of_neg ht
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (Real.sqrt (-t) : ℂ) * Complex.I) z :=
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((contDiffAt_id.neg).sqrt (neg_pos.mpr hlt).ne')).mul contDiffAt_const)
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun t : ℝ ↦ (t : ℂ) ^ (1 / 2 : ℂ)) =ᶠ[𝓝 z] fun t : ℝ ↦ (Real.sqrt t : ℂ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact ofReal_cpow_half_of_nonneg ht.le
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (Real.sqrt t : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_id.sqrt hgt.ne')
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

theorem contDiffOn_slepianEigenfn (n : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (slepianEigenfn n)) (Ioi 0 ×ˢ ({0}ᶜ : Set ℝ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (Real.sqrt p.1 : ℂ)) (Ioi 0 ×ˢ ({0}ᶜ : Set ℝ)) :=
    fun p hp ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_fst.sqrt hp.1.ne')).contDiffWithinAt
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (1 / 2 : ℂ))
      (Ioi 0 ×ˢ ({0}ᶜ : Set ℝ)) :=
    contDiffOn_ofReal_cpow_half.comp contDiffOn_snd fun _ hp ↦ hp.2
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.besselJ n ((p.1 * p.2 : ℝ) : ℂ)) := by
    have hb : ContDiff ℝ ∞ (fun w : ℝ ↦ Complex.besselJ n (w : ℂ)) := by
      have heq : (fun w : ℝ ↦ Complex.besselJ n (w : ℂ)) =
          fun w : ℝ ↦ (Real.besselJ ((n : ℤ) : ℝ) w : ℂ) :=
        funext fun w ↦ by
          rw [show (n : ℂ) = ((n : ℤ) : ℂ) by norm_cast,
            ← Real.ofReal_besselJ_intCast (n : ℤ) w]
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_besselJ_int (n : ℤ))
    exact hb.comp (contDiff_fst.mul contDiff_snd)
  exact (h1.mul h2).mul h3.contDiffOn

private theorem hasDerivAt_ofReal_cpow_half {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (1 / 2 : ℂ)) (((z : ℂ) ^ (1 / 2 : ℂ)) / (2 * (z : ℂ))) z := by
  refine (hasDerivAt_ofReal_cpow_const hz (by norm_num : (1 / 2 : ℂ) ≠ 0)).congr_deriv ?_
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  rw [Complex.cpow_sub _ _ hzC, Complex.cpow_one]
  ring

private theorem hasDerivAt_complex_besselJ_int_ofReal (n : ℕ) (w : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.besselJ n (t : ℂ))
      ((Complex.besselJ ((n : ℂ) - 1) (w : ℂ) - Complex.besselJ ((n : ℂ) + 1) (w : ℂ)) / 2) w :=
  (Complex.hasDerivAt_besselJ_int n (w : ℂ)).comp_ofReal

private theorem hasDerivAt_complex_besselJ_int_mul {c w : ℝ} (hcw : c * w ≠ 0) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ Complex.besselJ n ((t * c : ℝ) : ℂ))
      (((n : ℂ) / (w : ℂ)) * Complex.besselJ n ((w * c : ℝ) : ℂ) -
        (c : ℂ) * Complex.besselJ ((n : ℂ) + 1) ((w * c : ℝ) : ℂ)) w := by
  have hmul : HasDerivAt (fun t : ℝ ↦ t * c) c w :=
    ((hasDerivAt_id' w).mul_const c).congr_deriv (one_mul c)
  have hcomp := (hasDerivAt_complex_besselJ_int_ofReal n (w * c)).scomp w hmul
  have hw_ne : w ≠ 0 := by intro h; subst h; simp at hcw
  have hc_ne : c ≠ 0 := by intro h; subst h; simp at hcw
  have hwc : ((w * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hw_ne hc_ne)
  have hdb := Complex.deriv_besselJ_int n hwc
  rw [Complex.deriv_besselJ_int_eq_sub_div] at hdb
  simp only [Int.cast_natCast] at hdb
  refine hcomp.congr_deriv ?_
  rw [Complex.real_smul, hdb]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hw_ne, Complex.ofReal_ne_zero.mpr hc_ne]

private theorem hasDerivAt_intervalIntegral_of_contDiff {F : ℝ → ℝ → ℂ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (a b z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in a..b, F t x)
      (∫ x in a..b, deriv (fun s : ℝ ↦ F s x) z) z := by
  have hpart : ∀ c d : ℝ, c ≤ d →
      HasDerivAt (fun t : ℝ ↦ ∫ x in c..d, F t x)
        (∫ x in c..d, deriv (fun s : ℝ ↦ F s x) z) z := by
    intro c d hcd
    have hcd1 : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ Icc c d) :=
      hF.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := z) (s := Ioc c d)
      (k := Icc c d) univ_mem isCompact_Icc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hcd1
    have hd := hfd.hasDerivAt
    have hcongr_lhs : (fun t : ℝ ↦ ∫ x in c..d, F t x) = fun t ↦ ∫ x in Ioc c d, F t x :=
      funext fun t ↦ intervalIntegral.integral_of_le hcd
    have hcongr_rhs : (∫ x in Ioc c d, fderiv ℝ (fun t ↦ F t x) z) 1 =
        ∫ x in c..d, deriv (fun s : ℝ ↦ F s x) z := by
      have hint : IntegrableOn (fun x ↦ fderiv ℝ (fun t ↦ F t x) z) (Ioc c d) volume := by
        have hfd_cont : Continuous (fderiv ℝ (Function.uncurry F)) :=
          hF.continuous_fderiv (by simp)
        have hcomp : (fun x : ℝ ↦ fderiv ℝ (fun t ↦ F t x) z) = fun x ↦
            ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.inl ℝ ℝ ℝ)
              (fderiv ℝ (Function.uncurry F) (z, x)) := by
          ext x
          have hfx := (hF.differentiable (by simp) (z, x)).hasFDerivAt
          have hin : HasFDerivAt (fun t : ℝ ↦ (t, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) z :=
            (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
          have hfd_eq := (hfx.comp z hin).fderiv
          change fderiv ℝ (fun t ↦ F t x) z = _ at hfd_eq
          rw [hfd_eq, ContinuousLinearMap.precomp_apply]
        have hcont : Continuous fun x : ℝ ↦ fderiv ℝ (fun t ↦ F t x) z := by
          rw [hcomp]
          exact (ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
            (hfd_cont.comp (continuous_const.prodMk continuous_id))
        exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [ContinuousLinearMap.integral_apply hint 1, intervalIntegral.integral_of_le hcd]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ rfl
    rw [hcongr_lhs, ← hcongr_rhs]
    exact hd
  rcases le_total a b with hab | hba
  · exact hpart a b hab
  · have hl : (fun t : ℝ ↦ ∫ x in a..b, F t x) = fun t : ℝ ↦ -(∫ x in b..a, F t x) :=
      funext fun t ↦ intervalIntegral.integral_symm b a
    rw [hl, intervalIntegral.integral_symm b a]
    exact (hpart b a hba).neg

/-! ### 2. Bessel ODE (`\eqref{Bessel}`) and Creation/Annihilation Relations -/

/-- Bessel's differential equation in Liouville Schrödinger form (`\eqref{Bessel}`):
for any real order `ν : ℝ`, `x > 0`, and `z > 0`,
`(-D_x² + (ν² - 1/4)/x²) f_ν(x, z) = z² f_ν(x, z)`. -/
theorem schrodingerOp_besselEigenfn (ν : ℝ) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    ODE.schrodingerOp (besselPotential ν) (fun t ↦ besselEigenfn ν t z) x =
      z ^ 2 * besselEigenfn ν x z := by
  have hxz : 0 < x * z := mul_pos hx hz
  have hode := Real.sqrt_mul_besselJ_liouville_ode ν hxz
  let u : ℝ → ℝ := fun y ↦ Real.sqrt y * Real.besselJ ν y
  have heq : (fun t ↦ besselEigenfn ν t z) = fun t ↦ u (z * t) := by
    ext t; simp [u, besselEigenfn, mul_comm]
  have hcd_at : ∀ t > 0, ContDiffAt ℝ 2 u (z * t) := fun t ht ↦ by
    have htz : 0 < t * z := mul_pos ht hz
    have hs : ContDiffAt ℝ 2 Real.sqrt (t * z) :=
      (contDiffAt_id.sqrt htz.ne').of_le (WithTop.coe_le_coe.mpr le_top)
    have hb : ContDiffAt ℝ 2 (Real.besselJ ν) (t * z) :=
      ((Real.contDiffOn_besselJ ν).contDiffAt (isOpen_Ioi.mem_nhds htz)).of_le (by norm_num)
    simpa [u, mul_comm] using hs.mul hb
  have hev1 : deriv (fun t ↦ u (z * t)) =ᶠ[𝓝 x] fun t ↦ z * deriv u (z * t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ z * s) z t :=
      ((hasDerivAt_id' t).const_mul z).congr_deriv (mul_one z)
    exact ((hcd_at t ht).differentiableAt (by simp) |>.hasDerivAt.comp t hlin).congr_deriv
      (by simp [mul_comm]) |>.deriv
  have hd2 : HasDerivAt (fun t ↦ z * deriv u (z * t)) (z ^ 2 * deriv (deriv u) (z * x)) x := by
    have hd1 : ContDiffAt ℝ 1 (deriv u) (z * x) := (hcd_at x hx).derivWithin (by norm_num)
    have hdu : DifferentiableAt ℝ (deriv u) (z * x) := hd1.differentiableAt (by simp)
    have hlin : HasDerivAt (fun t : ℝ ↦ z * t) z x :=
      ((hasDerivAt_id' x).const_mul z).congr_deriv (mul_one z)
    exact ((hdu.hasDerivAt.comp x hlin).const_mul z).congr_deriv (by ring)
  have hdd : deriv (deriv (fun t ↦ u (z * t))) x = z ^ 2 * deriv (deriv u) (z * x) := by
    rw [hev1.deriv_eq, hd2.deriv]
  have hit : iteratedDeriv 2 u (x * z) = deriv (deriv u) (z * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, mul_comm x z]
  rw [ODE.schrodingerOp_apply, heq, hdd, besselPotential_apply, ← hit]
  simp only [u]
  have hode' : iteratedDeriv 2 u (x * z) =
      -(1 - (4 * ν ^ 2 - 1) / (4 * (x * z) ^ 2)) * u (x * z) := by
    linarith [hode]
  rw [hode']
  change -(z ^ 2 * (-(1 - (4 * ν ^ 2 - 1) / (4 * (x * z) ^ 2)) * u (x * z))) +
      (ν ^ 2 - 1 / 4) / x ^ 2 * u (x * z) = z ^ 2 * u (x * z)
  field_simp [hx.ne', hz.ne']
  ring

/-- `slepianEigenfn n x z` satisfies `L_n f = z² f` for all `n : ℕ`, `x > 0`, and `z ≠ 0`. -/
theorem schrodingerOpℂ_slepianEigenfn (n : ℕ) {x z : ℝ} (hx : 0 < x) (hz : z ≠ 0) :
    schrodingerOpℂ (besselPotential n) (fun t ↦ slepianEigenfn n t z) x =
      ((z : ℂ) ^ 2) * slepianEigenfn n x z := by
  have hc : (fun t ↦ slepianEigenfn n t z) = fun t ↦
      ((z : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt t * Complex.besselJ n ((t * z : ℝ) : ℂ)) := by
    ext t; simp [slepianEigenfn]; ring
  rw [hc, schrodingerOpℂ_smul]
  suffices h : schrodingerOpℂ (besselPotential n)
      (fun t ↦ (Real.sqrt t : ℂ) * Complex.besselJ n ((t * z : ℝ) : ℂ)) x =
      ((z : ℂ) ^ 2) * ((Real.sqrt x : ℂ) * Complex.besselJ n ((x * z : ℝ) : ℂ)) by
    rw [h]; simp only [slepianEigenfn_apply]; ring
  let nZ : ℤ := (n : ℤ)
  have hreal : (fun t : ℝ ↦ (Real.sqrt t : ℂ) * Complex.besselJ n ((t * z : ℝ) : ℂ)) =
      fun t : ℝ ↦ ((Real.sqrt t * Real.besselJ (nZ : ℝ) (t * z) : ℝ) : ℂ) := by
    ext t
    rw [show (n : ℂ) = (nZ : ℂ) by norm_cast, ← Real.ofReal_besselJ_intCast nZ (t * z)]
    push_cast; rfl
  rw [hreal, schrodingerOpℂ_apply]
  have hode := Real.sq_mul_deriv_deriv_besselJ_int_add nZ (x * z)
  let g : ℝ → ℝ := fun t ↦ Real.sqrt t * Real.besselJ (nZ : ℝ) (t * z)
  have hdg : ∀ t > 0, HasDerivAt g
      (1 / (2 * Real.sqrt t) * Real.besselJ (nZ : ℝ) (t * z) +
        Real.sqrt t * (z * deriv (Real.besselJ (nZ : ℝ)) (t * z))) t := by
    intro t ht
    have hs := Real.hasDerivAt_sqrt ht.ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ s * z) z t :=
      ((hasDerivAt_id' t).mul_const z).congr_deriv (one_mul z)
    have hb := ((Real.hasDerivAt_besselJ_int nZ (t * z)).differentiableAt.hasDerivAt.comp t hlin)
    exact (hs.mul hb).congr_deriv (by simp [mul_comm])
  have hev_dg : deriv (fun t : ℝ ↦ ((g t : ℝ) : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦
      ((1 / (2 * Real.sqrt t) * Real.besselJ (nZ : ℝ) (t * z) +
        Real.sqrt t * (z * deriv (Real.besselJ (nZ : ℝ)) (t * z)) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdg t ht)
    exact hdc.deriv
  have hd2_real : HasDerivAt
      (fun t : ℝ ↦ 1 / (2 * Real.sqrt t) * Real.besselJ (nZ : ℝ) (t * z) +
        Real.sqrt t * (z * deriv (Real.besselJ (nZ : ℝ)) (t * z)))
      ((-1 / (4 * x * Real.sqrt x)) * Real.besselJ (nZ : ℝ) (x * z) +
        1 / (2 * Real.sqrt x) * (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) +
        (1 / (2 * Real.sqrt x) * (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) +
          Real.sqrt x * (z ^ 2 * deriv (deriv (Real.besselJ (nZ : ℝ))) (x * z)))) x := by
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hd_inv :
        HasDerivAt (fun t : ℝ ↦ 1 / (2 * Real.sqrt t)) (-1 / (4 * x * Real.sqrt x)) x := by
      refine ((((Real.hasDerivAt_sqrt hx.ne').const_mul 2).fun_inv
        (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ one_div (2 * Real.sqrt y))).congr_deriv ?_
      field_simp [hx.ne', hs]; rw [Real.sq_sqrt hx.le]; ring
    have hlin : HasDerivAt (fun s : ℝ ↦ s * z) z x :=
      ((hasDerivAt_id' x).mul_const z).congr_deriv (one_mul z)
    have hb1 : HasDerivAt (fun t : ℝ ↦ Real.besselJ (nZ : ℝ) (t * z))
        (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) x :=
      ((Real.hasDerivAt_besselJ_int nZ (x * z)).differentiableAt.hasDerivAt.comp x
        hlin |>.congr_deriv (by simp [mul_comm])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdu : DifferentiableAt ℝ (deriv (Real.besselJ (nZ : ℝ))) (x * z) := by
      have hcd2 : ContDiffAt ℝ 2 (Real.besselJ (nZ : ℝ)) (x * z) :=
        ((Real.contDiff_besselJ_int nZ).contDiffAt (x := x * z)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hcd1 : ContDiffAt ℝ 1 (deriv (Real.besselJ (nZ : ℝ))) (x * z) :=
        hcd2.derivWithin (by norm_num)
      exact hcd1.differentiableAt (by simp)
    have hb2 : HasDerivAt (fun t : ℝ ↦ z * deriv (Real.besselJ (nZ : ℝ)) (t * z))
        (z ^ 2 * deriv (deriv (Real.besselJ (nZ : ℝ))) (x * z)) x := by
      have hcomp := hdu.hasDerivAt.comp x hlin
      exact ((hcomp.const_mul z).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (hd_inv.fun_mul hb1).fun_add ((Real.hasDerivAt_sqrt hx.ne').fun_mul hb2)
  have hd2_C : HasDerivAt (fun t : ℝ ↦
      ((1 / (2 * Real.sqrt t) * Real.besselJ (nZ : ℝ) (t * z) +
        Real.sqrt t * (z * deriv (Real.besselJ (nZ : ℝ)) (t * z)) : ℝ) : ℂ))
      (((-1 / (4 * x * Real.sqrt x)) * Real.besselJ (nZ : ℝ) (x * z) +
        1 / (2 * Real.sqrt x) * (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) +
        (1 / (2 * Real.sqrt x) * (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) +
          Real.sqrt x * (z ^ 2 * deriv (deriv (Real.besselJ (nZ : ℝ))) (x * z))) : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2_real
  rw [hev_dg.deriv_eq, hd2_C.deriv]
  simp only [besselPotential_apply]
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hreal_eq :
      -((-1 / (4 * x * Real.sqrt x)) * Real.besselJ (nZ : ℝ) (x * z) +
          1 / (2 * Real.sqrt x) * (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) +
          (1 / (2 * Real.sqrt x) * (z * deriv (Real.besselJ (nZ : ℝ)) (x * z)) +
            Real.sqrt x * (z ^ 2 * deriv (deriv (Real.besselJ (nZ : ℝ))) (x * z)))) +
        ((n : ℝ) ^ 2 - 1 / 4) / x ^ 2 * (Real.sqrt x * Real.besselJ (nZ : ℝ) (x * z)) =
      z ^ 2 * (Real.sqrt x * Real.besselJ (nZ : ℝ) (x * z)) := by
    have hnZ : (nZ : ℝ) = (n : ℝ) := by norm_cast
    rw [hnZ] at hode ⊢
    have hxz0 : (x * z) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hx.ne' hz)
    have hode' : deriv (deriv (Real.besselJ (n : ℝ))) (x * z) =
        -(x * z * deriv (Real.besselJ (n : ℝ)) (x * z) +
          ((x * z) ^ 2 - (n : ℝ) ^ 2) * Real.besselJ (n : ℝ) (x * z)) / (x * z) ^ 2 := by
      rw [eq_div_iff hxz0]
      linarith [hode]
    rw [hode']
    field_simp [hx.ne', hz, hs]
    rw [Real.sq_sqrt hx.le]
    ring
  have hc_cast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal_eq
  push_cast at hc_cast
  have hbj : Complex.besselJ (n : ℂ) ((x * z : ℝ) : ℂ) =
      (Real.besselJ (nZ : ℝ) (x * z) : ℂ) := by
    rw [show (n : ℂ) = (nZ : ℂ) by norm_cast, ← Real.ofReal_besselJ_intCast nZ (x * z)]
  rw [hbj]
  convert hc_cast using 2 <;> push_cast <;> rfl

/-- Paper equation `\eqref{bessel}` (`main.tex` L895): `J₁'(x) = (1 / x) J₁(x) - J₂(x)`. -/
theorem hasDerivAt_besselJ_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselJ 1) (1 / x * Real.besselJ 1 x - Real.besselJ 2 x) x := by
  have h1 : (Real.besselJ 1 : ℝ → ℝ) = Real.besselJ ((1 : ℤ) : ℝ) := by simp
  rw [h1]
  refine (Real.hasDerivAt_besselJ_int 1 x).congr_deriv ?_
  have h := Real.two_mul_self_mul_besselJ 1 x
  norm_num at h ⊢
  field_simp [hx]
  linear_combination -h

/-- Creation relation `\eqref{creation1x}` (`main.tex` L953):
`∂_x f_n(x, z) = ((1 + 2n) / (2x)) f_n(x, z) - z f_{n+1}(x, z)` for `x > 0, z ≠ 0`. -/
theorem hasDerivAt_slepianEigenfn_x (n : ℕ) {x z : ℝ} (hx : 0 < x) (hz : z ≠ 0) :
    HasDerivAt (fun t ↦ slepianEigenfn n t z)
      (((2 * (n : ℂ) + 1) / (2 * (x : ℂ))) * slepianEigenfn n x z -
        (z : ℂ) * slepianEigenfn (n + 1) x z) x := by
  have hs : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ))
      (1 / (2 * (Real.sqrt x : ℂ))) x := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (Real.hasDerivAt_sqrt hx.ne')).congr_deriv ?_
    simp [Complex.ofRealCLM_apply]
  have hb := hasDerivAt_complex_besselJ_int_mul (mul_ne_zero hz hx.ne') n
  have hmul := (hs.mul_const ((z : ℂ) ^ (1 / 2 : ℂ))).fun_mul hb
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [slepianEigenfn])
    |>.congr_deriv ?_
  simp only [slepianEigenfn_apply, Nat.cast_add, Nat.cast_one]
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsC : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsq : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  field_simp [hsC, hxC]
  rw [hsq]
  ring

private theorem besselJ_contiguous_C (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    2 * (n : ℂ) * Complex.besselJ n (w : ℂ) =
      (w : ℂ) * Complex.besselJ ((n - 1 : ℕ) : ℂ) (w : ℂ) +
        (w : ℂ) * Complex.besselJ ((n + 1 : ℕ) : ℂ) (w : ℂ) := by
  have hrec := Real.two_mul_self_mul_besselJ (n : ℝ) w
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hrec
  push_cast at h
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hp1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  have hn1R : ((n : ℝ) - 1) = (((n - 1 : ℕ) : ℤ) : ℝ) := by
    rw [hn1]; push_cast; ring
  have hp1R : ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℤ) : ℝ) := by
    rw [hp1]; push_cast; ring
  rw [hn1R, hp1R, show (n : ℝ) = ((n : ℤ) : ℝ) by norm_cast,
    Real.ofReal_besselJ_intCast (n : ℤ) w,
    Real.ofReal_besselJ_intCast, Real.ofReal_besselJ_intCast] at h
  simpa using h

/-- Annihilation relation `\eqref{creation2x}` (`main.tex` L959):
`∂_x f_n(x, z) = ((1 - 2n) / (2x)) f_n(x, z) + z f_{n-1}(x, z)` for `n ≥ 1, x > 0, z ≠ 0`. -/
theorem hasDerivAt_slepianEigenfn_x_sub {n : ℕ} (hn : 1 ≤ n) {x z : ℝ}
    (hx : 0 < x) (hz : z ≠ 0) :
    HasDerivAt (fun t ↦ slepianEigenfn n t z)
      (((1 - 2 * (n : ℂ)) / (2 * (x : ℂ))) * slepianEigenfn n x z +
        (z : ℂ) * slepianEigenfn (n - 1) x z) x := by
  refine (hasDerivAt_slepianEigenfn_x n hx hz).congr_deriv ?_
  have hrecC := besselJ_contiguous_C n hn (x * z)
  simp only [slepianEigenfn_apply]
  push_cast at hrecC ⊢
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp [hxC]
  linear_combination (2 * (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ))) * hrecC

/-- Creation relation `\eqref{creation1z}` (`main.tex` L975):
`∂_z f_n(x, z) = ((1 + 2n) / (2z)) f_n(x, z) - x f_{n+1}(x, z)` for `x ≥ 0, z ≠ 0`. -/
theorem hasDerivAt_slepianEigenfn_z (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : z ≠ 0) :
    HasDerivAt (fun t ↦ slepianEigenfn n x t)
      (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * slepianEigenfn n x z -
        (x : ℂ) * slepianEigenfn (n + 1) x z) z := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [slepianEigenfn_zero_left, Complex.ofReal_zero, sub_zero, mul_zero]
    exact hasDerivAt_const z (0 : ℂ)
  · have hcp := hasDerivAt_ofReal_cpow_half hz
    have hb : HasDerivAt (fun t : ℝ ↦ Complex.besselJ n ((x * t : ℝ) : ℂ))
        (((n : ℂ) / (z : ℂ)) * Complex.besselJ n ((x * z : ℝ) : ℂ) -
          (x : ℂ) * Complex.besselJ ((n : ℂ) + 1) ((x * z : ℝ) : ℂ)) z := by
      refine (hasDerivAt_complex_besselJ_int_mul (mul_ne_zero hx_pos.ne' hz) n
        |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [mul_comm])).congr_deriv ?_
      simp [mul_comm x z]
    have hmul : HasDerivAt (fun t ↦ slepianEigenfn n x t) _ z :=
      ((hcp.const_mul (Real.sqrt x : ℂ)).fun_mul hb).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp only [slepianEigenfn_apply])
    refine hmul.congr_deriv ?_
    simp only [slepianEigenfn_apply, Nat.cast_add, Nat.cast_one]
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    field_simp [hzC]
    ring

/-- Annihilation relation `\eqref{creation2z}` (`main.tex` L981):
`∂_z f_n(x, z) = ((1 - 2n) / (2z)) f_n(x, z) + x f_{n-1}(x, z)` for `n ≥ 1, x ≥ 0, z ≠ 0`. -/
theorem hasDerivAt_slepianEigenfn_z_sub {n : ℕ} (hn : 1 ≤ n) {x z : ℝ}
    (hx : 0 ≤ x) (hz : z ≠ 0) :
    HasDerivAt (fun t ↦ slepianEigenfn n x t)
      (((1 - 2 * (n : ℂ)) / (2 * (z : ℂ))) * slepianEigenfn n x z +
        (x : ℂ) * slepianEigenfn (n - 1) x z) z := by
  refine (hasDerivAt_slepianEigenfn_z n hx hz).congr_deriv ?_
  have hrecC := besselJ_contiguous_C n hn (x * z)
  simp only [slepianEigenfn_apply]
  push_cast at hrecC ⊢
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  field_simp [hzC]
  simp_rw [mul_comm (z : ℂ) (x : ℂ)]
  linear_combination (2 * (Real.sqrt x : ℂ)) * hrecC

/-! ### 3. Fourier Kernel (`ν = -1/2`), Missing-Factor-2 Discrepancy, and Commutation -/

/-- The Fourier time-and-band limiting kernel `K_T(z₁, z₂) = ∫_{-T}^T exp(i(z₁ - z₂)x) dx`
(`main.tex` L328). -/
noncomputable def fourierKernel (T z₁ z₂ : ℝ) : ℂ :=
  ∫ x in (-T)..T, Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))

theorem fourierKernel_def (T z₁ z₂ : ℝ) :
    fourierKernel T z₁ z₂ =
      ∫ x in (-T)..T, Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)) := by
  simp [fourierKernel]

/-- Repaired closed form for `fourierKernel`: `2 sin(T(z₁ - z₂)) / (z₁ - z₂)`. -/
theorem fourierKernel_closedForm {T z₁ z₂ : ℝ} (hdiff : z₁ ≠ z₂) :
    fourierKernel T z₁ z₂ =
      2 * Complex.sin ((T : ℂ) * ((z₁ : ℂ) - (z₂ : ℂ))) / ((z₁ : ℂ) - (z₂ : ℂ)) := by
  let a : ℂ := Complex.I * ((z₁ : ℂ) - (z₂ : ℂ))
  have ha : a ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (Complex.ofReal_injective.ne hdiff))
  let F : ℝ → ℂ := fun x ↦ Complex.exp (a * (x : ℂ)) / a
  have hder : ∀ x ∈ uIcc (-T) T,
      HasDerivAt F (Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) x := by
    intro x _
    have hl : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a x := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
      simpa [Complex.ofRealCLM_apply] using h1.const_mul a
    refine (hl.cexp.div_const a).congr_deriv ?_
    simp [a, mul_div_cancel_right₀ _ ha]
  have hcont : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)) :=
    (Complex.continuous_ofReal.const_mul (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)))).cexp
  rw [fourierKernel_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hcont.intervalIntegrable (-T) T)]
  simp only [F]
  rw [Complex.sin, Complex.ofReal_neg, mul_neg]
  have hpow : Complex.I ^ 2 = -1 := Complex.I_sq
  have hd : ((z₁ : ℂ) - (z₂ : ℂ)) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hdiff)
  field_simp [ha, hd]
  simp only [a]
  rw [show Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * Complex.I =
      Complex.I ^ 2 * ((z₁ : ℂ) - (z₂ : ℂ)) by ring, hpow]
  ring_nf

/-- **Case-1 printed-formula discrepancy for `main.tex` L328**: the literal printed formula
`sin(T(z₁ - z₂)) / (z₁ - z₂)` differs from `∫_{-T}^T exp(i(z₁ - z₂)x) dx` by a factor of `2`. -/
theorem fourierKernel_literal_false :
    ∃ T z₁ z₂ : ℝ, z₁ ≠ z₂ ∧
      fourierKernel T z₁ z₂ ≠
        Complex.sin ((T : ℂ) * ((z₁ : ℂ) - (z₂ : ℂ))) / ((z₁ : ℂ) - (z₂ : ℂ)) := by
  refine ⟨1, Real.pi / 2, 0, by positivity, ?_⟩
  rw [fourierKernel_closedForm (by positivity)]
  simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_zero,
    sub_zero, one_mul, Complex.sin_pi_div_two, mul_one]
  intro heq
  have hnz : ((Real.pi : ℂ) / 2) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  have h1 : (2 : ℂ) = 1 := by
    have := congrArg (· * ((Real.pi : ℂ) / 2)) heq
    simp [div_mul_cancel₀ _ hnz] at this
  norm_num at h1

/-- Classical prolate differential operator `(-D_z (G² - z²) D_z + z² T²) u(z)`
(`main.tex` L332). -/
noncomputable def fourierDiffOp (G T : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv u t) z + (z : ℂ) ^ 2 * T ^ 2 * u z

theorem fourierDiffOp_def (G T : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    fourierDiffOp G T u z =
      -deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv u t) z + (z : ℂ) ^ 2 * T ^ 2 * u z := by
  simp [fourierDiffOp]

private theorem fourierDiffOp_eval_left (G T z₂ z₁ : ℝ) :
    fourierDiffOp (G : ℂ) (T : ℂ) (fun t ↦ fourierKernel T t z₂) z₁ =
      ∫ x in (-T)..T,
        (((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * (x : ℂ) ^ 2 +
          2 * Complex.I * (z₁ : ℂ) * (x : ℂ) + (z₁ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)) := by
  let E : ℝ → ℝ → ℂ := fun t x ↦
    Complex.exp (Complex.I * (Complex.ofRealCLM t - (z₂ : ℂ)) * Complex.ofRealCLM x)
  let E₁ : ℝ → ℝ → ℂ := fun t x ↦ Complex.I * Complex.ofRealCLM x * E t x
  let E₂ : ℝ → ℝ → ℂ := fun t x ↦ -(Complex.ofRealCLM x) ^ 2 * E t x
  have hE : ContDiff ℝ ∞ (Function.uncurry E) := by
    dsimp [Function.uncurry, E]
    exact ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
      contDiff_const)).mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
  have hE₁ : ContDiff ℝ ∞ (Function.uncurry E₁) := by
    dsimp [Function.uncurry, E₁]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul hE
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ fourierKernel T s z₂) (∫ x in (-T)..T, E₁ t x) t := by
    intro t
    have hfk : (fun s ↦ fourierKernel T s z₂) = fun s ↦ ∫ x in (-T)..T, E s x := rfl
    rw [hfk]
    refine (hasDerivAt_intervalIntegral_of_contDiff hE (-T) T t).congr_deriv ?_
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hl : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s : ℂ) - (z₂ : ℂ)) * (x : ℂ))
        (Complex.I * (x : ℂ)) t := by
      have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).sub_const
        (z₂ : ℂ)).const_mul Complex.I |>.mul_const (x : ℂ)
      exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply])
    dsimp only [E, Complex.ofRealCLM_apply]
    rw [hl.cexp.deriv]
    simp [E₁, E]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((G : ℂ) ^ 2 - (t : ℂ) ^ 2) *
      deriv (fun s ↦ fourierKernel T s z₂) t)
      ((-2 * (z₁ : ℂ)) * (∫ x in (-T)..T, E₁ z₁ x) +
        ((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * (∫ x in (-T)..T, E₂ z₁ x)) z₁ := by
    have hcoeff : HasDerivAt (fun t : ℝ ↦ (G : ℂ) ^ 2 - (t : ℂ) ^ 2) (-2 * (z₁ : ℂ)) z₁ := by
      have hp := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z₁ (hasDerivAt_id' z₁)).pow 2)
      exact (hp.const_sub ((G : ℂ) ^ 2)).congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hK₁ : HasDerivAt (fun t ↦ deriv (fun s ↦ fourierKernel T s z₂) t)
        (∫ x in (-T)..T, E₂ z₁ x) z₁ := by
      have hev : (fun t ↦ deriv (fun s ↦ fourierKernel T s z₂) t) =
          fun t ↦ ∫ x in (-T)..T, E₁ t x := funext fun t ↦ (hd1 t).deriv
      rw [hev]
      refine (hasDerivAt_intervalIntegral_of_contDiff hE₁ (-T) T z₁).congr_deriv ?_
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hl : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s : ℂ) - (z₂ : ℂ)) * (x : ℂ))
          (Complex.I * (x : ℂ)) z₁ := by
        have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z₁
          (hasDerivAt_id' z₁)).sub_const (z₂ : ℂ)).const_mul Complex.I |>.mul_const (x : ℂ)
        exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply])
      dsimp only [E₁, E, Complex.ofRealCLM_apply]
      rw [(hl.cexp.const_mul (Complex.I * (x : ℂ))).deriv]
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      dsimp [E₂, E, Complex.ofRealCLM_apply]
      linear_combination ((x : ℂ) ^ 2 * Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) *
        hi2
    refine (hcoeff.fun_mul hK₁).congr_deriv ?_
    rw [(hd1 z₁).deriv]
  have hfk_eq : fourierKernel T z₁ z₂ = ∫ x in (-T)..T, E z₁ x := rfl
  rw [fourierDiffOp_def, hd2.deriv, hfk_eq]
  have hcontE : Continuous fun x : ℝ ↦ E z₁ x := by dsimp [E]; fun_prop
  have hcontE1 : Continuous fun x : ℝ ↦ E₁ z₁ x := by dsimp [E₁]; fun_prop
  have hcontE2 : Continuous fun x : ℝ ↦ E₂ z₁ x := by dsimp [E₂]; fun_prop
  have hc1 : IntervalIntegrable (fun x ↦ (-2 * (z₁ : ℂ)) * E₁ z₁ x) volume (-T) T :=
    (hcontE1.const_mul _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun x ↦ ((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * E₂ z₁ x) volume (-T) T :=
    (hcontE2.const_mul _).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun x ↦ (z₁ : ℂ) ^ 2 * (T : ℂ) ^ 2 * E z₁ x) volume (-T) T :=
    (hcontE.const_mul _).intervalIntegrable _ _
  have hc1' := intervalIntegral.integral_const_mul (μ := volume) (-2 * (z₁ : ℂ))
    (fun x ↦ E₁ z₁ x) (a := -T) (b := T)
  have hc2' := intervalIntegral.integral_const_mul (μ := volume) ((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2)
    (fun x ↦ E₂ z₁ x) (a := -T) (b := T)
  have hc3' := intervalIntegral.integral_const_mul (μ := volume) ((z₁ : ℂ) ^ 2 * (T : ℂ) ^ 2)
    (fun x ↦ E z₁ x) (a := -T) (b := T)
  have hc12_neg : -(∫ x in (-T)..T,
      (-2 * (z₁ : ℂ)) * E₁ z₁ x + ((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * E₂ z₁ x) =
      ∫ x in (-T)..T, -((-2 * (z₁ : ℂ)) * E₁ z₁ x + ((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * E₂ z₁ x) :=
    intervalIntegral.integral_neg.symm
  have hc12_neg' : IntervalIntegrable
      (fun x ↦ -((-2 * (z₁ : ℂ)) * E₁ z₁ x + ((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * E₂ z₁ x))
      volume (-T) T := (hc1.add hc2).neg
  rw [← hc1', ← hc2', ← intervalIntegral.integral_add hc1 hc2, hc12_neg, ← hc3',
    ← intervalIntegral.integral_add hc12_neg' hc3]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp [E, E₁, E₂, Complex.ofRealCLM_apply, Pi.neg_apply]; ring

/-- The Fourier integral kernel `K_T(z₁, z₂) = ∫_{-T}^T exp(i(z₁ - z₂)x) dx` commutes pointwise
with `-D_z(G² - z²)D_z + z² T²` (`main.tex` L328–332). -/
theorem fourierKernel_commutes (G T z₁ z₂ : ℝ) :
    fourierDiffOp (G : ℂ) (T : ℂ) (fun t ↦ fourierKernel T t z₂) z₁ =
      fourierDiffOp (G : ℂ) (T : ℂ) (fun s ↦ fourierKernel T z₁ s) z₂ := by
  have hsymm : ∀ s : ℝ, fourierKernel T z₁ s = fourierKernel T s z₁ := by
    intro s
    rw [fourierKernel_def, fourierKernel_def]
    have hch := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (f := fun x ↦ Complex.exp (Complex.I * ((z₁ : ℂ) - (s : ℂ)) * (x : ℂ)))
    rw [neg_neg] at hch
    rw [← hch]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.ofReal_neg]; ring_nf
  have hrhs : (fun s ↦ fourierKernel T z₁ s) = fun s ↦ fourierKernel T s z₁ := funext hsymm
  rw [hrhs, fourierDiffOp_eval_left G T z₂ z₁, fourierDiffOp_eval_left G T z₁ z₂]
  have hch : (∫ x in (-T)..T,
      (((G : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (x : ℂ) ^ 2 +
        2 * Complex.I * (z₂ : ℂ) * (x : ℂ) + (z₂ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((z₂ : ℂ) - (z₁ : ℂ)) * (x : ℂ))) =
      ∫ x in (-T)..T,
      (((G : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (x : ℂ) ^ 2 -
        2 * Complex.I * (z₂ : ℂ) * (x : ℂ) + (z₂ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)) := by
    have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (f := fun x : ℝ ↦
        (((G : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (x : ℂ) ^ 2 -
          2 * Complex.I * (z₂ : ℂ) * (x : ℂ) + (z₂ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)))
    rw [neg_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.ofReal_neg]; ring_nf
  have hcontE : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)) :=
    (Complex.continuous_ofReal.const_mul (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)))).cexp
  have hI1 : IntervalIntegrable (fun x : ℝ ↦
      (((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * (x : ℂ) ^ 2 +
        2 * Complex.I * (z₁ : ℂ) * (x : ℂ) + (z₁ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) volume (-T) T :=
    ((((Continuous.const_mul (Complex.continuous_ofReal.pow 2) _).add
      (Complex.continuous_ofReal.const_mul _)).add continuous_const).mul
      hcontE).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun x : ℝ ↦
      (((G : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (x : ℂ) ^ 2 -
        2 * Complex.I * (z₂ : ℂ) * (x : ℂ) + (z₂ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
        Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) volume (-T) T :=
    ((((Continuous.const_mul (Complex.continuous_ofReal.pow 2) _).sub
      (Complex.continuous_ofReal.const_mul _)).add continuous_const).mul
      hcontE).intervalIntegrable _ _
  rw [hch, ← sub_eq_zero, ← intervalIntegral.integral_sub hI1 hI2]
  let H : ℝ → ℂ := fun x ↦ -Complex.I * ((z₁ : ℂ) + (z₂ : ℂ)) * ((T : ℂ) ^ 2 - (x : ℂ) ^ 2) *
    Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))
  have hder : ∀ x ∈ uIcc (-T) T, HasDerivAt H
      ((((G : ℂ) ^ 2 - (z₁ : ℂ) ^ 2) * (x : ℂ) ^ 2 +
          2 * Complex.I * (z₁ : ℂ) * (x : ℂ) + (z₁ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ)) -
        (((G : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (x : ℂ) ^ 2 -
          2 * Complex.I * (z₂ : ℂ) * (x : ℂ) + (z₂ : ℂ) ^ 2 * (T : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) x := by
    intro x _
    have hpoly : HasDerivAt (fun t : ℝ ↦
        -Complex.I * ((z₁ : ℂ) + (z₂ : ℂ)) * ((T : ℂ) ^ 2 - (t : ℂ) ^ 2))
        (2 * Complex.I * ((z₁ : ℂ) + (z₂ : ℂ)) * (x : ℂ)) x := by
      have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)).pow 2)
      refine ((h1.const_sub ((T : ℂ) ^ 2)).const_mul
        (-Complex.I * ((z₁ : ℂ) + (z₂ : ℂ)))).congr_deriv ?_
      simp [Complex.ofRealCLM_apply]; ring
    have hexp : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (t : ℂ)))
        (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) *
          Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) x := by
      have hl : HasDerivAt (fun t : ℝ ↦ Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (t : ℂ))
          (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ))) x := by
        have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
        simpa [Complex.ofRealCLM_apply] using h1.const_mul (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)))
      exact hl.cexp.congr_deriv (by ring)
    refine (hpoly.mul hexp).congr_deriv ?_
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(((z₁ : ℂ) + (z₂ : ℂ)) * ((T : ℂ) ^ 2 - (x : ℂ) ^ 2) *
      ((z₁ : ℂ) - (z₂ : ℂ)) * Complex.exp (Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) * (x : ℂ))) * hi2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hI1.sub hI2)]
  simp [H]

/-! ### 4. Slepian Kernel, Smoothness, Christoffel–Darboux Forms, and `𝔸_ν` Commutation -/

/-- Slepian Bessel kernel `K_n(z₁, z₂) = ∫₀ᵀ f_n(x, z₁) f_n(x, z₂) dx` (`\eqref{kernel}`). -/
noncomputable def slepianKernel (n : ℕ) (T z₁ z₂ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, slepianEigenfn n x z₁ * slepianEigenfn n x z₂

theorem slepianKernel_def (n : ℕ) (T z₁ z₂ : ℝ) :
    slepianKernel n T z₁ z₂ =
      ∫ x in (0 : ℝ)..T, slepianEigenfn n x z₁ * slepianEigenfn n x z₂ := by
  simp [slepianKernel]

/-- Smoothness (`C^∞`) of `slepianKernel n T` on `{0}ᶜ × {0}ᶜ` for `T ≥ 0`. -/
theorem slepianKernel_smooth (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ContDiffOn ℝ ∞ (Function.uncurry (slepianKernel n T)) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  let Gfn : (ℝ × ℝ) → ℝ → ℂ := fun p x ↦
    (x : ℂ) * Complex.besselJ n ((x * p.1 : ℝ) : ℂ) * Complex.besselJ n ((x * p.2 : ℝ) : ℂ)
  have hG_cd : ContDiff ℝ ∞ (Function.uncurry Gfn) := by
    have hb : ContDiff ℝ ∞ (fun w : ℝ ↦ Complex.besselJ n (w : ℂ)) := by
      have heq : (fun w : ℝ ↦ Complex.besselJ n (w : ℂ)) =
          fun w : ℝ ↦ (Real.besselJ ((n : ℤ) : ℝ) w : ℂ) :=
        funext fun w ↦ by
          rw [show (n : ℂ) = ((n : ℤ) : ℂ) by norm_cast, ← Real.ofReal_besselJ_intCast (n : ℤ) w]
      rw [heq]; exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_besselJ_int (n : ℤ))
    have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ Complex.besselJ n ((q.2 * q.1.1 : ℝ) : ℂ)) :=
      hb.comp (contDiff_snd.mul (contDiff_fst.comp contDiff_fst))
    have h3 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ Complex.besselJ n ((q.2 * q.1.2 : ℝ) : ℂ)) :=
      hb.comp (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
    exact (h1.mul h2).mul h3
  have hI_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ x in Ioc 0 T, Gfn p x) :=
    ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
      measure_Ioc_lt_top.ne hG_cd
  have hcp₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (1 / 2 : ℂ))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    contDiffOn_ofReal_cpow_half.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hcp₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (1 / 2 : ℂ))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    contDiffOn_ofReal_cpow_half.comp contDiffOn_snd fun _ hp ↦ hp.2
  refine ((hcp₁.mul hcp₂).mul hI_cd.contDiffOn).congr fun p _ ↦ ?_
  dsimp only [Function.uncurry, slepianKernel]
  rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hsq : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx.1.le
  simp only [slepianEigenfn_apply, Gfn]
  linear_combination ((p.1 : ℂ) ^ (1 / 2 : ℂ) * ((p.2 : ℂ) ^ (1 / 2 : ℂ)) *
    Complex.besselJ n ((x * p.1 : ℝ) : ℂ) * Complex.besselJ n ((x * p.2 : ℝ) : ℂ)) * hsq

/-- Slepian kernel is continuous on all of `ℝ × ℝ` for `T ≥ 0`. -/
theorem continuous_slepianKernel (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (Function.uncurry (slepianKernel n T)) := by
  let Gfn : (ℝ × ℝ) → ℝ → ℂ := fun p x ↦
    (x : ℂ) * Complex.besselJ n ((x * p.1 : ℝ) : ℂ) * Complex.besselJ n ((x * p.2 : ℝ) : ℂ)
  have hG_cd : ContDiff ℝ ∞ (Function.uncurry Gfn) := by
    have hb : ContDiff ℝ ∞ (fun w : ℝ ↦ Complex.besselJ n (w : ℂ)) := by
      have heq : (fun w : ℝ ↦ Complex.besselJ n (w : ℂ)) =
          fun w : ℝ ↦ (Real.besselJ ((n : ℤ) : ℝ) w : ℂ) :=
        funext fun w ↦ by
          rw [show (n : ℂ) = ((n : ℤ) : ℂ) by norm_cast, ← Real.ofReal_besselJ_intCast (n : ℤ) w]
      rw [heq]; exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_besselJ_int (n : ℤ))
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (hb.comp (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)))).mul
      (hb.comp (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have hI_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ x in Ioc 0 T, Gfn p x) :=
    ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne hG_cd
  have hcp₁ : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (1 / 2 : ℂ) :=
    (Complex.continuous_ofReal_cpow_const (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)).comp
      continuous_fst
  have hcp₂ : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (1 / 2 : ℂ) :=
    (Complex.continuous_ofReal_cpow_const (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)).comp
      continuous_snd
  have heq : Function.uncurry (slepianKernel n T) =
      fun p : ℝ × ℝ ↦ ((p.1 : ℂ) ^ (1 / 2 : ℂ) * ((p.2 : ℂ) ^ (1 / 2 : ℂ))) *
        ∫ x in Ioc 0 T, Gfn p x := by
    ext p
    dsimp only [Function.uncurry, slepianKernel]
    rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hsq : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hx.1.le
    simp only [slepianEigenfn_apply, Gfn]
    linear_combination ((p.1 : ℂ) ^ (1 / 2 : ℂ) * ((p.2 : ℂ) ^ (1 / 2 : ℂ)) *
      Complex.besselJ n ((x * p.1 : ℝ) : ℂ) * Complex.besselJ n ((x * p.2 : ℝ) : ℂ)) * hsq
  rw [heq]
  exact (hcp₁.mul hcp₂).mul hI_cd.continuous

/-- Christoffel–Darboux closed form for `K_n(z₁, z₂)` (`T ≥ 0`, `z₁, z₂ ≠ 0`, `z₁² ≠ z₂²`). -/
theorem slepianKernel_closedForm (n : ℕ) {T z₁ z₂ : ℝ} (hT : 0 ≤ T)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    slepianKernel n T z₁ z₂ =
      ((z₁ : ℂ) * slepianEigenfn (n + 1) T z₁ * slepianEigenfn n T z₂ -
        (z₂ : ℂ) * slepianEigenfn n T z₁ * slepianEigenfn (n + 1) T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) := by
  let F : ℝ → ℂ := fun t ↦
    ((z₁ : ℂ) * slepianEigenfn (n + 1) t z₁ * slepianEigenfn n t z₂ -
      (z₂ : ℂ) * slepianEigenfn n t z₁ * slepianEigenfn (n + 1) t z₂) /
      ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hI_int : IntervalIntegrable
      (fun x ↦ slepianEigenfn n x z₁ * slepianEigenfn n x z₂) volume 0 T :=
    ((continuous_slepianEigenfn_left n z₁).mul
      (continuous_slepianEigenfn_left n z₂)).intervalIntegrable _ _
  have hF_der : ∀ x ∈ Ioo 0 T, HasDerivAt F (slepianEigenfn n x z₁ * slepianEigenfn n x z₂) x := by
    intro x hx
    have h01 := hasDerivAt_slepianEigenfn_x n hx.1 hz₁
    have h02 := hasDerivAt_slepianEigenfn_x n hx.1 hz₂
    have h11 := hasDerivAt_slepianEigenfn_x_sub (by omega : 1 ≤ n + 1) hx.1 hz₁
    have h12 := hasDerivAt_slepianEigenfn_x_sub (by omega : 1 ≤ n + 1) hx.1 hz₂
    have hcomb := (((h11.const_mul (z₁ : ℂ)).mul h02).sub
      ((h01.const_mul (z₂ : ℂ)).mul h12)).div_const ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
    refine hcomb.congr_deriv ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hxC, hdiff]
    ring
  rw [slepianKernel_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    hF_cont.continuousOn hF_der hI_int]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]

/-- Christoffel–Darboux closed form for `K_{n+1}(z₁, z₂)` expressed in `(f_n, f_{n+1})`. -/
theorem slepianKernel_succ_closedForm (n : ℕ) {T z₁ z₂ : ℝ} (hT : 0 ≤ T)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    slepianKernel (n + 1) T z₁ z₂ =
      ((z₂ : ℂ) * slepianEigenfn (n + 1) T z₁ * slepianEigenfn n T z₂ -
        (z₁ : ℂ) * slepianEigenfn n T z₁ * slepianEigenfn (n + 1) T z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) := by
  let F : ℝ → ℂ := fun t ↦
    ((z₂ : ℂ) * slepianEigenfn (n + 1) t z₁ * slepianEigenfn n t z₂ -
      (z₁ : ℂ) * slepianEigenfn n t z₁ * slepianEigenfn (n + 1) t z₂) /
      ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have hI_int : IntervalIntegrable
      (fun x ↦ slepianEigenfn (n + 1) x z₁ * slepianEigenfn (n + 1) x z₂) volume 0 T :=
    ((continuous_slepianEigenfn_left (n + 1) z₁).mul
      (continuous_slepianEigenfn_left (n + 1) z₂)).intervalIntegrable _ _
  have hF_der : ∀ x ∈ Ioo 0 T,
      HasDerivAt F (slepianEigenfn (n + 1) x z₁ * slepianEigenfn (n + 1) x z₂) x := by
    intro x hx
    have h01 := hasDerivAt_slepianEigenfn_x n hx.1 hz₁
    have h02 := hasDerivAt_slepianEigenfn_x n hx.1 hz₂
    have h11 := hasDerivAt_slepianEigenfn_x_sub (by omega : 1 ≤ n + 1) hx.1 hz₁
    have h12 := hasDerivAt_slepianEigenfn_x_sub (by omega : 1 ≤ n + 1) hx.1 hz₂
    have hcomb := (((h11.const_mul (z₂ : ℂ)).mul h02).sub
      ((h01.const_mul (z₁ : ℂ)).mul h12)).div_const ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
    refine hcomb.congr_deriv ?_
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hxC, hdiff]
    ring
  rw [slepianKernel_def, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    hF_cont.continuousOn hF_der hI_int]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]

/-- Slepian differential operator
`𝔸_ν = -D_z (G² - z²) D_z + z² T² + G² (ν² - 1/4)/z²` (`\eqref{commut}`). -/
noncomputable def slepianDiffOp (G T : ℂ) (ν : ℕ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv u t) z +
    ((z : ℂ) ^ 2 * T ^ 2 + G ^ 2 * (((ν : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2)) * u z

theorem slepianDiffOp_def (G T : ℂ) (ν : ℕ) (u : ℝ → ℂ) (z : ℝ) :
    slepianDiffOp G T ν u z =
      -deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv u t) z +
        ((z : ℂ) ^ 2 * T ^ 2 + G ^ 2 * (((ν : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2)) * u z := by
  simp [slepianDiffOp]

@[simp]
theorem slepianDiffOp_apply (G T : ℂ) (ν : ℕ) (u : ℝ → ℂ) (z : ℝ) :
    slepianDiffOp G T ν u z =
      -deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv u t) z +
        ((z : ℂ) ^ 2 * T ^ 2 + G ^ 2 * (((ν : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2)) * u z := by
  simp [slepianDiffOp]

private theorem slepian4_eq (ν : ℕ) : LOp.slepian4 ν =
    [LPoly.add (LPoly.ofSPoly 2 (SPoly.mono ⟨0, 2, 0, 0⟩ 4))
       (LPoly.ofSPoly (-2) (SPoly.mono ⟨2, 0, 0, 0⟩ (4 * (ν : ℤ) ^ 2 - 1))),
     LPoly.term 1 4,
     LPoly.add (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))] := rfl

/-- Bridge between `4 * 𝔸_ν` (`slepianDiffOp`) and `LOp.eval G T p₁ p₂ (LOp.slepian4 ν)`
for any `C²` function at `z ≠ 0`. -/
theorem eval_slepian4_eq (G T p₁ p₂ : ℂ) (ν : ℕ) {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0)
    (hu : ContDiffAt ℝ 2 u z) :
    LOp.eval G T p₁ p₂ (LOp.slepian4 ν) u z = 4 * slepianDiffOp G T ν u z := by
  have hd : ContDiffAt ℝ 1 (deriv u) z := hu.derivWithin (by norm_num)
  have hdu2 : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
    (hd.differentiableAt (by simp)).hasDerivAt
  have hpoly : HasDerivAt (fun t : ℝ ↦ G ^ 2 - (t : ℂ) ^ 2) (-2 * (z : ℂ)) z := by
    have hp := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_id' z)).pow 2)
    exact (hp.const_sub (G ^ 2)).congr_deriv (by simp [Complex.ofRealCLM_apply])
  have hprod : deriv (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv u t) z =
      (-2 * (z : ℂ)) * deriv u z + (G ^ 2 - (z : ℂ) ^ 2) * deriv (deriv u) z :=
    (hpoly.mul hdu2).deriv
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  rw [slepianDiffOp_apply, hprod, slepian4_eq]
  simp only [LOp.eval_cons, LOp.eval_nil, add_zero, LPoly.eval_add, LPoly.eval_ofSPoly,
    LPoly.eval_term, SPoly.eval_mono, Mono4.eval_apply, pow_zero, mul_one, one_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_neg, zpow_one]
  have hd_eq : deriv (fun s ↦ 2 * deriv u s) z = 2 * deriv (deriv u) z := by
    rw [deriv_const_mul_field]
  rw [hd_eq]
  push_cast
  field_simp [hzC]
  ring

private theorem eval_slepian4_quot_comm (G T p₁ p₂ : ℂ) (n μ : ℕ) (N : BivMod)
    {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    {K : ℝ → ℝ → ℂ} {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0)
    (hK : Function.uncurry K =ᶠ[𝓝 (z₁, z₂)] fun p : ℝ × ℝ ↦
      BivMod.eval G T p₁ p₂ f₀ f₁ N p.1 p.2 / ((p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2)) :
    let d := (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2
    let nv := BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂
    let n1 := BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) z₁ z₂ / 2
    let n11 := BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n (BivMod.step₁ n N)) z₁ z₂ / 4
    let n2 := BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ z₂ / 2
    let n22 := BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n (BivMod.step₂ n N)) z₁ z₂ / 4
    let k0 := nv / d
    let k1 := (n1 * d - nv * (2 * (z₁ : ℂ))) / d ^ 2
    let k11 := ((n11 * d - 2 * nv) * d - 4 * (z₁ : ℂ) * (n1 * d - 2 * (z₁ : ℂ) * nv)) / d ^ 3
    let k2 := (n2 * d + nv * (2 * (z₂ : ℂ))) / d ^ 2
    let k22 := ((n22 * d + 2 * nv) * d + 4 * (z₂ : ℂ) * (n2 * d + 2 * (z₂ : ℂ) * nv)) / d ^ 3
    opEval₁ G T p₁ p₂ (LOp.slepian4 μ) K z₁ z₂ -
      opEval₂ G T p₁ p₂ (LOp.slepian4 μ) K z₁ z₂ =
      (((z₁ : ℂ) ^ 2 - G ^ 2) * (4 * k11) + 4 * (z₁ : ℂ) * (2 * k1) +
        (4 * (z₁ : ℂ) ^ 2 * T ^ 2 + (4 * (μ : ℂ) ^ 2 - 1) * G ^ 2 * (z₁ : ℂ) ^ (-2 : ℤ)) * k0) -
      (((z₂ : ℂ) ^ 2 - G ^ 2) * (4 * k22) + 4 * (z₂ : ℂ) * (2 * k2) +
        (4 * (z₂ : ℂ) ^ 2 * T ^ 2 + (4 * (μ : ℂ) ^ 2 - 1) * G ^ 2 * (z₂ : ℂ) ^ (-2 : ℤ)) * k0) := by
  have h1_ev : (fun t ↦ K t z₂) =ᶠ[𝓝 z₁]
      fun t ↦ BivMod.eval G T p₁ p₂ f₀ f₁ N t z₂ / ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) :=
    hK.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have h2_ev : (fun s ↦ K z₁ s) =ᶠ[𝓝 z₂]
      fun s ↦ BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ s / ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) :=
    hK.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hd1_op : ∀ t : ℝ, t ≠ 0 → (t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      HasDerivAt (fun x ↦ BivMod.eval G T p₁ p₂ f₀ f₁ N x z₂ / ((x : ℂ) ^ 2 - (z₂ : ℂ) ^ 2))
        ((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) t z₂ / 2 * ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
          BivMod.eval G T p₁ p₂ f₀ f₁ N t z₂ * (2 * (t : ℂ))) /
          ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2) t := by
    intro t ht hdt
    have hnum := BivMod.hasDerivAt_eval₁ G T p₁ p₂ n hf₀ hf₁ N ht z₂
    have hden : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      have hp := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).pow 2
      exact (hp.sub_const _).congr_deriv (by simp [Complex.ofRealCLM_apply])
    exact hnum.div hden hdt
  have hd1_2 : HasDerivAt (fun t ↦ (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) t z₂ / 2 *
      ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) - BivMod.eval G T p₁ p₂ f₀ f₁ N t z₂ * (2 * (t : ℂ))) /
      ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2)
      (((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n (BivMod.step₁ n N)) z₁ z₂ / 4 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) - 2 * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂) *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
        4 * (z₁ : ℂ) * (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) z₁ z₂ / 2 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) - 2 * (z₁ : ℂ) * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂)) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 3) z₁ := by
    have hN0 := BivMod.hasDerivAt_eval₁ G T p₁ p₂ n hf₀ hf₁ N hz₁ z₂
    have hN1 := (BivMod.hasDerivAt_eval₁ G T p₁ p₂ n hf₀ hf₁ (BivMod.step₁ n N) hz₁ z₂).div_const 2
    have hD : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) (2 * (z₁ : ℂ)) z₁ := by
      have hp := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z₁ (hasDerivAt_id' z₁)).pow 2
      exact (hp.sub_const _).congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hD2 : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2)
        (2 * ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (2 * (z₁ : ℂ))) z₁ := by
      simpa using hD.fun_pow 2
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ)) 2 z₁ := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z₁ (hasDerivAt_id' z₁)
      simpa [Complex.ofRealCLM_apply] using h1.const_mul 2
    have hnum := (hN1.fun_mul hD).fun_sub (hN0.fun_mul h2t)
    refine (hnum.div hD2 (pow_ne_zero 2 hdiff)).congr_deriv ?_
    field_simp [hdiff]; ring
  have hd2_op : ∀ s : ℝ, s ≠ 0 → (z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2 ≠ 0 →
      HasDerivAt (fun y ↦ BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ y / ((z₁ : ℂ) ^ 2 - (y : ℂ) ^ 2))
        ((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ s / 2 * ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) +
          BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ s * (2 * (s : ℂ))) /
          ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ 2) s := by
    intro s hs hds
    have hnum := BivMod.hasDerivAt_eval₂ G T p₁ p₂ n hf₀ hf₁ N z₁ hs
    have hden : HasDerivAt (fun y : ℝ ↦ (z₁ : ℂ) ^ 2 - (y : ℂ) ^ 2) (-2 * (s : ℂ)) s := by
      have hp := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)).pow 2
      exact (hp.const_sub _).congr_deriv (by simp [Complex.ofRealCLM_apply])
    exact (hnum.div hden hds).congr_deriv (by ring)
  have hd2_2 : HasDerivAt (fun s ↦ (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ s / 2 *
      ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) + BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ s * (2 * (s : ℂ))) /
      ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ 2)
      (((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n (BivMod.step₂ n N)) z₁ z₂ / 4 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) + 2 * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂) *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
        4 * (z₂ : ℂ) * (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ z₂ / 2 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) + 2 * (z₂ : ℂ) * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂)) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 3) z₂ := by
    have hN0 := BivMod.hasDerivAt_eval₂ G T p₁ p₂ n hf₀ hf₁ N z₁ hz₂
    have hN1 := (BivMod.hasDerivAt_eval₂ G T p₁ p₂ n hf₀ hf₁ (BivMod.step₂ n N) z₁ hz₂).div_const 2
    have hD : HasDerivAt (fun s : ℝ ↦ (z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) (-2 * (z₂ : ℂ)) z₂ := by
      have hp := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z₂ (hasDerivAt_id' z₂)).pow 2
      exact (hp.const_sub _).congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hD2 : HasDerivAt (fun s : ℝ ↦ ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ 2)
        (2 * ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) * (-2 * (z₂ : ℂ))) z₂ := by
      simpa using hD.fun_pow 2
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 z₂ := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z₂ (hasDerivAt_id' z₂)
      simpa [Complex.ofRealCLM_apply] using h1.const_mul 2
    have hnum := (hN1.fun_mul hD).fun_add (hN0.fun_mul h2s)
    refine (hnum.div hD2 (pow_ne_zero 2 hdiff)).congr_deriv ?_
    field_simp [hdiff]; ring
  have h1_open : IsOpen {t : ℝ | t ≠ 0 ∧ (t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0} :=
    isOpen_ne.inter (isOpen_ne.preimage ((Complex.continuous_ofReal.pow 2).sub continuous_const))
  have hev_d1 : deriv (fun t ↦ K t z₂) =ᶠ[𝓝 z₁] fun t ↦
      (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) t z₂ / 2 * ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
        BivMod.eval G T p₁ p₂ f₀ f₁ N t z₂ * (2 * (t : ℂ))) / ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2 := by
    have hev_fn : ∀ᶠ t in 𝓝 z₁,
        (fun x ↦ K x z₂) =ᶠ[𝓝 t]
          fun x ↦ BivMod.eval G T p₁ p₂ f₀ f₁ N x z₂ / ((x : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) :=
      h1_ev.eventually_nhds
    filter_upwards [hev_fn, h1_open.mem_nhds ⟨hz₁, hdiff⟩] with t ht ⟨ht0, htd⟩
    rw [ht.deriv_eq, (hd1_op t ht0 htd).deriv]
  have h2_open : IsOpen {s : ℝ | s ≠ 0 ∧ (z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2 ≠ 0} :=
    isOpen_ne.inter (isOpen_ne.preimage (continuous_const.sub (Complex.continuous_ofReal.pow 2)))
  have hev_d2 : deriv (fun s ↦ K z₁ s) =ᶠ[𝓝 z₂] fun s ↦
      (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ s / 2 * ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) +
        BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ s * (2 * (s : ℂ))) / ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ 2 := by
    have hev_fn : ∀ᶠ s in 𝓝 z₂,
        (fun y ↦ K z₁ y) =ᶠ[𝓝 s]
          fun y ↦ BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ y / ((z₁ : ℂ) ^ 2 - (y : ℂ) ^ 2) :=
      h2_ev.eventually_nhds
    filter_upwards [hev_fn, h2_open.mem_nhds ⟨hz₂, hdiff⟩] with s hs ⟨hs0, hsd⟩
    rw [hs.deriv_eq, (hd2_op s hs0 hsd).deriv]
  have hK_val : K z₁ z₂ = BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂ / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) :=
    hK.eq_of_nhds
  have hKd1_val : deriv (fun t ↦ K t z₂) z₁ =
      (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) z₁ z₂ / 2 * ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
        BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂ * (2 * (z₁ : ℂ))) / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2 :=
    hev_d1.eq_of_nhds
  have hKd11_val : deriv (fun t ↦ 2 * deriv (fun x ↦ K x z₂) t) z₁ =
      2 * (((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n (BivMod.step₁ n N)) z₁ z₂ / 4 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) - 2 * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂) *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) -
        4 * (z₁ : ℂ) * (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) z₁ z₂ / 2 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) - 2 * (z₁ : ℂ) * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂)) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 3) := by
    have hfun : (fun t ↦ 2 * deriv (fun x ↦ K x z₂) t) =ᶠ[𝓝 z₁] fun t ↦
        2 * ((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₁ n N) t z₂ / 2 *
          ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) - BivMod.eval G T p₁ p₂ f₀ f₁ N t z₂ * (2 * (t : ℂ))) /
          ((t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2) :=
      hev_d1.mono fun t ht ↦ by dsimp only; rw [ht]
    rw [hfun.deriv_eq, (hd1_2.const_mul 2).deriv]
  have hKd2_val : deriv (fun s ↦ K z₁ s) z₂ =
      (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ z₂ / 2 * ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
        BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂ * (2 * (z₂ : ℂ))) / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 2 :=
    hev_d2.eq_of_nhds
  have hKd22_val : deriv (fun s ↦ 2 * deriv (fun y ↦ K z₁ y) s) z₂ =
      2 * (((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n (BivMod.step₂ n N)) z₁ z₂ / 4 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) + 2 * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂) *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) +
        4 * (z₂ : ℂ) * (BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ z₂ / 2 *
          ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) + 2 * (z₂ : ℂ) * BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ z₂)) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2) ^ 3) := by
    have hfun : (fun s ↦ 2 * deriv (fun y ↦ K z₁ y) s) =ᶠ[𝓝 z₂] fun s ↦
        2 * ((BivMod.eval G T p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ s / 2 *
          ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) + BivMod.eval G T p₁ p₂ f₀ f₁ N z₁ s * (2 * (s : ℂ))) /
          ((z₁ : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ 2) :=
      hev_d2.mono fun s hs ↦ by dsimp only; rw [hs]
    rw [hfun.deriv_eq, (hd2_2.const_mul 2).deriv]
  rw [opEval₁_def, opEval₂_def, slepian4_eq]
  simp only [LOp.eval_cons, LOp.eval_nil, add_zero, LPoly.eval_add, LPoly.eval_ofSPoly,
    LPoly.eval_term, SPoly.eval_mono, Mono4.eval_apply, pow_zero, mul_one, one_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_zero, zpow_one]
  rw [hK_val, hKd1_val, hKd11_val, hKd2_val, hKd22_val]; push_cast; ring

private theorem slepianCommBase_eq (ν₀ μ : ℕ) (useNext : Bool) :
    BivMod.slepianCommBase ν₀ μ useNext =
      let c : ℤ := 4 * ((μ : ℤ) ^ 2 - (ν₀ : ℤ) ^ 2)
      ([],
       if c = 0 then [] else if useNext then [(⟨-1, -2, ⟨2, 0, 0, 0⟩⟩, c)]
         else [(⟨-2, -1, ⟨2, 0, 0, 0⟩⟩, c)],
       if c = 0 then [] else if useNext then [(⟨-2, -1, ⟨2, 0, 0, 0⟩⟩, -c)]
         else [(⟨-1, -2, ⟨2, 0, 0, 0⟩⟩, -c)],
       []) := rfl

/-- Base Slepian commutator identity (`BivMod.slepianCommBase`) verified analytically for the
actual Slepian kernel `K_{ν₀}` (`ν₀ = n` if `useNext = false`, `ν₀ = n + 1` if `useNext = true`). -/
theorem slepianCommBase_spec (G p₁ p₂ : ℂ) {T : ℝ} (hT : 0 ≤ T) (n μ : ℕ) (useNext : Bool)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    let ν₀ := if useNext then n + 1 else n
    opEval₁ G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) (slepianKernel ν₀ T) z₁ z₂ -
      opEval₂ G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) (slepianKernel ν₀ T) z₁ z₂ =
      BivMod.eval G (T : ℂ) p₁ p₂ (fun z ↦ slepianEigenfn n T z)
        (fun z ↦ slepianEigenfn (n + 1) T z) (BivMod.slepianCommBase ν₀ μ useNext) z₁ z₂ := by
  intro ν₀
  let f₀ : ℝ → ℂ := fun z ↦ slepianEigenfn n T z
  let f₁ : ℝ → ℂ := fun z ↦ slepianEigenfn (n + 1) T z
  have hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - (T : ℂ) * f₁ z) z :=
    fun z hz ↦ hasDerivAt_slepianEigenfn_z n hT hz
  have hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + (T : ℂ) * f₀ z) z := by
    intro z hz
    refine (hasDerivAt_slepianEigenfn_z_sub (by omega : 1 ≤ n + 1) hT hz).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  let N : BivMod :=
    if useNext then ([], [(⟨1, 0, ⟨0, 0, 0, 0⟩⟩, -1)], [(⟨0, 1, ⟨0, 0, 0, 0⟩⟩, 1)], [])
    else ([], [(⟨0, 1, ⟨0, 0, 0, 0⟩⟩, -1)], [(⟨1, 0, ⟨0, 0, 0, 0⟩⟩, 1)], [])
  have hS_open : IsOpen {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2 ≠ 0} := by
    refine (isOpen_ne.preimage continuous_fst).inter ((isOpen_ne.preimage continuous_snd).inter
      (isOpen_ne.preimage (((Complex.continuous_ofReal.comp continuous_fst).pow 2).sub
        ((Complex.continuous_ofReal.comp continuous_snd).pow 2))))
  have hK_ev : Function.uncurry (slepianKernel ν₀ T) =ᶠ[𝓝 (z₁, z₂)] fun p : ℝ × ℝ ↦
      BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ N p.1 p.2 / ((p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2) := by
    filter_upwards [hS_open.mem_nhds ⟨hz₁, hz₂, hdiff⟩] with p ⟨hp1, hp2, hpd⟩
    cases useNext <;> simp only [Function.uncurry, ν₀, N, Bool.false_eq_true, ↓reduceIte]
    · rw [slepianKernel_closedForm n hT hp1 hp2 hpd]
      simp [f₀, f₁, BivLPoly.eval_cons, BivLPoly.eval_nil, BivKey.eval_apply, Mono4.eval_apply]
      ring
    · rw [slepianKernel_succ_closedForm n hT hp1 hp2 hpd]
      simp [f₀, f₁, BivLPoly.eval_cons, BivLPoly.eval_nil, BivKey.eval_apply, Mono4.eval_apply]
      ring
  rw [eval_slepian4_quot_comm G (T : ℂ) p₁ p₂ n μ N hf₀ hf₁ hz₁ hz₂ hdiff hK_ev]
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  let N_ev : ℝ → ℝ → ℂ :=
    if useNext then fun a b ↦ (b : ℂ) * f₁ a * f₀ b - (a : ℂ) * f₀ a * f₁ b
    else fun a b ↦ (a : ℂ) * f₁ a * f₀ b - (b : ℂ) * f₀ a * f₁ b
  have hN_eq : ∀ a b : ℝ, BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ N a b = N_ev a b := by
    intro a b
    cases useNext <;> simp [N, N_ev, BivLPoly.eval_cons, BivLPoly.eval_nil, BivKey.eval_apply,
      Mono4.eval_apply] <;> ring
  have hN1_eq : ∀ a b : ℝ, a ≠ 0 →
      BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.step₁ n N) a b =
        2 * deriv (fun t ↦ N_ev t b) a := by
    intro a b ha
    rw [← funext fun t ↦ hN_eq t b,
      (BivMod.hasDerivAt_eval₁ G (T : ℂ) p₁ p₂ n hf₀ hf₁ N ha b).deriv]; ring
  have hN11_eq : BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.step₁ n (BivMod.step₁ n N)) z₁ z₂ =
      4 * deriv (fun t ↦ deriv (fun x ↦ N_ev x z₂) t) z₁ := by
    have hev : (fun t ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.step₁ n N) t z₂) =ᶠ[𝓝 z₁]
        fun t ↦ 2 * deriv (fun x ↦ N_ev x z₂) t :=
      Eventually.mono (isOpen_ne.mem_nhds hz₁) fun t ht ↦ hN1_eq t z₂ ht
    have hd := (BivMod.hasDerivAt_eval₁ G (T : ℂ) p₁ p₂ n hf₀ hf₁ (BivMod.step₁ n N) hz₁ z₂).deriv
    rw [hev.deriv_eq, deriv_const_mul_field] at hd; linear_combination -2 * hd
  have hN2_eq : ∀ a b : ℝ, b ≠ 0 →
      BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.step₂ n N) a b =
        2 * deriv (fun s ↦ N_ev a s) b := by
    intro a b hb
    rw [← funext fun s ↦ hN_eq a s,
      (BivMod.hasDerivAt_eval₂ G (T : ℂ) p₁ p₂ n hf₀ hf₁ N a hb).deriv]; ring
  have hN22_eq : BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.step₂ n (BivMod.step₂ n N)) z₁ z₂ =
      4 * deriv (fun s ↦ deriv (fun y ↦ N_ev z₁ y) s) z₂ := by
    have hev : (fun s ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.step₂ n N) z₁ s) =ᶠ[𝓝 z₂]
        fun s ↦ 2 * deriv (fun y ↦ N_ev z₁ y) s :=
      Eventually.mono (isOpen_ne.mem_nhds hz₂) fun s hs ↦ hN2_eq z₁ s hs
    have hd := (BivMod.hasDerivAt_eval₂ G (T : ℂ) p₁ p₂ n hf₀ hf₁ (BivMod.step₂ n N) z₁ hz₂).deriv
    rw [hev.deriv_eq, deriv_const_mul_field] at hd; linear_combination -2 * hd
  have hofR : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := fun z ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_id' z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
  have hf0_2 : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t))
        ((((n : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2 - (T : ℂ) ^ 2) * f₀ z) z := by
    intro z hz
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hc : HasDerivAt (fun t : ℝ ↦ (2 * (n : ℂ) + 1) / (2 * (t : ℂ)))
        (-(2 * (n : ℂ) + 1) / (2 * (z : ℂ) ^ 2)) z := by
      refine ((((hofR z).const_mul (2 : ℂ)).fun_inv (mul_ne_zero two_ne_zero hzC)).const_mul
        (2 * (n : ℂ) + 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; ring) |>.congr_deriv ?_
      field_simp [hzC]
    refine ((hc.fun_mul (hf₀ z hz)).fun_sub ((hf₁ z hz).const_mul (T : ℂ))).congr_deriv ?_
    field_simp [hzC]; ring
  have hf1_2 : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t))
        (((((n : ℂ) + 1) ^ 2 - 1 / 4) / (z : ℂ) ^ 2 - (T : ℂ) ^ 2) * f₁ z) z := by
    intro z hz
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hc : HasDerivAt (fun t : ℝ ↦ -((2 * (n : ℂ) + 1) / (2 * (t : ℂ))))
        ((2 * (n : ℂ) + 1) / (2 * (z : ℂ) ^ 2)) z := by
      refine ((((hofR z).const_mul (2 : ℂ)).fun_inv (mul_ne_zero two_ne_zero hzC)).const_mul
        (2 * (n : ℂ) + 1)).fun_neg.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; ring) |>.congr_deriv ?_
      field_simp [hzC]
    refine ((hc.fun_mul (hf₁ z hz)).fun_add ((hf₀ z hz).const_mul (T : ℂ))).congr_deriv ?_
    field_simp [hzC]; ring
  rw [hN_eq, hN1_eq z₁ z₂ hz₁, hN11_eq, hN2_eq z₁ z₂ hz₂, hN22_eq]
  have hd_N_z₁ : ∀ t : ℝ, t ≠ 0 → deriv (fun a ↦ N_ev a z₂) t =
      if useNext then
        (z₂ : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t) * f₀ z₂ -
          (f₀ t + (t : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t)) * f₁ z₂
      else
        (f₁ t + (t : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t)) * f₀ z₂ -
          (z₂ : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t) * f₁ z₂ := by
    intro t ht
    cases useNext <;> simp only [N_ev, Bool.false_eq_true, ↓reduceIte]
    · exact ((((hofR t).fun_mul (hf₁ t ht)).mul_const (f₀ z₂)).fun_sub
        (((hf₀ t ht).const_mul (z₂ : ℂ)).mul_const (f₁ z₂))).congr_deriv (by ring) |>.deriv
    · exact (((((hf₁ t ht).const_mul (z₂ : ℂ)).mul_const (f₀ z₂)).fun_sub
        (((hofR t).fun_mul (hf₀ t ht)).mul_const (f₁ z₂)))).congr_deriv (by ring) |>.deriv
  have hd_N_z₂ : ∀ s : ℝ, s ≠ 0 → deriv (fun b ↦ N_ev z₁ b) s =
      if useNext then
        (f₀ s + (s : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₀ s - (T : ℂ) * f₁ s)) * f₁ z₁ -
          (z₁ : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₁ s + (T : ℂ) * f₀ s) * f₀ z₁
      else
        (z₁ : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₀ s - (T : ℂ) * f₁ s) * f₁ z₁ -
          (f₁ s + (s : ℂ) *
            (-((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₁ s + (T : ℂ) * f₀ s)) * f₀ z₁ := by
    intro s hs
    cases useNext <;> simp only [N_ev, Bool.false_eq_true, ↓reduceIte]
    · exact ((((hf₀ s hs).const_mul ((z₁ : ℂ) * f₁ z₁)).fun_sub
        (((hofR s).fun_mul (hf₁ s hs)).const_mul (f₀ z₁))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)).congr_deriv (by ring) |>.deriv
    · exact (((((hofR s).fun_mul (hf₀ s hs)).const_mul (f₁ z₁)).fun_sub
        ((hf₁ s hs).const_mul ((z₁ : ℂ) * f₀ z₁))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)).congr_deriv (by ring) |>.deriv
  have hev_d1 : (fun t ↦ deriv (fun x ↦ N_ev x z₂) t) =ᶠ[𝓝 z₁] fun t ↦
      if useNext then
        (z₂ : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t) * f₀ z₂ -
          (f₀ t + (t : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t)) * f₁ z₂
      else
        (f₁ t + (t : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t)) * f₀ z₂ -
          (z₂ : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t) * f₁ z₂ :=
    Eventually.mono (isOpen_ne.mem_nhds hz₁) fun t ht ↦ hd_N_z₁ t ht
  have hev_d2 : (fun s ↦ deriv (fun y ↦ N_ev z₁ y) s) =ᶠ[𝓝 z₂] fun s ↦
      if useNext then
        (f₀ s + (s : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₀ s - (T : ℂ) * f₁ s)) * f₁ z₁ -
          (z₁ : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₁ s + (T : ℂ) * f₀ s) * f₀ z₁
      else
        (z₁ : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₀ s - (T : ℂ) * f₁ s) * f₁ z₁ -
          (f₁ s + (s : ℂ) *
            (-((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₁ s + (T : ℂ) * f₀ s)) * f₀ z₁ :=
    Eventually.mono (isOpen_ne.mem_nhds hz₂) fun s hs ↦ hd_N_z₂ s hs
  cases useNext
  · have hdd1 : HasDerivAt (fun t : ℝ ↦
        (f₁ t + (t : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t)) * f₀ z₂ -
          (z₂ : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t) * f₁ z₂)
        _ z₁ :=
      (((hf₁ z₁ hz₁).fun_add ((hofR z₁).fun_mul (hf1_2 z₁ hz₁))).mul_const (f₀ z₂)).fun_sub
        (((hf0_2 z₁ hz₁).const_mul (z₂ : ℂ)).mul_const (f₁ z₂))
    have hdd2 : HasDerivAt (fun s : ℝ ↦
        (z₁ : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₀ s - (T : ℂ) * f₁ s) * f₁ z₁ -
          (f₁ s + (s : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₁ s + (T : ℂ) * f₀ s)) * f₀ z₁)
        _ z₂ :=
      (((hf0_2 z₂ hz₂).const_mul (z₁ : ℂ)).mul_const (f₁ z₁)).fun_sub
        (((hf₁ z₂ hz₂).fun_add ((hofR z₂).fun_mul (hf1_2 z₂ hz₂))).mul_const (f₀ z₁))
    have hev_d1' := hev_d1; simp only [Bool.false_eq_true, ↓reduceIte] at hev_d1'
    have hev_d2' := hev_d2; simp only [Bool.false_eq_true, ↓reduceIte] at hev_d2'
    rw [hd_N_z₁ z₁ hz₁, hd_N_z₂ z₂ hz₂, hev_d1'.deriv_eq, hev_d2'.deriv_eq,
      hdd1.deriv, hdd2.deriv, slepianCommBase_eq]
    simp only [ν₀, N_ev, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hc
    · simp only [BivMod.eval_apply, BivLPoly.eval_nil, zero_mul, add_zero]
      have hμn : (μ : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
        have hc' : ((μ : ℤ) ^ 2 - (n : ℤ) ^ 2 : ℤ) = 0 := by omega
        exact_mod_cast sub_eq_zero.mp hc'
      simp only [hμn]; field_simp [hz₁C, hz₂C, hdiff]; ring
    · simp only [BivMod.eval_apply, BivLPoly.eval_nil, BivLPoly.eval_cons, BivKey.eval_apply,
        Mono4.eval_apply, zero_mul, zero_add, add_zero, pow_zero, mul_one, one_mul, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      push_cast; field_simp [hz₁C, hz₂C, hdiff]; ring
  · have hdd1 : HasDerivAt (fun t : ℝ ↦
        (z₂ : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₁ t + (T : ℂ) * f₀ t) * f₀ z₂ -
          (f₀ t + (t : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * f₀ t - (T : ℂ) * f₁ t)) * f₁ z₂)
        _ z₁ :=
      (((hf1_2 z₁ hz₁).const_mul (z₂ : ℂ)).mul_const (f₀ z₂)).fun_sub
        (((hf₀ z₁ hz₁).fun_add ((hofR z₁).fun_mul (hf0_2 z₁ hz₁))).mul_const (f₁ z₂))
    have hdd2 : HasDerivAt (fun s : ℝ ↦
        (f₀ s + (s : ℂ) * (((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₀ s - (T : ℂ) * f₁ s)) * f₁ z₁ -
          (z₁ : ℂ) * (-((2 * (n : ℂ) + 1) / (2 * (s : ℂ))) * f₁ s + (T : ℂ) * f₀ s) * f₀ z₁)
        _ z₂ :=
      (((hf₀ z₂ hz₂).fun_add ((hofR z₂).fun_mul (hf0_2 z₂ hz₂))).mul_const (f₁ z₁)).fun_sub
        (((hf1_2 z₂ hz₂).const_mul (z₁ : ℂ)).mul_const (f₀ z₁))
    have hev_d1' := hev_d1; simp only [↓reduceIte] at hev_d1'
    have hev_d2' := hev_d2; simp only [↓reduceIte] at hev_d2'
    rw [hd_N_z₁ z₁ hz₁, hd_N_z₂ z₂ hz₂, hev_d1'.deriv_eq, hev_d2'.deriv_eq,
      hdd1.deriv, hdd2.deriv, slepianCommBase_eq]
    simp only [ν₀, N_ev, ↓reduceIte]
    split_ifs with hc
    · simp only [BivMod.eval_apply, BivLPoly.eval_nil, zero_mul, add_zero]
      have hμn : (μ : ℂ) ^ 2 = ((n : ℂ) + 1) ^ 2 := by
        have hc' : ((μ : ℤ) ^ 2 - ((n + 1 : ℕ) : ℤ) ^ 2 : ℤ) = 0 := by omega
        have hcC : ((μ : ℂ) ^ 2 - ((n + 1 : ℕ) : ℂ) ^ 2) = 0 := by exact_mod_cast hc'
        simpa [Nat.cast_add, Nat.cast_one] using sub_eq_zero.mp hcC
      simp only [hμn]; field_simp [hz₁C, hz₂C, hdiff]; ring
    · simp only [BivMod.eval_apply, BivLPoly.eval_nil, BivLPoly.eval_cons, BivKey.eval_apply,
        Mono4.eval_apply, zero_mul, zero_add, add_zero, pow_zero, mul_one, one_mul, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      push_cast; field_simp [hz₁C, hz₂C, hdiff]; ring

/-- Slepian's commutation theorem (`\eqref{kernel}` and `\eqref{commut}`):
`𝔸_n(z₁) K_n(z₁, z₂) = 𝔸_n(z₂) K_n(z₁, z₂)` on `{0}ᶜ × {0}ᶜ` for `T ≥ 0`. -/
theorem slepianKernel_commutes (G : ℂ) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    slepianDiffOp G (T : ℂ) n (fun t ↦ slepianKernel n T t z₂) z₁ =
      slepianDiffOp G (T : ℂ) n (fun s ↦ slepianKernel n T z₁ s) z₂ := by
  have hS_open : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
  have hS_ne : ∀ p ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ), p.1 ≠ 0 ∧ p.2 ≠ 0 := fun _ hp ↦ hp
  have hK_cd := slepianKernel_smooth n hT
  have hz_mem : (z₁, z₂) ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) := ⟨hz₁, hz₂⟩
  have h1_cd : ContinuousOn (Function.uncurry
      (opEval₁ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T)))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    (contDiffOn_opEval₁ G (T : ℂ) 0 0 hS_open hS_ne (LOp.slepian4 n) hK_cd).continuousOn
  have h2_cd : ContinuousOn (Function.uncurry
      (opEval₂ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T)))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    (contDiffOn_opEval₂ G (T : ℂ) 0 0 hS_open hS_ne (LOp.slepian4 n) hK_cd).continuousOn
  have hid₁ : ContinuousAt (fun t : ℝ ↦ (t, z₂)) z₁ := continuousAt_id.prodMk continuousAt_const
  have h1_c : ContinuousAt (fun t ↦
      opEval₁ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T) t z₂) z₁ :=
    (h1_cd.continuousAt (hS_open.mem_nhds hz_mem)).comp (f := fun t : ℝ ↦ (t, z₂)) hid₁
  have h2_c : ContinuousAt (fun t ↦
      opEval₂ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T) t z₂) z₁ :=
    (h2_cd.continuousAt (hS_open.mem_nhds hz_mem)).comp (f := fun t : ℝ ↦ (t, z₂)) hid₁
  let V : Set ℝ := ({0, z₂, -z₂} \ {z₁} : Set ℝ)ᶜ
  have hV_fin : ({0, z₂, -z₂} \ {z₁} : Set ℝ).Finite :=
    (((Set.finite_singleton (-z₂)).insert z₂).insert 0).subset Set.sdiff_subset
  have hV_open : IsOpen V := hV_fin.isClosed.isOpen_compl
  have hz₁V : z₁ ∈ V := by simp [V]
  have heq_nhds : ∀ᶠ t in 𝓝[≠] z₁,
      opEval₁ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T) t z₂ =
        opEval₂ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T) t z₂ := by
    have hmem : V ∩ {z₁}ᶜ ∈ 𝓝[≠] z₁ :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds hz₁V)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ⟨htV, htz₁⟩
    have hnot : t ∉ ({0, z₂, -z₂} : Set ℝ) := fun hm ↦ htV ⟨hm, htz₁⟩
    have ht0 : t ≠ 0 := fun h ↦ hnot (by simp [h])
    have htz2 : t ≠ z₂ := fun h ↦ hnot (by simp [h])
    have htmz2 : t ≠ -z₂ := fun h ↦ hnot (by simp [h])
    have hdiff : (t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 := by
      intro hsq
      have hR : t ^ 2 - z₂ ^ 2 = 0 := Complex.ofReal_injective (by push_cast; exact hsq)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hR) with h | h
      · exact htz2 h
      · exact htmz2 h
    have hbase := slepianCommBase_spec G 0 0 hT n n false ht0 hz₂ hdiff
    have hzero : BivMod.eval G (T : ℂ) 0 0 (fun z ↦ slepianEigenfn n T z)
        (fun z ↦ slepianEigenfn (n + 1) T z) (BivMod.slepianCommBase n n false) t z₂ = 0 := by
      rw [slepianCommBase_eq]
      simp [BivMod.eval_apply, BivLPoly.eval_nil]
    simp only [Bool.false_eq_true, ↓reduceIte] at hbase
    rw [hzero] at hbase
    exact sub_eq_zero.mp hbase
  have hop_eq : opEval₁ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T) z₁ z₂ =
      opEval₂ G (T : ℂ) 0 0 (LOp.slepian4 n) (slepianKernel n T) z₁ z₂ :=
    tendsto_nhds_unique_of_eventuallyEq h1_c.continuousWithinAt h2_c.continuousWithinAt heq_nhds
  have hcd1 : ContDiffAt ℝ 2 (fun t ↦ slepianKernel n T t z₂) z₁ :=
    ((hK_cd.contDiffAt (hS_open.mem_nhds hz_mem)).comp z₁
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd2 : ContDiffAt ℝ 2 (fun s ↦ slepianKernel n T z₁ s) z₂ :=
    ((hK_cd.contDiffAt (hS_open.mem_nhds hz_mem)).comp z₂
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [opEval₁_def, opEval₂_def, eval_slepian4_eq G (T : ℂ) 0 0 n hz₁ hcd1,
    eval_slepian4_eq G (T : ℂ) 0 0 n hz₂ hcd2] at hop_eq
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hop_eq

end Papers.arxiv_2107_00688
