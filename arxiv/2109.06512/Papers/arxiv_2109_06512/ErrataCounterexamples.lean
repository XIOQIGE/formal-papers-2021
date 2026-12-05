module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06512.Preliminaries
public import Papers.arxiv_2109_06512.TrajectoryWitness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Compiling Counterexamples for Printed Formula Discrepancies (`arXiv:2109.06512v1`)

This module provides compiling counterexamples on genuine solutions for the three typographical
discrepancies recorded in `README.md#formalization-notes` for `arXiv:2109.06512v1`:

1. **Toda chain (`main.tex`, line 51)**: the printed equation
   `(z_n)''_{tt} = e^{z_{n+1}-z_n} - e^{z_{n+1}-z_n}` has identically zero right-hand side,
   whereas the classical 1-soliton solution `todaSoliton` solves `IsTodaChainSol` on `Set.univ`
   and has nonzero acceleration at `(n, t) = (0, 0)`.
2. **Small-dispersion nonlinear Schrödinger equation (`main.tex`, line 83, Eq. (1.1))**:
   the printed equation `-i \varepsilon q'_t = \varepsilon^2 q''_{xx} + 2 \delta |q|^2 q = 0`
   contains a trailing `= 0`, which fails on the genuine plane-wave solution `nlsPlaneWave`
   solving `IsSemiclassicalNLSSol 1 1` on `Set.univ`.
3. **Coefficients `b_6` and `b_7` (`main.tex`, lines 231 & 237)**: `a_3` is written without its
   second argument `z` in `b_6(R)` and in the last term of `b_7(R, z)`, which differs from
   `a_3(R, z)` at `(R, z) = (1, 1)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_06512

open scoped ContDiff

/-! ### 1. Toda Chain 1-Soliton Counterexample (`main.tex`, line 51) -/

/-- Classical 1-soliton solution
`z_n(t) = log((1 + e^{2(n+1) - 2 sinh(1) t}) / (1 + e^{2n - 2 sinh(1) t}))` of the Toda lattice. -/
def todaSoliton (n : ℤ) (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp (2 * ((n : ℝ) + 1) - 2 * Real.sinh 1 * t)) -
    Real.log (1 + Real.exp (2 * (n : ℝ) - 2 * Real.sinh 1 * t))

private lemma hasDerivAt_lin_sub (α β t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ α - β * τ) (-β) t := by
  have h : HasDerivAt (fun τ : ℝ ↦ α - β * τ) (0 - β * 1) t :=
    (hasDerivAt_const t α).sub ((hasDerivAt_id t).const_mul β)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_log_one_add_exp (α β t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (1 + Real.exp (α - β * τ)))
      (-β * Real.exp (α - β * t) / (1 + Real.exp (α - β * t))) t := by
  have hexp_pos : 0 < 1 + Real.exp (α - β * t) := by positivity
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (α - β * τ))
      (Real.exp (α - β * t) * (-β)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (α - β * t)).comp t (hasDerivAt_lin_sub α β t)
  have hadd : HasDerivAt (fun τ : ℝ ↦ 1 + Real.exp (α - β * τ))
      (Real.exp (α - β * t) * (-β)) t :=
    hexp.const_add 1
  refine (hadd.log hexp_pos.ne').congr_deriv ?_
  ring

private lemma deriv_log_one_add_exp (α β t : ℝ) :
    deriv (fun τ : ℝ ↦ Real.log (1 + Real.exp (α - β * τ))) t =
      -β * Real.exp (α - β * t) / (1 + Real.exp (α - β * t)) :=
  (hasDerivAt_log_one_add_exp α β t).deriv

private lemma hasDerivAt_quot_exp (α β t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ -β * Real.exp (α - β * τ) / (1 + Real.exp (α - β * τ)))
      (β ^ 2 * Real.exp (α - β * t) / (1 + Real.exp (α - β * t)) ^ 2) t := by
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (α - β * τ))
      (Real.exp (α - β * t) * (-β)) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (α - β * t)).comp t (hasDerivAt_lin_sub α β t)
  have hnum : HasDerivAt (fun τ : ℝ ↦ -β * Real.exp (α - β * τ))
      (-β * (Real.exp (α - β * t) * (-β))) t :=
    hexp.const_mul (-β)
  have hden : HasDerivAt (fun τ : ℝ ↦ 1 + Real.exp (α - β * τ))
      (Real.exp (α - β * t) * (-β)) t :=
    hexp.const_add 1
  have hden_ne : 1 + Real.exp (α - β * t) ≠ 0 := by positivity
  refine (hnum.div hden hden_ne).congr_deriv ?_
  field_simp [hden_ne]
  ring

private lemma second_deriv_log_one_add_exp (α β t : ℝ) :
    deriv (deriv (fun τ : ℝ ↦ Real.log (1 + Real.exp (α - β * τ)))) t =
      β ^ 2 * Real.exp (α - β * t) / (1 + Real.exp (α - β * t)) ^ 2 := by
  have heq : deriv (fun τ : ℝ ↦ Real.log (1 + Real.exp (α - β * τ))) =
      fun τ : ℝ ↦ -β * Real.exp (α - β * τ) / (1 + Real.exp (α - β * τ)) :=
    funext (deriv_log_one_add_exp α β)
  rw [heq]
  exact (hasDerivAt_quot_exp α β t).deriv

private lemma sinh_one_sq_identity (α t : ℝ) :
    (2 * Real.sinh 1) ^ 2 * Real.exp (α - 2 * Real.sinh 1 * t) /
        (1 + Real.exp (α - 2 * Real.sinh 1 * t)) ^ 2 =
      Real.exp ((Real.log (1 + Real.exp ((α + 2) - 2 * Real.sinh 1 * t)) -
        Real.log (1 + Real.exp (α - 2 * Real.sinh 1 * t))) -
        (Real.log (1 + Real.exp (α - 2 * Real.sinh 1 * t)) -
          Real.log (1 + Real.exp ((α - 2) - 2 * Real.sinh 1 * t)))) - 1 := by
  set X : ℝ := Real.exp (α - 2 * Real.sinh 1 * t)
  set e : ℝ := Real.exp 1
  have hX : 0 < X := Real.exp_pos _
  have he : 0 < e := Real.exp_pos 1
  have hp : Real.exp ((α + 2) - 2 * Real.sinh 1 * t) = e ^ 2 * X := by
    dsimp only [X, e]
    rw [show (α + 2) - 2 * Real.sinh 1 * t = (α - 2 * Real.sinh 1 * t) + (1 + 1) by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hm : Real.exp ((α - 2) - 2 * Real.sinh 1 * t) = e⁻¹ ^ 2 * X := by
    dsimp only [X, e]
    rw [show (α - 2) - 2 * Real.sinh 1 * t = (α - 2 * Real.sinh 1 * t) + (-1 + -1) by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg]
    ring
  have hsinh : 2 * Real.sinh 1 = e - e⁻¹ := by
    rw [Real.sinh_eq, Real.exp_neg]
    ring
  have h1 : 0 < 1 + e ^ 2 * X := by positivity
  have h2 : 0 < 1 + X := by positivity
  have h3 : 0 < 1 + e⁻¹ ^ 2 * X := by positivity
  rw [hp, hm, hsinh]
  have hlog : (Real.log (1 + e ^ 2 * X) - Real.log (1 + X)) -
      (Real.log (1 + X) - Real.log (1 + e⁻¹ ^ 2 * X)) =
      Real.log ((1 + e ^ 2 * X) * (1 + e⁻¹ ^ 2 * X) / (1 + X) ^ 2) := by
    rw [Real.log_div (mul_pos h1 h3).ne' (pow_ne_zero 2 h2.ne'),
      Real.log_mul h1.ne' h3.ne', Real.log_pow]
    push_cast
    ring
  rw [hlog, Real.exp_log (div_pos (mul_pos h1 h3) (pow_pos h2 2))]
  field_simp [h2.ne', he.ne']
  ring

/-- `todaSoliton` solves the Toda chain `(z_n)''_{tt} = e^{z_{n+1} - z_n} - e^{z_n - z_{n-1}}`
globally on `Set.univ`. -/
theorem isTodaChainSol_todaSoliton : IsTodaChainSol todaSoliton Set.univ := by
  refine ⟨isOpen_univ, fun n t _ ↦ ?_⟩
  have hfun : todaSoliton n =
      (fun τ : ℝ ↦ Real.log (1 + Real.exp (2 * ((n : ℝ) + 1) - 2 * Real.sinh 1 * τ))) -
        (fun τ : ℝ ↦ Real.log (1 + Real.exp (2 * (n : ℝ) - 2 * Real.sinh 1 * τ))) :=
    funext fun τ ↦ rfl
  have hd1 : deriv (todaSoliton n) =
      (fun τ : ℝ ↦ -(2 * Real.sinh 1) * Real.exp (2 * ((n : ℝ) + 1) - 2 * Real.sinh 1 * τ) /
        (1 + Real.exp (2 * ((n : ℝ) + 1) - 2 * Real.sinh 1 * τ))) -
      (fun τ : ℝ ↦ -(2 * Real.sinh 1) * Real.exp (2 * (n : ℝ) - 2 * Real.sinh 1 * τ) /
        (1 + Real.exp (2 * (n : ℝ) - 2 * Real.sinh 1 * τ))) := by
    ext τ
    rw [hfun, Pi.sub_apply, deriv_sub
      ((hasDerivAt_log_one_add_exp _ _ τ).differentiableAt)
      ((hasDerivAt_log_one_add_exp _ _ τ).differentiableAt),
      deriv_log_one_add_exp, deriv_log_one_add_exp]
  have hd2 : deriv (deriv (todaSoliton n)) t =
      (2 * Real.sinh 1) ^ 2 * Real.exp (2 * ((n : ℝ) + 1) - 2 * Real.sinh 1 * t) /
        (1 + Real.exp (2 * ((n : ℝ) + 1) - 2 * Real.sinh 1 * t)) ^ 2 -
      (2 * Real.sinh 1) ^ 2 * Real.exp (2 * (n : ℝ) - 2 * Real.sinh 1 * t) /
        (1 + Real.exp (2 * (n : ℝ) - 2 * Real.sinh 1 * t)) ^ 2 := by
    rw [hd1, deriv_sub
      (hasDerivAt_quot_exp _ _ t).differentiableAt
      (hasDerivAt_quot_exp _ _ t).differentiableAt,
      (hasDerivAt_quot_exp _ _ t).deriv, (hasDerivAt_quot_exp _ _ t).deriv]
  rw [hd2, sinh_one_sq_identity (2 * ((n : ℝ) + 1)) t, sinh_one_sq_identity (2 * (n : ℝ)) t]
  have h1 : (2 * ((n : ℝ) + 1)) + 2 = 2 * (((n + 1 : ℤ) : ℝ) + 1) := by
    rw [Int.cast_add, Int.cast_one]; ring
  have h2 : (2 * ((n : ℝ) + 1)) - 2 = 2 * (n : ℝ) := by ring
  have h3 : (2 * (n : ℝ)) + 2 = 2 * ((n + 1 : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_one]; ring
  have h4 : (2 * (n : ℝ)) - 2 = 2 * ((n - 1 : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_one]; ring
  have h5 : 2 * ((n : ℝ) + 1) = 2 * ((n + 1 : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_one]
  have h6 : 2 * (n : ℝ) = 2 * (((n - 1 : ℤ) : ℝ) + 1) := by
    rw [Int.cast_sub, Int.cast_one]; ring
  dsimp only [todaSoliton]
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- At `(n, t) = (0, 0)`, the printed Toda right-hand side `e^{z_1 - z_0} - e^{z_1 - z_0}` vanishes,
whereas `(z_0)''_{tt}(0) ≠ 0`. -/
theorem todaSoliton_printed_rhs_counterexample :
    Real.exp (todaSoliton 1 0 - todaSoliton 0 0) -
        Real.exp (todaSoliton 1 0 - todaSoliton 0 0) = 0 ∧
      deriv (deriv (todaSoliton 0)) 0 ≠ 0 := by
  refine ⟨sub_self _, ?_⟩
  have hode := isTodaChainSol_todaSoliton.2 0 0 (Set.mem_univ 0)
  rw [hode]
  have h1 := sinh_one_sq_identity (2 * (((0 : ℤ) : ℝ) + 1)) 0
  have h2 := sinh_one_sq_identity (2 * ((0 : ℤ) : ℝ)) 0
  have h1' : (2 * (((0 : ℤ) : ℝ) + 1)) + 2 = 2 * (((1 : ℤ) : ℝ) + 1) := by norm_num
  have h2' : (2 * (((0 : ℤ) : ℝ) + 1)) - 2 = 2 * ((0 : ℤ) : ℝ) := by norm_num
  have h3' : (2 * ((0 : ℤ) : ℝ)) + 2 = 2 * ((1 : ℤ) : ℝ) := by norm_num
  have h4' : (2 * ((0 : ℤ) : ℝ)) - 2 = 2 * ((-1 : ℤ) : ℝ) := by norm_num
  have h5' : 2 * (((0 : ℤ) : ℝ) + 1) = 2 * ((1 : ℤ) : ℝ) := by norm_num
  have h6' : 2 * ((0 : ℤ) : ℝ) = 2 * (((-1 : ℤ) : ℝ) + 1) := by norm_num
  rw [h1', h2', h5'] at h1
  rw [h3', h4', h6'] at h2
  have hdiff : Real.exp (todaSoliton (0 + 1) 0 - todaSoliton 0 0) -
      Real.exp (todaSoliton 0 0 - todaSoliton (0 - 1) 0) =
      (2 * Real.sinh 1) ^ 2 * Real.exp 2 / (1 + Real.exp 2) ^ 2 -
        (2 * Real.sinh 1) ^ 2 * Real.exp 0 / (1 + Real.exp 0) ^ 2 := by
    have hcalc : Real.exp (todaSoliton (0 + 1) 0 - todaSoliton 0 0) -
        Real.exp (todaSoliton 0 0 - todaSoliton (0 - 1) 0) =
        (Real.exp (todaSoliton (0 + 1) 0 - todaSoliton 0 0) - 1) -
          (Real.exp (todaSoliton 0 0 - todaSoliton (0 - 1) 0) - 1) := by ring
    rw [hcalc]
    dsimp only [todaSoliton]
    norm_num at h1 h2 ⊢
    linarith
  rw [hdiff]
  have hsinh_ne : 2 * Real.sinh 1 ≠ 0 := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have he2_ne1 : Real.exp 2 ≠ 1 := by
    have hgt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  intro h0
  have h1pos : 0 < 1 + Real.exp 2 := by positivity
  rw [Real.exp_zero] at h0
  field_simp [h1pos.ne'] at h0
  have hfac : (2 * Real.sinh 1) ^ 2 * (Real.exp 2 - 1) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hs | he
  · exact hsinh_ne (sq_eq_zero_iff.mp hs)
  · exact he2_ne1 (sub_eq_zero.mp (sq_eq_zero_iff.mp he))

/-! ### 2. Small-Dispersion NLS Plane-Wave Counterexample (`main.tex`, line 83) -/

/-- Exact plane-wave solution `q(t, x) = exp(i (x + t))` of the small-dispersion nonlinear
Schrödinger equation at `ε = 1, δ = 1`. -/
def nlsPlaneWave (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x : ℂ) + (t : ℂ)))

/-- `nlsPlaneWave` solves `IsSemiclassicalNLSSol 1 1` globally on `Set.univ`. -/
theorem isSemiclassicalNLSSol_nlsPlaneWave :
    IsSemiclassicalNLSSol 1 1 nlsPlaneWave Set.univ := by
  have hcd : ContDiff ℝ 2 (Function.uncurry nlsPlaneWave) := by
    have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.I * ((p.2 : ℂ) + (p.1 : ℂ))) :=
      contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
          (Complex.ofRealCLM.contDiff.comp contDiff_fst))
    exact Complex.contDiff_exp.comp hlin
  refine ⟨isOpen_univ, hcd.contDiffOn, fun ⟨t, x⟩ _ ↦ ?_⟩
  have hdt : dtC nlsPlaneWave t x = Complex.I * nlsPlaneWave t x := by
    have hd : HasDerivAt (fun τ : ℝ ↦ nlsPlaneWave τ x) (Complex.I * nlsPlaneWave t x) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((x : ℂ) + (τ : ℂ))) Complex.I t := by
        simpa using ((hasDerivAt_const t (x : ℂ)).add Complex.ofRealCLM.hasDerivAt).const_mul
          Complex.I
      simpa [nlsPlaneWave, Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp t h1
    rw [dtC_apply, hd.deriv]
  have hdx_fun : dxC nlsPlaneWave t = fun y : ℝ ↦ Complex.I * nlsPlaneWave t y := by
    ext y
    have hd : HasDerivAt (nlsPlaneWave t) (Complex.I * nlsPlaneWave t y) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ Complex.I * ((z : ℂ) + (t : ℂ))) Complex.I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt.add (hasDerivAt_const y (t : ℂ))).const_mul
          Complex.I
      change HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * ((z : ℂ) + (t : ℂ))))
        (Complex.I * Complex.exp (Complex.I * ((y : ℂ) + (t : ℂ)))) y
      simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp y h1
    rw [dxC_apply, hd.deriv]
  have hdxx : dxxC nlsPlaneWave t x = -nlsPlaneWave t x := by
    rw [dxxC_eq_deriv_dxC, hdx_fun]
    have hd : HasDerivAt (fun y : ℝ ↦ Complex.I * nlsPlaneWave t y) (-nlsPlaneWave t x) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ Complex.I * ((z : ℂ) + (t : ℂ))) Complex.I x := by
        simpa using (Complex.ofRealCLM.hasDerivAt.add (hasDerivAt_const x (t : ℂ))).const_mul
          Complex.I
      have h2 := ((Complex.hasDerivAt_exp _).comp x h1).const_mul Complex.I
      refine h2.congr_deriv ?_
      dsimp only [nlsPlaneWave, Function.comp_def]
      calc Complex.I * (Complex.exp (Complex.I * ((x : ℂ) + (t : ℂ))) * Complex.I)
          = Complex.I ^ 2 * Complex.exp (Complex.I * ((x : ℂ) + (t : ℂ))) := by ring
        _ = -Complex.exp (Complex.I * ((x : ℂ) + (t : ℂ))) := by rw [Complex.I_sq]; ring
    exact hd.deriv
  have hnorm : Complex.normSq (nlsPlaneWave t x) = 1 := by
    dsimp only [nlsPlaneWave]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  rw [hdt, hdxx, hnorm]
  push_cast
  calc -Complex.I * 1 * (Complex.I * nlsPlaneWave t x)
      = -(Complex.I ^ 2) * nlsPlaneWave t x := by ring
    _ = nlsPlaneWave t x := by rw [Complex.I_sq]; ring
    _ = 1 ^ 2 * (-nlsPlaneWave t x) + 2 * 1 * 1 * nlsPlaneWave t x := by ring

/-- At `(t, x) = (0, 0)`, the right-hand side `\varepsilon^2 q''_{xx} + 2 \delta |q|^2 q` of
Eq. (1.1) equals `1 ≠ 0`, refuting the trailing `= 0` in `main.tex` line 83. -/
theorem nlsPlaneWave_printed_trailing_zero_counterexample :
    (1 : ℂ) ^ 2 * dxxC nlsPlaneWave 0 0 +
      2 * (1 : ℂ) * (Complex.normSq (nlsPlaneWave 0 0) : ℂ) * nlsPlaneWave 0 0 ≠ 0 := by
  have hpde := isSemiclassicalNLSSol_nlsPlaneWave.2.2 (0, 0) (Set.mem_univ (0, 0))
  dsimp only at hpde
  simp only [Complex.ofReal_one] at hpde
  rw [← hpde]
  have hdt : dtC nlsPlaneWave 0 0 = Complex.I := by
    have hd : HasDerivAt (fun τ : ℝ ↦ nlsPlaneWave τ 0) Complex.I 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((0 : ℂ) + (τ : ℂ))) Complex.I 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).add Complex.ofRealCLM.hasDerivAt).const_mul
          Complex.I
      simpa [nlsPlaneWave, Function.comp_def] using (Complex.hasDerivAt_exp _).comp (0 : ℝ) h1
    rw [dtC_apply, hd.deriv]
  rw [hdt]
  calc -Complex.I * 1 * Complex.I = -(Complex.I ^ 2) := by ring
    _ = 1 := by rw [Complex.I_sq]; ring
    _ ≠ 0 := one_ne_zero

/-! ### 3. Omitted `z`-Argument Counterexample in `b_6` and `b_7` (`main.tex`, lines 231 & 237) -/

/-- Substituting `a_3(R, 0)` for `a_3(R, z)` changes `b_6` at `(R, z) = (1, 1)`. -/
theorem coeffB6With_printed_ne_corrected :
    coeffB6With (1 : ℂ) (coeffA3 (1 : ℂ) (0 : ℂ)) (branchSqrt (1 : ℂ)) ≠
      coeffB6With (1 : ℂ) (coeffA3 (1 : ℂ) (1 : ℂ)) (branchSqrt (1 : ℂ)) := by
  rw [coeffB6With_def, coeffB6With_def, coeffA3_def, coeffA3_def, coeffA5_def]
  have hs21 : (Real.sqrt 21 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 21)).ne'
  intro h0
  have hdiff : (1 : ℂ) / 220 * (19188 * (Real.sqrt 21 : ℂ) *
      ((1 : ℂ) ^ 6 - 503 / 3198 * (1 : ℂ) ^ 4 + 25 / 6396 * (1 : ℂ) ^ 2 - 1 / 115128) *
      (1 : ℂ) * ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (0 : ℂ) / 14 -
        ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (1 : ℂ) / 14))) = 0 := by
    linear_combination h0
  have hnum : (1 : ℂ) / 220 * (19188 *
      ((1 : ℂ) ^ 6 - 503 / 3198 * (1 : ℂ) ^ 4 + 25 / 6396 * (1 : ℂ) ^ 2 - 1 / 115128) *
      (1 : ℂ) * ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (0 : ℂ) / 14 -
        ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (1 : ℂ) / 14))) ≠ 0 := by norm_num
  apply hnum
  have hfac : (Real.sqrt 21 : ℂ) * ((1 : ℂ) / 220 * (19188 *
      ((1 : ℂ) ^ 6 - 503 / 3198 * (1 : ℂ) ^ 4 + 25 / 6396 * (1 : ℂ) ^ 2 - 1 / 115128) *
      (1 : ℂ) * ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (0 : ℂ) / 14 -
        ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (1 : ℂ) / 14)))) = 0 := by
    linear_combination hdiff
  exact (mul_eq_zero.mp hfac).resolve_left hs21

/-- Substituting `a_3(R, 0)` for `a_3(R, z)` in the last term changes `b_7` at `(R, z) = (1, 1)`. -/
theorem coeffB7With_printed_ne_corrected :
    coeffB7With (1 : ℂ) (1 : ℂ) (coeffA3 (1 : ℂ) (0 : ℂ)) (branchSqrt (1 : ℂ)) ≠
      coeffB7With (1 : ℂ) (1 : ℂ) (coeffA3 (1 : ℂ) (1 : ℂ)) (branchSqrt (1 : ℂ)) := by
  rw [coeffB7With_def, coeffB7With_def, coeffA3_def, coeffA3_def, coeffA5_def]
  have hs21 : (Real.sqrt 21 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 21)).ne'
  have hs1 : branchSqrt (1 : ℂ) ≠ 0 := fun h0 ↦ by
    have hsq := branchSqrt_sq (1 : ℂ)
    rw [h0] at hsq
    norm_num at hsq
  intro h0
  have hdiff : -124338240 * (1 : ℂ) * (7 * (Real.sqrt 21 : ℂ) *
      ((1 : ℂ) ^ 6 - 503 / 3198 * (1 : ℂ) ^ 4 + 25 / 6396 * (1 : ℂ) ^ 2 - 1 / 115128) *
      branchSqrt (1 : ℂ) *
      (((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (0 : ℂ) / 14) -
        ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (1 : ℂ) / 14))) = 0 := by
    linear_combination h0
  have hnum : -124338240 * (1 : ℂ) * (7 *
      ((1 : ℂ) ^ 6 - 503 / 3198 * (1 : ℂ) ^ 4 + 25 / 6396 * (1 : ℂ) ^ 2 - 1 / 115128) *
      (((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (0 : ℂ) / 14) -
        ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (1 : ℂ) / 14))) ≠ 0 := by norm_num
  apply hnum
  have hfac : ((Real.sqrt 21 : ℂ) * branchSqrt (1 : ℂ)) *
      (-124338240 * (1 : ℂ) * (7 *
        ((1 : ℂ) ^ 6 - 503 / 3198 * (1 : ℂ) ^ 4 + 25 / 6396 * (1 : ℂ) ^ 2 - 1 / 115128) *
        (((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (0 : ℂ) / 14) -
          ((1 : ℂ) ^ 3 - 2 * (1 : ℂ) / 7 + (1 : ℂ) / 14)))) = 0 := by
    linear_combination hdiff
  exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hs21 hs1)

end Papers.arxiv_2109_06512
