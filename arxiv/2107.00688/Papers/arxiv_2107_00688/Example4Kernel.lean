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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.BispectralTheta
public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.Example4Algebra
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.SlepianPolyComm
public import Papers.arxiv_2107_00688.ThetaPotentials

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2107_00688.Darboux

/-!
# Section 5.4 (Example 4): Integral Kernel `K₄`, Smoothness, and Closed Form

Definition of the Section 5.4 Darboux integral kernel `K₄` (`\eqref{newkernel4}`), continuity on
`ℝ × ℝ` and `C^∞` smoothness on `{0}ᶜ × {0}ᶜ`, denominator polynomial `D₄(T, t₃, t₄)`, and
Christoffel–Darboux split-kernel closed form in `(f₂, f₃)` for `arXiv:2107.00688`.

## Main declarations

* `Papers.arxiv_2107_00688.K₄`, `K₄_def`, `K₄_apply`, `K₄_continuous_and_smooth`.
* `Papers.arxiv_2107_00688.D₄`, `D₄_def`, `D₄_apply`, `D₄_eq_redTheta₅`, `D₄_ne_zero`,
  `eval_dDenom₄`.
* `Papers.arxiv_2107_00688.K₄_closedForm`, `K₄_eq_splitKernel`.

## Source correspondence

* Section 5.4 (`\eqref{fourthDarboux}`–`\eqref{newkernel4}`, `main.tex` lines 1389–1431) of
  `main.tex` (`arXiv:2107.00688`).
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval

/-- Integral kernel `K₄(t₃, t₄, T, z₁, z₂) = ∫₀ᵀ \widetilde{f}_4(t₃, t₄, x, z₁)
\widetilde{f}_4(t₃, t₄, x, z₂) dx` (`\eqref{newkernel4}`, `main.tex` L1426–1427). -/
noncomputable def K₄ (t₃ t₄ T z₁ z₂ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂

theorem K₄_def (t₃ t₄ T : ℝ) :
    K₄ t₃ t₄ T = fun z₁ z₂ ↦ ∫ x in (0 : ℝ)..T, ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂ := by
  ext z₁ z₂; simp [K₄]

@[simp]
theorem K₄_apply (t₃ t₄ T z₁ z₂ : ℝ) :
    K₄ t₃ t₄ T z₁ z₂ = ∫ x in (0 : ℝ)..T, ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂ := by
  simp [K₄]

private noncomputable def redFtilde₄ (t₃ t₄ x z : ℝ) : ℂ :=
  ((x : ℂ) * (z : ℂ)) *
    (((7 / 3 : ℂ) * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)) ^ 2 /
        (redTheta₅ t₃ t₄ x : ℂ)) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ) +
      (((x : ℂ) * (z : ℂ)) ^ 2 / 8 -
        (105 / 32 : ℂ) * (x : ℂ) ^ 4 * (theta₄ 0 t₃ x : ℂ) /
          (redTheta₅ t₃ t₄ x : ℂ)) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ))

private theorem ftilde₄_eq_reduced_all_z {t₃ t₄ T x : ℝ} (hx : x ∈ Set.Ioc 0 T)
    (hθ₄ : theta₄ 0 t₃ x ≠ 0) (hθ₅ : redTheta₅ t₃ t₄ x ≠ 0) (z : ℝ) :
    ftilde₄ t₃ t₄ x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * redFtilde₄ t₃ t₄ x z := by
  by_cases hz : z = 0
  · subst hz
    simp [ftilde₄_apply, darbouxEigenfn_apply]
  · have h5 : theta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx.1).mpr hθ₅
    simpa [redFtilde₄, mul_assoc] using ftilde₄_eq_reduced t₃ t₄ hx.1 hθ₄ h5 hz

/-- Global continuity on `ℝ × ℝ` and `C^∞` smoothness on `{0}ᶜ × {0}ᶜ` for `K₄`. -/
theorem K₄_continuous_and_smooth {t₃ t₄ T : ℝ} (hT : 0 ≤ T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : ∀ x ∈ Set.Icc 0 T, redTheta₅ t₃ t₄ x ≠ 0) :
    Continuous (Function.uncurry (K₄ t₃ t₄ T)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (K₄ t₃ t₄ T))
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  have hR : ContDiffOn ℝ ∞ (Function.uncurry (redFtilde₄ t₃ t₄))
      (Set.uIcc 0 T ×ˢ Set.univ) := by
    have hxz : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (p.2 : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    have hth4R : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ theta₄ 0 t₃ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_theta₄ 0 t₃).comp contDiff_fst).contDiffOn
    have hred5R : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ redTheta₅ t₃ t₄ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_redTheta₅ t₃ t₄).comp contDiff_fst).contDiffOn
    have hred5R_ne : ∀ p ∈ Set.uIcc 0 T ×ˢ (Set.univ : Set ℝ), redTheta₅ t₃ t₄ p.1 ≠ 0 := by
      intro p hp; rw [Set.uIcc_of_le hT] at hp; exact hθ₅ p.1 hp.1
    have hj2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ besselJReducedFactor 2 ((p.1 * p.2 : ℝ) : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_besselJReducedFactor_real 2).comp (contDiff_fst.mul contDiff_snd)).contDiffOn
    have hj3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ besselJReducedFactor 3 ((p.1 * p.2 : ℝ) : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_besselJReducedFactor_real 3).comp (contDiff_fst.mul contDiff_snd)).contDiffOn
    have hx6R : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (15 / 32 : ℝ) * p.1 ^ 6 + t₃)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiffOn_const.mul ((contDiff_fst.pow 6).contDiffOn)).add contDiffOn_const)
    have hq1R : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦
          (7 / 3 : ℝ) * ((15 / 32 : ℝ) * p.1 ^ 6 + t₃) ^ 2 / redTheta₅ t₃ t₄ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      (contDiffOn_const.mul (hx6R.pow 2)).div hred5R hred5R_ne
    have hc1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
        (7 / 3 : ℂ) * ((15 / 32 : ℂ) * (p.1 : ℂ) ^ 6 + (t₃ : ℂ)) ^ 2 /
          (redTheta₅ t₃ t₄ p.1 : ℂ)) (Set.uIcc 0 T ×ˢ Set.univ) := by
      refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hq1R).congr fun p _ ↦ ?_
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; rfl
    have hq2R : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ (105 / 32 : ℝ) * p.1 ^ 4 * theta₄ 0 t₃ p.1 / redTheta₅ t₃ t₄ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiffOn_const.mul ((contDiff_fst.pow 4).contDiffOn)).mul hth4R).div
        hred5R hred5R_ne
    have hc2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
        ((p.1 : ℂ) * (p.2 : ℂ)) ^ 2 / 8 -
          (105 / 32 : ℂ) * (p.1 : ℂ) ^ 4 * (theta₄ 0 t₃ p.1 : ℂ) /
            (redTheta₅ t₃ t₄ p.1 : ℂ)) (Set.uIcc 0 T ×ˢ Set.univ) := by
      refine ((hxz.pow 2).div_const 8).contDiffOn.sub
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hq2R).congr fun p _ ↦ ?_)
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]; push_cast; rfl
    exact hxz.contDiffOn.mul ((hc1.mul hj2).add (hc2.mul hj3))
  exact contDiffOn_bivEigenfnKernel hT
    (fun x hx z ↦ ftilde₄_eq_reduced_all_z hx (hθ₄ x hx)
      (hθ₅ x (Set.Ioc_subset_Icc_self hx)) z)
    hR (fun z₁ z₂ ↦ K₄_apply t₃ t₄ T z₁ z₂)

/-- Denominator polynomial `D₄(T, t₃, t₄) = -6144 T redTheta₅(t₃, t₄, T)` appearing in `K₄`. -/
noncomputable def D₄ (T t₃ t₄ : ℝ) : ℝ :=
  T * (-1575 * T ^ 12 - 26880 * T ^ 6 * t₃ - 4608 * T ^ 4 * t₄ + 14336 * t₃ ^ 2)

theorem D₄_def (T t₃ : ℝ) :
    D₄ T t₃ = fun t₄ ↦
      T * (-1575 * T ^ 12 - 26880 * T ^ 6 * t₃ - 4608 * T ^ 4 * t₄ + 14336 * t₃ ^ 2) := by
  ext t₄; simp [D₄]

@[simp]
theorem D₄_apply (T t₃ t₄ : ℝ) :
    D₄ T t₃ t₄ =
      T * (-1575 * T ^ 12 - 26880 * T ^ 6 * t₃ - 4608 * T ^ 4 * t₄ + 14336 * t₃ ^ 2) := by
  simp [D₄]

theorem D₄_eq_redTheta₅ (T t₃ t₄ : ℝ) : D₄ T t₃ t₄ = -6144 * T * redTheta₅ t₃ t₄ T := by
  simp [D₄_apply, redTheta₅_apply]; ring

theorem D₄_ne_zero {T t₃ t₄ : ℝ} (hT : T ≠ 0) (hθ₅ : redTheta₅ t₃ t₄ T ≠ 0) :
    D₄ T t₃ t₄ ≠ 0 := by
  rw [D₄_eq_redTheta₅]; exact mul_ne_zero (mul_ne_zero (by norm_num) hT) hθ₅

theorem eval_dDenom₄ (G : ℂ) (T t₃ t₄ : ℝ) :
    SPoly.eval G (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) dDenom₄ = (D₄ T t₃ t₄ : ℂ) := by
  simp only [dDenom₄_def, SPoly.eval_cons, SPoly.eval_nil, Mono4.eval_apply, D₄_apply]
  push_cast; ring

private theorem contAt_bj (n : ℕ) (z : ℝ) :
    ContinuousAt (fun x : ℝ ↦ besselJReducedFactor n ((x * z : ℝ) : ℂ)) 0 :=
  ((contDiff_besselJReducedFactor_real n).continuous.comp
    (continuous_id.mul continuous_const)).continuousAt

private theorem tendsto_sqrt_cpow (z : ℝ) {f g : ℝ → ℂ} (hf : ContinuousAt f 0)
    (hev : g =ᶠ[𝓝[>] 0] fun x ↦ (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * f x) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_congr' hev]
  have hs : ContinuousAt (fun x : ℝ ↦ (Real.sqrt x : ℂ)) 0 :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
  have h0 : (Real.sqrt 0 : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * f 0 = 0 := by simp
  rw [← h0]
  exact ((hs.mul continuousAt_const).mul hf).continuousWithinAt.tendsto

private theorem tendsto_ftilde₃_zero_right_zero {t₃ T z : ℝ} (hT : 0 < T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0) (hz : z ≠ 0) :
    Tendsto (fun x ↦ ftilde₃ 0 t₃ x z) (𝓝[>] 0) (𝓝 0) := by
  have hj2 := contAt_bj 2 z
  have hj3 := contAt_bj 3 z
  have hxz : ContinuousAt (fun x : ℝ ↦ (x : ℂ) * (z : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  by_cases ht₃ : t₃ = 0
  · subst ht₃
    refine tendsto_sqrt_cpow z (f := fun x ↦
        (-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) +
          (((3 / 4 : ℂ) * (x : ℂ) ^ 2 * (z : ℂ) ^ 2) *
            besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) ?_ ?_
    · exact (((((hxz.pow 2).div_const 4).neg).mul hj2).add
        (((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2)).mul
          continuousAt_const).mul hj3))
    · filter_upwards [Ioo_mem_nhdsGT hT] with x hx
      have h3 : theta₃ 0 x ≠ 0 := by
        rw [theta₃_ne_zero_iff 0 hx.1, redTheta₃_apply]; positivity [hx.1.ne']
      rw [ftilde₃_eq_reduced 0 0 hx.1 h3 (hθ₄ x ⟨hx.1, hx.2.le⟩) hz]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      simp only [Complex.ofReal_zero, mul_zero, redTheta₃_apply, theta₄_apply]
      push_cast; field_simp [hxC]; ring
  · refine tendsto_sqrt_cpow z (f := fun x ↦
        (-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) +
          ((45 * (x : ℂ) ^ 8 * (z : ℂ) ^ 2 /
            (128 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)))) *
            besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) ?_ ?_
    · have hrat : ContinuousAt (fun x : ℝ ↦ 45 * (x : ℂ) ^ 8 * (z : ℂ) ^ 2 /
          (128 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)))) 0 :=
        ContinuousAt.div
          ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 8)).mul
            continuousAt_const)
          (continuousAt_const.mul ((continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.pow 6)).add continuousAt_const))
          (by simp [ht₃])
      exact ((((hxz.pow 2).div_const 4).neg).mul hj2).add (hrat.mul hj3)
    · filter_upwards [Ioo_mem_nhdsGT hT] with x hx
      have hxi : x ∈ Set.Ioc 0 T := ⟨hx.1, hx.2.le⟩
      have h3 : theta₃ 0 x ≠ 0 := by
        rw [theta₃_ne_zero_iff 0 hx.1, redTheta₃_apply]; positivity [hx.1.ne']
      rw [ftilde₃_eq_reduced 0 t₃ hx.1 h3 (hθ₄ x hxi) hz]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
      have h4_eq : (theta₄ 0 t₃ x : ℂ) = (x : ℂ) ^ 2 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + t₃) := by
        simp only [theta₄_apply]; push_cast; ring
      have hden : (15 / 32 : ℂ) * (x : ℂ) ^ 6 + t₃ ≠ 0 := fun h0 ↦
        Complex.ofReal_ne_zero.mpr (hθ₄ x hxi) (by rw [h4_eq, h0, mul_zero])
      rw [h4_eq]; simp only [Complex.ofReal_zero, mul_zero, redTheta₃_apply]
      push_cast; field_simp [hxC, hden]; ring

private theorem tendsto_ftilde₄_zero_right {t₃ t₄ T z : ℝ} (hT : 0 < T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : ∀ x ∈ Set.Ioc 0 T, redTheta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    Tendsto (fun x ↦ ftilde₄ t₃ t₄ x z) (𝓝[>] 0) (𝓝 0) := by
  have hj2 := contAt_bj 2 z
  have hj3 := contAt_bj 3 z
  have hxz : ContinuousAt (fun x : ℝ ↦ (x : ℂ) * (z : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  by_cases ht₃ : t₃ = 0
  · subst ht₃
    by_cases ht₄ : t₄ = 0
    · subst ht₄
      refine tendsto_sqrt_cpow z (f := fun x ↦ ((x : ℂ) * (z : ℂ)) *
          (2 * besselJReducedFactor 2 ((x * z : ℝ) : ℂ) +
            (((x : ℂ) * (z : ℂ)) ^ 2 / 8 - 6) *
              besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) ?_ ?_
      · exact hxz.mul ((continuousAt_const.mul hj2).add
          ((((hxz.pow 2).div_const 8).sub continuousAt_const).mul hj3))
      · filter_upwards [Ioo_mem_nhdsGT hT] with x hx
        have hxi : x ∈ Set.Ioc 0 T := ⟨hx.1, hx.2.le⟩
        have h5 : theta₅ 0 0 x ≠ 0 := (theta₅_ne_zero_iff 0 0 hx.1).mpr (hθ₅ x hxi)
        rw [ftilde₄_eq_reduced 0 0 hx.1 (hθ₄ x hxi) h5 hz]
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
        simp only [theta₄_apply, redTheta₅_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
        push_cast; field_simp [hxC]; ring
    · refine tendsto_sqrt_cpow z (f := fun x ↦ ((x : ℂ) * (z : ℂ)) *
          (((525 / 1024 : ℂ) * (x : ℂ) ^ 8 /
              ((525 / 2048 : ℂ) * (x : ℂ) ^ 8 + (3 / 4 : ℂ) * (t₄ : ℂ))) *
              besselJReducedFactor 2 ((x * z : ℝ) : ℂ) +
            (((x : ℂ) * (z : ℂ)) ^ 2 / 8 - (1575 / 1024 : ℂ) * (x : ℂ) ^ 8 /
              ((525 / 2048 : ℂ) * (x : ℂ) ^ 8 + (3 / 4 : ℂ) * (t₄ : ℂ))) *
              besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) ?_ ?_
      · have hd : ContinuousAt (fun x : ℝ ↦
            (525 / 2048 : ℂ) * (x : ℂ) ^ 8 + (3 / 4 : ℂ) * (t₄ : ℂ)) 0 :=
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 8)).add
            continuousAt_const
        have hdn : (525 / 2048 : ℂ) * ((0 : ℝ) : ℂ) ^ 8 + (3 / 4 : ℂ) * (t₄ : ℂ) ≠ 0 := by
          simp [ht₄]
        have hr1 := ((continuousAt_const (y := (525 / 1024 : ℂ))).mul
          (Complex.continuous_ofReal.continuousAt.pow 8)).div hd hdn
        have hr2 := ((continuousAt_const (y := (1575 / 1024 : ℂ))).mul
          (Complex.continuous_ofReal.continuousAt.pow 8)).div hd hdn
        exact hxz.mul ((hr1.mul hj2).add ((((hxz.pow 2).div_const 8).sub hr2).mul hj3))
      · filter_upwards [Ioo_mem_nhdsGT hT] with x hx
        have hxi : x ∈ Set.Ioc 0 T := ⟨hx.1, hx.2.le⟩
        have h5 : theta₅ 0 t₄ x ≠ 0 := (theta₅_ne_zero_iff 0 t₄ hx.1).mpr (hθ₅ x hxi)
        rw [ftilde₄_eq_reduced 0 t₄ hx.1 (hθ₄ x hxi) h5 hz]
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
        have h5_eq : (redTheta₅ 0 t₄ x : ℂ) =
            (x : ℂ) ^ 4 * ((525 / 2048 : ℂ) * (x : ℂ) ^ 8 + (3 / 4 : ℂ) * t₄) := by
          simp only [redTheta₅_apply]; push_cast; ring
        have hden : (525 / 2048 : ℂ) * (x : ℂ) ^ 8 + (3 / 4 : ℂ) * t₄ ≠ 0 := fun h0 ↦
          Complex.ofReal_ne_zero.mpr (hθ₅ x hxi) (by rw [h5_eq, h0, mul_zero])
        rw [h5_eq]; simp only [theta₄_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
        push_cast; field_simp [hxC, hden]; ring
  · refine tendsto_sqrt_cpow z (f := fun x ↦ redFtilde₄ t₃ t₄ x z) ?_ ?_
    · have hx6 : ContinuousAt (fun x : ℝ ↦ (15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)) 0 :=
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 6)).add
          continuousAt_const
      have hth4 : ContinuousAt (fun x : ℝ ↦ (theta₄ 0 t₃ x : ℂ)) 0 :=
        (Complex.continuous_ofReal.comp (contDiff_theta₄ 0 t₃).continuous).continuousAt
      have hred5 : ContinuousAt (fun x : ℝ ↦ (redTheta₅ t₃ t₄ x : ℂ)) 0 :=
        (Complex.continuous_ofReal.comp (contDiff_redTheta₅ t₃ t₄).continuous).continuousAt
      have hred5_0 : (redTheta₅ t₃ t₄ 0 : ℂ) ≠ 0 := by simp [redTheta₅_apply, ht₃]
      dsimp only [redFtilde₄]
      exact hxz.mul ((((continuousAt_const.mul (hx6.pow 2)).div hred5 hred5_0).mul hj2).add
        ((((hxz.pow 2).div_const 8).sub (((continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.pow 4)).mul hth4).div hred5 hred5_0)).mul hj3))
    · filter_upwards [Ioo_mem_nhdsGT hT] with x hx
      have hxi : x ∈ Set.Ioc 0 T := ⟨hx.1, hx.2.le⟩
      exact ftilde₄_eq_reduced_all_z hxi (hθ₄ x hxi) (hθ₅ x hxi) z

/-- Explicit Darboux Christoffel–Darboux closed form of `K₄` in `(f₂(T, z_i), f₃(T, z_i))`. -/
theorem K₄_closedForm {t₃ t₄ T z₁ z₂ : ℝ} (hT : 0 < T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : ∀ x ∈ Set.Ioc 0 T, redTheta₅ t₃ t₄ x ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₄ t₃ t₄ T z₁ z₂ = slepianKernel 3 T z₁ z₂ +
      ((D₄ T t₃ t₄ : ℂ))⁻¹ *
        ((57344 * (t₃ : ℂ) ^ 2 + 53760 * (T : ℂ) ^ 6 * (t₃ : ℂ) + 12600 * (T : ℂ) ^ 12) *
            (z₁ : ℂ) ^ (-1 : ℤ) * (z₂ : ℂ) ^ (-1 : ℤ) *
            slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂ -
          (161280 * (T : ℂ) ^ 5 * (t₃ : ℂ) + 75600 * (T : ℂ) ^ 11) *
            (z₁ : ℂ) ^ (-1 : ℤ) * (z₂ : ℂ) ^ (-2 : ℤ) *
            slepianEigenfn 2 T z₁ * slepianEigenfn 3 T z₂ -
          (161280 * (T : ℂ) ^ 5 * (t₃ : ℂ) + 75600 * (T : ℂ) ^ 11) *
            (z₁ : ℂ) ^ (-2 : ℤ) * (z₂ : ℂ) ^ (-1 : ℤ) *
            slepianEigenfn 3 T z₁ * slepianEigenfn 2 T z₂ +
          453600 * (T : ℂ) ^ 10 * (z₁ : ℂ) ^ (-2 : ℤ) * (z₂ : ℂ) ^ (-2 : ℤ) *
            slepianEigenfn 3 T z₁ * slepianEigenfn 3 T z₂) := by
  let F : ℝ → ℂ := fun x ↦
    ((z₁ : ℂ) * ftilde₃ 0 t₃ x z₁ * ftilde₄ t₃ t₄ x z₂ -
      (z₂ : ℂ) * ftilde₄ t₃ t₄ x z₁ * ftilde₃ 0 t₃ x z₂) / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  have hθ₃_pos : ∀ x : ℝ, 0 < x → theta₃ 0 x ≠ 0 := fun x hx ↦ by
    rw [theta₃_ne_zero_iff 0 hx, redTheta₃_apply]; positivity [hx.ne']
  have hF_deriv_ioc : ∀ x ∈ Set.Ioc 0 T,
      HasDerivAt F (ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂) x := by
    intro x hx
    have h3_ne : theta₃ 0 x ≠ 0 := hθ₃_pos x hx.1
    have h4_ne : theta₄ 0 t₃ x ≠ 0 := hθ₄ x hx
    have hφ : ContDiffAt ℝ 2 (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) x :=
      ((contDiffAt_theta₅ t₃ t₄ hx.1).div (contDiff_theta₄ 0 t₃).contDiffAt h4_ne).of_le
        (by norm_num)
    have hψ₁ : ContDiffAt ℝ 2 (fun t ↦ ftilde₃ 0 t₃ t z₁) x :=
      (contDiffAt_ftilde₃_left 0 t₃ hx.1 h3_ne h4_ne hz₁).of_le (by norm_num)
    have hψ₂ : ContDiffAt ℝ 2 (fun t ↦ ftilde₃ 0 t₃ t z₂) x :=
      (contDiffAt_ftilde₃_left 0 t₃ hx.1 h3_ne h4_ne hz₂).of_le (by norm_num)
    have hcd := hasDerivAt_darboux_christoffel_darboux hz₁C hz₂C hdiff hφ hψ₁ hψ₂
      (div_ne_zero ((theta₅_ne_zero_iff t₃ t₄ hx.1).mpr (hθ₅ x hx)) h4_ne)
      (schrodingerOp_V₄_zeroMode t₃ t₄ hx.1 h4_ne)
      (schrodingerOpℂ_V₄_ftilde₃ 0 t₃ hx.1 h3_ne h4_ne hz₁)
      (schrodingerOpℂ_V₄_ftilde₃ 0 t₃ hx.1 h3_ne h4_ne hz₂)
    have hF_eq : (fun t ↦
        ((z₁ : ℂ) * ftilde₃ 0 t₃ t z₁ *
            darbouxEigenfn (fun s ↦ theta₅ t₃ t₄ s / theta₄ 0 t₃ s)
              (fun s ↦ ftilde₃ 0 t₃ s z₂) (z₂ : ℂ) t -
          (z₂ : ℂ) * darbouxEigenfn (fun s ↦ theta₅ t₃ t₄ s / theta₄ 0 t₃ s)
            (fun s ↦ ftilde₃ 0 t₃ s z₁) (z₁ : ℂ) t * ftilde₃ 0 t₃ t z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)) = F := by
      ext t; simp only [F, ftilde₄_apply]
    rw [hF_eq, ← ftilde₄_apply, ← ftilde₄_apply] at hcd
    exact hcd
  have hF_deriv : ∀ x ∈ Set.Ioo 0 T,
      HasDerivAt F (ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂) x :=
    fun x hx ↦ hF_deriv_ioc x ⟨hx.1, hx.2.le⟩
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (z₁ : ℂ))).mul
      (tendsto_ftilde₃_zero_right_zero hT hθ₄ hz₁)).mul
      (tendsto_ftilde₄_zero_right hT hθ₄ hθ₅ hz₂)
    have h2 := ((tendsto_const_nhds (x := (z₂ : ℂ))).mul
      (tendsto_ftilde₄_zero_right hT hθ₄ hθ₅ hz₁)).mul
      (tendsto_ftilde₃_zero_right_zero hT hθ₄ hz₂)
    simpa only [mul_zero, sub_zero, zero_div] using
      (h1.sub h2).div_const ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
  have hF_T : Tendsto F (𝓝[<] T) (𝓝 (F T)) :=
    (hF_deriv_ioc T ⟨hT, le_rfl⟩).continuousAt.continuousWithinAt
  have hI_int :
      IntervalIntegrable (fun x ↦ ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂) volume 0 T := by
    let g : ℝ → ℂ := fun x ↦ if x = 0 then 0 else ftilde₄ t₃ t₄ x z₁ * ftilde₄ t₃ t₄ x z₂
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hx_pos
      · rw [ContinuousWithinAt, show g 0 = 0 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hlim : Tendsto (fun t ↦ ftilde₄ t₃ t₄ t z₁ * ftilde₄ t₃ t₄ t z₂) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_ftilde₄_zero_right hT hθ₄ hθ₅ hz₁).mul
            (tendsto_ftilde₄_zero_right hT hθ₄ hθ₅ hz₂)
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
        intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim ε hε
        refine ⟨δ, hδ, fun y hy hd ↦ ?_⟩
        rcases eq_or_ne y 0 with rfl | hy0
        · simpa [g] using hε
        · simpa [g, hy0] using hball (lt_of_le_of_ne hy.1 (Ne.symm hy0)) hd
      · have hxi : x ∈ Set.Ioc 0 T := ⟨hx_pos, hx.2⟩
        have h5 : theta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx_pos).mpr (hθ₅ x hxi)
        have hcd := (contDiffAt_ftilde₄_left t₃ t₄ hx_pos (hθ₄ x hxi) h5 hz₁).mul
          (contDiffAt_ftilde₄_left t₃ t₄ hx_pos (hθ₄ x hxi) h5 hz₂)
        have hev : g =ᶠ[𝓝 x] fun t ↦ ftilde₄ t₃ t₄ t z₁ * ftilde₄ t₃ t₄ t z₂ :=
          (eventually_gt_nhds hx_pos).mono fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne'
        exact (hcd.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
    exact (hg_cont.intervalIntegrable_of_Icc hT.le).congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        rw [min_eq_left hT.le, max_eq_right hT.le] at hx
        dsimp only [g]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.1.ne')
  have hK_eq : K₄ t₃ t₄ T z₁ z₂ = F T := by
    rw [K₄_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hF_deriv hI_int
      hF_zero hF_T, sub_zero]
  rw [hK_eq]
  have h3T : theta₃ 0 T ≠ 0 := hθ₃_pos T hT
  have h4T : theta₄ 0 t₃ T ≠ 0 := hθ₄ T ⟨hT, le_rfl⟩
  have hredT : redTheta₅ t₃ t₄ T ≠ 0 := hθ₅ T ⟨hT, le_rfl⟩
  have h5T : theta₅ t₃ t₄ T ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hT).mpr hredT
  change F T = _
  dsimp only [F]
  rw [ftilde₄_eq t₃ t₄ hT h4T h5T hz₁, ftilde₄_eq t₃ t₄ hT h4T h5T hz₂,
    ftilde₃_eq 0 t₃ hT h3T h4T hz₁, ftilde₃_eq 0 t₃ hT h3T h4T hz₂,
    slepianKernel_succ_closedForm 2 hT.le hz₁ hz₂ hdiff, D₄_eq_redTheta₅]
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have h4TC : (theta₄ 0 t₃ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h4T
  have hredTC : (redTheta₅ t₃ t₄ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hredT
  simp only [Nat.reduceAdd, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    zpow_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_div, sub_zero]
  push_cast
  field_simp [hTC, h4TC, hredTC, hz₁C, hz₂C, hdiff]
  simp only [redTheta₃_apply, theta₄_apply, redTheta₅_apply]
  push_cast
  ring

/-- Split-kernel representation of `K₄` in `BivMod` form for `slepianPolyComm_spec`. -/
theorem K₄_eq_splitKernel (G : ℂ) {t₃ t₄ T z₁ z₂ : ℝ} (hT : 0 < T)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : ∀ x ∈ Set.Ioc 0 T, redTheta₅ t₃ t₄ x ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₄ t₃ t₄ T z₁ z₂ = ((1 : ℤ) : ℂ) * slepianKernel 3 T z₁ z₂ +
      (SPoly.eval G (T : ℂ) (t₃ : ℂ) (t₄ : ℂ) dDenom₄)⁻¹ *
        BivMod.eval G (T : ℂ) (t₃ : ℂ) (t₄ : ℂ)
          (slepianEigenfn 2 T) (slepianEigenfn 3 T) ex4PertBiv z₁ z₂ := by
  rw [K₄_closedForm hT hθ₄ hθ₅ hz₁ hz₂ hdiff, eval_dDenom₄]
  simp only [Int.cast_one, one_mul, ex4PertBiv_def, BivMod.eval_apply, BivLPoly.eval_cons,
    BivLPoly.eval_nil, add_zero, BivKey.eval_apply, Mono4.eval_apply, pow_zero, pow_one,
    one_mul, mul_one]
  push_cast
  ring

end Papers.arxiv_2107_00688
