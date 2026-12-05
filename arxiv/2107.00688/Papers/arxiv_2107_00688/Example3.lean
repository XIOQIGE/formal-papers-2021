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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.BispectralTheta
public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.IntegralOperatorBridge
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.SlepianPolyComm
public import Papers.arxiv_2107_00688.ThetaPotentials

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2107_00688.Darboux

/-!
# Section 5.3 (Example 3): Two-Parameter Rank-2 Darboux Kernel `K₃` and Order-10 Commutant

Formalization of Section 5.3 (Third Example, `main.tex` lines 1249–1375) of `arXiv:2107.00688`:
1. The integral kernel `K₃` (`\eqref{newkernel3}`) formed from `\widetilde{f}_3`, its continuity
   on `ℝ × ℝ`, `C^∞` smoothness on `{0}ᶜ × {0}ᶜ`, and Christoffel–Darboux closed form in
   `(f₂, f₃)` over `D₃(T, t₂, t₃) = -32 T³ θ₄(t₂, t₃, T)`.
2. The order-10 divergence-form differential operator `\eqref{ooppe3}` (`m = 5`, `a₅ = 1`, even
   Laurent polynomials `a_k` of degree `10 - 2k`) and its representation `\eqref{nice3}` in even
   Slepian operators `𝔸₀, 𝔸₂, 𝔸₄` with polynomial coefficients in `(G, T, t₂, t₃)`.
3. Symbolic identity `LOp.divOpScaled ex3DivLPolys = slepianPolyToLOp ex3NiceTerms` and
   split-kernel commutator vanishing
   `slepianPolyComm 2 2 false 1 dDenom₃ ex3PertBiv ex3NiceTerms = BivMod.zero`.
4. Pointwise kernel symmetry, `L²([-G, G], dz)` commutation on `smoothVanishingNearZeroLpSet G`,
   and an explicit non-degenerate intended-domain witness (`ex3_hypotheses_inhabited`).

## Main declarations

* `Papers.arxiv_2107_00688.K₃`, `K₃_def`, `K₃_apply`, `K₃_continuous_and_smooth`.
* `D₃`, `D₃_def`, `D₃_apply`, `D₃_eq_theta₄`, `D₃_ne_zero`, `dDenom₃`, `dDenom₃_def`,
  `eval_dDenom₃`, `ex3PertBiv`, `ex3PertBiv_def`, `K₃_closedForm`, `K₃_eq_splitKernel`.
* `ex3_c0`–`ex3_c5`, `ex3DivLPolys`, `ex3DivLPolys_def`, `ex3DivLPolys_length`,
  `ex3DivCoeffs`, `ex3DivCoeffs_def`, `ex3DivCoeffs_apply`, `ex3DivOp`, `ex3DivOp_def`,
  `ex3DivOp_apply`, `ex3NiceTerms`, `ex3NiceTerms_def`, `ex3NiceDiffOp`, `ex3NiceDiffOp_def`,
  `ex3NiceDiffOp_apply`.
* `ex3DivCoeffs_five`, `ex3DivCoeffs_even`, `ex3DivLPolys_laurent_degree`,
  `ex3NiceTerms_even_orders`, `ex3DivOp_eq_ex3NiceDiffOp`.
* `ex3_divOpScaled_eq_nice`, `ex3_slepianPolyComm_eq_zero`, `ex3_commutes`,
  `ex3_niceDiffOp_commutes`, `ex3_hypotheses_inhabited`.

## Source correspondence

* Section 5.3 (`\eqref{thirdDarboux}`–`\eqref{nice3}`, `main.tex` lines 1249–1375) of
  `main.tex` (`arXiv:2107.00688`).

## Formalization notes

* None in Section 5.3.
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval

/-! ### 1. Integral Kernel `K₃`, Smoothness, and Closed Form in `(f₂, f₃)` -/

/-- Integral kernel `K₃(t₂, t₃, T, z₁, z₂) = ∫₀ᵀ \widetilde{f}_3(t₂, t₃, x, z₁)
\widetilde{f}_3(t₂, t₃, x, z₂) dx`. -/
noncomputable def K₃ (t₂ t₃ T z₁ z₂ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..T, ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂

theorem K₃_def (t₂ t₃ T : ℝ) :
    K₃ t₂ t₃ T = fun z₁ z₂ ↦ ∫ x in (0 : ℝ)..T, ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂ := by
  ext z₁ z₂; simp [K₃]

@[simp]
theorem K₃_apply (t₂ t₃ T z₁ z₂ : ℝ) :
    K₃ t₂ t₃ T z₁ z₂ = ∫ x in (0 : ℝ)..T, ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂ := by
  simp [K₃]

private noncomputable def redFtilde₃ (t₂ t₃ x z : ℝ) : ℂ :=
  (-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) -
      5 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ) / (theta₄ t₂ t₃ x : ℂ)) *
      besselJReducedFactor 2 ((x * z : ℝ) : ℂ) +
    (5 * (redTheta₃ t₂ x : ℂ) ^ 2 * ((x : ℂ) * (z : ℂ)) ^ 2 /
      (8 * (theta₄ t₂ t₃ x : ℂ))) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ)

private theorem ftilde₃_eq_reduced_all_z {t₂ t₃ T x : ℝ} (hx : x ∈ Set.Ioc 0 T)
    (hθ₃ : redTheta₃ t₂ x ≠ 0) (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (z : ℝ) :
    ftilde₃ t₂ t₃ x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * redFtilde₃ t₂ t₃ x z := by
  by_cases hz : z = 0
  · subst hz
    simp [ftilde₃_apply, darbouxEigenfn_apply]
  · have h3 : theta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx.1).mpr hθ₃
    exact ftilde₃_eq_reduced t₂ t₃ hx.1 h3 hθ₄ hz

/-- Global continuity on `ℝ × ℝ` and `C^∞` smoothness on `{0}ᶜ × {0}ᶜ` for `K₃`. -/
theorem K₃_continuous_and_smooth {t₂ t₃ T : ℝ} (hT : 0 ≤ T)
    (hθ₃ : ∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0)
    (hθ₄ : ∀ x ∈ Set.Icc 0 T, theta₄ t₂ t₃ x ≠ 0) :
    Continuous (Function.uncurry (K₃ t₂ t₃ T)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (K₃ t₂ t₃ T))
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  have hR : ContDiffOn ℝ ∞ (Function.uncurry (redFtilde₃ t₂ t₃))
      (Set.uIcc 0 T ×ˢ Set.univ) := by
    have hxz : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (p.2 : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    have hredR : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ redTheta₃ t₂ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_redTheta₃ t₂).comp contDiff_fst).contDiffOn
    have hth4R : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ theta₄ t₂ t₃ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_theta₄ t₂ t₃).comp contDiff_fst).contDiffOn
    have hth4R_ne : ∀ p ∈ Set.uIcc 0 T ×ˢ (Set.univ : Set ℝ), theta₄ t₂ t₃ p.1 ≠ 0 := by
      intro p hp
      rw [Set.uIcc_of_le hT] at hp
      exact hθ₄ p.1 hp.1
    have hj2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ besselJReducedFactor 2 ((p.1 * p.2 : ℝ) : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_besselJReducedFactor_real 2).comp (contDiff_fst.mul contDiff_snd)).contDiffOn
    have hj3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ besselJReducedFactor 3 ((p.1 * p.2 : ℝ) : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiff_besselJReducedFactor_real 3).comp (contDiff_fst.mul contDiff_snd)).contDiffOn
    have hq1R : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 5 * t₂ * redTheta₃ t₂ p.1 / theta₄ t₂ t₃ p.1)
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      ((contDiffOn_const.mul hredR).div hth4R hth4R_ne)
    have hc1 : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ -(((p.1 : ℂ) * (p.2 : ℂ)) ^ 2 / 4) -
          5 * (t₂ : ℂ) * (redTheta₃ t₂ p.1 : ℂ) / (theta₄ t₂ t₃ p.1 : ℂ))
        (Set.uIcc 0 T ×ˢ Set.univ) := by
      have hcd := ((hxz.pow 2).div_const 4).neg.contDiffOn.sub
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hq1R)
      exact hcd.congr fun p _ ↦ by
        simp only [Function.comp_apply, Complex.ofRealCLM_apply]
        push_cast; rfl
    have hq2R : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ 5 * redTheta₃ t₂ p.1 ^ 2 / (8 * theta₄ t₂ t₃ p.1))
        (Set.uIcc 0 T ×ˢ Set.univ) :=
      (contDiffOn_const.mul (hredR.pow 2)).div (contDiffOn_const.mul hth4R) fun p hp ↦
        mul_ne_zero (by norm_num) (hth4R_ne p hp)
    have hc2 : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ 5 * (redTheta₃ t₂ p.1 : ℂ) ^ 2 * ((p.1 : ℂ) * (p.2 : ℂ)) ^ 2 /
          (8 * (theta₄ t₂ t₃ p.1 : ℂ)))
        (Set.uIcc 0 T ×ˢ Set.univ) := by
      have hcd := (Complex.ofRealCLM.contDiff.comp_contDiffOn hq2R).mul (hxz.pow 2).contDiffOn
      exact hcd.congr fun p _ ↦ by
        simp only [Function.comp_apply, Complex.ofRealCLM_apply]
        push_cast; ring
    exact (hc1.mul hj2).add (hc2.mul hj3)
  exact contDiffOn_bivEigenfnKernel hT
    (fun x hx z ↦ ftilde₃_eq_reduced_all_z hx (hθ₃ x (Set.Ioc_subset_Icc_self hx))
      (hθ₄ x (Set.Ioc_subset_Icc_self hx)) z)
    hR (fun z₁ z₂ ↦ K₃_apply t₂ t₃ T z₁ z₂)

/-- Denominator polynomial `D₃(T, t₂, t₃) = -32 T³ θ₄(t₂, t₃, T)` appearing in `K₃`. -/
noncomputable def D₃ (T t₂ t₃ : ℝ) : ℝ :=
  T ^ 3 * (-15 * T ^ 8 - 120 * T ^ 4 * t₂ - 32 * T ^ 2 * t₃ + 80 * t₂ ^ 2)

theorem D₃_def (T t₂ : ℝ) :
    D₃ T t₂ = fun t₃ ↦
      T ^ 3 * (-15 * T ^ 8 - 120 * T ^ 4 * t₂ - 32 * T ^ 2 * t₃ + 80 * t₂ ^ 2) := by
  ext t₃; simp [D₃]

@[simp]
theorem D₃_apply (T t₂ t₃ : ℝ) :
    D₃ T t₂ t₃ = T ^ 3 * (-15 * T ^ 8 - 120 * T ^ 4 * t₂ - 32 * T ^ 2 * t₃ + 80 * t₂ ^ 2) := by
  simp [D₃]

theorem D₃_eq_theta₄ (T t₂ t₃ : ℝ) : D₃ T t₂ t₃ = -32 * T ^ 3 * theta₄ t₂ t₃ T := by
  simp [D₃_apply, theta₄_apply]; ring

theorem D₃_ne_zero {T t₂ t₃ : ℝ} (hT : T ≠ 0) (hθ₄ : theta₄ t₂ t₃ T ≠ 0) : D₃ T t₂ t₃ ≠ 0 := by
  rw [D₃_eq_theta₄]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hT)) hθ₄

/-- Sparse polynomial `D₃(T, t₂, t₃)` over `ℤ[G, T, t₂, t₃]`. -/
def dDenom₃ : SPoly :=
  [(⟨0, 11, 0, 0⟩, -15), (⟨0, 7, 1, 0⟩, -120), (⟨0, 5, 0, 1⟩, -32), (⟨0, 3, 2, 0⟩, 80)]

theorem dDenom₃_def :
    dDenom₃ =
      [(⟨0, 11, 0, 0⟩, -15), (⟨0, 7, 1, 0⟩, -120), (⟨0, 5, 0, 1⟩, -32), (⟨0, 3, 2, 0⟩, 80)] := by
  simp [dDenom₃]

theorem eval_dDenom₃ (G : ℂ) (T t₂ t₃ : ℝ) :
    SPoly.eval G (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) dDenom₃ = (D₃ T t₂ t₃ : ℂ) := by
  simp only [dDenom₃_def, SPoly.eval_cons, SPoly.eval_nil, Mono4.eval_apply, D₃_apply]
  push_cast; ring

/-- Rank-2 perturbation in `(f₂, f₃)` for the closed form of `K₃`. -/
def ex3PertBiv : BivMod :=
  ([((⟨-2, -2, ⟨0, 0, 2, 0⟩⟩ : BivKey), 2560)],
   [(⟨-2, -1, ⟨0, 1, 2, 0⟩⟩, -640), (⟨-2, -1, ⟨0, 5, 1, 0⟩⟩, -480)],
   [(⟨-1, -2, ⟨0, 1, 2, 0⟩⟩, -640), (⟨-1, -2, ⟨0, 5, 1, 0⟩⟩, -480)],
   [(⟨-1, -1, ⟨0, 2, 2, 0⟩⟩, 160), (⟨-1, -1, ⟨0, 6, 1, 0⟩⟩, 240),
    (⟨-1, -1, ⟨0, 10, 0, 0⟩⟩, 90)])

theorem ex3PertBiv_def :
    ex3PertBiv =
      ([((⟨-2, -2, ⟨0, 0, 2, 0⟩⟩ : BivKey), 2560)],
       [(⟨-2, -1, ⟨0, 1, 2, 0⟩⟩, -640), (⟨-2, -1, ⟨0, 5, 1, 0⟩⟩, -480)],
       [(⟨-1, -2, ⟨0, 1, 2, 0⟩⟩, -640), (⟨-1, -2, ⟨0, 5, 1, 0⟩⟩, -480)],
       [(⟨-1, -1, ⟨0, 2, 2, 0⟩⟩, 160), (⟨-1, -1, ⟨0, 6, 1, 0⟩⟩, 240),
        (⟨-1, -1, ⟨0, 10, 0, 0⟩⟩, 90)]) := by
  simp [ex3PertBiv]

private theorem tendsto_ftilde₂_zero_right {t₂ T z : ℝ} (hT : 0 < T)
    (hθ₃ : ∀ x ∈ Set.Ioc 0 T, redTheta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    Tendsto (fun x ↦ ftilde₂ t₂ x z) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun x ↦ ftilde₂ t₂ x z) =ᶠ[𝓝[>] 0] fun x ↦
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
        ((((t₂ : ℂ) * (x : ℂ) * (z : ℂ)) / (redTheta₃ t₂ x : ℂ)) *
            besselJReducedFactor 2 ((x * z : ℝ) : ℂ) -
          (((x : ℂ) * (z : ℂ)) ^ 3 / 8) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with x hx
    exact ftilde₂_eq_reduced t₂ hx.1 ((theta₃_ne_zero_iff t₂ hx.1).mpr (hθ₃ x ⟨hx.1, hx.2.le⟩)) hz
  rw [tendsto_congr' hev]
  have hsqrt : ContinuousAt (fun x : ℝ ↦ (Real.sqrt x : ℂ)) 0 :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
  have hj2 : ContinuousAt (fun x : ℝ ↦ besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) 0 :=
    ((contDiff_besselJReducedFactor_real 2).continuous.comp
      (continuous_id.mul continuous_const)).continuousAt
  have hj3 : ContinuousAt (fun x : ℝ ↦ besselJReducedFactor 3 ((x * z : ℝ) : ℂ)) 0 :=
    ((contDiff_besselJReducedFactor_real 3).continuous.comp
      (continuous_id.mul continuous_const)).continuousAt
  have hc1 : ContinuousAt
      (fun x : ℝ ↦ ((t₂ : ℂ) * (x : ℂ) * (z : ℂ)) / (redTheta₃ t₂ x : ℂ)) 0 := by
    by_cases ht₂ : t₂ = 0
    · subst ht₂; simp [continuousAt_const]
    · refine ContinuousAt.div ?_ ?_ ?_
      · exact ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
          continuousAt_const)
      · exact (Complex.continuous_ofReal.comp (contDiff_redTheta₃ t₂).continuous).continuousAt
      · simp [redTheta₃_apply, ht₂]
  have hcont : ContinuousAt (fun x : ℝ ↦
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
        ((((t₂ : ℂ) * (x : ℂ) * (z : ℂ)) / (redTheta₃ t₂ x : ℂ)) *
            besselJReducedFactor 2 ((x * z : ℝ) : ℂ) -
          (((x : ℂ) * (z : ℂ)) ^ 3 / 8) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) 0 :=
    ((hsqrt.mul continuousAt_const).mul
      ((hc1.mul hj2).sub
        ((((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).pow 3).div_const 8).mul
          hj3)))
  simpa using hcont.continuousWithinAt.tendsto

private theorem tendsto_ftilde₃_zero_right {t₂ t₃ T z : ℝ} (hT : 0 < T)
    (hθ₃ : ∀ x ∈ Set.Ioc 0 T, redTheta₃ t₂ x ≠ 0)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ t₂ t₃ x ≠ 0) :
    Tendsto (fun x ↦ ftilde₃ t₂ t₃ x z) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : ContinuousAt (fun x : ℝ ↦ (Real.sqrt x : ℂ)) 0 :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
  have hj2 : ContinuousAt (fun x : ℝ ↦ besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) 0 :=
    ((contDiff_besselJReducedFactor_real 2).continuous.comp
      (continuous_id.mul continuous_const)).continuousAt
  have hj3 : ContinuousAt (fun x : ℝ ↦ besselJReducedFactor 3 ((x * z : ℝ) : ℂ)) 0 :=
    ((contDiff_besselJReducedFactor_real 3).continuous.comp
      (continuous_id.mul continuous_const)).continuousAt
  by_cases ht₂ : t₂ = 0
  · subst ht₂
    by_cases ht₃ : t₃ = 0
    · subst ht₃
      have hev : (fun x ↦ ftilde₃ 0 0 x z) =ᶠ[𝓝[>] 0] fun x ↦
          (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
            ((-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) +
              (((3 / 4 : ℂ) * (x : ℂ) ^ 2 * (z : ℂ) ^ 2) *
                besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) := by
        filter_upwards [Ioo_mem_nhdsGT hT] with x hx
        rw [ftilde₃_eq_reduced_all_z ⟨hx.1, hx.2.le⟩ (hθ₃ x ⟨hx.1, hx.2.le⟩)
          (hθ₄ x ⟨hx.1, hx.2.le⟩) z]
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
        simp only [redFtilde₃, redTheta₃_apply, theta₄_apply]
        push_cast; field_simp [hxC]; ring
      rw [tendsto_congr' hev]
      have hcont : ContinuousAt (fun x : ℝ ↦
          (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
            ((-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) +
              (((3 / 4 : ℂ) * (x : ℂ) ^ 2 * (z : ℂ) ^ 2) *
                besselJReducedFactor 3 ((x * z : ℝ) : ℂ)))) 0 :=
        (hsqrt.mul continuousAt_const).mul
          ((((((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).pow 2).div_const
            4).neg).mul hj2).add
            ((((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2)).mul
              continuousAt_const)).mul hj3))
      simpa using hcont.continuousWithinAt.tendsto
    · have hev : (fun x ↦ ftilde₃ 0 t₃ x z) =ᶠ[𝓝[>] 0] fun x ↦
          (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
            ((-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) +
              ((45 * (x : ℂ) ^ 8 * (z : ℂ) ^ 2 /
                (128 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)))) *
                besselJReducedFactor 3 ((x * z : ℝ) : ℂ))) := by
        filter_upwards [Ioo_mem_nhdsGT hT] with x hx
        have hx_ioc : x ∈ Set.Ioc 0 T := ⟨hx.1, hx.2.le⟩
        rw [ftilde₃_eq_reduced_all_z hx_ioc (hθ₃ x hx_ioc) (hθ₄ x hx_ioc) z]
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
        have h4 : (theta₄ 0 t₃ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hθ₄ x hx_ioc)
        have h4_eq : (theta₄ 0 t₃ x : ℂ) =
            (x : ℂ) ^ 2 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)) := by
          simp only [theta₄_apply]; push_cast; ring
        have hden : (15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ) ≠ 0 := by
          intro h0
          apply h4
          rw [h4_eq, h0, mul_zero]
        simp only [redFtilde₃, redTheta₃_apply]
        rw [h4_eq]
        push_cast
        field_simp [hxC, hden]
        ring
      rw [tendsto_congr' hev]
      have hrat : ContinuousAt (fun x : ℝ ↦
          45 * (x : ℂ) ^ 8 * (z : ℂ) ^ 2 / (128 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)))) 0 :=
        ContinuousAt.div
          (((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 8)).mul
            continuousAt_const))
          (continuousAt_const.mul
            ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 6)).add
              continuousAt_const))
          (by simp [ht₃])
      have hcont : ContinuousAt (fun x : ℝ ↦
          (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
            ((-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) +
              ((45 * (x : ℂ) ^ 8 * (z : ℂ) ^ 2 /
                (128 * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)))) *
                besselJReducedFactor 3 ((x * z : ℝ) : ℂ)))) 0 :=
        (hsqrt.mul continuousAt_const).mul
          ((((((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).pow 2).div_const
            4).neg).mul hj2).add (hrat.mul hj3))
      simpa using hcont.continuousWithinAt.tendsto
  · have hev : (fun x ↦ ftilde₃ t₂ t₃ x z) =ᶠ[𝓝[>] 0] fun x ↦
        (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * redFtilde₃ t₂ t₃ x z := by
      filter_upwards [Ioo_mem_nhdsGT hT] with x hx
      exact ftilde₃_eq_reduced_all_z ⟨hx.1, hx.2.le⟩ (hθ₃ x ⟨hx.1, hx.2.le⟩)
        (hθ₄ x ⟨hx.1, hx.2.le⟩) z
    rw [tendsto_congr' hev]
    have hred : ContinuousAt (fun x : ℝ ↦ (redTheta₃ t₂ x : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp (contDiff_redTheta₃ t₂).continuous).continuousAt
    have hth4 : ContinuousAt (fun x : ℝ ↦ (theta₄ t₂ t₃ x : ℂ)) 0 :=
      (Complex.continuous_ofReal.comp (contDiff_theta₄ t₂ t₃).continuous).continuousAt
    have hth4_0 : (theta₄ t₂ t₃ 0 : ℂ) ≠ 0 := by
      simp [theta₄_apply, ht₂]
    have hxz : ContinuousAt (fun x : ℝ ↦ (x : ℂ) * (z : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.mul continuousAt_const
    have hR : ContinuousAt (fun x : ℝ ↦ redFtilde₃ t₂ t₃ x z) 0 := by
      dsimp only [redFtilde₃]
      refine ContinuousAt.add ?_ ?_
      · refine ContinuousAt.mul ?_ hj2
        exact (((hxz.pow 2).div_const 4).neg).sub
          ((continuousAt_const.mul hred).div hth4 hth4_0)
      · refine ContinuousAt.mul ?_ hj3
        exact ((continuousAt_const.mul (hred.pow 2)).mul (hxz.pow 2)).div
          (continuousAt_const.mul hth4) (mul_ne_zero (by norm_num) hth4_0)
    have hcont : ContinuousAt (fun x : ℝ ↦
        (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * redFtilde₃ t₂ t₃ x z) 0 :=
      (hsqrt.mul continuousAt_const).mul hR
    simpa using hcont.continuousWithinAt.tendsto

/-- Explicit Darboux Christoffel–Darboux closed form of `K₃` in `(f₂(T, z_i), f₃(T, z_i))`. -/
theorem K₃_closedForm {t₂ t₃ T z₁ z₂ : ℝ} (hT : 0 < T)
    (hθ₃ : ∀ x ∈ Set.Ioc 0 T, redTheta₃ t₂ x ≠ 0)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ t₂ t₃ x ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₃ t₂ t₃ T z₁ z₂ = slepianKernel 2 T z₁ z₂ +
      ((D₃ T t₂ t₃ : ℂ))⁻¹ *
        (2560 * (t₂ : ℂ) ^ 2 * (z₁ : ℂ) ^ (-2 : ℤ) * (z₂ : ℂ) ^ (-2 : ℤ) *
            slepianEigenfn 2 T z₁ * slepianEigenfn 2 T z₂ -
          160 * (T : ℂ) * (t₂ : ℂ) * (3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ)) *
            (z₁ : ℂ) ^ (-2 : ℤ) * (z₂ : ℂ) ^ (-1 : ℤ) *
            slepianEigenfn 2 T z₁ * slepianEigenfn 3 T z₂ -
          160 * (T : ℂ) * (t₂ : ℂ) * (3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ)) *
            (z₁ : ℂ) ^ (-1 : ℤ) * (z₂ : ℂ) ^ (-2 : ℤ) *
            slepianEigenfn 3 T z₁ * slepianEigenfn 2 T z₂ +
          10 * (T : ℂ) ^ 2 * (3 * (T : ℂ) ^ 4 + 4 * (t₂ : ℂ)) ^ 2 *
            (z₁ : ℂ) ^ (-1 : ℤ) * (z₂ : ℂ) ^ (-1 : ℤ) *
            slepianEigenfn 3 T z₁ * slepianEigenfn 3 T z₂) := by
  let F : ℝ → ℂ := fun x ↦
    ((z₁ : ℂ) * ftilde₂ t₂ x z₁ * ftilde₃ t₂ t₃ x z₂ -
      (z₂ : ℂ) * ftilde₃ t₂ t₃ x z₁ * ftilde₂ t₂ x z₂) / ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  have hF_deriv_ioc : ∀ x ∈ Set.Ioc 0 T,
      HasDerivAt F (ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂) x := by
    intro x hx
    have hred_ne : redTheta₃ t₂ x ≠ 0 := hθ₃ x hx
    have h3_ne : theta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx.1).mpr hred_ne
    have h4_ne : theta₄ t₂ t₃ x ≠ 0 := hθ₄ x hx
    have hφ : ContDiffAt ℝ 2 (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) x :=
      ((contDiff_theta₄ t₂ t₃).contDiffAt.div (contDiffAt_theta₃ t₂ hx.1) h3_ne).of_le
        (by norm_num)
    have hψ₁ : ContDiffAt ℝ 2 (fun t ↦ ftilde₂ t₂ t z₁) x :=
      (contDiffAt_ftilde₂_left t₂ hx.1 h3_ne hz₁).of_le (by norm_num)
    have hψ₂ : ContDiffAt ℝ 2 (fun t ↦ ftilde₂ t₂ t z₂) x :=
      (contDiffAt_ftilde₂_left t₂ hx.1 h3_ne hz₂).of_le (by norm_num)
    have hcd := hasDerivAt_darboux_christoffel_darboux hz₁C hz₂C hdiff hφ hψ₁ hψ₂
      (div_ne_zero h4_ne h3_ne) (schrodingerOp_V₃_zeroMode t₂ t₃ hx.1 h3_ne)
      (schrodingerOpℂ_V₃_ftilde₂ t₂ hx.1 h3_ne hz₁)
      (schrodingerOpℂ_V₃_ftilde₂ t₂ hx.1 h3_ne hz₂)
    have hF_eq : (fun t ↦
        ((z₁ : ℂ) * ftilde₂ t₂ t z₁ *
            darbouxEigenfn (fun s ↦ theta₄ t₂ t₃ s / theta₃ t₂ s)
              (fun s ↦ ftilde₂ t₂ s z₂) (z₂ : ℂ) t -
          (z₂ : ℂ) * darbouxEigenfn (fun s ↦ theta₄ t₂ t₃ s / theta₃ t₂ s)
            (fun s ↦ ftilde₂ t₂ s z₁) (z₁ : ℂ) t * ftilde₂ t₂ t z₂) /
        ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)) = F := by
      ext t
      simp only [F, ftilde₃_apply]
    rw [hF_eq, ← ftilde₃_apply, ← ftilde₃_apply] at hcd
    exact hcd
  have hF_deriv : ∀ x ∈ Set.Ioo 0 T,
      HasDerivAt F (ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂) x :=
    fun x hx ↦ hF_deriv_ioc x ⟨hx.1, hx.2.le⟩
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (z₁ : ℂ))).mul
      (tendsto_ftilde₂_zero_right hT hθ₃ hz₁)).mul
      (tendsto_ftilde₃_zero_right hT hθ₃ hθ₄ (z := z₂))
    have h2 := ((tendsto_const_nhds (x := (z₂ : ℂ))).mul
      (tendsto_ftilde₃_zero_right hT hθ₃ hθ₄ (z := z₁))).mul
      (tendsto_ftilde₂_zero_right hT hθ₃ hz₂)
    simpa only [mul_zero, sub_zero, zero_div] using
      (h1.sub h2).div_const ((z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2)
  have hF_T : Tendsto F (𝓝[<] T) (𝓝 (F T)) :=
    (hF_deriv_ioc T ⟨hT, le_rfl⟩).continuousAt.continuousWithinAt
  have hI_int :
      IntervalIntegrable (fun x ↦ ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂) volume 0 T := by
    let g : ℝ → ℂ := fun x ↦ if x = 0 then 0 else ftilde₃ t₂ t₃ x z₁ * ftilde₃ t₂ t₃ x z₂
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hx_pos
      · have hg0 : g 0 = 0 := by
          dsimp only [g]
          exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [ContinuousWithinAt, hg0]
        have hlim : Tendsto (fun t ↦ ftilde₃ t₂ t₃ t z₁ * ftilde₃ t₂ t₃ t z₂) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_ftilde₃_zero_right hT hθ₃ hθ₄ (z := z₁)).mul
              (tendsto_ftilde₃_zero_right hT hθ₃ hθ₄ (z := z₂))
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hlim ε hε
        refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
        by_cases hy0 : y = 0
        · subst hy0
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, dist_self]
          exact hε
        · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
          have hgy : g y = ftilde₃ t₂ t₃ y z₁ * ftilde₃ t₂ t₃ y z₂ := by
            dsimp only [g]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hy0
          rw [hgy]
          exact hball hy_pos hdist
      · have hx_ioc : x ∈ Set.Ioc 0 T := ⟨hx_pos, hx.2⟩
        have hcd := (contDiffAt_ftilde₃_left t₂ t₃ hx_pos ((theta₃_ne_zero_iff t₂ hx_pos).mpr
          (hθ₃ x hx_ioc)) (hθ₄ x hx_ioc) hz₁).mul
          (contDiffAt_ftilde₃_left t₂ t₃ hx_pos ((theta₃_ne_zero_iff t₂ hx_pos).mpr
            (hθ₃ x hx_ioc)) (hθ₄ x hx_ioc) hz₂)
        have hev : g =ᶠ[𝓝 x] fun t ↦ ftilde₃ t₂ t₃ t z₁ * ftilde₃ t₂ t₃ t z₂ := by
          filter_upwards [eventually_gt_nhds hx_pos] with t ht
          dsimp only [g]
          split_ifs with h0
          · exact absurd h0 ht.ne'
          · rfl
        exact ((hcd.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt)
    have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT.le
    refine hg_int.congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
    rw [min_eq_left hT.le, max_eq_right hT.le] at hx
    dsimp only [g]
    split_ifs with h0
    · exact absurd h0 hx.1.ne'
    · rfl
  have hK_eq : K₃ t₂ t₃ T z₁ z₂ = F T := by
    rw [K₃_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hF_deriv hI_int
      hF_zero hF_T, sub_zero]
  rw [hK_eq]
  have hredT : redTheta₃ t₂ T ≠ 0 := hθ₃ T ⟨hT, le_rfl⟩
  have h3T : theta₃ t₂ T ≠ 0 := (theta₃_ne_zero_iff t₂ hT).mpr hredT
  have h4T : theta₄ t₂ t₃ T ≠ 0 := hθ₄ T ⟨hT, le_rfl⟩
  have h2T : theta₂ 0 T ≠ 0 := by simp only [theta₂_apply]; positivity [hT.ne']
  have hφ₁ : ContDiffAt ℝ 2 (fun t ↦ theta₃ t₂ t / theta₂ 0 t) T :=
    ((contDiffAt_theta₃ t₂ hT).div (contDiff_theta₂ 0).contDiffAt h2T).of_le (by norm_num)
  have hψ₁ : ContDiffAt ℝ 2 (fun t ↦ slepianEigenfn 2 t z₁) T :=
    (contDiffAt_slepianEigenfn_left 2 hT hz₁).of_le (by norm_num)
  have hψ₂ : ContDiffAt ℝ 2 (fun t ↦ slepianEigenfn 2 t z₂) T :=
    (contDiffAt_slepianEigenfn_left 2 hT hz₂).of_le (by norm_num)
  have heig₁ : schrodingerOpℂ (V₂ 0) (fun t ↦ slepianEigenfn 2 t z₁) T =
      (z₁ : ℂ) ^ 2 * slepianEigenfn 2 T z₁ := by
    rw [schrodingerOpℂ_congr (V₂_zero hT) EventuallyEq.rfl]
    exact schrodingerOpℂ_slepianEigenfn 2 hT hz₁
  have heig₂ : schrodingerOpℂ (V₂ 0) (fun t ↦ slepianEigenfn 2 t z₂) T =
      (z₂ : ℂ) ^ 2 * slepianEigenfn 2 T z₂ := by
    rw [schrodingerOpℂ_congr (V₂_zero hT) EventuallyEq.rfl]
    exact schrodingerOpℂ_slepianEigenfn 2 hT hz₂
  have hdt := darboux_double_step_christoffel_darboux
    (φ₁ := fun t ↦ theta₃ t₂ t / theta₂ 0 t) (φ₂ := fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t)
    hz₁C hz₂C hdiff hφ₁ hψ₁ hψ₂ (div_ne_zero h3T h2T) (div_ne_zero h4T h3T)
    (schrodingerOp_V₂_zeroMode t₂ hT) heig₁ heig₂
  have htel := logDeriv_quotient_telescope
    ((contDiff_theta₂ 0).contDiffAt.differentiableAt (by simp))
    ((contDiffAt_theta₃ t₂ hT).differentiableAt (by simp))
    ((contDiff_theta₄ t₂ t₃).contDiffAt.differentiableAt (by simp)) h2T h3T h4T
  have hlog : deriv (fun t ↦ theta₄ t₂ t₃ t / theta₂ 0 t) T / (theta₄ t₂ t₃ T / theta₂ 0 T) =
      5 * (3 * T ^ 4 + 4 * t₂) ^ 2 / (16 * T * theta₄ t₂ t₃ T) := by
    rw [((hasDerivAt_theta₄ t₂ t₃ T).fun_div (hasDerivAt_theta₂ 0 T) h2T).deriv,
      theta₄_apply, theta₂_apply]
    have h4T' : (15 / 32 : ℝ) * T ^ 8 + (15 / 4 : ℝ) * t₂ * T ^ 4 + t₃ * T ^ 2 -
        (5 / 2 : ℝ) * t₂ ^ 2 ≠ 0 := by
      simpa only [theta₄_apply] using h4T
    field_simp [hT.ne', h4T']
    ring
  rw [← ftilde₂_def t₂ z₁, ← ftilde₂_def t₂ z₂, ← ftilde₃_apply, ← ftilde₃_apply] at hdt
  dsimp only at hdt
  change F T = _
  dsimp only [F]
  rw [hdt, htel, hlog, ftilde₂_eq t₂ hT h3T hz₁, ftilde₂_eq t₂ hT h3T hz₂,
    slepianKernel_closedForm 2 hT.le hz₁ hz₂ hdiff]
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hredTC : (redTheta₃ t₂ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hredT
  have h4TC : (theta₄ t₂ t₃ T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h4T
  simp only [Nat.reduceAdd, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    zpow_one, D₃_eq_theta₄]
  push_cast
  field_simp [hTC, hredTC, h4TC, hz₁C, hz₂C, hdiff]
  simp only [redTheta₃_apply, theta₄_apply]
  push_cast
  ring

/-- Split-kernel representation of `K₃` in `BivMod` form for `slepianPolyComm_spec`. -/
theorem K₃_eq_splitKernel (G : ℂ) {t₂ t₃ T z₁ z₂ : ℝ} (hT : 0 < T)
    (hθ₃ : ∀ x ∈ Set.Ioc 0 T, redTheta₃ t₂ x ≠ 0)
    (hθ₄ : ∀ x ∈ Set.Ioc 0 T, theta₄ t₂ t₃ x ≠ 0)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    K₃ t₂ t₃ T z₁ z₂ = ((1 : ℤ) : ℂ) * slepianKernel 2 T z₁ z₂ +
      (SPoly.eval G (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) dDenom₃)⁻¹ *
        BivMod.eval G (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
          (slepianEigenfn 2 T) (slepianEigenfn 3 T) ex3PertBiv z₁ z₂ := by
  rw [K₃_closedForm hT hθ₃ hθ₄ hz₁ hz₂ hdiff, eval_dDenom₃]
  simp only [Int.cast_one, one_mul, ex3PertBiv_def, BivMod.eval_apply, BivLPoly.eval_cons,
    BivLPoly.eval_nil, add_zero, BivKey.eval_apply, Mono4.eval_apply, pow_zero, pow_one,
    one_mul, mul_one]
  push_cast
  ring

/-! ### 2. Divergence-Form Operator and Polynomial Representation in `𝔸₀, 𝔸₂, 𝔸₄` -/

/-- Scaled `k = 0` divergence coefficient `9 * 4⁵ * a₀(z)`. -/
def ex3_c0 : LPoly :=
  [(⟨-10, ⟨10, 0, 0, 0⟩⟩, -8881133625), (⟨-8, ⟨8, 0, 0, 0⟩⟩, 12038870025),
   (⟨-6, ⟨6, 0, 0, 0⟩⟩, -3853190250), (⟨-6, ⟨8, 2, 0, 0⟩⟩, 187960500),
   (⟨-6, ⟨10, 0, 1, 0⟩⟩, 37584000), (⟨-4, ⟨4, 0, 0, 0⟩⟩, 116093250),
   (⟨-4, ⟨6, 2, 0, 0⟩⟩, -185749200), (⟨-4, ⟨8, 0, 1, 0⟩⟩, -23241600),
   (⟨-4, ⟨10, 0, 0, 1⟩⟩, -414720), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 637875), (⟨-2, ⟨4, 2, 0, 0⟩⟩, 17350200),
   (⟨-2, ⟨6, 0, 1, 0⟩⟩, 270720), (⟨-2, ⟨6, 4, 0, 0⟩⟩, -1360800), (⟨-2, ⟨8, 0, 0, 1⟩⟩, 92160),
   (⟨-2, ⟨8, 2, 1, 0⟩⟩, -1082880), (⟨-2, ⟨10, 0, 2, 0⟩⟩, 61440), (⟨2, ⟨0, 2, 0, 0⟩⟩, 714420),
   (⟨2, ⟨2, 4, 0, 0⟩⟩, 6804000), (⟨2, ⟨4, 2, 1, 0⟩⟩, -1451520), (⟨2, ⟨4, 6, 0, 0⟩⟩, -362880),
   (⟨2, ⟨6, 2, 0, 1⟩⟩, 221184), (⟨2, ⟨6, 4, 1, 0⟩⟩, 645120), (⟨2, ⟨8, 2, 2, 0⟩⟩, -245760),
   (⟨4, ⟨0, 4, 0, 0⟩⟩, 23496480), (⟨4, ⟨2, 6, 0, 0⟩⟩, -8951040), (⟨4, ⟨4, 4, 1, 0⟩⟩, 1935360),
   (⟨4, ⟨6, 4, 0, 1⟩⟩, 49152), (⟨6, ⟨0, 6, 0, 0⟩⟩, 18345600), (⟨6, ⟨2, 8, 0, 0⟩⟩, -564480),
   (⟨6, ⟨4, 6, 1, 0⟩⟩, 122880), (⟨8, ⟨0, 8, 0, 0⟩⟩, 1071360), (⟨10, ⟨0, 10, 0, 0⟩⟩, 9216)]

/-- Scaled `k = 1` divergence coefficient `9 * 4⁴ * a₁(z)`. -/
def ex3_c1 : LPoly :=
  [(⟨-8, ⟨8, 0, 0, 0⟩⟩, 411684525), (⟨-6, ⟨6, 0, 0, 0⟩⟩, -295463700),
   (⟨-4, ⟨4, 0, 0, 0⟩⟩, 11141550), (⟨-4, ⟨6, 2, 0, 0⟩⟩, -17010000),
   (⟨-4, ⟨8, 0, 1, 0⟩⟩, -3127680), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 1190700), (⟨-2, ⟨4, 2, 0, 0⟩⟩, 18370800),
   (⟨-2, ⟨6, 0, 1, 0⟩⟩, 449280), (⟨-2, ⟨8, 0, 0, 1⟩⟩, 92160), (⟨0, ⟨0, 0, 0, 0⟩⟩, 10125),
   (⟨0, ⟨2, 2, 0, 0⟩⟩, 1432080), (⟨0, ⟨4, 0, 1, 0⟩⟩, -86400), (⟨0, ⟨4, 4, 0, 0⟩⟩, 1248480),
   (⟨0, ⟨6, 0, 0, 1⟩⟩, 6144), (⟨0, ⟨6, 2, 1, 0⟩⟩, 1059840), (⟨0, ⟨8, 0, 2, 0⟩⟩, -61440),
   (⟨2, ⟨0, 2, 0, 0⟩⟩, 524880), (⟨2, ⟨2, 4, 0, 0⟩⟩, 3516480), (⟨2, ⟨4, 2, 1, 0⟩⟩, 414720),
   (⟨2, ⟨6, 2, 0, 1⟩⟩, 24576), (⟨4, ⟨0, 4, 0, 0⟩⟩, 6432480), (⟨4, ⟨2, 6, 0, 0⟩⟩, -103680),
   (⟨4, ⟨4, 4, 1, 0⟩⟩, 92160), (⟨6, ⟨0, 6, 0, 0⟩⟩, 840960), (⟨8, ⟨0, 8, 0, 0⟩⟩, 11520)]

/-- Scaled `k = 2` divergence coefficient `9 * 4³ * a₂(z)`. -/
def ex3_c2 : LPoly :=
  [(⟨-6, ⟨6, 0, 0, 0⟩⟩, -8930250), (⟨-4, ⟨4, 0, 0, 0⟩⟩, 4133430), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 17010),
   (⟨-2, ⟨4, 2, 0, 0⟩⟩, 1020600), (⟨-2, ⟨6, 0, 1, 0⟩⟩, 178560), (⟨0, ⟨0, 0, 0, 0⟩⟩, 10530),
   (⟨0, ⟨2, 2, 0, 0⟩⟩, 1207440), (⟨0, ⟨4, 0, 1, 0⟩⟩, -17280), (⟨0, ⟨6, 0, 0, 1⟩⟩, 3072),
   (⟨2, ⟨0, 2, 0, 0⟩⟩, 467640), (⟨2, ⟨2, 4, 0, 0⟩⟩, 99360), (⟨2, ⟨4, 2, 1, 0⟩⟩, 23040),
   (⟨4, ⟨0, 4, 0, 0⟩⟩, 228960), (⟨6, ⟨0, 6, 0, 0⟩⟩, 5760)]

/-- Scaled `k = 3` divergence coefficient `9 * 4² * a₃(z)`. -/
def ex3_c3 : LPoly :=
  [(⟨-4, ⟨4, 0, 0, 0⟩⟩, 85050), (⟨-2, ⟨2, 0, 0, 0⟩⟩, 11340), (⟨0, ⟨0, 0, 0, 0⟩⟩, 1530),
   (⟨0, ⟨2, 2, 0, 0⟩⟩, 33840), (⟨0, ⟨4, 0, 1, 0⟩⟩, 1920), (⟨2, ⟨0, 2, 0, 0⟩⟩, 23760),
   (⟨4, ⟨0, 4, 0, 0⟩⟩, 1440)]

/-- Scaled `k = 4` divergence coefficient `9 * 4¹ * a₄(z)`. -/
def ex3_c4 : LPoly :=
  [(⟨-2, ⟨2, 0, 0, 0⟩⟩, 2835), (⟨0, ⟨0, 0, 0, 0⟩⟩, 585), (⟨2, ⟨0, 2, 0, 0⟩⟩, 180)]

/-- Scaled `k = 5` divergence coefficient `9 * a₅(z)`. -/
def ex3_c5 : LPoly :=
  [(⟨0, ⟨0, 0, 0, 0⟩⟩, 9)]

/-- List `[ex3_c0, ..., ex3_c5]` of scaled divergence coefficients (`9 * 4^(5 - k) * a_k(z)`). -/
def ex3DivLPolys : List LPoly :=
  [ex3_c0, ex3_c1, ex3_c2, ex3_c3, ex3_c4, ex3_c5]

theorem ex3DivLPolys_def :
    ex3DivLPolys = [ex3_c0, ex3_c1, ex3_c2, ex3_c3, ex3_c4, ex3_c5] := by
  simp [ex3DivLPolys]

theorem ex3DivLPolys_length : ex3DivLPolys.length = 6 := by
  simp [ex3DivLPolys]

/-- Exact rational-coefficient even Laurent polynomial coefficients `a_k(z)` (`k = 0..5`) of
the order-10 divergence-form commuting differential operator. -/
noncomputable def ex3DivCoeffs (G T t₂ t₃ : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ((9 : ℂ) * (4 : ℂ) ^ (5 - k))⁻¹ *
    LPoly.eval G T t₂ t₃ (t : ℂ) (ex3DivLPolys.getD k LPoly.zero)

theorem ex3DivCoeffs_def (G T t₂ t₃ : ℂ) (k : ℕ) :
    ex3DivCoeffs G T t₂ t₃ k = fun t : ℝ ↦
      ((9 : ℂ) * (4 : ℂ) ^ (5 - k))⁻¹ *
        LPoly.eval G T t₂ t₃ (t : ℂ) (ex3DivLPolys.getD k LPoly.zero) := by
  ext t; simp [ex3DivCoeffs]

@[simp]
theorem ex3DivCoeffs_apply (G T t₂ t₃ : ℂ) (k : ℕ) (t : ℝ) :
    ex3DivCoeffs G T t₂ t₃ k t =
      ((9 : ℂ) * (4 : ℂ) ^ (5 - k))⁻¹ *
        LPoly.eval G T t₂ t₃ (t : ℂ) (ex3DivLPolys.getD k LPoly.zero) := by
  simp [ex3DivCoeffs]

theorem ex3DivCoeffs_five (G T t₂ t₃ : ℂ) (t : ℝ) : ex3DivCoeffs G T t₂ t₃ 5 t = 1 := by
  simp [ex3DivCoeffs_apply, ex3DivLPolys_def, ex3_c5, Mono4.eval_apply]

private theorem lpoly_eval_neg_of_even (G T t₂ t₃ z : ℂ) :
    ∀ a : LPoly, a.Forall (fun p ↦ p.1.zExp % 2 = 0) →
      LPoly.eval G T t₂ t₃ (-z) a = LPoly.eval G T t₂ t₃ z a
  | [], _ => by simp
  | (k, c) :: xs, h => by
    rw [List.forall_cons] at h
    dsimp only at h
    have ih := lpoly_eval_neg_of_even G T t₂ t₃ z xs h.2
    have hpow : (-z) ^ k.zExp = z ^ k.zExp := by
      have hk : k.zExp = 2 * (k.zExp / 2) := by omega
      rw [hk, zpow_mul, zpow_mul]
      congr 1
      have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
      rw [h2, zpow_natCast, zpow_natCast, neg_sq]
    simp only [LPoly.eval_cons, LKey.eval_apply, hpow, ih]

private theorem ex3DivLPolys_even_keys :
    ∀ k ≤ 5, (ex3DivLPolys.getD k LPoly.zero).Forall (fun p ↦ p.1.zExp % 2 = 0) := by
  decide

theorem ex3DivCoeffs_even (G T t₂ t₃ : ℂ) (k : ℕ) (t : ℝ) :
    ex3DivCoeffs G T t₂ t₃ k (-t) = ex3DivCoeffs G T t₂ t₃ k t := by
  by_cases hk : k ≤ 5
  · simp only [ex3DivCoeffs_apply, Complex.ofReal_neg,
      lpoly_eval_neg_of_even G T t₂ t₃ (t : ℂ) _ (ex3DivLPolys_even_keys k hk)]
  · have hlen : ex3DivLPolys.length ≤ k := by rw [ex3DivLPolys_length]; omega
    simp only [ex3DivCoeffs_apply, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hlen, Option.getD_none, LPoly.eval_zero]

/-- Exact Laurent degree `10 - 2k` and parity verification for `a_k(z)` (`k = 0..5`):
all exponents are even in `[-(10 - 2k), 10 - 2k]`, and for `G, T ≠ 0` both extreme coefficients
of `z^(10 - 2k)` and `z^-(10 - 2k)` are nonzero. -/
theorem ex3DivLPolys_laurent_degree {G T : ℂ} (hG : G ≠ 0) (hT : T ≠ 0) (k : ℕ) (hk : k ≤ 5) :
    (ex3DivLPolys.getD k LPoly.zero).Forall
        (fun p ↦ p.1.zExp % 2 = 0 ∧
          -(10 - 2 * (k : ℤ)) ≤ p.1.zExp ∧ p.1.zExp ≤ 10 - 2 * (k : ℤ)) ∧
      (SPoly.eval G T 0 0
          ((ex3DivLPolys.getD k LPoly.zero).filterMap
            (fun p ↦ if p.1.zExp = 10 - 2 * (k : ℤ) then some (p.1.m, p.2) else none)) ≠ 0 ∧
       SPoly.eval G T 0 0
          ((ex3DivLPolys.getD k LPoly.zero).filterMap
            (fun p ↦ if p.1.zExp = -(10 - 2 * (k : ℤ)) then some (p.1.m, p.2) else none)) ≠
          0) := by
  have hb : ∀ j ≤ 5, (ex3DivLPolys.getD j LPoly.zero).Forall
      (fun p ↦ p.1.zExp % 2 = 0 ∧
        -(10 - 2 * (j : ℤ)) ≤ p.1.zExp ∧ p.1.zExp ≤ 10 - 2 * (j : ℤ)) := by
    decide
  refine ⟨hb k hk, ?_⟩
  interval_cases k <;>
    simp [ex3DivLPolys_def, ex3_c0, ex3_c1, ex3_c2, ex3_c3, ex3_c4, ex3_c5,
      SPoly.eval_cons, SPoly.eval_nil, Mono4.eval_apply, hG, hT]

private theorem ex3DivCoeffs_contDiffOn (G T t₂ t₃ : ℂ) :
    ∀ k ≤ 5, ContDiffOn ℝ ∞ (ex3DivCoeffs G T t₂ t₃ k) {0}ᶜ := by
  intro k _
  have hfun : ex3DivCoeffs G T t₂ t₃ k = fun t : ℝ ↦
      ((9 : ℂ) * (4 : ℂ) ^ (5 - k))⁻¹ *
        LPoly.eval G T t₂ t₃ (t : ℂ) (ex3DivLPolys.getD k LPoly.zero) :=
    ex3DivCoeffs_def G T t₂ t₃ k
  rw [hfun]
  exact contDiffOn_const.mul (LPoly.contDiffOn_eval G T t₂ t₃ _)

/-- Order-10 divergence-form differential operator `∑_{k=0}^5 ∂_z^k (z² - G²)^k a_k(z) ∂_z^k`. -/
noncomputable def ex3DivOp (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  LOp.divOpEval G (ex3DivCoeffs G T t₂ t₃) 5 u z

theorem ex3DivOp_def (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) :
    ex3DivOp G T t₂ t₃ u = LOp.divOpEval G (ex3DivCoeffs G T t₂ t₃) 5 u := by
  ext z; simp [ex3DivOp]

@[simp]
theorem ex3DivOp_apply (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex3DivOp G T t₂ t₃ u z = LOp.divOpEval G (ex3DivCoeffs G T t₂ t₃) 5 u z := by
  simp [ex3DivOp]

/-- Formal `SlepianPolyTerm` list representing `9 * 4⁵` times the polynomial operator in
`𝔸₀, 𝔸₂, 𝔸₄` (`p₁ = t₂`, `p₂ = t₃`). -/
def ex3NiceTerms : List SlepianPolyTerm :=
  [([(⟨0, 0, 0, 0⟩, 9)], 4, 5), ([(⟨0, 0, 0, 0⟩, -855)], 4, 4),
   ([(⟨0, 0, 0, 0⟩, 27882), (⟨2, 2, 0, 0⟩, -5760)], 4, 3),
   ([(⟨0, 0, 0, 0⟩, -354654), (⟨2, 2, 0, 0⟩, 402048)], 4, 2),
   ([(⟨0, 0, 0, 0⟩, 1463805), (⟨2, 2, 0, 0⟩, -8744832), (⟨4, 4, 0, 0⟩, 331776)], 4, 1),
   ([(⟨2, 2, 0, 0⟩, 57571920), (⟨4, 4, 0, 0⟩, -12200544)], 4, 0),
   ([(⟨8, 0, 2, 0⟩, -81920)], 2, 1), ([(⟨8, 0, 2, 0⟩, 20480)], 4, 1),
   ([(⟨6, 0, 0, 1⟩, 3072)], 2, 2), ([(⟨6, 0, 0, 1⟩, -18432)], 2, 1),
   ([(⟨8, 2, 0, 1⟩, -270336)], 0, 0),
   ([(⟨4, 0, 1, 0⟩, 464640), (⟨6, 2, 1, 0⟩, -81920)], 2, 1),
   ([(⟨4, 0, 1, 0⟩, -1920)], 0, 3),
   ([(⟨4, 0, 1, 0⟩, -44160), (⟨6, 2, 1, 0⟩, -40960)], 4, 1),
   ([(⟨4, 0, 1, 0⟩, -13440)], 0, 2), ([(⟨4, 0, 1, 0⟩, -65280)], 2, 2),
   ([(⟨4, 0, 1, 0⟩, 3840)], 2, 3), ([(⟨6, 2, 1, 0⟩, -936960)], 0, 0)]

theorem ex3NiceTerms_def :
    ex3NiceTerms =
      [([(⟨0, 0, 0, 0⟩, 9)], 4, 5), ([(⟨0, 0, 0, 0⟩, -855)], 4, 4),
       ([(⟨0, 0, 0, 0⟩, 27882), (⟨2, 2, 0, 0⟩, -5760)], 4, 3),
       ([(⟨0, 0, 0, 0⟩, -354654), (⟨2, 2, 0, 0⟩, 402048)], 4, 2),
       ([(⟨0, 0, 0, 0⟩, 1463805), (⟨2, 2, 0, 0⟩, -8744832), (⟨4, 4, 0, 0⟩, 331776)], 4, 1),
       ([(⟨2, 2, 0, 0⟩, 57571920), (⟨4, 4, 0, 0⟩, -12200544)], 4, 0),
       ([(⟨8, 0, 2, 0⟩, -81920)], 2, 1), ([(⟨8, 0, 2, 0⟩, 20480)], 4, 1),
       ([(⟨6, 0, 0, 1⟩, 3072)], 2, 2), ([(⟨6, 0, 0, 1⟩, -18432)], 2, 1),
       ([(⟨8, 2, 0, 1⟩, -270336)], 0, 0),
       ([(⟨4, 0, 1, 0⟩, 464640), (⟨6, 2, 1, 0⟩, -81920)], 2, 1),
       ([(⟨4, 0, 1, 0⟩, -1920)], 0, 3),
       ([(⟨4, 0, 1, 0⟩, -44160), (⟨6, 2, 1, 0⟩, -40960)], 4, 1),
       ([(⟨4, 0, 1, 0⟩, -13440)], 0, 2), ([(⟨4, 0, 1, 0⟩, -65280)], 2, 2),
       ([(⟨4, 0, 1, 0⟩, 3840)], 2, 3), ([(⟨6, 2, 1, 0⟩, -936960)], 0, 0)] := by
  simp [ex3NiceTerms]

/-- Only even Slepian orders `ν ∈ {0, 2, 4}` appear in the polynomial representation. -/
theorem ex3NiceTerms_even_orders :
    ex3NiceTerms.Forall (fun t ↦ Even t.2.1 ∧ t.2.1 ∈ ({0, 2, 4} : Finset ℕ)) := by
  decide

/-- Explicit polynomial-in-`(𝔸₀, 𝔸₂, 𝔸₄)` differential operator with polynomial coefficients
in `(G, T, t₂, t₃)`. -/
noncomputable def ex3NiceDiffOp (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  let A₀ := slepianDiffOp G T 0
  let A₂ := slepianDiffOp G T 2
  let A₄ := slepianDiffOp G T 4
  A₄^[5] u z + (-95 / 4 : ℂ) * A₄^[4] u z +
    (-(320 * G ^ 2 * T ^ 2 - 1549) / 8) * A₄^[3] u z +
    ((22336 * G ^ 2 * T ^ 2 - 19703) / 32) * A₄^[2] u z +
    ((36864 * G ^ 4 * T ^ 4 - 971648 * G ^ 2 * T ^ 2 + 162645) / 256) * A₄ u z -
    ((84726 * G ^ 4 * T ^ 4 - 399805 * G ^ 2 * T ^ 2) / 64) * u z +
    t₂ ^ 2 * ((-320 / 9 : ℂ) * G ^ 8 * A₂ u z + (80 / 9 : ℂ) * G ^ 8 * A₄ u z) +
    t₃ * ((16 / 3 : ℂ) * G ^ 6 * A₂^[2] u z - 8 * G ^ 6 * A₂ u z -
      (88 / 3 : ℂ) * G ^ 8 * T ^ 2 * u z) +
    t₂ * ((-5 * G ^ 4 * (64 * G ^ 2 * T ^ 2 - 363) / 9) * A₂ u z +
      (-40 * G ^ 4 / 3) * A₀^[3] u z + (-5 * G ^ 4 * (64 * G ^ 2 * T ^ 2 + 69) / 18) * A₄ u z +
      (-70 * G ^ 4 / 3) * A₀^[2] u z + (-340 * G ^ 4 / 3) * A₂^[2] u z +
      (80 * G ^ 4 / 3) * A₂^[3] u z + (-305 * G ^ 6 * T ^ 2 / 3) * u z)

theorem ex3NiceDiffOp_def (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) :
    ex3NiceDiffOp G T t₂ t₃ u = fun z ↦
      let A₀ := slepianDiffOp G T 0
      let A₂ := slepianDiffOp G T 2
      let A₄ := slepianDiffOp G T 4
      A₄^[5] u z + (-95 / 4 : ℂ) * A₄^[4] u z +
        (-(320 * G ^ 2 * T ^ 2 - 1549) / 8) * A₄^[3] u z +
        ((22336 * G ^ 2 * T ^ 2 - 19703) / 32) * A₄^[2] u z +
        ((36864 * G ^ 4 * T ^ 4 - 971648 * G ^ 2 * T ^ 2 + 162645) / 256) * A₄ u z -
        ((84726 * G ^ 4 * T ^ 4 - 399805 * G ^ 2 * T ^ 2) / 64) * u z +
        t₂ ^ 2 * ((-320 / 9 : ℂ) * G ^ 8 * A₂ u z + (80 / 9 : ℂ) * G ^ 8 * A₄ u z) +
        t₃ * ((16 / 3 : ℂ) * G ^ 6 * A₂^[2] u z - 8 * G ^ 6 * A₂ u z -
          (88 / 3 : ℂ) * G ^ 8 * T ^ 2 * u z) +
        t₂ * ((-5 * G ^ 4 * (64 * G ^ 2 * T ^ 2 - 363) / 9) * A₂ u z +
          (-40 * G ^ 4 / 3) * A₀^[3] u z +
          (-5 * G ^ 4 * (64 * G ^ 2 * T ^ 2 + 69) / 18) * A₄ u z +
          (-70 * G ^ 4 / 3) * A₀^[2] u z + (-340 * G ^ 4 / 3) * A₂^[2] u z +
          (80 * G ^ 4 / 3) * A₂^[3] u z + (-305 * G ^ 6 * T ^ 2 / 3) * u z) := by
  ext z; simp [ex3NiceDiffOp]

@[simp]
theorem ex3NiceDiffOp_apply (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ex3NiceDiffOp G T t₂ t₃ u z =
      let A₀ := slepianDiffOp G T 0
      let A₂ := slepianDiffOp G T 2
      let A₄ := slepianDiffOp G T 4
      A₄^[5] u z + (-95 / 4 : ℂ) * A₄^[4] u z +
        (-(320 * G ^ 2 * T ^ 2 - 1549) / 8) * A₄^[3] u z +
        ((22336 * G ^ 2 * T ^ 2 - 19703) / 32) * A₄^[2] u z +
        ((36864 * G ^ 4 * T ^ 4 - 971648 * G ^ 2 * T ^ 2 + 162645) / 256) * A₄ u z -
        ((84726 * G ^ 4 * T ^ 4 - 399805 * G ^ 2 * T ^ 2) / 64) * u z +
        t₂ ^ 2 * ((-320 / 9 : ℂ) * G ^ 8 * A₂ u z + (80 / 9 : ℂ) * G ^ 8 * A₄ u z) +
        t₃ * ((16 / 3 : ℂ) * G ^ 6 * A₂^[2] u z - 8 * G ^ 6 * A₂ u z -
          (88 / 3 : ℂ) * G ^ 8 * T ^ 2 * u z) +
        t₂ * ((-5 * G ^ 4 * (64 * G ^ 2 * T ^ 2 - 363) / 9) * A₂ u z +
          (-40 * G ^ 4 / 3) * A₀^[3] u z +
          (-5 * G ^ 4 * (64 * G ^ 2 * T ^ 2 + 69) / 18) * A₄ u z +
          (-70 * G ^ 4 / 3) * A₀^[2] u z + (-340 * G ^ 4 / 3) * A₂^[2] u z +
          (80 * G ^ 4 / 3) * A₂^[3] u z + (-305 * G ^ 6 * T ^ 2 / 3) * u z) := by
  simp [ex3NiceDiffOp]

private theorem slepianDiffOp_smul (G T : ℂ) (ν : ℕ) (c : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianDiffOp G T ν (fun t ↦ c * u t) z = c * slepianDiffOp G T ν u z := by
  have hd2 : (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) * deriv (fun s ↦ c * u s) t) =
      fun t : ℝ ↦ c * ((G ^ 2 - (t : ℂ) ^ 2) * deriv u t) := by
    ext t
    rw [deriv_const_mul_field]
    ring
  rw [slepianDiffOp_apply, slepianDiffOp_apply, hd2, deriv_const_mul_field]
  ring

private theorem iter_four_slepianDiffOp (G T : ℂ) (ν : ℕ) :
    ∀ (j : ℕ) (u : ℝ → ℂ) (z : ℝ),
      (fun v s ↦ 4 * slepianDiffOp G T ν v s)^[j] u z =
        (4 : ℂ) ^ j * (slepianDiffOp G T ν)^[j] u z
  | 0, u, z => by simp
  | j + 1, u, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (fun v s ↦ 4 * slepianDiffOp G T ν v s)^[j] u =
        fun s ↦ (4 : ℂ) ^ j * (slepianDiffOp G T ν)^[j] u s :=
      funext fun s ↦ iter_four_slepianDiffOp G T ν j u s
    rw [heq, slepianDiffOp_smul, pow_succ']
    ring

private theorem slepianPolyDiffOp_ex3NiceTerms (G T t₂ t₃ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T t₂ t₃ ex3NiceTerms u z = 9216 * ex3NiceDiffOp G T t₂ t₃ u z := by
  simp only [ex3NiceTerms_def, slepianPolyDiffOp_cons, slepianPolyDiffOp_nil, add_zero,
    iter_four_slepianDiffOp, Function.iterate_zero, Function.iterate_one, SPoly.eval_cons,
    SPoly.eval_nil, Mono4.eval_apply, ex3NiceDiffOp_apply]
  norm_num
  ring

/-! ### 3. Structural Fast Reduction and Symbolic Identities -/

private def mergeAddAuxGen {K : Type} (cmpK : K → K → Ordering)
    (k₁ : K) (c₁ : ℤ) (t₁ : List (K × ℤ)) (rec_t₁ : List (K × ℤ) → List (K × ℤ)) :
    List (K × ℤ) → List (K × ℤ)
  | [] => (k₁, c₁) :: t₁
  | (k₂, c₂) :: t₂ =>
    match cmpK k₁ k₂ with
    | .lt => (k₁, c₁) :: rec_t₁ ((k₂, c₂) :: t₂)
    | .gt => (k₂, c₂) :: mergeAddAuxGen cmpK k₁ c₁ t₁ rec_t₁ t₂
    | .eq =>
      let c := c₁ + c₂
      if c = 0 then rec_t₁ t₂ else (k₁, c) :: rec_t₁ t₂

private def mergeAddGenFast {K : Type} (cmpK : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], b => b
  | (k₁, c₁) :: t₁, b => mergeAddAuxGen cmpK k₁ c₁ t₁ (mergeAddGenFast cmpK t₁) b

private theorem mergeAddAuxGen_eq {K : Type} (cmpK : K → K → Ordering)
    (k₁ : K) (c₁ : ℤ) (t₁ : List (K × ℤ)) {rec_t₁ : List (K × ℤ) → List (K × ℤ)}
    (hrec : ∀ l, rec_t₁ l = mergeAddGen cmpK t₁ l) :
    ∀ b : List (K × ℤ),
      mergeAddAuxGen cmpK k₁ c₁ t₁ rec_t₁ b = mergeAddGen cmpK ((k₁, c₁) :: t₁) b
  | [] => by simp [mergeAddAuxGen, mergeAddGen]
  | (k₂, c₂) :: t₂ => by
    simp only [mergeAddAuxGen]
    rw [mergeAddGen]
    cases hc : cmpK k₁ k₂
    · simp only [hrec]
    · dsimp only
      split_ifs <;> simp [hrec]
    · simp [mergeAddAuxGen_eq cmpK k₁ c₁ t₁ hrec t₂]

private theorem mergeAddGenFast_eq {K : Type} (cmpK : K → K → Ordering) :
    ∀ a b : List (K × ℤ), mergeAddGenFast cmpK a b = mergeAddGen cmpK a b
  | [], b => by simp [mergeAddGenFast, mergeAddGen]
  | (k₁, c₁) :: t₁, b => mergeAddAuxGen_eq cmpK k₁ c₁ t₁ (mergeAddGenFast_eq cmpK t₁) b

private def lpolyMulFast (a b : LPoly) : LPoly :=
  a.foldl (fun acc (k, c) ↦ mergeAddGenFast LKey.cmp acc (LPoly.mulTerm k c b)) []

private theorem lpolyMulFast_foldl (b : LPoly) :
    ∀ a acc : LPoly,
      a.foldl (fun acc (k, c) ↦ mergeAddGenFast LKey.cmp acc (LPoly.mulTerm k c b)) acc =
        a.foldl (fun acc (k, c) ↦ LPoly.add acc (LPoly.mulTerm k c b)) acc
  | [], _ => rfl
  | (k, c) :: t, acc => by
    change t.foldl (fun acc (k, c) ↦ mergeAddGenFast LKey.cmp acc (LPoly.mulTerm k c b))
        (mergeAddGenFast LKey.cmp acc (LPoly.mulTerm k c b)) =
      t.foldl (fun acc (k, c) ↦ LPoly.add acc (LPoly.mulTerm k c b))
        (LPoly.add acc (LPoly.mulTerm k c b))
    rw [mergeAddGenFast_eq LKey.cmp]
    exact lpolyMulFast_foldl b t _

private theorem lpolyMulFast_eq (a b : LPoly) : lpolyMulFast a b = LPoly.mul a b :=
  lpolyMulFast_foldl b a []

private def lopAddFast : LOp → LOp → LOp
  | [], b => b
  | a, [] => a
  | a :: t₁, b :: t₂ => mergeAddGenFast LKey.cmp a b :: lopAddFast t₁ t₂

private theorem lopAddFast_eq : ∀ a b : LOp, lopAddFast a b = LOp.add a b
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: t₁, b :: t₂ => by
    simp only [lopAddFast, LOp.add, LPoly.add, mergeAddGenFast_eq LKey.cmp, lopAddFast_eq t₁ t₂]

private def lopSmulLPFast (c : LPoly) : LOp → LOp
  | [] => []
  | a :: t => lpolyMulFast c a :: lopSmulLPFast c t

private theorem lopSmulLPFast_eq (c : LPoly) : ∀ op : LOp, lopSmulLPFast c op = LOp.smulLP c op
  | [] => rfl
  | a :: t => by simp [lopSmulLPFast, LOp.smulLP, lpolyMulFast_eq, lopSmulLPFast_eq c t]

private def lopDLeftFast : LOp → LOp
  | [] => []
  | a :: t => lopAddFast [LPoly.deriv₂ a, a] (LPoly.zero :: lopDLeftFast t)

private theorem lopDLeftFast_eq : ∀ op : LOp, lopDLeftFast op = LOp.dLeft op
  | [] => rfl
  | a :: t => by simp [lopDLeftFast, LOp.dLeft, lopAddFast_eq, lopDLeftFast_eq t]

private def lopMulFast : LOp → LOp → LOp
  | [], _ => []
  | a :: t, B => lopAddFast (lopSmulLPFast a B) (lopMulFast t (lopDLeftFast B))

private theorem lopMulFast_eq : ∀ a B : LOp, lopMulFast a B = LOp.mul a B
  | [], _ => rfl
  | a :: t, B => by
    simp [lopMulFast, LOp.mul, lopAddFast_eq, lopSmulLPFast_eq, lopDLeftFast_eq, lopMulFast_eq t]

private def lopPowFast (A : LOp) : ℕ → LOp
  | 0 => [LPoly.term 0 1]
  | k + 1 => lopMulFast A (lopPowFast A k)

private theorem lopPowFast_eq (A : LOp) : ∀ k : ℕ, lopPowFast A k = LOp.pow A k
  | 0 => rfl
  | k + 1 => by simp [lopPowFast, LOp.pow, lopMulFast_eq, lopPowFast_eq A k]

private def slepian4Fast (ν : ℕ) : LOp :=
  let c₀ : LPoly :=
    mergeAddGenFast LKey.cmp (LPoly.ofSPoly 2 (SPoly.mono ⟨0, 2, 0, 0⟩ 4))
      (LPoly.ofSPoly (-2) (SPoly.mono ⟨2, 0, 0, 0⟩ (4 * (ν : ℤ) ^ 2 - 1)))
  let c₁ : LPoly := LPoly.term 1 4
  let c₂ : LPoly :=
    mergeAddGenFast LKey.cmp (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))
  [c₀, c₁, c₂]

private theorem slepian4Fast_eq (ν : ℕ) : slepian4Fast ν = LOp.slepian4 ν := by
  simp only [slepian4Fast, mergeAddGenFast_eq LKey.cmp]
  rfl

private def lopGpowFast : ℕ → LPoly
  | 0 => LPoly.term 0 1
  | k + 1 =>
    let gfac : LPoly :=
      mergeAddGenFast LKey.cmp (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))
    lpolyMulFast gfac (lopGpowFast k)

private theorem lopGpowFast_eq : ∀ k : ℕ, lopGpowFast k = LOp.gpow k
  | 0 => rfl
  | k + 1 => by
    simp only [lopGpowFast, LOp.gpow, lpolyMulFast_eq, mergeAddGenFast_eq LKey.cmp,
      lopGpowFast_eq k]
    rfl

private def lopDPowFast : ℕ → LOp
  | 0 => [LPoly.term 0 1]
  | k + 1 => lopDLeftFast (lopDPowFast k)

private theorem lopDPowFast_eq : ∀ k : ℕ, lopDPowFast k = LOp.dPow k
  | 0 => rfl
  | k + 1 => by simp [lopDPowFast, LOp.dPow, lopDLeftFast_eq, lopDPowFast_eq k]

private def divOpScaledFast (coeffs : List LPoly) : LOp :=
  (coeffs.mapIdx fun k ak ↦
    let dk := lopDPowFast k
    lopMulFast dk (lopMulFast [lpolyMulFast (lopGpowFast k) ak] dk)).foldl lopAddFast []

private theorem foldl_lopAddFast_eq :
    ∀ (l : List LOp) (acc : LOp), l.foldl lopAddFast acc = l.foldl LOp.add acc
  | [], _ => rfl
  | a :: t, acc => by simp [lopAddFast_eq, foldl_lopAddFast_eq t]

private theorem divTermScaledFast_eq (k : ℕ) (ak : LPoly) :
    (let dk := lopDPowFast k
     lopMulFast dk (lopMulFast [lpolyMulFast (lopGpowFast k) ak] dk)) =
      LOp.divTermScaled k ak := by
  dsimp only
  rw [lopDPowFast_eq, lopMulFast_eq, lopMulFast_eq, lpolyMulFast_eq, lopGpowFast_eq]
  rfl

private theorem divOpScaledFast_eq (coeffs : List LPoly) :
    divOpScaledFast coeffs = LOp.divOpScaled coeffs := by
  have hmap : (coeffs.mapIdx fun k ak ↦
        let dk := lopDPowFast k
        lopMulFast dk (lopMulFast [lpolyMulFast (lopGpowFast k) ak] dk)) =
      coeffs.mapIdx LOp.divTermScaled := by
    congr 1; funext k ak; exact divTermScaledFast_eq k ak
  change (coeffs.mapIdx _).foldl lopAddFast [] =
    (coeffs.mapIdx LOp.divTermScaled).foldl LOp.add []
  rw [foldl_lopAddFast_eq, hmap]

private def slepianPolyToLOpFast (terms : List SlepianPolyTerm) : LOp :=
  (terms.map fun (c, μ, j) ↦
    lopSmulLPFast (LPoly.ofSPoly 0 c) (lopPowFast (slepian4Fast μ) j)).foldl lopAddFast []

private theorem slepianPolyToLOpFast_eq (terms : List SlepianPolyTerm) :
    slepianPolyToLOpFast terms = slepianPolyToLOp terms := by
  have hmap : (terms.map fun (c, μ, j) ↦
        lopSmulLPFast (LPoly.ofSPoly 0 c) (lopPowFast (slepian4Fast μ) j)) =
      terms.map fun (c, μ, j) ↦
        LOp.smulLP (LPoly.ofSPoly 0 c) (LOp.pow (LOp.slepian4 μ) j) := by
    refine List.map_congr_left fun t _ ↦ ?_
    rcases t with ⟨c, μ, j⟩
    dsimp only
    rw [lopSmulLPFast_eq, lopPowFast_eq, slepian4Fast_eq]
  change (terms.map _).foldl lopAddFast [] = (terms.map _).foldl LOp.add []
  rw [foldl_lopAddFast_eq, hmap]

private def bivMul1Fast (a : LPoly) (b : BivLPoly) : BivLPoly :=
  a.foldl (fun acc (k, c) ↦ mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₁Term k c b)) []

private theorem bivMul1Fast_foldl (b : BivLPoly) :
    ∀ (a : LPoly) (acc : BivLPoly),
      a.foldl (fun acc (k, c) ↦ mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₁Term k c b)) acc =
        a.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₁Term k c b)) acc
  | [], _ => rfl
  | (k, c) :: t, acc => by
    change t.foldl
        (fun acc (k, c) ↦ mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₁Term k c b))
        (mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₁Term k c b)) =
      t.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₁Term k c b))
        (BivLPoly.add acc (BivLPoly.mul₁Term k c b))
    rw [mergeAddGenFast_eq BivKey.cmp]
    exact bivMul1Fast_foldl b t _

private theorem bivMul1Fast_eq (a : LPoly) (b : BivLPoly) :
    bivMul1Fast a b = BivLPoly.mul₁ a b :=
  bivMul1Fast_foldl b a []

private def bivMul2Fast (a : LPoly) (b : BivLPoly) : BivLPoly :=
  a.foldl (fun acc (k, c) ↦ mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₂Term k c b)) []

private theorem bivMul2Fast_foldl (b : BivLPoly) :
    ∀ (a : LPoly) (acc : BivLPoly),
      a.foldl (fun acc (k, c) ↦ mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₂Term k c b)) acc =
        a.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₂Term k c b)) acc
  | [], _ => rfl
  | (k, c) :: t, acc => by
    change t.foldl
        (fun acc (k, c) ↦ mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₂Term k c b))
        (mergeAddGenFast BivKey.cmp acc (BivLPoly.mul₂Term k c b)) =
      t.foldl (fun acc (k, c) ↦ BivLPoly.add acc (BivLPoly.mul₂Term k c b))
        (BivLPoly.add acc (BivLPoly.mul₂Term k c b))
    rw [mergeAddGenFast_eq BivKey.cmp]
    exact bivMul2Fast_foldl b t _

private theorem bivMul2Fast_eq (a : LPoly) (b : BivLPoly) :
    bivMul2Fast a b = BivLPoly.mul₂ a b :=
  bivMul2Fast_foldl b a []

private def bmAddFast (a b : BivMod) : BivMod :=
  (mergeAddGenFast BivKey.cmp a.1 b.1, mergeAddGenFast BivKey.cmp a.2.1 b.2.1,
   mergeAddGenFast BivKey.cmp a.2.2.1 b.2.2.1, mergeAddGenFast BivKey.cmp a.2.2.2 b.2.2.2)

private theorem bmAddFast_eq (a b : BivMod) : bmAddFast a b = BivMod.add a b := by
  simp only [bmAddFast, mergeAddGenFast_eq BivKey.cmp]
  rfl

private def bmSubFast (a b : BivMod) : BivMod :=
  bmAddFast a (BivMod.neg b)

private theorem bmSubFast_eq (a b : BivMod) : bmSubFast a b = BivMod.sub a b :=
  bmAddFast_eq a (BivMod.neg b)

private def bmSmul1Fast (a : LPoly) (b : BivMod) : BivMod :=
  (bivMul1Fast a b.1, bivMul1Fast a b.2.1, bivMul1Fast a b.2.2.1, bivMul1Fast a b.2.2.2)

private theorem bmSmul1Fast_eq (a : LPoly) (b : BivMod) : bmSmul1Fast a b = BivMod.smul₁ a b := by
  simp only [bmSmul1Fast, bivMul1Fast_eq]
  rfl

private def bmSmul2Fast (a : LPoly) (b : BivMod) : BivMod :=
  (bivMul2Fast a b.1, bivMul2Fast a b.2.1, bivMul2Fast a b.2.2.1, bivMul2Fast a b.2.2.2)

private theorem bmSmul2Fast_eq (a : LPoly) (b : BivMod) : bmSmul2Fast a b = BivMod.smul₂ a b := by
  simp only [bmSmul2Fast, bivMul2Fast_eq]
  rfl

private def bmStep1Fast (n : ℕ) (b : BivMod) : BivMod :=
  let c : ℤ := 2 * (n : ℤ) + 1
  let zInvC := LPoly.term (-1) c
  let zInvNegC := LPoly.term (-1) (-c)
  let twoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let negTwoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₁ b.1) (bivMul1Fast zInvC b.1))
      (bivMul1Fast twoT b.2.2.1),
   mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₁ b.2.1) (bivMul1Fast zInvC b.2.1))
      (bivMul1Fast twoT b.2.2.2),
   mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₁ b.2.2.1) (bivMul1Fast zInvNegC b.2.2.1))
      (bivMul1Fast negTwoT b.1),
   mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₁ b.2.2.2) (bivMul1Fast zInvNegC b.2.2.2))
      (bivMul1Fast negTwoT b.2.1))

private theorem bmStep1Fast_eq (n : ℕ) (b : BivMod) : bmStep1Fast n b = BivMod.step₁ n b := by
  simp only [bmStep1Fast, bivMul1Fast_eq, mergeAddGenFast_eq BivKey.cmp]
  rfl

private def bmStep2Fast (n : ℕ) (b : BivMod) : BivMod :=
  let c : ℤ := 2 * (n : ℤ) + 1
  let zInvC := LPoly.term (-1) c
  let zInvNegC := LPoly.term (-1) (-c)
  let twoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let negTwoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₂ b.1) (bivMul2Fast zInvC b.1))
      (bivMul2Fast twoT b.2.1),
   mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₂ b.2.1) (bivMul2Fast zInvNegC b.2.1))
      (bivMul2Fast negTwoT b.1),
   mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₂ b.2.2.1) (bivMul2Fast zInvC b.2.2.1))
      (bivMul2Fast twoT b.2.2.2),
   mergeAddGenFast BivKey.cmp
      (mergeAddGenFast BivKey.cmp (BivLPoly.deriv₂ b.2.2.2) (bivMul2Fast zInvNegC b.2.2.2))
      (bivMul2Fast negTwoT b.2.2.1))

private theorem bmStep2Fast_eq (n : ℕ) (b : BivMod) : bmStep2Fast n b = BivMod.step₂ n b := by
  simp only [bmStep2Fast, bivMul2Fast_eq, mergeAddGenFast_eq BivKey.cmp]
  rfl

private def bmApplyOp1Fast (n : ℕ) : LOp → BivMod → BivMod
  | [], _ => BivMod.zero
  | a :: t, b => bmAddFast (bmSmul1Fast a b) (bmApplyOp1Fast n t (bmStep1Fast n b))

private theorem bmApplyOp1Fast_eq (n : ℕ) :
    ∀ (op : LOp) (b : BivMod), bmApplyOp1Fast n op b = BivMod.applyOp₁ n op b
  | [], _ => rfl
  | a :: t, b => by
    simp [bmApplyOp1Fast, BivMod.applyOp₁, bmAddFast_eq, bmSmul1Fast_eq, bmStep1Fast_eq,
      bmApplyOp1Fast_eq n t]

private def bmApplyOp2Fast (n : ℕ) : LOp → BivMod → BivMod
  | [], _ => BivMod.zero
  | a :: t, b => bmAddFast (bmSmul2Fast a b) (bmApplyOp2Fast n t (bmStep2Fast n b))

private theorem bmApplyOp2Fast_eq (n : ℕ) :
    ∀ (op : LOp) (b : BivMod), bmApplyOp2Fast n op b = BivMod.applyOp₂ n op b
  | [], _ => rfl
  | a :: t, b => by
    simp [bmApplyOp2Fast, BivMod.applyOp₂, bmAddFast_eq, bmSmul2Fast_eq, bmStep2Fast_eq,
      bmApplyOp2Fast_eq n t]

private def bmApplyOp1PowFast (n : ℕ) (op : LOp) : ℕ → BivMod → BivMod
  | 0, b => b
  | k + 1, b => bmApplyOp1Fast n op (bmApplyOp1PowFast n op k b)

private theorem bmApplyOp1PowFast_eq (n : ℕ) (op : LOp) :
    ∀ (k : ℕ) (b : BivMod), bmApplyOp1PowFast n op k b = BivMod.applyOp₁Pow n op k b
  | 0, _ => rfl
  | k + 1, b => by
    simp [bmApplyOp1PowFast, BivMod.applyOp₁Pow, bmApplyOp1Fast_eq, bmApplyOp1PowFast_eq n op k]

private def bmApplyOp2PowFast (n : ℕ) (op : LOp) : ℕ → BivMod → BivMod
  | 0, b => b
  | k + 1, b => bmApplyOp2Fast n op (bmApplyOp2PowFast n op k b)

private theorem bmApplyOp2PowFast_eq (n : ℕ) (op : LOp) :
    ∀ (k : ℕ) (b : BivMod), bmApplyOp2PowFast n op k b = BivMod.applyOp₂Pow n op k b
  | 0, _ => rfl
  | k + 1, b => by
    simp [bmApplyOp2PowFast, BivMod.applyOp₂Pow, bmApplyOp2Fast_eq, bmApplyOp2PowFast_eq n op k]

private def commPow4Fast (n ν₀ μ : ℕ) (useNext : Bool) : ℕ → BivMod
  | 0 => BivMod.zero
  | k + 1 =>
    let Aμ := slepian4Fast μ
    bmAddFast (bmApplyOp1Fast n Aμ (commPow4Fast n ν₀ μ useNext k))
      (bmApplyOp2PowFast n Aμ k (BivMod.slepianCommBase ν₀ μ useNext))

private theorem commPow4Fast_eq (n ν₀ μ : ℕ) (useNext : Bool) :
    ∀ k : ℕ, commPow4Fast n ν₀ μ useNext k = BivMod.commPow4 n ν₀ μ useNext k
  | 0 => rfl
  | k + 1 => by
    simp [commPow4Fast, BivMod.commPow4, bmAddFast_eq, bmApplyOp1Fast_eq, bmApplyOp2PowFast_eq,
      slepian4Fast_eq, commPow4Fast_eq n ν₀ μ useNext k]

private def slepianPolyCommFast (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (terms : List SlepianPolyTerm) : BivMod :=
  (terms.map fun (c, μ, j) ↦
    let Aμ := slepian4Fast μ
    let cLP := LPoly.ofSPoly 0 c
    let dLP := LPoly.ofSPoly 0 dDenom
    let sPart := BivMod.scale s (bmSmul1Fast dLP (commPow4Fast n ν₀ μ useNext j))
    let pPart := bmSubFast (bmApplyOp1PowFast n Aμ j P) (bmApplyOp2PowFast n Aμ j P)
    bmSmul1Fast cLP (bmAddFast sPart pPart)).foldl bmAddFast BivMod.zero

private theorem foldl_bmAddFast_eq :
    ∀ (l : List BivMod) (acc : BivMod), l.foldl bmAddFast acc = l.foldl BivMod.add acc
  | [], _ => rfl
  | a :: t, acc => by simp [bmAddFast_eq, foldl_bmAddFast_eq t]

private theorem slepianPolyCommTermFast_eq (n ν₀ : ℕ) (useNext : Bool) (s : ℤ)
    (dDenom : SPoly) (P : BivMod) (t : SlepianPolyTerm) :
    (let (c, μ, j) := t
     let Aμ := slepian4Fast μ
     let cLP := LPoly.ofSPoly 0 c
     let dLP := LPoly.ofSPoly 0 dDenom
     let sPart := BivMod.scale s (bmSmul1Fast dLP (commPow4Fast n ν₀ μ useNext j))
     let pPart := bmSubFast (bmApplyOp1PowFast n Aμ j P) (bmApplyOp2PowFast n Aμ j P)
     bmSmul1Fast cLP (bmAddFast sPart pPart)) =
      slepianPolyCommTerm n ν₀ useNext s dDenom P t := by
  rcases t with ⟨c, μ, j⟩
  dsimp only
  rw [bmSmul1Fast_eq, bmAddFast_eq, bmSubFast_eq, bmApplyOp1PowFast_eq,
    bmApplyOp2PowFast_eq, bmSmul1Fast_eq, commPow4Fast_eq, slepian4Fast_eq]
  rfl

private theorem slepianPolyCommFast_eq (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (terms : List SlepianPolyTerm) :
    slepianPolyCommFast n ν₀ useNext s dDenom P terms =
      slepianPolyComm n ν₀ useNext s dDenom P terms := by
  have hmap : (terms.map fun (c, μ, j) ↦
        let Aμ := slepian4Fast μ
        let cLP := LPoly.ofSPoly 0 c
        let dLP := LPoly.ofSPoly 0 dDenom
        let sPart := BivMod.scale s (bmSmul1Fast dLP (commPow4Fast n ν₀ μ useNext j))
        let pPart := bmSubFast (bmApplyOp1PowFast n Aμ j P) (bmApplyOp2PowFast n Aμ j P)
        bmSmul1Fast cLP (bmAddFast sPart pPart)) =
      terms.map (slepianPolyCommTerm n ν₀ useNext s dDenom P) :=
    List.map_congr_left fun t _ ↦ slepianPolyCommTermFast_eq n ν₀ useNext s dDenom P t
  change (terms.map _).foldl bmAddFast BivMod.zero =
    (terms.map (slepianPolyCommTerm n ν₀ useNext s dDenom P)).foldl BivMod.add BivMod.zero
  rw [foldl_bmAddFast_eq, hmap]

/-- Exact symbolic agreement between the order-10 divergence-form differential operator and
the polynomial-in-`(𝔸₀, 𝔸₂, 𝔸₄)` operator. -/
theorem ex3_divOpScaled_eq_nice :
    LOp.divOpScaled ex3DivLPolys = slepianPolyToLOp ex3NiceTerms := by
  rw [← divOpScaledFast_eq, ← slepianPolyToLOpFast_eq]
  rfl

/-- Exact vanishing of the bivariate split-kernel algebraic commutator in `BivMod`. -/
theorem ex3_slepianPolyComm_eq_zero :
    slepianPolyComm 2 2 false 1 dDenom₃ ex3PertBiv ex3NiceTerms = BivMod.zero := by
  rw [← slepianPolyCommFast_eq]
  rfl

/-! ### 4. Main Commutation Theorems and Intended-Domain Non-Vacuity -/

/-- Pointwise agreement of `ex3DivOp` and `ex3NiceDiffOp` for smooth functions away from `0`. -/
theorem ex3DivOp_eq_ex3NiceDiffOp (G T t₂ t₃ : ℂ) {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0)
    (hu : ContDiffAt ℝ ∞ u z) :
    ex3DivOp G T t₂ t₃ u z = ex3NiceDiffOp G T t₂ t₃ u z := by
  have ha : ∀ k ≤ 5, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G T t₂ t₃ (t : ℂ) (ex3DivLPolys.getD k LPoly.zero) =
        (9 : ℂ) * (4 : ℂ) ^ (5 - k) * ex3DivCoeffs G T t₂ t₃ k t := by
    intro k _ t _
    have hnz : (9 : ℂ) * (4 : ℂ) ^ (5 - k) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    rw [ex3DivCoeffs_apply, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  have hdiv := divOpEval_eq_slepianPolyDiffOp G T t₂ t₃ 5 ex3DivLPolys ex3DivLPolys_length 9
    ex3NiceTerms ex3_divOpScaled_eq_nice (ex3DivCoeffs G T t₂ t₃) ha hz hu
  rw [slepianPolyDiffOp_ex3NiceTerms] at hdiv
  have h9216 : (9 : ℂ) * (4 : ℂ) ^ 5 = 9216 := by norm_num
  rw [h9216] at hdiv
  exact mul_left_cancel₀ (by norm_num : (9216 : ℂ) ≠ 0) hdiv

/-- Main commutation theorem for Example 3 (`ex3DivOp`): pointwise symmetry of `K₃` on
`{0}ᶜ × {0}ᶜ`, agreement with `ex3NiceDiffOp`, and `L²([-G, G], dz)` commutation on the dense
subspace `smoothVanishingNearZeroLpSet G`. -/
theorem ex3_commutes {G T t₂ t₃ : ℝ} (hG : 0 < G) (hT : 0 < T)
    (hθ₃ : ∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0)
    (hθ₄ : ∀ x ∈ Set.Icc 0 T, theta₄ t₂ t₃ x ≠ 0) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (fun t ↦ K₃ t₂ t₃ T t z₂) z₁ =
        ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (fun t ↦ K₃ t₂ t₃ T z₁ t) z₂) ∧
    (∀ (u : ℝ → ℂ) (z : ℝ), z ≠ 0 → ContDiffAt ℝ ∞ u z →
      ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u z =
        ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u z) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (integralOpFun (K₃ t₂ t₃ T) G u) z₁ =
          integralOpFun (K₃ t₂ t₃ T) G
            (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) z₁) ∧
      (∃ (hPu : MemLp (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) 2 (intervalMeasure G))
         (hPTu : MemLp (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
            (integralOpFun (K₃ t₂ t₃ T) G u)) 2 (intervalMeasure G))
         (hK : Continuous (Function.uncurry (K₃ t₂ t₃ T))),
         hPTu.toLp (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
            (integralOpFun (K₃ t₂ t₃ T) G u)) =
           integralOpOnIcc (K₃ t₂ t₃ T) hK G
             (hPu.toLp (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u)))) := by
  have hK := K₃_continuous_and_smooth hT.le hθ₃ hθ₄
  have hd : SPoly.eval (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) dDenom₃ ≠ 0 := by
    rw [eval_dDenom₃]
    exact Complex.ofReal_ne_zero.mpr (D₃_ne_zero hT.ne' (hθ₄ T ⟨hT.le, le_rfl⟩))
  have ha_eq : ∀ k ≤ 5, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (t : ℂ) (ex3DivLPolys.getD k LPoly.zero) =
        ((9 : ℤ) : ℂ) * (4 : ℂ) ^ (5 - k) *
          ex3DivCoeffs (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) k t := by
    intro k _ t _
    have hnz : ((9 : ℤ) : ℂ) * (4 : ℂ) ^ (5 - k) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
    rw [ex3DivCoeffs_apply]
    push_cast at hnz ⊢
    rw [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
  have hspec := slepianPolyComm_spec hG hT.le (t₂ : ℂ) (t₃ : ℂ) 2 2 false rfl 1 dDenom₃ hd
    ex3PertBiv ex3NiceTerms ex3_slepianPolyComm_eq_zero hK.1 hK.2
    (fun z₁ z₂ hz₁ hz₂ hdiff ↦ K₃_eq_splitKernel (G : ℂ) hT
      (fun x hx ↦ hθ₃ x (Set.Ioc_subset_Icc_self hx))
      (fun x hx ↦ hθ₄ x (Set.Ioc_subset_Icc_self hx)) hz₁ hz₂ hdiff)
    5 ex3DivLPolys ex3DivLPolys_length 9 (by norm_num) ex3_divOpScaled_eq_nice
    (ex3DivCoeffs (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ))
    (ex3DivCoeffs_contDiffOn (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)) ha_eq
  refine ⟨hspec.1, fun u z hz hu ↦ ex3DivOp_eq_ex3NiceDiffOp _ _ _ _ hz hu, ?_⟩
  intro u hu hu_van
  rcases hspec.2.2 u hu hu_van with ⟨hpt, hPu, hPTu, hLp⟩
  exact ⟨hpt, hPu, hPTu, hK.1, hLp⟩

private theorem contDiffOn_integralOpFun_of_vanishesNearZero {G : ℝ} {K : ℝ → ℝ → ℂ}
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    ContDiffOn ℝ ∞ (integralOpFun K G u) {0}ᶜ := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ K x y * u y)
      (({0}ᶜ : Set ℝ) ×ˢ [[-G, G]]) := by
    rw [vanishesNearZero_def] at hu_van
    rcases hu_van with ⟨δ, hδ, hu_zero⟩
    intro p hp
    by_cases hp2 : p.2 ∈ Set.Ioo (-δ) δ
    · have hopen : IsOpen (({0}ᶜ : Set ℝ) ×ˢ Set.Ioo (-δ) δ) := isOpen_ne.prod isOpen_Ioo
      have hev : (Function.uncurry fun x y ↦ K x y * u y) =ᶠ[𝓝 p] 0 := by
        filter_upwards [hopen.mem_nhds ⟨hp.1, hp2⟩] with q hq
        dsimp only [Function.uncurry, Pi.zero_apply]
        rw [hu_zero q.2 hq.2, mul_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hp2_ne : p.2 ≠ 0 := fun h0 ↦ hp2 (h0 ▸ ⟨neg_lt_zero.mpr hδ, hδ⟩)
      have hopen : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
      have hcd1 : ContDiffAt ℝ ∞ (Function.uncurry K) p :=
        hK_cd.contDiffAt (hopen.mem_nhds ⟨hp.1, hp2_ne⟩)
      have hcd2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ u q.2) p := hu.contDiffAt.comp p contDiffAt_snd
      exact (hcd1.mul hcd2).contDiffWithinAt
  have heq : integralOpFun K G u = fun z ↦ ∫ t in (-G)..G, K z t * u t :=
    funext (integralOpFun_def K G u)
  rw [heq]
  exact contDiffOn_intervalIntegral_of_contDiffOn isOpen_ne hF

/-- Pointwise symmetry and `L²([-G, G], dz)` commutation stated directly in terms of the
polynomial-in-`(𝔸₀, 𝔸₂, 𝔸₄)` operator `ex3NiceDiffOp`. -/
theorem ex3_niceDiffOp_commutes {G T t₂ t₃ : ℝ} (hG : 0 < G) (hT : 0 < T)
    (hθ₃ : ∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0)
    (hθ₄ : ∀ x ∈ Set.Icc 0 T, theta₄ t₂ t₃ x ≠ 0) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (fun t ↦ K₃ t₂ t₃ T t z₂) z₁ =
        ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (fun t ↦ K₃ t₂ t₃ T z₁ t) z₂) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (integralOpFun (K₃ t₂ t₃ T) G u) z₁ =
          integralOpFun (K₃ t₂ t₃ T) G
            (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) z₁) ∧
      (∃ (hPu : MemLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) 2 (intervalMeasure G))
         (hPTu : MemLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
            (integralOpFun (K₃ t₂ t₃ T) G u)) 2 (intervalMeasure G))
         (hK : Continuous (Function.uncurry (K₃ t₂ t₃ T))),
         hPTu.toLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
            (integralOpFun (K₃ t₂ t₃ T) G u)) =
           integralOpOnIcc (K₃ t₂ t₃ T) hK G
             (hPu.toLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u)))) := by
  have hK := K₃_continuous_and_smooth hT.le hθ₃ hθ₄
  have hmain := ex3_commutes hG hT hθ₃ hθ₄
  have hS_open : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
  refine ⟨fun z₁ z₂ hz₁ hz₂ ↦ ?_, fun u hu hu_van ↦ ?_⟩
  · have hz_mem : (z₁, z₂) ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) := ⟨hz₁, hz₂⟩
    have hcd1 : ContDiffAt ℝ ∞ (fun t ↦ K₃ t₂ t₃ T t z₂) z₁ :=
      (hK.2.contDiffAt (hS_open.mem_nhds hz_mem)).comp z₁ (contDiffAt_id.prodMk contDiffAt_const)
    have hcd2 : ContDiffAt ℝ ∞ (fun t ↦ K₃ t₂ t₃ T z₁ t) z₂ :=
      (hK.2.contDiffAt (hS_open.mem_nhds hz_mem)).comp z₂ (contDiffAt_const.prodMk contDiffAt_id)
    rw [← hmain.2.1 _ z₁ hz₁ hcd1, ← hmain.2.1 _ z₂ hz₂ hcd2]
    exact hmain.1 z₁ z₂ hz₁ hz₂
  · rcases hmain.2.2 u hu hu_van with ⟨hpt, hPu, hPTu, hK_cont, hLp⟩
    have hTu_cd : ContDiffOn ℝ ∞ (integralOpFun (K₃ t₂ t₃ T) G u) {0}ᶜ :=
      contDiffOn_integralOpFun_of_vanishesNearZero hK.2 hu hu_van
    have hae_ne : ∀ᵐ z ∂intervalMeasure G, z ≠ 0 := by
      rw [ae_iff]
      exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp [measure_singleton]))
    have heq_u : ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u =ᵐ[intervalMeasure G]
        ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u := by
      filter_upwards [hae_ne] with z hz
      exact hmain.2.1 u z hz hu.contDiffAt
    have heq_Tu : ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (integralOpFun (K₃ t₂ t₃ T) G u)
        =ᵐ[intervalMeasure G]
        ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) (integralOpFun (K₃ t₂ t₃ T) G u) := by
      filter_upwards [hae_ne] with z hz
      exact hmain.2.1 _ z hz (hTu_cd.contDiffAt (isOpen_ne.mem_nhds hz))
    have hPu_nice : MemLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) 2
        (intervalMeasure G) :=
      hPu.ae_eq heq_u
    have hPTu_nice : MemLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
        (integralOpFun (K₃ t₂ t₃ T) G u)) 2 (intervalMeasure G) :=
      hPTu.ae_eq heq_Tu
    refine ⟨fun z₁ hz₁ ↦ ?_, hPu_nice, hPTu_nice, hK_cont, ?_⟩
    · have hcd_Tu : ContDiffAt ℝ ∞ (integralOpFun (K₃ t₂ t₃ T) G u) z₁ :=
        hTu_cd.contDiffAt (isOpen_ne.mem_nhds hz₁)
      rw [← hmain.2.1 _ z₁ hz₁ hcd_Tu, hpt z₁ hz₁]
      simp only [integralOpFun_apply]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_vol : ∀ᵐ z₂ : ℝ ∂volume, z₂ ≠ 0 :=
        ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hae_vol] with z₂ hz₂ _
      rw [hmain.2.1 u z₂ hz₂ hu.contDiffAt]
    · have h1 : hPTu_nice.toLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
          (integralOpFun (K₃ t₂ t₃ T) G u)) =
          hPTu.toLp (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ)
            (integralOpFun (K₃ t₂ t₃ T) G u)) := by
        refine Lp.ext ?_
        filter_upwards [hPTu_nice.coeFn_toLp, hPTu.coeFn_toLp, heq_Tu] with z h1 h2 h3
        rw [h1, h2, h3]
      have h2 : hPu_nice.toLp (ex3NiceDiffOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) =
          hPu.toLp (ex3DivOp (G : ℂ) (T : ℂ) (t₂ : ℂ) (t₃ : ℂ) u) := by
        refine Lp.ext ?_
        filter_upwards [hPu_nice.coeFn_toLp, hPu.coeFn_toLp, heq_u] with z h1 h2 h3
        rw [h1, h2, h3]
      rw [h1, h2, hLp]

/-- Non-vacuity witness showing the hypotheses of `ex3_commutes` and `ex3_niceDiffOp_commutes`
are jointly satisfied on a non-degenerate parameter point `(G, T, t₂, t₃) = (1, 1/2, 1, 1)`. -/
theorem ex3_hypotheses_inhabited :
    ∃ G T t₂ t₃ : ℝ,
      0 < G ∧ 0 < T ∧ t₂ ≠ 0 ∧ t₃ ≠ 0 ∧
      (∀ x ∈ Set.Icc 0 T, redTheta₃ t₂ x ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 T, theta₄ t₂ t₃ x ≠ 0) ∧
      D₃ T t₂ t₃ ≠ 0 := by
  refine ⟨1, 1 / 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    simp only [redTheta₃_apply]
    have hx4 : 0 ≤ x ^ 4 := by positivity
    linarith
  · intro x hx
    simp only [theta₄_apply]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 / 2 := hx.2
    have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have hx4 : x ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx1 4
    have hx8 : x ^ 8 ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_left₀ hx0 hx1 8
    norm_num at hx2 hx4 hx8
    linarith
  · simp only [D₃_apply]; norm_num

end Papers.arxiv_2107_00688
