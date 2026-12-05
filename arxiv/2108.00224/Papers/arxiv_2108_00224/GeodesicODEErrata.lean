module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2108_00224.GeodesicODEs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Genuine-Geodesic Errata Counterexamples for Theorems 5, 7, and 9

This module constructs genuine unit-speed timelike geodesic counterexamples on `Υ¹`, `Υ²`, and `Υ³`
satisfying all standing smoothness, unit-speed profile, and Clairaut angle-parametrization
assumptions of `main.tex`:

- `upsilon1_thm5_geodesic_erratum` (`main.tex`, lines 670--720, Theorem 5): refutes the omitted
  `±` sign in `dt/dx` and both the squared magnitude and sign of `dt/dα` (even after substituting
  `f₄` for the typo `f₂`).
- `upsilon2_thm7_geodesic_erratum` (`main.tex`, lines 907--944, Theorem 7): refutes the omitted
  `±` sign in both `dt/dy` and `dt/dz` on a past-directed unit-speed timelike geodesic.
- `upsilon3_thm9_geodesic_erratum` (`main.tex`, lines 1122--1166, Theorem 9): proves without any
  real-square-root totalization that `L + sin² φ₃ < 0` admits no real square root, and that under
  the principal complex square root `^ ((1 : ℂ) / 2)`, both printed formulas
  `i f₂ (L + sin² φ₃)^(1/2) / (sin φ₃ cosh θ₃)` and
  `i f₄ (sin² φ₃ + L)^(1/2) / (sinh θ₃ sin φ₃)` evaluate to the negatives of the true positive
  slopes `dt/dβ > 0` and `dt/dθ > 0`.

## Main declarations

- `Papers.arxiv_2108_00224.upsilon1_thm5_geodesic_erratum`
- `Papers.arxiv_2108_00224.upsilon2_thm7_geodesic_erratum`
- `Papers.arxiv_2108_00224.upsilon3_thm9_geodesic_erratum`
-/

public section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Papers.arxiv_2108_00224

/-! ### 1. Complex Principal Square Root and Constant-Interval Derivative Helpers -/

private lemma deriv_eq_zero_of_const_on_Ioo {f : ℝ → ℝ} {a b s c : ℝ}
    (hs : s ∈ Ioo a b) (hconst : ∀ r ∈ Ioo a b, f r = c) : deriv f s = 0 := by
  have hev : f =ᶠ[𝓝 s] fun _ ↦ c := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hconst
  exact hev.deriv_eq.trans (deriv_const s c)

private lemma ofReal_neg_cpow_half {r : ℝ} (hr : 0 < r) :
    ((-r : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) * Complex.I := by
  have hne : ((-r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_lt_zero.mpr hr).ne
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log]
  have hnorm : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
  have harg : Complex.arg ((-r : ℝ) : ℂ) = Real.pi :=
    Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr)
  rw [hnorm, harg, add_mul, Complex.exp_add]
  have h1 : Complex.exp ((Real.log r : ℂ) * ((1 : ℂ) / 2)) = (Real.sqrt r : ℂ) := by
    rw [show (Real.log r : ℂ) * ((1 : ℂ) / 2) = ((Real.log r / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
    congr 2; ring
  have h2 : Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2)) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [h1, h2]

/-! ### 2. Genuine-Geodesic Erratum Witness on `Υ¹` -/

section Upsilon1ODEErratum

private def ode1U : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩

private noncomputable def ode1Curve (s : ℝ) : ode1U :=
  ⟨![-(1 / 2) * Real.log (3 - 2 * s), s, if 0 < 3 - 2 * s then Real.sqrt (3 - 2 * s) else 1],
    by
      change 0 < _
      split_ifs with h
      · exact Real.sqrt_pos.mpr h
      · norm_num⟩

private lemma ode1Curve_eq_on {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (ode1Curve s).1 = ![-(1 / 2) * Real.log (3 - 2 * s), s, Real.sqrt (3 - 2 * s)] := by
  have hpos : 0 < 3 - 2 * s := by linarith [hs.2]
  simp [ode1Curve, hpos]

private lemma ode1Curve_contDiffOn : ContDiffOn ℝ 2 (fun s ↦ (ode1Curve s).1) (Ioo 0 1) := by
  have hcongr : EqOn (fun s ↦ (ode1Curve s).1)
      (fun s ↦ ![-(1 / 2) * Real.log (3 - 2 * s), s, Real.sqrt (3 - 2 * s)]) (Ioo 0 1) :=
    fun s hs ↦ ode1Curve_eq_on hs
  refine ContDiffOn.congr (f := fun s ↦
      ![-(1 / 2) * Real.log (3 - 2 * s), s, Real.sqrt (3 - 2 * s)]) ?_ hcongr
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hlin : ContDiffOn ℝ 2 (fun s : ℝ ↦ 3 - 2 * s) (Ioo 0 1) :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, 3 - 2 * s ≠ 0 := fun s hs ↦ by linarith [hs.2]
  fin_cases i
  · exact contDiffOn_const.mul (hlin.log hne)
  · exact contDiffOn_id
  · exact hlin.sqrt hne

private lemma ode1Curve_derivs {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ (ode1Curve r).1 0) s = 1 / (3 - 2 * s) ∧
    deriv (fun r ↦ (ode1Curve r).1 1) s = 1 ∧
    deriv (fun r ↦ (ode1Curve r).1 2) s = -(1 / Real.sqrt (3 - 2 * s)) := by
  have hpos : 0 < 3 - 2 * s := by linarith [hs.2]
  have hlin : HasDerivAt (fun r : ℝ ↦ 3 - 2 * r) (-2) s := by
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
    simpa using h2.const_sub (3 : ℝ)
  have hx : deriv (fun r ↦ (ode1Curve r).1 0) s = 1 / (3 - 2 * s) := by
    have hlog := (hlin.log hpos.ne').const_mul (-(1 / 2 : ℝ))
    have hval : -(1 / 2 : ℝ) * (-2 / (3 - 2 * s)) = 1 / (3 - 2 * s) := by
      field_simp [hpos.ne']
    exact hlog.deriv.trans hval
  have hα : deriv (fun r ↦ (ode1Curve r).1 1) s = 1 :=
    (hasDerivAt_id s).deriv
  have ht : deriv (fun r ↦ (ode1Curve r).1 2) s = -(1 / Real.sqrt (3 - 2 * s)) := by
    have hev : (fun r ↦ (ode1Curve r).1 2) =ᶠ[𝓝 s] fun r ↦ Real.sqrt (3 - 2 * r) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
        dsimp only; rw [ode1Curve_eq_on hr]; rfl
    have hsq := hlin.sqrt hpos.ne'
    have hval : (-2 : ℝ) / (2 * Real.sqrt (3 - 2 * s)) = -(1 / Real.sqrt (3 - 2 * s)) := by
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
    exact hev.deriv_eq.trans (hsq.deriv.trans hval)
  exact ⟨hx, hα, ht⟩

/-- **Genuine-geodesic counterexample for the printed `Υ¹` geodesic ODEs**: on `U = {p | 0 < p 2}`
with unit-speed timelike profile `f₁(t) = t`, `f₄(t) = 1` (`f₄'² - f₁'² = -1`), the curve
`γ(s) = (-(1/2) log(3 - 2s), s, √(3 - 2s))` on `(0, 1)` is a unit-speed timelike geodesic (`L = -1`)
satisfying `ẋ = cos φ₁ / f₁` and `α̇ = cosh θ₁ sin φ₁ / f₄` throughout `(0, 1)`, yet at `s = 1/2`
the true negative slope `dt/dx = -√2` disagrees with the unsigned positive square root
`f₁ √(1 - cosh² θ₁ tan² φ₁ - L sec² φ₁) = +√2`, and the printed `dt/dα` formula fails in both
squared magnitude and sign even after substituting `f₄` for the typo `f₂`. -/
theorem upsilon1_thm5_geodesic_erratum :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₁ f₄ : ℝ → ℝ)
      (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
      (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
      (γ : ℝ → U) (φ₁ θ₁ : ℝ → ℝ) (t_of_x t_of_α : ℝ → ℝ),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₄ (p 2) ^ 2 - deriv f₁ (p 2) ^ 2 = -1) ∧
      (upsilon1Metric U f₁ f₄ hf₁ hf₄ hf₁_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 -
          f₄ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
          deriv (fun r ↦ (γ r).1 2) s ^ 2 = -1 ∧
        deriv (fun r ↦ (γ r).1 0) s = Real.cos (φ₁ s) / f₁ ((γ s).1 2) ∧
        deriv (fun r ↦ (γ r).1 1) s = Real.cosh (θ₁ s) * Real.sin (φ₁ s) / f₄ ((γ s).1 2)) ∧
      let s : ℝ := 1 / 2
      s ∈ Ioo (0 : ℝ) 1 ∧
      DifferentiableAt ℝ t_of_x ((γ s).1 0) ∧
      (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_x ((γ r).1 0)) ∧
      DifferentiableAt ℝ t_of_α ((γ s).1 1) ∧
      (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_α ((γ r).1 1)) ∧
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s ≠
        f₁ ((γ s).1 2) * Real.sqrt (1 - Real.cosh (θ₁ s) ^ 2 * Real.tan (φ₁ s) ^ 2 -
          (-1 : ℝ) * (Real.cos (φ₁ s))⁻¹ ^ 2) ∧
      deriv t_of_x ((γ s).1 0) ≠
        f₁ ((γ s).1 2) * Real.sqrt (1 - Real.cosh (θ₁ s) ^ 2 * Real.tan (φ₁ s) ^ 2 -
          (-1 : ℝ) * (Real.cos (φ₁ s))⁻¹ ^ 2) ∧
      (deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s) ^ 2 ≠
        f₄ ((γ s).1 2) ^ 2 * ((Real.cos (φ₁ s) / Real.sin (φ₁ s)) ^ 2 * Real.tanh (θ₁ s) ^ 2 -
          (-1 : ℝ) * (Real.cosh (φ₁ s))⁻¹ ^ 2 * (Real.sin (φ₁ s))⁻¹ ^ 2) ∧
      deriv t_of_α ((γ s).1 1) ≠
        f₄ ((γ s).1 2) * Real.sqrt ((Real.cos (φ₁ s) / Real.sin (φ₁ s)) ^ 2 *
          Real.tanh (θ₁ s) ^ 2 -
            (-1 : ℝ) * (Real.cosh (φ₁ s))⁻¹ ^ 2 * (Real.sin (φ₁ s))⁻¹ ^ 2) := by
  let φ₁ : ℝ → ℝ := fun s ↦ Real.arccos (1 / Real.sqrt (3 - 2 * s))
  let θ₁ : ℝ → ℝ := fun s ↦ Real.arsinh (1 / Real.sqrt (2 - 2 * s))
  let t_of_x : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let t_of_α : ℝ → ℝ := fun α ↦ Real.sqrt (3 - 2 * α)
  have hf₁_ne : ∀ p ∈ (ode1U : Set (Fin 3 → ℝ)), id (p 2) ≠ 0 := fun _ hp ↦ ne_of_gt hp
  have hf₄_ne : ∀ p ∈ (ode1U : Set (Fin 3 → ℝ)), (fun _ : ℝ ↦ (1 : ℝ)) (p 2) ≠ 0 :=
    fun _ _ ↦ one_ne_zero
  have hunit : ∀ p ∈ (ode1U : Set (Fin 3 → ℝ)),
      deriv (fun _ : ℝ ↦ (1 : ℝ)) (p 2) ^ 2 - deriv id (p 2) ^ 2 = -1 := fun p _ ↦ by
    rw [deriv_const, deriv_id']; ring
  have hL : ∀ s ∈ Ioo (0 : ℝ) 1,
      id ((ode1Curve s).1 2) ^ 2 * deriv (fun r ↦ (ode1Curve r).1 0) s ^ 2 -
        (fun _ : ℝ ↦ (1 : ℝ)) ((ode1Curve s).1 2) ^ 2 * deriv (fun r ↦ (ode1Curve r).1 1) s ^ 2 -
        deriv (fun r ↦ (ode1Curve r).1 2) s ^ 2 = -1 := fun s hs ↦ by
    obtain ⟨hx, hα, ht⟩ := ode1Curve_derivs hs
    have hpos : 0 < 3 - 2 * s := by linarith [hs.2]
    have ht_val : (ode1Curve s).1 2 = Real.sqrt (3 - 2 * s) := by rw [ode1Curve_eq_on hs]; rfl
    rw [ht_val, hx, hα, ht]; simp only [id_eq, one_pow, one_mul, neg_sq, div_pow,
      Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']; ring
  have hC₁ : ∀ s ∈ Ioo (0 : ℝ) 1,
      2 * id ((ode1Curve s).1 2) ^ 2 * deriv (fun r ↦ (ode1Curve r).1 0) s = 2 := fun s hs ↦ by
    have hpos : 0 < 3 - 2 * s := by linarith [hs.2]
    have ht_val : (ode1Curve s).1 2 = Real.sqrt (3 - 2 * s) := by rw [ode1Curve_eq_on hs]; rfl
    rw [ht_val, (ode1Curve_derivs hs).1]; simp only [id_eq]
    rw [Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
  have hC₂ : ∀ s ∈ Ioo (0 : ℝ) 1,
      -2 * (fun _ : ℝ ↦ (1 : ℝ)) ((ode1Curve s).1 2) ^ 2 *
        deriv (fun r ↦ (ode1Curve r).1 1) s = -2 := fun s hs ↦ by
    rw [(ode1Curve_derivs hs).2.1]; ring
  have hgeo : (upsilon1Metric ode1U id (fun _ ↦ 1) contDiffOn_id contDiffOn_const hf₁_ne
      hf₄_ne).IsPseudoGeodesicCurveOn ode1Curve (Ioo 0 1) := by
    refine upsilon1_clairaut_converse ode1U id (fun _ ↦ 1) contDiffOn_id contDiffOn_const hf₁_ne
      hf₄_ne ode1Curve_contDiffOn hL hC₁ hC₂ fun c d hc hcd hd ⟨t₀, hconst⟩ ↦ ?_
    have hm_cd : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have hm_01 : (c + d) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hd0 := deriv_eq_zero_of_const_on_Ioo hm_cd hconst
    rw [(ode1Curve_derivs hm_01).2.2] at hd0
    have hpos : 0 < Real.sqrt (3 - 2 * ((c + d) / 2)) :=
      Real.sqrt_pos.mpr (by linarith [hm_01.2])
    have hneg : -(1 / Real.sqrt (3 - 2 * ((c + d) / 2))) < 0 := by
      have : 0 < 1 / Real.sqrt (3 - 2 * ((c + d) / 2)) := by positivity
      linarith
    linarith
  have hparams : ∀ s ∈ Ioo (0 : ℝ) 1,
      deriv (fun r ↦ (ode1Curve r).1 0) s = Real.cos (φ₁ s) / id ((ode1Curve s).1 2) ∧
      deriv (fun r ↦ (ode1Curve r).1 1) s =
        Real.cosh (θ₁ s) * Real.sin (φ₁ s) / (fun _ : ℝ ↦ (1 : ℝ)) ((ode1Curve s).1 2) := by
    intro s hs
    have h3 : 1 < 3 - 2 * s := by linarith [hs.2]
    have h2 : 0 < 2 - 2 * s := by linarith [hs.2]
    have h3pos : 0 < 3 - 2 * s := by linarith
    have hs3 : 0 < Real.sqrt (3 - 2 * s) := Real.sqrt_pos.mpr h3pos
    have hs2 : 0 < Real.sqrt (2 - 2 * s) := Real.sqrt_pos.mpr h2
    have hinv_le : 1 / Real.sqrt (3 - 2 * s) ≤ 1 :=
      (div_le_one hs3).mpr (Real.one_le_sqrt.mpr h3.le)
    have hinv_ge : -1 ≤ 1 / Real.sqrt (3 - 2 * s) :=
      le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
    have hcos : Real.cos (φ₁ s) = 1 / Real.sqrt (3 - 2 * s) :=
      Real.cos_arccos hinv_ge hinv_le
    have hsin : Real.sin (φ₁ s) = Real.sqrt (2 - 2 * s) / Real.sqrt (3 - 2 * s) := by
      rw [Real.sin_arccos]
      have hsub : 1 - (1 / Real.sqrt (3 - 2 * s)) ^ 2 = (2 - 2 * s) / (3 - 2 * s) := by
        rw [div_pow, one_pow, Real.sq_sqrt h3pos.le]; field_simp [h3pos.ne']; ring
      rw [hsub, Real.sqrt_div h2.le]
    have hcosh : Real.cosh (θ₁ s) = Real.sqrt (3 - 2 * s) / Real.sqrt (2 - 2 * s) := by
      rw [Real.cosh_arsinh]
      have h1s : 1 - s ≠ 0 := by linarith [hs.2]
      have hadd : 1 + (1 / Real.sqrt (2 - 2 * s)) ^ 2 = (3 - 2 * s) / (2 - 2 * s) := by
        rw [div_pow, one_pow, Real.sq_sqrt h2.le]; field_simp [h2.ne', h1s]; ring
      rw [hadd, Real.sqrt_div h3pos.le]
    have ht_val : (ode1Curve s).1 2 = Real.sqrt (3 - 2 * s) := by rw [ode1Curve_eq_on hs]; rfl
    obtain ⟨hx, hα, _⟩ := ode1Curve_derivs hs
    refine ⟨?_, ?_⟩
    · rw [hx, hcos, ht_val]; simp only [id_eq]
      rw [div_div, ← sq, Real.sq_sqrt h3pos.le]
    · rw [hα, hcosh, hsin, div_one, div_mul_div_comm, mul_comm (Real.sqrt (3 - 2 * s)),
        div_self (mul_ne_zero hs2.ne' hs3.ne')]
  have hs0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htx_diff : DifferentiableAt ℝ t_of_x ((ode1Curve (1 / 2)).1 0) :=
    ((Real.hasDerivAt_exp _).comp _ (hasDerivAt_id' _).neg).differentiableAt
  have htx_rep : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), (ode1Curve r).1 2 = t_of_x ((ode1Curve r).1 0) := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs0) fun r hr ↦ ?_
    have hpos : 0 < 3 - 2 * r := by linarith [hr.2]
    rw [ode1Curve_eq_on hr]; dsimp only [t_of_x, Matrix.cons_val_zero, Matrix.cons_val]
    rw [show -(-(1 / 2) * Real.log (3 - 2 * r)) = Real.log (3 - 2 * r) * (1 / 2 : ℝ) by ring,
      ← Real.rpow_def_of_pos hpos, ← Real.sqrt_eq_rpow]
  have htα_diff : DifferentiableAt ℝ t_of_α ((ode1Curve (1 / 2)).1 1) := by
    have hpos : 3 - 2 * (ode1Curve (1 / 2)).1 1 ≠ 0 := by
      rw [ode1Curve_eq_on hs0]; norm_num
    have hlin : HasDerivAt (fun α : ℝ ↦ 3 - 2 * α) (-2) ((ode1Curve (1 / 2)).1 1) := by
      have h2 : HasDerivAt (fun α : ℝ ↦ 2 * α) 2 ((ode1Curve (1 / 2)).1 1) := by
        simpa using (hasDerivAt_id' _).const_mul (2 : ℝ)
      simpa using h2.const_sub (3 : ℝ)
    exact (hlin.sqrt hpos).differentiableAt
  have htα_rep : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), (ode1Curve r).1 2 = t_of_α ((ode1Curve r).1 1) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs0) fun r hr ↦ by
      rw [ode1Curve_eq_on hr]; rfl
  obtain ⟨hx0, hα0, ht0⟩ := ode1Curve_derivs hs0
  have h3_half : 3 - 2 * (1 / 2 : ℝ) = 2 := by norm_num
  have h2_half : 2 - 2 * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h3_half] at hx0 ht0
  have hf1_val : id ((ode1Curve (1 / 2)).1 2) = Real.sqrt 2 := by
    rw [ode1Curve_eq_on hs0]; change Real.sqrt (3 - 2 * (1 / 2)) = Real.sqrt 2; rw [h3_half]
  have hrat_x : deriv (fun r ↦ (ode1Curve r).1 2) (1 / 2) /
      deriv (fun r ↦ (ode1Curve r).1 0) (1 / 2) = -Real.sqrt 2 := by
    rw [ht0, hx0]; have hs2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2.ne']; nlinarith [hsq2]
  have hrat_α : deriv (fun r ↦ (ode1Curve r).1 2) (1 / 2) /
      deriv (fun r ↦ (ode1Curve r).1 1) (1 / 2) = -(1 / Real.sqrt 2) := by
    rw [ht0, hα0, div_one]
  have hrep_x : deriv t_of_x ((ode1Curve (1 / 2)).1 0) = -Real.sqrt 2 := by
    rw [geodesic_reparam_deriv_eq_ratio ode1Curve_contDiffOn hs0 (by rw [hx0]; norm_num)
      htx_diff htx_rep, hrat_x]
  have hrep_α : deriv t_of_α ((ode1Curve (1 / 2)).1 1) = -(1 / Real.sqrt 2) := by
    rw [geodesic_reparam_deriv_eq_ratio ode1Curve_contDiffOn hs0 (by rw [hα0]; norm_num)
      htα_diff htα_rep, hrat_α]
  have hcos_half : Real.cos (φ₁ (1 / 2)) = 1 / Real.sqrt 2 := by
    dsimp only [φ₁]; rw [h3_half]
    exact Real.cos_arccos (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
      ((div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.one_le_sqrt.mpr (by norm_num)))
  have hsin_half : Real.sin (φ₁ (1 / 2)) = 1 / Real.sqrt 2 := by
    dsimp only [φ₁]; rw [h3_half, Real.sin_arccos, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hcosh_half : Real.cosh (θ₁ (1 / 2)) = Real.sqrt 2 := by
    dsimp only [θ₁]; rw [h2_half, Real.sqrt_one, div_one, Real.cosh_arsinh]; norm_num
  have hsinh_half : Real.sinh (θ₁ (1 / 2)) = 1 := by
    dsimp only [θ₁]; rw [h2_half, Real.sqrt_one, div_one, Real.sinh_arsinh]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_x_nonneg : 0 ≤ id ((ode1Curve (1 / 2)).1 2) *
      Real.sqrt (1 - Real.cosh (θ₁ (1 / 2)) ^ 2 * Real.tan (φ₁ (1 / 2)) ^ 2 -
        (-1 : ℝ) * (Real.cos (φ₁ (1 / 2)))⁻¹ ^ 2) := by
    rw [hf1_val]; positivity
  have hdt_α_sq : (deriv (fun r ↦ (ode1Curve r).1 2) (1 / 2) /
      deriv (fun r ↦ (ode1Curve r).1 1) (1 / 2)) ^ 2 = 1 / 2 := by
    rw [hrat_α, neg_sq, div_pow, one_pow, hsq2]
  refine ⟨ode1U, id, fun _ ↦ 1, contDiffOn_id, contDiffOn_const, hf₁_ne, hf₄_ne, ode1Curve,
    φ₁, θ₁, t_of_x, t_of_α, hunit, hgeo, fun s hs ↦ ⟨hL s hs, (hparams s hs).1, (hparams s hs).2⟩,
    hs0, htx_diff, htx_rep, htα_diff, htα_rep, ?_, ?_, ?_, ?_⟩
  · rw [hrat_x]; linarith
  · rw [hrep_x]; linarith
  · rw [hdt_α_sq]
    have hcot : Real.cos (φ₁ (1 / 2)) / Real.sin (φ₁ (1 / 2)) = 1 := by
      rw [hcos_half, hsin_half, div_self (by positivity)]
    have htanh : Real.tanh (θ₁ (1 / 2)) = 1 / Real.sqrt 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, hsinh_half, hcosh_half]
    have hcsc : (Real.sin (φ₁ (1 / 2)))⁻¹ ^ 2 = 2 := by
      rw [hsin_half, one_div, inv_inv, hsq2]
    rw [hcot, htanh, hcsc]
    have hsech_pos : 0 < (Real.cosh (φ₁ (1 / 2)))⁻¹ ^ 2 := by
      have := Real.cosh_pos (φ₁ (1 / 2)); positivity
    have hval : (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 * (1 / Real.sqrt 2) ^ 2 -
        (-1 : ℝ) * (Real.cosh (φ₁ (1 / 2)))⁻¹ ^ 2 * 2) =
        1 / 2 + 2 * (Real.cosh (φ₁ (1 / 2)))⁻¹ ^ 2 := by
      rw [div_pow, one_pow, hsq2]; ring
    rw [hval]; linarith
  · rw [hrep_α]
    have hneg : -(1 / Real.sqrt 2) < 0 := by
      have : 0 < 1 / Real.sqrt 2 := by positivity
      linarith
    have hnonneg : 0 ≤ (1 : ℝ) * Real.sqrt ((Real.cos (φ₁ (1 / 2)) / Real.sin (φ₁ (1 / 2))) ^ 2 *
        Real.tanh (θ₁ (1 / 2)) ^ 2 -
        (-1 : ℝ) * (Real.cosh (φ₁ (1 / 2)))⁻¹ ^ 2 * (Real.sin (φ₁ (1 / 2)))⁻¹ ^ 2) := by
      positivity
    linarith

end Upsilon1ODEErratum

/-! ### 3. Genuine-Geodesic Erratum Witness on `Υ²` -/

section Upsilon2ODEErratum

private def ode2U : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩

private noncomputable def ode2u (s : ℝ) : ℝ := (5 / 4 : ℝ) * (3 - s)

private noncomputable def ode2Curve (s : ℝ) : ode2U :=
  ⟨![(1 / 2) * Real.log ((ode2u s + 1) / (ode2u s - 1)), (3 / 4) * s,
     if 0 < ode2u s ^ 2 - 1 then Real.sqrt (ode2u s ^ 2 - 1) else 1],
    by
      change 0 < _
      split_ifs with h
      · exact Real.sqrt_pos.mpr h
      · norm_num⟩

private lemma ode2u_gt_one {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) 2) : 1 < ode2u s := by
  dsimp only [ode2u]; linarith [hs.2]

private lemma ode2Curve_eq_on {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) 2) :
    (ode2Curve s).1 = ![(1 / 2) * Real.log ((ode2u s + 1) / (ode2u s - 1)), (3 / 4) * s,
      Real.sqrt (ode2u s ^ 2 - 1)] := by
  have hu : 1 < ode2u s := ode2u_gt_one hs
  have hpos : 0 < ode2u s ^ 2 - 1 := by nlinarith
  simp [ode2Curve, hpos]

private lemma ode2Curve_contDiffOn : ContDiffOn ℝ 2 (fun s ↦ (ode2Curve s).1) (Ioo 1 2) := by
  have hcongr : EqOn (fun s ↦ (ode2Curve s).1)
      (fun s ↦ ![(1 / 2) * Real.log ((ode2u s + 1) / (ode2u s - 1)), (3 / 4) * s,
        Real.sqrt (ode2u s ^ 2 - 1)]) (Ioo 1 2) := fun s hs ↦ ode2Curve_eq_on hs
  refine ContDiffOn.congr ?_ hcongr
  have hu_cd : ContDiffOn ℝ 2 ode2u (Ioo 1 2) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffOn
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · refine contDiffOn_const.mul (ContDiffOn.log ?_ fun s hs ↦ ?_)
    · exact (hu_cd.add contDiffOn_const).div (hu_cd.sub contDiffOn_const) fun s hs ↦
        sub_ne_zero.mpr (ode2u_gt_one hs).ne'
    · have hu := ode2u_gt_one hs
      exact (div_pos (by linarith) (by linarith)).ne'
  · exact (contDiff_const.mul contDiff_id).contDiffOn
  · exact ((hu_cd.pow 2).sub contDiffOn_const).sqrt fun s hs ↦ by
      have hu := ode2u_gt_one hs; nlinarith

private lemma ode2Curve_derivs {s : ℝ} (hs : s ∈ Ioo (1 : ℝ) 2) :
    deriv (fun r ↦ (ode2Curve r).1 0) s = (5 / 4 : ℝ) / (ode2u s ^ 2 - 1) ∧
    deriv (fun r ↦ (ode2Curve r).1 1) s = 3 / 4 ∧
    deriv (fun r ↦ (ode2Curve r).1 2) s =
      -((5 / 4 : ℝ) * ode2u s / Real.sqrt (ode2u s ^ 2 - 1)) := by
  have hu : 1 < ode2u s := ode2u_gt_one hs
  have hsub : 0 < ode2u s ^ 2 - 1 := by nlinarith
  have hdu : HasDerivAt ode2u (-(5 / 4 : ℝ)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 3 - r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub (3 : ℝ)
    rw [show (-(5 / 4 : ℝ)) = (5 / 4 : ℝ) * (-1) by ring]
    exact h1.const_mul (5 / 4 : ℝ)
  have hy : deriv (fun r ↦ (ode2Curve r).1 0) s = (5 / 4 : ℝ) / (ode2u s ^ 2 - 1) := by
    have hnum : HasDerivAt (fun r ↦ ode2u r + 1) (-(5 / 4 : ℝ)) s := hdu.add_const 1
    have hden : HasDerivAt (fun r ↦ ode2u r - 1) (-(5 / 4 : ℝ)) s := hdu.sub_const 1
    have hdiv := hnum.div hden (by linarith)
    have hlog := (hdiv.log (div_pos (by linarith) (by linarith)).ne').const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (((-(5 / 4 : ℝ)) * (ode2u s - 1) -
        (ode2u s + 1) * (-(5 / 4 : ℝ))) / (ode2u s - 1) ^ 2 /
        ((ode2u s + 1) / (ode2u s - 1))) = (5 / 4 : ℝ) / (ode2u s ^ 2 - 1) := by
      have hm : ode2u s - 1 ≠ 0 := by linarith
      have hp : ode2u s + 1 ≠ 0 := by linarith
      field_simp [hm, hp, hsub.ne']; ring
    exact hlog.deriv.trans hval
  have hz : deriv (fun r ↦ (ode2Curve r).1 1) s = 3 / 4 := by
    have h : HasDerivAt (fun r : ℝ ↦ (3 / 4 : ℝ) * r) (3 / 4) s := by
      simpa using (hasDerivAt_id' s).const_mul (3 / 4 : ℝ)
    exact h.deriv
  have ht : deriv (fun r ↦ (ode2Curve r).1 2) s =
      -((5 / 4 : ℝ) * ode2u s / Real.sqrt (ode2u s ^ 2 - 1)) := by
    have hev : (fun r ↦ (ode2Curve r).1 2) =ᶠ[𝓝 s] fun r ↦ Real.sqrt (ode2u r ^ 2 - 1) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
        dsimp only; rw [ode2Curve_eq_on hr]; rfl
    have hsq0 : HasDerivAt (fun r ↦ ode2u r ^ 2 - 1)
        (2 * ode2u s ^ (2 - 1) * (-(5 / 4 : ℝ))) s :=
      (hdu.pow 2).sub_const 1
    have hsq := hsq0.sqrt hsub.ne'
    have hval : (2 * ode2u s ^ (2 - 1) * (-(5 / 4 : ℝ))) /
        (2 * Real.sqrt (ode2u s ^ 2 - 1)) =
        -((5 / 4 : ℝ) * ode2u s / Real.sqrt (ode2u s ^ 2 - 1)) := by
      rw [pow_one]; field_simp [(Real.sqrt_pos.mpr hsub).ne']
    exact hev.deriv_eq.trans (hsq.deriv.trans hval)
  exact ⟨hy, hz, ht⟩

/-- **Genuine-geodesic counterexample for the omitted `±` sign in the `Υ²` geodesic ODEs**: on
`U = {p | 0 < p 2}` with unit-speed profile `f₁(t) = t`, `f₂(t) = 1` (`f₁'² + f₂'² = 1`), the
past-directed unit-speed timelike geodesic `γ` (`L = -1`, `σ = -1`) satisfies both
`IsUpsilon2TimelikeAngles` and `ẏ = cos θ₂ sinh φ₂ / f₁`, `ż = sin θ₂ sinh φ₂ / f₂` throughout
`(1, 2)`, yet at `s = 7/5` both true slopes `dt/dy < 0` and `dt/dz < 0` (as coordinate ratios and
as local reparametrization derivatives `deriv t_of_y`, `deriv t_of_z`) strictly disagree with the
unsigned positive-square-root expressions `f₁ √(sinh² φ₂ - L) / (cos θ₂ sinh φ₂) > 0` and
`f₂ √(sinh² φ₂ - L) / (sin θ₂ sinh φ₂) > 0`. -/
theorem upsilon2_thm7_geodesic_erratum :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₁ f₂ : ℝ → ℝ)
      (hf₁ : ContDiffOn ℝ ∞ f₁ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₁_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₁ (p 2) ≠ 0)
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
      (γ : ℝ → U) (φ₂ θ₂ : ℝ → ℝ) (t_of_y t_of_z : ℝ → ℝ),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), deriv f₁ (p 2) ^ 2 + deriv f₂ (p 2) ^ 2 = 1) ∧
      (upsilon2Metric U f₁ f₂ hf₁ hf₂ hf₁_ne hf₂_ne).IsPseudoGeodesicCurveOn γ (Ioo 1 2) ∧
      IsUpsilon2TimelikeAngles f₁ f₂ (fun r ↦ (γ r).1) 1 (-1) φ₂ θ₂ (Ioo 1 2) ∧
      (∀ s ∈ Ioo (1 : ℝ) 2,
        f₁ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 0) s ^ 2 +
          f₂ ((γ s).1 2) ^ 2 * deriv (fun r ↦ (γ r).1 1) s ^ 2 -
          deriv (fun r ↦ (γ r).1 2) s ^ 2 = -1 ∧
        deriv (fun r ↦ (γ r).1 0) s = Real.cos (θ₂ s) * Real.sinh (φ₂ s) / f₁ ((γ s).1 2) ∧
        deriv (fun r ↦ (γ r).1 1) s = Real.sin (θ₂ s) * Real.sinh (φ₂ s) / f₂ ((γ s).1 2)) ∧
      let s : ℝ := 7 / 5
      s ∈ Ioo (1 : ℝ) 2 ∧
      DifferentiableAt ℝ t_of_y ((γ s).1 0) ∧
      (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_y ((γ r).1 0)) ∧
      DifferentiableAt ℝ t_of_z ((γ s).1 1) ∧
      (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_z ((γ r).1 1)) ∧
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s ≠
        f₁ ((γ s).1 2) * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - (-1 : ℝ)) /
          (Real.cos (θ₂ s) * Real.sinh (φ₂ s)) ∧
      deriv t_of_y ((γ s).1 0) ≠
        f₁ ((γ s).1 2) * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - (-1 : ℝ)) /
          (Real.cos (θ₂ s) * Real.sinh (φ₂ s)) ∧
      deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s ≠
        f₂ ((γ s).1 2) * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - (-1 : ℝ)) /
          (Real.sin (θ₂ s) * Real.sinh (φ₂ s)) ∧
      deriv t_of_z ((γ s).1 1) ≠
        f₂ ((γ s).1 2) * Real.sqrt (Real.sinh (φ₂ s) ^ 2 - (-1 : ℝ)) /
          (Real.sin (θ₂ s) * Real.sinh (φ₂ s)) := by
  have hf₁_ne : ∀ p ∈ (ode2U : Set (Fin 3 → ℝ)), id (p 2) ≠ 0 := fun _ hp ↦ ne_of_gt hp
  have hf₂_ne : ∀ p ∈ (ode2U : Set (Fin 3 → ℝ)), (fun _ : ℝ ↦ (1 : ℝ)) (p 2) ≠ 0 :=
    fun _ _ ↦ one_ne_zero
  have hunit : ∀ p ∈ (ode2U : Set (Fin 3 → ℝ)),
      deriv id (p 2) ^ 2 + deriv (fun _ : ℝ ↦ (1 : ℝ)) (p 2) ^ 2 = 1 := fun p _ ↦ by
    rw [deriv_id', deriv_const]; ring
  have hL : ∀ s ∈ Ioo (1 : ℝ) 2,
      id ((ode2Curve s).1 2) ^ 2 * deriv (fun r ↦ (ode2Curve r).1 0) s ^ 2 +
        (fun _ : ℝ ↦ (1 : ℝ)) ((ode2Curve s).1 2) ^ 2 * deriv (fun r ↦ (ode2Curve r).1 1) s ^ 2 -
        deriv (fun r ↦ (ode2Curve r).1 2) s ^ 2 = -1 := fun s hs ↦ by
    have hu := ode2u_gt_one hs
    have hsub : 0 < ode2u s ^ 2 - 1 := by nlinarith
    obtain ⟨hy, hz, ht⟩ := ode2Curve_derivs hs
    have ht_val : (ode2Curve s).1 2 = Real.sqrt (ode2u s ^ 2 - 1) := by
      rw [ode2Curve_eq_on hs]; rfl
    rw [ht_val, hy, hz, ht]; simp only [id_eq, one_pow, one_mul, neg_sq, div_pow, mul_pow,
      Real.sq_sqrt hsub.le]
    field_simp [hsub.ne']; ring
  have hC₁ : ∀ s ∈ Ioo (1 : ℝ) 2,
      2 * id ((ode2Curve s).1 2) ^ 2 * deriv (fun r ↦ (ode2Curve r).1 0) s = 5 / 2 := fun s hs ↦ by
    have hu := ode2u_gt_one hs
    have hsub : 0 < ode2u s ^ 2 - 1 := by nlinarith
    have ht_val : (ode2Curve s).1 2 = Real.sqrt (ode2u s ^ 2 - 1) := by
      rw [ode2Curve_eq_on hs]; rfl
    rw [ht_val, (ode2Curve_derivs hs).1]; simp only [id_eq]
    rw [Real.sq_sqrt hsub.le]; field_simp [hsub.ne']; ring
  have hC₂ : ∀ s ∈ Ioo (1 : ℝ) 2,
      2 * (fun _ : ℝ ↦ (1 : ℝ)) ((ode2Curve s).1 2) ^ 2 *
        deriv (fun r ↦ (ode2Curve r).1 1) s = 3 / 2 := fun s hs ↦ by
    rw [(ode2Curve_derivs hs).2.1]; ring
  have hgeo : (upsilon2Metric ode2U id (fun _ ↦ 1) contDiffOn_id contDiffOn_const hf₁_ne
      hf₂_ne).IsPseudoGeodesicCurveOn ode2Curve (Ioo 1 2) := by
    refine upsilon2_clairaut_converse ode2U id (fun _ ↦ 1) contDiffOn_id contDiffOn_const hf₁_ne
      hf₂_ne ode2Curve_contDiffOn hL hC₁ hC₂ fun c d hc hcd hd ⟨t₀, hconst⟩ ↦ ?_
    have hm_cd : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
    have hm_12 : (c + d) / 2 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hd0 := deriv_eq_zero_of_const_on_Ioo hm_cd hconst
    rw [(ode2Curve_derivs hm_12).2.2] at hd0
    have hu := ode2u_gt_one hm_12
    have hsub : 0 < ode2u ((c + d) / 2) ^ 2 - 1 := by nlinarith
    have hpos :
        0 < (5 / 4 : ℝ) * ode2u ((c + d) / 2) / Real.sqrt (ode2u ((c + d) / 2) ^ 2 - 1) := by
      positivity
    linarith
  let R : ℝ → ℝ := fun s ↦ Real.sqrt ((25 / 16 : ℝ) / (ode2u s ^ 2 - 1) + 9 / 16)
  let φ₂ : ℝ → ℝ := fun s ↦ Real.arsinh (R s)
  let θ₂ : ℝ → ℝ := fun s ↦ Real.arccos (((5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1)) / R s)
  have hang : IsUpsilon2TimelikeAngles id (fun _ ↦ 1) (fun r ↦ (ode2Curve r).1) 1 (-1) φ₂ θ₂
      (Ioo 1 2) := by
    refine ⟨by norm_num, fun s hs ↦ ?_⟩
    have hu := ode2u_gt_one hs
    have hsub : 0 < ode2u s ^ 2 - 1 := by nlinarith
    have hssub : 0 < Real.sqrt (ode2u s ^ 2 - 1) := Real.sqrt_pos.mpr hsub
    have hR2 : R s ^ 2 = (25 / 16 : ℝ) / (ode2u s ^ 2 - 1) + 9 / 16 :=
      Real.sq_sqrt (by positivity)
    have hR_pos : 0 < R s := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : ((5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1)) ^ 2 =
        (25 / 16 : ℝ) / (ode2u s ^ 2 - 1) := by
      rw [div_pow, Real.sq_sqrt hsub.le]; ring
    have ha_le : (5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1) / R s ≤ 1 := by
      rw [div_le_one hR_pos]
      have : ((5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1)) ^ 2 ≤ R s ^ 2 := by linarith
      nlinarith [sq_nonneg (R s - (5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1))]
    have ha_ge : -1 ≤ (5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1) / R s :=
      le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
    have hcos : Real.cos (θ₂ s) = ((5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1)) / R s :=
      Real.cos_arccos ha_ge ha_le
    have hsin : Real.sin (θ₂ s) = (3 / 4 : ℝ) / R s := by
      rw [Real.sin_arccos]
      have hsub' : 1 - (((5 / 4 : ℝ) / Real.sqrt (ode2u s ^ 2 - 1)) / R s) ^ 2 =
          ((3 / 4 : ℝ) / R s) ^ 2 := by
        rw [div_pow, ha_sq, div_pow, hR2]
        have hR2_pos : 0 < (25 / 16 : ℝ) / (ode2u s ^ 2 - 1) + 9 / 16 := by positivity
        field_simp [hsub.ne', hR2_pos.ne']; ring
      rw [hsub', Real.sqrt_sq (by positivity)]
    have hsh : Real.sinh (φ₂ s) = R s := Real.sinh_arsinh (R s)
    have hch : Real.cosh (φ₂ s) = (5 / 4 : ℝ) * ode2u s / Real.sqrt (ode2u s ^ 2 - 1) := by
      rw [Real.cosh_arsinh, hR2]
      have hsum : 1 + ((25 / 16 : ℝ) / (ode2u s ^ 2 - 1) + 9 / 16) =
          ((5 / 4 : ℝ) * ode2u s / Real.sqrt (ode2u s ^ 2 - 1)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hsub.le]; field_simp [hsub.ne']; ring
      rw [hsum, Real.sqrt_sq (by positivity)]
    obtain ⟨hy, hz, ht⟩ := ode2Curve_derivs hs
    have ht_val : (ode2Curve s).1 2 = Real.sqrt (ode2u s ^ 2 - 1) := by
      rw [ode2Curve_eq_on hs]; rfl
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [ht_val, hy, hcos, hsh]; simp only [id_eq, one_mul]
      have hsq' : Real.sqrt (ode2u s ^ 2 - 1) ^ 2 = ode2u s ^ 2 - 1 := Real.sq_sqrt hsub.le
      field_simp [hR_pos.ne', hssub.ne', hsub.ne']; linarith [hsq']
    · rw [hz, hsin, hsh]; simp only [one_mul]; field_simp [hR_pos.ne']
    · rw [ht, hch]; ring
  let t_of_y : ℝ → ℝ := fun y ↦ (Real.sinh y)⁻¹
  let t_of_z : ℝ → ℝ := fun z ↦ Real.sqrt (((5 / 4 : ℝ) * (3 - (4 / 3) * z)) ^ 2 - 1)
  have hs0 : (7 / 5 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hu0 : ode2u (7 / 5) = 2 := by dsimp only [ode2u]; norm_num
  have hty_rep : ∀ᶠ r in 𝓝 (7 / 5 : ℝ), (ode2Curve r).1 2 = t_of_y ((ode2Curve r).1 0) := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs0) fun r hr ↦ ?_
    have hu := ode2u_gt_one hr
    have hsub : 0 < ode2u r ^ 2 - 1 := by nlinarith
    have hssub : 0 < Real.sqrt (ode2u r ^ 2 - 1) := Real.sqrt_pos.mpr hsub
    have hpos_q : 0 < (ode2u r + 1) / (ode2u r - 1) := div_pos (by linarith) (by linarith)
    rw [ode2Curve_eq_on hr]; dsimp only [t_of_y, Matrix.cons_val_zero, Matrix.cons_val]
    have hexp_pos : Real.exp ((1 / 2 : ℝ) * Real.log ((ode2u r + 1) / (ode2u r - 1))) =
        Real.sqrt ((ode2u r + 1) / (ode2u r - 1)) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hpos_q, ← Real.sqrt_eq_rpow]
    have hsh_eq : Real.sinh ((1 / 2 : ℝ) * Real.log ((ode2u r + 1) / (ode2u r - 1))) =
        (Real.sqrt (ode2u r ^ 2 - 1))⁻¹ := by
      rw [Real.sinh_eq, Real.exp_neg, hexp_pos]
      have hsq_q : Real.sqrt ((ode2u r + 1) / (ode2u r - 1)) =
          Real.sqrt (ode2u r + 1) / Real.sqrt (ode2u r - 1) := Real.sqrt_div (by linarith) _
      rw [hsq_q, inv_div]
      have hmul_sq : Real.sqrt (ode2u r + 1) * Real.sqrt (ode2u r - 1) =
          Real.sqrt (ode2u r ^ 2 - 1) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      have hp_pos : 0 < Real.sqrt (ode2u r + 1) := Real.sqrt_pos.mpr (by linarith)
      have hm_pos : 0 < Real.sqrt (ode2u r - 1) := Real.sqrt_pos.mpr (by linarith)
      have hp_sq : Real.sqrt (ode2u r + 1) ^ 2 = ode2u r + 1 := Real.sq_sqrt (by linarith)
      have hm_sq : Real.sqrt (ode2u r - 1) ^ 2 = ode2u r - 1 := Real.sq_sqrt (by linarith)
      field_simp [hp_pos.ne', hm_pos.ne', hssub.ne']
      nlinarith [hmul_sq, hp_sq, hm_sq]
    rw [hsh_eq, inv_inv]
  have hty_diff : DifferentiableAt ℝ t_of_y ((ode2Curve (7 / 5)).1 0) := by
    have hy0_pos : 0 < (ode2Curve (7 / 5)).1 0 := by
      rw [ode2Curve_eq_on hs0]; simp only [Matrix.cons_val_zero, hu0]
      have hgt : (1 : ℝ) < (2 + 1) / (2 - 1) := by norm_num
      have hlog : 0 < Real.log ((2 + 1) / (2 - 1)) := Real.log_pos hgt
      linarith
    exact ((Real.hasDerivAt_sinh _).inv (Real.sinh_pos_iff.mpr hy0_pos).ne').differentiableAt
  have htz_rep : ∀ᶠ r in 𝓝 (7 / 5 : ℝ), (ode2Curve r).1 2 = t_of_z ((ode2Curve r).1 1) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs0) fun r hr ↦ by
      rw [ode2Curve_eq_on hr]; dsimp only [t_of_z, ode2u, Matrix.cons_val_one, Matrix.cons_val]
      congr 2; ring
  have htz_diff : DifferentiableAt ℝ t_of_z ((ode2Curve (7 / 5)).1 1) := by
    have hval : ((5 / 4 : ℝ) * (3 - (4 / 3) * (ode2Curve (7 / 5)).1 1)) ^ 2 - 1 ≠ 0 := by
      rw [ode2Curve_eq_on hs0]; norm_num
    have hlin : HasDerivAt (fun z : ℝ ↦ (5 / 4 : ℝ) * (3 - (4 / 3) * z))
        (-(5 / 3 : ℝ)) ((ode2Curve (7 / 5)).1 1) := by
      have h1 : HasDerivAt (fun z : ℝ ↦ (4 / 3 : ℝ) * z) (4 / 3) ((ode2Curve (7 / 5)).1 1) := by
        simpa using (hasDerivAt_id' _).const_mul (4 / 3 : ℝ)
      convert (h1.const_sub 3).const_mul (5 / 4 : ℝ) using 1
      norm_num
    have hsq0 : HasDerivAt (fun z : ℝ ↦ ((5 / 4 : ℝ) * (3 - (4 / 3) * z)) ^ 2 - 1)
        (2 * ((5 / 4 : ℝ) * (3 - (4 / 3) * (ode2Curve (7 / 5)).1 1)) ^ (2 - 1) * (-(5 / 3 : ℝ)))
        ((ode2Curve (7 / 5)).1 1) :=
      (hlin.pow 2).sub_const 1
    exact (hsq0.sqrt hval).differentiableAt
  obtain ⟨hy0, hz0, ht0⟩ := ode2Curve_derivs hs0
  rw [hu0] at hy0 ht0
  have h_y0_pos : 0 < deriv (fun r ↦ (ode2Curve r).1 0) (7 / 5) := by rw [hy0]; norm_num
  have h_z0_pos : 0 < deriv (fun r ↦ (ode2Curve r).1 1) (7 / 5) := by rw [hz0]; norm_num
  have h_t0_neg : deriv (fun r ↦ (ode2Curve r).1 2) (7 / 5) < 0 := by
    rw [ht0]
    have hpos : 0 < (5 / 4 : ℝ) * 2 / Real.sqrt (2 ^ 2 - 1) := by positivity
    linarith
  have hrat_y_neg : deriv (fun r ↦ (ode2Curve r).1 2) (7 / 5) /
      deriv (fun r ↦ (ode2Curve r).1 0) (7 / 5) < 0 := div_neg_of_neg_of_pos h_t0_neg h_y0_pos
  have hrat_z_neg : deriv (fun r ↦ (ode2Curve r).1 2) (7 / 5) /
      deriv (fun r ↦ (ode2Curve r).1 1) (7 / 5) < 0 := div_neg_of_neg_of_pos h_t0_neg h_z0_pos
  have hrep_y_eq := geodesic_reparam_deriv_eq_ratio ode2Curve_contDiffOn hs0 h_y0_pos.ne'
    hty_diff hty_rep
  have hrep_z_eq := geodesic_reparam_deriv_eq_ratio ode2Curve_contDiffOn hs0 h_z0_pos.ne'
    htz_diff htz_rep
  have hf1_0_pos : 0 < id ((ode2Curve (7 / 5)).1 2) := (ode2Curve (7 / 5)).2
  have hcos_sh_pos : 0 < Real.cos (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5)) := by
    have h := (hang.2 (7 / 5) hs0).1
    rw [show (1 : ℝ) * Real.cos (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5)) =
      Real.cos (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5)) by ring] at h
    rw [← h]; exact mul_pos hf1_0_pos h_y0_pos
  have hsin_sh_pos : 0 < Real.sin (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5)) := by
    have h := (hang.2 (7 / 5) hs0).2.1
    rw [show (1 : ℝ) * Real.sin (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5)) =
      Real.sin (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5)) by ring] at h
    rw [← h]; exact mul_pos one_pos h_z0_pos
  have hrhs_y_nonneg : 0 ≤ id ((ode2Curve (7 / 5)).1 2) *
      Real.sqrt (Real.sinh (φ₂ (7 / 5)) ^ 2 - (-1 : ℝ)) /
        (Real.cos (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5))) := by positivity
  have hrhs_z_nonneg : 0 ≤ (1 : ℝ) * Real.sqrt (Real.sinh (φ₂ (7 / 5)) ^ 2 - (-1 : ℝ)) /
        (Real.sin (θ₂ (7 / 5)) * Real.sinh (φ₂ (7 / 5))) := by positivity
  refine ⟨ode2U, id, fun _ ↦ 1, contDiffOn_id, contDiffOn_const, hf₁_ne, hf₂_ne, ode2Curve,
    φ₂, θ₂, t_of_y, t_of_z, hunit, hgeo, hang, fun s hs ↦ ?_,
    hs0, hty_diff, hty_rep, htz_diff, htz_rep, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hy, hz, _⟩ := hang.2 s hs
    refine ⟨hL s hs, ?_, ?_⟩
    · exact (eq_div_iff (hf₁_ne (ode2Curve s).1 (ode2Curve s).2)).mpr (by linear_combination hy)
    · exact (eq_div_iff (hf₂_ne (ode2Curve s).1 (ode2Curve s).2)).mpr (by linear_combination hz)
  · linarith
  · rw [hrep_y_eq]; linarith
  · linarith
  · rw [hrep_z_eq]; linarith

end Upsilon2ODEErratum

/-! ### 4. Genuine-Geodesic Erratum Witness on `Υ³` -/

section Upsilon3ODEErratum

private def ode3U : Opens (Fin 3 → ℝ) :=
  ⟨{p : Fin 3 → ℝ | 0 < p 2}, isOpen_lt continuous_const (continuous_apply 2)⟩

private noncomputable def ode3Curve (s : ℝ) : ode3U :=
  ⟨![Real.arctan s, Real.arctan s, Real.sqrt (s ^ 2 + 1)], Real.sqrt_pos.mpr (by positivity)⟩

private lemma ode3Curve_contDiffOn : ContDiffOn ℝ 2 (fun s ↦ (ode3Curve s).1) (Ioo 0 1) := by
  have h : ContDiff ℝ 2 (fun s ↦ (ode3Curve s).1) := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Real.contDiff_arctan
    · exact Real.contDiff_arctan
    · exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity
  exact h.contDiffOn

private lemma ode3Curve_derivs (s : ℝ) :
    deriv (fun r ↦ (ode3Curve r).1 0) s = 1 / (1 + s ^ 2) ∧
    deriv (fun r ↦ (ode3Curve r).1 1) s = 1 / (1 + s ^ 2) ∧
    deriv (fun r ↦ (ode3Curve r).1 2) s = s / Real.sqrt (s ^ 2 + 1) := by
  have ha : deriv Real.arctan s = 1 / (1 + s ^ 2) := by
    rw [(Real.hasDerivAt_arctan s).deriv, one_div]
  have ht : deriv (fun r ↦ Real.sqrt (r ^ 2 + 1)) s = s / Real.sqrt (s ^ 2 + 1) := by
    have hpos : 0 < s ^ 2 + 1 := by positivity
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 + 1) (2 * s) s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).add_const (1 : ℝ)
    rw [(h1.sqrt hpos.ne').deriv]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  exact ⟨ha, ha, ht⟩

/-- **Genuine-geodesic counterexample for the `i √(L + sin² φ₃)` formulas on `Υ³`**: on
`U = {p | 0 < p 2}` with unit-speed timelike profile `f₂(t) = √2 t`, `f₄(t) = t`
(`-(f₂'²) + f₄'² = -1`), the curve `γ(s) = (arctan s, arctan s, √(s² + 1))` on `(0, 1)` is a
unit-speed timelike geodesic (`L = -1`) satisfying `IsUpsilon3PaperAngles` throughout `(0, 1)`.
At `s = 1/2`, the radicand `L + sin² φ₃ = -1/5 < 0` has no real square root, and over `ℂ` with the
principal square root `^ ((1 : ℂ) / 2)`, both printed formulas `i f₂ (L + sin² φ₃)^(1/2) /
(sin φ₃ cosh θ₃)` and `i f₄ (sin² φ₃ + L)^(1/2) / (sinh θ₃ sin φ₃)` evaluate to the negatives of
the positive slopes `dt/dβ > 0` and `dt/dθ > 0` (both as ratios and as local reparametrization
derivatives `deriv t_of_β`, `deriv t_of_θ`). -/
theorem upsilon3_thm9_geodesic_erratum :
    ∃ (U : Opens (Fin 3 → ℝ)) (f₂ f₄ : ℝ → ℝ)
      (hf₂ : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₄ : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (U : Set (Fin 3 → ℝ))))
      (hf₂_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0)
      (hf₄_ne : ∀ p ∈ (U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0)
      (γ : ℝ → U) (φ₃ θ₃ : ℝ → ℝ) (t_of_β t_of_θ : ℝ → ℝ),
      (∀ p ∈ (U : Set (Fin 3 → ℝ)), -(deriv f₂ (p 2) ^ 2) + deriv f₄ (p 2) ^ 2 = -1) ∧
      (upsilon3Metric U f₂ f₄ hf₂ hf₄ hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn γ (Ioo 0 1) ∧
      IsUpsilon3PaperAngles f₂ f₄ (fun r ↦ (γ r).1) φ₃ θ₃ (Ioo 0 1) ∧
      let s : ℝ := 1 / 2
      let L : ℝ := -1
      s ∈ Ioo (0 : ℝ) 1 ∧
      DifferentiableAt ℝ t_of_β ((γ s).1 0) ∧
      (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_β ((γ r).1 0)) ∧
      DifferentiableAt ℝ t_of_θ ((γ s).1 1) ∧
      (∀ᶠ r in 𝓝 s, (γ r).1 2 = t_of_θ ((γ r).1 1)) ∧
      L + Real.sin (φ₃ s) ^ 2 < 0 ∧
      (¬ ∃ y : ℝ, y ^ 2 = L + Real.sin (φ₃ s) ^ 2) ∧
      Complex.I * ((f₂ ((γ s).1 2) : ℂ) *
          ((L + Real.sin (φ₃ s) ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) /
          ((Real.sin (φ₃ s) * Real.cosh (θ₃ s) : ℝ) : ℂ)) =
        -((deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 0) s : ℝ) : ℂ) ∧
      Complex.I * ((f₂ ((γ s).1 2) : ℂ) *
          ((L + Real.sin (φ₃ s) ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) /
          ((Real.sin (φ₃ s) * Real.cosh (θ₃ s) : ℝ) : ℂ)) ≠
        ((deriv t_of_β ((γ s).1 0) : ℝ) : ℂ) ∧
      Complex.I * ((f₄ ((γ s).1 2) : ℂ) /
          ((Real.sinh (θ₃ s) * Real.sin (φ₃ s) : ℝ) : ℂ)) *
          ((Real.sin (φ₃ s) ^ 2 + L : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
        -((deriv (fun r ↦ (γ r).1 2) s / deriv (fun r ↦ (γ r).1 1) s : ℝ) : ℂ) ∧
      Complex.I * ((f₄ ((γ s).1 2) : ℂ) /
          ((Real.sinh (θ₃ s) * Real.sin (φ₃ s) : ℝ) : ℂ)) *
          ((Real.sin (φ₃ s) ^ 2 + L : ℝ) : ℂ) ^ ((1 : ℂ) / 2) ≠
        ((deriv t_of_θ ((γ s).1 1) : ℝ) : ℂ) := by
  let f₂ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * t
  let f₄ : ℝ → ℝ := fun t ↦ t
  let φ₃ : ℝ → ℝ := fun s ↦ Real.arccos (s / Real.sqrt (s ^ 2 + 1))
  let θ₃ : ℝ → ℝ := fun _ ↦ Real.arsinh 1
  let t_of_q : ℝ → ℝ := fun q ↦ (Real.cos q)⁻¹
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ ((fun p : Fin 3 → ℝ ↦ p 2) '' (ode3U : Set (Fin 3 → ℝ))) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hf₄_cd : ContDiffOn ℝ ∞ f₄ ((fun p : Fin 3 → ℝ ↦ p 2) '' (ode3U : Set (Fin 3 → ℝ))) :=
    contDiff_id.contDiffOn
  have hf₂_ne : ∀ p ∈ (ode3U : Set (Fin 3 → ℝ)), f₂ (p 2) ≠ 0 := fun _ hp ↦
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hp.ne'
  have hf₄_ne : ∀ p ∈ (ode3U : Set (Fin 3 → ℝ)), f₄ (p 2) ≠ 0 := fun _ hp ↦ hp.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hunit : ∀ p ∈ (ode3U : Set (Fin 3 → ℝ)),
      -(deriv f₂ (p 2) ^ 2) + deriv f₄ (p 2) ^ 2 = -1 := fun p _ ↦ by
    have hd2 : deriv f₂ (p 2) = Real.sqrt 2 := by simp [f₂]
    have hd4 : deriv f₄ (p 2) = 1 := (hasDerivAt_id (p 2)).deriv
    rw [hd2, hd4, hsq2]; ring
  have hpaper : IsUpsilon3PaperAngles f₂ f₄ (fun r ↦ (ode3Curve r).1) φ₃ θ₃ (Ioo 0 1) := by
    intro s hs
    have hsq : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hle : s / Real.sqrt (s ^ 2 + 1) ≤ 1 :=
      (div_le_one hsq).mpr (Real.le_sqrt_of_sq_le (by linarith))
    have hge : -1 ≤ s / Real.sqrt (s ^ 2 + 1) :=
      le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg hs.1.le hsq.le)
    have hsin : Real.sin (φ₃ s) = 1 / Real.sqrt (s ^ 2 + 1) := by
      rw [Real.sin_arccos]
      have hsub : 1 - (s / Real.sqrt (s ^ 2 + 1)) ^ 2 = 1 / (s ^ 2 + 1) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [(by positivity : 0 < s ^ 2 + 1).ne']
        ring
      rw [hsub, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hch : Real.cosh (θ₃ s) = Real.sqrt 2 := by
      dsimp only [θ₃]; rw [Real.cosh_arsinh]; norm_num
    have hsh : Real.sinh (θ₃ s) = 1 := by dsimp only [θ₃]; exact Real.sinh_arsinh 1
    obtain ⟨hβ, hθ, ht⟩ := ode3Curve_derivs s
    refine ⟨?_, ?_, ?_⟩
    · change Real.sqrt 2 * Real.sqrt (s ^ 2 + 1) * deriv (fun r ↦ (ode3Curve r).1 0) s = _
      rw [hβ, hsin, hch]; have hden : 0 < s ^ 2 + 1 := by positivity
      have hsq_r : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hden.le
      field_simp [hsq.ne', hden.ne']; nlinarith [hsq_r]
    · change Real.sqrt (s ^ 2 + 1) * deriv (fun r ↦ (ode3Curve r).1 1) s = _
      rw [hθ, hsin, hsh]; have hden : 0 < s ^ 2 + 1 := by positivity
      have hsq_r : Real.sqrt (s ^ 2 + 1) ^ 2 = s ^ 2 + 1 := Real.sq_sqrt hden.le
      field_simp [hsq.ne', hden.ne']; nlinarith [hsq_r]
    · rw [ht, Real.cos_arccos hge hle]
  have hgeo : (upsilon3Metric ode3U f₂ f₄ hf₂_cd hf₄_cd hf₂_ne hf₄_ne).IsPseudoGeodesicCurveOn
      ode3Curve (Ioo 0 1) := by
    refine upsilon3_clairaut_converse ode3U f₂ f₄ hf₂_cd hf₄_cd hf₂_ne hf₄_ne ode3Curve_contDiffOn
      (c₀ := -1) (C₁ := -4) (C₂ := 2) (fun s hs ↦ hpaper.lagrangian_eq hs) (fun s _ ↦ ?_)
      (fun s _ ↦ ?_) fun c d hc hcd hd ⟨t₀, hconst⟩ ↦ ?_
    · change -2 * (Real.sqrt 2 * Real.sqrt (s ^ 2 + 1)) ^ 2 *
        deriv (fun r ↦ (ode3Curve r).1 0) s = -4
      rw [(ode3Curve_derivs s).1, mul_pow, hsq2, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : 0 < s ^ 2 + 1).ne']; ring
    · change 2 * Real.sqrt (s ^ 2 + 1) ^ 2 * deriv (fun r ↦ (ode3Curve r).1 1) s = 2
      rw [(ode3Curve_derivs s).2.1, Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : 0 < s ^ 2 + 1).ne']; ring
    · have hm_cd : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
      have hm_01 : (c + d) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hd0 := deriv_eq_zero_of_const_on_Ioo hm_cd hconst
      rw [(ode3Curve_derivs _).2.2] at hd0
      have hpos : 0 < ((c + d) / 2) / Real.sqrt (((c + d) / 2) ^ 2 + 1) :=
        div_pos hm_01.1 (Real.sqrt_pos.mpr (by positivity))
      linarith
  have hs0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcos_atan_pos : 0 < Real.cos (Real.arctan (1 / 2)) := by
    rw [Real.cos_arctan]; positivity
  have htq_diff : DifferentiableAt ℝ t_of_q (Real.arctan (1 / 2)) :=
    ((Real.hasDerivAt_cos _).inv hcos_atan_pos.ne').differentiableAt
  have htq_rep : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), (ode3Curve r).1 2 = t_of_q (Real.arctan r) :=
    Filter.Eventually.of_forall fun r ↦ by
      change Real.sqrt (r ^ 2 + 1) = (Real.cos (Real.arctan r))⁻¹
      rw [Real.cos_arctan, inv_div, div_one]; congr 1; ring
  have hsin_val : Real.sin (φ₃ (1 / 2)) = 2 / Real.sqrt 5 := by
    rw [Real.sin_arccos]
    have hsub : 1 - (1 / 2 / Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1)) ^ 2 = 4 / 5 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsub, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrad_eq : (-1 : ℝ) + Real.sin (φ₃ (1 / 2)) ^ 2 = -(1 / 5 : ℝ) := by
    rw [hsin_val, div_pow, hsq5]; norm_num
  have hrad_neg : (-1 : ℝ) + Real.sin (φ₃ (1 / 2)) ^ 2 < 0 := by rw [hrad_eq]; norm_num
  have hcpow : (((-1 : ℝ) + Real.sin (φ₃ (1 / 2)) ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      (Real.sqrt (1 / 5) : ℂ) * Complex.I := by
    rw [hrad_eq]; exact ofReal_neg_cpow_half (by norm_num : (0 : ℝ) < 1 / 5)
  have hch_half : Real.cosh (θ₃ (1 / 2)) = Real.sqrt 2 := by
    dsimp only [θ₃]; rw [Real.cosh_arsinh]; norm_num
  have hsh_half : Real.sinh (θ₃ (1 / 2)) = 1 := by dsimp only [θ₃]; exact Real.sinh_arsinh 1
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht_half : (ode3Curve (1 / 2)).1 2 = Real.sqrt 5 / 2 := by
    change Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) = Real.sqrt 5 / 2
    rw [show (1 / 2 : ℝ) ^ 2 + 1 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrat_eq : deriv (fun r ↦ (ode3Curve r).1 2) (1 / 2) /
      deriv (fun r ↦ (ode3Curve r).1 0) (1 / 2) = Real.sqrt 5 / 4 := by
    obtain ⟨hβ, _, ht⟩ := ode3Curve_derivs (1 / 2)
    rw [ht, hβ]
    have hsq_half : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) = Real.sqrt 5 / 2 := ht_half
    rw [hsq_half]; field_simp [hs5_pos.ne']; nlinarith [hsq5]
  have hrat_θ_eq : deriv (fun r ↦ (ode3Curve r).1 2) (1 / 2) /
      deriv (fun r ↦ (ode3Curve r).1 1) (1 / 2) = Real.sqrt 5 / 4 := by
    obtain ⟨_, hθ, ht⟩ := ode3Curve_derivs (1 / 2)
    rw [ht, hθ]
    have hsq_half : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1) = Real.sqrt 5 / 2 := ht_half
    rw [hsq_half]; field_simp [hs5_pos.ne']; nlinarith [hsq5]
  have hrep_β := geodesic_reparam_deriv_eq_ratio (i := 0) ode3Curve_contDiffOn hs0
    (by rw [(ode3Curve_derivs (1 / 2)).1]; norm_num) htq_diff htq_rep
  have hrep_θ := geodesic_reparam_deriv_eq_ratio (i := 1) ode3Curve_contDiffOn hs0
    (by rw [(ode3Curve_derivs (1 / 2)).2.1]; norm_num) htq_diff htq_rep
  have hsqrt_15 : Real.sqrt (1 / 5 : ℝ) = 1 / Real.sqrt 5 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have heval_β : Complex.I * ((f₂ ((ode3Curve (1 / 2)).1 2) : ℂ) *
      (((-1 : ℝ) + Real.sin (φ₃ (1 / 2)) ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) /
      ((Real.sin (φ₃ (1 / 2)) * Real.cosh (θ₃ (1 / 2)) : ℝ) : ℂ)) =
      -((deriv (fun r ↦ (ode3Curve r).1 2) (1 / 2) /
        deriv (fun r ↦ (ode3Curve r).1 0) (1 / 2) : ℝ) : ℂ) := by
    rw [hcpow, hrat_eq]
    have hreal : f₂ ((ode3Curve (1 / 2)).1 2) * Real.sqrt (1 / 5) /
        (Real.sin (φ₃ (1 / 2)) * Real.cosh (θ₃ (1 / 2))) = Real.sqrt 5 / 4 := by
      dsimp only [f₂]; rw [ht_half, hsqrt_15, hsin_val, hch_half]
      field_simp [hs5_pos.ne', hs2_pos.ne']; nlinarith [hsq5]
    have hmul : Complex.I * ((f₂ ((ode3Curve (1 / 2)).1 2) : ℂ) *
        ((Real.sqrt (1 / 5) : ℂ) * Complex.I) /
        ((Real.sin (φ₃ (1 / 2)) * Real.cosh (θ₃ (1 / 2)) : ℝ) : ℂ)) =
        -((f₂ ((ode3Curve (1 / 2)).1 2) * Real.sqrt (1 / 5) /
          (Real.sin (φ₃ (1 / 2)) * Real.cosh (θ₃ (1 / 2))) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      calc Complex.I * ((f₂ ((ode3Curve (1 / 2)).1 2) : ℂ) *
              ((Real.sqrt (1 / 5) : ℂ) * Complex.I) /
              ((Real.sin (φ₃ (1 / 2)) : ℂ) * (Real.cosh (θ₃ (1 / 2)) : ℂ)))
          = (Complex.I * Complex.I) * ((f₂ ((ode3Curve (1 / 2)).1 2) : ℂ) *
              (Real.sqrt (1 / 5) : ℂ) /
              ((Real.sin (φ₃ (1 / 2)) : ℂ) * (Real.cosh (θ₃ (1 / 2)) : ℂ))) := by ring
        _ = -((f₂ ((ode3Curve (1 / 2)).1 2) : ℂ) * (Real.sqrt (1 / 5) : ℂ) /
              ((Real.sin (φ₃ (1 / 2)) : ℂ) * (Real.cosh (θ₃ (1 / 2)) : ℂ))) := by
            rw [Complex.I_mul_I]; ring
    rw [hmul, hreal]
  have heval_θ : Complex.I * ((f₄ ((ode3Curve (1 / 2)).1 2) : ℂ) /
      ((Real.sinh (θ₃ (1 / 2)) * Real.sin (φ₃ (1 / 2)) : ℝ) : ℂ)) *
      ((Real.sin (φ₃ (1 / 2)) ^ 2 + (-1 : ℝ) : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
      -((deriv (fun r ↦ (ode3Curve r).1 2) (1 / 2) /
        deriv (fun r ↦ (ode3Curve r).1 1) (1 / 2) : ℝ) : ℂ) := by
    rw [show Real.sin (φ₃ (1 / 2)) ^ 2 + (-1 : ℝ) = (-1 : ℝ) + Real.sin (φ₃ (1 / 2)) ^ 2 by ring,
      hcpow, hrat_θ_eq]
    have hreal : f₄ ((ode3Curve (1 / 2)).1 2) /
        (Real.sinh (θ₃ (1 / 2)) * Real.sin (φ₃ (1 / 2))) * Real.sqrt (1 / 5) =
        Real.sqrt 5 / 4 := by
      dsimp only [f₄]; rw [ht_half, hsqrt_15, hsin_val, hsh_half]
      field_simp [hs5_pos.ne']; nlinarith [hsq5]
    have hmul : Complex.I * ((f₄ ((ode3Curve (1 / 2)).1 2) : ℂ) /
        ((Real.sinh (θ₃ (1 / 2)) * Real.sin (φ₃ (1 / 2)) : ℝ) : ℂ)) *
        ((Real.sqrt (1 / 5) : ℂ) * Complex.I) =
        -((f₄ ((ode3Curve (1 / 2)).1 2) /
          (Real.sinh (θ₃ (1 / 2)) * Real.sin (φ₃ (1 / 2))) * Real.sqrt (1 / 5) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      calc Complex.I * ((f₄ ((ode3Curve (1 / 2)).1 2) : ℂ) /
              ((Real.sinh (θ₃ (1 / 2)) : ℂ) * (Real.sin (φ₃ (1 / 2)) : ℂ))) *
              ((Real.sqrt (1 / 5) : ℂ) * Complex.I)
          = (Complex.I * Complex.I) * ((f₄ ((ode3Curve (1 / 2)).1 2) : ℂ) /
              ((Real.sinh (θ₃ (1 / 2)) : ℂ) * (Real.sin (φ₃ (1 / 2)) : ℂ)) *
              (Real.sqrt (1 / 5) : ℂ)) := by ring
        _ = -((f₄ ((ode3Curve (1 / 2)).1 2) : ℂ) /
              ((Real.sinh (θ₃ (1 / 2)) : ℂ) * (Real.sin (φ₃ (1 / 2)) : ℂ)) *
              (Real.sqrt (1 / 5) : ℂ)) := by rw [Complex.I_mul_I]; ring
    rw [hmul, hreal]
  refine ⟨ode3U, f₂, f₄, hf₂_cd, hf₄_cd, hf₂_ne, hf₄_ne, ode3Curve, φ₃, θ₃, t_of_q, t_of_q,
    hunit, hgeo, hpaper, hs0, htq_diff, htq_rep, htq_diff, htq_rep, hrad_neg,
    fun ⟨y, hy⟩ ↦ by linarith [sq_nonneg y], heval_β, ?_, heval_θ, ?_⟩
  · rw [heval_β, hrep_β, hrat_eq]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  · rw [heval_θ, hrep_θ, hrat_θ_eq]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith

end Upsilon3ODEErratum

end Papers.arxiv_2108_00224
