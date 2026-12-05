module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2107_12405.Foundations
public import Papers.arxiv_2107_12405.HypergeometricTransform
public import Papers.arxiv_2107_12405.ModularRays

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Square-Point Moonshine Identity at `j = 1728`

Unconditional Lean proof (under standard Lean axioms) of Conjecture 1(b) of
Caldararu–He–Huang (`arXiv:2107.12405v1`) around the square Landau–Ginzburg point
`τ_sq = i` (`j = 1728`), together with formal Taylor-coefficient equality and integrality at
`t = 0`:

1. **Real rational parameterization and ray inversion**: `jSqParam`, `jSqRay_sqYMinus_div_sqYPlus`.
2. **Analytic continuation and complex-disc identity**:
   `j_rescaledInvSq_hSq_div_gSq_of_preconnected` and `square_moonshine_ball`.
3. **Real-interval identity, formal Taylor expansion, and integrality**: `square_moonshine_real`,
   `square_moonshine_iteratedDeriv`, and `square_moonshine_iteratedDeriv_int`.

## Main declarations

- `Papers.arxiv_2107_12405.jSqParam`,
  `Papers.arxiv_2107_12405.jSqRay_sqYMinus_div_sqYPlus`,
  `Papers.arxiv_2107_12405.hasDerivAt_jSqParam`
- `Papers.arxiv_2107_12405.j_rescaledInvSq_hSq_div_gSq_of_preconnected`,
  `Papers.arxiv_2107_12405.square_moonshine_ball`,
  `Papers.arxiv_2107_12405.square_moonshine_real`,
  `Papers.arxiv_2107_12405.square_moonshine_iteratedDeriv`,
  `Papers.arxiv_2107_12405.square_moonshine_iteratedDeriv_int`

## Source correspondence

- `main.tex` (`arXiv:2107.12405v1`):
  - Conjecture 1(b): `square_moonshine_ball`, `square_moonshine_real`,
    `square_moonshine_iteratedDeriv`.
  - Notes on integrality of Taylor coefficients (Section 1): `square_moonshine_iteratedDeriv_int`.

## Formalization Notes

- In `main.tex` (`arXiv:2107.12405v1`), Conjecture 1(b) prints
  `(192 + 256 t) ((3 + 4 t) / (1 - 4 t^2))^2` alongside its even expansion
  `1728 + 20736 t^2 + 147456 t^4 + ...`; the matching rational function is
  `quarticJ t = (192 + 256 t^2) ((3 + 4 t^2) / (1 - 4 t^2))^2`.
-/

public noncomputable section

namespace Papers.arxiv_2107_12405

open Complex Filter Topology UpperHalfPlane
open scoped MatrixGroups

/-! ### 1. Elementary Analytic, Scale, and Integrality Helpers -/

section Helpers

private lemma analyticAt_rpow_const_of_pos' {f : ℝ → ℝ} {x p : ℝ} (hf : AnalyticAt ℝ f x)
    (hfx : 0 < f x) : AnalyticAt ℝ (fun t ↦ (f t) ^ p) x := by
  have hexp : AnalyticAt ℝ (fun t ↦ Real.exp (Real.log (f t) * p)) x :=
    ((hf.log hfx).mul analyticAt_const).rexp'
  refine hexp.congr ?_
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hfx)] with t ht
  exact (Real.rpow_def_of_pos ht p).symm

private lemma analyticAt_ordinaryHypergeometric_real (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    AnalyticAt ℝ (ordinaryHypergeometric a b c : ℝ → ℝ) x :=
  TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c x
    (by simpa [Metric.mem_ball, Real.dist_eq] using hx)

private lemma ofReal_ordinaryHypergeometric' (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hp (r : ℝ) : Complex.ofReal ((_root_.ascPochhammer ℝ n).eval r) =
      (_root_.ascPochhammer ℂ n).eval (r : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [_root_.ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, ih]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, hp]

/-- Local real-analyticity of a section `h` of an injective real-analytic map `f` with `f' ≠ 0`. -/
theorem inv_of_injOn_analytic {f g h : ℝ → ℝ} {U V : Set ℝ} {y : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hy : y ∈ U) (hmap : ∀ t ∈ U, h t ∈ V)
    (hcomp : ∀ t ∈ U, f (h t) = g t) (hf_inj : Set.InjOn f V)
    (hf_an : AnalyticAt ℝ f (h y)) (hf' : deriv f (h y) ≠ 0) (hg_an : AnalyticAt ℝ g y) :
    AnalyticAt ℝ h y := by
  let r : ℝ → ℝ := hf_an.hasStrictDerivAt.localInverse f (deriv f (h y)) (h y) hf'
  have hr_an : AnalyticAt ℝ r (f (h y)) := hf_an.analyticAt_localInverse hf'
  have hr_right : ∀ᶠ w in 𝓝 (f (h y)), f (r w) = w :=
    hf_an.hasStrictDerivAt.eventually_right_inverse hf'
  have hr0 : r (f (h y)) = h y := HasStrictFDerivAt.localInverse_apply_image ..
  have hr_mem : ∀ᶠ w in 𝓝 (f (h y)), r w ∈ V :=
    hr_an.continuousAt.eventually (by rw [hr0]; exact hV.mem_nhds (hmap y hy))
  have hgy : g y = f (h y) := (hcomp y hy).symm
  refine (hr_an.comp_of_eq hg_an hgy).congr ?_
  have hev_g : ∀ᶠ t in 𝓝 y, f (r (g t)) = g t ∧ r (g t) ∈ V := by
    have hcomb := hr_right.and hr_mem; rw [← hgy] at hcomb
    exact hg_an.continuousAt.eventually hcomb
  filter_upwards [hU.mem_nhds hy, hev_g] with t ht ⟨hfr, hrm⟩
  exact hf_inj hrm (hmap t ht) (hfr.trans (hcomp t ht).symm)

/-- Derivative of a real-analytic right factor `h` from `f (h t) =ᶠ[𝓝 y] g t`. -/
theorem hasDerivAt_of_comp_eq {f g h : ℝ → ℝ} {y f' g' : ℝ}
    (hcomp : (fun t ↦ f (h t)) =ᶠ[𝓝 y] g) (hh_an : AnalyticAt ℝ h y)
    (hf : HasDerivAt f f' (h y)) (hf' : f' ≠ 0) (hg : HasDerivAt g g' y) :
    HasDerivAt h (g' / f') y := by
  have hderiv : f' * deriv h y = g' :=
    ((hf.comp y hh_an.differentiableAt.hasDerivAt).congr_of_eventuallyEq hcomp.symm).unique hg
  have hh' : deriv h y = g' / f' := by rw [eq_div_iff hf', mul_comm]; exact hderiv
  rw [← hh']; exact hh_an.differentiableAt.hasDerivAt

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have hx : x = (2 - x) * 1 + (x - 1) * 2 := by ring
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1)
    (by ring : (2 - x) + (x - 1) = 1)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  simp only [smul_eq_mul] at hconv; rw [← hx, Real.Gamma_one, hG2] at hconv; linarith

private lemma one_lt_scaleSq : 1 < scaleSq := by
  have hG74 : Real.Gamma (7 / 4) ≤ 1 := gamma_le_one_of_mem_Icc (by norm_num) (by norm_num)
  have hG34_rec := Real.Gamma_add_one (s := (3 / 4 : ℝ)) (by norm_num)
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hG34_rec
  have hG34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34_le : Real.Gamma (3 / 4) ≤ 4 / 3 := by linarith
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : 4.2 < Real.Gamma (1 / 4) * Real.Gamma (3 / 4) := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpi_s2 : Real.pi / (Real.sqrt 2 / 2) = Real.pi * Real.sqrt 2 := by
      field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; linarith
    rw [href, hpi_s2]; nlinarith
  have hratio : 2 < Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
    rw [lt_div_iff₀ hG34_pos]
    nlinarith [show Real.Gamma (3 / 4) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 by nlinarith]
  rw [scaleSq_eq]; nlinarith

/-- Lower bound `1 < scaleHex` on the hexagonal rescaling factor `2π Ω_hex²`. -/
theorem one_lt_scaleHex : 1 < scaleHex := by
  have hG53 : Real.Gamma (5 / 3) ≤ 1 := gamma_le_one_of_mem_Icc (by norm_num) (by norm_num)
  have hG23_rec := Real.Gamma_add_one (s := (2 / 3 : ℝ)) (by norm_num)
  rw [show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num] at hG23_rec
  have hG23_pos : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hG23_le : Real.Gamma (2 / 3) ≤ 3 / 2 := by linarith
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt3 : Real.sqrt 3 < 1.75 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : 3.4 < Real.Gamma (1 / 3) * Real.Gamma (2 / 3) := by
    rw [href, div_div_eq_mul_div, lt_div_iff₀ hsqrt3_pos]; nlinarith
  have hratio : 1.5 < Real.Gamma (1 / 3) / Real.Gamma (2 / 3) := by
    rw [lt_div_iff₀ hG23_pos]
    nlinarith [show Real.Gamma (2 / 3) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 by nlinarith]
  rw [scaleHex_eq]
  have hcube : (1.5 : ℝ) ^ 3 < (Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) ^ 3 := by gcongr
  nlinarith

private lemma ordinaryHypergeometricCoeff_nonneg_le_one {a c : ℝ} (hc : 0 < c)
    (hle : a * a ≤ c) (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a a c n ∧
      ordinaryHypergeometricCoefficient a a c n ≤ 1 := by
  induction n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have hpc : 0 < (_root_.ascPochhammer ℝ n).eval c := ascPochhammer_pos n c hc
    have hcn : 0 < c + (n : ℝ) := by positivity
    have h1n : 0 < (n : ℝ) + 1 := by positivity
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hstep : ordinaryHypergeometricCoefficient a a c (n + 1) =
        ((a + (n : ℝ)) ^ 2 / ((c + (n : ℝ)) * ((n : ℝ) + 1))) *
          ordinaryHypergeometricCoefficient a a c n := by
      simp only [ordinaryHypergeometricCoefficient, _root_.ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hpc.ne', hcn.ne', h1n.ne', hnf.ne']
    have hfrac_nonneg : 0 ≤ (a + (n : ℝ)) ^ 2 / ((c + (n : ℝ)) * ((n : ℝ) + 1)) := by positivity
    have hfrac_le : (a + (n : ℝ)) ^ 2 / ((c + (n : ℝ)) * ((n : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (mul_pos hcn h1n)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hdiff : (c + (n : ℝ)) * ((n : ℝ) + 1) - (a + (n : ℝ)) ^ 2 =
          (c - a * a) + (c + 1 - 2 * a) * (n : ℝ) := by ring
      have hlin : 0 ≤ c + 1 - 2 * a := by nlinarith [sq_nonneg (a - 1)]
      nlinarith
    rw [hstep]
    exact ⟨mul_nonneg hfrac_nonneg ih.1,
      (mul_le_mul_of_nonneg_left ih.2 hfrac_nonneg).trans (by linarith)⟩

private lemma hasSum_ordinaryHypergeometric_cplx (a b c : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n)
      (ordinaryHypergeometric a b c x) := by
  have hr := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hx' : x ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hr
      (by simpa [Metric.mem_eball, edist_dist, dist_zero_right, ← ofReal_norm] using
        ENNReal.ofReal_lt_one.mpr hx)
  have hs := ((ordinaryHypergeometricSeries ℂ a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hr)).hasSum hx'
  rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

/-- Tail bound `‖₂F₁(a, a; c; x) - 1‖ ≤ ‖x‖ / (1 - ‖x‖)` for `0 < c`, `a² ≤ c`, `‖x‖ < 1`. -/
theorem norm_ordinaryHypergeometric_sub_one_le {a c : ℝ} (hc : 0 < c)
    (hle : a * a ≤ c) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖ordinaryHypergeometric (a : ℂ) (a : ℂ) (c : ℂ) x - 1‖ ≤ ‖x‖ / (1 - ‖x‖) := by
  have hsum := hasSum_ordinaryHypergeometric_cplx (a : ℂ) (a : ℂ) (c : ℂ) hx
  have htail : HasSum (fun k : ℕ ↦
      ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) (c : ℂ) (k + 1) * x ^ (k + 1))
      (ordinaryHypergeometric (a : ℂ) (a : ℂ) (c : ℂ) x - 1) := by
    have h0 : ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) (c : ℂ) 0 = 1 := by
      simp [ordinaryHypergeometricCoefficient]
    simpa [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).mpr hsum
  have hgeom : HasSum (fun k : ℕ ↦ ‖x‖ ^ (k + 1)) (‖x‖ / (1 - ‖x‖)) := by
    simpa [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖
  have hle_term : ∀ k : ℕ,
      ‖ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) (c : ℂ) (k + 1) * x ^ (k + 1)‖ ≤
        ‖x‖ ^ (k + 1) := fun k ↦ by
    have hreal : ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) (c : ℂ) (k + 1) =
        ((ordinaryHypergeometricCoefficient a a c (k + 1) : ℝ) : ℂ) := by
      simp only [ordinaryHypergeometricCoefficient]
      have hp (r : ℝ) : (_root_.ascPochhammer ℂ (k + 1)).eval (r : ℂ) =
          (((_root_.ascPochhammer ℝ (k + 1)).eval r : ℝ) : ℂ) := by
        induction k + 1 with
        | zero => simp
        | succ m ih =>
          simp only [_root_.ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
            Complex.ofReal_natCast, ih]
      simp only [hp, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hb := ordinaryHypergeometricCoeff_nonneg_le_one hc hle (k + 1)
    rw [norm_mul, hreal, Complex.norm_real, Real.norm_of_nonneg hb.1, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) hb.2
  have hsn : Summable fun k : ℕ ↦
      ‖ordinaryHypergeometricCoefficient (a : ℂ) (a : ℂ) (c : ℂ) (k + 1) * x ^ (k + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term hgeom.summable
  rw [← htail.tsum_eq, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle_term hgeom.summable)

/-- Upper bound `‖₂F₁(a, a; c; x)‖ ≤ 1 / (1 - ‖x‖)` for `0 < c`, `a² ≤ c`, `‖x‖ < 1`. -/
theorem norm_ordinaryHypergeometric_le {a c : ℝ} (hc : 0 < c)
    (hle : a * a ≤ c) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖ordinaryHypergeometric (a : ℂ) (a : ℂ) (c : ℂ) x‖ ≤ 1 / (1 - ‖x‖) := by
  have h1 := norm_ordinaryHypergeometric_sub_one_le hc hle hx
  have htri : ‖ordinaryHypergeometric (a : ℂ) (a : ℂ) (c : ℂ) x‖ ≤
      ‖ordinaryHypergeometric (a : ℂ) (a : ℂ) (c : ℂ) x - 1‖ + 1 := by
    simpa using norm_add_le (ordinaryHypergeometric (a : ℂ) (a : ℂ) (c : ℂ) x - 1) 1
  have hadd : ‖x‖ / (1 - ‖x‖) + 1 = 1 / (1 - ‖x‖) := by
    field_simp [(sub_pos.mpr hx).ne']; ring
  linarith

/-- Extraction of integer Taylor coefficients `iteratedDeriv n f 0 / n! = c n` on an open disc. -/
theorem iteratedDeriv_div_factorial_int_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℤ} {r : ℝ}
    (hr : 0 < r)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (f z))
    (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = (c n : ℂ) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k ↦ (c k : ℂ))
  have hr2 : 0 < r / 2 := half_pos hr
  let r₀ : NNReal := ⟨r / 2, hr2.le⟩
  have hball : HasFPowerSeriesOnBall f p 0 r₀ := by
    refine ⟨?_, ENNReal.coe_pos.mpr hr2, fun {y} hy ↦ ?_⟩
    · have hhalf : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr2.le]
        linarith
      have ht0 : Tendsto (fun k : ℕ ↦ ‖(c k : ℂ) * ((r / 2 : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (hsum _ hhalf).summable.tendsto_atTop_zero
      refine FormalMultilinearSeries.le_radius_of_tendsto (p := p) (r := r₀) (ht0.congr fun k ↦ ?_)
      have hnr : ‖((r / 2 : ℝ) : ℂ)‖ = (r₀ : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr2.le]; rfl
      rw [norm_mul, norm_pow, hnr, FormalMultilinearSeries.ofScalars_norm]
    · have hy_lt : ‖y‖ < r / 2 := by
        rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe] at hy
        rw [← dist_zero_right, dist_nndist]
        exact NNReal.coe_lt_coe.mpr hy
      have hy' : y ∈ Metric.ball (0 : ℂ) r := by
        simp only [Metric.mem_ball, dist_zero_right]; linarith
      rw [zero_add]
      exact (hsum y hy').congr_fun fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hperm := hball.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ ↦ (1 : ℂ))
  have hit : iteratedDeriv n f 0 = (n.factorial : ℂ) * (c n : ℂ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hperm]; simp [p, Fintype.card_perm]
  rw [hit, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Closure of integer-coefficient convergent power series on `Metric.ball 0 r` under product. -/
theorem int_series_mul {f g : ℂ → ℂ} {a b : ℕ → ℤ} {r : ℝ}
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (f z))
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (b n : ℂ) * z ^ n) (g z))
    (hfa : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖)
    (hga : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(b n : ℂ) * z ^ n‖) :
    ∃ c : ℕ → ℤ,
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (f z * g z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) := by
  let c : ℕ → ℤ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
  have hterm (z : ℂ) (n : ℕ) : (c n : ℂ) * z ^ n =
      ∑ k ∈ Finset.range (n + 1), ((a k : ℂ) * z ^ k) * ((b (n - k) : ℂ) * z ^ (n - k)) := by
    dsimp only [c]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : z ^ k * z ^ (n - k) = z ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    linear_combination (a k : ℂ) * (b (n - k) : ℂ) * hpow.symm
  refine ⟨c, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hsn := summable_norm_sum_mul_range_of_summable_norm (hfa z hz) (hga z hz)
    have hts := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hfa z hz) (hga z hz)
    rw [(hf z hz).tsum_eq, (hg z hz).tsum_eq] at hts
    have hs : Summable fun n : ℕ ↦ (c n : ℂ) * z ^ n :=
      (hsn.of_norm).congr fun n ↦ (hterm z n).symm
    have hval : ∑' n : ℕ, (c n : ℂ) * z ^ n = f z * g z := by
      rw [hts, tsum_congr fun n ↦ hterm z n]
    rw [← hval]; exact hs.hasSum
  · exact (summable_norm_sum_mul_range_of_summable_norm (hfa z hz) (hga z hz)).congr
      fun n ↦ by rw [hterm z n]

private lemma int_series_const_mul {f : ℂ → ℂ} {a : ℕ → ℤ} {r : ℝ} (m : ℤ)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (f z))
    (hfa : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖) :
    ∃ c : ℕ → ℤ,
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) ((m : ℂ) * f z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) :=
  ⟨fun n ↦ m * a n,
    fun z hz ↦ ((hf z hz).mul_left (m : ℂ)).congr_fun fun n ↦ by push_cast; ring,
    fun z hz ↦ ((hfa z hz).mul_left ‖(m : ℂ)‖).congr fun n ↦ by
      push_cast; rw [mul_assoc, ← norm_mul]⟩

/-- Closure of integer-coefficient convergent power series on `Metric.ball 0 r` under sum. -/
theorem int_series_add {f g : ℂ → ℂ} {a b : ℕ → ℤ} {r : ℝ}
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (f z))
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (b n : ℂ) * z ^ n) (g z))
    (hfa : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(a n : ℂ) * z ^ n‖)
    (hga : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(b n : ℂ) * z ^ n‖) :
    ∃ c : ℕ → ℤ,
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) (f z + g z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) := by
  refine ⟨fun n ↦ a n + b n,
    fun z hz ↦ ((hf z hz).add (hg z hz)).congr_fun fun n ↦ by push_cast; ring,
    fun z hz ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hfa z hz).add (hga z hz))⟩
  have heq : ((a n + b n : ℤ) : ℂ) * z ^ n = (a n : ℂ) * z ^ n + (b n : ℂ) * z ^ n := by
    push_cast; ring
  rw [heq]; exact norm_add_le _ _

/-- Representation of an integer monomial `(m : ℂ) * z ^ k` as an integer power series. -/
theorem int_series_pow_monomial (k : ℕ) (m : ℤ) (r : ℝ) :
    ∃ c : ℕ → ℤ,
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) ((m : ℂ) * z ^ k)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) :=
  ⟨fun n ↦ if n = k then m else 0,
    fun z _ ↦ (hasSum_ite_eq k ((m : ℂ) * z ^ k)).congr_fun fun n ↦ by
      split_ifs with h <;> simp [h],
    fun z _ ↦ summable_of_ne_finset_zero (s := {k}) fun n hn ↦ by
      have hne : n ≠ k := by simpa using hn
      simp [hne]⟩

/-- Geometric integer-coefficient power-series expansion of `(1 - q * z ^ d)⁻¹`. -/
theorem int_series_geom_pow (d : ℕ) (hd : 0 < d) (q : ℤ) {r : ℝ}
    (hr : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖(q : ℂ) * z ^ d‖ < 1) :
    ∃ c : ℕ → ℤ,
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun n : ℕ ↦ (c n : ℂ) * z ^ n) ((1 - (q : ℂ) * z ^ d)⁻¹)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n : ℕ ↦ ‖(c n : ℂ) * z ^ n‖) := by
  let c : ℕ → ℤ := fun n ↦ if d ∣ n then q ^ (n / d) else 0
  have hcomp (z : ℂ) (k : ℕ) : (c (d * k) : ℂ) * z ^ (d * k) = ((q : ℂ) * z ^ d) ^ k := by
    simp only [c, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k hd, Int.cast_pow,
      mul_pow, pow_mul]
  have hzero (z : ℂ) (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ ↦ d * k)) :
      (c n : ℂ) * z ^ n = 0 := by
    have hnd : ¬ d ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩; simp [c, hnd]
  have hinj : Function.Injective (fun k : ℕ ↦ d * k) := mul_right_injective₀ hd.ne'
  refine ⟨c, fun z hz ↦ (hinj.hasSum_iff (hzero z)).mp
      ((hasSum_geometric_of_norm_lt_one (hr z hz)).congr_fun fun k ↦ hcomp z k),
    fun z hz ↦ (hinj.summable_iff fun n hn ↦ by rw [hzero z n hn, norm_zero]).mp
      ((summable_geometric_of_lt_one (norm_nonneg _) (hr z hz)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hcomp z k, norm_pow])⟩

end Helpers

/-! ### 2. Square-Point Moonshine Identity (Conjecture 1(b)) -/

section SquarePoint

/-- Real rational parameterization `jSqParam z = 64 * (3 + z)^3 / (1 - z)^2` for the square
boundary ray on `z ∈ (0, 1)`. -/
def jSqParam (z : ℝ) : ℝ := 64 * (3 + z) ^ 3 / (1 - z) ^ 2

/-- Definitional unfolding of `jSqParam`. -/
theorem jSqParam_def (z : ℝ) : jSqParam z = 64 * (3 + z) ^ 3 / (1 - z) ^ 2 := by rfl

/-- Derivative formula for `jSqParam` on `(0, 1)`. -/
theorem hasDerivAt_jSqParam {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt jSqParam (64 * (3 + z) ^ 2 * (9 - z) / (1 - z) ^ 3) z := by
  have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have h3 : HasDerivAt (fun t : ℝ ↦ 3 + t) 1 z := by
    simpa using (hasDerivAt_id z).const_add (3 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
  have hnum : HasDerivAt (fun t : ℝ ↦ 64 * (3 + t) ^ 3) (192 * (3 + z) ^ 2) z :=
    ((h3.pow 3).const_mul (64 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - z)) z :=
    (h1.pow 2).congr_deriv (by ring)
  rw [show jSqParam = fun t : ℝ ↦ 64 * (3 + t) ^ 3 / (1 - t) ^ 2 from funext jSqParam_def]
  refine (hnum.div hden (pow_ne_zero 2 h1z)).congr_deriv ?_; field_simp [h1z]; ring

/-- The derivative of `jSqParam` is strictly positive on `(0, 1)`. -/
theorem deriv_jSqParam_pos {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < deriv jSqParam z := by
  rw [(hasDerivAt_jSqParam hz).deriv]
  have h3z : 0 < 3 + z := by linarith [hz.1]
  have h9z : 0 < 9 - z := by linarith [hz.2]
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  positivity

/-- `jSqParam` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_jSqParam : StrictMonoOn jSqParam (Set.Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ hz ↦ (hasDerivAt_jSqParam hz).continuousAt.continuousWithinAt)
    (fun _ hz ↦ deriv_jSqParam_pos (by rwa [interior_Ioo] at hz))

/-- `jSqParam` is real-analytic on `(0, 1)`. -/
theorem analyticOnNhd_jSqParam : AnalyticOnNhd ℝ jSqParam (Set.Ioo 0 1) := fun z hz ↦ by
  have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  rw [show jSqParam = fun t : ℝ ↦ 64 * (3 + t) ^ 3 / (1 - t) ^ 2 from funext jSqParam_def]
  fun_prop (disch := exact pow_ne_zero 2 h1z)

/-- Right-hand boundary limit `jSqParam z → 1728` as `z → 0⁺`. -/
theorem tendsto_jSqParam_zero_right :
    Tendsto jSqParam (nhdsWithin 0 (Set.Ioi 0)) (nhds 1728) := by
  have hc : ContinuousAt jSqParam 0 := by
    rw [show jSqParam = fun t : ℝ ↦ 64 * (3 + t) ^ 3 / (1 - t) ^ 2 from funext jSqParam_def]
    fun_prop (disch := norm_num)
  have h0 : jSqParam 0 = 1728 := by rw [jSqParam_def]; norm_num
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [h0] at ht

/-- Left-hand boundary limit `jSqParam z → +∞` as `z → 1⁻`. -/
theorem tendsto_jSqParam_one_left :
    Tendsto jSqParam (nhdsWithin 1 (Set.Iio 1)) atTop := by
  have hnum : Tendsto (fun z : ℝ ↦ 64 * (3 + z) ^ 3) (nhdsWithin 1 (Set.Iio 1)) (nhds 4096) := by
    have hc : ContinuousAt (fun z : ℝ ↦ 64 * (3 + z) ^ 3) 1 := by fun_prop
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rwa [show (64 : ℝ) * (3 + 1) ^ 3 = 4096 by norm_num] at ht
  have hden0 : Tendsto (fun z : ℝ ↦ (1 - z) ^ 2) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < 1)
      exact sq_pos_of_pos (sub_pos.mpr hz)⟩
    have hc : ContinuousAt (fun z : ℝ ↦ (1 - z) ^ 2) 1 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  refine (hnum.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hden0)).congr fun z ↦ ?_
  change 64 * (3 + z) ^ 3 * ((1 - z) ^ 2)⁻¹ = jSqParam z; rw [jSqParam_def, div_eq_mul_inv]

/-- Image identity `jSqParam '' (0, 1) = (1728, ∞)`. -/
theorem image_jSqParam_Ioo : jSqParam '' Set.Ioo 0 1 = Set.Ioi 1728 := by
  ext v; constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 : jSqParam 0 = 1728 := by rw [jSqParam_def]; norm_num
    have hmono : StrictMonoOn jSqParam (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (fun x hx ↦ ?_)
        (fun _ hx ↦ deriv_jSqParam_pos (by rwa [interior_Ico] at hx))
      have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      rw [show jSqParam = fun t : ℝ ↦ 64 * (3 + t) ^ 3 / (1 - t) ^ 2 from funext jSqParam_def]
      have hd : ContinuousAt (fun t : ℝ ↦ 1 - t) x := continuousAt_const.sub continuousAt_id
      exact (ContinuousAt.div (by fun_prop) (hd.pow 2) (pow_ne_zero 2 h1x)).continuousWithinAt
    rw [← h0]; exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨hz.1.le, hz.2⟩ hz.1
  · intro hv
    obtain ⟨a, ha_lt, ha_mem⟩ :=
      ((tendsto_jSqParam_zero_right.eventually (Iio_mem_nhds hv)).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨b, hb_gt, hb_mem⟩ :=
      ((tendsto_jSqParam_one_left.eventually (eventually_gt_atTop v)).and
        (Ioo_mem_nhdsLT (a := a) ha_mem.2)).exists
    have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun _ hx ↦
      ⟨lt_of_lt_of_le ha_mem.1 hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩
    obtain ⟨z, hz_mem, hzv⟩ := intermediate_value_Icc hb_mem.1.le
      (fun _ hx ↦ (hasDerivAt_jSqParam (hsub hx)).continuousAt.continuousWithinAt)
      ⟨ha_lt.le, hb_gt.le⟩
    exact ⟨z, hsub hz_mem, hzv⟩

private lemma E₄SqRay_eq_ordinaryHypergeometric_all {y : ℝ} (hy : 1 < y) :
    E₄SqRay y = (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / jSqRay y)) ^ 4 := by
  obtain ⟨Y₀, _, hY₀⟩ := exists_gt_E₄SqRay_eq_ordinaryHypergeometric
  let RHS : ℝ → ℝ := fun t ↦
    (ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (1728 / jSqRay t)) ^ 4
  have hRHS_an : AnalyticOnNhd ℝ RHS (Set.Ioi 1) := fun t ht ↦ by
    have hjt : 1728 < jSqRay t := jSqRay_gt ht
    have harg_an : AnalyticAt ℝ (fun s ↦ 1728 / jSqRay s) t :=
      analyticAt_const.div (analyticOnNhd_jSqRay t ht) (by linarith)
    have harg_abs : |1728 / jSqRay t| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; exact hjt
    exact ((analyticAt_ordinaryHypergeometric_real (1 / 12) (5 / 12) 1 harg_abs).comp
      (f := fun s ↦ 1728 / jSqRay s) harg_an).pow 4
  have hY : Y₀ + 1 ∈ Set.Ioi (1 : ℝ) := by change 1 < Y₀ + 1; linarith
  have hev : E₄SqRay =ᶠ[𝓝 (Y₀ + 1)] RHS := by
    filter_upwards [isOpen_Ioi.mem_nhds (show Y₀ < Y₀ + 1 by linarith)] with t ht
    exact (hY₀ t ht).2
  exact analyticOnNhd_E₄SqRay.eqOn_of_preconnected_of_eventuallyEq hRHS_an
    (convex_Ioi (1 : ℝ)).isPreconnected hY hev hy

private def zSqOfY (y : ℝ) : ℝ :=
  if hy : 1 < y then
    Classical.choose ((image_jSqParam_Ioo.symm ▸ (jSqRay_gt hy : jSqRay y ∈ Set.Ioi 1728)
      : jSqRay y ∈ jSqParam '' Set.Ioo 0 1))
  else 0

private lemma zSqOfY_spec {y : ℝ} (hy : 1 < y) :
    zSqOfY y ∈ Set.Ioo (0 : ℝ) 1 ∧ jSqParam (zSqOfY y) = jSqRay y := by
  have h := Classical.choose_spec
    (image_jSqParam_Ioo.symm ▸ (jSqRay_gt hy : jSqRay y ∈ Set.Ioi 1728)
      : jSqRay y ∈ jSqParam '' Set.Ioo 0 1)
  simpa [zSqOfY, hy] using h

private lemma analyticAt_zSqOfY {y : ℝ} (hy : 1 < y) : AnalyticAt ℝ zSqOfY y :=
  inv_of_injOn_analytic isOpen_Ioi isOpen_Ioo hy
    (fun _ ht ↦ (zSqOfY_spec ht).1) (fun _ ht ↦ (zSqOfY_spec ht).2)
    strictMonoOn_jSqParam.injOn (analyticOnNhd_jSqParam _ (zSqOfY_spec hy).1)
    (deriv_jSqParam_pos (zSqOfY_spec hy).1).ne' (analyticOnNhd_jSqRay y hy)

private lemma tendsto_zSqOfY_one_right :
    Tendsto zSqOfY (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    eventually_nhdsWithin_of_forall fun _ hy1 ↦ (zSqOfY_spec hy1).1.1⟩
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hδ_gt : 1728 < jSqParam δ := by
    have : jSqParam δ ∈ Set.Ioi 1728 := image_jSqParam_Ioo ▸ ⟨δ, hδ_mem, rfl⟩; exact this
  filter_upwards [tendsto_jSqRay_one_right.eventually (Iio_mem_nhds hδ_gt),
    self_mem_nhdsWithin] with y hy_lt (hy1 : 1 < y)
  obtain ⟨hz_mem, hz_eq⟩ := zSqOfY_spec hy1
  have hz_lt : zSqOfY y < δ := by
    by_contra! hle
    have := strictMonoOn_jSqParam.monotoneOn hδ_mem hz_mem hle; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hz_mem.1]
  exact lt_of_lt_of_le hz_lt (le_trans (min_le_left _ _) (by linarith))

private lemma hasDerivAt_zSqOfY {y : ℝ} (hy : 1 < y) :
    HasDerivAt zSqOfY
      (Real.pi * Real.sqrt (zSqOfY y) * (1 - zSqOfY y) * sqYPlus (zSqOfY y) ^ 2) y := by
  obtain ⟨hz, hjeq⟩ := zSqOfY_spec hy; set z : ℝ := zSqOfY y
  have hy0 : 0 < y := zero_lt_one.trans hy; have hz0 : 0 < z := hz.1
  have h3z : 0 < 3 + z := by linarith
  have h9z : 0 < 9 - z := by linarith [hz.2]
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2; have hYp : 0 < sqYPlus z := sqYPlus_pos hz
  have hE4_pos : 0 < E₄SqRay y := by simpa [E₄SqRay_of_pos hy0] using E₄_sqRay_re_pos hy
  have hE6_pos : 0 < E₆SqRay y := by simpa [E₆SqRay_of_pos hy0] using E₆_sqRay_re_pos hy
  have harg : 1728 / jSqRay y = sqFrickeArg z := by
    rw [← hjeq, jSqParam_def, sqFrickeArg_def]; field_simp [h3z.ne', h1z.ne']; ring
  have hE4_eq : E₄SqRay y = ((3 + z) / 4) * sqYPlus z ^ 4 := by
    rw [E₄SqRay_eq_ordinaryHypergeometric_all hy, harg, sqFrickeArg_def,
      ordinaryHypergeometric_fricke_sq hz, mul_pow, ← sqYPlus_def]
    have hrpow : (((3 + z) / 4) ^ ((1 : ℝ) / 4)) ^ 4 = (3 + z) / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hrpow]
  have hratio_sq : (E₆SqRay y / E₄SqRay y) ^ 2 =
      ((1 / 2 : ℝ) * Real.sqrt z * (9 - z) / (3 + z) * sqYPlus z ^ 2) ^ 2 := by
    have hrel := E₆SqRay_sq_div_E₄SqRay_cube hy
    rw [harg, one_sub_sqFrickeArg h3z.ne'] at hrel
    have h64 : E₆SqRay y ^ 2 / E₄SqRay y ^ 2 = E₄SqRay y * (E₆SqRay y ^ 2 / E₄SqRay y ^ 3) := by
      field_simp [hE4_pos.ne']
    rw [div_pow, h64, hrel, hE4_eq]
    have h_lhs : ((3 + z) / 4 * sqYPlus z ^ 4) * (z * (9 - z) ^ 2 / (3 + z) ^ 3) =
        z * (9 - z) ^ 2 * sqYPlus z ^ 4 / (4 * (3 + z) ^ 2) := by field_simp [h3z.ne']
    have h_rhs : ((1 / 2 : ℝ) * Real.sqrt z * (9 - z) / (3 + z) * sqYPlus z ^ 2) ^ 2 =
        Real.sqrt z ^ 2 * (9 - z) ^ 2 * sqYPlus z ^ 4 / (4 * (3 + z) ^ 2) := by
      field_simp [h3z.ne']; ring
    rw [h_lhs, h_rhs, Real.sq_sqrt hz0.le]
  have hratio : E₆SqRay y / E₄SqRay y =
      (1 / 2 : ℝ) * Real.sqrt z * (9 - z) / (3 + z) * sqYPlus z ^ 2 :=
    (sq_eq_sq₀ (div_pos hE6_pos hE4_pos).le (by positivity)).mp hratio_sq
  have hcomp_ev : (fun t ↦ jSqParam (zSqOfY t)) =ᶠ[𝓝 y] jSqRay := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht using (zSqOfY_spec ht).2
  refine (hasDerivAt_of_comp_eq hcomp_ev (analyticAt_zSqOfY hy) (hasDerivAt_jSqParam hz)
    (by positivity) (hasDerivAt_jSqRay hy)).congr_deriv ?_
  change 2 * Real.pi * (E₆SqRay y / E₄SqRay y) * jSqRay y /
    (64 * (3 + z) ^ 2 * (9 - z) / (1 - z) ^ 3) =
    Real.pi * Real.sqrt z * (1 - z) * sqYPlus z ^ 2
  rw [hratio, ← hjeq, jSqParam_def]; field_simp [h3z.ne', h9z.ne', h1z.ne']

private lemma sqYMinus_div_sqYPlus_zSqOfY {y : ℝ} (hy : 1 < y) :
    sqYMinus (zSqOfY y) / sqYPlus (zSqOfY y) = y := by
  let F : ℝ → ℝ := fun t ↦ sqYMinus (zSqOfY t) / sqYPlus (zSqOfY t) - t
  have hF_deriv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt F 0 t := fun t ht ↦ by
    have hz := (zSqOfY_spec ht).1
    refine ((hasDerivAt_sqYMinus_div_sqYPlus hz).comp t (hasDerivAt_zSqOfY ht)
      |>.sub (hasDerivAt_id t)).congr_deriv ?_
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hz.1).ne', (sub_pos.mpr hz.2).ne',
      (sqYPlus_pos hz).ne']; ring
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (1 : ℝ)).isPreconnected
    (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hF_deriv t ht).deriv)
  have hlim : Tendsto F (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h1 := tendsto_sqYMinus_div_sqYPlus_zero.comp tendsto_zSqOfY_one_right
    have h2 : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using h1.sub h2
  have hC0 : C = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hC t ht).symm)) hlim
  have hFy := hC y hy; rw [hC0] at hFy; exact sub_eq_zero.mp hFy

/-- **Square-ray inversion identity**: for every `z ∈ (0, 1)`,
`jSqRay (sqYMinus z / sqYPlus z) = jSqParam z`. -/
theorem jSqRay_sqYMinus_div_sqYPlus {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    jSqRay (sqYMinus z / sqYPlus z) = jSqParam z := by
  have hv : 1728 < jSqParam z := by
    have : jSqParam z ∈ Set.Ioi 1728 := image_jSqParam_Ioo ▸ ⟨z, hz, rfl⟩; exact this
  obtain ⟨a, ha_lt, ha1⟩ :=
    ((tendsto_jSqRay_one_right.eventually (Iio_mem_nhds hv)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hba⟩ :=
    ((tendsto_jSqRay_atTop.eventually (eventually_gt_atTop (jSqParam z))).and
      (eventually_gt_atTop a)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioi (1 : ℝ) := fun _ ht ↦ lt_of_lt_of_le ha1 ht.1
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hba.le
    (fun _ ht ↦ (hasDerivAt_jSqRay (hsub ht)).continuousAt.continuousWithinAt) ⟨ha_lt.le, hb_gt.le⟩
  have hy1 : 1 < y := hsub hy_mem
  have hz_eq : zSqOfY y = z :=
    strictMonoOn_jSqParam.injOn (zSqOfY_spec hy1).1 hz ((zSqOfY_spec hy1).2.trans hy_eq)
  rw [← hz_eq, sqYMinus_div_sqYPlus_zSqOfY hy1, hz_eq, hy_eq]

private lemma square_moonshine_pos_real {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    gSq (t : ℂ) ≠ 0 ∧ ‖hSq (t : ℂ) / gSq (t : ℂ)‖ < scaleSq ∧
      ∀ hw : ‖hSq (t : ℂ) / gSq (t : ℂ)‖ < scaleSq,
        TauCeti.ModularForm.j (rescaledInvSq (hSq (t : ℂ) / gSq (t : ℂ)) hw) =
          quarticJ (t : ℂ) := by
  set z : ℝ := 4 * t ^ 2
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
  have htn : ‖(t : ℂ)‖ < 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have hg_c : gSq (t : ℂ) = ((sqF1 z : ℝ) : ℂ) := by
    rw [gSq_eq_ordinaryHypergeometric htn, sqF1_def, ofReal_ordinaryHypergeometric']
    push_cast [z]; rfl
  have hsqrtz : Real.sqrt z = 2 * t := by
    rw [show z = (2 * t) ^ 2 by dsimp only [z]; ring, Real.sqrt_sq (by linarith [ht.1])]
  have hh_c : hSq (t : ℂ) = (((sqF2 z / 2 : ℝ) : ℂ)) := by
    rw [hSq_eq_ordinaryHypergeometric htn, sqF2_def, hsqrtz, Complex.ofReal_div,
      Complex.ofReal_mul, ofReal_ordinaryHypergeometric']
    push_cast [z]; ring
  have hF1 : 0 < sqF1 z := sqF1_pos hz; have hF2 : 0 < sqF2 z := sqF2_pos hz
  have hg_ne : gSq (t : ℂ) ≠ 0 := by rw [hg_c]; exact Complex.ofReal_ne_zero.mpr hF1.ne'
  set w : ℝ := (sqF2 z / 2) / (sqF1 z * scaleSq)
  have hratio_c : hSq (t : ℂ) / gSq (t : ℂ) / (scaleSq : ℂ) = (w : ℂ) := by
    rw [hh_c, hg_c, ← Complex.ofReal_div, ← Complex.ofReal_div, div_div]
  have hconn_coeff : sqC2 / sqC1 = -(1 / (2 * scaleSq)) := by
    rw [sqC2_div_sqC1, scaleSq_eq]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne',
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne']; norm_num
  have hC2 : sqC2 = -(1 / (2 * scaleSq)) * sqC1 := by
    rw [← hconn_coeff, div_mul_cancel₀ _ sqC1_pos.ne']
  have hYp_w : sqYPlus z = sqC1 * sqF1 z * (1 - w) := by
    rw [sqYPlus_eq_connection hz, hC2]; dsimp only [w]; field_simp [hF1.ne', scaleSq_pos.ne']; ring
  have hYm_w : sqYMinus z = sqC1 * sqF1 z * (1 + w) := by
    rw [sqYMinus_def, hC2]; dsimp only [w]; field_simp [hF1.ne', scaleSq_pos.ne']; ring
  have hw_pos : 0 < w := div_pos (by positivity) (mul_pos hF1 scaleSq_pos)
  have h1w_pos : 0 < 1 - w := by
    have hYp_pos := sqYPlus_pos hz; rw [hYp_w] at hYp_pos
    exact (mul_pos_iff_of_pos_left (mul_pos sqC1_pos hF1)).mp hYp_pos
  have hw_abs : |w| < 1 := by rw [abs_of_pos hw_pos]; linarith
  have hnorm_lt : ‖hSq (t : ℂ) / gSq (t : ℂ)‖ < scaleSq := by
    have h1 : ‖(hSq (t : ℂ) / gSq (t : ℂ)) / (scaleSq : ℂ)‖ < 1 := by
      rw [hratio_c, Complex.norm_real, Real.norm_eq_abs]; exact hw_abs
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le,
      div_lt_one scaleSq_pos] at h1
  refine ⟨hg_ne, hnorm_lt, fun hw ↦ ?_⟩
  have hquot : sqYMinus z / sqYPlus z = (1 + w) / (1 - w) := by
    rw [hYm_w, hYp_w]; field_simp [sqC1_pos.ne', hF1.ne', h1w_pos.ne']
  have hy_gt1 : 1 < sqYMinus z / sqYPlus z :=
    (one_lt_div (sqYPlus_pos hz)).mpr (sqYMinus_gt_sqYPlus hz)
  have hy_pos : 0 < sqYMinus z / sqYPlus z := zero_lt_one.trans hy_gt1
  have hpt : rescaledInvSq (hSq (t : ℂ) / gSq (t : ℂ)) hw =
      sqRay (sqYMinus z / sqYPlus z) hy_pos := by
    apply UpperHalfPlane.ext; rw [coe_rescaledInvSq, hratio_c, coe_sqRay, hquot]
    simpa [coe_cayleyInv] using cayleyInv_tauSq_ofReal hw_abs
  have hj_eq : TauCeti.ModularForm.j (sqRay (sqYMinus z / sqYPlus z) hy_pos) =
      ((jSqParam z : ℝ) : ℂ) := by
    rw [← jSqRay_sqYMinus_div_sqYPlus hz, jSqRay_of_pos hy_pos]
    exact Complex.ext rfl (j_sqRay_im hy_gt1)
  rw [hpt, hj_eq, jSqParam_def, quarticJ_eq]; push_cast [z]; rfl

/-- **Analytic continuation of the square-point moonshine identity** on any open preconnected
subset `U ⊆ Metric.ball 0 (1 / 2)` containing `0` on which `gSq` does not vanish and
`‖hSq / gSq‖ < scaleSq`. -/
theorem j_rescaledInvSq_hSq_div_gSq_of_preconnected {U : Set ℂ}
    (hU_open : IsOpen U) (hU_pre : IsPreconnected U) (hU_sub : U ⊆ Metric.ball (0 : ℂ) (1 / 2))
    (h0 : (0 : ℂ) ∈ U) (hg : ∀ t ∈ U, gSq t ≠ 0)
    (hnorm : ∀ t ∈ U, ‖hSq t / gSq t‖ < scaleSq) :
    ∀ t (ht : t ∈ U),
      TauCeti.ModularForm.j (rescaledInvSq (hSq t / gSq t) (hnorm t ht)) = quarticJ t := by
  let LHS : ℂ → ℂ := fun t ↦
    TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauSq
      ((hSq t / gSq t) / (scaleSq : ℂ))))
  have hLHS_an : AnalyticOnNhd ℂ LHS U := fun t ht ↦ by
    have htb := hU_sub ht
    have hq_an : AnalyticAt ℂ (fun u ↦ (hSq u / gSq u) / (scaleSq : ℂ)) t :=
      ((analyticOnNhd_hSq t htb).div (analyticOnNhd_gSq t htb) (hg t ht)).div analyticAt_const
        (Complex.ofReal_ne_zero.mpr scaleSq_pos.ne')
    have hlt1 : ‖(hSq t / gSq t) / (scaleSq : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le, div_lt_one scaleSq_pos]
      exact hnorm t ht
    have hne1 : (hSq t / gSq t) / (scaleSq : ℂ) ≠ 1 := fun h ↦ by
      rw [h, norm_one] at hlt1; exact lt_irrefl 1 hlt1
    have hc_an :
        AnalyticAt ℂ (fun u ↦ cayleyInvComplex tauSq ((hSq u / gSq u) / (scaleSq : ℂ))) t :=
      (analyticAt_cayleyInvComplex tauSq hne1).comp (f := fun u ↦ (hSq u / gSq u) / (scaleSq : ℂ))
        hq_an
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex TauCeti.ModularForm.j_mdifferentiable
      (im_cayleyInvComplex_pos tauSq hlt1)).comp
      (f := fun u ↦ cayleyInvComplex tauSq ((hSq u / gSq u) / (scaleSq : ℂ))) hc_an
  have hRHS_an : AnalyticOnNhd ℂ quarticJ U := fun t ht ↦ by
    have htn : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hU_sub ht
    have h4t : ‖4 * t ^ 2‖ < 1 := by rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg t]
    have hden : 1 - 4 * t ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at h4t; exact lt_irrefl 1 h4t
    rw [show quarticJ = fun u : ℂ ↦ 64 * (3 + 4 * u ^ 2) ^ 3 / (1 - 4 * u ^ 2) ^ 2 from
      funext quarticJ_eq]
    fun_prop (disch := exact pow_ne_zero 2 hden)
  obtain ⟨r, hr_pos, _⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), LHS z = quarticJ z := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨V, hV_open, h0V, hVs⟩ := mem_nhdsWithin.mp hs
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set t : ℝ := min (min (r / 2) (δ / 2)) (1 / 4)
    have ht_pos : 0 < t := by positivity
    have ht_half : t < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have ht_δ : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
    refine ⟨(t : ℂ), hVs ⟨hδ_sub ht_δ, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩, ?_⟩
    obtain ⟨_, hnt, hjt⟩ := square_moonshine_pos_real ⟨ht_pos, ht_half⟩
    have hlt1 : ‖(hSq (t : ℂ) / gSq (t : ℂ)) / (scaleSq : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le, div_lt_one scaleSq_pos]
      exact hnt
    have hLHS_eq : LHS (t : ℂ) =
        TauCeti.ModularForm.j (rescaledInvSq (hSq (t : ℂ) / gSq (t : ℂ)) hnt) := by
      dsimp only [LHS]
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauSq hlt1)]
      congr 1; apply UpperHalfPlane.ext; simp [coe_rescaledInvSq]
    rw [hLHS_eq, hjt hnt]
  have heq : Set.EqOn LHS quarticJ U :=
    hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hU_pre h0 hfreq
  intro t ht
  have hlt1 : ‖(hSq t / gSq t) / (scaleSq : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le, div_lt_one scaleSq_pos]
    exact hnorm t ht
  have hLHS_eq : LHS t = TauCeti.ModularForm.j (rescaledInvSq (hSq t / gSq t) (hnorm t ht)) := by
    dsimp only [LHS]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauSq hlt1)]
    congr 1; apply UpperHalfPlane.ext; simp [coe_rescaledInvSq]
  rw [← hLHS_eq, heq ht]

/-- On `Metric.ball 0 (1 / 4)`, `gSq t ≠ 0` and `‖hSq t / gSq t‖ < scaleSq`. -/
theorem gSq_ne_zero_and_norm_lt_scaleSq_of_norm_lt_quarter {t : ℂ} (ht : ‖t‖ < 1 / 4) :
    gSq t ≠ 0 ∧ ‖hSq t / gSq t‖ < scaleSq := by
  have ht_half : ‖t‖ < 1 / 2 := lt_trans ht (by norm_num)
  have h4t : ‖4 * t ^ 2‖ < 1 / 4 := by rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg t]
  have h4t1 : ‖4 * t ^ 2‖ < 1 := lt_trans h4t (by norm_num)
  have hg_sub : ‖gSq t - 1‖ ≤ 1 / 3 := by
    rw [gSq_eq_ordinaryHypergeometric ht_half]
    have h1 := norm_ordinaryHypergeometric_sub_one_le (a := 1 / 4) (c := 1 / 2)
      (by norm_num) (by norm_num) (x := 4 * t ^ 2) h4t1
    have h2 : ‖4 * t ^ 2‖ / (1 - ‖4 * t ^ 2‖) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    simpa using h1.trans h2
  have hg_ge : 2 / 3 ≤ ‖gSq t‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (gSq t); rw [norm_one, norm_sub_rev] at htri; linarith
  have hh_le : ‖hSq t‖ ≤ 1 / 3 := by
    rw [hSq_eq_ordinaryHypergeometric ht_half, norm_mul]
    have h1 := norm_ordinaryHypergeometric_le (a := 3 / 4) (c := 3 / 2)
      (by norm_num) (by norm_num) (x := 4 * t ^ 2) h4t1
    have h2 : 1 / (1 - ‖4 * t ^ 2‖) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : ‖ordinaryHypergeometric (3 / 4 : ℂ) (3 / 4) (3 / 2) (4 * t ^ 2)‖ ≤ 4 / 3 := by
      simpa using h1.trans h2
    nlinarith [norm_nonneg t]
  have hquot : ‖hSq t / gSq t‖ ≤ 1 / 2 := by rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  exact ⟨fun h ↦ by rw [h, norm_zero] at hg_ge; linarith,
    lt_of_le_of_lt hquot (by linarith [one_lt_scaleSq])⟩

/-- **Conjecture 1(b) on an explicit complex open disc**: for every `t : ℂ` with `‖t‖ < 1 / 4`,
`j(s_sq⁻¹(hSq t / gSq t)) = (192 + 256 t²) ((3 + 4 t²) / (1 - 4 t²))²`. -/
theorem square_moonshine_ball {t : ℂ} (ht : ‖t‖ < 1 / 4) :
    TauCeti.ModularForm.j
      (rescaledInvSq (hSq t / gSq t) (gSq_ne_zero_and_norm_lt_scaleSq_of_norm_lt_quarter ht).2) =
      (192 + 256 * t ^ 2) * ((3 + 4 * t ^ 2) / (1 - 4 * t ^ 2)) ^ 2 := by
  have hpre := j_rescaledInvSq_hSq_div_gSq_of_preconnected
    (U := Metric.ball (0 : ℂ) (1 / 4)) Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.ball_subset_ball (by norm_num)) (Metric.mem_ball_self (by norm_num))
    (fun _ hu ↦ (gSq_ne_zero_and_norm_lt_scaleSq_of_norm_lt_quarter
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)).1)
    (fun _ hu ↦ (gSq_ne_zero_and_norm_lt_scaleSq_of_norm_lt_quarter
      (by simpa [Metric.mem_ball, dist_zero_right] using hu)).2)
  have hres := hpre t (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  rw [quarticJ_def] at hres; exact hres

/-- **Conjecture 1(b) on the full real interval `(-1/2, 1/2)`**: for every `t : ℝ` with
`|t| < 1 / 2`, `gSq t ≠ 0`, `‖hSq t / gSq t‖ < scaleSq`, and
`j(s_sq⁻¹(hSq t / gSq t)) = (192 + 256 t²) ((3 + 4 t²) / (1 - 4 t²))²`. -/
theorem square_moonshine_real {t : ℝ} (ht : |t| < 1 / 2) :
    gSq (t : ℂ) ≠ 0 ∧ ‖hSq (t : ℂ) / gSq (t : ℂ)‖ < scaleSq ∧
      ∀ hw : ‖hSq (t : ℂ) / gSq (t : ℂ)‖ < scaleSq,
        TauCeti.ModularForm.j (rescaledInvSq (hSq (t : ℂ) / gSq (t : ℂ)) hw) =
          (192 + 256 * (t : ℂ) ^ 2) * ((3 + 4 * (t : ℂ) ^ 2) / (1 - 4 * (t : ℂ) ^ 2)) ^ 2 := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hmt : -t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨neg_pos.mpr ht_neg, by linarith [abs_lt.mp ht]⟩
    obtain ⟨hg, hn, hj⟩ := square_moonshine_pos_real hmt
    have hdiv : hSq (t : ℂ) / gSq (t : ℂ) = -(hSq ((-t : ℝ) : ℂ) / gSq ((-t : ℝ) : ℂ)) := by
      simp [Complex.ofReal_neg, gSq_neg, hSq_neg, neg_div]
    refine ⟨by simpa [gSq_neg] using hg, by rw [hdiv, norm_neg]; exact hn, fun hw ↦ ?_⟩
    have h1 : (hSq (t : ℂ) / gSq (t : ℂ)) / (scaleSq : ℂ) =
        -((hSq ((-t : ℝ) : ℂ) / gSq ((-t : ℝ) : ℂ)) / (scaleSq : ℂ)) := by rw [hdiv, neg_div]
    have hlt1 : ‖(hSq ((-t : ℝ) : ℂ) / gSq ((-t : ℝ) : ℂ)) / (scaleSq : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le, div_lt_one scaleSq_pos]
      exact hn
    have hpt1 : rescaledInvSq (hSq (t : ℂ) / gSq (t : ℂ)) hw =
        cayleyInv tauSq (-((hSq ((-t : ℝ) : ℂ) / gSq ((-t : ℝ) : ℂ)) / (scaleSq : ℂ)))
          (by simpa using hlt1) := by
      apply UpperHalfPlane.ext; simp [coe_rescaledInvSq, h1]
    have hpt2 : rescaledInvSq (hSq ((-t : ℝ) : ℂ) / gSq ((-t : ℝ) : ℂ)) hn =
        cayleyInv tauSq ((hSq ((-t : ℝ) : ℂ) / gSq ((-t : ℝ) : ℂ)) / (scaleSq : ℂ)) hlt1 := by
      apply UpperHalfPlane.ext; simp [coe_rescaledInvSq]
    rw [hpt1, j_cayleyInv_tauSq_neg hlt1, ← hpt2, hj hn, quarticJ_def]; simp [Complex.ofReal_neg]
  · refine ⟨by simp, by simpa using scaleSq_pos, fun hw ↦ ?_⟩
    have h0 : rescaledInvSq (hSq ((0 : ℝ) : ℂ) / gSq ((0 : ℝ) : ℂ)) hw = tauSq := by
      apply UpperHalfPlane.ext; simp [coe_rescaledInvSq, cayleyInvComplex_def]
    rw [h0, j_tauSq]; norm_num
  · obtain ⟨hg, hn, hj⟩ := square_moonshine_pos_real ⟨ht_pos, (abs_lt.mp ht).2⟩
    exact ⟨hg, hn, fun hw ↦ by simpa [quarticJ_def] using hj hw⟩

/-- **Formal Taylor-coefficient identity for Conjecture 1(b)**: for every `n : ℕ`, the `n`-th
derivative at `0` of `t ↦ j(s_sq⁻¹(hSq t / gSq t))` equals `iteratedDeriv n quarticJ 0`. -/
theorem square_moonshine_iteratedDeriv (n : ℕ) :
    iteratedDeriv n (fun t : ℂ ↦
      TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauSq
        ((hSq t / gSq t) / (scaleSq : ℂ))))) 0 =
      iteratedDeriv n quarticJ 0 := by
  have hev : (fun t : ℂ ↦
      TauCeti.ModularForm.j (UpperHalfPlane.ofComplex (cayleyInvComplex tauSq
        ((hSq t / gSq t) / (scaleSq : ℂ))))) =ᶠ[𝓝 (0 : ℂ)] quarticJ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    have htn : ‖t‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hn := (gSq_ne_zero_and_norm_lt_scaleSq_of_norm_lt_quarter htn).2
    have hlt1 : ‖(hSq t / gSq t) / (scaleSq : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg scaleSq_pos.le, div_lt_one scaleSq_pos]
      exact hn
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (im_cayleyInvComplex_pos tauSq hlt1)]
    have hpt : (⟨cayleyInvComplex tauSq ((hSq t / gSq t) / (scaleSq : ℂ)),
        im_cayleyInvComplex_pos tauSq hlt1⟩ : ℍ) = rescaledInvSq (hSq t / gSq t) hn := by
      apply UpperHalfPlane.ext; simp [coe_rescaledInvSq]
    rw [hpt, square_moonshine_ball htn, quarticJ_def]
  exact hev.iteratedDeriv_eq n

/-- **Integrality of the square-point moonshine Taylor coefficients**: for every `n : ℕ`,
`iteratedDeriv n quarticJ 0 / n!` is an integer. -/
theorem square_moonshine_iteratedDeriv_int (n : ℕ) :
    ∃ m : ℤ, iteratedDeriv n quarticJ 0 / (n.factorial : ℂ) = (m : ℂ) := by
  have hr : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 4), ‖((4 : ℤ) : ℂ) * z ^ 2‖ < 1 := fun z hz ↦ by
    have hzn : ‖z‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul, norm_pow]; norm_num; nlinarith [norm_nonneg z]
  obtain ⟨c3, hc3, hc3a⟩ := int_series_pow_monomial 0 3 (1 / 4)
  obtain ⟨c4, hc4, hc4a⟩ := int_series_pow_monomial 2 4 (1 / 4)
  obtain ⟨cp1, hcp1, hcp1a⟩ := int_series_add hc3 hc4 hc3a hc4a
  obtain ⟨cp2, hcp2, hcp2a⟩ := int_series_mul hcp1 hcp1 hcp1a hcp1a
  obtain ⟨cp3, hcp3, hcp3a⟩ := int_series_mul hcp2 hcp1 hcp2a hcp1a
  obtain ⟨cnum, hcnum, hcnuma⟩ := int_series_const_mul 64 hcp3 hcp3a
  obtain ⟨cg1, hcg1, hcg1a⟩ := int_series_geom_pow 2 (by omega) 4 hr
  obtain ⟨cg2, hcg2, hcg2a⟩ := int_series_mul hcg1 hcg1 hcg1a hcg1a
  obtain ⟨c, hc, _⟩ := int_series_mul hcnum hcg2 hcnuma hcg2a
  refine ⟨c n, iteratedDeriv_div_factorial_int_of_hasSum (by norm_num : (0 : ℝ) < 1 / 4) ?_ n⟩
  intro z hz
  have hval : ((64 : ℤ) : ℂ) *
      ((((3 : ℤ) : ℂ) * z ^ 0 + ((4 : ℤ) : ℂ) * z ^ 2) *
        (((3 : ℤ) : ℂ) * z ^ 0 + ((4 : ℤ) : ℂ) * z ^ 2) *
        (((3 : ℤ) : ℂ) * z ^ 0 + ((4 : ℤ) : ℂ) * z ^ 2)) *
      ((1 - ((4 : ℤ) : ℂ) * z ^ 2)⁻¹ * (1 - ((4 : ℤ) : ℂ) * z ^ 2)⁻¹) = quarticJ z := by
    rw [quarticJ_eq, div_eq_mul_inv, ← inv_pow]; push_cast; ring
  have hcz := hc z hz; rwa [hval] at hcz

end SquarePoint

end Papers.arxiv_2107_12405

end
