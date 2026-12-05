module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.ModeSchrodingerSpectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Order.Filter.Cofinite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform Spectral Gap and Cofinite Mode Growth of $B_{m,l}$

Establishes the explicit uniform positive lower bound $(2 \ell^2 \kappa_{\max})^{-1} \le
\lambda_1(B_{m,l})$ for all Fourier modes $(m, l) \in \mathbb{Z}^2$, the cofinite divergence
$\lambda_1(B_{m,l}) \to +\infty$ as $|(m, l)| \to \infty$, and joint sublevel finiteness of
$\{\lambda_n(B_{m,l})\}_{m,l \in \mathbb{Z},\, n \ge 1}$ for Dall'Ara and Son (*An upper bound
for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real hypersurfaces*,
`arXiv:2110.06704v1`), proved under standard Lean axioms.

## Main declarations

* `tangentAngle`, `hasDerivAt_tangentAngle`, `strictMono_tangentAngle`, `tangentAngle_add_ell`,
  `surjective_tangentAngle`, `q_eq_cos_tangentAngle`, `p_eq_sin_tangentAngle`: Gauss tangent angle
  lift $\vartheta : \mathbb{R} \to \mathbb{R}$ with $\vartheta' = \kappa$,
  $\vartheta(s + \ell) = \vartheta(s) + 2\pi$, and $(q, p) = (\cos \vartheta, \sin \vartheta)$.
* `modeSchrodingerEigval_one_ge_uniform`, `exists_pos_lower_bound_modeSchrodingerEigval_one`:
  uniform spectral gap $(2 \ell^2 \kappa_{\max})^{-1} \le \lambda_1(B_{m,l})$ for all $m, l$.
* `tendsto_modeSchrodingerEigval_one_cofinite`, `finite_modeSchrodingerEigval_le`: cofinite
  divergence $\lambda_1(B_{m,l}) \to +\infty$ and joint sublevel finiteness for $n \ge 1$.

## Source correspondence & errata

`main.tex`, Sections 1--2 (`main.tex:120`, `143`, `306–318`).
Source discrepancies: None.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace Papers.arxiv_2110_06704

private lemma hasDerivAt_intervalIntegral_of_cont {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x ↦ ∫ u in a..x, f u) (f t) t :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt).hasDerivAt

/-! ### Part 1: Gauss tangent angle lift `tangentAngle` -/

/-- Smooth strictly increasing Gauss tangent angle lift `ϑ(s) = arg(γ'(0)) + ∫₀ˢ κ(t) dt`. -/
def tangentAngle (γ : GeneratingCurve) (s : ℝ) : ℝ :=
  Complex.arg (deriv γ.complexCurve 0) + ∫ t in (0 : ℝ)..s, γ.kappa t

theorem tangentAngle_def (γ : GeneratingCurve) :
    tangentAngle γ = fun s ↦ Complex.arg (deriv γ.complexCurve 0) + ∫ t in (0 : ℝ)..s, γ.kappa t :=
  by rfl

theorem tangentAngle_apply (γ : GeneratingCurve) (s : ℝ) :
    tangentAngle γ s = Complex.arg (deriv γ.complexCurve 0) + ∫ t in (0 : ℝ)..s, γ.kappa t := by rfl

@[simp] theorem tangentAngle_zero (γ : GeneratingCurve) :
    tangentAngle γ 0 = Complex.arg (deriv γ.complexCurve 0) := by simp [tangentAngle]

/-- The Gauss tangent angle satisfies `ϑ'(s) = κ(s)`. -/
theorem hasDerivAt_tangentAngle (γ : GeneratingCurve) (s : ℝ) :
    HasDerivAt (tangentAngle γ) (γ.kappa s) s := by
  simpa [tangentAngle_def] using (hasDerivAt_intervalIntegral_of_cont γ.kappa_continuous 0 s)
    |>.const_add (Complex.arg (deriv γ.complexCurve 0))

theorem differentiable_tangentAngle (γ : GeneratingCurve) : Differentiable ℝ (tangentAngle γ) :=
  fun s ↦ (hasDerivAt_tangentAngle γ s).differentiableAt

theorem continuous_tangentAngle (γ : GeneratingCurve) : Continuous (tangentAngle γ) :=
  (differentiable_tangentAngle γ).continuous

/-- Strict monotonicity of `tangentAngle γ` from `κ(s) > 0`. -/
theorem strictMono_tangentAngle (γ : GeneratingCurve) : StrictMono (tangentAngle γ) :=
  strictMono_of_deriv_pos fun s ↦ (hasDerivAt_tangentAngle γ s).deriv.symm ▸ γ.kappa_pos s

/-- Advancing by one full arc-length period `ℓ` increases `tangentAngle γ` by `2π`. -/
theorem tangentAngle_add_ell (γ : GeneratingCurve) (s : ℝ) :
    tangentAngle γ (s + γ.ell) = tangentAngle γ s + 2 * Real.pi := by
  rw [tangentAngle_apply, tangentAngle_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (γ.kappa_continuous.intervalIntegrable 0 s)
    (γ.kappa_continuous.intervalIntegrable s (s + γ.ell)),
    γ.integral_kappa_eq_two_pi_of_shift s, add_assoc]

private lemma tangentAngle_nat_mul_ell (γ : GeneratingCurve) (n : ℕ) :
    tangentAngle γ ((n : ℝ) * γ.ell) = tangentAngle γ 0 + (n : ℝ) * (2 * Real.pi) ∧
      tangentAngle γ (-((n : ℝ) * γ.ell)) = tangentAngle γ 0 - (n : ℝ) * (2 * Real.pi) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub (s : ℝ) : tangentAngle γ (s - γ.ell) = tangentAngle γ s - 2 * Real.pi := by
      have h := tangentAngle_add_ell γ (s - γ.ell); rw [sub_add_cancel] at h; linarith
    refine ⟨?_, ?_⟩
    · rw [show ((n + 1 : ℕ) : ℝ) * γ.ell = (n : ℝ) * γ.ell + γ.ell by push_cast; ring,
        tangentAngle_add_ell, ih.1]; push_cast; ring
    · rw [show -(((n + 1 : ℕ) : ℝ) * γ.ell) = -((n : ℝ) * γ.ell) - γ.ell by push_cast; ring,
        hsub, ih.2]; push_cast; ring

/-- The Gauss tangent angle lift `tangentAngle γ : ℝ → ℝ` is surjective. -/
theorem surjective_tangentAngle (γ : GeneratingCurve) : Function.Surjective (tangentAngle γ) :=
  fun y ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (|y - tangentAngle γ 0| / (2 * Real.pi))
    have hbd : |y - tangentAngle γ 0| ≤ (n : ℝ) * (2 * Real.pi) :=
      ((div_lt_iff₀ Real.two_pi_pos).mp hn).le
    have hle_ab : -((n : ℝ) * γ.ell) ≤ (n : ℝ) * γ.ell := by
      linarith [mul_nonneg (Nat.cast_nonneg n) γ.ell_pos.le]
    have hy : y ∈ Set.Icc (tangentAngle γ (-((n : ℝ) * γ.ell)))
        (tangentAngle γ ((n : ℝ) * γ.ell)) := by
      rw [(tangentAngle_nat_mul_ell γ n).2, (tangentAngle_nat_mul_ell γ n).1]
      rcases abs_le.mp hbd with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle_ab (continuous_tangentAngle γ).continuousOn hy
    exact ⟨s, hs⟩

private lemma deriv_complexCurve_eq_exp_tangentAngle (γ : GeneratingCurve) (s : ℝ) :
    deriv γ.complexCurve s = Complex.exp (Complex.I * (tangentAngle γ s : ℂ)) := by
  let F : ℝ → ℂ :=
    fun t ↦ deriv γ.complexCurve t * Complex.exp (-Complex.I * (tangentAngle γ t : ℂ))
  have hF_d (t : ℝ) : HasDerivAt F 0 t := by
    have hd1 := ((γ.complexCurve_contDiff.deriv' (n := ∞)).differentiable (by simp) t).hasDerivAt
    rw [γ.deriv_deriv_complexCurve t] at hd1
    exact (hd1.mul (((hasDerivAt_tangentAngle γ t).ofReal_comp.const_mul (-Complex.I)).cexp))
      |>.congr_deriv (by ring)
  have hF_c : F s = F 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hF_d t).differentiableAt) (fun t ↦ (hF_d t).deriv) s 0
  have hz0 := Complex.norm_mul_exp_arg_mul_I (deriv γ.complexCurve 0)
  rw [γ.norm_deriv_complexCurve 0, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at hz0
  have hF0 : F 0 = 1 := by
    dsimp only [F]; rw [tangentAngle_zero]; nth_rw 1 [← hz0]; rw [← Complex.exp_add]
    rw [show Complex.I * (Complex.arg (deriv γ.complexCurve 0) : ℂ) +
      -Complex.I * (Complex.arg (deriv γ.complexCurve 0) : ℂ) = 0 by ring, Complex.exp_zero]
  have hmul := congrArg (· * Complex.exp (Complex.I * (tangentAngle γ s : ℂ))) (hF_c.trans hF0)
  dsimp only [F] at hmul; rw [mul_assoc, ← Complex.exp_add] at hmul
  simpa [show -Complex.I * (tangentAngle γ s : ℂ) + Complex.I * (tangentAngle γ s : ℂ) = 0
    by ring] using hmul

/-- First tangent component `q(s) = ξ'(s) = cos(ϑ(s))`. -/
theorem q_eq_cos_tangentAngle (γ : GeneratingCurve) (s : ℝ) :
    γ.q s = Real.cos (tangentAngle γ s) := by
  have h := congrArg Complex.re (deriv_complexCurve_eq_exp_tangentAngle γ s)
  rw [γ.deriv_complexCurve s, mul_comm Complex.I (tangentAngle γ s : ℂ),
    Complex.exp_ofReal_mul_I_re] at h; simpa using h

/-- Second tangent component `p(s) = η'(s) = sin(ϑ(s))`. -/
theorem p_eq_sin_tangentAngle (γ : GeneratingCurve) (s : ℝ) :
    γ.p s = Real.sin (tangentAngle γ s) := by
  have h := congrArg Complex.im (deriv_complexCurve_eq_exp_tangentAngle γ s)
  rw [γ.deriv_complexCurve s, mul_comm Complex.I (tangentAngle γ s : ℂ),
    Complex.exp_ofReal_mul_I_im] at h; simpa using h

/-! ### Part 2: Elementary 1D FTC weighted Poincaré inequality and Laplace kernel bounds -/

private lemma sq_integral_le_sub_mul_integral_sq {p q : ℝ} (hpq : p ≤ q)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in p..q, f t) ^ 2 ≤ (q - p) * ∫ t in p..q, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hpq with rfl | hlt; · simp
  set I : ℝ := ∫ u in p..q, f u; set J : ℝ := ∫ t in p..q, (f t) ^ 2
  have hnn : 0 ≤ ∫ t in p..q, ((q - p) * f t - I) ^ 2 :=
    intervalIntegral.integral_nonneg hpq fun _ _ ↦ sq_nonneg _
  have hi1 : IntervalIntegrable (fun t ↦ (q - p) ^ 2 * (f t) ^ 2) volume p q :=
    (continuous_const.mul (hf.pow 2)).intervalIntegrable p q
  have hi2 : IntervalIntegrable (fun t ↦ (2 * (q - p) * I) * f t) volume p q :=
    (continuous_const.mul hf).intervalIntegrable p q
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume p q :=
    continuous_const.intervalIntegrable p q
  rw [show (fun t ↦ ((q - p) * f t - I) ^ 2) = fun t ↦
      (q - p) ^ 2 * (f t) ^ 2 - (2 * (q - p) * I) * f t + I ^ 2 from funext fun _ ↦ by ring,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  change 0 ≤ (q - p) ^ 2 * J - 2 * (q - p) * I * I + (q - p) * I ^ 2 at hnn
  linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (q - p) * ((q - p) * J - I ^ 2))
    (sub_pos.mpr hlt)]

private lemma norm_sub_sq_le_interval {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (c s : ℝ) :
    (s ≤ c → ‖g s - g c‖ ^ 2 ≤ (c - s) * ∫ t in s..c, ‖deriv g t‖ ^ 2) ∧
      (c ≤ s → ‖g s - g c‖ ^ 2 ≤ (s - c) * ∫ t in c..s, ‖deriv g t‖ ^ 2) := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  refine ⟨fun hsc ↦ ?_, fun hcs ↦ ?_⟩
  · have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hgd t).hasDerivAt)
      (hgc.intervalIntegrable s c)).symm
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (by rw [norm_sub_rev, hftc]; exact intervalIntegral.norm_integral_le_integral_norm hsc) 2)
      |>.trans (sq_integral_le_sub_mul_integral_sq hsc hgc.norm)
  · have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hgd t).hasDerivAt)
      (hgc.intervalIntegrable c s)).symm
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (by rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm hcs) 2)
      |>.trans (sq_integral_le_sub_mul_integral_sq hcs hgc.norm)

private lemma weighted_poincare_ftc {a c b K : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) {w : ℝ → ℝ} (hw : Continuous w) (hw_nonneg : ∀ s, 0 ≤ w s)
    (hW1 : ∀ t ∈ Set.Icc a c, (∫ u in a..t, (c - u) * w u) ≤ K * w t)
    (hW2 : ∀ t ∈ Set.Icc c b, (∫ u in t..b, (u - c) * w u) ≤ K * w t) :
    ∫ s in a..b, ‖g s - g c‖ ^ 2 * w s ≤ K * ∫ t in a..b, ‖deriv g t‖ ^ 2 * w t := by
  have hD_cont : Continuous (fun u ↦ ‖deriv g u‖ ^ 2) := (hg.continuous_deriv le_rfl).norm.pow 2
  have hc1 : Continuous (fun u ↦ (c - u) * w u) := (continuous_const.sub continuous_id).mul hw
  have hc2 : Continuous (fun u ↦ (u - c) * w u) := (continuous_id.sub continuous_const).mul hw
  let W₁ : ℝ → ℝ := fun t ↦ ∫ u in a..t, (c - u) * w u
  let H₁ : ℝ → ℝ := fun t ↦ ∫ u in t..c, ‖deriv g u‖ ^ 2
  have hW₁_d (t : ℝ) : HasDerivAt W₁ ((c - t) * w t) t :=
    hasDerivAt_intervalIntegral_of_cont hc1 a t
  have hH₁_d (t : ℝ) : HasDerivAt H₁ (-‖deriv g t‖ ^ 2) t := by
    rw [show H₁ = fun x ↦ -∫ u in c..x, ‖deriv g u‖ ^ 2 from
      funext fun x ↦ intervalIntegral.integral_symm c x]
    exact (hasDerivAt_intervalIntegral_of_cont hD_cont c t).neg
  have hW₁_cont : Continuous W₁ := continuous_iff_continuousAt.mpr fun t ↦ (hW₁_d t).continuousAt
  have hH₁_cont : Continuous H₁ := continuous_iff_continuousAt.mpr fun t ↦ (hH₁_d t).continuousAt
  have hibp1 : ∫ s in a..c, (c - s) * w s * H₁ s = ∫ t in a..c, W₁ t * ‖deriv g t‖ ^ 2 := by
    have hiA : IntervalIntegrable (fun t ↦ (c - t) * w t * H₁ t) volume a c :=
      (hc1.mul hH₁_cont).intervalIntegrable a c
    have hiB : IntervalIntegrable (fun t ↦ W₁ t * ‖deriv g t‖ ^ 2) volume a c :=
      (hW₁_cont.mul hD_cont).intervalIntegrable a c
    have h0 : ∫ t in a..c, ((c - t) * w t * H₁ t - W₁ t * ‖deriv g t‖ ^ 2) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ ((hW₁_d t).mul (hH₁_d t)).congr_deriv (by ring)) (hiA.sub hiB)]; simp [W₁, H₁]
    rw [intervalIntegral.integral_sub hiA hiB] at h0; exact sub_eq_zero.mp h0
  let W₂ : ℝ → ℝ := fun t ↦ ∫ u in t..b, (u - c) * w u
  let H₂ : ℝ → ℝ := fun t ↦ ∫ u in c..t, ‖deriv g u‖ ^ 2
  have hW₂_d (t : ℝ) : HasDerivAt W₂ (-((t - c) * w t)) t := by
    rw [show W₂ = fun x ↦ -∫ u in b..x, (u - c) * w u from
      funext fun x ↦ intervalIntegral.integral_symm b x]
    exact (hasDerivAt_intervalIntegral_of_cont hc2 b t).neg
  have hH₂_d (t : ℝ) : HasDerivAt H₂ (‖deriv g t‖ ^ 2) t :=
    hasDerivAt_intervalIntegral_of_cont hD_cont c t
  have hW₂_cont : Continuous W₂ := continuous_iff_continuousAt.mpr fun t ↦ (hW₂_d t).continuousAt
  have hH₂_cont : Continuous H₂ := continuous_iff_continuousAt.mpr fun t ↦ (hH₂_d t).continuousAt
  have hibp2 : ∫ s in c..b, (s - c) * w s * H₂ s = ∫ t in c..b, W₂ t * ‖deriv g t‖ ^ 2 := by
    have hiA : IntervalIntegrable (fun t ↦ W₂ t * ‖deriv g t‖ ^ 2) volume c b :=
      (hW₂_cont.mul hD_cont).intervalIntegrable c b
    have hiB : IntervalIntegrable (fun t ↦ (t - c) * w t * H₂ t) volume c b :=
      (hc2.mul hH₂_cont).intervalIntegrable c b
    have h0 : ∫ t in c..b, (W₂ t * ‖deriv g t‖ ^ 2 - (t - c) * w t * H₂ t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ ((hW₂_d t).mul (hH₂_d t)).congr_deriv (by ring)) (hiA.sub hiB)]; simp [W₂, H₂]
    rw [intervalIntegral.integral_sub hiA hiB] at h0; exact (sub_eq_zero.mp h0).symm
  have hcg : Continuous (fun s ↦ ‖g s - g c‖ ^ 2 * w s) :=
    ((hg.continuous.sub continuous_const).norm.pow 2).mul hw
  have hDw : Continuous (fun t ↦ ‖deriv g t‖ ^ 2 * w t) := hD_cont.mul hw
  have hle1 : ∫ s in a..c, ‖g s - g c‖ ^ 2 * w s ≤ K * ∫ t in a..c, ‖deriv g t‖ ^ 2 * w t := by
    have hs1 : ∫ s in a..c, ‖g s - g c‖ ^ 2 * w s ≤ ∫ s in a..c, (c - s) * w s * H₁ s :=
      intervalIntegral.integral_mono_on hac (hcg.intervalIntegrable a c)
        ((hc1.mul hH₁_cont).intervalIntegrable a c) fun s hs ↦ by
        simpa only [H₁, mul_right_comm _ _ (w s)] using
          mul_le_mul_of_nonneg_right ((norm_sub_sq_le_interval hg c s).1 hs.2) (hw_nonneg s)
    have hs2 : ∫ t in a..c, W₁ t * ‖deriv g t‖ ^ 2 ≤ ∫ t in a..c, K * (‖deriv g t‖ ^ 2 * w t) :=
      intervalIntegral.integral_mono_on hac ((hW₁_cont.mul hD_cont).intervalIntegrable a c)
        ((continuous_const.mul hDw).intervalIntegrable a c) fun t ht ↦ by
        simpa only [mul_assoc, mul_comm (w t)] using
          mul_le_mul_of_nonneg_right (hW1 t ht) (sq_nonneg ‖deriv g t‖)
    rw [intervalIntegral.integral_const_mul] at hs2; exact hs1.trans (hibp1.trans_le hs2)
  have hle2 : ∫ s in c..b, ‖g s - g c‖ ^ 2 * w s ≤ K * ∫ t in c..b, ‖deriv g t‖ ^ 2 * w t := by
    have hs1 : ∫ s in c..b, ‖g s - g c‖ ^ 2 * w s ≤ ∫ s in c..b, (s - c) * w s * H₂ s :=
      intervalIntegral.integral_mono_on hcb (hcg.intervalIntegrable c b)
        ((hc2.mul hH₂_cont).intervalIntegrable c b) fun s hs ↦ by
        simpa only [H₂, mul_right_comm _ _ (w s)] using
          mul_le_mul_of_nonneg_right ((norm_sub_sq_le_interval hg c s).2 hs.1) (hw_nonneg s)
    have hs2 : ∫ t in c..b, W₂ t * ‖deriv g t‖ ^ 2 ≤ ∫ t in c..b, K * (‖deriv g t‖ ^ 2 * w t) :=
      intervalIntegral.integral_mono_on hcb ((hW₂_cont.mul hD_cont).intervalIntegrable c b)
        ((continuous_const.mul hDw).intervalIntegrable c b) fun t ht ↦ by
        simpa only [mul_assoc, mul_comm (w t)] using
          mul_le_mul_of_nonneg_right (hW2 t ht) (sq_nonneg ‖deriv g t‖)
    rw [intervalIntegral.integral_const_mul] at hs2; exact hs1.trans (hibp2.trans_le hs2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcg.intervalIntegrable a c)
      (hcg.intervalIntegrable c b),
    ← intervalIntegral.integral_add_adjacent_intervals (hDw.intervalIntegrable a c)
      (hDw.intervalIntegrable c b), mul_add]
  exact add_le_add hle1 hle2

private lemma integral_sub_mul_le_uniform {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {w : ℝ → ℝ} (hw : Continuous w) (hw_nonneg : ∀ s, 0 ≤ w s)
    (hmono : MonotoneOn w (Set.Icc a c)) (hanti : AntitoneOn w (Set.Icc c b)) :
    (∀ t ∈ Set.Icc a c, (∫ u in a..t, (c - u) * w u) ≤ (b - a) ^ 2 * w t) ∧
      (∀ t ∈ Set.Icc c b, (∫ u in t..b, (u - c) * w u) ≤ (b - a) ^ 2 * w t) := by
  have hc1 : Continuous (fun u ↦ (c - u) * w u) := (continuous_const.sub continuous_id).mul hw
  have hc2 : Continuous (fun u ↦ (u - c) * w u) := (continuous_id.sub continuous_const).mul hw
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hle : ∫ u in a..t, (c - u) * w u ≤ ∫ _ in a..t, (b - a) * w t :=
      intervalIntegral.integral_mono_on ht.1 (hc1.intervalIntegrable a t)
        (continuous_const.intervalIntegrable a t) fun u hu ↦
        mul_le_mul (by linarith [hu.1, ht.2]) (hmono ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2)
          (hw_nonneg u) (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (hw_nonneg t))
  · have hle : ∫ u in t..b, (u - c) * w u ≤ ∫ _ in t..b, (b - a) * w t :=
      intervalIntegral.integral_mono_on ht.2 (hc2.intervalIntegrable t b)
        (continuous_const.intervalIntegrable t b) fun u hu ↦
        mul_le_mul (by linarith [hu.2, ht.1]) (hanti ht ⟨ht.1.trans hu.1, hu.2⟩ hu.1)
          (hw_nonneg u) (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (hw_nonneg t))

private lemma integral_sub_mul_exp_le_decay {p q L R δ η : ℝ} {φ φ' : ℝ → ℝ}
    (hpq : p ≤ q) (hL : q - p ≤ L) (hR : 0 ≤ R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hη : 0 ≤ η) (hφ_deriv : ∀ u, HasDerivAt φ (φ' u) u) (hφ'_cont : Continuous φ')
    (hφ'_nonneg : ∀ u ∈ Set.Icc p q, 0 ≤ φ' u)
    (hφ'_ge : ∀ u ∈ Set.Icc p q, δ / 2 ≤ u - p → δ / 2 ≤ q - u → R * η ≤ φ' u)
    {t : ℝ} (ht : t ∈ Set.Icc p q) :
    ∫ u in p..t, (q - u) * Real.exp (2 * φ u) ≤
      (L * δ + (4 + L) * δ ^ 2 + L ^ 2 * Real.exp (-2 * R * δ ^ 2 * η)) * Real.exp (2 * φ t) := by
  have hL0 : 0 ≤ L := by linarith
  have hφ_diff : Differentiable ℝ φ := fun u ↦ (hφ_deriv u).differentiableAt
  have hfun_cont : Continuous (fun u ↦ (q - u) * Real.exp (2 * φ u)) :=
    (continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul hφ_diff.continuous))
  have hφ_mono : MonotoneOn φ (Set.Icc p q) :=
    monotoneOn_of_deriv_nonneg (convex_Icc p q) hφ_diff.continuous.continuousOn
      hφ_diff.differentiableOn fun u hu ↦
      (hφ_deriv u).deriv.symm ▸ hφ'_nonneg u (interior_subset hu)
  have hw_mono : MonotoneOn (fun u ↦ Real.exp (2 * φ u)) (Set.Icc p q) := fun x hx y hy hxy ↦
    Real.exp_le_exp.mpr (by linarith [hφ_mono hx hy hxy])
  have hconst_bd (x y C : ℝ) (hxy : x ≤ y)
      (hpt : ∀ u ∈ Set.Icc x y, (q - u) * Real.exp (2 * φ u) ≤ C) :
      ∫ u in x..y, (q - u) * Real.exp (2 * φ u) ≤ (y - x) * C := by
    have hle : ∫ u in x..y, (q - u) * Real.exp (2 * φ u) ≤ ∫ _ in x..y, C :=
      intervalIntegral.integral_mono_on hxy (hfun_cont.intervalIntegrable x y)
        (continuous_const.intervalIntegrable x y) hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hφ_growth (x y : ℝ) (hpx : p ≤ x) (hxy : x ≤ y) (hyq : y ≤ q)
      (hsub : ∀ u ∈ Set.Icc x y, δ / 2 ≤ u - p ∧ δ / 2 ≤ q - u) :
      (y - x) * (R * η) ≤ φ y - φ x := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hφ_deriv u) (hφ'_cont.intervalIntegrable x y)]
    have hle : (∫ _ in x..y, R * η) ≤ ∫ u in x..y, φ' u :=
      intervalIntegral.integral_mono_on hxy (continuous_const.intervalIntegrable x y)
        (hφ'_cont.intervalIntegrable x y) fun u hu ↦
        hφ'_ge u ⟨hpx.trans hu.1, hu.2.trans hyq⟩ (hsub u hu).1 (hsub u hu).2
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hwt_nn : 0 ≤ Real.exp (2 * φ t) := (Real.exp_pos _).le
  have hδ_sq : δ ^ 2 ≤ δ / 2 := by nlinarith
  obtain ⟨hK1, hLd2, h4d2, hK3⟩ : 0 ≤ L * δ ∧ 0 ≤ L * δ ^ 2 ∧ 0 ≤ 4 * δ ^ 2 ∧
      0 ≤ L ^ 2 * Real.exp (-2 * R * δ ^ 2 * η) :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hexp_K : (4 + L) * δ ^ 2 = 4 * δ ^ 2 + L * δ ^ 2 := by ring
  have htail (x₀ : ℝ) (hpx : p ≤ x₀) (hxt : x₀ ≤ t) (hgap : R * δ ^ 2 * η ≤ φ t - φ x₀) :
      ∫ u in p..x₀, (q - u) * Real.exp (2 * φ u) ≤
        L ^ 2 * Real.exp (-2 * R * δ ^ 2 * η) * Real.exp (2 * φ t) := by
    refine (hconst_bd p x₀ (L * (Real.exp (-2 * R * δ ^ 2 * η) * Real.exp (2 * φ t))) hpx
      fun u hu ↦ ?_).trans ?_
    · have hφu := hφ_mono ⟨hu.1, hu.2.trans (hxt.trans ht.2)⟩ ⟨hpx, hxt.trans ht.2⟩ hu.2
      exact mul_le_mul (by linarith [hu.1])
        (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hL0
    · have hxL : x₀ - p ≤ L := by linarith [ht.2]
      calc
        (x₀ - p) * (L * (Real.exp (-2 * R * δ ^ 2 * η) * Real.exp (2 * φ t)))
          ≤ L * (L * (Real.exp (-2 * R * δ ^ 2 * η) * Real.exp (2 * φ t))) :=
            mul_le_mul_of_nonneg_right hxL (by positivity)
        _ = L ^ 2 * Real.exp (-2 * R * δ ^ 2 * η) * Real.exp (2 * φ t) := by ring
  by_cases h1 : t - p ≤ δ
  · refine (hconst_bd p t (L * Real.exp (2 * φ t)) ht.1 fun u hu ↦
      mul_le_mul (by linarith [hu.1, ht.2]) (hw_mono ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2)
        (Real.exp_pos _).le hL0).trans ?_
    have htl : (t - p) * L ≤ L * δ := by rw [mul_comm L δ]; exact mul_le_mul_of_nonneg_right h1 hL0
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hwt_nn
  · push Not at h1
    by_cases h2 : q - t ≤ δ
    · by_cases h2a : q - 2 * δ ≤ p
      · refine (hconst_bd p t (2 * δ * Real.exp (2 * φ t)) ht.1 fun u hu ↦
          mul_le_mul (by linarith [hu.1, ht.2]) (hw_mono ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2)
            (Real.exp_pos _).le (by positivity)).trans ?_
        have ht2d : (t - p) * (2 * δ) ≤ 4 * δ ^ 2 := by
          rw [show 4 * δ ^ 2 = (2 * δ) * (2 * δ) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hwt_nn
      · push Not at h2a
        have hpm : p ≤ q - 2 * δ := h2a.le
        have hmt : q - 2 * δ ≤ t := by linarith
        have hp2 : ∫ u in (q - 2 * δ)..t, (q - u) * Real.exp (2 * φ u) ≤
            4 * δ ^ 2 * Real.exp (2 * φ t) := by
          have hm2d : (t - (q - 2 * δ)) * (2 * δ) ≤ 4 * δ ^ 2 := by
            rw [show 4 * δ ^ 2 = (2 * δ) * (2 * δ) by ring]
            exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
          refine (hconst_bd (q - 2 * δ) t (2 * δ * Real.exp (2 * φ t)) hmt fun u hu ↦
            mul_le_mul (by linarith [hu.1]) (hw_mono ⟨hpm.trans hu.1, hu.2.trans ht.2⟩ ht hu.2)
              (Real.exp_pos _).le (by positivity)).trans ?_
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm2d hwt_nn
        have hgap : R * δ ^ 2 * η ≤ φ t - φ (q - 2 * δ) := by
          have hg := hφ_growth (q - 3 * δ / 2) (q - δ) (by linarith) (by linarith) (by linarith)
            fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
          rw [show q - δ - (q - 3 * δ / 2) = δ / 2 by ring] at hg
          have h1d : R * δ ^ 2 * η ≤ δ / 2 * (R * η) := by
            rw [show R * δ ^ 2 * η = δ ^ 2 * (R * η) by ring]
            exact mul_le_mul_of_nonneg_right hδ_sq (mul_nonneg hR hη)
          have hm1 := @hφ_mono (q - 2 * δ) ⟨hpm, by linarith⟩ (q - 3 * δ / 2)
            ⟨by linarith, by linarith⟩ (by linarith)
          have hm2 := @hφ_mono (q - δ) ⟨by linarith, by linarith⟩ t ht (by linarith)
          linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hfun_cont.intervalIntegrable p (q - 2 * δ))
          (hfun_cont.intervalIntegrable (q - 2 * δ) t)]
        exact (add_le_add (htail (q - 2 * δ) hpm hmt hgap) hp2).trans
          (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hwt_nn)
    · push Not at h2
      have hpm : p ≤ t - δ ^ 2 := by linarith
      have hmt : t - δ ^ 2 ≤ t := by linarith [sq_nonneg δ]
      have hp2 : ∫ u in (t - δ ^ 2)..t, (q - u) * Real.exp (2 * φ u) ≤
          L * δ ^ 2 * Real.exp (2 * φ t) :=
        (hconst_bd (t - δ ^ 2) t (L * Real.exp (2 * φ t)) hmt fun u hu ↦
          mul_le_mul (by linarith [hu.1, ht.2]) (hw_mono ⟨hpm.trans hu.1, hu.2.trans ht.2⟩ ht hu.2)
            (Real.exp_pos _).le hL0).trans
          (by rw [← mul_assoc, show (t - (t - δ ^ 2)) * L = L * δ ^ 2 by ring])
      have hgap : R * δ ^ 2 * η ≤ φ t - φ (t - δ ^ 2) := by
        have hg := hφ_growth (t - δ ^ 2) t hpm hmt ht.2
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rwa [show (t - (t - δ ^ 2)) * (R * η) = R * δ ^ 2 * η by ring] at hg
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hfun_cont.intervalIntegrable p (t - δ ^ 2)) (hfun_cont.intervalIntegrable (t - δ ^ 2) t)]
      exact (add_le_add (htail (t - δ ^ 2) hpm hmt hgap) hp2).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hwt_nn)

/-! ### Part 3: Polar phase factorization and gauge identity for `λ_1(B_{m,l})` -/

private def modePhase (γ : GeneratingCurve) (m l : ℤ) (s : ℝ) : ℝ :=
  (l : ℝ) * γ.eta s + (m : ℝ) * γ.xi s

private lemma hasDerivAt_modePhase (γ : GeneratingCurve) (m l : ℤ) (s : ℝ) :
    HasDerivAt (modePhase γ m l) ((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) s :=
  ((γ.eta_differentiable s).hasDerivAt.const_mul (l : ℝ)).add
    ((γ.xi_differentiable s).hasDerivAt.const_mul (m : ℝ))

private lemma sin_ge_of_mem_Icc_symm {α θ : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi / 2)
    (h1 : α ≤ θ) (h2 : θ ≤ Real.pi - α) : Real.sin α ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hle | hge
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle h1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma tangentAngle_sub_ge_of_kappa_ge (γ : GeneratingCurve) {κmin : ℝ}
    (hκmin : ∀ s, κmin ≤ γ.kappa s) {x y : ℝ} (hxy : x ≤ y) :
    κmin * (y - x) ≤ tangentAngle γ y - tangentAngle γ x := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_tangentAngle γ s)
    (γ.kappa_continuous.intervalIntegrable x y)]
  have hle : (∫ _ in x..y, κmin) ≤ ∫ s in x..y, γ.kappa s :=
    intervalIntegral.integral_mono_on hxy (continuous_const.intervalIntegrable x y)
      (γ.kappa_continuous.intervalIntegrable x y) fun s _ ↦ hκmin s
  simpa [smul_eq_mul, mul_comm] using hle

private lemma exists_polar_turning_points (γ : GeneratingCurve) {m l : ℤ} (hml : (m, l) ≠ (0, 0)) :
    ∃ a c ψ₀ : ℝ, a < c ∧ c < a + γ.ell ∧
      tangentAngle γ a = -ψ₀ ∧ tangentAngle γ c = Real.pi - ψ₀ ∧
      tangentAngle γ (a + γ.ell) = 2 * Real.pi - ψ₀ ∧
      (∀ s : ℝ, (l : ℝ) * γ.p s + (m : ℝ) * γ.q s =
        Real.sqrt ((l : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.sin (tangentAngle γ s + ψ₀)) ∧
      (∀ s ∈ Set.Icc a c, 0 ≤ (l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ∧
      (∀ s ∈ Set.Icc c (a + γ.ell), (l : ℝ) * γ.p s + (m : ℝ) * γ.q s ≤ 0) := by
  let ζ : ℂ := (l : ℂ) + Complex.I * (m : ℂ)
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ hml (Prod.ext
    (by simpa [ζ] using congrArg Complex.im h0) (by simpa [ζ] using congrArg Complex.re h0))
  have hnorm_ζ : ‖ζ‖ = Real.sqrt ((l : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
    have hsq : ‖ζ‖ ^ 2 = (l : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [ζ, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let ψ₀ : ℝ := Complex.arg ζ
  have hcos : ‖ζ‖ * Real.cos ψ₀ = (l : ℝ) := by
    rw [Complex.cos_arg hζ_ne, show ζ.re = (l : ℝ) by simp [ζ],
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hζ_ne)]
  have hsin : ‖ζ‖ * Real.sin ψ₀ = (m : ℝ) := by
    rw [Complex.sin_arg ζ, show ζ.im = (m : ℝ) by simp [ζ],
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hζ_ne)]
  obtain ⟨a, ha⟩ := surjective_tangentAngle γ (-ψ₀)
  obtain ⟨c, hc⟩ := surjective_tangentAngle γ (Real.pi - ψ₀)
  have hb : tangentAngle γ (a + γ.ell) = 2 * Real.pi - ψ₀ := by rw [tangentAngle_add_ell, ha]; ring
  have hac : a < c := by
    by_contra hle; push Not at hle; linarith [(strictMono_tangentAngle γ).monotone hle, Real.pi_pos]
  have hcb : c < a + γ.ell := by
    by_contra hle; push Not at hle; linarith [(strictMono_tangentAngle γ).monotone hle, Real.pi_pos]
  have hpol (s : ℝ) : (l : ℝ) * γ.p s + (m : ℝ) * γ.q s =
      Real.sqrt ((l : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.sin (tangentAngle γ s + ψ₀) := by
    calc
      (l : ℝ) * γ.p s + (m : ℝ) * γ.q s
        = (‖ζ‖ * Real.cos ψ₀) * Real.sin (tangentAngle γ s) +
            (‖ζ‖ * Real.sin ψ₀) * Real.cos (tangentAngle γ s) := by
          rw [hcos, hsin, p_eq_sin_tangentAngle, q_eq_cos_tangentAngle]
      _ = Real.sqrt ((l : ℝ) ^ 2 + (m : ℝ) ^ 2) * Real.sin (tangentAngle γ s + ψ₀) := by
          rw [hnorm_ζ, Real.sin_add]; ring
  refine ⟨a, c, ψ₀, hac, hcb, ha, hc, hb, hpol, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hpol s]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [(strictMono_tangentAngle γ).monotone hs.1],
       by linarith [(strictMono_tangentAngle γ).monotone hs.2]⟩)
  · rw [hpol s]
    have h0 : 0 ≤ Real.sin (tangentAngle γ s + ψ₀ - Real.pi) := Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [(strictMono_tangentAngle γ).monotone hs.1],
       by linarith [(strictMono_tangentAngle γ).monotone hs.2]⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (by linarith [Real.sin_sub_pi (tangentAngle γ s + ψ₀)])

private lemma exp_neg_sq_mul_exp_two (x : ℝ) : Real.exp (-x) ^ 2 * Real.exp (2 * x) = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, show (2 : ℕ) * -x + 2 * x = 0 by push_cast; ring,
    Real.exp_zero]

private lemma exp_neg_mul_exp_two (x : ℝ) : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by
  rw [← Real.exp_add]; congr 1; ring

private lemma inner_smoothPeriodic1D_eq (γ : GeneratingCurve)
    (u₁ u₂ : SmoothPeriodic1D γ) (a : ℝ) :
    ⟪u₁.toLp, u₂.toLp⟫_ℂ = ∫ s in a..(a + γ.ell),
      (γ.kappa s : ℂ) * (starRingEnd ℂ (u₁.toFun s) * u₂.toFun s) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun s : AddCircle γ.ell ↦
      ⟪(u₁.toLp : AddCircle γ.ell → ℂ) s, (u₂.toLp : AddCircle γ.ell → ℂ) s⟫_ℂ)
        =ᵐ[kappaMeasure γ] fun s ↦ starRingEnd ℂ (u₁.lift s) * u₂.lift s :=
    (u₁.coeFn_toLp.and u₂.coeFn_toLp).mono fun s ⟨h1, h2⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply', h1, h2]
  have hper : Function.Periodic (fun s : ℝ ↦
      (γ.kappa s : ℂ) * (starRingEnd ℂ (u₁.toFun s) * u₂.toFun s)) γ.ell := fun s ↦ by
    simp only [γ.kappa_periodic s, u₁.periodic s, u₂.periodic s]
  rw [integral_congr_ae hae, integral_kappaMeasure, integral_circleLenMeasure_eq_intervalIntegral,
    eq_comm, hper.intervalIntegral_add_eq a 0, zero_add]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simp only [GeneratingCurve.kappaLift_coe, SmoothPeriodic1D.lift_coe, Complex.real_smul]

private lemma eigval_one_gauge_bound (γ : GeneratingCurve) (m l : ℤ)
    {κmax a c K : ℝ} (hκ : ∀ s, γ.kappa s ≤ κmax) (hac : a ≤ c) (hcb : c ≤ a + γ.ell)
    (hW1 : ∀ t ∈ Set.Icc a c, (∫ u in a..t, (c - u) * Real.exp (2 * modePhase γ m l u)) ≤
      K * Real.exp (2 * modePhase γ m l t))
    (hW2 : ∀ t ∈ Set.Icc c (a + γ.ell),
      (∫ u in t..(a + γ.ell), (u - c) * Real.exp (2 * modePhase γ m l u)) ≤
        K * Real.exp (2 * modePhase γ m l t)) :
    1 ≤ 2 * κmax * K * modeSchrodingerEigval γ m l 1 := by
  let v : SmoothPeriodic1D γ := modeSchrodingerEigfun γ m l 1
  let φ : ℝ → ℝ := modePhase γ m l
  let w : ℝ → ℝ := fun s ↦ Real.exp (2 * φ s)
  let g : ℝ → ℂ := fun s ↦ v.toFun s * (Real.exp (-φ s) : ℂ)
  have hg_cd : ContDiff ℝ 1 g := (v.contDiff.of_le (by simp)).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (((contDiff_const.mul γ.eta_contDiff).add (contDiff_const.mul γ.xi_contDiff)).neg))
      |>.of_le (by simp))
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul γ.eta_continuous).add (continuous_const.mul γ.xi_continuous)))
  have hnorm_v : ‖v.toLp‖ = 1 := by
    dsimp only [v]; rw [modeSchrodingerEigfun_toLp]
    exact (modeSchrodingerHilbertBasis γ m l).orthonormal.1 1
  have horth_v : ⟪(expW γ m l).toLp, v.toLp⟫_ℂ = 0 := by
    obtain ⟨C, hC_ne, hC⟩ := modeSchrodingerEigfun_zero_eq_smul_expW γ m l
    rw [modeSchrodingerEigfun_toLp] at hC
    have hb01 := (modeSchrodingerHilbertBasis γ m l).orthonormal.2 (by decide : (0 : ℕ) ≠ 1)
    dsimp only at hb01; rw [hC, inner_smul_left] at hb01; dsimp only [v]
    rw [modeSchrodingerEigfun_toLp]
    exact (mul_eq_zero.mp hb01).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hC_ne)
  have hint_v_sq (x : ℝ) : ∫ s in x..(x + γ.ell), ‖v.toFun s‖ ^ 2 * γ.kappa s = 1 := by
    have h1 : (⟪v.toLp, v.toLp⟫_ℂ).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm_v]; norm_num
    rw [inner_smoothPeriodic1D_eq γ v v x] at h1
    have hpt : (fun s ↦ (γ.kappa s : ℂ) * (starRingEnd ℂ (v.toFun s) * v.toFun s)) =
        fun s ↦ ((‖v.toFun s‖ ^ 2 * γ.kappa s : ℝ) : ℂ) :=
      funext fun s ↦ by rw [Complex.conj_mul']; push_cast; ring
    rw [hpt, intervalIntegral.integral_ofReal, Complex.ofReal_re] at h1; exact h1
  have hint_norm : ∫ s in a..(a + γ.ell), ‖g s‖ ^ 2 * w s * γ.kappa s = 1 := by
    rw [show (fun s ↦ ‖g s‖ ^ 2 * w s * γ.kappa s) = fun s ↦ ‖v.toFun s‖ ^ 2 * γ.kappa s from
      funext fun s ↦ by
        dsimp only [g, w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_pow, mul_assoc (‖v.toFun s‖ ^ 2), exp_neg_sq_mul_exp_two, mul_one], hint_v_sq a]
  have hint_orth : ∫ s in a..(a + γ.ell),
      (starRingEnd ℂ (g c) * g s).re * (w s * γ.kappa s) = 0 := by
    have h0 := horth_v; rw [inner_smoothPeriodic1D_eq γ (expW γ m l) v a] at h0
    have hpt : (fun s ↦ (γ.kappa s : ℂ) * (starRingEnd ℂ ((expW γ m l).toFun s) * v.toFun s)) =
        fun s ↦ g s * ((w s * γ.kappa s : ℝ) : ℂ) := funext fun s ↦ by
      rw [expW_apply, Complex.conj_ofReal]; dsimp only [g, w]
      change (γ.kappa s : ℂ) * ((Real.exp (φ s) : ℂ) * v.toFun s) = _
      rw [← exp_neg_mul_exp_two (φ s)]; push_cast; ring
    rw [hpt] at h0
    have hcontC : Continuous (fun s ↦ starRingEnd ℂ (g c) * (g s * ((w s * γ.kappa s : ℝ) : ℂ))) :=
      continuous_const.mul (hg_cd.continuous.mul
        (Complex.continuous_ofReal.comp (hw_cont.mul γ.kappa_continuous)))
    have hre0 := congrArg (fun z : ℂ ↦ Complex.reCLM z) (show ∫ s in a..(a + γ.ell),
        starRingEnd ℂ (g c) * (g s * ((w s * γ.kappa s : ℝ) : ℂ)) = 0 by
      rw [intervalIntegral.integral_const_mul, h0, mul_zero])
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hcontC.intervalIntegrable a (a + γ.ell)),
      map_zero] at hre0
    rw [← hre0]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp [Complex.reCLM_apply, ← mul_assoc, Complex.mul_re]
  have hle_one : 1 ≤ ∫ s in a..(a + γ.ell), ‖g s - g c‖ ^ 2 * w s * γ.kappa s := by
    have hi1 : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2 * w s * γ.kappa s) volume a (a + γ.ell) :=
      (((hg_cd.continuous.norm.pow 2).mul hw_cont).mul γ.kappa_continuous).intervalIntegrable
        a (a + γ.ell)
    have hi2 : IntervalIntegrable
        (fun s ↦ 2 * ((starRingEnd ℂ (g c) * g s).re * (w s * γ.kappa s))) volume a (a + γ.ell) :=
      (continuous_const.mul ((Complex.continuous_re.comp
        (continuous_const.mul hg_cd.continuous)).mul
          (hw_cont.mul γ.kappa_continuous))).intervalIntegrable a (a + γ.ell)
    have hi3 : IntervalIntegrable (fun s ↦ ‖g c‖ ^ 2 * (w s * γ.kappa s)) volume a (a + γ.ell) :=
      (continuous_const.mul (hw_cont.mul γ.kappa_continuous)).intervalIntegrable a (a + γ.ell)
    rw [show (fun s ↦ ‖g s - g c‖ ^ 2 * w s * γ.kappa s) = fun s ↦ ‖g s‖ ^ 2 * w s * γ.kappa s -
        2 * ((starRingEnd ℂ (g c) * g s).re * (w s * γ.kappa s)) + ‖g c‖ ^ 2 * (w s * γ.kappa s)
      from funext fun s ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]; ring,
      intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, hint_norm, hint_orth, mul_zero, sub_zero]
    have hnn : 0 ≤ ∫ s in a..(a + γ.ell), ‖g c‖ ^ 2 * (w s * γ.kappa s) :=
      intervalIntegral.integral_nonneg (by linarith [γ.ell_pos]) fun s _ ↦
        mul_nonneg (sq_nonneg ‖g c‖) (mul_nonneg (Real.exp_pos (2 * φ s)).le (γ.kappa_pos s).le)
    linarith
  have hderiv_g (s : ℝ) : ‖deriv g s‖ ^ 2 * w s =
      ‖deriv v.toFun s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s‖ ^ 2 := by
    have hdg : HasDerivAt g ((deriv v.toFun s -
        (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s) * (Real.exp (-φ s) : ℂ)) s := by
      refine ((v.differentiable s).hasDerivAt.mul
        ((hasDerivAt_modePhase γ m l s).neg.exp.ofReal_comp)).congr_deriv ?_
      change deriv v.toFun s * (Real.exp (-modePhase γ m l s) : ℂ) + v.toFun s *
        (((Real.exp (-modePhase γ m l s) * -((l : ℝ) * γ.p s + (m : ℝ) * γ.q s)) : ℝ) : ℂ) = _
      dsimp only [φ]; push_cast; ring
    rw [hdg.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, mul_assoc, exp_neg_sq_mul_exp_two, mul_one]
  have hint_deriv : ∫ t in a..(a + γ.ell), ‖deriv g t‖ ^ 2 * w t =
      2 * modeSchrodingerEigval γ m l 1 := by
    have hibp := intervalIntegral_modeSchrodinger_mul_star_c2 γ m l
      (v.contDiff.of_le (by simp)) v.periodic (v.contDiff.of_le (by simp)) v.periodic
    have hLHS : ∫ s in (0 : ℝ)..γ.ell, (γ.kappa s : ℂ) *
        modeSchrodinger γ m l v.toFun s * starRingEnd ℂ (v.toFun s) =
        (modeSchrodingerEigval γ m l 1 : ℂ) := by
      have heig := modeSchrodingerEigfun_modeSchrodinger γ m l 1
      dsimp only [v] at hibp ⊢; rw [heig]
      have hpt : (fun s ↦ (γ.kappa s : ℂ) * ((modeSchrodingerEigval γ m l 1 : ℂ) * v.toFun s) *
          starRingEnd ℂ (v.toFun s)) = fun s ↦ (modeSchrodingerEigval γ m l 1 : ℂ) *
            ((‖v.toFun s‖ ^ 2 * γ.kappa s : ℝ) : ℂ) := funext fun s ↦ by
        have hconj : v.toFun s * starRingEnd ℂ (v.toFun s) = ((‖v.toFun s‖ ^ 2 : ℝ) : ℂ) := by
          simpa using Complex.mul_conj' (v.toFun s)
        rw [show (γ.kappa s : ℂ) * ((modeSchrodingerEigval γ m l 1 : ℂ) * v.toFun s) *
            starRingEnd ℂ (v.toFun s) = (modeSchrodingerEigval γ m l 1 : ℂ) *
            ((v.toFun s * starRingEnd ℂ (v.toFun s)) * (γ.kappa s : ℂ)) by ring,
          hconj, Complex.ofReal_mul]
      dsimp only [v] at hpt
      rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      have hv0 := hint_v_sq 0; rw [zero_add] at hv0; dsimp only [v] at hv0
      rw [hv0, Complex.ofReal_one, mul_one]
    have hRHS : ∫ s in (0 : ℝ)..γ.ell,
        (deriv v.toFun s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s) *
        starRingEnd ℂ
          (deriv v.toFun s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s) =
        ((∫ s in (0 : ℝ)..γ.ell, ‖deriv g s‖ ^ 2 * w s : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      let z : ℂ := deriv v.toFun s - (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s : ℝ) : ℂ) * v.toFun s
      have hconj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.mul_conj' z
      change z * starRingEnd ℂ z = _; rw [hconj]; exact congrArg Complex.ofReal (hderiv_g s).symm
    rw [hLHS, hRHS] at hibp
    have hre := congrArg Complex.re hibp
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    rw [show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num] at hre
    have hper_dg : Function.Periodic (fun t ↦ ‖deriv g t‖ ^ 2 * w t) γ.ell := fun t ↦ by
      dsimp only; rw [hderiv_g (t + γ.ell), hderiv_g t,
        periodic_deriv_complex v.differentiable v.periodic t,
        γ.p_periodic t, γ.q_periodic t, v.periodic t]
    rw [hper_dg.intervalIntegral_add_eq a 0, zero_add]; linarith
  have hκmax_pos : 0 < κmax := (γ.kappa_pos 0).trans_le (hκ 0)
  have hgw_cont : Continuous (fun s ↦ ‖g s - g c‖ ^ 2 * w s) :=
    ((hg_cd.continuous.sub continuous_const).norm.pow 2).mul hw_cont
  have hk_le : ∫ s in a..(a + γ.ell), ‖g s - g c‖ ^ 2 * w s * γ.kappa s ≤
      κmax * ∫ s in a..(a + γ.ell), ‖g s - g c‖ ^ 2 * w s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith [γ.ell_pos])
      ((hgw_cont.mul γ.kappa_continuous).intervalIntegrable a (a + γ.ell))
      ((continuous_const.mul hgw_cont).intervalIntegrable a (a + γ.ell)) fun s _ ↦ by
      simpa only [mul_comm κmax] using mul_le_mul_of_nonneg_left (hκ s)
        (mul_nonneg (sq_nonneg ‖g s - g c‖) (Real.exp_pos (2 * φ s)).le)
  have hcomb := mul_le_mul_of_nonneg_left (weighted_poincare_ftc hac hcb hg_cd hw_cont
    (fun _ ↦ (Real.exp_pos _).le) hW1 hW2) hκmax_pos.le
  rw [hint_deriv] at hcomb; linarith

/-! ### Part 4: Uniform positive spectral gap, cofinite divergence, and sublevel finiteness -/

/-- Explicit uniform positive spectral gap `(2 ℓ² κmax)⁻¹ ≤ λ_1(B_{m,l})` across all Fourier
modes `(m, l) ∈ ℤ²`. -/
theorem modeSchrodingerEigval_one_ge_uniform (γ : GeneratingCurve) {κmax : ℝ}
    (hκ : ∀ s : ℝ, γ.kappa s ≤ κmax) (m l : ℤ) :
    (2 * γ.ell ^ 2 * κmax)⁻¹ ≤ modeSchrodingerEigval γ m l 1 := by
  have hκmax_pos : 0 < κmax := (γ.kappa_pos 0).trans_le (hκ 0)
  have hdenom_pos : 0 < 2 * γ.ell ^ 2 * κmax := by have := γ.ell_pos; positivity
  obtain ⟨a, c, hac, hcb, hnn, hnp⟩ : ∃ a c : ℝ, a ≤ c ∧ c ≤ a + γ.ell ∧
      (∀ s ∈ Set.Icc a c, 0 ≤ (l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ∧
      (∀ s ∈ Set.Icc c (a + γ.ell), (l : ℝ) * γ.p s + (m : ℝ) * γ.q s ≤ 0) := by
    by_cases hml : (m, l) = (0, 0)
    · rcases Prod.mk.inj hml with ⟨rfl, rfl⟩
      exact ⟨0, 0, le_rfl, by linarith [γ.ell_pos], fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · obtain ⟨a, c, -, hac, hcb, -, -, -, -, hnn, hnp⟩ := exists_polar_turning_points γ hml
      exact ⟨a, c, hac.le, hcb.le, hnn, hnp⟩
  let w : ℝ → ℝ := fun s ↦ Real.exp (2 * modePhase γ m l s)
  have hw_cont : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul γ.eta_continuous).add (continuous_const.mul γ.xi_continuous)))
  have hφ_diff : Differentiable ℝ (modePhase γ m l) := fun s ↦
    (hasDerivAt_modePhase γ m l s).differentiableAt
  have hφm := monotoneOn_of_deriv_nonneg (convex_Icc a c) hφ_diff.continuous.continuousOn
    hφ_diff.differentiableOn fun s hs ↦
    (hasDerivAt_modePhase γ m l s).deriv.symm ▸ hnn s (interior_subset hs)
  have hφa := antitoneOn_of_deriv_nonpos (convex_Icc c (a + γ.ell))
    hφ_diff.continuous.continuousOn hφ_diff.differentiableOn fun s hs ↦
    (hasDerivAt_modePhase γ m l s).deriv.symm ▸ hnp s (interior_subset hs)
  obtain ⟨hW1, hW2⟩ := integral_sub_mul_le_uniform hac hcb hw_cont (fun _ ↦ (Real.exp_pos _).le)
    (fun x hx y hy hxy ↦ Real.exp_le_exp.mpr (by linarith [hφm hx hy hxy]))
    (fun x hx y hy hxy ↦ Real.exp_le_exp.mpr (by linarith [hφa hx hy hxy]))
  rw [add_sub_cancel_left] at hW1 hW2
  have h1 := eigval_one_gauge_bound γ m l hκ hac hcb hW1 hW2
  exact (inv_le_iff_one_le_mul₀' hdenom_pos).mpr (by linarith)

/-- Existence of a positive mode-independent lower bound `c₀ > 0` for `λ_1(B_{m,l})`. -/
theorem exists_pos_lower_bound_modeSchrodingerEigval_one (γ : GeneratingCurve) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m l : ℤ, c₀ ≤ modeSchrodingerEigval γ m l 1 := by
  obtain ⟨κmin, κmax, hκmin, hκ⟩ := γ.exists_kappa_bounds
  have hκmax : ∀ s : ℝ, γ.kappa s ≤ κmax := fun s ↦ (hκ (s : AddCircle γ.ell)).2
  have hκmax_pos : 0 < κmax := (hκmin.trans_le (hκ 0).1).trans_le (hκ 0).2
  exact ⟨(2 * γ.ell ^ 2 * κmax)⁻¹, inv_pos.mpr (by have := γ.ell_pos; positivity),
    modeSchrodingerEigval_one_ge_uniform γ hκmax⟩

private lemma finite_int_lattice_sq_le (B : ℝ) :
    {p : ℤ × ℤ | (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ B}.Finite := by
  let N : ℤ := ⌈max B 0⌉₊
  have habs (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk; · simp
    have h1r : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith [sq_abs (k : ℝ)]
  refine ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet).subset fun p hp ↦ ?_
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  have hNB : B ≤ (N : ℝ) := (le_max_left B 0).trans (by exact_mod_cast Nat.le_ceil (max B 0))
  have hp_bd : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ B := hp
  have hp1_r : |(p.1 : ℝ)| ≤ (N : ℝ) := (habs p.1).trans (by nlinarith [sq_nonneg (p.2 : ℝ)])
  have hp2_r : |(p.2 : ℝ)| ≤ (N : ℝ) := (habs p.2).trans (by nlinarith [sq_nonneg (p.1 : ℝ)])
  exact ⟨⟨by exact_mod_cast (abs_le.mp hp1_r).1, by exact_mod_cast (abs_le.mp hp1_r).2⟩,
    ⟨by exact_mod_cast (abs_le.mp hp2_r).1, by exact_mod_cast (abs_le.mp hp2_r).2⟩⟩

/-- Cofinite divergence `λ_1(B_{m,l}) → +∞` as `|(m, l)| → ∞` in `ℤ²`. -/
theorem tendsto_modeSchrodingerEigval_one_cofinite (γ : GeneratingCurve) :
    Tendsto (fun p : ℤ × ℤ ↦ modeSchrodingerEigval γ p.1 p.2 1) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨κmin, κmax, hκmin_pos, hκ⟩ := γ.exists_kappa_bounds
  have hκmin : ∀ s : ℝ, κmin ≤ γ.kappa s := fun s ↦ (hκ (s : AddCircle γ.ell)).1
  have hκmax : ∀ s : ℝ, γ.kappa s ≤ κmax := fun s ↦ (hκ (s : AddCircle γ.ell)).2
  have hκmax_pos : 0 < κmax := (γ.kappa_pos 0).trans_le (hκmax 0)
  have hell_pos := γ.ell_pos
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let ε : ℝ := (2 * κmax * M')⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  let δ : ℝ := min (1 / 2) (min (Real.pi / κmin) (ε / (2 * (2 * γ.ell + 4))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (div_pos Real.pi_pos hκmin_pos)
    (div_pos hε_pos (by positivity)))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_pi : κmin * δ ≤ Real.pi :=
    (le_div_iff₀' hκmin_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_eps : γ.ell * δ + (4 + γ.ell) * δ ^ 2 ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * (2 * γ.ell + 4)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀' (by positivity : 0 < 2 * (2 * γ.ell + 4))).mp hle
    rw [mul_assoc] at h2
    have hsq : (4 + γ.ell) * δ ^ 2 ≤ (4 + γ.ell) * δ :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith [show γ.ell * δ + (4 + γ.ell) * δ = (2 * γ.ell + 4) * δ by ring]
  let α₀ : ℝ := κmin * (δ / 2)
  have hα₀_pos : 0 < α₀ := by positivity
  have hα₀_pi : α₀ ≤ Real.pi / 2 := by dsimp only [α₀]; rw [← mul_div_assoc]; linarith
  let η : ℝ := Real.sin α₀
  have hη_pos : 0 < η :=
    Real.sin_pos_of_pos_of_lt_pi hα₀_pos (lt_of_le_of_lt hα₀_pi (by linarith [Real.pi_pos]))
  let R₀ : ℝ := max 1 (2 * γ.ell ^ 2 / (ε * (2 * δ ^ 2 * η)))
  rw [Filter.eventually_cofinite]
  refine (finite_int_lattice_sq_le (R₀ ^ 2)).subset fun ⟨m, l⟩ hp ↦ ?_
  have hp_lt : modeSchrodingerEigval γ m l 1 < M := not_le.mp hp
  by_contra hgt
  have hgt' : R₀ ^ 2 < (m : ℝ) ^ 2 + (l : ℝ) ^ 2 := not_le.mp hgt
  let R : ℝ := Real.sqrt ((l : ℝ) ^ 2 + (m : ℝ) ^ 2)
  have hR_ge : R₀ ≤ R := by
    have hsq : R₀ ^ 2 < R ^ 2 := by
      dsimp only [R]; rw [Real.sq_sqrt (by positivity), add_comm]; exact hgt'
    by_contra hlt; push Not at hlt
    have hle_sq := pow_le_pow_left₀ (Real.sqrt_nonneg ((l : ℝ) ^ 2 + (m : ℝ) ^ 2)) hlt.le 2
    dsimp only [R] at hsq; linarith
  have hml_ne : (m, l) ≠ (0, 0) := fun h0 ↦ by
    rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; norm_num at hgt'; linarith [sq_nonneg R₀]
  obtain ⟨a, c, ψ₀, hac, hcb, ha, hc, hb, hpol, hnn, hnp⟩ := exists_polar_turning_points γ hml_ne
  let K : ℝ := γ.ell * δ + (4 + γ.ell) * δ ^ 2 + γ.ell ^ 2 * Real.exp (-2 * R * δ ^ 2 * η)
  have hφ'_cont : Continuous (fun u ↦ (l : ℝ) * γ.p u + (m : ℝ) * γ.q u) :=
    (continuous_const.mul γ.p_continuous).add (continuous_const.mul γ.q_continuous)
  have hW1 : ∀ t ∈ Set.Icc a c,
      (∫ u in a..t, (c - u) * Real.exp (2 * modePhase γ m l u)) ≤
        K * Real.exp (2 * modePhase γ m l t) := fun t ht ↦
    integral_sub_mul_exp_le_decay (L := γ.ell) (R := R) hac.le (by linarith)
      (Real.sqrt_nonneg _) hδ_pos hδ_half hη_pos.le (hasDerivAt_modePhase γ m l) hφ'_cont hnn
      (fun u hu hu1 hu2 ↦ by
        rw [hpol u]
        refine mul_le_mul_of_nonneg_left (sin_ge_of_mem_Icc_symm hα₀_pos.le hα₀_pi ?_ ?_)
          (Real.sqrt_nonneg _)
        · linarith [tangentAngle_sub_ge_of_kappa_ge γ hκmin hu.1,
            show α₀ ≤ κmin * (u - a) from mul_le_mul_of_nonneg_left hu1 hκmin_pos.le]
        · linarith [tangentAngle_sub_ge_of_kappa_ge γ hκmin hu.2,
            show α₀ ≤ κmin * (c - u) from mul_le_mul_of_nonneg_left hu2 hκmin_pos.le]) ht
  have hW2 : ∀ t ∈ Set.Icc c (a + γ.ell),
      (∫ u in t..(a + γ.ell), (u - c) * Real.exp (2 * modePhase γ m l u)) ≤
        K * Real.exp (2 * modePhase γ m l t) := fun t ht ↦ by
    let φ₂ : ℝ → ℝ := fun v ↦ modePhase γ m l (c + (a + γ.ell) - v)
    let φ₂' : ℝ → ℝ :=
      fun v ↦ -((l : ℝ) * γ.p (c + (a + γ.ell) - v) + (m : ℝ) * γ.q (c + (a + γ.ell) - v))
    have hφ₂_d (v : ℝ) : HasDerivAt φ₂ (φ₂' v) v :=
      ((hasDerivAt_modePhase γ m l (c + (a + γ.ell) - v)).comp v
        ((hasDerivAt_id' v).const_sub (c + (a + γ.ell)))).congr_deriv (by dsimp only [φ₂']; ring)
    have hφ₂'_nn : ∀ v ∈ Set.Icc c (a + γ.ell), 0 ≤ φ₂' v := fun v hv ↦
      neg_nonneg.mpr (hnp (c + (a + γ.ell) - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    have hφ₂'_ge : ∀ v ∈ Set.Icc c (a + γ.ell), δ / 2 ≤ v - c → δ / 2 ≤ a + γ.ell - v →
        R * η ≤ φ₂' v := fun v hv hv1 hv2 ↦ by
      dsimp only [φ₂']; rw [hpol (c + (a + γ.ell) - v)]
      have hsin_ge : η ≤ -Real.sin (tangentAngle γ (c + (a + γ.ell) - v) + ψ₀) := by
        rw [show -Real.sin (tangentAngle γ (c + (a + γ.ell) - v) + ψ₀) =
            Real.sin (tangentAngle γ (c + (a + γ.ell) - v) + ψ₀ - Real.pi) by
          linarith [Real.sin_sub_pi (tangentAngle γ (c + (a + γ.ell) - v) + ψ₀)]]
        refine sin_ge_of_mem_Icc_symm hα₀_pos.le hα₀_pi ?_ ?_
        · linarith [tangentAngle_sub_ge_of_kappa_ge γ hκmin
              (by linarith [hv.2] : c ≤ c + (a + γ.ell) - v),
            show α₀ ≤ κmin * (c + (a + γ.ell) - v - c) from
              mul_le_mul_of_nonneg_left (by linarith) hκmin_pos.le]
        · linarith [tangentAngle_sub_ge_of_kappa_ge γ hκmin
              (by linarith [hv.1] : c + (a + γ.ell) - v ≤ a + γ.ell),
            show α₀ ≤ κmin * (a + γ.ell - (c + (a + γ.ell) - v)) from
              mul_le_mul_of_nonneg_left (by linarith) hκmin_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hsin_ge (Real.sqrt_nonneg ((l : ℝ) ^ 2 + (m : ℝ) ^ 2))
      rw [mul_neg] at hmul; exact hmul
    have hdec := integral_sub_mul_exp_le_decay (L := γ.ell) (R := R) hcb.le (by linarith)
      (Real.sqrt_nonneg _) hδ_pos hδ_half hη_pos.le hφ₂_d
      ((hφ'_cont.comp (continuous_const.sub continuous_id)).neg) hφ₂'_nn hφ₂'_ge
      (t := c + (a + γ.ell) - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsub := intervalIntegral.integral_comp_sub_left (a := c) (b := c + (a + γ.ell) - t)
      (f := fun u ↦ (u - c) * Real.exp (2 * modePhase γ m l u)) (c + (a + γ.ell))
    have heq1 : c + (a + γ.ell) - (c + (a + γ.ell) - t) = t := by ring
    rw [heq1, show c + (a + γ.ell) - c = a + γ.ell by ring] at hsub
    have hint_eq : (∫ v in c..(c + (a + γ.ell) - t), (a + γ.ell - v) * Real.exp (2 * φ₂ v)) =
        ∫ u in t..(a + γ.ell), (u - c) * Real.exp (2 * modePhase γ m l u) :=
      (intervalIntegral.integral_congr fun v _ ↦ by dsimp only [φ₂]; ring).trans hsub
    have hexp_eq : Real.exp (2 * φ₂ (c + (a + γ.ell) - t)) =
        Real.exp (2 * modePhase γ m l t) := by dsimp only [φ₂]; rw [heq1]
    rwa [hint_eq, hexp_eq] at hdec
  have hg_bd := eigval_one_gauge_bound γ m l hκmax hac.le hcb.le hW1 hW2
  have hexp_eps : γ.ell ^ 2 * Real.exp (-2 * R * δ ^ 2 * η) ≤ ε / 2 := by
    have hR0_val : 2 * γ.ell ^ 2 / (ε * (2 * δ ^ 2 * η)) ≤ R := (le_max_right _ _).trans hR_ge
    have hx_ge : 2 * γ.ell ^ 2 / ε ≤ 2 * R * δ ^ 2 * η := by
      have h1 := (div_le_iff₀ (mul_pos hε_pos (by positivity : 0 < 2 * δ ^ 2 * η))).mp hR0_val
      refine (div_le_iff₀ hε_pos).mpr ?_
      rw [show (2 * R * δ ^ 2 * η) * ε = R * (ε * (2 * δ ^ 2 * η)) by ring]; exact h1
    have hinv : Real.exp (-2 * R * δ ^ 2 * η) ≤ ε / (2 * γ.ell ^ 2) := by
      rw [show -2 * R * δ ^ 2 * η = -(2 * R * δ ^ 2 * η) by ring, Real.exp_neg, ← inv_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * R * δ ^ 2 * η)])
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg γ.ell)
    rwa [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 hell_pos.ne')] at hmul
  have h2K : 2 * κmax * K ≤ (M')⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith : K ≤ ε)
      (by positivity : (0 : ℝ) ≤ 2 * κmax)
    have h2 : 2 * κmax * ε = (M')⁻¹ := by
      dsimp only [ε]; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rwa [h2] at h1
  have hprod : 1 ≤ (M')⁻¹ * modeSchrodingerEigval γ m l 1 :=
    hg_bd.trans (mul_le_mul_of_nonneg_right h2K (modeSchrodingerEigval_nonneg γ m l 1))
  have hM'_le : M' ≤ modeSchrodingerEigval γ m l 1 := by
    have h := mul_le_mul_of_nonneg_left hprod hM'_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hM'_pos.ne', one_mul] at h
  exact hp_lt.not_ge ((le_max_left M 1).trans hM'_le)

/-- Joint sublevel finiteness of positive mode eigenvalues: for every `A : ℝ`,
`{(m, l, n) ∈ ℤ × ℤ × ℕ | 1 ≤ n ∧ λ_n(B_{m,l}) ≤ A}` is finite. -/
theorem finite_modeSchrodingerEigval_le (γ : GeneratingCurve) (A : ℝ) :
    {x : ℤ × ℤ × ℕ | 1 ≤ x.2.2 ∧ modeSchrodingerEigval γ x.1 x.2.1 x.2.2 ≤ A}.Finite := by
  let S : Set (ℤ × ℤ) := {p : ℤ × ℤ | modeSchrodingerEigval γ p.1 p.2 1 ≤ A}
  have hS_fin : S.Finite := by
    have hev := (tendsto_modeSchrodingerEigval_one_cofinite γ).eventually
      (Filter.eventually_gt_atTop A)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun p hp ↦ not_lt.mpr hp
  let T : ℤ × ℤ → Set ℕ := fun p ↦ {n : ℕ | modeSchrodingerEigval γ p.1 p.2 n ≤ A}
  have hT_fin (p : ℤ × ℤ) : (T p).Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp (modeSchrodingerEigval_tendsto γ p.1 p.2) (A + 1))
    refine (Finset.range N).finite_toSet.subset fun n hn ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    by_contra hge
    linarith [hN n (not_lt.mp hge), show modeSchrodingerEigval γ p.1 p.2 n ≤ A from hn]
  have hU_fin : (⋃ p ∈ S, (fun n : ℕ ↦ (p.1, p.2, n)) '' T p).Finite :=
    hS_fin.biUnion fun p _ ↦ (hT_fin p).image _
  refine hU_fin.subset fun ⟨m, l, n⟩ ⟨hn1, hleA⟩ ↦ ?_
  dsimp only at hn1 hleA
  have hpS : (m, l) ∈ S := (modeSchrodingerEigval_monotone γ m l hn1).trans hleA
  exact Set.mem_biUnion hpS ⟨n, hleA, rfl⟩

end Papers.arxiv_2110_06704

end
