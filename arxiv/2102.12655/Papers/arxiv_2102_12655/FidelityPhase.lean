module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.Defs
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fidelity Error, Phase Error, and Projector Distance Bounds

This module proves the core geometric relationships between state fidelity error $f$, phase error
$\theta$, Euclidean distance error $\mathcal{E}$, rank-1 and multi-state projector norm distances,
and mixed-state subspace leakage rates from Changhao Yi and Elizabeth Crosson, *Spectral Analysis
of Product Formulas for Quantum Simulation* (`arXiv:2102.12655`).

## Main results

* `unitary_state_decomposition`: Eq. (2) (`main.tex:58`), decomposing $V|\psi\rangle$ into
  $\sqrt{1 - f} e^{i\theta} U|\psi\rangle + \sqrt{f} U|\psi^\perp\rangle$.
* `euclideanStateError_sq_eq` and `fidelity_phase_euclidean_bounds`: Appendix A and Eq. (4)
  (`main.tex:97`, `main.tex:439-470`), proving
  $f + \theta^2 / 4 \le \mathcal{E}^2 \le 2f + \theta^2$ whenever $\mathcal{E} \le 1/\sqrt{2}$.
* `rankOne_projector_norm_sub_eq`: Eq. (10) and Appendix D (`main.tex:139`, `main.tex:550-564`),
  proving $\|P_x - P_y\| = \sqrt{1 - |\langle x | y \rangle|^2}$.
* `trace_proj_densityMatrix_ge_one_sub_norm_sub_sq` and
  `exists_pureState_trace_proj_eq_one_sub_norm_sub_sq`: Eq. (19) in Appendix D (`main.tex:571`),
  proving $\min_{\rho_a \in \mathcal{H}_A} \mathrm{tr}(P_B \rho_a) = 1 - \|P_A - P_B\|^2$.
* `leakage_rate_le_four_mul_norm_sub_sq`: Appendix D (`main.tex:582-596`), bounding subspace
  leakage $1 - \mathrm{tr}(\widetilde{U}\rho\widetilde{U}^\dagger P) \le 4\|P - \widetilde{P}\|^2$.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

section TrigAndComplex

/-- For `|θ| ≤ π / 4`, `1 - θ^2 / 2 ≤ cos θ ≤ 1 - θ^2 / 4` (Appendix A, `main.tex:451`). -/
theorem cos_bounds_of_abs_le_pi_div_four {θ : ℝ} (hθ : |θ| ≤ Real.pi / 4) :
    1 - θ ^ 2 / 2 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 - θ ^ 2 / 4 := by
  have hlow : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let h : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ deriv h t := by
      intro t ht
      have hd : HasDerivAt h (t - Real.sin t) t := by
        have h1 := Real.hasDerivAt_cos t
        have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
          have hs := (hasDerivAt_pow 2 t).div_const 2
          have hsub := (hasDerivAt_const t (1 : ℝ)).sub hs
          convert hsub using 1
          ring
        convert h1.sub h2 using 1
        ring
      rw [hd.deriv]
      exact sub_nonneg.mpr (Real.sin_le ht)
    have hcont : ContinuousOn h (Set.Ici 0) :=
      (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    have hdiff : DifferentiableOn ℝ h (interior (Set.Ici 0)) := by
      intro t _
      exact (Real.differentiableAt_cos.sub
        ((differentiableAt_const _).sub
          ((differentiableAt_pow 2).div_const 2))).differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht =>
      hderiv t (interior_subset ht)
    have h0 : h 0 ≤ h x := hmono (le_refl 0) hx hx
    have h0val : h 0 = 0 := by simp [h]
    rw [h0val] at h0
    dsimp [h] at h0
    linarith
  have hhigh : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 4 → Real.cos x ≤ 1 - x ^ 2 / 4 := by
    intro x hx hxle
    let g : ℝ → ℝ := fun t => 1 - t ^ 2 / 4 - Real.cos t
    let gp : ℝ → ℝ := fun t => Real.sin t - t / 2
    have hgp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 ≤ deriv gp t := by
      intro t ht
      have hd : HasDerivAt gp (Real.cos t - 1 / 2) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        exact h1.sub h2
      rw [hd.deriv]
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos t :=
        Real.strictAntiOn_cos.antitoneOn ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht.2
      rw [Real.cos_pi_div_four] at hcos_ge
      have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt 2 / 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      linarith
    have hgp_mono : MonotoneOn gp (Set.Icc 0 (Real.pi / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn ?_ fun t ht =>
        hgp_deriv t (interior_subset ht)
      intro t _
      exact (Real.differentiableAt_sin.sub (differentiableAt_id.div_const 2)).differentiableWithinAt
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 ≤ deriv g t := by
      intro t ht
      have hd : HasDerivAt g (gp t) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 4) (-t / 2) t := by
          have hs := (hasDerivAt_pow 2 t).div_const 4
          have hsub := (hasDerivAt_const t (1 : ℝ)).sub hs
          convert hsub using 1
          ring
        convert h1.sub (Real.hasDerivAt_cos t) using 1
        dsimp [gp]
        ring
      rw [hd.deriv]
      have h0 := hgp_mono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ht ht.1
      simpa [gp] using h0
    have hg_mono : MonotoneOn g (Set.Icc 0 (Real.pi / 4)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        ((continuous_const.sub ((continuous_pow 2).div_const 4)).sub
          Real.continuous_cos).continuousOn
        ?_ fun t ht => hg_deriv t (interior_subset ht)
      intro t _
      exact (((differentiableAt_const _).sub
        ((differentiableAt_pow 2).div_const 4)).sub
          Real.differentiableAt_cos).differentiableWithinAt
    have h0 : g 0 ≤ g x := hg_mono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hx, hxle⟩ hx
    have h0val : g 0 = 0 := by simp [g]
    rw [h0val] at h0
    dsimp [g] at h0
    linarith
  have habs_nonneg : 0 ≤ |θ| := abs_nonneg θ
  have h1 := hlow |θ| habs_nonneg
  have h2 := hhigh |θ| habs_nonneg hθ
  rw [sq_abs, Real.cos_abs] at h1 h2
  exact ⟨h1, h2⟩

/-- For `z : ℂ`, `|sin (arg z)| ≤ ‖z - 1‖`. -/
theorem abs_sin_arg_le_norm_sub_one (z : ℂ) : |Real.sin (Complex.arg z)| ≤ ‖z - 1‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpolar : z = (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hre : (z - 1).re = ‖z‖ * Real.cos (Complex.arg z) - 1 := by
      conv_lhs => rw [hpolar]
      simp [Complex.exp_mul_I]
    have him : (z - 1).im = ‖z‖ * Real.sin (Complex.arg z) := by
      conv_lhs => rw [hpolar]
      simp [Complex.exp_mul_I]
    have hsq : ‖z - 1‖ ^ 2 = (‖z‖ - Real.cos (Complex.arg z)) ^ 2 +
        Real.sin (Complex.arg z) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq (Complex.arg z)
      linear_combination (‖z‖ ^ 2 - 1) * hsc
    have hsin_sq : Real.sin (Complex.arg z) ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ - Real.cos (Complex.arg z))]
    nlinarith [abs_nonneg (Real.sin (Complex.arg z)), norm_nonneg (z - 1),
      sq_abs (Real.sin (Complex.arg z))]

/-- If `‖z - 1‖ ≤ 1 / √2`, then `|arg z| ≤ π / 4`. -/
theorem abs_arg_le_pi_div_four_of_norm_sub_one_le {z : ℂ}
    (hz : ‖z - 1‖ ≤ 1 / Real.sqrt 2) : |Complex.arg z| ≤ Real.pi / 4 := by
  have hre_pos : 0 < z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa using Complex.abs_re_le_norm (z - 1)
    have h2 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3 : 1 - z.re ≤ |z.re - 1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have harg_lt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  have hsin : |Real.sin (Complex.arg z)| ≤ 1 / Real.sqrt 2 :=
    (abs_sin_arg_le_norm_sub_one z).trans hz
  have hsin_eq : Real.sin |Complex.arg z| = |Real.sin (Complex.arg z)| := by
    have habs_le : |Complex.arg z| ≤ Real.pi := by linarith [Real.pi_pos]
    by_cases hnonneg : 0 ≤ Complex.arg z
    · have hle_pi : Complex.arg z ≤ Real.pi := by linarith [abs_of_nonneg hnonneg]
      rw [abs_of_nonneg hnonneg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle_pi)]
    · push Not at hnonneg
      rw [abs_of_neg hnonneg, Real.sin_neg]
      have hneg_nonneg : 0 ≤ -Complex.arg z := by linarith
      have hneg_le : -Complex.arg z ≤ Real.pi := by
        rw [abs_of_neg hnonneg] at habs_le
        exact habs_le
      have hsin_nonpos : Real.sin (Complex.arg z) ≤ 0 := by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi hneg_nonneg hneg_le
        rw [Real.sin_neg] at h
        linarith
      rw [abs_of_nonpos hsin_nonpos]
  have hsin_abs : Real.sin |Complex.arg z| ≤ Real.sin (Real.pi / 4) := by
    rw [hsin_eq, Real.sin_pi_div_four]
    have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  by_contra hgt
  push Not at hgt
  have hstrict : Real.sin (Real.pi / 4) < Real.sin |Complex.arg z| :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [abs_nonneg (Complex.arg z), Real.pi_pos], harg_lt.le⟩ hgt
  linarith

/-- If `‖z - 1‖ ≤ 1 / √2`, then `|arg z| ≤ 2 * ‖z - 1‖`. -/
theorem abs_arg_le_two_mul_norm_sub_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / Real.sqrt 2) :
    |Complex.arg z| ≤ 2 * ‖z - 1‖ := by
  have hle := abs_arg_le_pi_div_four_of_norm_sub_one_le hz
  have hcos := (cos_bounds_of_abs_le_pi_div_four hle).2
  have hcos_nonneg : 0 ≤ Real.cos (Complex.arg z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, (abs_le.mp hle).1],
      by linarith [Real.pi_pos, (abs_le.mp hle).2]⟩
  have hsin_sq : Complex.arg z ^ 2 / 4 ≤ Real.sin (Complex.arg z) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (Complex.arg z)
    have h1 : 1 - Real.cos (Complex.arg z) ≥ Complex.arg z ^ 2 / 4 := by linarith
    have h2 : 1 - Real.cos (Complex.arg z) ^ 2 =
        (1 - Real.cos (Complex.arg z)) * (1 + Real.cos (Complex.arg z)) := by ring
    nlinarith
  have hsin_le := abs_sin_arg_le_norm_sub_one z
  have hsq : |Complex.arg z| ^ 2 ≤ (2 * ‖z - 1‖) ^ 2 := by
    rw [sq_abs]
    have h3 : Real.sin (Complex.arg z) ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      rw [← sq_abs (Real.sin (Complex.arg z))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    linarith
  nlinarith [abs_nonneg (Complex.arg z), norm_nonneg (z - 1)]

/-- Elementary square-root bounds on `[0, 1]`: `1 - f ≤ √(1 - f) ≤ 1 - f / 2` (Appendix A,
`main.tex:455`). -/
theorem sqrt_one_sub_bounds {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    1 - f ≤ Real.sqrt (1 - f) ∧ Real.sqrt (1 - f) ≤ 1 - f / 2 := by
  constructor
  · have hsq : (1 - f) ^ 2 ≤ 1 - f := by nlinarith
    calc
      1 - f = Real.sqrt ((1 - f) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (1 - f) := Real.sqrt_le_sqrt hsq
  · have hsq : 1 - f ≤ (1 - f / 2) ^ 2 := by nlinarith
    calc
      Real.sqrt (1 - f) ≤ Real.sqrt ((1 - f / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 - f / 2 := Real.sqrt_sq (by linarith)

end TrigAndComplex

section FidelityAndPhase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eq. (2) (`main.tex:58`): decomposition of `V |ψ⟩` into a component parallel to `U |ψ⟩` with
amplitude `√(1 - f) e^{iθ}` and an orthogonal component `√f U |ψ^⊥⟩`. -/
theorem unitary_state_decomposition {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ∃ ψ_perp : EuclideanSpace ℂ ι,
      inner ℂ ψ ψ_perp = 0 ∧
      ‖ψ_perp‖ ≤ 1 ∧
      (fidelityError U V ψ ≠ 0 → ‖ψ_perp‖ = 1) ∧
      V.toEuclideanLin ψ =
        ((Real.sqrt (1 - fidelityError U V ψ) : ℂ) *
            Complex.exp (Complex.I * (phaseError U V ψ : ℂ))) • U.toEuclideanLin ψ +
        (Real.sqrt (fidelityError U V ψ) : ℂ) • U.toEuclideanLin ψ_perp := by
  set c : ℂ := stateOverlap U V ψ
  set f : ℝ := fidelityError U V ψ
  set θ : ℝ := phaseError U V ψ
  have hf_def : f = 1 - ‖c‖ ^ 2 := fidelityError_eq U V ψ
  have hθ_def : θ = Complex.arg c := phaseError_eq U V ψ
  have hnorm_c : Real.sqrt (1 - f) = ‖c‖ := by
    have h1 : 1 - f = ‖c‖ ^ 2 := by linarith [hf_def]
    rw [h1, Real.sqrt_sq (norm_nonneg c)]
  have hc_polar : ((Real.sqrt (1 - f) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = c := by
    rw [hnorm_c, hθ_def, mul_comm Complex.I (Complex.arg c : ℂ)]
    exact Complex.norm_mul_exp_arg_mul_I c
  have hU_inv' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUs : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  set w : EuclideanSpace ℂ ι := (Uᴴ * V).toEuclideanLin ψ - c • ψ
  have hinner_psi_UV : inner ℂ ψ ((Uᴴ * V).toEuclideanLin ψ) = c := by
    rw [toEuclideanLin_mul]
    have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
    have hb := LinearMap.adjoint_inner_right (A := U.toEuclideanLin) ψ (V.toEuclideanLin ψ)
    rw [← ha] at hb
    rw [hb]
    exact (stateOverlap_eq U V ψ).symm
  have hinner_w : inner ℂ ψ w = 0 := by
    rw [inner_sub_right, hinner_psi_UV, inner_smul_right]
    have hpp : inner ℂ ψ ψ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [hpp, mul_one, sub_self]
  have hnorm_w_sq : ‖w‖ ^ 2 = f := by
    have hUV_norm : ‖(Uᴴ * V).toEuclideanLin ψ‖ = 1 := by
      rw [norm_toEuclideanLin_unitary ((Matrix.unitaryGroup ι ℂ).mul_mem hUs hV), hψ]
    have hexp : ‖w‖ ^ 2 = ‖(Uᴴ * V).toEuclideanLin ψ‖ ^ 2 -
        2 * RCLike.re (inner ℂ ((Uᴴ * V).toEuclideanLin ψ) (c • ψ)) + ‖c • ψ‖ ^ 2 := by
      simpa [w] using norm_sub_sq (𝕜 := ℂ) ((Uᴴ * V).toEuclideanLin ψ) (c • ψ)
    have hcross : inner ℂ ((Uᴴ * V).toEuclideanLin ψ) (c • ψ) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, ← inner_conj_symm ((Uᴴ * V).toEuclideanLin ψ) ψ, hinner_psi_UV,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hexp, hUV_norm, hcross, norm_smul, hψ, mul_one]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, one_pow]
    linarith [hf_def]
  have hnorm_w : ‖w‖ = Real.sqrt f := by
    rw [← hnorm_w_sq, Real.sqrt_sq (norm_nonneg w)]
  have hUw : U.toEuclideanLin w = V.toEuclideanLin ψ - c • U.toEuclideanLin ψ := by
    simp only [w, map_sub, map_smul]
    congr 1
    rw [← toEuclideanLin_mul, ← Matrix.mul_assoc, hU_inv', Matrix.one_mul]
  by_cases hf : f = 0
  · refine ⟨0, by simp, by simp, fun hne => (hne hf).elim, ?_⟩
    have hw0 : w = 0 := norm_eq_zero.mp (by rw [hnorm_w, hf, Real.sqrt_zero])
    rw [hw0, map_zero] at hUw
    rw [hc_polar, hf, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, add_zero]
    exact sub_eq_zero.mp hUw.symm
  · have hf_pos : 0 < f := lt_of_le_of_ne (fidelityError_nonneg hU hV hψ) (Ne.symm hf)
    have hsqrt_pos : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf_pos
    refine ⟨((Real.sqrt f)⁻¹ : ℂ) • w, ?_, ?_, ?_, ?_⟩
    · rw [inner_smul_right, hinner_w, mul_zero]
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        hnorm_w, inv_mul_cancel₀ hsqrt_pos.ne']
    · intro _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        hnorm_w, inv_mul_cancel₀ hsqrt_pos.ne']
    · rw [hc_polar, map_smul, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one, one_smul, hUw, add_sub_cancel]

/-- Appendix A (`main.tex:459`): exact identity `ℰ² = 2 - 2 √(1 - f) cos θ`. -/
theorem euclideanStateError_sq_eq {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    euclideanStateError U V ψ ^ 2 =
      2 - 2 * Real.sqrt (1 - fidelityError U V ψ) * Real.cos (phaseError U V ψ) := by
  set c : ℂ := stateOverlap U V ψ
  have h1 : euclideanStateError U V ψ ^ 2 =
      ‖V.toEuclideanLin ψ‖ ^ 2 -
        2 * RCLike.re (inner ℂ (V.toEuclideanLin ψ) (U.toEuclideanLin ψ)) +
        ‖U.toEuclideanLin ψ‖ ^ 2 := by
    rw [euclideanStateError_eq, map_sub, LinearMap.sub_apply]
    exact norm_sub_sq (𝕜 := ℂ) (V.toEuclideanLin ψ) (U.toEuclideanLin ψ)
  rw [h1, norm_toEuclideanLin_unitary hV, norm_toEuclideanLin_unitary hU, hψ]
  have hre_symm : RCLike.re (inner ℂ (V.toEuclideanLin ψ) (U.toEuclideanLin ψ)) = c.re := by
    have hconj : inner ℂ (V.toEuclideanLin ψ) (U.toEuclideanLin ψ) =
        starRingEnd ℂ (inner ℂ (U.toEuclideanLin ψ) (V.toEuclideanLin ψ)) :=
      (inner_conj_symm (V.toEuclideanLin ψ) (U.toEuclideanLin ψ)).symm
    rw [hconj, ← stateOverlap_eq]
    simp [c]
  rw [hre_symm]
  have hc_re : c.re = Real.sqrt (1 - fidelityError U V ψ) * Real.cos (phaseError U V ψ) := by
    have hnorm : Real.sqrt (1 - fidelityError U V ψ) = ‖c‖ := by
      have hf : 1 - fidelityError U V ψ = ‖c‖ ^ 2 := by linarith [fidelityError_eq U V ψ]
      rw [hf, Real.sqrt_sq (norm_nonneg c)]
    rw [hnorm, phaseError_eq]
    exact (Complex.norm_mul_cos_arg c).symm
  rw [hc_re]
  ring

/-- Appendix A (`main.tex:447`): `‖c - 1‖ ≤ ℰ`. -/
theorem norm_stateOverlap_sub_one_le {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ‖stateOverlap U V ψ - 1‖ ≤ euclideanStateError U V ψ := by
  have hsub : stateOverlap U V ψ - 1 =
      inner ℂ (U.toEuclideanLin ψ) ((V - U).toEuclideanLin ψ) := by
    rw [stateOverlap_eq, map_sub, LinearMap.sub_apply, inner_sub_right]
    congr 1
    rw [inner_self_eq_norm_sq_to_K, norm_toEuclideanLin_unitary hU, hψ]
    simp
  rw [hsub]
  calc
    ‖inner ℂ (U.toEuclideanLin ψ) ((V - U).toEuclideanLin ψ)‖
        ≤ ‖U.toEuclideanLin ψ‖ * ‖(V - U).toEuclideanLin ψ‖ := norm_inner_le_norm _ _
    _ = euclideanStateError U V ψ := by
        rw [norm_toEuclideanLin_unitary hU, hψ, one_mul, ← euclideanStateError_eq]

/-- Appendix A and Eq. (4) (`main.tex:97`, `main.tex:439-470`): whenever `ℰ ≤ 1 / √2`, the
fidelity error `f`, phase error `θ`, and Euclidean state error `ℰ` satisfy
`f + θ² / 4 ≤ ℰ² ≤ 2 f + θ²`. -/
theorem fidelity_phase_euclidean_bounds {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (hE : euclideanStateError U V ψ ≤ 1 / Real.sqrt 2) :
    fidelityError U V ψ + phaseError U V ψ ^ 2 / 4 ≤ euclideanStateError U V ψ ^ 2 ∧
      euclideanStateError U V ψ ^ 2 ≤ 2 * fidelityError U V ψ + phaseError U V ψ ^ 2 := by
  set f := fidelityError U V ψ
  set θ := phaseError U V ψ
  have hf0 : 0 ≤ f := fidelityError_nonneg hU hV hψ
  have hf1 : f ≤ 1 := fidelityError_le_one U V ψ
  have hc_sub : ‖stateOverlap U V ψ - 1‖ ≤ 1 / Real.sqrt 2 :=
    (norm_stateOverlap_sub_one_le hU hψ).trans hE
  have hθ_le : |θ| ≤ Real.pi / 4 := by
    rw [show θ = Complex.arg (stateOverlap U V ψ) from phaseError_eq U V ψ]
    exact abs_arg_le_pi_div_four_of_norm_sub_one_le hc_sub
  have ⟨hcos_lo, hcos_hi⟩ := cos_bounds_of_abs_le_pi_div_four hθ_le
  have ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_one_sub_bounds hf0 hf1
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, (abs_le.mp hθ_le).1],
      by linarith [Real.pi_pos, (abs_le.mp hθ_le).2]⟩
  have h1_sub_f_nonneg : 0 ≤ 1 - f := by linarith
  have h1_sub_f2_nonneg : 0 ≤ 1 - f / 2 := by linarith
  have hE_eq := euclideanStateError_sq_eq hU hV hψ
  rw [hE_eq]
  constructor
  · have hprod : Real.sqrt (1 - f) * Real.cos θ ≤ (1 - f / 2) * (1 - θ ^ 2 / 4) :=
      mul_le_mul hsqrt_hi hcos_hi hcos_nonneg h1_sub_f2_nonneg
    nlinarith [sq_nonneg θ]
  · have hprod : (1 - f) * (1 - θ ^ 2 / 2) ≤ Real.sqrt (1 - f) * Real.cos θ := by
      have h1 : (1 - f) * (1 - θ ^ 2 / 2) ≤ (1 - f) * Real.cos θ :=
        mul_le_mul_of_nonneg_left hcos_lo h1_sub_f_nonneg
      have h2 : (1 - f) * Real.cos θ ≤ Real.sqrt (1 - f) * Real.cos θ :=
        mul_le_mul_of_nonneg_right hsqrt_lo hcos_nonneg
      exact h1.trans h2
    nlinarith [sq_nonneg θ]

/-- Eq. (4) under the operator-norm hypothesis `‖V - U‖ ≤ 1 / √2` (`main.tex:95-99`). -/
theorem fidelity_phase_euclidean_bounds_of_opNorm {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (hΔ : ‖V - U‖ ≤ 1 / Real.sqrt 2) :
    fidelityError U V ψ + phaseError U V ψ ^ 2 / 4 ≤ euclideanStateError U V ψ ^ 2 ∧
      euclideanStateError U V ψ ^ 2 ≤ 2 * fidelityError U V ψ + phaseError U V ψ ^ 2 :=
  fidelity_phase_euclidean_bounds hU hV hψ ((euclideanStateError_le_opNorm U V hψ).trans hΔ)

/-- Unconditional phase error bound in terms of operator norm distance:
`|θ| ≤ (π * √2) * ‖V - U‖` for all unitaries `U, V` and unit states `ψ`. -/
theorem abs_phaseError_le_pi_sqrt_two_mul_opNorm {U V : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    |phaseError U V ψ| ≤ (Real.pi * Real.sqrt 2) * ‖V - U‖ := by
  rw [phaseError_eq]
  by_cases hle : ‖V - U‖ ≤ 1 / Real.sqrt 2
  · have hc : ‖stateOverlap U V ψ - 1‖ ≤ 1 / Real.sqrt 2 :=
      (norm_stateOverlap_sub_one_le hU hψ).trans
        ((euclideanStateError_le_opNorm U V hψ).trans hle)
    have h1 := abs_arg_le_two_mul_norm_sub_one hc
    have h2 : ‖stateOverlap U V ψ - 1‖ ≤ ‖V - U‖ :=
      (norm_stateOverlap_sub_one_le hU hψ).trans (euclideanStateError_le_opNorm U V hψ)
    have hconst : (2 : ℝ) ≤ Real.pi * Real.sqrt 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    calc
      |Complex.arg (stateOverlap U V ψ)| ≤ 2 * ‖stateOverlap U V ψ - 1‖ := h1
      _ ≤ 2 * ‖V - U‖ := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ (Real.pi * Real.sqrt 2) * ‖V - U‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg _)
  · push Not at hle
    have harg : |Complex.arg (stateOverlap U V ψ)| ≤ Real.pi := Complex.abs_arg_le_pi _
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : 1 < Real.sqrt 2 * ‖V - U‖ := (div_lt_iff₀' hsqrt_pos).mp hle
    nlinarith [Real.pi_pos]

end FidelityAndPhase

section ProjectorsAndLeakage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An orthogonal projector `P` corresponds under `Matrix.toEuclideanCLM` to the orthogonal
projection `U.starProjection` onto its range `U = LinearMap.range P.toEuclideanLin`. -/
theorem isOrthoProj_toEuclideanCLM_eq_starProjection {P : Matrix ι ι ℂ} (hP : IsOrthoProj P) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) P = (LinearMap.range P.toEuclideanLin).starProjection := by
  set U : Submodule ℂ (EuclideanSpace ℂ ι) := LinearMap.range P.toEuclideanLin
  ext1 v
  have hmem : P.toEuclideanLin v ∈ U := ⟨v, rfl⟩
  have horth : v - P.toEuclideanLin v ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases hu with ⟨w, rfl⟩
    rw [← inner_toEuclideanLin_hermitian hP.isHermitian, map_sub]
    have hidem : P.toEuclideanLin (P.toEuclideanLin v) = P.toEuclideanLin v := by
      rw [← toEuclideanLin_mul, hP.mul_self]
    rw [hidem, sub_self, inner_zero_right]
  have hv : v = P.toEuclideanLin v + (v - P.toEuclideanLin v) := by abel
  have hproj : U.starProjection v = P.toEuclideanLin v := by
    conv_lhs => rw [hv]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
      (Submodule.starProjection_apply_eq_zero_iff U).mpr horth, add_zero]
  rw [Matrix.toEuclideanCLM_apply, hproj]

/-- For a unit vector `x`, `Matrix.toEuclideanCLM (pureState x) = (ℂ ∙ x).starProjection`. -/
theorem pureState_toEuclideanCLM_eq_starProjection {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState x) = (ℂ ∙ x).starProjection := by
  ext1 v
  have hmem : inner ℂ x v • x ∈ (ℂ ∙ x : Submodule ℂ (EuclideanSpace ℂ ι)) :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have horth : v - inner ℂ x v • x ∈ (ℂ ∙ x : Submodule ℂ (EuclideanSpace ℂ ι))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
    simp
  have hv : v = inner ℂ x v • x + (v - inner ℂ x v • x) := by abel
  have hproj : (ℂ ∙ x : Submodule ℂ (EuclideanSpace ℂ ι)).starProjection v = inner ℂ x v • x := by
    conv_lhs => rw [hv]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
      (Submodule.starProjection_apply_eq_zero_iff (ℂ ∙ x)).mpr horth, add_zero]
  rw [Matrix.toEuclideanCLM_apply, pureState_toEuclideanLin_apply, hproj]

/-- Eq. (10) and Appendix D (`main.tex:139`, `main.tex:550-564`): for any unit vectors `x, y`,
`‖|x⟩⟨x| - |y⟩⟨y|‖ = √(1 - |⟨x, y⟩|²)`. -/
theorem rankOne_projector_norm_sub_eq {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖Cslib.Quantum.pureState x - Cslib.Quantum.pureState y‖ =
      Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) := by
  set Ux : Submodule ℂ (EuclideanSpace ℂ ι) := ℂ ∙ x
  set Uy : Submodule ℂ (EuclideanSpace ℂ ι) := ℂ ∙ y
  have hxne : x ≠ 0 := by intro h; simp [h] at hx
  have hyne : y ≠ 0 := by intro h; simp [h] at hy
  have hPx : Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState x) = Ux.starProjection :=
    pureState_toEuclideanCLM_eq_starProjection hx
  have hPy : Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.pureState y) = Uy.starProjection :=
    pureState_toEuclideanCLM_eq_starProjection hy
  have hrank : Module.finrank ℂ Ux = Module.finrank ℂ Uy := by
    rw [finrank_span_singleton hxne, finrank_span_singleton hyne]
  have hgap : ‖Cslib.Quantum.pureState x - Cslib.Quantum.pureState y‖ =
      ‖Uyᗮ.starProjection ∘L Ux.starProjection‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub, hPx, hPy, ← Submodule.projectionGap_def,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq Ux Uy hrank,
      Submodule.directedProjectionGap_def]
  rw [hgap]
  have hvec_sq : ‖Uyᗮ.starProjection x‖ ^ 2 = 1 - ‖inner ℂ x y‖ ^ 2 := by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x Uy
    have hUy_x : Uy.starProjection x = inner ℂ y x • y := by
      rw [← hPy, Matrix.toEuclideanCLM_apply, pureState_toEuclideanLin_apply]
    rw [hUy_x, norm_smul, hy, mul_one, hx, one_pow, norm_inner_symm] at hpyth
    linarith
  have hvec : ‖Uyᗮ.starProjection x‖ = Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) := by
    rw [← hvec_sq, Real.sqrt_sq (norm_nonneg _)]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hcomp : (Uyᗮ.starProjection ∘L Ux.starProjection) v =
        inner ℂ x v • Uyᗮ.starProjection x := by
      rw [ContinuousLinearMap.comp_apply, ← hPx, Matrix.toEuclideanCLM_apply,
        pureState_toEuclideanLin_apply, map_smul]
    rw [hcomp, norm_smul, hvec]
    have hcs : ‖inner ℂ x v‖ ≤ ‖v‖ := by
      calc
        ‖inner ℂ x v‖ ≤ ‖x‖ * ‖v‖ := norm_inner_le_norm x v
        _ = ‖v‖ := by rw [hx, one_mul]
    rw [mul_comm (Real.sqrt _)]
    exact mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _)
  · have hle := (Uyᗮ.starProjection ∘L Ux.starProjection).le_opNorm x
    have hUx_x : Ux.starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self x)
    rw [ContinuousLinearMap.comp_apply, hUx_x, hx, mul_one, hvec] at hle
    exact hle

/-- The complement `1 - P` of an orthogonal projector `P` is an orthogonal projector. -/
theorem isOrthoProj_one_sub {P : Matrix ι ι ℂ} (hP : IsOrthoProj P) : IsOrthoProj (1 - P) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.isHermitian.eq]
  · simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP.mul_self]
    abel

/-- For an orthogonal projector `P`, `Matrix.toEuclideanCLM (1 - P) = (range P)ᗮ.starProjection`. -/
theorem isOrthoProj_one_sub_toEuclideanCLM {P : Matrix ι ι ℂ} (hP : IsOrthoProj P) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - P) =
      (LinearMap.range P.toEuclideanLin)ᗮ.starProjection := by
  rw [map_sub, map_one, isOrthoProj_toEuclideanCLM_eq_starProjection hP]
  ext1 v
  change v - (LinearMap.range P.toEuclideanLin).starProjection v =
    (LinearMap.range P.toEuclideanLin)ᗮ.starProjection v
  have hsum := Submodule.starProjection_add_starProjection_orthogonal
    (K := LinearMap.range P.toEuclideanLin) v
  exact (eq_sub_of_add_eq' hsum).symm

omit [DecidableEq ι] in
/-- If a density matrix `ρ` satisfies `Tr(ρ P) = 1` for an orthogonal projector `P`, then
`P * ρ * P = ρ`. -/
theorem proj_mul_densityMatrix_mul_proj {ρ P : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hP : IsOrthoProj P)
    (hsupp : (ρ * P).trace = 1) : P * ρ * P = ρ := by
  classical
  set Q : Matrix ι ι ℂ := 1 - P
  have hQ : IsOrthoProj Q := isOrthoProj_one_sub hP
  have hQ_pos : (Q * ρ * Q).PosSemidef := by
    have h1 := hρ.posSemidef.conjTranspose_mul_mul_same Q
    simpa [hQ.isHermitian.eq] using h1
  have hQ_tr : (Q * ρ * Q).trace = 0 := by
    calc
      (Q * ρ * Q).trace = (Q * (Q * ρ)).trace := Matrix.trace_mul_comm (Q * ρ) Q
      _ = ((Q * Q) * ρ).trace := by rw [Matrix.mul_assoc]
      _ = (ρ * (Q * Q)).trace := Matrix.trace_mul_comm (Q * Q) ρ
      _ = (ρ * Q).trace := by rw [hQ.mul_self]
      _ = ρ.trace - (ρ * P).trace := by simp [Q, mul_sub, Matrix.trace_sub]
      _ = 0 := by rw [hρ.trace_eq_one, hsupp, sub_self]
  have hQρQ : Q * ρ * Q = 0 := by
    have hHerm := hQ_pos.isHermitian
    have hsum : ∑ i, hHerm.eigenvalues i = 0 := by
      have ht := hHerm.trace_eq_sum_eigenvalues
      rw [hQ_tr] at ht
      have hre := congrArg Complex.re ht
      simpa using hre.symm
    have hnonneg : ∀ i, 0 ≤ hHerm.eigenvalues i := fun i => hQ_pos.eigenvalues_nonneg i
    have hall : ∀ i, hHerm.eigenvalues i = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hsum
      exact fun i => h0 i (Finset.mem_univ i)
    exact hHerm.eigenvalues_eq_zero_iff.mp (funext hall)
  have hρQ : ρ * Q = 0 := by
    have hHerm := hρ.posSemidef.isHermitian
    set b := hHerm.eigenvectorBasis
    set d := hHerm.eigenvalues
    have hmul_b : ∀ k, ρ.toEuclideanLin (b k) = (d k : ℂ) • b k := by
      intro k
      ext i
      rw [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM]
      have hm := hHerm.mulVec_eigenvectorBasis k
      have hi := congrFun hm i
      simpa [b, d, RCLike.real_smul_eq_coe_smul] using hi
    apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
    ext1 v
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (ρ * Q)) v = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) v
    rw [map_zero, zero_apply, Matrix.toEuclideanCLM_apply, toEuclideanLin_mul]
    set w := Q.toEuclideanLin v
    have hQw : inner ℂ w (ρ.toEuclideanLin w) = 0 := by
      have h1 : inner ℂ w (ρ.toEuclideanLin w) = inner ℂ v ((Q * ρ * Q).toEuclideanLin v) := by
        rw [toEuclideanLin_mul, toEuclideanLin_mul, inner_toEuclideanLin_hermitian hQ.isHermitian]
      rw [h1, hQρQ, map_zero, LinearMap.zero_apply, inner_zero_right]
    have hrepr : w = ∑ k, inner ℂ (b k) w • b k := (b.sum_repr' w).symm
    have hρw : ρ.toEuclideanLin w = ∑ k, ((d k : ℂ) * inner ℂ (b k) w) • b k := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, hmul_b k, smul_smul, mul_comm]
    have hsum_zero : ∑ k : ι, d k * ‖inner ℂ (b k) w‖ ^ 2 = 0 := by
      have hexp : inner ℂ w (ρ.toEuclideanLin w) =
          ∑ k : ι, ((d k * ‖inner ℂ (b k) w‖ ^ 2 : ℝ) : ℂ) := by
        rw [hρw, inner_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_smul_right, ← inner_conj_symm (b k) w, mul_assoc,
          mul_comm ((starRingEnd ℂ) (inner ℂ w (b k))), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.norm_conj]
        push_cast
        ring
      rw [hexp] at hQw
      have hre := congrArg Complex.re hQw
      simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
    have hterm_zero : ∀ k, d k * ‖inner ℂ (b k) w‖ ^ 2 = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hρ.posSemidef.eigenvalues_nonneg k) (sq_nonneg _))).mp hsum_zero
      exact fun k => h0 k (Finset.mem_univ k)
    rw [hρw]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases mul_eq_zero.mp (hterm_zero k) with hd0 | hc0
    · simp [hd0]
    · have hck : inner ℂ (b k) w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)
      simp [hck]
  have hQρ : Q * ρ = 0 := by
    have hc := congrArg Matrix.conjTranspose hρQ
    rw [Matrix.conjTranspose_mul, hQ.isHermitian.eq, hρ.posSemidef.isHermitian.eq,
      Matrix.conjTranspose_zero] at hc
    exact hc
  have hPρ : P * ρ = ρ := by
    have : (1 - P) * ρ = 0 := hQρ
    rw [sub_mul, Matrix.one_mul] at this
    exact (sub_eq_zero.mp this).symm
  have hρP : ρ * P = ρ := by
    have : ρ * (1 - P) = 0 := hρQ
    rw [mul_sub, Matrix.mul_one] at this
    exact (sub_eq_zero.mp this).symm
  rw [hPρ, hρP]

/-- Trace of a density matrix times a matrix `A` satisfying `Re ⟨v, A v⟩ ≤ c ‖v‖²` is bounded
above by `c`. -/
theorem re_trace_densityMatrix_mul_le {ρ A : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) {c : ℝ}
    (hbound : ∀ v : EuclideanSpace ℂ ι,
      RCLike.re (inner ℂ v (A.toEuclideanLin v)) ≤ c * ‖v‖ ^ 2) :
    (ρ * A).trace.re ≤ c := by
  have hHerm := hρ.posSemidef.isHermitian
  set U := hHerm.eigenvectorUnitary
  set d := hHerm.eigenvalues
  have hspec' : ρ = (U : Matrix ι ι ℂ) * Matrix.diagonal (RCLike.ofReal ∘ d) *
      (U : Matrix ι ι ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d] using
      hHerm.spectral_theorem
  have htr : (ρ * A).trace =
      ∑ k : ι, (d k : ℂ) * inner ℂ (hHerm.eigenvectorBasis k)
        (A.toEuclideanLin (hHerm.eigenvectorBasis k)) := by
    have htr1 : (ρ * A).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ d) *
          ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ))).trace := by
      conv_lhs => rw [hspec']
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp [Matrix.mul_assoc]
    rw [htr1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((d k : ℂ) * ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) k k) =
      (d k : ℂ) * inner ℂ (hHerm.eigenvectorBasis k) (A.toEuclideanLin (hHerm.eigenvectorBasis k))
    congr 1
    have hinner : inner ℂ (hHerm.eigenvectorBasis k) (A.toEuclideanLin (hHerm.eigenvectorBasis k)) =
        ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) k k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
      rw [← Matrix.toEuclideanCLM_apply]
      have hcol : ∀ j, (hHerm.eigenvectorBasis k).ofLp j = (U : Matrix ι ι ℂ) j k := fun j =>
        (hHerm.eigenvectorUnitary_apply j k).symm
      calc
        ∑ i, ((Matrix.toEuclideanCLM (𝕜 := ℂ) A) (hHerm.eigenvectorBasis k)).ofLp i *
            star ((hHerm.eigenvectorBasis k).ofLp i)
            = ∑ i, (∑ j, A i j * (U : Matrix ι ι ℂ) j k) * star ((U : Matrix ι ι ℂ) i k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.toEuclideanCLM_apply_apply, hcol i]
              simp_rw [hcol]
        _ = ∑ j, (∑ i, star ((U : Matrix ι ι ℂ) i k) * A i j) * (U : Matrix ι ι ℂ) j k := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    exact hinner.symm
  rw [htr, Complex.re_sum]
  have hsum_d : ∑ k : ι, d k = 1 := by
    have h1 := hHerm.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at h1
    have hre := congrArg Complex.re h1
    simpa using hre.symm
  calc
    ∑ k : ι, ((d k : ℂ) * inner ℂ (hHerm.eigenvectorBasis k)
        (A.toEuclideanLin (hHerm.eigenvectorBasis k))).re
        = ∑ k : ι, d k * (inner ℂ (hHerm.eigenvectorBasis k)
            (A.toEuclideanLin (hHerm.eigenvectorBasis k))).re := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp
    _ ≤ ∑ k : ι, d k * c := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdk : 0 ≤ d k := hρ.posSemidef.eigenvalues_nonneg k
          have hbk : ‖hHerm.eigenvectorBasis k‖ = 1 :=
            hHerm.eigenvectorBasis.orthonormal.1 k
          have hle := hbound (hHerm.eigenvectorBasis k)
          rw [hbk, one_pow, mul_one] at hle
          exact mul_le_mul_of_nonneg_left hle hdk
    _ = c := by rw [← Finset.sum_mul, hsum_d, one_mul]

/-- Eq. (19) lower bound (`main.tex:571`): for any orthogonal projectors `P_A, P_B` and any density
matrix `ρ` supported in `P_A` (`Tr(ρ P_A) = 1`),
`1 - ‖P_A - P_B‖² ≤ Re(Tr(P_B ρ))`. -/
theorem trace_proj_densityMatrix_ge_one_sub_norm_sub_sq {P_A P_B ρ : Matrix ι ι ℂ}
    (hA : IsOrthoProj P_A) (hB : IsOrthoProj P_B)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : (ρ * P_A).trace = 1) :
    1 - ‖P_A - P_B‖ ^ 2 ≤ (P_B * ρ).trace.re := by
  have hρA : P_A * ρ * P_A = ρ := proj_mul_densityMatrix_mul_proj hρ hA hsupp
  set Q_B : Matrix ι ι ℂ := 1 - P_B
  have hQB : IsOrthoProj Q_B := isOrthoProj_one_sub hB
  set UA := LinearMap.range P_A.toEuclideanLin
  set UB := LinearMap.range P_B.toEuclideanLin
  have hX_norm : ‖Q_B * P_A‖ ≤ ‖P_A - P_B‖ := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (Q_B * P_A) =
        UBᗮ.starProjection ∘L UA.starProjection := by
      rw [map_mul, isOrthoProj_one_sub_toEuclideanCLM hB,
        isOrthoProj_toEuclideanCLM_eq_starProjection hA]
      rfl
    have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (P_A - P_B) =
        UA.starProjection - UB.starProjection := by
      rw [map_sub, isOrthoProj_toEuclideanCLM_eq_starProjection hA,
        isOrthoProj_toEuclideanCLM_eq_starProjection hB]
    rw [← Matrix.l2_opNorm_toEuclideanCLM (Q_B * P_A), h1,
      ← Matrix.l2_opNorm_toEuclideanCLM (P_A - P_B), h2, ← Submodule.directedProjectionGap_def,
      ← Submodule.projectionGap_def]
    exact Submodule.directedProjectionGap_le_projectionGap UA UB
  have hleak_eq : (ρ * (P_A * Q_B * P_A)).trace = 1 - (P_B * ρ).trace := by
    have h1 : (ρ * (P_A * Q_B * P_A)).trace = (Q_B * (P_A * ρ * P_A)).trace := by
      calc
        (ρ * (P_A * Q_B * P_A)).trace = ((ρ * P_A * Q_B) * P_A).trace := by
          simp [Matrix.mul_assoc]
        _ = (P_A * (ρ * P_A * Q_B)).trace := Matrix.trace_mul_comm _ _
        _ = ((P_A * ρ * P_A) * Q_B).trace := by simp [Matrix.mul_assoc]
        _ = (Q_B * (P_A * ρ * P_A)).trace := Matrix.trace_mul_comm _ _
    rw [h1, hρA]
    simp [Q_B, sub_mul, Matrix.trace_sub, hρ.trace_eq_one]
  have hHerm : (P_A * Q_B * P_A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hA.isHermitian.eq, hQB.isHermitian.eq, Matrix.mul_assoc]
  have hbound : ∀ v : EuclideanSpace ℂ ι,
      RCLike.re (inner ℂ v ((P_A * Q_B * P_A).toEuclideanLin v)) ≤ ‖P_A - P_B‖ ^ 2 * ‖v‖ ^ 2 := by
    intro v
    have hfac : P_A * Q_B * P_A = (Q_B * P_A)ᴴ * (Q_B * P_A) := by
      calc
        P_A * Q_B * P_A = P_A * (Q_B * Q_B) * P_A := by rw [hQB.mul_self]
        _ = (P_A * Q_B) * (Q_B * P_A) := by simp only [Matrix.mul_assoc]
        _ = (Q_B * P_A)ᴴ * (Q_B * P_A) := by
            rw [Matrix.conjTranspose_mul, hA.isHermitian.eq, hQB.isHermitian.eq]
    have hinner : inner ℂ v ((P_A * Q_B * P_A).toEuclideanLin v) =
        ((‖(Q_B * P_A).toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hfac, toEuclideanLin_mul]
      have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (Q_B * P_A)
      have hb := LinearMap.adjoint_inner_right (A := (Q_B * P_A).toEuclideanLin) v
        ((Q_B * P_A).toEuclideanLin v)
      rw [← ha] at hb
      rw [hb, inner_self_eq_norm_sq_to_K]
      simp
    rw [hinner]
    change (((‖(Q_B * P_A).toEuclideanLin v‖ ^ 2 : ℝ) : ℂ)).re ≤ ‖P_A - P_B‖ ^ 2 * ‖v‖ ^ 2
    rw [Complex.ofReal_re]
    have hv := Matrix.l2_opNorm_mulVec (Q_B * P_A) v
    have heq : (EuclideanSpace.equiv ι ℂ).symm ((Q_B * P_A) *ᵥ v) =
        (Q_B * P_A).toEuclideanLin v := rfl
    rw [heq] at hv
    have hle : ‖(Q_B * P_A).toEuclideanLin v‖ ≤ ‖P_A - P_B‖ * ‖v‖ :=
      hv.trans (mul_le_mul_of_nonneg_right hX_norm (norm_nonneg v))
    calc
      ‖(Q_B * P_A).toEuclideanLin v‖ ^ 2 ≤ (‖P_A - P_B‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖P_A - P_B‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
  have htr_le := re_trace_densityMatrix_mul_le hρ hbound
  rw [hleak_eq] at htr_le
  simp only [Complex.sub_re, Complex.one_re] at htr_le
  linarith

/-- Eq. (19) exact attainment (`main.tex:571`): if `P_A, P_B` are orthogonal projectors with
`‖P_A - P_B‖ < 1` and `P_A ≠ 0`, there exists a pure state `|φ⟩ ∈ ran P_A` attaining
`Tr(P_B |φ⟩⟨φ|) = 1 - ‖P_A - P_B‖²`. -/
theorem exists_pureState_trace_proj_eq_one_sub_norm_sub_sq {P_A P_B : Matrix ι ι ℂ}
    (hA : IsOrthoProj P_A) (hB : IsOrthoProj P_B)
    (hclose : ‖P_A - P_B‖ < 1) (hAne : P_A ≠ 0) :
    ∃ φ : EuclideanSpace ℂ ι,
      ‖φ‖ = 1 ∧ P_A.toEuclideanLin φ = φ ∧
      (P_B * Cslib.Quantum.pureState φ).trace = ((1 - ‖P_A - P_B‖ ^ 2 : ℝ) : ℂ) := by
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    exact hAne (Subsingleton.elim _ _)
  set U := LinearMap.range P_A.toEuclideanLin
  set V := LinearMap.range P_B.toEuclideanLin
  have hPA : Matrix.toEuclideanCLM (𝕜 := ℂ) P_A = U.starProjection :=
    isOrthoProj_toEuclideanCLM_eq_starProjection hA
  have hPB : Matrix.toEuclideanCLM (𝕜 := ℂ) P_B = V.starProjection :=
    isOrthoProj_toEuclideanCLM_eq_starProjection hB
  have hgap_lt : U.projectionGap V < 1 := by
    rw [Submodule.projectionGap_def, ← hPA, ← hPB, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
    exact hclose
  have hfinrank : Module.finrank ℂ U = Module.finrank ℂ V :=
    Submodule.finrank_eq_of_projectionGap_lt_one U V hgap_lt
  set Q_B : Matrix ι ι ℂ := 1 - P_B
  have hQB : IsOrthoProj Q_B := isOrthoProj_one_sub hB
  have hX_eq : ‖Q_B * P_A‖ = ‖P_A - P_B‖ := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (Q_B * P_A) =
        Vᗮ.starProjection ∘L U.starProjection := by
      rw [map_mul, isOrthoProj_one_sub_toEuclideanCLM hB, hPA]
      rfl
    have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (P_A - P_B) = U.starProjection - V.starProjection := by
      rw [map_sub, hPA, hPB]
    rw [← Matrix.l2_opNorm_toEuclideanCLM (Q_B * P_A), h1,
      ← Matrix.l2_opNorm_toEuclideanCLM (P_A - P_B), h2, ← Submodule.directedProjectionGap_def,
      ← Submodule.projectionGap_def,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U V hfinrank]
  have htr_pure : ∀ φ : EuclideanSpace ℂ ι, ‖φ‖ = 1 →
      (P_B * Cslib.Quantum.pureState φ).trace = ((1 - ‖Q_B.toEuclideanLin φ‖ ^ 2 : ℝ) : ℂ) := by
    intro φ hφ
    have h1 : (P_B * Cslib.Quantum.pureState φ).trace = inner ℂ φ (P_B.toEuclideanLin φ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : inner ℂ φ (P_B.toEuclideanLin φ) + inner ℂ φ (Q_B.toEuclideanLin φ) = 1 := by
      rw [← inner_add_right, ← LinearMap.add_apply, ← map_add]
      have hsum : P_B + Q_B = 1 := by simp [Q_B]
      rw [hsum, toEuclideanLin_one, inner_self_eq_norm_sq_to_K, hφ]
      simp
    have h3 : inner ℂ φ (Q_B.toEuclideanLin φ) = ((‖Q_B.toEuclideanLin φ‖ ^ 2 : ℝ) : ℂ) := by
      have hQQ : Q_B.toEuclideanLin (Q_B.toEuclideanLin φ) = Q_B.toEuclideanLin φ := by
        rw [← toEuclideanLin_mul, hQB.mul_self]
      conv_lhs => rw [← hQQ]
      rw [inner_toEuclideanLin_hermitian hQB.isHermitian, inner_self_eq_norm_sq_to_K]
      simp
    rw [h1, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination h2 - h3
  by_cases h0 : ‖P_A - P_B‖ = 0
  · have heq : P_A = P_B := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hex : ∃ w : EuclideanSpace ℂ ι, P_A.toEuclideanLin w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hAne
      apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
      ext1 w
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) P_A) w = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) w
      rw [map_zero, zero_apply, Matrix.toEuclideanCLM_apply]
      exact hall w
    rcases hex with ⟨w, hw⟩
    set u := P_A.toEuclideanLin w
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hw
    set φ : EuclideanSpace ℂ ι := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hφ_norm : ‖φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    have hPφ : P_A.toEuclideanLin φ = φ := by
      rw [map_smul]
      congr 1
      rw [← toEuclideanLin_mul, hA.mul_self]
    refine ⟨φ, hφ_norm, hPφ, ?_⟩
    rw [htr_pure φ hφ_norm, h0]
    have hQφ : Q_B.toEuclideanLin φ = 0 := by
      simp only [Q_B, ← heq, map_sub, LinearMap.sub_apply, hPφ, toEuclideanLin_one, sub_self]
    rw [hQφ, norm_zero]
  · rcases Matrix.exists_unit_eigenvector_conjTranspose_mul_self (Q_B * P_A) with
      ⟨v, hv_norm, _, hv_att⟩
    set u := P_A.toEuclideanLin v
    have hQu : Q_B.toEuclideanLin u = (Q_B * P_A).toEuclideanLin v :=
      (toEuclideanLin_mul Q_B P_A v).symm
    have hu_le : ‖u‖ ≤ 1 := by
      have h1 : u = U.starProjection v := by rw [← hPA, Matrix.toEuclideanCLM_apply]
      rw [h1]
      exact (Submodule.norm_starProjection_apply_le U v).trans hv_norm.le
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, map_zero] at hQu
      rw [← hQu, norm_zero, hX_eq] at hv_att
      exact h0 hv_att.symm
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set φ : EuclideanSpace ℂ ι := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hφ_norm : ‖φ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    have hPφ : P_A.toEuclideanLin φ = φ := by
      rw [map_smul]
      congr 1
      rw [← toEuclideanLin_mul, hA.mul_self]
    have hQφ_ge : ‖P_A - P_B‖ ≤ ‖Q_B.toEuclideanLin φ‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        hQu, hv_att, hX_eq]
      have h1 : (1 : ℝ) ≤ ‖u‖⁻¹ := (one_le_inv₀ hu_pos).mpr hu_le
      calc
        ‖P_A - P_B‖ = 1 * ‖P_A - P_B‖ := (one_mul _).symm
        _ ≤ ‖u‖⁻¹ * ‖P_A - P_B‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hQφ_le : ‖Q_B.toEuclideanLin φ‖ ≤ ‖P_A - P_B‖ := by
      have h1 : Q_B.toEuclideanLin φ = (Q_B * P_A).toEuclideanLin φ := by
        rw [toEuclideanLin_mul, hPφ]
      rw [h1]
      have hmv := Matrix.l2_opNorm_mulVec (Q_B * P_A) φ
      have heq : (EuclideanSpace.equiv ι ℂ).symm ((Q_B * P_A) *ᵥ φ) =
          (Q_B * P_A).toEuclideanLin φ := rfl
      rw [heq, hφ_norm, mul_one, hX_eq] at hmv
      exact hmv
    have hQφ : ‖Q_B.toEuclideanLin φ‖ = ‖P_A - P_B‖ := le_antisymm hQφ_le hQφ_ge
    refine ⟨φ, hφ_norm, hPφ, ?_⟩
    rw [htr_pure φ hφ_norm, hQφ]

/-- Appendix D (`main.tex:582-596`): abstract leakage-rate bound for Theorem 1. If `U_tilde` is
unitary and commutes with `P_tilde`, and `ρ` is a density matrix supported in the subspace of an
orthogonal projector `P` (`Tr(ρ P) = 1`), then
`1 - Re(Tr(U_tilde ρ U_tilde† P)) ≤ 4 ‖P - P_tilde‖²`. -/
theorem leakage_rate_le_four_mul_norm_sub_sq {U_tilde P P_tilde ρ : Matrix ι ι ℂ}
    (hU : U_tilde ∈ Matrix.unitaryGroup ι ℂ)
    (hP : IsOrthoProj P)
    (hcomm : U_tilde * P_tilde = P_tilde * U_tilde)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hsupp : (ρ * P).trace = 1) :
    1 - (U_tilde * ρ * U_tildeᴴ * P).trace.re ≤ 4 * ‖P - P_tilde‖ ^ 2 := by
  have hU_left : U_tildeᴴ * U_tilde = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUs : U_tildeᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  set Q : Matrix ι ι ℂ := U_tildeᴴ * P * U_tilde
  have hQ : IsOrthoProj Q := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq]
      simp only [Q, Matrix.mul_assoc]
    · calc
        Q * Q = U_tildeᴴ * P * (U_tilde * U_tildeᴴ) * P * U_tilde := by
          simp only [Q, Matrix.mul_assoc]
        _ = U_tildeᴴ * (P * P) * U_tilde := by
          have hUr : U_tilde * U_tildeᴴ = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
          rw [hUr, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = Q := by rw [hP.mul_self]
  have hPt_conj : U_tildeᴴ * P_tilde * U_tilde = P_tilde := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
  have hdist : ‖P - Q‖ ≤ 2 * ‖P - P_tilde‖ := by
    have hsplit : P - Q = (P - P_tilde) + (P_tilde - Q) := by abel
    have h2 : ‖P_tilde - Q‖ = ‖P - P_tilde‖ := by
      have heq : P_tilde - Q = U_tildeᴴ * (P_tilde - P) * U_tilde := by
        rw [mul_sub, sub_mul, hPt_conj]
      rw [heq, norm_mul_unitary hU, norm_unitary_mul hUs, norm_sub_rev]
    calc
      ‖P - Q‖ = ‖(P - P_tilde) + (P_tilde - Q)‖ := by rw [hsplit]
      _ ≤ ‖P - P_tilde‖ + ‖P_tilde - Q‖ := norm_add_le _ _
      _ = 2 * ‖P - P_tilde‖ := by rw [h2]; ring
  have hcyc : (U_tilde * ρ * U_tildeᴴ * P).trace = (Q * ρ).trace := by
    calc
      (U_tilde * ρ * U_tildeᴴ * P).trace = (P * U_tilde * ρ * U_tildeᴴ).trace := by
        rw [Matrix.trace_mul_comm]
        simp [Matrix.mul_assoc]
      _ = (U_tildeᴴ * P * U_tilde * ρ).trace := by
        rw [Matrix.trace_mul_comm]
        simp [Matrix.mul_assoc]
  have hlb := trace_proj_densityMatrix_ge_one_sub_norm_sub_sq hP hQ hρ hsupp
  rw [hcyc]
  have hsq : ‖P - Q‖ ^ 2 ≤ (2 * ‖P - P_tilde‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  nlinarith

end ProjectorsAndLeakage

end Papers.arxiv_2102_12655

end
