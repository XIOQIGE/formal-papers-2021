module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.Reconstruction

/-!
# Numerical Approximation Routine $\mathcal{R}$ and Abstract Error Bound

Formalization of Section 4.1 (`sec:reconstructive_function`, `main.tex:927-1097`) of Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms:

- Algebraic and positivity properties of `dualApproxSum`, `approxConstant` ($c_j$),
  `localReconstructive` ($L_j$), `approxPhase` ($\nu_j$), `approxPhasePrefix`,
  `numericalApproxRoutine` ($\mathcal{R}$), and `approxErrorTerm` ($E_j$).
- **Theorem 4.2** (`thm:abstract_bound`, `thm_abstract_bound_interval`, `thm_abstract_bound`):
  abstract $L^\infty$ phase-synchronized approximation error bound under Condition **(P)** and
  uniform local error bounds $E_j(\omega) \le \varepsilon$ on $[0, p_{j+1} - p_j]$ for
  $0 \le j < J - 1$ (plus the optional endpoint estimate $E_{J-1}(0) \le \varepsilon \implies
  c_{J-1} \ge \frac{\gamma^2}{2}$).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-- When $\sigma, \beta > 0$, `dualApproxSum` at $\omega = 0$ has zero imaginary part. -/
theorem dualApproxSum_zero_im_eq_zero {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (h : ℝ) (N H : ℕ)
    (samples : ℤ → ℤ → ℝ) (pj : ℝ) :
    (dualApproxSum σ β h N H samples pj 0).im = 0 := by
  have hexp0 : ∀ k : ℤ,
      Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (h : ℂ) * (k : ℂ)) = 1 := fun _ ↦ by simp
  have hreal_n : ∀ n : ℤ,
      ((∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((samples n k : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (h : ℂ) * (k : ℂ))) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) (pj + 0)).im = 0 := fun n ↦ by
    simp_rw [hexp0, mul_one, ← Complex.ofReal_sum]
    rw [Gabor.translateFun_apply, Complex.mul_im, Complex.ofReal_im,
      dualTensorGaussian_im_eq_zero hσ hβ 0 _, mul_zero, zero_mul, add_zero]
  rw [dualApproxSum_def, Complex.ofReal_zero, Complex.mul_im, Complex.ofReal_im, zero_mul,
    add_zero, Complex.im_sum, Finset.sum_eq_zero fun n _ ↦ hreal_n n, mul_zero]

/-- At $\omega = 0$, `dualApproxSum` equals its real part `approxConstant`. -/
theorem dualApproxSum_zero_eq_approxConstant {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (h : ℝ)
    (N H : ℕ) (samples : ℤ → ℤ → ℝ) (pj : ℝ) :
    dualApproxSum σ β h N H samples pj 0 = ((approxConstant σ β h N H samples pj : ℝ) : ℂ) :=
  Complex.ext (approxConstant_def σ β h N H samples pj).symm
    ((dualApproxSum_zero_im_eq_zero hσ hβ h N H samples pj).trans (Complex.ofReal_im _).symm)

/-- When $c_j > 0$ and $\sigma, \beta > 0$, $\sqrt{c_j}\,\overline{L_j(\omega)}$ equals
`dualApproxSum σ β h N H samples pj ω`. -/
theorem sqrt_approxConstant_mul_star_localReconstructive {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ) {pj : ℝ}
    (hcj : 0 < approxConstant σ β h N H samples pj) (ω : ℝ) :
    ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
        star (localReconstructive σ β h N H samples pj ω) =
      dualApproxSum σ β h N H samples pj ω := by
  have hsq_ne : ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcj).ne'
  rw [localReconstructive_def, mul_assoc ((Real.sqrt _ : ℂ)⁻¹), star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul,
    ← Complex.star_def, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    star_sum, dualApproxSum_def]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_mul', star_sum]
  have hdual : star (Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (pj + ω)) =
      Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (pj + ω) := by
    rw [Gabor.translateFun_apply, Complex.star_def, Complex.conj_eq_iff_im]
    exact dualTensorGaussian_im_eq_zero hσ hβ ω _
  rw [hdual]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (h : ℂ) * (k : ℂ) =
    ((2 * Real.pi * ω * h * k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- At $\omega = 0$, $L_j(0) = \sqrt{c_j}$ whenever $c_j \ge 0$ and $\sigma, \beta > 0$. -/
theorem localReconstructive_zero_eq_sqrt {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (h : ℝ) (N H : ℕ)
    (samples : ℤ → ℤ → ℝ) {pj : ℝ} (hcj : 0 ≤ approxConstant σ β h N H samples pj) :
    localReconstructive σ β h N H samples pj 0 =
      ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) := by
  have hsum_eq : (h : ℂ) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((samples n k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * h * k)) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) (pj + 0) =
      dualApproxSum σ β h N H samples pj 0 := by
    rw [dualApproxSum_def, Complex.ofReal_zero]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp
  rw [localReconstructive_def, mul_assoc, Complex.ofReal_zero, hsum_eq,
    dualApproxSum_zero_eq_approxConstant hσ hβ h N H samples pj, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 1
  rcases eq_or_lt_of_le hcj with h0 | hpos
  · rw [← h0, Real.sqrt_zero, inv_zero, zero_mul]
  · calc (Real.sqrt (approxConstant σ β h N H samples pj))⁻¹ * approxConstant σ β h N H samples pj
        = (Real.sqrt (approxConstant σ β h N H samples pj))⁻¹ *
            (Real.sqrt (approxConstant σ β h N H samples pj) *
              Real.sqrt (approxConstant σ β h N H samples pj)) := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = Real.sqrt (approxConstant σ β h N H samples pj) :=
          inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hpos).ne' _

/-- When $c_j > 0$ and $\sigma, \beta > 0$, `approxErrorTerm` coincides with the norm of
`tensorProd f ω (pj + ω) - dualApproxSum σ β h N H samples pj ω`. -/
theorem approxErrorTerm_eq_of_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (h : ℝ) (N H : ℕ)
    (samples : ℤ → ℤ → ℝ) (f : ℝ → ℂ) {pj : ℝ}
    (hcj : 0 < approxConstant σ β h N H samples pj) (ω : ℝ) :
    approxErrorTerm σ β h N H samples f pj ω =
      ‖tensorProd f ω (pj + ω) - dualApproxSum σ β h N H samples pj ω‖ := by
  rw [approxErrorTerm_def, sqrt_approxConstant_mul_star_localReconstructive hσ hβ h N H samples
    hcj ω]

/-- Without assuming $c_j > 0$, if $\sigma, \beta > 0$, then
`‖f pj‖ ^ 2 - ‖tensorProd f 0 pj - dualApproxSum ... 0‖ ≤ c_j`. -/
theorem approxConstant_ge_of_dualApproxSum_error {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (h : ℝ)
    (N H : ℕ) (samples : ℤ → ℤ → ℝ) (f : ℝ → ℂ) {pj : ℝ} :
    ‖f pj‖ ^ 2 - ‖tensorProd f 0 pj - dualApproxSum σ β h N H samples pj 0‖ ≤
      approxConstant σ β h N H samples pj := by
  have heq : ‖tensorProd f 0 pj - dualApproxSum σ β h N H samples pj 0‖ =
      |‖f pj‖ ^ 2 - approxConstant σ β h N H samples pj| := by
    rw [tensorProd_zero, dualApproxSum_zero_eq_approxConstant hσ hβ h N H samples pj,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith [heq, le_abs_self (‖f pj‖ ^ 2 - approxConstant σ β h N H samples pj)]

/-- Evaluation of `numericalApproxRoutine` on `(p j, p (j + 1)]` for a strictly monotone
partition `p : Fin J → ℝ`. -/
theorem numericalApproxRoutine_eq_on_Ioc (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} {p : Fin J → ℝ} (hp_mono : StrictMono p) {j : ℕ} (hj : j + 1 < J) {t : ℝ}
    (ht : t ∈ Set.Ioc (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩)) :
    numericalApproxRoutine σ β h N H samples p t =
      approxPhasePrefix σ β h N H samples p j *
        localReconstructive σ β h N H samples (p ⟨j, by omega⟩) (t - p ⟨j, by omega⟩) := by
  have hJ0 : J ≠ 0 := by omega
  have ht_ne : t ≠ p ⟨0, Nat.pos_of_ne_zero hJ0⟩ := by
    have h0_le : p ⟨0, Nat.pos_of_ne_zero hJ0⟩ ≤ p ⟨j, by omega⟩ :=
      hp_mono.monotone (Nat.zero_le j)
    linarith [ht.1]
  rw [numericalApproxRoutine_def, dite_eq_right hJ0, ite_eq_right ht_ne]
  let js := (Finset.univ : Finset (Fin J)).filter fun k ↦
    k.1 + 1 < J ∧ ∃ hk : k.1 + 1 < J, p k < t ∧ t ≤ p ⟨k.1 + 1, hk⟩
  have hj_mem : (⟨j, by omega⟩ : Fin J) ∈ js :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj, ht.1, ht.2⟩
  have hne : js.Nonempty := ⟨⟨j, by omega⟩, hj_mem⟩
  rw [dite_eq_left hne]
  have hmin : js.min' hne = ⟨j, by omega⟩ := by
    refine le_antisymm (Finset.min'_le js _ hj_mem) ?_
    obtain ⟨_, _, hk, _, hkt2⟩ := Finset.mem_filter.mp (Finset.min'_mem js hne)
    by_contra hlt
    have hlt' : js.min' hne < ⟨j, by omega⟩ := lt_of_not_ge hlt
    have hk_le : (js.min' hne).1 + 1 ≤ j := Nat.succ_le_of_lt (Fin.lt_def.mp hlt')
    have hp_le : p ⟨(js.min' hne).1 + 1, hk⟩ ≤ p ⟨j, by omega⟩ :=
      hp_mono.monotone hk_le
    linarith [ht.1]
  rw [hmin]

/-- At the left endpoint $p_0$, `numericalApproxRoutine` evaluates to $L_0(0)$. -/
theorem numericalApproxRoutine_at_zero (σ β h : ℝ) (N H : ℕ) (samples : ℤ → ℤ → ℝ)
    {J : ℕ} (hJ : 0 < J) (p : Fin J → ℝ) :
    numericalApproxRoutine σ β h N H samples p (p ⟨0, hJ⟩) =
      localReconstructive σ β h N H samples (p ⟨0, hJ⟩) 0 := by
  have hJ0 : J ≠ 0 := hJ.ne'
  rw [numericalApproxRoutine_def, dite_eq_right hJ0, ite_eq_left rfl]

private lemma re_sqrt_mul_star_localReconstructive_zero {σ β h : ℝ} {N H : ℕ}
    {samples : ℤ → ℤ → ℝ} {pj : ℝ} (hcj : 0 < approxConstant σ β h N H samples pj) :
    (((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
        star (localReconstructive σ β h N H samples pj 0)).re =
      approxConstant σ β h N H samples pj := by
  have hsq_ne : ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcj).ne'
  have hsum_re : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((samples n k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * h * k)) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) (pj + 0)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
           ((samples n k : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * h * k)) *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) (pj + 0) :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [localReconstructive_def, mul_assoc ((Real.sqrt _ : ℂ)⁻¹), star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul,
    Complex.ofReal_zero, hsum_re, ← Complex.ofReal_zero, ← dualApproxSum_def,
    Complex.conj_re, ← approxConstant_def]

private lemma approxConstant_ge_half_sq {σ β h : ℝ} {N H : ℕ} {samples : ℤ → ℤ → ℝ}
    {f : ℝ → ℂ} {pj γ ε : ℝ} (hγ : 0 < γ) (hfp : γ ≤ ‖f pj‖)
    (hε_lo : ε ≤ γ ^ 2 / 2) (hE0 : approxErrorTerm σ β h N H samples f pj 0 ≤ ε) :
    γ ^ 2 / 2 ≤ approxConstant σ β h N H samples pj := by
  have hγ_sq : γ ^ 2 ≤ ‖f pj‖ ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos hγ, abs_of_nonneg (norm_nonneg _)])
  by_cases hcj_pos : 0 < approxConstant σ β h N H samples pj
  · have hre_diff : ‖f pj‖ ^ 2 - approxConstant σ β h N H samples pj ≤
        approxErrorTerm σ β h N H samples f pj 0 := by
      rw [approxErrorTerm_def, add_zero, tensorProd_zero]
      have h1 := Complex.re_le_norm (((‖f pj‖ ^ 2 : ℝ) : ℂ) -
        ((Real.sqrt (approxConstant σ β h N H samples pj) : ℝ) : ℂ) *
          star (localReconstructive σ β h N H samples pj 0))
      rwa [Complex.sub_re, Complex.ofReal_re,
        re_sqrt_mul_star_localReconstructive_zero hcj_pos] at h1
    linarith
  · have hsq0 : Real.sqrt (approxConstant σ β h N H samples pj) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hcj_pos)
    have hE_eq : approxErrorTerm σ β h N H samples f pj 0 = ‖f pj‖ ^ 2 := by
      rw [approxErrorTerm_def, hsq0, Complex.ofReal_zero, zero_mul, sub_zero, add_zero,
        tensorProd_zero, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    linarith [sq_pos_of_pos hγ]

private lemma local_error_step3 {σ β h : ℝ} {N H : ℕ} {samples : ℤ → ℤ → ℝ}
    {f : ℝ → ℂ} {pj ω γ M : ℝ} (hγ : 0 < γ) (hfp : γ ≤ ‖f pj‖)
    (hcj : γ ^ 2 / 2 ≤ approxConstant σ β h N H samples pj)
    (hfw : ‖f (pj + ω)‖ ≤ M) :
    ‖f (pj + ω) - (f pj / (‖f pj‖ : ℂ)) * localReconstructive σ β h N H samples pj ω‖ ≤
      (Real.sqrt 2 / γ) * approxErrorTerm σ β h N H samples f pj ω +
        (M / γ ^ 2) * approxErrorTerm σ β h N H samples f pj 0 := by
  set cj := approxConstant σ β h N H samples pj
  set Lj := localReconstructive σ β h N H samples pj ω
  set Sj : ℝ → ℂ := fun u ↦
    ((Real.sqrt cj : ℝ) : ℂ) * star (localReconstructive σ β h N H samples pj u)
  have hcj_pos : 0 < cj := lt_of_lt_of_le (by positivity) hcj
  have hsq_pos : 0 < Real.sqrt cj := Real.sqrt_pos.mpr hcj_pos
  have hfp_pos : 0 < ‖f pj‖ := lt_of_lt_of_le hγ hfp
  have htp_ne : tensorProd f 0 pj ≠ 0 := by
    rw [tensorProd_zero]; exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hfp_pos).ne'
  have hf_id : f (pj + ω) =
      (f pj / (‖f pj‖ : ℂ)) * (((‖f pj‖⁻¹ : ℝ) : ℂ) * star (tensorProd f ω (pj + ω))) := by
    rw [prop_tensorproduct_part1_alg f htp_ne ω, Complex.ofReal_pow, sq, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hfp_pos.ne']
  have hLj_id : Lj = (((Real.sqrt cj)⁻¹ : ℝ) : ℂ) * star (Sj ω) := by
    dsimp only [Sj, Lj]
    rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hsq_pos.ne', Complex.ofReal_one, one_mul]
  have hτ_norm : ‖f pj / (‖f pj‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hfp_pos.le, div_self hfp_pos.ne']
  conv_lhs => rw [hf_id, hLj_id, ← mul_sub, norm_mul, hτ_norm, one_mul]
  have hsplit : (((‖f pj‖⁻¹ : ℝ) : ℂ) * star (tensorProd f ω (pj + ω))) -
      (((Real.sqrt cj)⁻¹ : ℝ) : ℂ) * star (Sj ω) =
      ((((‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹ : ℝ) : ℂ)) * star (tensorProd f ω (pj + ω))) +
        (((Real.sqrt cj)⁻¹ : ℝ) : ℂ) * star (tensorProd f ω (pj + ω) - Sj ω) := by
    rw [Complex.ofReal_sub, star_sub]; ring
  have hsc : γ / Real.sqrt 2 ≤ Real.sqrt cj := by
    rw [Real.le_sqrt (by positivity) hcj_pos.le, div_pow, Real.sq_sqrt zero_le_two]; exact hcj
  have hterm1 : ‖(((‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹ : ℝ) : ℂ)) * star (tensorProd f ω (pj + ω))‖ ≤
      (M / γ ^ 2) * approxErrorTerm σ β h N H samples f pj 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, tensorProd_apply,
      add_sub_cancel_right, norm_mul, norm_star]
    have hinv_diff : |‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹| * ‖f pj‖ =
        |cj - ‖f pj‖ ^ 2| / (Real.sqrt cj * (Real.sqrt cj + ‖f pj‖)) := by
      have h1 : |‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹| * ‖f pj‖ =
          |Real.sqrt cj - ‖f pj‖| / Real.sqrt cj := by
        calc |‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹| * ‖f pj‖
            = |‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹| * |‖f pj‖| := by rw [abs_of_pos hfp_pos]
          _ = |(‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹) * ‖f pj‖| := (abs_mul _ _).symm
          _ = |(Real.sqrt cj - ‖f pj‖) / Real.sqrt cj| := by
              congr 1; field_simp [hfp_pos.ne', hsq_pos.ne']
          _ = |Real.sqrt cj - ‖f pj‖| / Real.sqrt cj := by rw [abs_div, abs_of_pos hsq_pos]
      have h2 : |Real.sqrt cj - ‖f pj‖| * (Real.sqrt cj + ‖f pj‖) = |cj - ‖f pj‖ ^ 2| := by
        rw [← abs_of_pos (add_pos hsq_pos hfp_pos), ← abs_mul]
        congr 1; nlinarith [Real.sq_sqrt hcj_pos.le]
      rw [h1, ← mul_div_mul_right _ _ (add_pos hsq_pos hfp_pos).ne', h2]
    have hcj_diff_le : |cj - ‖f pj‖ ^ 2| ≤ approxErrorTerm σ β h N H samples f pj 0 := by
      rw [abs_sub_comm, approxErrorTerm_def, add_zero, tensorProd_zero]
      have h0 := Complex.abs_re_le_norm (((‖f pj‖ ^ 2 : ℝ) : ℂ) - Sj 0)
      rwa [Complex.sub_re, Complex.ofReal_re,
        re_sqrt_mul_star_localReconstructive_zero hcj_pos] at h0
    have hden_ge : γ ^ 2 ≤ Real.sqrt cj * (Real.sqrt cj + ‖f pj‖) := by
      have hrt2_lt : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hdiv : (2 / 3 : ℝ) * γ ≤ γ / Real.sqrt 2 := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]; nlinarith
      nlinarith [hdiv.trans hsc]
    calc |‖f pj‖⁻¹ - (Real.sqrt cj)⁻¹| * (‖f pj‖ * ‖f (pj + ω)‖)
        = (|cj - ‖f pj‖ ^ 2| / (Real.sqrt cj * (Real.sqrt cj + ‖f pj‖))) * ‖f (pj + ω)‖ := by
          rw [← mul_assoc, hinv_diff]
      _ ≤ (approxErrorTerm σ β h N H samples f pj 0 / γ ^ 2) * M := by
          refine mul_le_mul ?_ hfw (norm_nonneg _)
            (by rw [approxErrorTerm_def]; exact div_nonneg (norm_nonneg _) (by positivity))
          exact (div_le_div_of_nonneg_right hcj_diff_le (by positivity)).trans
            (div_le_div_of_nonneg_left (by rw [approxErrorTerm_def]; positivity)
              (by positivity) hden_ge)
      _ = (M / γ ^ 2) * approxErrorTerm σ β h N H samples f pj 0 := by ring
  have hterm2 : ‖(((Real.sqrt cj)⁻¹ : ℝ) : ℂ) * star (tensorProd f ω (pj + ω) - Sj ω)‖ ≤
      (Real.sqrt 2 / γ) * approxErrorTerm σ β h N H samples f pj ω := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le),
      norm_star, ← approxErrorTerm_def]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ (by positivity) hsc).trans_eq (inv_div γ _))
      (by rw [approxErrorTerm_def]; positivity)
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private lemma unit_sync_step_le {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ ≤ (2 / ‖w‖) * ‖z - w‖ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hdecomp : z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ) =
      z * (((‖z‖⁻¹ - ‖w‖⁻¹ : ℝ) : ℂ)) + ((‖w‖⁻¹ : ℝ) : ℂ) * (z - w) := by
    rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  have h1 : ‖z * (((‖z‖⁻¹ - ‖w‖⁻¹ : ℝ) : ℂ))‖ ≤ (1 / ‖w‖) * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcalc : ‖z‖ * |‖z‖⁻¹ - ‖w‖⁻¹| = (1 / ‖w‖) * |‖z‖ - ‖w‖| := by
      calc ‖z‖ * |‖z‖⁻¹ - ‖w‖⁻¹|
          = |‖z‖| * |‖z‖⁻¹ - ‖w‖⁻¹| := by rw [abs_of_pos hzn]
        _ = |‖z‖ * (‖z‖⁻¹ - ‖w‖⁻¹)| := (abs_mul _ _).symm
        _ = |(‖w‖ - ‖z‖) / ‖w‖| := by congr 1; field_simp [hzn.ne', hwn.ne']
        _ = (1 / ‖w‖) * |‖z‖ - ‖w‖| := by
            rw [abs_div, abs_of_pos hwn, abs_sub_comm, div_eq_mul_inv, mul_comm, ← one_div]
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by positivity)
  have h2 : ‖((‖w‖⁻¹ : ℝ) : ℂ) * (z - w)‖ = (1 / ‖w‖) * ‖z - w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), one_div]
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add_left h1 _).trans_eq (by rw [h2]; ring))

private lemma norm_approxPhase_eq_one {σ β h : ℝ} {N H : ℕ} {samples : ℤ → ℤ → ℝ}
    {J : ℕ} {p : Fin J → ℝ} {i : ℕ} (hi : i + 1 < J)
    (hv : localReconstructive σ β h N H samples (p ⟨i, by omega⟩)
      (p ⟨i + 1, hi⟩ - p ⟨i, by omega⟩) ≠ 0) :
    ‖approxPhase σ β h N H samples p i‖ = 1 := by
  rw [approxPhase_def, dite_eq_left hi]
  dsimp only
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hv)]

private lemma phase_accum_bound {σ β h : ℝ} {N H : ℕ} {samples : ℤ → ℤ → ℝ}
    {J : ℕ} (hJ : 0 < J) {f : ℝ → ℂ} {p : Fin J → ℝ} {γ Q : ℝ}
    (hγ : 0 < γ) (hfp : ∀ j : Fin J, γ ≤ ‖f (p j)‖)
    (hLj_lo : ∀ (i : ℕ) (hi : i + 1 < J),
      γ / 2 ≤ ‖localReconstructive σ β h N H samples (p ⟨i, by omega⟩)
        (p ⟨i + 1, hi⟩ - p ⟨i, by omega⟩)‖)
    (hQ_pt : ∀ (i : ℕ) (hi : i + 1 < J),
      ‖f (p ⟨i + 1, hi⟩) - (f (p ⟨i, by omega⟩) / (‖f (p ⟨i, by omega⟩)‖ : ℂ)) *
        localReconstructive σ β h N H samples (p ⟨i, by omega⟩)
          (p ⟨i + 1, hi⟩ - p ⟨i, by omega⟩)‖ ≤ Q) :
    ∀ (j : ℕ) (hj : j < J),
      ‖(f (p ⟨j, hj⟩) / (‖f (p ⟨j, hj⟩)‖ : ℂ)) -
        (f (p ⟨0, hJ⟩) / (‖f (p ⟨0, hJ⟩)‖ : ℂ)) *
          approxPhasePrefix σ β h N H samples p j‖ ≤ (4 * (j : ℝ) / γ) * Q := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hfin : (⟨0, hj⟩ : Fin J) = ⟨0, hJ⟩ := rfl
    rw [hfin, approxPhasePrefix_def, Finset.range_zero, Finset.prod_empty, mul_one, sub_self,
      norm_zero, Nat.cast_zero, mul_zero, zero_div, zero_mul]
  | succ k ih =>
    intro hj
    have hk_lt : k < J := by omega
    let uk : ℂ := f (p ⟨k, hk_lt⟩) / (‖f (p ⟨k, hk_lt⟩)‖ : ℂ)
    let u0 : ℂ := f (p ⟨0, hJ⟩) / (‖f (p ⟨0, hJ⟩)‖ : ℂ)
    let wk : ℂ := localReconstructive σ β h N H samples (p ⟨k, hk_lt⟩)
      (p ⟨k + 1, hj⟩ - p ⟨k, hk_lt⟩)
    have hwk_lo : γ / 2 ≤ ‖wk‖ := hLj_lo k hj
    have hwk_pos : 0 < ‖wk‖ := lt_of_lt_of_le (half_pos hγ) hwk_lo
    have hwk_ne : wk ≠ 0 := norm_ne_zero_iff.mp hwk_pos.ne'
    have huk_norm : ‖uk‖ = 1 := by
      dsimp only [uk]
      have hpos : 0 < ‖f (p ⟨k, hk_lt⟩)‖ := lt_of_lt_of_le hγ (hfp ⟨k, hk_lt⟩)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    have hfk1_ne : f (p ⟨k + 1, hj⟩) ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le hγ (hfp ⟨k + 1, hj⟩)).ne'
    have hnu_eq : uk * approxPhase σ β h N H samples p k = (uk * wk) / (‖uk * wk‖ : ℂ) := by
      rw [approxPhase_def, dite_eq_left hj]; dsimp only
      rw [norm_mul, huk_norm, one_mul, mul_div_assoc]
    have huk_ne : uk ≠ 0 := by intro h0; rw [h0, norm_zero] at huk_norm; norm_num at huk_norm
    have huwk_ne : uk * wk ≠ 0 := mul_ne_zero huk_ne hwk_ne
    have hstep : ‖f (p ⟨k + 1, hj⟩) / (‖f (p ⟨k + 1, hj⟩)‖ : ℂ) -
        uk * approxPhase σ β h N H samples p k‖ ≤ (4 / γ) * Q := by
      rw [hnu_eq]
      refine (unit_sync_step_le hfk1_ne huwk_ne).trans ?_
      rw [norm_mul, huk_norm, one_mul]
      have hinv : 2 / ‖wk‖ ≤ 4 / γ :=
        (div_le_div_of_nonneg_left zero_le_two (half_pos hγ) hwk_lo).trans_eq
          (by field_simp [hγ.ne']; ring)
      exact mul_le_mul hinv (hQ_pt k hj) (norm_nonneg _) (by positivity)
    have hnu_norm : ‖approxPhase σ β h N H samples p k‖ = 1 := norm_approxPhase_eq_one hj hwk_ne
    have hprev : ‖uk * approxPhase σ β h N H samples p k -
        u0 * approxPhasePrefix σ β h N H samples p (k + 1)‖ ≤ (4 * (k : ℝ) / γ) * Q := by
      rw [approxPhasePrefix_def, Finset.prod_range_succ, ← approxPhasePrefix_def, ← mul_assoc,
        ← sub_mul, norm_mul, hnu_norm, mul_one]
      exact ih hk_lt
    exact (norm_sub_le_norm_sub_add_norm_sub _ (uk * approxPhase σ β h N H samples p k) _).trans
      ((add_le_add hstep hprev).trans_eq (by push_cast; ring))

/-- Error bound on a general partition interval $[p_0, p_{J-1}]$: let $f : \mathbb{R} \to
\mathbb{C}$ be bounded and satisfy Condition **(P)** on $p_0 < p_1 < \dots < p_{J-1}$ with
parameter $\gamma > 0$. Setting $I = [p_0, p_{J-1}]$, if
$$0 < \varepsilon \le \min\!\left\{\frac{\gamma^2}{2\sqrt{8}},\,
  \frac{\gamma^3}{4\|f\|_{L^\infty(I)}}\right\}$$
and $E_j(\omega) \le \varepsilon$ for every $0 \le j < J - 1$ and $\omega \in [0, p_{j+1} - p_j]$,
then $c_j \ge \frac{\gamma^2}{2}$ and $|L_j(p_{j+1} - p_j)| \ge \frac{\gamma}{2}$ for every
$0 \le j < J - 1$ (and $c_{J-1} \ge \frac{\gamma^2}{2}$ if additionally $E_{J-1}(0) \le
\varepsilon$), and there exists $\tau \in \mathbb{C}$ with $|\tau| = 1$ such that
$$\|f - \tau \mathcal{R}\|_{L^\infty(I)} \le
  32 (J - 1) \frac{\max\{1, \|f\|_{L^\infty(I)}^2\}}{\min\{\gamma, \gamma^5\}}
    (\varepsilon + \varepsilon^2).$$ -/
theorem thm_abstract_bound_interval {σ β h : ℝ} {N H : ℕ} {samples : ℤ → ℤ → ℝ}
    {J : ℕ} {f : ℝ → ℂ} {p : Fin J → ℝ} {γ ε : ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M)
    (hcondP : SatisfiesCondP f p γ) (hε_pos : 0 < ε)
    (hε_hi : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
      (γ ^ 3 / (4 * linfNormOn (Set.Icc (p ⟨0, by have := hcondP.1; omega⟩)
        (p ⟨J - 1, by have := hcondP.1; omega⟩)) f)))
    (hE : ∀ (j : ℕ) (hj : j + 1 < J), ∀ ω ∈ Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩),
      approxErrorTerm σ β h N H samples f (p ⟨j, by omega⟩) ω ≤ ε) :
    let I := Set.Icc (p ⟨0, by have := hcondP.1; omega⟩)
      (p ⟨J - 1, by have := hcondP.1; omega⟩)
    (∀ (j : ℕ) (hj : j + 1 < J),
      γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨j, by omega⟩)) ∧
    (∀ (j : ℕ) (hj : j + 1 < J),
      γ / 2 ≤ ‖localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
        (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖) ∧
    (approxErrorTerm σ β h N H samples f (p ⟨J - 1, by have := hcondP.1; omega⟩) 0 ≤ ε →
      γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨J - 1, by have := hcondP.1; omega⟩)) ∧
    (∃ τ : ℂ, ‖τ‖ = 1 ∧
      linfNormOn I (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H samples p t) ≤
        32 * ((J - 1 : ℕ) : ℝ) * (max 1 (linfNormOn I f ^ 2) / min γ (γ ^ 5)) *
          (ε + ε ^ 2) ∧
      ∀ t ∈ I, ‖f t - τ * numericalApproxRoutine σ β h N H samples p t‖ ≤
        32 * ((J - 1 : ℕ) : ℝ) * (max 1 (linfNormOn I f ^ 2) / min γ (γ ^ 5)) *
          (ε + ε ^ 2)) ∧
    (⨅ τ : {z : ℂ // ‖z‖ = 1},
      linfNormOn I (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H samples p t)) ≤
      32 * ((J - 1 : ℕ) : ℝ) * (max 1 (linfNormOn I f ^ 2) / min γ (γ ^ 5)) *
        (ε + ε ^ 2) := by
  intro I
  obtain ⟨hJ2, hp_mono, hγ, hfp⟩ := hcondP
  have hJ0 : 0 < J := by omega
  have hJ1 : J - 1 < J := by omega
  obtain ⟨M_raw, hM_raw⟩ := hf_bdd
  have hb_I : BddAbove (Set.range fun t : I ↦ ‖f t.1‖) :=
    ⟨M_raw, by rintro _ ⟨⟨t, _⟩, rfl⟩; exact hM_raw t⟩
  have hp0_mem : p ⟨0, hJ0⟩ ∈ I := ⟨le_rfl, hp_mono.monotone (Nat.zero_le (J - 1))⟩
  have hI_ne : I.Nonempty := ⟨p ⟨0, hJ0⟩, hp0_mem⟩
  set Nf : ℝ := linfNormOn I f
  have hNf_ge : γ ≤ Nf := (hfp ⟨0, hJ0⟩).trans (norm_le_linfNormOn hb_I hp0_mem)
  have hNf_pos : 0 < Nf := lt_of_lt_of_le hγ hNf_ge
  have hsqrt8_gt : (2 : ℝ) < Real.sqrt 8 :=
    (Real.lt_sqrt zero_le_two).mpr (by norm_num)
  have hε_1 : ε ≤ γ ^ 2 / (2 * Real.sqrt 8) := hε_hi.trans (min_le_left _ _)
  have hε_2 : ε ≤ γ ^ 3 / (4 * Nf) := hε_hi.trans (min_le_right _ _)
  have hε_half_γ2 : ε ≤ γ ^ 2 / 2 :=
    hε_1.trans (div_le_div_of_nonneg_left (sq_nonneg γ) zero_lt_two (by linarith))
  have hcj_lo : ∀ (j : ℕ) (hj : j + 1 < J),
      γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨j, by omega⟩) := fun j hj ↦
    approxConstant_ge_half_sq hγ (hfp ⟨j, by omega⟩) hε_half_γ2
      (hE j hj 0 ⟨le_rfl, sub_nonneg.mpr (hp_mono.monotone (by omega : j ≤ j + 1))⟩)
  have hcj_last : approxErrorTerm σ β h N H samples f (p ⟨J - 1, hJ1⟩) 0 ≤ ε →
      γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨J - 1, hJ1⟩) :=
    approxConstant_ge_half_sq hγ (hfp ⟨J - 1, hJ1⟩) hε_half_γ2
  let Q : ℝ := ((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε)
  have hmin_γ12_pos : 0 < min γ (γ ^ 2) := lt_min hγ (sq_pos_of_pos hγ)
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlocal_bd : ∀ (j : ℕ) (hj : j + 1 < J) {ω : ℝ},
      ω ∈ Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩) →
      ‖f (p ⟨j, by omega⟩ + ω) -
          (f (p ⟨j, by omega⟩) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
            localReconstructive σ β h N H samples (p ⟨j, by omega⟩) ω‖ ≤
        (Real.sqrt 2 / γ) * ε + (Nf / γ ^ 2) * ε := fun j hj {ω} hω ↦ by
    have hpt_I : p ⟨j, by omega⟩ + ω ∈ I :=
      ⟨(hp_mono.monotone (Nat.zero_le j)).trans (le_add_of_nonneg_right hω.1),
        (by linarith [hω.2] : p ⟨j, by omega⟩ + ω ≤ p ⟨j + 1, hj⟩).trans
          (hp_mono.monotone (by omega : j + 1 ≤ J - 1))⟩
    have hstep3 := local_error_step3 hγ (hfp ⟨j, by omega⟩) (hcj_lo j hj)
      (norm_le_linfNormOn hb_I hpt_I)
    have hEω := hE j hj ω hω
    have hE0 := hE j hj 0 ⟨le_rfl, sub_nonneg.mpr (hp_mono.monotone (by omega : j ≤ j + 1))⟩
    exact hstep3.trans (add_le_add
      (mul_le_mul_of_nonneg_left hEω (by positivity))
      (mul_le_mul_of_nonneg_left hE0 (by positivity)))
  have hlocal_Q : ∀ (j : ℕ) (hj : j + 1 < J) {ω : ℝ},
      ω ∈ Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩) →
      ‖f (p ⟨j, by omega⟩ + ω) -
          (f (p ⟨j, by omega⟩) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
            localReconstructive σ β h N H samples (p ⟨j, by omega⟩) ω‖ ≤ Q :=
    fun j hj {ω} hω ↦ by
      refine (hlocal_bd j hj hω).trans ?_
      dsimp only [Q]
      have h1 : Real.sqrt 2 / γ ≤ (Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2) := by
        have hnum : Real.sqrt 2 ≤ Real.sqrt 2 * max 1 Nf :=
          le_mul_of_one_le_right (by positivity) (le_max_left 1 Nf)
        exact (div_le_div_of_nonneg_right hnum hγ.le).trans
          (div_le_div_of_nonneg_left (by positivity) hmin_γ12_pos (min_le_left _ _))
      have h2 : Nf / γ ^ 2 ≤ (Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2) := by
        have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
          (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
        have hnum : Nf ≤ Real.sqrt 2 * max 1 Nf :=
          (le_max_right 1 Nf).trans (le_mul_of_one_le_left (by positivity) hrt2)
        exact (div_le_div_of_nonneg_right hnum (sq_pos_of_pos hγ).le).trans
          (div_le_div_of_nonneg_left (by positivity) hmin_γ12_pos (min_le_right _ _))
      nlinarith [hε_pos]
  have hLj_lo : ∀ (j : ℕ) (hj : j + 1 < J),
      γ / 2 ≤ ‖localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
        (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖ := fun j hj ↦ by
    have hω_mem : p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ∈
        Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩) :=
      ⟨sub_nonneg.mpr (hp_mono.monotone (by omega : j ≤ j + 1)), le_rfl⟩
    have hbd := hlocal_bd j hj hω_mem
    rw [add_sub_cancel] at hbd
    have heps_a : (Real.sqrt 2 / γ) * ε ≤ γ / 4 := by
      have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq zero_le_two]
      have hε_1' : ε ≤ γ ^ 2 / (4 * Real.sqrt 2) := by
        rwa [h8, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at hε_1
      calc (Real.sqrt 2 / γ) * ε
          ≤ (Real.sqrt 2 / γ) * (γ ^ 2 / (4 * Real.sqrt 2)) :=
            mul_le_mul_of_nonneg_left hε_1' (by positivity)
        _ = γ / 4 := by field_simp [hγ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have heps_b : (Nf / γ ^ 2) * ε ≤ γ / 4 :=
      (mul_le_mul_of_nonneg_left hε_2 (by positivity)).trans_eq
        (by field_simp [hγ.ne', hNf_pos.ne'])
    have hdiff_half : ‖f (p ⟨j + 1, hj⟩) -
        (f (p ⟨j, by omega⟩) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
          localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
            (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖ ≤ γ / 2 := by linarith
    have hτ_j : ‖(f (p ⟨j, by omega⟩) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
        localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
          (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖ =
        ‖localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
          (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖ := by
      have hpos : 0 < ‖f (p ⟨j, by omega⟩)‖ := lt_of_lt_of_le hγ (hfp ⟨j, by omega⟩)
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self hpos.ne', one_mul]
    have hrev := norm_sub_norm_le (f (p ⟨j + 1, hj⟩))
      ((f (p ⟨j, by omega⟩) / (‖f (p ⟨j, by omega⟩)‖ : ℂ)) *
        localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
          (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩))
    rw [hτ_j] at hrev
    linarith [hfp ⟨j + 1, hj⟩]
  let τ : ℂ := f (p ⟨0, hJ0⟩) / (‖f (p ⟨0, hJ0⟩)‖ : ℂ)
  have hτ_norm : ‖τ‖ = 1 := by
    dsimp only [τ]
    have hpos : 0 < ‖f (p ⟨0, hJ0⟩)‖ := lt_of_lt_of_le hγ (hfp ⟨0, hJ0⟩)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have haccum := phase_accum_bound hJ0 hγ hfp hLj_lo
    (fun i hi ↦ by
      have h := hlocal_Q i hi ⟨sub_nonneg.mpr (hp_mono.monotone (by omega : i ≤ i + 1)), le_rfl⟩
      rwa [add_sub_cancel] at h)
  have hpt_err : ∀ t ∈ I,
      ‖f t - τ * numericalApproxRoutine σ β h N H samples p t‖ ≤
        Q + (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * (Nf + Q) := fun t ht ↦ by
    have hnonneg_tail : 0 ≤ (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * (Nf + Q) := by positivity
    by_cases ht0 : t = p ⟨0, hJ0⟩
    · subst ht0
      rw [numericalApproxRoutine_at_zero σ β h N H samples hJ0 p]
      have h0 := hlocal_Q 0 (by omega : 0 + 1 < J)
        (ω := 0) ⟨le_rfl, sub_nonneg.mpr (hp_mono.monotone (by omega : 0 ≤ 1))⟩
      rw [add_zero] at h0
      exact h0.trans (le_add_of_nonneg_right hnonneg_tail)
    · have ht_gt : p ⟨0, hJ0⟩ < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let ks := (Finset.univ : Finset (Fin J)).filter fun k ↦
        k.1 + 1 < J ∧ ∃ hk : k.1 + 1 < J, p k < t ∧ t ≤ p ⟨k.1 + 1, hk⟩
      have hks_ne : ks.Nonempty := by
        have hex : ∀ m : ℕ, (hm : m < J) → m ≥ 1 → t ≤ p ⟨m, hm⟩ →
            ∃ j : ℕ, ∃ hj : j + 1 < J, p ⟨j, by omega⟩ < t ∧ t ≤ p ⟨j + 1, hj⟩ := by
          intro m
          induction m with
          | zero => intro _ hm1; omega
          | succ n ihn =>
            intro hnJ _ htn
            by_cases hpn : p ⟨n, by omega⟩ < t
            · exact ⟨n, hnJ, hpn, htn⟩
            · have hle_n : t ≤ p ⟨n, by omega⟩ := le_of_not_gt hpn
              have hn1 : 1 ≤ n := by
                by_contra hn0
                have hzero : n = 0 := by omega
                subst hzero; linarith
              exact ihn (by omega) hn1 hle_n
        obtain ⟨j, hj, hjt1, hjt2⟩ := hex (J - 1) hJ1 (by omega) ht.2
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hj, hjt1, hjt2⟩⟩
      obtain ⟨j_fin, hj_mem⟩ := hks_ne
      obtain ⟨_, hj, _, hjt1, hjt2⟩ := Finset.mem_filter.mp hj_mem
      have hR_eq := numericalApproxRoutine_eq_on_Ioc σ β h N H samples hp_mono hj ⟨hjt1, hjt2⟩
      rw [hR_eq]
      let uj : ℂ := f (p ⟨j_fin.1, by omega⟩) / (‖f (p ⟨j_fin.1, by omega⟩)‖ : ℂ)
      let Lj_t : ℂ := localReconstructive σ β h N H samples
        (p ⟨j_fin.1, by omega⟩) (t - p ⟨j_fin.1, by omega⟩)
      have huj_norm : ‖uj‖ = 1 := by
        dsimp only [uj]
        have hpos : 0 < ‖f (p ⟨j_fin.1, by omega⟩)‖ :=
          lt_of_lt_of_le hγ (hfp ⟨j_fin.1, by omega⟩)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
      have hω_mem : t - p ⟨j_fin.1, by omega⟩ ∈
          Set.Icc 0 (p ⟨j_fin.1 + 1, hj⟩ - p ⟨j_fin.1, by omega⟩) :=
        ⟨sub_nonneg.mpr hjt1.le, by linarith⟩
      have hloc := hlocal_Q j_fin.1 hj hω_mem
      rw [add_sub_cancel] at hloc
      have hLj_bd : ‖Lj_t‖ ≤ Nf + Q := by
        have h1 : ‖uj * Lj_t‖ ≤ ‖f t‖ + ‖f t - uj * Lj_t‖ := by
          have h0 := norm_sub_le (f t) (f t - uj * Lj_t)
          rw [sub_sub_cancel] at h0; linarith
        rw [norm_mul, huj_norm, one_mul] at h1
        exact h1.trans (add_le_add (norm_le_linfNormOn hb_I ht) hloc)
      have hacc_j := haccum j_fin.1 (by omega)
      have hj_le : (j_fin.1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j_fin.1 ≤ J - 1)
      have hsync : ‖uj * Lj_t - τ * (approxPhasePrefix σ β h N H samples p j_fin.1 * Lj_t)‖ ≤
          (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * (Nf + Q) := by
        rw [← mul_assoc τ, ← sub_mul, norm_mul]
        refine (mul_le_mul hacc_j hLj_bd (norm_nonneg _) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) hγ.le) hQ_nn) (by positivity)
      exact (norm_sub_le_norm_sub_add_norm_sub (f t) (uj * Lj_t) _).trans
        (add_le_add hloc hsync)
  have halg_bound : Q + (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * (Nf + Q) ≤
      32 * ((J - 1 : ℕ) : ℝ) * (max 1 (Nf ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
    have hJ_ge1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - 1)
    set M2 : ℝ := max 1 (Nf ^ 2)
    set G5 : ℝ := min γ (γ ^ 5)
    have hM2_pos : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_left 1 (Nf ^ 2))
    have hG5_pos : 0 < G5 := lt_min hγ (pow_pos hγ 5)
    have hNf_le_M2 : max 1 Nf ≤ M2 := by
      refine max_le (le_max_left 1 (Nf ^ 2)) ?_
      rcases le_or_gt Nf 1 with h1 | hgt
      · exact h1.trans (le_max_left 1 (Nf ^ 2))
      · exact (by nlinarith : Nf ≤ Nf ^ 2).trans (le_max_right 1 (Nf ^ 2))
    have hNf_mul_max : Nf * max 1 Nf ≤ M2 := by
      rcases le_or_gt Nf 1 with h1 | hgt
      · rw [max_eq_left h1, mul_one]; exact h1.trans (le_max_left 1 (Nf ^ 2))
      · rw [max_eq_right hgt.le, ← sq]; exact le_max_right 1 (Nf ^ 2)
    have hmax_sq_le : (max 1 Nf) ^ 2 = M2 := by
      dsimp only [M2]
      rcases le_or_gt Nf 1 with h1 | hgt
      · rw [max_eq_left h1, one_pow, max_eq_left (by nlinarith : Nf ^ 2 ≤ 1)]
      · rw [max_eq_right hgt.le, max_eq_right (by nlinarith : 1 ≤ Nf ^ 2)]
    have hG_pow : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → G5 ≤ γ ^ k := fun k hk1 hk5 ↦ by
      rcases le_or_gt γ 1 with hγ1 | hgt1
      · exact (min_le_right γ (γ ^ 5)).trans (pow_le_pow_of_le_one hγ.le hγ1 hk5)
      · exact (min_le_left γ (γ ^ 5)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hgt1.le hk1)
    have hG_min12 : G5 ≤ min γ (γ ^ 2) :=
      le_min (min_le_left _ _) (hG_pow 2 (by omega) (by omega))
    have hG_prod1 : G5 ≤ γ * min γ (γ ^ 2) := by
      rcases le_or_gt γ 1 with hγ1 | hgt1
      · rw [min_eq_right (by nlinarith : γ ^ 2 ≤ γ), show γ * γ ^ 2 = γ ^ 3 by ring]
        exact hG_pow 3 (by omega) (by omega)
      · rw [min_eq_left (by nlinarith : γ ≤ γ ^ 2), ← sq]
        exact hG_pow 2 (by omega) (by omega)
    have hG_prod2 : G5 ≤ γ * (min γ (γ ^ 2)) ^ 2 := by
      rcases le_or_gt γ 1 with hγ1 | hgt1
      · rw [min_eq_right (by nlinarith : γ ^ 2 ≤ γ), show γ * (γ ^ 2) ^ 2 = γ ^ 5 by ring]
        exact min_le_right _ _
      · rw [min_eq_left (by nlinarith : γ ≤ γ ^ 2), show γ * γ ^ 2 = γ ^ 3 by ring]
        exact hG_pow 3 (by omega) (by omega)
    have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have ht1 : Q ≤ 3 * ((J - 1 : ℕ) : ℝ) * (M2 / G5) * ε := by
      dsimp only [Q]
      have hfrac : (Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2) ≤ (3 / 2) * (M2 / G5) := by
        calc (Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)
            ≤ ((3 / 2) * M2) / min γ (γ ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul hrt2_le hNf_le_M2
                (by positivity) (by norm_num)) hmin_γ12_pos.le
          _ ≤ ((3 / 2) * M2) / G5 :=
              div_le_div_of_nonneg_left (by positivity) hG5_pos hG_min12
          _ = (3 / 2) * (M2 / G5) := by ring
      have hmul1 : ((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε) ≤
          3 * (M2 / G5) * ε :=
        (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (by ring)
      have hmulJ : 3 * (M2 / G5) * ε ≤ 3 * ((J - 1 : ℕ) : ℝ) * (M2 / G5) * ε := by
        have hpos_rhs : 0 ≤ (M2 / G5) * ε := by positivity
        nlinarith
      exact hmul1.trans hmulJ
    have ht2 : (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * Nf ≤
        12 * ((J - 1 : ℕ) : ℝ) * (M2 / G5) * ε := by
      dsimp only [Q]
      have hrew : (4 * ((J - 1 : ℕ) : ℝ) / γ) *
          (((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε)) * Nf =
          8 * ((J - 1 : ℕ) : ℝ) * ε *
            ((Real.sqrt 2 * (Nf * max 1 Nf)) / (γ * min γ (γ ^ 2))) := by
        field_simp [hγ.ne', hmin_γ12_pos.ne']; ring
      rw [hrew]
      have hfrac : (Real.sqrt 2 * (Nf * max 1 Nf)) / (γ * min γ (γ ^ 2)) ≤
          (3 / 2) * (M2 / G5) := by
        calc (Real.sqrt 2 * (Nf * max 1 Nf)) / (γ * min γ (γ ^ 2))
            ≤ ((3 / 2) * M2) / (γ * min γ (γ ^ 2)) :=
              div_le_div_of_nonneg_right (mul_le_mul hrt2_le hNf_mul_max
                (by positivity) (by norm_num)) (by positivity)
          _ ≤ ((3 / 2) * M2) / G5 :=
              div_le_div_of_nonneg_left (by positivity) hG5_pos hG_prod1
          _ = (3 / 2) * (M2 / G5) := by ring
      exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by ring)
    have ht3 : (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * Q ≤
        32 * ((J - 1 : ℕ) : ℝ) * (M2 / G5) * ε ^ 2 := by
      dsimp only [Q]
      have hrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hrew : (4 * ((J - 1 : ℕ) : ℝ) / γ) *
          (((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε)) *
          (((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε)) =
          32 * ((J - 1 : ℕ) : ℝ) * ε ^ 2 *
            (M2 / (γ * (min γ (γ ^ 2)) ^ 2)) := by
        rw [← hmax_sq_le]
        calc (4 * ((J - 1 : ℕ) : ℝ) / γ) *
              (((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε)) *
              (((Real.sqrt 2 * max 1 Nf) / min γ (γ ^ 2)) * (2 * ε))
            = 16 * ((J - 1 : ℕ) : ℝ) * ε ^ 2 *
                (((Real.sqrt 2 * Real.sqrt 2) * (max 1 Nf) ^ 2) /
                  (γ * (min γ (γ ^ 2)) ^ 2)) := by
              field_simp [hγ.ne', hmin_γ12_pos.ne']; ring
          _ = 32 * ((J - 1 : ℕ) : ℝ) * ε ^ 2 *
                ((max 1 Nf) ^ 2 / (γ * (min γ (γ ^ 2)) ^ 2)) := by
              rw [hrt2_sq]; ring
      rw [hrew]
      have hfrac : M2 / (γ * (min γ (γ ^ 2)) ^ 2) ≤ M2 / G5 :=
        div_le_div_of_nonneg_left hM2_pos.le hG5_pos hG_prod2
      exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (by ring)
    have hexpand : Q + (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * (Nf + Q) =
        Q + (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * Nf +
          (4 * ((J - 1 : ℕ) : ℝ) / γ) * Q * Q := by ring
    have hcoeff_pos : 0 ≤ ((J - 1 : ℕ) : ℝ) * (M2 / G5) * ε := by positivity
    rw [hexpand]
    linarith [ht1, ht2, ht3]
  have hsup_le : linfNormOn I (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H samples p t) ≤
      32 * ((J - 1 : ℕ) : ℝ) * (max 1 (Nf ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) :=
    linfNormOn_le hI_ne fun t ht ↦ (hpt_err t ht).trans halg_bound
  refine ⟨hcj_lo, hLj_lo, hcj_last,
    ⟨τ, hτ_norm, hsup_le, fun t ht ↦ (hpt_err t ht).trans halg_bound⟩, ?_⟩
  have hbdd_inf : BddBelow (Set.range fun u : {z : ℂ // ‖z‖ = 1} ↦
      linfNormOn I (fun t ↦ f t - u.1 * numericalApproxRoutine σ β h N H samples p t)) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact linfNormOn_nonneg _ _⟩
  exact (ciInf_le hbdd_inf ⟨τ, hτ_norm⟩).trans hsup_le

/-- Specialization of the abstract numerical reconstruction error bound to the symmetric interval
$[-s, s]$ for a bounded function $f : \mathbb{R} \to \mathbb{C}$ satisfying Condition **(P)** on
$-s = p_0 < p_1 < \dots < p_{J-1} = s$ with parameter $\gamma > 0$. -/
theorem thm_abstract_bound {σ β h s : ℝ} {N H : ℕ} {samples : ℤ → ℤ → ℝ}
    {J : ℕ} {f : ℝ → ℂ} {p : Fin J → ℝ} {γ ε : ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖f t‖ ≤ M)
    (hcondP : SatisfiesCondP f p γ)
    (hp0 : p ⟨0, by have := hcondP.1; omega⟩ = -s)
    (hpJ : p ⟨J - 1, by have := hcondP.1; omega⟩ = s)
    (hε_pos : 0 < ε)
    (hε_hi : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
      (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)))
    (hE : ∀ (j : ℕ) (hj : j + 1 < J), ∀ ω ∈ Set.Icc 0 (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩),
      approxErrorTerm σ β h N H samples f (p ⟨j, by omega⟩) ω ≤ ε) :
    (∀ (j : ℕ) (hj : j + 1 < J),
      γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨j, by omega⟩)) ∧
    (∀ (j : ℕ) (hj : j + 1 < J),
      γ / 2 ≤ ‖localReconstructive σ β h N H samples (p ⟨j, by omega⟩)
        (p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩)‖) ∧
    (approxErrorTerm σ β h N H samples f (p ⟨J - 1, by have := hcondP.1; omega⟩) 0 ≤ ε →
      γ ^ 2 / 2 ≤ approxConstant σ β h N H samples (p ⟨J - 1, by have := hcondP.1; omega⟩)) ∧
    (∃ τ : ℂ, ‖τ‖ = 1 ∧
      linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H samples p t) ≤
        32 * ((J - 1 : ℕ) : ℝ) *
          (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)) ∧
    (⨅ τ : {z : ℂ // ‖z‖ = 1},
      linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H samples p t)) ≤
      32 * ((J - 1 : ℕ) : ℝ) *
        (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2) := by
  have hI : Set.Icc (p ⟨0, by have := hcondP.1; omega⟩)
      (p ⟨J - 1, by have := hcondP.1; omega⟩) = Set.Icc (-s) s := by rw [hp0, hpJ]
  have hε_hi' : ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
      (γ ^ 3 / (4 * linfNormOn (Set.Icc (p ⟨0, by have := hcondP.1; omega⟩)
        (p ⟨J - 1, by have := hcondP.1; omega⟩)) f)) := by rwa [hI]
  obtain ⟨hc1, hL, hc2, ⟨τ, hτ, hsup, _⟩, hinf⟩ :=
    thm_abstract_bound_interval hf_bdd hcondP hε_pos hε_hi' hE
  rw [hI] at hsup hinf
  exact ⟨hc1, hL, hc2, ⟨τ, hτ, hsup⟩, hinf⟩

end Papers.arxiv_2109_02494
end
