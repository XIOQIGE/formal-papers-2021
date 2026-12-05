module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.RBFInterpolation

/-!
# Two-Point Inverse Multi-Quadratic (IMQ) RBF Interpolation (`arXiv:2105.05446`, Section 2.1)

This module formalizes Section 2.1 (``, ``–``) of Samala
Rathan and Deepit Shah, *Construction and comparative study of Euler method with adaptive IQ and
IMQ-RBFs* (`arXiv:2105.05446`, `Adaptive-Euler.tex`), bridging
`imqPhi` directly to `RadialBasis.inverseMultiquadric` and
`RadialBasis.unnormalizedMultiquadricKernel`.

## Main declarations

* `Papers.arxiv_2105_05446.imqPhi`, `Papers.arxiv_2105_05446.imqPhi_pos`,
  `Papers.arxiv_2105_05446.imqPhi_eq_inv_sqrt`,
  `Papers.arxiv_2105_05446.imqPhi_eq_unnormalizedMultiquadricKernel`.
* `Papers.arxiv_2105_05446.imqTwoPointLambda0`,
  `Papers.arxiv_2105_05446.imqTwoPointLambda1`,
  `Papers.arxiv_2105_05446.imqTwoPointMatrix_det`,
  `Papers.arxiv_2105_05446.imqTwoPointMatrix_det_ne_zero`,
  `Papers.arxiv_2105_05446.existsUnique_imqTwoPoint_coeffs`,
  `Papers.arxiv_2105_05446.imqTwoPoint_interpolates`,
  `Papers.arxiv_2105_05446.eq_imqTwoPointLambda`.
* `Papers.arxiv_2105_05446.hasDerivAt_imqPhi`,
  `Papers.arxiv_2105_05446.hasDerivAt_imqTwoPointInterpolant`,
  `Papers.arxiv_2105_05446.hasDerivAt_imqTwoPointInterpolant_fst_eq2`,
  `Papers.arxiv_2105_05446.imqTwoPointDeriv`,
  `Papers.arxiv_2105_05446.hasDerivAt_imqTwoPointInterpolant_fst`,
  `Papers.arxiv_2105_05446.continuous_imqTwoPointDeriv`,
  `Papers.arxiv_2105_05446.tendsto_imqTwoPointDeriv_zero`,
  `Papers.arxiv_2105_05446.tendsto_deriv_imqTwoPointInterpolant_zero`.

## Source correspondence

`Adaptive-Euler.tex`, Section 2.1 (``):
* IMQ profile & two-point system: `imqPhi`, `imqPhi_eq_inv_sqrt`,
  `imqPhi_eq_unnormalizedMultiquadricKernel`, `imqTwoPointMatrix_det`,
  `imqTwoPointMatrix_det_ne_zero`, `imqTwoPointLambda0`, `imqTwoPointLambda1`,
  `existsUnique_imqTwoPoint_coeffs`, `imqTwoPoint_interpolates`, `eq_imqTwoPointLambda`.
* Interpolant derivative (``, ``, $\varepsilon \to 0$ limit):
  `hasDerivAt_imqPhi`, `hasDerivAt_imqTwoPointInterpolant`,
  `hasDerivAt_imqTwoPointInterpolant_fst_eq2`, `imqTwoPointDeriv`,
  `hasDerivAt_imqTwoPointInterpolant_fst`, `continuous_imqTwoPointDeriv`,
  `tendsto_imqTwoPointDeriv_zero`, `tendsto_deriv_imqTwoPointInterpolant_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter RadialBasis
open scoped Matrix Topology

/-- The inverse multi-quadratic radial basis profile
$\phi(r, \varepsilon) = (1 + \varepsilon^2 r^2)^{-1/2}$, defined via
`RadialBasis.inverseMultiquadric`. -/
noncomputable def imqPhi (r ε : ℝ) : ℝ :=
  inverseMultiquadric 1 (ε * r)

/-- Definitional unfolding of `imqPhi`. -/
theorem imqPhi_def (r ε : ℝ) : imqPhi r ε = inverseMultiquadric 1 (ε * r) := by rfl

@[simp, grind =]
theorem imqPhi_neg_left (r ε : ℝ) : imqPhi (-r) ε = imqPhi r ε := by
  simp [imqPhi_def]

@[simp, grind =]
theorem imqPhi_neg_right (r ε : ℝ) : imqPhi r (-ε) = imqPhi r ε := by
  simp [imqPhi_def]

@[simp, grind =]
theorem imqPhi_abs (r ε : ℝ) : imqPhi |r| ε = imqPhi r ε := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr, imqPhi_neg_left]

@[simp, grind =]
theorem imqPhi_zero_left (ε : ℝ) : imqPhi 0 ε = 1 := by
  rw [imqPhi_def, inverseMultiquadric_eq_inv_sqrt]
  simp

@[simp, grind =]
theorem imqPhi_zero_right (r : ℝ) : imqPhi r 0 = 1 := by
  rw [imqPhi_def, inverseMultiquadric_eq_inv_sqrt]
  simp

/-- Strict positivity of `imqPhi r ε` for all $r, \varepsilon \in \mathbb{R}$. -/
theorem imqPhi_pos (r ε : ℝ) : 0 < imqPhi r ε := by
  rw [imqPhi_def, inverseMultiquadric_def]
  exact unnormalizedMultiquadric_pos (-1) one_ne_zero (ε * r)

/-- Closed-form square-root formula `imqPhi r ε = (Real.sqrt (1 + ε ^ 2 * r ^ 2))⁻¹`. -/
theorem imqPhi_eq_inv_sqrt (r ε : ℝ) :
    imqPhi r ε = (Real.sqrt (1 + ε ^ 2 * r ^ 2))⁻¹ := by
  rw [imqPhi_def, inverseMultiquadric_eq_inv_sqrt, one_pow, mul_pow]

/-- Bridge between `imqPhi` and the canonical seminormed multiquadric kernel
`RadialBasis.unnormalizedMultiquadricKernel`. -/
theorem imqPhi_eq_unnormalizedMultiquadricKernel (x y ε : ℝ) :
    imqPhi |x - y| ε = unnormalizedMultiquadricKernel (-1) 1 (ε * x) (ε * y) := by
  rw [imqPhi_abs, imqPhi_def, inverseMultiquadric_def, unnormalizedMultiquadricKernel_def,
    unnormalizedMultiquadric_def, unnormalizedMultiquadric_def]
  congr 2
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- Expansion coefficient $\lambda_0$ for two-point IMQ-RBF interpolation at step $h = x_1 - x_0$
with data $(u_0, u_1)$ and shape parameter $\varepsilon$. -/
noncomputable def imqTwoPointLambda0 (u₀ u₁ h ε : ℝ) : ℝ :=
  (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2) * (u₀ - u₁ / Real.sqrt (1 + ε ^ 2 * h ^ 2))

/-- Definitional unfolding of `imqTwoPointLambda0`. -/
theorem imqTwoPointLambda0_def (u₀ u₁ h ε : ℝ) :
    imqTwoPointLambda0 u₀ u₁ h ε =
      (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2) * (u₀ - u₁ / Real.sqrt (1 + ε ^ 2 * h ^ 2)) := by rfl

/-- Expansion coefficient $\lambda_1$ for two-point IMQ-RBF interpolation at step $h = x_1 - x_0$
with data $(u_0, u_1)$ and shape parameter $\varepsilon$. -/
noncomputable def imqTwoPointLambda1 (u₀ u₁ h ε : ℝ) : ℝ :=
  (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2) * (u₁ - u₀ / Real.sqrt (1 + ε ^ 2 * h ^ 2))

/-- Definitional unfolding of `imqTwoPointLambda1`. -/
theorem imqTwoPointLambda1_def (u₀ u₁ h ε : ℝ) :
    imqTwoPointLambda1 u₀ u₁ h ε =
      (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2) * (u₁ - u₀ / Real.sqrt (1 + ε ^ 2 * h ^ 2)) := by rfl

/-- Exact determinant of the two-point IMQ-RBF interpolation matrix. -/
theorem imqTwoPointMatrix_det (x₀ x₁ ε : ℝ) :
    (rbfMatrix imqPhi ![x₀, x₁] (fun _ ↦ ε)).det =
      ε ^ 2 * (x₁ - x₀) ^ 2 / (1 + ε ^ 2 * (x₁ - x₀) ^ 2) := by
  rw [rbfMatrix_two_const imqPhi imqPhi_zero_left, symmTwoByTwo_det, imqPhi_abs,
    imqPhi_eq_inv_sqrt, inv_pow, Real.sq_sqrt (by positivity)]
  have hpos : 0 < 1 + ε ^ 2 * (x₁ - x₀) ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

private lemma imq_offDiag_sq_lt_one {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) :
    (imqPhi |x₁ - x₀| ε) ^ 2 < 1 := by
  rw [imqPhi_abs, imqPhi_eq_inv_sqrt, inv_pow, Real.sq_sqrt (by positivity)]
  have hlt : 1 < 1 + ε ^ 2 * (x₁ - x₀) ^ 2 := by
    have hsq : 0 < ε ^ 2 * (x₁ - x₀) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
    linarith
  exact inv_lt_one_of_one_lt₀ hlt

/-- Nonsingularity of the two-point IMQ-RBF interpolation matrix for $\varepsilon \ne 0$ and
distinct nodes $x_1 \ne x_0$. -/
theorem imqTwoPointMatrix_det_ne_zero {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) :
    (rbfMatrix imqPhi ![x₀, x₁] (fun _ ↦ ε)).det ≠ 0 := by
  rw [rbfMatrix_two_const imqPhi imqPhi_zero_left]
  exact symmTwoByTwo_det_ne_zero (imq_offDiag_sq_lt_one hε hx)

/-- Unique solvability of the two-point IMQ-RBF interpolation problem for $\varepsilon \ne 0$ and
$x_1 \ne x_0$. -/
theorem existsUnique_imqTwoPoint_coeffs {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) (u₀ u₁ : ℝ) :
    ∃! lam : Fin 2 → ℝ,
      rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀ ∧
        rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁ := by
  have ha := (imq_offDiag_sq_lt_one hε hx).ne
  refine ⟨![(u₀ - imqPhi |x₁ - x₀| ε * u₁) / (1 - (imqPhi |x₁ - x₀| ε) ^ 2),
      (u₁ - imqPhi |x₁ - x₀| ε * u₀) / (1 - (imqPhi |x₁ - x₀| ε) ^ 2)], ?_, ?_⟩
  · exact (twoPoint_interpolates_iff_symmTwoByTwo imqPhi imqPhi_zero_left ha _ u₀ u₁).mpr rfl
  · intro lam hlam
    exact (twoPoint_interpolates_iff_symmTwoByTwo imqPhi imqPhi_zero_left ha lam u₀ u₁).mp hlam

private lemma imqTwoPoint_coeffs_eq_inv_solve {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀)
    (u₀ u₁ : ℝ) :
    ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] =
      ![(u₀ - imqPhi |x₁ - x₀| ε * u₁) / (1 - (imqPhi |x₁ - x₀| ε) ^ 2),
        (u₁ - imqPhi |x₁ - x₀| ε * u₀) / (1 - (imqPhi |x₁ - x₀| ε) ^ 2)] := by
  set h := x₁ - x₀
  set s := Real.sqrt (1 + ε ^ 2 * h ^ 2)
  have hh : h ≠ 0 := sub_ne_zero.mpr hx
  have hy_pos : 0 < 1 + ε ^ 2 * h ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
  have hsq : s ^ 2 = 1 + ε ^ 2 * h ^ 2 := Real.sq_sqrt hy_pos.le
  have hden : 1 - s⁻¹ ^ 2 = ε ^ 2 * h ^ 2 / (1 + ε ^ 2 * h ^ 2) := by
    rw [inv_pow, hsq]
    field_simp
    ring
  have h0 : imqTwoPointLambda0 u₀ u₁ h ε =
      (u₀ - imqPhi |h| ε * u₁) / (1 - (imqPhi |h| ε) ^ 2) := by
    rw [imqTwoPointLambda0_def, imqPhi_abs, imqPhi_eq_inv_sqrt]
    change (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2) * (u₀ - u₁ / s) =
      (u₀ - s⁻¹ * u₁) / (1 - s⁻¹ ^ 2)
    rw [hden]
    field_simp [hε, hh, hy_pos.ne', hs_pos.ne']
  have h1 : imqTwoPointLambda1 u₀ u₁ h ε =
      (u₁ - imqPhi |h| ε * u₀) / (1 - (imqPhi |h| ε) ^ 2) := by
    rw [imqTwoPointLambda1_def, imqPhi_abs, imqPhi_eq_inv_sqrt]
    change (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2) * (u₁ - u₀ / s) =
      (u₁ - s⁻¹ * u₀) / (1 - s⁻¹ ^ 2)
    rw [hden]
    field_simp [hε, hh, hy_pos.ne', hs_pos.ne']
  exact congrArg₂ (fun a b ↦ ![a, b]) h0 h1

/-- The explicit coefficient pair `(imqTwoPointLambda0, imqTwoPointLambda1)` satisfies the
two-point IMQ-RBF interpolation conditions at $x_0$ and $x_1$. -/
theorem imqTwoPoint_interpolates {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) (u₀ u₁ : ℝ) :
    rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] x₀ = u₀ ∧
      rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] x₁ =
          u₁ := by
  rw [imqTwoPoint_coeffs_eq_inv_solve hε hx u₀ u₁]
  exact (twoPoint_interpolates_iff_symmTwoByTwo imqPhi imqPhi_zero_left
    (imq_offDiag_sq_lt_one hε hx).ne _ u₀ u₁).mpr rfl

/-- Uniqueness characterization: any coefficient vector interpolating $(u_0, u_1)$ at $(x_0, x_1)$
via `imqPhi` with $\varepsilon \ne 0$ and $x_1 \ne x_0$ equals
`![imqTwoPointLambda0 ..., imqTwoPointLambda1 ...]`. -/
theorem eq_imqTwoPointLambda {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) {u₀ u₁ : ℝ}
    {lam : Fin 2 → ℝ}
    (h0 : rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀)
    (h1 : rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁) :
    lam = ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] := by
  rw [imqTwoPoint_coeffs_eq_inv_solve hε hx u₀ u₁]
  exact (twoPoint_interpolates_iff_symmTwoByTwo imqPhi imqPhi_zero_left
    (imq_offDiag_sq_lt_one hε hx).ne lam u₀ u₁).mp ⟨h0, h1⟩

/-- Global derivative of the shifted IMQ basis function $s \mapsto \phi(\lvert s - c \rvert,
\varepsilon)$. -/
theorem hasDerivAt_imqPhi (c ε t : ℝ) :
    HasDerivAt (fun s ↦ imqPhi |s - c| ε)
      (-((t - c) * ε ^ 2 / (1 + ε ^ 2 * (t - c) ^ 2) ^ (3 / 2 : ℝ))) t := by
  have hfun : (fun s ↦ imqPhi |s - c| ε) =
      fun s ↦ (Real.sqrt (1 + ε ^ 2 * (s - c) ^ 2))⁻¹ := by
    ext s
    rw [imqPhi_abs, imqPhi_eq_inv_sqrt]
  rw [hfun]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + ε ^ 2 * (s - c) ^ 2)
      (ε ^ 2 * (2 * (t - c) ^ 1 * 1)) t :=
    ((hsub.pow 2).const_mul (ε ^ 2)).const_add 1
  have hy_pos : 0 < 1 + ε ^ 2 * (t - c) ^ 2 := by positivity
  set y := 1 + ε ^ 2 * (t - c) ^ 2
  set s := Real.sqrt y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
  have hderiv := (hinner.sqrt hy_pos.ne').inv hs_pos.ne'
  have hrpow : y ^ (3 / 2 : ℝ) = y * s := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hy_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : s ^ 2 = y := Real.sq_sqrt hy_pos.le
  convert hderiv using 1
  change -((t - c) * ε ^ 2 / y ^ (3 / 2 : ℝ)) =
    -(ε ^ 2 * (2 * (t - c) ^ 1 * 1) / (2 * s)) / s ^ 2
  rw [hrpow, pow_one, mul_one]
  field_simp [hs_pos.ne', hy_pos.ne']
  rw [hsq]

/-- Global derivative of the two-point IMQ-RBF interpolant. -/
theorem hasDerivAt_imqTwoPointInterpolant (x₀ x₁ ε : ℝ) (lam : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam)
      (-(lam 0 * (t - x₀) * ε ^ 2 / (1 + ε ^ 2 * (t - x₀) ^ 2) ^ (3 / 2 : ℝ)) -
        lam 1 * (t - x₁) * ε ^ 2 / (1 + ε ^ 2 * (t - x₁) ^ 2) ^ (3 / 2 : ℝ)) t := by
  have hd := hasDerivAt_twoPointInterpolant imqPhi x₀ x₁ ε lam
    (hasDerivAt_imqPhi x₀ ε t) (hasDerivAt_imqPhi x₁ ε t)
  convert hd using 1
  ring

/-- Nodal derivative formula `` for the two-point IMQ-RBF interpolant at $x_0$. -/
theorem hasDerivAt_imqTwoPointInterpolant_fst_eq2 (x₀ x₁ ε : ℝ) (lam : Fin 2 → ℝ) :
    HasDerivAt (rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam)
      (lam 1 * ε ^ 2 * (x₁ - x₀) / (1 + ε ^ 2 * (x₁ - x₀) ^ 2) ^ (3 / 2 : ℝ)) x₀ := by
  have hd := hasDerivAt_imqTwoPointInterpolant x₀ x₁ ε lam x₀
  convert hd using 1
  have hsq : (x₀ - x₁) ^ 2 = (x₁ - x₀) ^ 2 := by ring
  rw [sub_self, mul_zero, zero_mul, zero_div, neg_zero, zero_sub, hsq]
  ring

/-- Closed-form IMQ-RBF two-point nodal derivative
$\frac{u_1 \sqrt{1 + \varepsilon^2 h^2} - u_0}{(1 + \varepsilon^2 h^2) h}$ (``). -/
noncomputable def imqTwoPointDeriv (u₀ u₁ h ε : ℝ) : ℝ :=
  (u₁ * Real.sqrt (1 + ε ^ 2 * h ^ 2) - u₀) / ((1 + ε ^ 2 * h ^ 2) * h)

/-- Definitional unfolding of `imqTwoPointDeriv`. -/
theorem imqTwoPointDeriv_def (u₀ u₁ h ε : ℝ) :
    imqTwoPointDeriv u₀ u₁ h ε =
      (u₁ * Real.sqrt (1 + ε ^ 2 * h ^ 2) - u₀) / ((1 + ε ^ 2 * h ^ 2) * h) := by rfl

/-- At shape parameter $\varepsilon = 0$, `imqTwoPointDeriv` reduces to the forward difference
quotient $(u_1 - u_0) / h$. -/
@[simp, grind =]
theorem imqTwoPointDeriv_zero_param (u₀ u₁ h : ℝ) :
    imqTwoPointDeriv u₀ u₁ h 0 = (u₁ - u₀) / h := by
  simp [imqTwoPointDeriv_def]

/-- Closed-form derivative `` of the unique two-point IMQ-RBF interpolant at $x_0$ for
$\varepsilon \ne 0$ and $x_1 - x_0 \ne 0$. -/
theorem hasDerivAt_imqTwoPointInterpolant_fst {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ - x₀ ≠ 0)
    (u₀ u₁ : ℝ) :
    HasDerivAt
      (rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε])
      (imqTwoPointDeriv u₀ u₁ (x₁ - x₀) ε) x₀ := by
  have hd := hasDerivAt_imqTwoPointInterpolant_fst_eq2 x₀ x₁ ε
    ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε]
  convert hd using 1
  simp only [Matrix.cons_val_one, imqTwoPointLambda1_def, imqTwoPointDeriv_def]
  set h := x₁ - x₀
  set y := 1 + ε ^ 2 * h ^ 2
  set s := Real.sqrt y
  have hy_pos : 0 < y := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
  have hrpow : y ^ (3 / 2 : ℝ) = y * s := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hy_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : s ^ 2 = y := Real.sq_sqrt hy_pos.le
  change (u₁ * s - u₀) / (y * h) =
    y / (ε ^ 2 * h ^ 2) * (u₁ - u₀ / s) * ε ^ 2 * h / y ^ (3 / 2 : ℝ)
  rw [hrpow]
  have h2 : ε ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero 2 hx)
  field_simp [hx, hy_pos.ne', hs_pos.ne', h2]
  rw [hsq]
  ring

/-- Derivative at $x_0$ of any two-point IMQ-RBF interpolant matching $(u_0, u_1)$ at $(x_0, x_1)$
with $\varepsilon \ne 0$ and $x_1 \ne x_0$. -/
theorem hasDerivAt_imqTwoPointInterpolant_fst_of_interpolates {x₀ x₁ ε : ℝ} (hε : ε ≠ 0)
    (hx : x₁ ≠ x₀) {u₀ u₁ : ℝ} {lam : Fin 2 → ℝ}
    (h0 : rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀)
    (h1 : rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁) :
    HasDerivAt (rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε) lam)
      (imqTwoPointDeriv u₀ u₁ (x₁ - x₀) ε) x₀ := by
  rw [eq_imqTwoPointLambda hε hx h0 h1]
  exact hasDerivAt_imqTwoPointInterpolant_fst hε (sub_ne_zero.mpr hx) u₀ u₁

/-- Continuity of `imqTwoPointDeriv u₀ u₁ h` in the shape parameter $\varepsilon$ whenever
$h \ne 0$. -/
theorem continuous_imqTwoPointDeriv (u₀ u₁ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Continuous (imqTwoPointDeriv u₀ u₁ h) := by
  have hfun : imqTwoPointDeriv u₀ u₁ h =
      fun ε ↦ (u₁ * Real.sqrt (1 + ε ^ 2 * h ^ 2) - u₀) / ((1 + ε ^ 2 * h ^ 2) * h) :=
    funext (imqTwoPointDeriv_def u₀ u₁ h)
  rw [hfun]
  refine Continuous.div ?_ ?_ (fun ε ↦ mul_ne_zero (by positivity) hh)
  · exact (continuous_const.mul (Continuous.sqrt (by fun_prop))).sub continuous_const
  · exact (by fun_prop)

/-- Forward-difference limit as $\varepsilon \to 0$ of `imqTwoPointDeriv u₀ u₁ h ε` for
$h \ne 0$. -/
theorem tendsto_imqTwoPointDeriv_zero (u₀ u₁ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Tendsto (fun ε ↦ imqTwoPointDeriv u₀ u₁ h ε) (𝓝 0) (𝓝 ((u₁ - u₀) / h)) := by
  simpa only [imqTwoPointDeriv_zero_param] using
    (continuous_imqTwoPointDeriv u₀ u₁ hh).tendsto 0

/-- Forward-difference limit as $\varepsilon \to 0$ ($\varepsilon \ne 0$) of the derivative at
$x_0$ of the actual two-point IMQ-RBF interpolant. -/
theorem tendsto_deriv_imqTwoPointInterpolant_zero {x₀ x₁ : ℝ} (hx : x₁ ≠ x₀) (u₀ u₁ : ℝ) :
    Tendsto
      (fun ε ↦ deriv (rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε,
          imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε]) x₀)
      (𝓝[≠] 0) (𝓝 ((u₁ - u₀) / (x₁ - x₀))) := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hev : (fun ε ↦ deriv (rbfInterpolant imqPhi ![x₀, x₁] (fun _ ↦ ε)
      ![imqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε,
        imqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε]) x₀) =ᶠ[𝓝[≠] 0]
      (fun ε ↦ imqTwoPointDeriv u₀ u₁ (x₁ - x₀) ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hasDerivAt_imqTwoPointInterpolant_fst hε hx' u₀ u₁).deriv
  exact ((tendsto_imqTwoPointDeriv_zero u₀ u₁ hx').mono_left nhdsWithin_le_nhds).congr' hev.symm

end Papers.arxiv_2105_05446
