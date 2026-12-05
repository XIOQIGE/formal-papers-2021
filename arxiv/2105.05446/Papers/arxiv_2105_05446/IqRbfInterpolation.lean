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

public import Papers.arxiv_2105_05446.ImqRbfInterpolation

/-!
# Two-Point Inverse Quadratic (IQ) RBF Interpolation (`arXiv:2105.05446`, Section 2.2)

This module formalizes Section 2.2 (``, ``, ``,
``) of Samala Rathan and Deepit Shah, *Construction and comparative study of Euler
method with adaptive IQ and IMQ-RBFs* (`arXiv:2105.05446`,
`Adaptive-Euler.tex`), bridging `iqPhi` directly to `imqPhi`,
`RadialBasis.unnormalizedMultiquadric`, and `RadialBasis.unnormalizedMultiquadricKernel`.

## Main declarations

* `Papers.arxiv_2105_05446.iqPhi`, `Papers.arxiv_2105_05446.iqPhi_pos`,
  `Papers.arxiv_2105_05446.iqPhi_eq_imqPhi_sq`,
  `Papers.arxiv_2105_05446.iqPhi_eq_unnormalizedMultiquadric`,
  `Papers.arxiv_2105_05446.iqPhi_eq_unnormalizedMultiquadricKernel`.
* `Papers.arxiv_2105_05446.iqTwoPointLambda0`,
  `Papers.arxiv_2105_05446.iqTwoPointLambda1`,
  `Papers.arxiv_2105_05446.iqTwoPointMatrix_det`,
  `Papers.arxiv_2105_05446.iqTwoPointMatrix_det_ne_zero`,
  `Papers.arxiv_2105_05446.existsUnique_iqTwoPoint_coeffs`,
  `Papers.arxiv_2105_05446.iqTwoPoint_interpolates`,
  `Papers.arxiv_2105_05446.eq_iqTwoPointLambda`.
* `Papers.arxiv_2105_05446.hasDerivAt_iqPhi`,
  `Papers.arxiv_2105_05446.hasDerivAt_iqTwoPointInterpolant`,
  `Papers.arxiv_2105_05446.hasDerivAt_iqTwoPointInterpolant_fst_eq5`,
  `Papers.arxiv_2105_05446.iqTwoPointDeriv`,
  `Papers.arxiv_2105_05446.hasDerivAt_iqTwoPointInterpolant_fst`,
  `Papers.arxiv_2105_05446.continuous_iqTwoPointDeriv`,
  `Papers.arxiv_2105_05446.tendsto_iqTwoPointDeriv_zero`,
  `Papers.arxiv_2105_05446.tendsto_deriv_iqTwoPointInterpolant_zero`.

## Source correspondence

`Adaptive-Euler.tex`, Section 2.2 (``):
* IQ profile & two-point system: `iqPhi`, `iqPhi_eq_imqPhi_sq`,
  `iqPhi_eq_unnormalizedMultiquadric`, `iqPhi_eq_unnormalizedMultiquadricKernel`,
  `iqTwoPointMatrix_det`, `iqTwoPointMatrix_det_ne_zero`, `iqTwoPointLambda0`,
  `iqTwoPointLambda1`, `existsUnique_iqTwoPoint_coeffs`, `iqTwoPoint_interpolates`,
  `eq_iqTwoPointLambda`.
* Interpolant derivative (``, ``, ``, $\varepsilon \to 0$):
  `hasDerivAt_iqPhi`, `hasDerivAt_iqTwoPointInterpolant`,
  `hasDerivAt_iqTwoPointInterpolant_fst_eq5`, `iqTwoPointDeriv`,
  `hasDerivAt_iqTwoPointInterpolant_fst`, `continuous_iqTwoPointDeriv`,
  `tendsto_iqTwoPointDeriv_zero`, `tendsto_deriv_iqTwoPointInterpolant_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_05446

open Filter RadialBasis
open scoped Matrix Topology

/-- The inverse quadratic radial basis profile $\phi(r, \varepsilon) = (1 + \varepsilon^2
r^2)^{-1}$. -/
noncomputable def iqPhi (r ε : ℝ) : ℝ :=
  (1 + ε ^ 2 * r ^ 2)⁻¹

/-- Definitional unfolding of `iqPhi`. -/
theorem iqPhi_def (r ε : ℝ) : iqPhi r ε = (1 + ε ^ 2 * r ^ 2)⁻¹ := by rfl

@[simp, grind =]
theorem iqPhi_neg_left (r ε : ℝ) : iqPhi (-r) ε = iqPhi r ε := by
  simp [iqPhi_def]

@[simp, grind =]
theorem iqPhi_neg_right (r ε : ℝ) : iqPhi r (-ε) = iqPhi r ε := by
  simp [iqPhi_def]

@[simp, grind =]
theorem iqPhi_abs (r ε : ℝ) : iqPhi |r| ε = iqPhi r ε := by
  simp [iqPhi_def]

@[simp, grind =]
theorem iqPhi_zero_left (ε : ℝ) : iqPhi 0 ε = 1 := by
  simp [iqPhi_def]

@[simp, grind =]
theorem iqPhi_zero_right (r : ℝ) : iqPhi r 0 = 1 := by
  simp [iqPhi_def]

/-- Strict positivity of `iqPhi r ε` for all $r, \varepsilon \in \mathbb{R}$. -/
theorem iqPhi_pos (r ε : ℝ) : 0 < iqPhi r ε := by
  rw [iqPhi_def]
  positivity

/-- Identity relating `iqPhi` and `imqPhi`: $\phi_{\mathrm{IQ}}(r, \varepsilon) =
\phi_{\mathrm{IMQ}}(r, \varepsilon)^2$. -/
theorem iqPhi_eq_imqPhi_sq (r ε : ℝ) : iqPhi r ε = (imqPhi r ε) ^ 2 := by
  rw [iqPhi_def, imqPhi_eq_inv_sqrt, inv_pow, Real.sq_sqrt (by positivity)]

/-- Bridge from `iqPhi` to `RadialBasis.unnormalizedMultiquadric` at exponent $\beta = -2$. -/
theorem iqPhi_eq_unnormalizedMultiquadric (r ε : ℝ) :
    iqPhi r ε = unnormalizedMultiquadric (-2) 1 (ε * r) := by
  rw [iqPhi_def, unnormalizedMultiquadric_def, one_pow, mul_pow]
  have hexp : (-2 : ℝ) / 2 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

/-- Bridge between `iqPhi` and `RadialBasis.unnormalizedMultiquadricKernel` at exponent
$\beta = -2$. -/
theorem iqPhi_eq_unnormalizedMultiquadricKernel (x y ε : ℝ) :
    iqPhi |x - y| ε = unnormalizedMultiquadricKernel (-2) 1 (ε * x) (ε * y) := by
  rw [iqPhi_abs, iqPhi_eq_unnormalizedMultiquadric, unnormalizedMultiquadricKernel_def,
    unnormalizedMultiquadric_def, unnormalizedMultiquadric_def]
  congr 2
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- Expansion coefficient $\lambda_0$ for two-point IQ-RBF interpolation at step $h = x_1 - x_0$
with data $(u_0, u_1)$ and shape parameter $\varepsilon$. -/
noncomputable def iqTwoPointLambda0 (u₀ u₁ h ε : ℝ) : ℝ :=
  (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2 * (2 + ε ^ 2 * h ^ 2)) *
    ((1 + ε ^ 2 * h ^ 2) * u₀ - u₁)

/-- Definitional unfolding of `iqTwoPointLambda0`. -/
theorem iqTwoPointLambda0_def (u₀ u₁ h ε : ℝ) :
    iqTwoPointLambda0 u₀ u₁ h ε =
      (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2 * (2 + ε ^ 2 * h ^ 2)) *
        ((1 + ε ^ 2 * h ^ 2) * u₀ - u₁) := by rfl

/-- Expansion coefficient $\lambda_1$ for two-point IQ-RBF interpolation at step $h = x_1 - x_0$
with data $(u_0, u_1)$ and shape parameter $\varepsilon$. -/
noncomputable def iqTwoPointLambda1 (u₀ u₁ h ε : ℝ) : ℝ :=
  (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2 * (2 + ε ^ 2 * h ^ 2)) *
    ((1 + ε ^ 2 * h ^ 2) * u₁ - u₀)

/-- Definitional unfolding of `iqTwoPointLambda1`. -/
theorem iqTwoPointLambda1_def (u₀ u₁ h ε : ℝ) :
    iqTwoPointLambda1 u₀ u₁ h ε =
      (1 + ε ^ 2 * h ^ 2) / (ε ^ 2 * h ^ 2 * (2 + ε ^ 2 * h ^ 2)) *
        ((1 + ε ^ 2 * h ^ 2) * u₁ - u₀) := by rfl

/-- Exact determinant of the two-point IQ-RBF interpolation matrix. -/
theorem iqTwoPointMatrix_det (x₀ x₁ ε : ℝ) :
    (rbfMatrix iqPhi ![x₀, x₁] (fun _ ↦ ε)).det =
      ε ^ 2 * (x₁ - x₀) ^ 2 * (2 + ε ^ 2 * (x₁ - x₀) ^ 2) /
        (1 + ε ^ 2 * (x₁ - x₀) ^ 2) ^ 2 := by
  rw [rbfMatrix_two_const iqPhi iqPhi_zero_left, symmTwoByTwo_det, iqPhi_abs, iqPhi_def]
  have hpos : 0 < 1 + ε ^ 2 * (x₁ - x₀) ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

private lemma iq_offDiag_sq_lt_one {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) :
    (iqPhi |x₁ - x₀| ε) ^ 2 < 1 := by
  rw [iqPhi_abs, iqPhi_def]
  have hlt : 1 < 1 + ε ^ 2 * (x₁ - x₀) ^ 2 := by
    have hsq : 0 < ε ^ 2 * (x₁ - x₀) ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
    linarith
  have hinv : (1 + ε ^ 2 * (x₁ - x₀) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
  have hnonneg : 0 ≤ (1 + ε ^ 2 * (x₁ - x₀) ^ 2)⁻¹ := by positivity
  nlinarith

/-- Nonsingularity of the two-point IQ-RBF interpolation matrix for $\varepsilon \ne 0$ and
distinct nodes $x_1 \ne x_0$. -/
theorem iqTwoPointMatrix_det_ne_zero {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) :
    (rbfMatrix iqPhi ![x₀, x₁] (fun _ ↦ ε)).det ≠ 0 := by
  rw [rbfMatrix_two_const iqPhi iqPhi_zero_left]
  exact symmTwoByTwo_det_ne_zero (iq_offDiag_sq_lt_one hε hx)

/-- Unique solvability of the two-point IQ-RBF interpolation problem for $\varepsilon \ne 0$ and
$x_1 \ne x_0$. -/
theorem existsUnique_iqTwoPoint_coeffs {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) (u₀ u₁ : ℝ) :
    ∃! lam : Fin 2 → ℝ,
      rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀ ∧
        rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁ := by
  have ha := (iq_offDiag_sq_lt_one hε hx).ne
  refine ⟨![(u₀ - iqPhi |x₁ - x₀| ε * u₁) / (1 - (iqPhi |x₁ - x₀| ε) ^ 2),
      (u₁ - iqPhi |x₁ - x₀| ε * u₀) / (1 - (iqPhi |x₁ - x₀| ε) ^ 2)], ?_, ?_⟩
  · exact (twoPoint_interpolates_iff_symmTwoByTwo iqPhi iqPhi_zero_left ha _ u₀ u₁).mpr rfl
  · intro lam hlam
    exact (twoPoint_interpolates_iff_symmTwoByTwo iqPhi iqPhi_zero_left ha lam u₀ u₁).mp hlam

private lemma iqTwoPoint_coeffs_eq_inv_solve {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀)
    (u₀ u₁ : ℝ) :
    ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] =
      ![(u₀ - iqPhi |x₁ - x₀| ε * u₁) / (1 - (iqPhi |x₁ - x₀| ε) ^ 2),
        (u₁ - iqPhi |x₁ - x₀| ε * u₀) / (1 - (iqPhi |x₁ - x₀| ε) ^ 2)] := by
  set h := x₁ - x₀
  have hh : h ≠ 0 := sub_ne_zero.mpr hx
  have h1 : 1 + ε ^ 2 * h ^ 2 ≠ 0 := by positivity
  have h2 : 2 + ε ^ 2 * h ^ 2 ≠ 0 := by positivity
  have hden : 1 - (1 + ε ^ 2 * h ^ 2)⁻¹ ^ 2 =
      ε ^ 2 * h ^ 2 * (2 + ε ^ 2 * h ^ 2) / (1 + ε ^ 2 * h ^ 2) ^ 2 := by
    field_simp
    ring
  have hc0 : iqTwoPointLambda0 u₀ u₁ h ε =
      (u₀ - iqPhi |h| ε * u₁) / (1 - (iqPhi |h| ε) ^ 2) := by
    rw [iqTwoPointLambda0_def, iqPhi_abs, iqPhi_def]
    rw [hden]
    field_simp [hε, hh, h1, h2]
  have hc1 : iqTwoPointLambda1 u₀ u₁ h ε =
      (u₁ - iqPhi |h| ε * u₀) / (1 - (iqPhi |h| ε) ^ 2) := by
    rw [iqTwoPointLambda1_def, iqPhi_abs, iqPhi_def]
    rw [hden]
    field_simp [hε, hh, h1, h2]
  exact congrArg₂ (fun a b ↦ ![a, b]) hc0 hc1

/-- The explicit coefficient pair `(iqTwoPointLambda0, iqTwoPointLambda1)` satisfies the two-point
IQ-RBF interpolation conditions at $x_0$ and $x_1$. -/
theorem iqTwoPoint_interpolates {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) (u₀ u₁ : ℝ) :
    rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] x₀ = u₀ ∧
      rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] x₁ =
          u₁ := by
  rw [iqTwoPoint_coeffs_eq_inv_solve hε hx u₀ u₁]
  exact (twoPoint_interpolates_iff_symmTwoByTwo iqPhi iqPhi_zero_left
    (iq_offDiag_sq_lt_one hε hx).ne _ u₀ u₁).mpr rfl

/-- Uniqueness characterization: any coefficient vector interpolating $(u_0, u_1)$ at $(x_0, x_1)$
via `iqPhi` with $\varepsilon \ne 0$ and $x_1 \ne x_0$ equals
`![iqTwoPointLambda0 ..., iqTwoPointLambda1 ...]`. -/
theorem eq_iqTwoPointLambda {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ ≠ x₀) {u₀ u₁ : ℝ}
    {lam : Fin 2 → ℝ}
    (h0 : rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀)
    (h1 : rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁) :
    lam = ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε] := by
  rw [iqTwoPoint_coeffs_eq_inv_solve hε hx u₀ u₁]
  exact (twoPoint_interpolates_iff_symmTwoByTwo iqPhi iqPhi_zero_left
    (iq_offDiag_sq_lt_one hε hx).ne lam u₀ u₁).mp ⟨h0, h1⟩

/-- Global derivative of the shifted IQ basis function $s \mapsto \phi(\lvert s - c \rvert,
\varepsilon)$. -/
theorem hasDerivAt_iqPhi (c ε t : ℝ) :
    HasDerivAt (fun s ↦ iqPhi |s - c| ε)
      (-(2 * (t - c) * ε ^ 2 / (1 + ε ^ 2 * (t - c) ^ 2) ^ 2)) t := by
  have hfun : (fun s ↦ iqPhi |s - c| ε) = fun s ↦ (1 + ε ^ 2 * (s - c) ^ 2)⁻¹ := by
    ext s
    rw [iqPhi_abs, iqPhi_def]
  rw [hfun]
  have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + ε ^ 2 * (s - c) ^ 2)
      (ε ^ 2 * (2 * (t - c) ^ 1 * 1)) t :=
    ((hsub.pow 2).const_mul (ε ^ 2)).const_add 1
  have hy_pos : 0 < 1 + ε ^ 2 * (t - c) ^ 2 := by positivity
  convert hinner.inv hy_pos.ne' using 1
  rw [pow_one]
  ring

/-- Global derivative `` of the two-point IQ-RBF interpolant. -/
theorem hasDerivAt_iqTwoPointInterpolant (x₀ x₁ ε : ℝ) (lam : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam)
      (-(2 * (lam 0 * (t - x₀) * ε ^ 2 / (1 + ε ^ 2 * (t - x₀) ^ 2) ^ 2)) -
        2 * (lam 1 * (t - x₁) * ε ^ 2 / (1 + ε ^ 2 * (t - x₁) ^ 2) ^ 2)) t := by
  have hd := hasDerivAt_twoPointInterpolant iqPhi x₀ x₁ ε lam
    (hasDerivAt_iqPhi x₀ ε t) (hasDerivAt_iqPhi x₁ ε t)
  convert hd using 1
  ring

/-- Nodal derivative formula `` for the two-point IQ-RBF interpolant at $x_0$. -/
theorem hasDerivAt_iqTwoPointInterpolant_fst_eq5 (x₀ x₁ ε : ℝ) (lam : Fin 2 → ℝ) :
    HasDerivAt (rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam)
      (2 * (lam 1 * ε ^ 2 * (x₁ - x₀) / (1 + ε ^ 2 * (x₁ - x₀) ^ 2) ^ 2)) x₀ := by
  have hd := hasDerivAt_iqTwoPointInterpolant x₀ x₁ ε lam x₀
  convert hd using 1
  have hsq : (x₀ - x₁) ^ 2 = (x₁ - x₀) ^ 2 := by ring
  rw [sub_self, mul_zero, zero_mul, zero_div, mul_zero, neg_zero, zero_sub, hsq]
  ring

/-- Closed-form IQ-RBF two-point nodal derivative
$\frac{2\bigl(u_1 (1 + \varepsilon^2 h^2) - u_0\bigr)}{(1 + \varepsilon^2 h^2)(2 + \varepsilon^2
h^2) h}$ (``). -/
noncomputable def iqTwoPointDeriv (u₀ u₁ h ε : ℝ) : ℝ :=
  2 * (u₁ * (1 + ε ^ 2 * h ^ 2) - u₀) / ((1 + ε ^ 2 * h ^ 2) * (2 + ε ^ 2 * h ^ 2) * h)

/-- Definitional unfolding of `iqTwoPointDeriv`. -/
theorem iqTwoPointDeriv_def (u₀ u₁ h ε : ℝ) :
    iqTwoPointDeriv u₀ u₁ h ε =
      2 * (u₁ * (1 + ε ^ 2 * h ^ 2) - u₀) /
        ((1 + ε ^ 2 * h ^ 2) * (2 + ε ^ 2 * h ^ 2) * h) := by rfl

/-- At shape parameter $\varepsilon = 0$, `iqTwoPointDeriv` reduces to the forward difference
quotient $(u_1 - u_0) / h$. -/
@[simp, grind =]
theorem iqTwoPointDeriv_zero_param (u₀ u₁ h : ℝ) :
    iqTwoPointDeriv u₀ u₁ h 0 = (u₁ - u₀) / h := by
  rw [iqTwoPointDeriv_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    mul_one, one_mul]
  exact mul_div_mul_left (u₁ - u₀) h two_ne_zero

/-- Closed-form derivative `` of the unique two-point IQ-RBF interpolant at $x_0$ for
$\varepsilon \ne 0$ and $x_1 - x_0 \ne 0$. -/
theorem hasDerivAt_iqTwoPointInterpolant_fst {x₀ x₁ ε : ℝ} (hε : ε ≠ 0) (hx : x₁ - x₀ ≠ 0)
    (u₀ u₁ : ℝ) :
    HasDerivAt
      (rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε])
      (iqTwoPointDeriv u₀ u₁ (x₁ - x₀) ε) x₀ := by
  have hd := hasDerivAt_iqTwoPointInterpolant_fst_eq5 x₀ x₁ ε
    ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε, iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε]
  convert hd using 1
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [iqTwoPointLambda1_def, iqTwoPointDeriv_def]
  set h := x₁ - x₀
  have h1 : 1 + ε ^ 2 * h ^ 2 ≠ 0 := by positivity
  have h2 : 2 + ε ^ 2 * h ^ 2 ≠ 0 := by positivity
  have h3 : ε ^ 2 * h ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero 2 hx)
  field_simp [hx, h1, h2, h3]

/-- Derivative at $x_0$ of any two-point IQ-RBF interpolant matching $(u_0, u_1)$ at $(x_0, x_1)$
with $\varepsilon \ne 0$ and $x_1 \ne x_0$. -/
theorem hasDerivAt_iqTwoPointInterpolant_fst_of_interpolates {x₀ x₁ ε : ℝ} (hε : ε ≠ 0)
    (hx : x₁ ≠ x₀) {u₀ u₁ : ℝ} {lam : Fin 2 → ℝ}
    (h0 : rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₀ = u₀)
    (h1 : rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam x₁ = u₁) :
    HasDerivAt (rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε) lam)
      (iqTwoPointDeriv u₀ u₁ (x₁ - x₀) ε) x₀ := by
  rw [eq_iqTwoPointLambda hε hx h0 h1]
  exact hasDerivAt_iqTwoPointInterpolant_fst hε (sub_ne_zero.mpr hx) u₀ u₁

/-- Continuity of `iqTwoPointDeriv u₀ u₁ h` in the shape parameter $\varepsilon$ whenever
$h \ne 0$. -/
theorem continuous_iqTwoPointDeriv (u₀ u₁ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Continuous (iqTwoPointDeriv u₀ u₁ h) := by
  have hfun : iqTwoPointDeriv u₀ u₁ h =
      fun ε ↦ 2 * (u₁ * (1 + ε ^ 2 * h ^ 2) - u₀) /
        ((1 + ε ^ 2 * h ^ 2) * (2 + ε ^ 2 * h ^ 2) * h) :=
    funext (iqTwoPointDeriv_def u₀ u₁ h)
  rw [hfun]
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro ε
  exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hh

/-- Forward-difference limit as $\varepsilon \to 0$ of `iqTwoPointDeriv u₀ u₁ h ε` for
$h \ne 0$. -/
theorem tendsto_iqTwoPointDeriv_zero (u₀ u₁ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Tendsto (fun ε ↦ iqTwoPointDeriv u₀ u₁ h ε) (𝓝 0) (𝓝 ((u₁ - u₀) / h)) := by
  simpa only [iqTwoPointDeriv_zero_param] using
    (continuous_iqTwoPointDeriv u₀ u₁ hh).tendsto 0

/-- Forward-difference limit as $\varepsilon \to 0$ ($\varepsilon \ne 0$) of the derivative at
$x_0$ of the actual two-point IQ-RBF interpolant. -/
theorem tendsto_deriv_iqTwoPointInterpolant_zero {x₀ x₁ : ℝ} (hx : x₁ ≠ x₀) (u₀ u₁ : ℝ) :
    Tendsto
      (fun ε ↦ deriv (rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε)
        ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε,
          iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε]) x₀)
      (𝓝[≠] 0) (𝓝 ((u₁ - u₀) / (x₁ - x₀))) := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hev : (fun ε ↦ deriv (rbfInterpolant iqPhi ![x₀, x₁] (fun _ ↦ ε)
      ![iqTwoPointLambda0 u₀ u₁ (x₁ - x₀) ε,
        iqTwoPointLambda1 u₀ u₁ (x₁ - x₀) ε]) x₀) =ᶠ[𝓝[≠] 0]
      (fun ε ↦ iqTwoPointDeriv u₀ u₁ (x₁ - x₀) ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hasDerivAt_iqTwoPointInterpolant_fst hε hx' u₀ u₁).deriv
  exact ((tendsto_iqTwoPointDeriv_zero u₀ u₁ hx').mono_left nhdsWithin_le_nhds).congr' hev.symm

end Papers.arxiv_2105_05446
