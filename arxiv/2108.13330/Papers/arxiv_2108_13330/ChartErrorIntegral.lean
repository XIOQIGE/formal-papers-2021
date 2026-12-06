module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.TangentAlignedChart

import Papers.arxiv_2108_13330.ChartAmplitudeTaylor
import Papers.arxiv_2108_13330.RayTaylorPolar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Local Chart $O(\delta^5)$ Error Integral Bound for Regularized Stresslets

This module bounds the chart distance shift $\|v(\xi)\| - \|\xi\| = H_2(\xi) + O(\|\xi\|^4)$
and proves the local tangent-aligned chart $O(\delta^5)$ error bound
`integral_chart_error_le_pow_five` (`arXiv:2108.13330`, Section 3).

## Main declarations

- `Papers.«arxiv-2108.13330».exists_chart_dist_shift_expansion`: quadratic curvature expansion
  $\|v(\xi)\| - \|\xi\| = H_2(\xi) + R_d(\xi)$ with $H_2(r\omega) = r^3 H_2(\omega)$ and
  $|R_d(\xi)| \le C \|\xi\|^4$.
- `Papers.«arxiv-2108.13330».integral_chart_error_le_pow_five`: local $O(\delta^5)$ error
  integral bound in tangent-aligned surface graph coordinates under the second-moment condition
  $\int_0^\infty r^2(s(r) - 1)\,dr = 0$.

## Source correspondence

- `Higher_regularization_revised.tex`, Section 3 (Eqs. (11)–(13)): local coordinate error estimate
  showing that the $O(\delta^3)$ and $O(\delta^4)$ contributions vanish by odd parity and the
  second-moment condition, leaving $O(\delta^5)$ accuracy.

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_13330
/-- Affine isometry identifying $\mathbb{{R}}^3$ with $\mathbb{{R}} \times \mathbb{{R}}^2$ in a
boundary graph chart. -/
def chartSplitIso3 (C : BoundaryGraphChart 3) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) (-C.center)).trans
    (C.rotation.toAffineIsometryEquiv.trans
      (euclideanSplitEquiv (by norm_num : 0 < 3)).toAffineIsometryEquiv)

/-- Forward evaluation of `chartSplitIso3` in vertical and tangential coordinates. -/
theorem chartSplitIso3_apply (C : BoundaryGraphChart 3) (x : EuclideanSpace ℝ (Fin 3)) :
    chartSplitIso3 C x =
      WithLp.toLp 2 (verticalCoord (C.toCoord x), tangentialCoord (C.toCoord x)) := by
  change euclideanSplitEquiv (by norm_num : 0 < 3) (C.rotation ((-C.center) +ᵥ x)) = _
  rw [vadd_eq_add, add_comm, ← sub_eq_add_neg, ← BoundaryGraphChart.toCoord_apply,
    euclideanSplitEquiv_def]

/-- Inverse evaluation of `chartSplitIso3` via `BoundaryGraphChart.fromCoord`. -/
theorem chartSplitIso3_symm_apply (C : BoundaryGraphChart 3)
    (w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    (chartSplitIso3 C).symm w = C.fromCoord (@euclideanSplitJoin 3 w.snd w.fst) := by
  apply (chartSplitIso3 C).injective
  rw [AffineIsometryEquiv.apply_symm_apply, chartSplitIso3_apply, C.toCoord_fromCoord,
    verticalCoord_euclideanSplitJoin (by norm_num), tangentialCoord_euclideanSplitJoin]
  rfl

/-- Coordinate form of `TauCeti.normalGraphEmbedding` on $\mathbb{{R}}^2$. -/
theorem normalGraphEmbedding_eq3 (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.normalGraphEmbedding φ ξ = WithLp.toLp 2 (φ ξ, ξ) :=
  (WithLp.ext_iff 2).mpr (Prod.ext (TauCeti.normalGraphEmbedding_fst φ ξ)
    (TauCeti.normalGraphEmbedding_snd φ ξ))

private lemma chart_remainder_pointwise_bounds
    {E : ℝ → ℝ} (hE_cd : ContDiffOn ℝ 2 E (Ioi 0))
    {C_E C_ψ2 M_Q2 R₁ C_rad C_N : ℝ} (hCE_nn : 0 ≤ C_E)
    (hE5 : ∀ u > 0, |E u| ≤ C_E / u ^ 5)
    (hE11 : ∀ u > 0, |E u| ≤ C_E / u ^ 11)
    (hE1_6 : ∀ u > 0, |deriv E u| ≤ C_E / u ^ 6) (hE1_12 : ∀ u > 0, |deriv E u| ≤ C_E / u ^ 12)
    (hE2_7 : ∀ u > 0, |deriv (deriv E) u| ≤ C_E / u ^ 7)
    (hE2_14 : ∀ u > 0, |deriv (deriv E) u| ≤ C_E / u ^ 14)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {N P₅ P₆ P₇ R₈ H₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hN_eq : ∀ ξ, N ξ = P₅ ξ + P₆ ξ + P₇ ξ + R₈ ξ) (hv_ge : ∀ ξ, ‖ξ‖ ≤ ‖v ξ‖)
    (hH₂_bd : ∀ ξ, 0 ≤ H₂ ξ ∧ H₂ ξ ≤ (M_Q2 ^ 2 / 2) * ‖ξ‖ ^ 3)
    {r₁ : ℝ} (hr₁R₁ : r₁ ≤ R₁) (hR₁1 : 1 ≤ R₁)
    (hrad_diff : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, ξ ≠ 0 →
      0 ≤ ‖v ξ‖ - ‖ξ‖ ∧ ‖v ξ‖ - ‖ξ‖ ≤ (C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3 ∧
      |‖v ξ‖ - ‖ξ‖ - H₂ ξ| ≤ C_rad * ‖ξ‖ ^ 4)
    (hP567 : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |P₅ ξ + P₆ ξ + P₇ ξ| ≤ (3 * C_N * R₁ ^ 2) * ‖ξ‖ ^ 5)
    (hP67 : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |P₆ ξ + P₇ ξ| ≤ (2 * C_N * R₁) * ‖ξ‖ ^ 6)
    (hR₈_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |R₈ ξ| ≤ C_N * ‖ξ‖ ^ 8)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ ball 0 r₁) (hξ0 : ξ ≠ 0) :
    let Rem := N ξ * (δ⁻¹ ^ 5 * E (‖v ξ‖ / δ)) -
      ((P₅ ξ + P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 5 * E (‖ξ‖ / δ)) +
        (P₅ ξ * H₂ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ)))
    (‖ξ‖ ≤ δ → |Rem| ≤
      ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 3 + 3 * C_N * C_E * R₁ ^ 2 * C_rad +
        C_N * C_E * R₁ * M_Q2 ^ 2 + C_N * C_E) * ‖ξ‖ ^ 3) ∧
    (δ < ‖ξ‖ → |Rem| ≤
      ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2 + 3 * C_N * C_E * R₁ ^ 2 * C_rad +
        C_N * C_E * R₁ * M_Q2 ^ 2 + C_N * C_E) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ)) := by
  intro Rem
  have hξc := ball_subset_closedBall hξ
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hu₁ : 0 < ‖ξ‖ / δ := div_pos hn hδ
  have hu₁₂ : ‖ξ‖ / δ ≤ ‖v ξ‖ / δ := div_le_div_of_nonneg_right (hv_ge ξ) hδ.le
  obtain ⟨hd0, hd_le, hrad_le⟩ := hrad_diff ξ hξc hξ0
  have hsplit : Rem =
      (P₅ ξ + P₆ ξ + P₇ ξ) *
        (δ⁻¹ ^ 5 * (E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ))) +
      (P₅ ξ + P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ) * (‖v ξ‖ - ‖ξ‖ - H₂ ξ)) +
      (P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ) * H₂ ξ) +
      R₈ ξ * (δ⁻¹ ^ 5 * E (‖v ξ‖ / δ)) := by
    have hNeq : N ξ = P₅ ξ + P₆ ξ + P₇ ξ + R₈ ξ := hN_eq ξ
    dsimp only [Rem]; rw [hNeq]; ring
  have hR₁_nn : 0 ≤ R₁ := zero_le_one.trans hR₁1
  have hCN_nn : 0 ≤ C_N := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hR₈_bd ξ hξc)) (pow_pos hn 8)
  have hCrad_nn : 0 ≤ C_rad := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans hrad_le) (pow_pos hn 4)
  have hcore : ∀ (a b : ℕ),
      (∀ u > 0, |E u| ≤ C_E / u ^ (5 + a)) → (∀ u > 0, |deriv E u| ≤ C_E / u ^ (6 + a)) →
      (∀ u > 0, |deriv (deriv E) u| ≤ C_E / u ^ (7 + b)) →
      (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ)| ≤ C_E * δ ^ a * ‖ξ‖⁻¹ ^ (5 + a)) ∧
      (δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)| ≤ C_E * δ ^ a * ‖ξ‖⁻¹ ^ (6 + a)) ∧
      (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ)| ≤
        (1 / 8) * C_E * C_ψ2 ^ 4 * δ ^ b * ‖ξ‖⁻¹ ^ (1 + b)) := by
    intro a b hEa hdEa hE2b
    have h1 : |E (‖v ξ‖ / δ)| ≤ C_E / (‖ξ‖ / δ) ^ (5 + a) := (hEa _ (lt_of_lt_of_le hu₁ hu₁₂)).trans
      (div_le_div_of_nonneg_left hCE_nn (by positivity) (pow_le_pow_left₀ hu₁.le hu₁₂ _))
    have hsec := abs_errorQuotient_sub_taylor_le hE_cd hu₁ hu₁₂
      (M := C_E * δ ^ (7 + b) * ‖ξ‖⁻¹ ^ (7 + b)) fun u hu ↦ by
        refine (hE2b u (lt_of_lt_of_le hu₁ hu.1)).trans ?_
        calc C_E / u ^ (7 + b) ≤ C_E / (‖ξ‖ / δ) ^ (7 + b) :=
              div_le_div_of_nonneg_left hCE_nn (by positivity) (pow_le_pow_left₀ hu₁.le hu.1 _)
          _ = C_E * δ ^ (7 + b) * ‖ξ‖⁻¹ ^ (7 + b) := by
              rw [div_pow, inv_pow]; have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
    rw [← sub_div] at hsec
    have hsq : ((‖v ξ‖ - ‖ξ‖) / δ) ^ 2 ≤ (((C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3) / δ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hd0 hδ.le) (div_le_div_of_nonneg_right hd_le hδ.le) 2
    refine ⟨?_, ?_, ?_⟩
    · calc δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ)| ≤ δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ (5 + a)) := by gcongr
        _ = C_E * δ ^ a * ‖ξ‖⁻¹ ^ (5 + a) := by
            rw [div_pow, pow_add ‖ξ‖ 5 a, pow_add δ 5 a, pow_add ‖ξ‖⁻¹ 5 a, inv_pow]
            have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
            rw [mul_assoc, ← mul_pow, mul_one_div_cancel hn.ne', one_pow, mul_one]
    · calc δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)| ≤ δ⁻¹ ^ 6 * (C_E / (‖ξ‖ / δ) ^ (6 + a)) := by
            gcongr; exact hdEa _ hu₁
        _ = C_E * δ ^ a * ‖ξ‖⁻¹ ^ (6 + a) := by
            rw [div_pow, pow_add ‖ξ‖ 6 a, pow_add δ 6 a, pow_add ‖ξ‖⁻¹ 6 a, inv_pow]
            have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
            rw [mul_assoc, ← mul_pow, mul_one_div_cancel hn.ne', one_pow, mul_one]
    · calc δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ)|
          ≤ δ⁻¹ ^ 5 * ((1 / 2) * (C_E * δ ^ (7 + b) * ‖ξ‖⁻¹ ^ (7 + b)) *
              (((C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3) / δ) ^ 2) := by
            gcongr; exact hsec.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = (1 / 8) * C_E * C_ψ2 ^ 4 * δ ^ b * ‖ξ‖⁻¹ ^ (1 + b) := by
            rw [show 7 + b = 6 + (b + 1) by omega, pow_add ‖ξ‖⁻¹ 6 (b + 1),
              pow_add δ 6 (b + 1), pow_succ δ b, inv_pow]
            have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp; ring
  have h4sum : ∀ {x₁ x₂ x₃ x₄ : ℝ}, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
    fun {x₁ x₂ x₃ x₄} ↦ by
      linarith [abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
  refine ⟨fun hξδ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨hEv, hdEu, hE2⟩ := hcore 0 0 hE5 hE1_6 hE2_7
    have hp1 : |(P₅ ξ + P₆ ξ + P₇ ξ) *
        (δ⁻¹ ^ 5 * (E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ)))| ≤
        ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 3) * ‖ξ‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
      calc |P₅ ξ + P₆ ξ + P₇ ξ| *
            (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ)|)
          ≤ ((3 * C_N * R₁ ^ 2) * ‖ξ‖ ^ 5) * ((1 / 8) * C_E * C_ψ2 ^ 4 * δ ^ 0 * ‖ξ‖⁻¹ ^ 1) := by
            gcongr; exact hP567 ξ hξc
        _ = ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2) * (‖ξ‖ * ‖ξ‖ ^ 3) := by
            rw [pow_zero, pow_one]; have hne2 := hn.ne'; field_simp
        _ ≤ ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2) * (R₁ * ‖ξ‖ ^ 3) := by
            gcongr; exact (mem_closedBall_zero_iff.mp hξc).trans hr₁R₁
        _ = ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 3) * ‖ξ‖ ^ 3 := by ring
    have hp2 : |(P₅ ξ + P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ) * (‖v ξ‖ - ‖ξ‖ - H₂ ξ))| ≤
        (3 * C_N * C_E * R₁ ^ 2 * C_rad) * ‖ξ‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 6)]
      calc |P₅ ξ + P₆ ξ + P₇ ξ| * (δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)| * |‖v ξ‖ - ‖ξ‖ - H₂ ξ|)
          ≤ ((3 * C_N * R₁ ^ 2) * ‖ξ‖ ^ 5) * ((C_E * δ ^ 0 * ‖ξ‖⁻¹ ^ 6) * (C_rad * ‖ξ‖ ^ 4)) := by
            gcongr; exact hP567 ξ hξc
        _ = (3 * C_N * C_E * R₁ ^ 2 * C_rad) * ‖ξ‖ ^ 3 := by
            rw [pow_zero]; have hne2 := hn.ne'; field_simp
    have hp3 : |(P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ) * H₂ ξ)| ≤
        (C_N * C_E * R₁ * M_Q2 ^ 2) * ‖ξ‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 6),
        abs_of_nonneg (hH₂_bd ξ).1]
      calc |P₆ ξ + P₇ ξ| * (δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)| * H₂ ξ)
          ≤ ((2 * C_N * R₁) * ‖ξ‖ ^ 6) *
              ((C_E * δ ^ 0 * ‖ξ‖⁻¹ ^ 6) * ((M_Q2 ^ 2 / 2) * ‖ξ‖ ^ 3)) := by
            gcongr
            · have := (hH₂_bd ξ).1; positivity
            · exact hP67 ξ hξc
            · exact (hH₂_bd ξ).1
            · exact (hH₂_bd ξ).2
        _ = (C_N * C_E * R₁ * M_Q2 ^ 2) * ‖ξ‖ ^ 3 := by
            rw [pow_zero]; have hne2 := hn.ne'; field_simp
    have hp4 : |R₈ ξ * (δ⁻¹ ^ 5 * E (‖v ξ‖ / δ))| ≤ (C_N * C_E) * ‖ξ‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
      calc |R₈ ξ| * (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ)|) ≤ (C_N * ‖ξ‖ ^ 8) * (C_E * δ ^ 0 * ‖ξ‖⁻¹ ^ 5) := by
            gcongr; exact hR₈_bd ξ hξc
        _ = (C_N * C_E) * ‖ξ‖ ^ 3 := by rw [pow_zero]; have hne2 := hn.ne'; field_simp
    rw [hsplit]; exact h4sum.trans (by linarith)
  · obtain ⟨hEv, hdEu, hE2⟩ := hcore 6 7 hE11 hE1_12 hE2_14
    have hd76 : δ ^ 7 ≤ δ ^ 6 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
    have hp1 : |(P₅ ξ + P₆ ξ + P₇ ξ) *
        (δ⁻¹ ^ 5 * (E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ)))| ≤
        ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
      calc |P₅ ξ + P₆ ξ + P₇ ξ| *
            (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ) - E (‖ξ‖ / δ) - deriv E (‖ξ‖ / δ) * ((‖v ξ‖ - ‖ξ‖) / δ)|)
          ≤ ((3 * C_N * R₁ ^ 2) * ‖ξ‖ ^ 5) * ((1 / 8) * C_E * C_ψ2 ^ 4 * δ ^ 7 * ‖ξ‖⁻¹ ^ 8) := by
            gcongr; exact hP567 ξ hξc
        _ = ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2) * δ ^ 7 * ‖ξ‖ ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hn.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hne2 := hn.ne'; field_simp
        _ ≤ ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by gcongr
    have hp2 : |(P₅ ξ + P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ) * (‖v ξ‖ - ‖ξ‖ - H₂ ξ))| ≤
        (3 * C_N * C_E * R₁ ^ 2 * C_rad) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 6)]
      calc |P₅ ξ + P₆ ξ + P₇ ξ| * (δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)| * |‖v ξ‖ - ‖ξ‖ - H₂ ξ|)
          ≤ ((3 * C_N * R₁ ^ 2) * ‖ξ‖ ^ 5) * ((C_E * δ ^ 6 * ‖ξ‖⁻¹ ^ 12) * (C_rad * ‖ξ‖ ^ 4)) := by
            gcongr; exact hP567 ξ hξc
        _ = (3 * C_N * C_E * R₁ ^ 2 * C_rad) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hn.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hne2 := hn.ne'; field_simp
    have hp3 : |(P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ) * H₂ ξ)| ≤
        (C_N * C_E * R₁ * M_Q2 ^ 2) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 6),
        abs_of_nonneg (hH₂_bd ξ).1]
      calc |P₆ ξ + P₇ ξ| * (δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)| * H₂ ξ)
          ≤ ((2 * C_N * R₁) * ‖ξ‖ ^ 6) *
              ((C_E * δ ^ 6 * ‖ξ‖⁻¹ ^ 12) * ((M_Q2 ^ 2 / 2) * ‖ξ‖ ^ 3)) := by
            gcongr
            · have := (hH₂_bd ξ).1; positivity
            · exact hP67 ξ hξc
            · exact (hH₂_bd ξ).1
            · exact (hH₂_bd ξ).2
        _ = (C_N * C_E * R₁ * M_Q2 ^ 2) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hn.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hne2 := hn.ne'; field_simp
    have hp4 : |R₈ ξ * (δ⁻¹ ^ 5 * E (‖v ξ‖ / δ))| ≤ (C_N * C_E) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
      calc |R₈ ξ| * (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ)|) ≤ (C_N * ‖ξ‖ ^ 8) * (C_E * δ ^ 6 * ‖ξ‖⁻¹ ^ 11) := by
            gcongr; exact hR₈_bd ξ hξc
        _ = (C_N * C_E) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hn.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hne2 := hn.ne'; field_simp
    rw [hsplit]
    have hfac : ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2 + 3 * C_N * C_E * R₁ ^ 2 * C_rad +
        C_N * C_E * R₁ * M_Q2 ^ 2 + C_N * C_E) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) =
        ((3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) +
        (3 * C_N * C_E * R₁ ^ 2 * C_rad) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) +
        (C_N * C_E * R₁ * M_Q2 ^ 2) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) +
        (C_N * C_E) * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ) := by ring
    exact h4sum.trans (by linarith)

/-- Local chart $O(\delta^5)$ error bound for the subtracted stresslet error quotient integral. -/
theorem integral_chart_error_le_pow_five
    {s : ℝ → ℝ} (hs_cont : Continuous s)
    (hE_cd : ContDiffOn ℝ 2 (fun u ↦ (s u - 1) / u ^ 5) (Ioi 0))
    {N_tail : ℕ} {C_tail : ℝ}
    (htail : ∀ r ≥ 0, |s r - 1| ≤ C_tail * (1 + r ^ N_tail) * Real.exp (-r ^ 2))
    {C_E : ℝ} (hE5 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 5)
    (hE11 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 11)
    (hE15 : ∀ u > 0, |(s u - 1) / u ^ 5| ≤ C_E / u ^ 15)
    (hE1_6 : ∀ u > 0, |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C_E / u ^ 6)
    (hE1_12 : ∀ u > 0, |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C_E / u ^ 12)
    (hE2_7 : ∀ u > 0, |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C_E / u ^ 7)
    (hE2_14 : ∀ u > 0, |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C_E / u ^ 14)
    (hmom : ∫ r in Ioi (0 : ℝ), r ^ 2 * (s r - 1) = 0)
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_cd : ContDiff ℝ 5 ψ)
    (hψ0 : ψ 0 = 0) (hfderiv0 : fderiv ℝ ψ 0 = 0)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq_cd : ContDiff ℝ 4 q)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r₁ : ℝ} (hr₁ : 0 < r₁) (i : Fin 3) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ⟪-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))),
            q (x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) - q x₀⟫_ℝ *
          (ψ ξ - fderiv ℝ ψ ξ ξ) * (-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))).ofLp i *
          (δ⁻¹ ^ 5 * ((s (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) - 1) /
            (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) ^ 5)))
        (ball (0 : EuclideanSpace ℝ (Fin 2)) r₁) ∧
      |∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁,
          ⟪-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))),
            q (x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) - q x₀⟫_ℝ *
          (ψ ξ - fderiv ℝ ψ ξ ξ) * (-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))).ofLp i *
          (δ⁻¹ ^ 5 * ((s (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) - 1) /
            (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) ^ 5))| ≤ C * δ ^ 5 := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun ξ ↦ -(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))
  let N : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    ⟪v ξ, q (x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) - q x₀⟫_ℝ *
      (ψ ξ - fderiv ℝ ψ ξ ξ) * (v ξ).ofLp i
  let E : ℝ → ℝ := fun u ↦ (s u - 1) / u ^ 5
  obtain ⟨P₅, P₆, P₇, R₈, C_N, hCN_nn, hN_eq, hP₅_odd, hP₅_cont, hP₅_bd, hP₆_cont, hP₆_smul,
    hP₆_bd, hP₇_odd, hP₇_cont, hP₇_bd, hR₈_bd⟩ :=
    exists_chart_amplitude_taylor (Q := Q) hψ_cd hψ0 hfderiv0 hq_cd x₀ hr₁ i
  obtain ⟨C_ψ2, hCψ2_nn, hψ2_rem⟩ :=
    exists_ray_taylor_rem_bound (n := 1) (hψ_cd.of_le (by norm_num)) r₁
  obtain ⟨C_ψ3, hCψ3_nn, hψ3_rem⟩ :=
    exists_ray_taylor_rem_bound (n := 2) (hψ_cd.of_le (by norm_num)) r₁
  have hCE_nn : 0 ≤ C_E := le_trans (abs_nonneg _) ((hE5 1 one_pos).trans_eq (by simp))
  have hv_sq : ∀ ξ, ‖v ξ‖ ^ 2 = ‖ξ‖ ^ 2 + (ψ ξ) ^ 2 := fun ξ ↦ by
    dsimp only [v]; rw [norm_neg, Q.symm.norm_map, norm_sq_euclideanSplitJoin (by norm_num)]
  have hv_ge : ∀ ξ, ‖ξ‖ ≤ ‖v ξ‖ := fun ξ ↦
    Real.le_sqrt_of_sq_le (by linarith [hv_sq ξ, sq_nonneg (ψ ξ)]) |>.trans_eq
      (Real.sqrt_sq (norm_nonneg _))
  have hψ_sq_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |ψ ξ| ≤ C_ψ2 * ‖ξ‖ ^ 2 := by
    intro ξ hξ; have h := hψ2_rem ξ hξ
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      rayTaylorTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
      hψ0, one_mul, Nat.factorial_one, iteratedFDeriv_one_apply, hfderiv0, zero_apply,
      add_zero, sub_zero] at h
    exact h
  let Q₂ : EuclideanSpace ℝ (Fin 2) → ℝ := rayTaylorTerm ψ 2
  let H₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (Q₂ ξ) ^ 2 / (2 * ‖ξ‖)
  have hH₂_even : ∀ ξ, H₂ (-ξ) = H₂ ξ := fun ξ ↦ by
    dsimp only [H₂, Q₂]
    rw [← neg_one_smul ℝ ξ, rayTaylorTerm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_one,
      one_mul]; ring
  let M_Q2 : ℝ := ‖iteratedFDeriv ℝ 2 ψ 0‖ / 2
  have hQ₂_bd : ∀ ξ, |Q₂ ξ| ≤ M_Q2 * ‖ξ‖ ^ 2 := fun ξ ↦
    (abs_rayTaylorTerm_le ψ 2 ξ).trans_eq
      (by dsimp only [M_Q2]; rw [Nat.factorial_two, Nat.cast_ofNat]; ring)
  have hH₂_bd : ∀ ξ, 0 ≤ H₂ ξ ∧ H₂ ξ ≤ (M_Q2 ^ 2 / 2) * ‖ξ‖ ^ 3 := fun ξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · simp [H₂]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      refine ⟨by dsimp only [H₂]; positivity, ?_⟩
      have hq : (Q₂ ξ) ^ 2 ≤ (M_Q2 * ‖ξ‖ ^ 2) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hQ₂_bd ξ)
      calc (Q₂ ξ) ^ 2 / (2 * ‖ξ‖) ≤ (M_Q2 * ‖ξ‖ ^ 2) ^ 2 / (2 * ‖ξ‖) :=
            div_le_div_of_nonneg_right hq (by positivity)
        _ = (M_Q2 ^ 2 / 2) * ‖ξ‖ ^ 3 := by field_simp [hn.ne']
  let R₁ : ℝ := max r₁ 1
  have hR₁1 : 1 ≤ R₁ := le_max_right r₁ 1
  have hr₁R₁ : r₁ ≤ R₁ := le_max_left r₁ 1
  let C_rad : ℝ := (C_ψ2 ^ 4 / 8) * R₁ + C_ψ3 * (C_ψ2 + M_Q2) / 2
  have hCrad_nn : 0 ≤ C_rad := by dsimp only [C_rad, M_Q2]; positivity
  have hrad_diff : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, ξ ≠ 0 →
      0 ≤ ‖v ξ‖ - ‖ξ‖ ∧ ‖v ξ‖ - ‖ξ‖ ≤ (C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3 ∧
      |‖v ξ‖ - ‖ξ‖ - H₂ ξ| ≤ C_rad * ‖ξ‖ ^ 4 := by
    intro ξ hξ hξ0
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hsum_pos : 0 < ‖v ξ‖ + ‖ξ‖ := by linarith [hv_ge ξ]
    have hdiff_eq : ‖v ξ‖ - ‖ξ‖ = (ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) :=
      eq_div_of_mul_eq hsum_pos.ne' (by linarith [hv_sq ξ])
    have hψ2 : (ψ ξ) ^ 2 ≤ (C_ψ2 * ‖ξ‖ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hψ_sq_bd ξ hξ)
    have hdiff_le : ‖v ξ‖ - ‖ξ‖ ≤ (C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3 := by
      rw [hdiff_eq]
      calc (ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) ≤ (C_ψ2 * ‖ξ‖ ^ 2) ^ 2 / (2 * ‖ξ‖) :=
            div_le_div₀ (by positivity) hψ2 (by positivity) (by linarith [hv_ge ξ])
        _ = (C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3 := by field_simp [hn.ne']
    have h1 : |(ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) - (ψ ξ) ^ 2 / (2 * ‖ξ‖)| ≤
        (C_ψ2 ^ 4 / 8) * ‖ξ‖ ^ 5 := by
      have heq : (ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) - (ψ ξ) ^ 2 / (2 * ‖ξ‖) =
          -((ψ ξ) ^ 2 * (‖v ξ‖ - ‖ξ‖)) / ((‖v ξ‖ + ‖ξ‖) * (2 * ‖ξ‖)) := by
        field_simp [hsum_pos.ne', hn.ne']; ring
      rw [heq, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sub_nonneg.mpr (hv_ge ξ)), abs_of_pos (mul_pos hsum_pos (by positivity))]
      calc (ψ ξ) ^ 2 * (‖v ξ‖ - ‖ξ‖) / ((‖v ξ‖ + ‖ξ‖) * (2 * ‖ξ‖))
          ≤ ((C_ψ2 * ‖ξ‖ ^ 2) ^ 2 * ((C_ψ2 ^ 2 / 2) * ‖ξ‖ ^ 3)) / ((2 * ‖ξ‖) * (2 * ‖ξ‖)) :=
            div_le_div₀ (by positivity) (mul_le_mul hψ2 hdiff_le (sub_nonneg.mpr (hv_ge ξ))
              (by positivity)) (by positivity) (mul_le_mul_of_nonneg_right (by linarith [hv_ge ξ])
              (by positivity))
        _ = (C_ψ2 ^ 4 / 8) * ‖ξ‖ ^ 5 := by field_simp [hn.ne']; ring
    have hψ_sub_Q : |ψ ξ - Q₂ ξ| ≤ C_ψ3 * ‖ξ‖ ^ 3 := by
      have h := hψ3_rem ξ hξ
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        rayTaylorTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
        hψ0, one_mul, Nat.factorial_one, iteratedFDeriv_one_apply, hfderiv0, zero_apply] at h
      rwa [← rayTaylorTerm_def] at h
    have h2 : |(ψ ξ) ^ 2 / (2 * ‖ξ‖) - H₂ ξ| ≤ (C_ψ3 * (C_ψ2 + M_Q2) / 2) * ‖ξ‖ ^ 4 := by
      dsimp only [H₂]; rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * ‖ξ‖),
        show (ψ ξ) ^ 2 - (Q₂ ξ) ^ 2 = (ψ ξ - Q₂ ξ) * (ψ ξ + Q₂ ξ) by ring, abs_mul]
      have hsum_q : |ψ ξ + Q₂ ξ| ≤ (C_ψ2 + M_Q2) * ‖ξ‖ ^ 2 :=
        (abs_add_le _ _).trans ((add_le_add (hψ_sq_bd ξ hξ) (hQ₂_bd ξ)).trans_eq (by ring))
      calc |ψ ξ - Q₂ ξ| * |ψ ξ + Q₂ ξ| / (2 * ‖ξ‖)
          ≤ (C_ψ3 * ‖ξ‖ ^ 3) * ((C_ψ2 + M_Q2) * ‖ξ‖ ^ 2) / (2 * ‖ξ‖) :=
            div_le_div_of_nonneg_right (mul_le_mul hψ_sub_Q hsum_q (abs_nonneg _) (by positivity))
              (by positivity)
        _ = (C_ψ3 * (C_ψ2 + M_Q2) / 2) * ‖ξ‖ ^ 4 := by field_simp [hn.ne']
    have hξ_R₁ : ‖ξ‖ ≤ R₁ := (mem_closedBall_zero_iff.mp hξ).trans hr₁R₁
    refine ⟨sub_nonneg.mpr (hv_ge ξ), hdiff_le, ?_⟩
    rw [hdiff_eq, show (ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) - H₂ ξ =
      ((ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) - (ψ ξ) ^ 2 / (2 * ‖ξ‖)) + ((ψ ξ) ^ 2 / (2 * ‖ξ‖) - H₂ ξ) by ring]
    calc |((ψ ξ) ^ 2 / (‖v ξ‖ + ‖ξ‖) - (ψ ξ) ^ 2 / (2 * ‖ξ‖)) + ((ψ ξ) ^ 2 / (2 * ‖ξ‖) - H₂ ξ)|
        ≤ (C_ψ2 ^ 4 / 8) * ‖ξ‖ ^ 5 + (C_ψ3 * (C_ψ2 + M_Q2) / 2) * ‖ξ‖ ^ 4 :=
          (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (C_ψ2 ^ 4 / 8) * (R₁ * ‖ξ‖ ^ 4) + (C_ψ3 * (C_ψ2 + M_Q2) / 2) * ‖ξ‖ ^ 4 := by
          gcongr; rw [show ‖ξ‖ ^ 5 = ‖ξ‖ * ‖ξ‖ ^ 4 by ring]
          exact mul_le_mul_of_nonneg_right hξ_R₁ (by positivity)
      _ = C_rad * ‖ξ‖ ^ 4 := by dsimp only [C_rad]; ring
  have hpow_R₁ : ∀ {ξ : EuclideanSpace ℝ (Fin 2)} {a b : ℕ},
      ξ ∈ closedBall 0 r₁ → b ≤ a → a ≤ b + 3 → ‖ξ‖ ^ a ≤ R₁ ^ 3 * ‖ξ‖ ^ b := by
    intro ξ a b hξ hba hab
    have hξ_R₁ : ‖ξ‖ ≤ R₁ := (mem_closedBall_zero_iff.mp hξ).trans hr₁R₁
    have hpow : ‖ξ‖ ^ a = ‖ξ‖ ^ (a - b) * ‖ξ‖ ^ b := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hξ_R₁ _).trans (pow_le_pow_right₀ hR₁1 (by omega)))
      (pow_nonneg (norm_nonneg ξ) b)
  let C_N5 : ℝ := 4 * C_N * R₁ ^ 3
  have hN_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |N ξ| ≤ C_N5 * ‖ξ‖ ^ 5 := by
    intro ξ hξ
    have h5 := (hP₅_bd ξ).trans
      (mul_le_mul_of_nonneg_left (hpow_R₁ (b := 5) hξ le_rfl (by omega)) hCN_nn)
    have h6 := (hP₆_bd ξ).trans
      (mul_le_mul_of_nonneg_left (hpow_R₁ (b := 5) hξ (by omega) (by omega)) hCN_nn)
    have h7 := (hP₇_bd ξ hξ).trans
      (mul_le_mul_of_nonneg_left (hpow_R₁ (b := 5) hξ (by omega) (by omega)) hCN_nn)
    have h8 := (hR₈_bd ξ hξ).trans
      (mul_le_mul_of_nonneg_left (hpow_R₁ (b := 5) hξ (by omega) (by omega)) hCN_nn)
    have hbase : 0 ≤ C_N * R₁ ^ 3 * ‖ξ‖ ^ 5 := by positivity
    dsimp only [N, C_N5]; rw [hN_eq ξ]
    linarith [abs_add_le (P₅ ξ + P₆ ξ + P₇ ξ) (R₈ ξ), abs_add_le (P₅ ξ + P₆ ξ) (P₇ ξ),
      abs_add_le (P₅ ξ) (P₆ ξ)]
  have hN0 : N 0 = 0 := by
    have h := hN_bd 0 (mem_closedBall_self hr₁.le)
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      abs_nonpos_iff] using h
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 r₁
  have hB_fin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hae_of_contOn : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ},
      ContinuousOn g (B \ {0}) → AEStronglyMeasurable g (volume.restrict B) := by
    intro g hg
    have hrest : volume.restrict B = volume.restrict (B \ {0}) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [show ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2) ∂volume, ξ ≠ 0 by rw [ae_iff]; simp]
        with ξ hξ using ⟨fun h ↦ ⟨h, hξ⟩, fun h ↦ h.1⟩
    rw [hrest]; exact hg.aestronglyMeasurable (isOpen_ball.sdiff isClosed_singleton).measurableSet
  let C_in : ℝ := (3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 3 +
    3 * C_N * C_E * R₁ ^ 2 * C_rad + C_N * C_E * R₁ * M_Q2 ^ 2 + C_N * C_E
  let C_out : ℝ := (3 / 8) * C_N * C_E * C_ψ2 ^ 4 * R₁ ^ 2 +
    3 * C_N * C_E * R₁ ^ 2 * C_rad + C_N * C_E * R₁ * M_Q2 ^ 2 + C_N * C_E
  have hCin_nn : 0 ≤ C_in := by dsimp only [C_in]; positivity
  have hCout_nn : 0 ≤ C_out := by dsimp only [C_out]; positivity
  let C_small : ℝ := C_N * C_E * (2 * Real.pi / 7) * r₁ ^ (-7 : ℝ) +
    (C_in * Real.pi + C_out * 2 * Real.pi)
  let C_large : ℝ := C_N5 * C_E * volume.real B * r₁⁻¹ ^ 5
  refine ⟨max (max C_small C_large) 1, by positivity, fun δ ⟨hδ, hδ1⟩ ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ N ξ * (δ⁻¹ ^ 5 * E (‖v ξ‖ / δ))
  have hf_meas : AEStronglyMeasurable f (volume.restrict B) := by
    refine hae_of_contOn ?_
    have hjoin_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        @euclideanSplitJoin 3 ξ (ψ ξ)) :=
      (((contDiff_euclideanSplitJoin_pair (by norm_num : 0 < 3)).of_le (by norm_num)).comp
        (contDiff_id.prodMk hψ_cd)).continuous
    have hv_cont : Continuous v := (Q.symm.continuous.comp hjoin_cont).neg
    have hΦ_cont : Continuous (fun ξ ↦ x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) :=
      continuous_const.add (Q.symm.continuous.comp hjoin_cont)
    have hN_cont : Continuous N :=
      ((hv_cont.inner ((hq_cd.continuous.comp hΦ_cont).sub continuous_const)).mul
        (hψ_cd.continuous.sub ((hψ_cd.continuous_fderiv (by norm_num)).clm_apply
          continuous_id))).mul ((EuclideanSpace.proj i).continuous.comp hv_cont)
    exact hN_cont.continuousOn.mul (continuousOn_const.mul (hE_cd.continuousOn.comp
      ((hv_cont.norm.div_const δ).continuousOn) fun ξ hξ ↦
        div_pos (lt_of_lt_of_le (norm_pos_iff.mpr hξ.2) (hv_ge ξ)) hδ))
  have hf_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |f ξ| ≤ C_N5 * C_E := by
    intro ξ hξ
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · simp only [f, hN0, zero_mul, abs_zero]; positivity
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hu : 0 < ‖ξ‖ / δ := div_pos hn hδ
      have hvu : ‖ξ‖ / δ ≤ ‖v ξ‖ / δ := div_le_div_of_nonneg_right (hv_ge ξ) hδ.le
      have hE_le : |E (‖v ξ‖ / δ)| ≤ C_E / (‖ξ‖ / δ) ^ 5 := (hE5 _ (lt_of_lt_of_le hu hvu)).trans
        (div_le_div_of_nonneg_left hCE_nn (by positivity) (pow_le_pow_left₀ hu.le hvu 5))
      dsimp only [f]
      rw [abs_mul (N ξ), abs_mul (δ⁻¹ ^ 5), abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
      calc |N ξ| * (δ⁻¹ ^ 5 * |E (‖v ξ‖ / δ)|)
          ≤ (C_N5 * ‖ξ‖ ^ 5) * (δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ 5)) := by gcongr; exact hN_bd ξ hξ
        _ = C_N5 * C_E := by have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
  have hf_int : IntegrableOn f B := Integrable.mono' (integrable_const (C_N5 * C_E)) hf_meas
    (by rw [ae_restrict_iff' isOpen_ball.measurableSet]
        exact Eventually.of_forall fun ξ hξ ↦ hf_bd ξ (ball_subset_closedBall hξ))
  refine ⟨hf_int, ?_⟩
  by_cases hδr : δ ≤ r₁
  · let T₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ P₅ ξ * (δ⁻¹ ^ 5 * E (‖ξ‖ / δ))
    let T₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ P₆ ξ * (δ⁻¹ ^ 5 * E (‖ξ‖ / δ))
    let T₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ P₇ ξ * (δ⁻¹ ^ 5 * E (‖ξ‖ / δ))
    let T₄ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (P₅ ξ * H₂ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ))
    let Rem : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ f ξ - (T₁ ξ + T₂ ξ + T₃ ξ + T₄ ξ)
    have hmeas_E : ∀ {P : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous P →
        AEStronglyMeasurable (fun ξ ↦ P ξ * (δ⁻¹ ^ 5 * E (‖ξ‖ / δ))) (volume.restrict B) :=
      fun hP ↦ hae_of_contOn (hP.continuousOn.mul (continuousOn_const.mul (hE_cd.continuousOn.comp
        ((continuous_norm.div_const δ).continuousOn) fun ξ hξ ↦
          div_pos (norm_pos_iff.mpr hξ.2) hδ)))
    have hT₁_meas := hmeas_E hP₅_cont
    have hT₃_meas := hmeas_E hP₇_cont
    have hT₄_meas : AEStronglyMeasurable T₄ (volume.restrict B) := by
      refine hae_of_contOn ?_
      have hH₂_contOn : ContinuousOn H₂ (B \ {0}) :=
        ((continuous_rayTaylorTerm ψ 2).pow 2).continuousOn.div
          (continuous_const.mul continuous_norm).continuousOn
          fun ξ hξ ↦ mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hξ.2)
      exact (hP₅_cont.continuousOn.mul hH₂_contOn).mul (continuousOn_const.mul
        ((hE_cd.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).comp
          ((continuous_norm.div_const δ).continuousOn) fun ξ hξ ↦
            div_pos (norm_pos_iff.mpr hξ.2) hδ))
    have hT₁_int : IntegrableOn T₁ B := by
      refine Integrable.mono' (integrable_const (C_N * C_E)) hT₁_meas ?_
      rw [ae_restrict_iff' isOpen_ball.measurableSet]
      refine Eventually.of_forall fun ξ _ ↦ ?_
      rcases eq_or_ne ξ 0 with rfl | hξ0
      · have h0 := hP₅_bd 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, abs_nonpos_iff] at h0
        simp only [T₁, h0, zero_mul, Real.norm_eq_abs, abs_zero]; positivity
      · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        dsimp only [T₁]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
        calc |P₅ ξ| * (δ⁻¹ ^ 5 * |E (‖ξ‖ / δ)|)
            ≤ (C_N * ‖ξ‖ ^ 5) * (δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ 5)) := by
              gcongr
              · exact hP₅_bd ξ
              · exact hE5 _ (div_pos hn hδ)
          _ = C_N * C_E := by have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
    have hT₃_int : IntegrableOn T₃ B := by
      refine Integrable.mono' (integrable_const (C_N * R₁ ^ 2 * C_E)) hT₃_meas ?_
      rw [ae_restrict_iff' isOpen_ball.measurableSet]
      refine Eventually.of_forall fun ξ hξ ↦ ?_
      rcases eq_or_ne ξ 0 with rfl | hξ0
      · have h0 := hP₇_bd 0 (mem_closedBall_self hr₁.le)
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          abs_nonpos_iff] at h0
        simp only [T₃, h0, zero_mul, Real.norm_eq_abs, abs_zero]; positivity
      · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        have hξ_R₁ : ‖ξ‖ ≤ R₁ := (mem_ball_zero_iff.mp hξ).le.trans hr₁R₁
        have h7 : |P₇ ξ| ≤ (C_N * R₁ ^ 2) * ‖ξ‖ ^ 5 := by
          refine (hP₇_bd ξ (ball_subset_closedBall hξ)).trans ?_
          rw [show ‖ξ‖ ^ 7 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 5 by ring]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ_R₁ 2) (by positivity))
            hCN_nn).trans_eq (by ring)
        dsimp only [T₃]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
        calc |P₇ ξ| * (δ⁻¹ ^ 5 * |E (‖ξ‖ / δ)|)
            ≤ ((C_N * R₁ ^ 2) * ‖ξ‖ ^ 5) * (δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ 5)) := by
              gcongr; exact hE5 _ (div_pos hn hδ)
          _ = C_N * R₁ ^ 2 * C_E := by have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
    have hT₄_int : IntegrableOn T₄ B := by
      refine Integrable.mono' (integrable_const (C_N * (M_Q2 ^ 2 / 2) * R₁ ^ 2 * C_E)) hT₄_meas ?_
      rw [ae_restrict_iff' isOpen_ball.measurableSet]
      refine Eventually.of_forall fun ξ hξ ↦ ?_
      rcases eq_or_ne ξ 0 with rfl | hξ0
      · have h0 := hP₅_bd 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero, abs_nonpos_iff] at h0
        simp only [T₄, h0, zero_mul, Real.norm_eq_abs, abs_zero]; positivity
      · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        have hξ_R₁ : ‖ξ‖ ≤ R₁ := (mem_ball_zero_iff.mp hξ).le.trans hr₁R₁
        dsimp only [T₄]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hH₂_bd ξ).1, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 6)]
        calc |P₅ ξ| * H₂ ξ * (δ⁻¹ ^ 6 * |deriv E (‖ξ‖ / δ)|)
            ≤ (C_N * ‖ξ‖ ^ 5) * ((M_Q2 ^ 2 / 2) * ‖ξ‖ ^ 3) * (δ⁻¹ ^ 6 * (C_E / (‖ξ‖ / δ) ^ 6)) := by
              gcongr
              · exact hP₅_bd ξ
              · exact (hH₂_bd ξ).2
              · exact hE1_6 _ (div_pos hn hδ)
          _ = (C_N * (M_Q2 ^ 2 / 2) * C_E) * ‖ξ‖ ^ 2 := by
              have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
          _ ≤ (C_N * (M_Q2 ^ 2 / 2) * C_E) * R₁ ^ 2 := by gcongr
          _ = C_N * (M_Q2 ^ 2 / 2) * R₁ ^ 2 * C_E := by ring
    have hT₁_zero : ∫ ξ in B, T₁ ξ = 0 :=
      integral_ball_eq_zero_of_odd r₁ fun ξ _ ↦ by dsimp [T₁]; rw [hP₅_odd, norm_neg]; ring
    have hT₃_zero : ∫ ξ in B, T₃ ξ = 0 :=
      integral_ball_eq_zero_of_odd r₁ fun ξ _ ↦ by dsimp [T₃]; rw [hP₇_odd, norm_neg]; ring
    have hT₄_zero : ∫ ξ in B, T₄ ξ = 0 :=
      integral_ball_eq_zero_of_odd r₁ fun ξ _ ↦ by
        dsimp [T₄]; rw [hP₅_odd, hH₂_even, norm_neg]; ring
    have hT₂_univ : Integrable T₂ :=
      integrable_homogSix_mul_errorQuotient hs_cont hE5 hE15 hP₆_cont hP₆_bd hδ
    have hT₂_le : |∫ ξ in B, T₂ ξ| ≤ (C_N * C_E * (2 * Real.pi / 7) * r₁ ^ (-7 : ℝ)) * δ ^ 5 := by
      have htot := integral_homogSix_mul_errorQuotient_eq_zero hs_cont htail hE5 hE15 hmom hP₆_cont
        hP₆_smul hP₆_bd hδ
      have hsplit := integral_add_compl (s := B) isOpen_ball.measurableSet hT₂_univ
      rw [htot] at hsplit
      have heq_neg : ∫ ξ in B, T₂ ξ = -(∫ ξ in Bᶜ, T₂ ξ) := by linarith
      rw [heq_neg, abs_neg, ← Real.norm_eq_abs]
      have hdom : IntegrableOn
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (C_N * C_E * δ ^ 10) * ‖ξ‖ ^ (-9 : ℝ)) Bᶜ :=
        (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin 2))
          (half_pos hr₁)).mpr (by norm_num)).mono_set
          (compl_subset_compl.mpr (closedBall_subset_ball (by linarith)))).const_mul _
      have hae_out :
          ∀ᵐ ξ ∂(volume.restrict Bᶜ), ‖T₂ ξ‖ ≤ (C_N * C_E * δ ^ 10) * ‖ξ‖ ^ (-9 : ℝ) := by
        rw [ae_restrict_iff' isOpen_ball.isClosed_compl.measurableSet]
        refine Eventually.of_forall fun ξ hξ ↦ ?_
        have hξ_ge : r₁ ≤ ‖ξ‖ := not_lt.mp (by simpa [B, mem_compl_iff, mem_ball_zero_iff] using hξ)
        have hn : 0 < ‖ξ‖ := lt_of_lt_of_le hr₁ hξ_ge
        dsimp only [T₂]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) 5)]
        calc |P₆ ξ| * (δ⁻¹ ^ 5 * |E (‖ξ‖ / δ)|)
            ≤ (C_N * ‖ξ‖ ^ 6) * (δ⁻¹ ^ 5 * (C_E / (‖ξ‖ / δ) ^ 15)) := by
              gcongr
              · exact hP₆_bd ξ
              · exact hE15 _ (div_pos hn hδ)
          _ = (C_N * C_E * δ ^ 10) * ‖ξ‖ ^ (-9 : ℝ) := by
              rw [Real.rpow_neg hn.le, show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
              have hne1 := hδ.ne'; have hne2 := hn.ne'; field_simp
      have hd10 : δ ^ 10 ≤ δ ^ 5 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
      calc ‖∫ ξ in Bᶜ, T₂ ξ‖ ≤ ∫ ξ in Bᶜ, ‖T₂ ξ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ in Bᶜ, (C_N * C_E * δ ^ 10) * ‖ξ‖ ^ (-9 : ℝ) :=
            setIntegral_mono_ae_restrict hT₂_univ.integrableOn.norm hdom hae_out
        _ = (C_N * C_E * δ ^ 10) * ∫ ξ in Bᶜ, ‖ξ‖ ^ (-9 : ℝ) := integral_const_mul _ _
        _ ≤ (C_N * C_E * δ ^ 10) * ((2 * Real.pi / 7) * r₁ ^ (-7 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (integral_compl_ball_norm_rpow_neg_nine_le hr₁) (by positivity)
        _ ≤ (C_N * C_E * δ ^ 5) * ((2 * Real.pi / 7) * r₁ ^ (-7 : ℝ)) := by gcongr
        _ = (C_N * C_E * (2 * Real.pi / 7) * r₁ ^ (-7 : ℝ)) * δ ^ 5 := by ring
    have hP567 : ∀ ξ ∈ closedBall 0 r₁, |P₅ ξ + P₆ ξ + P₇ ξ| ≤ (3 * C_N * R₁ ^ 2) * ‖ξ‖ ^ 5 := by
      intro ξ hξ
      have hξ_R₁ : ‖ξ‖ ≤ R₁ := (mem_closedBall_zero_iff.mp hξ).trans hr₁R₁
      have h5 : |P₅ ξ| ≤ (C_N * R₁ ^ 2) * ‖ξ‖ ^ 5 := (hP₅_bd ξ).trans
        ((mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR₁1 (n := 2)))
          hCN_nn).trans_eq (by ring))
      have h6 : |P₆ ξ| ≤ (C_N * R₁ ^ 2) * ‖ξ‖ ^ 5 := by
        refine (hP₆_bd ξ).trans ?_; rw [show ‖ξ‖ ^ 6 = ‖ξ‖ * ‖ξ‖ ^ 5 by ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (hξ_R₁.trans (le_self_pow₀ hR₁1 (by norm_num : (2 : ℕ) ≠ 0))) (by positivity))
          hCN_nn).trans_eq (by ring)
      have h7 : |P₇ ξ| ≤ (C_N * R₁ ^ 2) * ‖ξ‖ ^ 5 := by
        refine (hP₇_bd ξ hξ).trans ?_; rw [show ‖ξ‖ ^ 7 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 5 by ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hξ_R₁ 2) (by positivity)) hCN_nn).trans_eq (by ring)
      have hbase : 0 ≤ C_N * R₁ ^ 2 * ‖ξ‖ ^ 5 := by positivity
      linarith [abs_add_le (P₅ ξ + P₆ ξ) (P₇ ξ), abs_add_le (P₅ ξ) (P₆ ξ)]
    have hP67 : ∀ ξ ∈ closedBall 0 r₁, |P₆ ξ + P₇ ξ| ≤ (2 * C_N * R₁) * ‖ξ‖ ^ 6 := by
      intro ξ hξ
      have hξ_R₁ : ‖ξ‖ ≤ R₁ := (mem_closedBall_zero_iff.mp hξ).trans hr₁R₁
      have h6 : |P₆ ξ| ≤ (C_N * R₁) * ‖ξ‖ ^ 6 := (hP₆_bd ξ).trans
        ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hR₁1) hCN_nn).trans_eq
          (by ring))
      have h7 : |P₇ ξ| ≤ (C_N * R₁) * ‖ξ‖ ^ 6 := by
        refine (hP₇_bd ξ hξ).trans ?_; rw [show ‖ξ‖ ^ 7 = ‖ξ‖ * ‖ξ‖ ^ 6 by ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ_R₁ (by positivity))
          hCN_nn).trans_eq (by ring)
      have hbase : 0 ≤ C_N * R₁ * ‖ξ‖ ^ 6 := by positivity
      linarith [abs_add_le (P₆ ξ) (P₇ ξ)]
    have hRem_eq : ∀ ξ, Rem ξ = N ξ * (δ⁻¹ ^ 5 * E (‖v ξ‖ / δ)) -
        ((P₅ ξ + P₆ ξ + P₇ ξ) * (δ⁻¹ ^ 5 * E (‖ξ‖ / δ)) +
          (P₅ ξ * H₂ ξ) * (δ⁻¹ ^ 6 * deriv E (‖ξ‖ / δ))) := fun ξ ↦ by
      dsimp only [Rem, f, T₁, T₂, T₃, T₄]; ring
    have hRem_bd := integral_ball_le_pow_five_of_split_bounds hδ hδr hCin_nn hCout_nn
      (hf_meas.sub (((hT₁_meas.add hT₂_univ.integrableOn.aestronglyMeasurable).add hT₃_meas).add
        hT₄_meas))
      (fun ξ hξ hξ0 hξδ ↦ by
        change |Rem ξ| ≤ _
        rw [hRem_eq]; exact (chart_remainder_pointwise_bounds hE_cd hCE_nn hE5 hE11 hE1_6 hE1_12
          hE2_7 hE2_14 hN_eq hv_ge hH₂_bd hr₁R₁ hR₁1 hrad_diff hP567 hP67 hR₈_bd hδ hδ1 hξ hξ0).1
          hξδ)
      (fun ξ hξ hξ0 hξδ ↦ by
        change |Rem ξ| ≤ _
        rw [hRem_eq]; exact (chart_remainder_pointwise_bounds hE_cd hCE_nn hE5 hE11 hE1_6 hE1_12
          hE2_7 hE2_14 hN_eq hv_ge hH₂_bd hr₁R₁ hR₁1 hrad_diff hP567 hP67 hR₈_bd hδ hδ1 hξ hξ0).2
          hξδ)
    have hT_int := ((hT₁_int.add hT₂_univ.integrableOn).add hT₃_int).add hT₄_int
    have hRem_int : IntegrableOn Rem B := hRem_bd.1
    have hsum_int : ∫ ξ in B, (T₁ ξ + T₂ ξ + T₃ ξ + T₄ ξ) = ∫ ξ in B, T₂ ξ := by
      have h1234 : ∫ ξ in B, (T₁ ξ + T₂ ξ + T₃ ξ + T₄ ξ) =
          (∫ ξ in B, (T₁ + T₂ + T₃) ξ) + ∫ ξ in B, T₄ ξ :=
        integral_add ((hT₁_int.add hT₂_univ.integrableOn).add hT₃_int) hT₄_int
      have h123 : ∫ ξ in B, (T₁ + T₂ + T₃) ξ = (∫ ξ in B, (T₁ + T₂) ξ) + ∫ ξ in B, T₃ ξ :=
        integral_add (hT₁_int.add hT₂_univ.integrableOn) hT₃_int
      have h12 : ∫ ξ in B, (T₁ + T₂) ξ = (∫ ξ in B, T₁ ξ) + ∫ ξ in B, T₂ ξ :=
        integral_add hT₁_int hT₂_univ.integrableOn
      rw [h1234, h123, h12, hT₁_zero, hT₃_zero, hT₄_zero]; ring
    have hf_eq_sum : ∫ ξ in B, f ξ =
        (∫ ξ in B, (T₁ ξ + T₂ ξ + T₃ ξ + T₄ ξ)) + ∫ ξ in B, Rem ξ := by
      change ∫ ξ in B, f ξ = (∫ ξ in B, (T₁ + T₂ + T₃ + T₄) ξ) + ∫ ξ in B, Rem ξ
      rw [← integral_add hT_int hRem_int]
      exact setIntegral_congr_fun isOpen_ball.measurableSet fun ξ _ ↦ by
        dsimp [Rem, Pi.add_apply]; ring
    rw [hf_eq_sum, hsum_int]
    calc |(∫ ξ in B, T₂ ξ) + ∫ ξ in B, Rem ξ|
        ≤ |∫ ξ in B, T₂ ξ| + |∫ ξ in B, Rem ξ| := abs_add_le _ _
      _ ≤ (C_N * C_E * (2 * Real.pi / 7) * r₁ ^ (-7 : ℝ)) * δ ^ 5 +
            (C_in * Real.pi + C_out * 2 * Real.pi) * δ ^ 5 := add_le_add hT₂_le hRem_bd.2
      _ = C_small * δ ^ 5 := by dsimp only [C_small]; ring
      _ ≤ max (max C_small C_large) 1 * δ ^ 5 :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  · push Not at hδr
    have hpow1 : (1 : ℝ) ≤ r₁⁻¹ ^ 5 * δ ^ 5 := by
      have h1 : 1 ≤ δ * r₁⁻¹ := by rw [← div_eq_mul_inv]; exact (one_le_div hr₁).mpr hδr.le
      calc (1 : ℝ) = 1 ^ 5 := (one_pow 5).symm
        _ ≤ (δ * r₁⁻¹) ^ 5 := pow_le_pow_left₀ zero_le_one h1 5
        _ = r₁⁻¹ ^ 5 * δ ^ 5 := by ring
    have hint_le : |∫ ξ in B, f ξ| ≤ (C_N5 * C_E) * volume.real B := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on hf_int.norm (integrableOn_const (hs := measure_ball_lt_top.ne))
        isOpen_ball.measurableSet fun ξ hξ ↦ hf_bd ξ (ball_subset_closedBall hξ)).trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc |∫ ξ in B, f ξ| ≤ (C_N5 * C_E) * volume.real B := hint_le
      _ ≤ ((C_N5 * C_E) * volume.real B) * (r₁⁻¹ ^ 5 * δ ^ 5) :=
          le_mul_of_one_le_right (by positivity) hpow1
      _ = C_large * δ ^ 5 := by dsimp only [C_large]; ring
      _ ≤ max (max C_small C_large) 1 * δ ^ 5 :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)

end Papers.arxiv_2108_13330
end
