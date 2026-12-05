module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.SalemGroupActionBound

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Multipliers and Uniform Mollified Salem Decay

Analytic prerequisites for the coordinate-derivative terms in the proof of Theorem 1.5 in
Section 3.2 of Guo-Dong Hong and Chun-Yen Shen, *The Group Action Method and Radial Projection*
(`arXiv:2111.12327`, lines 725–845):

1. **Smooth-multiplier Salem preservation (`salemDecay_mul_schwartz`,
   `salemDecay_withDensity_schwartz`)**: multiplying a finite Salem measure by a Schwartz cutoff
   preserves its Fourier decay rate `‖ξ‖ ^ (-α / 2)`.
2. **Compactly supported mollification (`exists_compactSupport_mollifier`, `mollifiedSchwartz`,
   `mollifiedSchwartz_apply`)**: realizes `mollifiedMeasureDensity μ ψ ε` as a Schwartz function
   when both `μ` and `ψ` have compact support.
3. **Uniform Salem decay for mollified coordinate weights
   (`uniform_salemDecay_mollified_and_coord`)**:
   for compactly supported `μ` and `ψ`, both `𝓕 (μ^ε)` and
   `𝓕 (fun y ↦ μ^ε(y) * ⟪y, v⟫)` satisfy uniform decay `C' * (1 + ‖ξ‖) ^ (-α / 2)` for
   all `ε ∈ (0, 1]`.

## Main declarations

- `Papers.arxiv_2111_12327.salemDecay_mul_schwartz`: preservation of Salem Fourier decay under
  multiplication by a Schwartz function.
- `Papers.arxiv_2111_12327.salemDecay_withDensity_schwartz`: finite-measure density form for
  nonnegative Schwartz cutoffs.
- `Papers.arxiv_2111_12327.exists_compactSupport_mollifier`: nonnegative unit-integral Schwartz
  mollifier supported in `closedBall 0 1`.
- `Papers.arxiv_2111_12327.mollifiedSchwartz`: Schwartz realization of `mollifiedMeasureDensity`
  for compactly supported measures and mollifiers.
- `Papers.arxiv_2111_12327.uniform_salemDecay_mollified_and_coord`: uniform Salem decay for
  `μ^ε` and `y ↦ μ^ε(y) * ⟪y, v⟫` across `ε ∈ (0, 1]`.

## Source correspondence

- `main.tex` (Section 3.2, lines 726–842):
  `salemDecay_mul_schwartz`, `mollifiedSchwartz`, `uniform_salemDecay_mollified_and_coord`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap Convolution

namespace Papers.arxiv_2111_12327

section SalemMultipliers

private lemma norm_fourierMeasure_le_one_add {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {α C : ℝ} (hα : 0 < α) (_hC : 0 ≤ C)
    (hμ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-α / 2)) :
    ∃ C₁ > 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C₁ * (1 + ‖ξ‖) ^ (-α / 2) := by
  let C₁ : ℝ := max 1 (max (μ.real univ) C * (2 : ℝ) ^ (α / 2))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun ξ ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have h2neg : (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-α / 2) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
  by_cases hξ : ‖ξ‖ ≤ 1
  · have h1 : (2 : ℝ) ^ (-α / 2) ≤ (1 + ‖ξ‖) ^ (-α / 2) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg ξ]) (by linarith) (by linarith)
    calc
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ μ.real univ :=
        MeasureTheory.norm_fourierMeasure_le μ ξ
      _ ≤ max (μ.real univ) C := le_max_left _ _
      _ = max (μ.real univ) C * (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-α / 2) := by
            rw [mul_assoc, h2neg, mul_one]
      _ ≤ C₁ * (2 : ℝ) ^ (-α / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg zero_le_two _)
      _ ≤ C₁ * (1 + ‖ξ‖) ^ (-α / 2) := mul_le_mul_of_nonneg_left h1 hC₁_pos.le
  · push Not at hξ
    have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have h1 : (2 : ℝ) ^ (-α / 2) * ‖ξ‖ ^ (-α / 2) ≤ (1 + ‖ξ‖) ^ (-α / 2) := by
      rw [← Real.mul_rpow zero_le_two (norm_nonneg ξ)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg ξ]) (by linarith) (by linarith)
    calc
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-α / 2) := hμ ξ hξ_ne
      _ ≤ max (μ.real univ) C * ‖ξ‖ ^ (-α / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = max (μ.real univ) C * (2 : ℝ) ^ (α / 2) *
            ((2 : ℝ) ^ (-α / 2) * ‖ξ‖ ^ (-α / 2)) := by
            rw [← mul_assoc, mul_assoc (max _ _), h2neg, mul_one]
      _ ≤ C₁ * ((2 : ℝ) ^ (-α / 2) * ‖ξ‖ ^ (-α / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C₁ * (1 + ‖ξ‖) ^ (-α / 2) := mul_le_mul_of_nonneg_left h1 hC₁_pos.le

/-- **Smooth-multiplier preservation of Salem Fourier decay**: multiplying a finite Borel measure
`μ` having Salem decay `‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-α / 2)` (`α > 0`) by any
real Schwartz function `χ` yields
`‖∫ x, (χ x : ℂ) * 𝐞 (-⟪x, ξ⟫) ∂μ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α / 2)` for all `ξ`. -/
theorem salemDecay_mul_schwartz {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hμ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-α / 2))
    (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ C' > 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∫ x : EuclideanSpace ℝ (Fin d), (χ x : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ‖ ≤
        C' * (1 + ‖ξ‖) ^ (-α / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₁, hC₁_pos, hμ₁⟩ := norm_fourierMeasure_le_one_add hα hC hμ
  let χℂ : 𝓢(E, ℂ) := χ.postcompCLM Complex.ofRealCLM
  let Fχ : 𝓢(E, ℂ) := 𝓕 χℂ
  have hinv : ∀ x : E, (χ x : ℂ) = ∫ η : E, (𝐞 (⟪x, η⟫) : ℂ) * Fχ η := by
    intro x
    have h1 := congr_fun (χℂ.continuous.fourierInv_fourier_eq χℂ.integrable Fχ.integrable) x
    change (𝓕⁻ (𝓕 (⇑χℂ))) x = χℂ x at h1
    rw [Real.fourierInv_eq] at h1
    have h1' : (χ x : ℂ) = ∫ η : E, (𝐞 (⟪x, η⟫) : ℂ) * Fχ η := by
      have h2 := h1.symm
      simp only [χℂ, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
        real_inner_comm] at h2
      rw [h2]
      congr 1 with η
    exact h1'
  have hk_int : Integrable (fun η : E ↦ ‖Fχ η‖ * (1 + ‖η‖) ^ (α / 2)) := by
    let k : ℕ := Nat.ceil (α / 2)
    have hk : α / 2 ≤ (k : ℝ) := Nat.le_ceil (α / 2)
    have hdom : Integrable (fun η : E ↦ (1 + ‖η‖) ^ k * ‖Fχ η‖) := by
      have h0 : Integrable (fun η : E ↦ ‖Fχ η‖) := Fχ.integrable.norm
      have hk' : Integrable (fun η : E ↦ ‖η‖ ^ k * ‖Fχ η‖) := Fχ.integrable_pow_mul volume k
      refine ((h0.add hk').const_mul ((2 : ℝ) ^ k)).mono'
        (((continuous_const.add continuous_norm).pow k).mul Fχ.continuous.norm).aestronglyMeasurable
        (ae_of_all _ fun η ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [norm_nonneg η]) k)
        (norm_nonneg _))]
      have hbound : (1 + ‖η‖) ^ k ≤ 2 ^ k * (1 + ‖η‖ ^ k) := by
        rcases le_or_gt ‖η‖ 1 with h | h
        · calc (1 + ‖η‖) ^ k ≤ (1 + 1) ^ k := by gcongr
            _ = 2 ^ k * 1 := by ring
            _ ≤ 2 ^ k * (1 + ‖η‖ ^ k) := by gcongr; linarith [pow_nonneg (norm_nonneg η) k]
        · calc (1 + ‖η‖) ^ k ≤ (‖η‖ + ‖η‖) ^ k := by gcongr
            _ = 2 ^ k * ‖η‖ ^ k := by rw [← two_mul, mul_pow]
            _ ≤ 2 ^ k * (1 + ‖η‖ ^ k) := by gcongr; linarith
      calc
        (1 + ‖η‖) ^ k * ‖Fχ η‖ ≤ 2 ^ k * (1 + ‖η‖ ^ k) * ‖Fχ η‖ :=
          mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
        _ = 2 ^ k * (‖Fχ η‖ + ‖η‖ ^ k * ‖Fχ η‖) := by ring
    refine hdom.mono'
      (Fχ.continuous.norm.mul
        ((continuous_const.add continuous_norm).rpow_const
          (fun x ↦ Or.inl (by change (1 : ℝ) + ‖x‖ ≠ 0; positivity)))).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by linarith [norm_nonneg η]) _)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) hk
  let C' : ℝ := max 1 (C₁ * ∫ η : E, ‖Fχ η‖ * (1 + ‖η‖) ^ (α / 2))
  refine ⟨C', lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ ↦ ?_⟩
  have hprod : Integrable (fun p : E × E ↦
      (𝐞 (-⟪p.1, ξ - p.2⟫) : ℂ) * Fχ p.2) (μ.prod volume) := by
    have hdom : Integrable (fun p : E × E ↦ (1 : ℝ) * ‖Fχ p.2‖) (μ.prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod Fχ.integrable.norm
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    simp [Circle.norm_coe]
  have hrew : (∫ x : E, (χ x : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ) =
      ∫ η : E, Fχ η * MeasureTheory.fourierMeasure μ (ξ - η) := by
    have h1 : ∀ x : E, (χ x : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) =
        ∫ η : E, (𝐞 (-⟪x, ξ - η⟫) : ℂ) * Fχ η := fun x ↦ by
      rw [hinv x, ← integral_mul_const]
      congr 1 with η
      rw [inner_sub_right, neg_sub, sub_eq_add_neg, Real.fourierChar.map_add_eq_mul,
        Circle.coe_mul]
      ring
    rw [funext h1, integral_integral_swap hprod]
    congr 1 with η
    rw [MeasureTheory.fourierMeasure_def]
    simp_rw [expChar_eq_fourierChar]
    rw [← integral_const_mul]
    congr 1 with x
    ring
  rw [hrew]
  calc
    ‖∫ η : E, Fχ η * MeasureTheory.fourierMeasure μ (ξ - η)‖
        ≤ ∫ η : E, ‖Fχ η * MeasureTheory.fourierMeasure μ (ξ - η)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ η : E, C₁ * (1 + ‖ξ‖) ^ (-α / 2) * (‖Fχ η‖ * (1 + ‖η‖) ^ (α / 2)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hk_int.const_mul _) (ae_of_all _ fun η ↦ ?_)
          dsimp only
          rw [norm_mul]
          have hpeetre : (1 + ‖ξ - η‖) ^ (-α / 2) ≤
              (1 + ‖ξ‖) ^ (-α / 2) * (1 + ‖η‖) ^ (α / 2) := by
            have htri : 1 + ‖ξ‖ ≤ (1 + ‖ξ - η‖) * (1 + ‖η‖) := by
              have h0 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
                simpa [sub_add_cancel] using norm_add_le (ξ - η) η
              nlinarith [norm_nonneg (ξ - η), norm_nonneg η]
            have h1 : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
            have h2 : 0 < 1 + ‖ξ - η‖ := by linarith [norm_nonneg (ξ - η)]
            have h3 : 0 < 1 + ‖η‖ := by linarith [norm_nonneg η]
            have hpow : (1 + ‖ξ‖) ^ (α / 2) ≤ (1 + ‖ξ - η‖) ^ (α / 2) * (1 + ‖η‖) ^ (α / 2) := by
              rw [← Real.mul_rpow h2.le h3.le]
              exact Real.rpow_le_rpow h1.le htri (by linarith)
            have hmul := mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (Real.rpow_nonneg h1.le (-α / 2)) (Real.rpow_nonneg h2.le (-α / 2)))
            have hcancel1 : (1 + ‖ξ‖) ^ (-α / 2) * (1 + ‖ξ‖) ^ (α / 2) = 1 := by
              rw [← Real.rpow_add h1, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero]
            have hcancel2 : (1 + ‖ξ - η‖) ^ (-α / 2) * (1 + ‖ξ - η‖) ^ (α / 2) = 1 := by
              rw [← Real.rpow_add h2, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero]
            calc
              (1 + ‖ξ - η‖) ^ (-α / 2)
                  = (1 + ‖ξ‖) ^ (-α / 2) * (1 + ‖ξ - η‖) ^ (-α / 2) * (1 + ‖ξ‖) ^ (α / 2) := by
                    rw [mul_right_comm, hcancel1, one_mul]
              _ ≤ (1 + ‖ξ‖) ^ (-α / 2) * (1 + ‖ξ - η‖) ^ (-α / 2) *
                    ((1 + ‖ξ - η‖) ^ (α / 2) * (1 + ‖η‖) ^ (α / 2)) := hmul
              _ = (1 + ‖ξ‖) ^ (-α / 2) * (1 + ‖η‖) ^ (α / 2) := by
                    rw [← mul_assoc, mul_assoc ((1 + ‖ξ‖) ^ (-α / 2)), hcancel2, mul_one]
          calc
            ‖Fχ η‖ * ‖MeasureTheory.fourierMeasure μ (ξ - η)‖
                ≤ ‖Fχ η‖ * (C₁ * (1 + ‖ξ - η‖) ^ (-α / 2)) :=
                  mul_le_mul_of_nonneg_left (hμ₁ (ξ - η)) (norm_nonneg _)
            _ ≤ ‖Fχ η‖ * (C₁ * ((1 + ‖ξ‖) ^ (-α / 2) * (1 + ‖η‖) ^ (α / 2))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpeetre hC₁_pos.le)
                    (norm_nonneg _)
            _ = C₁ * (1 + ‖ξ‖) ^ (-α / 2) * (‖Fχ η‖ * (1 + ‖η‖) ^ (α / 2)) := by ring
    _ = (C₁ * ∫ η : E, ‖Fχ η‖ * (1 + ‖η‖) ^ (α / 2)) * (1 + ‖ξ‖) ^ (-α / 2) := by
          rw [integral_const_mul]
          ring
    _ ≤ C' * (1 + ‖ξ‖) ^ (-α / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (by linarith [norm_nonneg ξ]) _)

/-- Multiplying a finite Salem measure `μ` by a nonnegative Schwartz cutoff `χ` produces a finite
measure `μ.withDensity (fun x ↦ ENNReal.ofReal (χ x))` preserving Salem Fourier decay. -/
theorem salemDecay_withDensity_schwartz {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hμ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-α / 2))
    (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hχ₀ : ∀ x, 0 ≤ χ x) :
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (χ x))
    IsFiniteMeasure ν ∧
      ∃ C' > 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖MeasureTheory.fourierMeasure ν ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (χ x))
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hbdd : ∀ x : E,
        ENNReal.ofReal (χ x) ≤ ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 χ) :=
      fun x ↦ ENNReal.ofReal_le_ofReal (by
        have h1 := SchwartzMap.norm_le_seminorm ℝ χ x
        rwa [Real.norm_of_nonneg (hχ₀ x)] at h1)
    calc
      ∫⁻ x : E, ENNReal.ofReal (χ x) ∂μ
          ≤ ∫⁻ _ : E, ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 χ) ∂μ := lintegral_mono hbdd
      _ = ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 χ) * μ univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)
  obtain ⟨C', hC'_pos, hC'⟩ := salemDecay_mul_schwartz hα hC hμ χ
  refine ⟨hfin, C', hC'_pos, fun ξ ↦ ?_⟩
  have heq : MeasureTheory.fourierMeasure ν ξ = ∫ x : E, (χ x : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ := by
    rw [MeasureTheory.fourierMeasure_def]
    simp_rw [expChar_eq_fourierChar]
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := fun x : E ↦ ENNReal.ofReal (χ x))
      (g := fun x : E ↦ (𝐞 (-⟪x, ξ⟫) : ℂ))
      (ENNReal.measurable_ofReal.comp χ.continuous.measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1 with x
    rw [ENNReal.toReal_ofReal (hχ₀ x), Complex.real_smul]
  rw [heq]
  exact hC' ξ

/-- Existence of a nonnegative compactly supported unit-integral Schwartz mollifier supported in
`closedBall 0 1` on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_compactSupport_mollifier (d : ℕ) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ),
      HasCompactSupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      (∀ x, ‖x‖ > 1 → ψ x = 0) ∧
      (∀ x, 0 ≤ ψ x) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ψ x = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : E → ℝ := b.normed volume
  have hcs : HasCompactSupport f := b.hasCompactSupport_normed
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := b.contDiff_normed
  let ψ : 𝓢(E, ℝ) := hcs.toSchwartzMap hcd
  refine ⟨ψ, hcs, fun x hx ↦ ?_, fun x ↦ b.nonneg_normed x, b.integral_normed⟩
  change b.normed volume x = 0
  simp only [ContDiffBump.normed_def, b.zero_of_le_dist (by simpa [b, dist_zero_right] using hx.le),
    zero_div]

private lemma contDiff_mollifiedMeasureDensity {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ_cs : HasCompactSupport (ψ : _ → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mollifiedMeasureDensity μ ψ ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := fun z ↦ ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • z)
  have hg_cs : HasCompactSupport g := by
    have hcomp : HasCompactSupport (fun z : E ↦ ψ (ε⁻¹ • z)) :=
      hψ_cs.comp_homeomorph (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))
    exact hcomp.mul_left
  have hg_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) g :=
    contDiff_const.mul (ψ.smooth'.comp (contDiff_id.const_smul ε⁻¹))
  have hconv : ContDiff ℝ (↑(⊤ : ℕ∞))
      ((fun _ : E ↦ (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) :=
    hg_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_const (1 : ℝ)).locallyIntegrable hg_cd
  have heq : mollifiedMeasureDensity μ ψ ε =
      (fun _ : E ↦ (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g := by
    ext x
    rw [mollifiedMeasureDensity_def, convolution_def, ← integral_const_mul]
    congr 1 with y
    simp [g]
  rw [heq]
  exact hconv

private lemma hasCompactSupport_mollifiedMeasureDensity {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hsupp : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ_cs : HasCompactSupport (ψ : _ → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollifiedMeasureDensity μ ψ ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Rψ, hRψ⟩ := hψ_cs.isBounded.subset_closedBall (0 : E)
  have hRψ' : ∀ z : E, Rψ < ‖z‖ → ψ z = 0 := by
    intro z hz
    by_contra hne
    have hzmem : z ∈ tsupport (ψ : E → ℝ) := subset_tsupport _ hne
    have hle : ‖z‖ ≤ Rψ := by simpa [mem_closedBall, dist_zero_right] using hRψ hzmem
    linarith
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (max R 0 + ε * max Rψ 0 + 1)) ?_
  intro x hx
  by_contra hxout
  simp only [mem_closedBall, dist_zero_right, not_le] at hxout
  have hzero : mollifiedMeasureDensity μ ψ ε x = 0 := by
    rw [mollifiedMeasureDensity_def]
    have hae : ∀ᵐ y : E ∂μ, ψ (ε⁻¹ • (x - y)) = 0 := by
      filter_upwards [ae_iff.mpr hsupp] with y hy
      simp only [mem_closedBall, dist_zero_right] at hy
      apply hRψ'
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      have hdiff : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      have h1 : ε * max Rψ 0 < ‖x - y‖ := by
        have hRle : ‖y‖ ≤ max R 0 := hy.trans (le_max_left R 0)
        linarith
      calc
        Rψ ≤ max Rψ 0 := le_max_left Rψ 0
        _ = ε⁻¹ * (ε * max Rψ 0) := by rw [inv_mul_cancel_left₀ hε.ne']
        _ < ε⁻¹ * ‖x - y‖ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hε)
    rw [integral_eq_zero_of_ae hae, mul_zero]
  exact hx hzero

/-- Realizes `mollifiedMeasureDensity μ ψ ε` as a Schwartz function when both `μ` and `ψ` have
compact support. -/
noncomputable def mollifiedSchwartz {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ_cs : HasCompactSupport (ψ : _ → ℝ))
    {ε : ℝ} (hε : 0 < ε) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  (hasCompactSupport_mollifiedMeasureDensity μ hsupp ψ hψ_cs hε).toSchwartzMap
    (contDiff_mollifiedMeasureDensity μ ψ hψ_cs hε)

@[simp]
lemma mollifiedSchwartz_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {R : ℝ} (hsupp : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ_cs : HasCompactSupport (ψ : _ → ℝ))
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    mollifiedSchwartz μ hsupp ψ hψ_cs hε x = mollifiedMeasureDensity μ ψ ε x := by
  unfold mollifiedSchwartz
  rfl

private lemma fourier_mollifiedWeighted_eq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (w : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦
      ((ε ^ (-(d : ℝ)) * ∫ z : EuclideanSpace ℝ (Fin d),
        ψ (ε⁻¹ • (y - z)) * w z ∂μ : ℝ) : ℂ)) ξ =
    (∫ z : EuclideanSpace ℝ (Fin d), (w z : ℂ) * (𝐞 (-⟪z, ξ⟫) : ℂ) ∂μ) *
      𝓕 (fun u : EuclideanSpace ℝ (Fin d) ↦ (ψ u : ℂ)) (ε • ξ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Mw : ℝ := SchwartzMap.seminorm ℝ 0 0 w
  have hw_bdd : ∀ z : E, |w z| ≤ Mw := fun z ↦ by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ w z
  have hprod : Integrable (fun p : E × E ↦
      ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪p.1, ξ⟫) : ℂ) *
        (ψ (ε⁻¹ • (p.1 - p.2)) : ℂ) * (w p.2 : ℂ)) (volume.prod μ) := by
    rw [← Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
    · simp only [Function.comp_apply, Prod.swap_prod_mk]
      constructor
      · refine ae_of_all _ fun z ↦ ?_
        have h1 : Integrable (fun y : E ↦ ε ^ (-(d : ℝ)) * |ψ (ε⁻¹ • (y - z))| * Mw) :=
          (((ψ.integrable.abs.comp_smul (μ := volume)
            (inv_ne_zero hε.ne')).comp_sub_right z).const_mul _).mul_const _
        refine h1.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hε.le _), Circle.norm_coe, mul_one]
        exact mul_le_mul_of_nonneg_left (hw_bdd z) (by positivity)
      · have hconst : ∀ z : E,
            ∫ y : E, ‖((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) *
              (ψ (ε⁻¹ • (y - z)) : ℂ) * (w z : ℂ)‖ ≤ Mw * ∫ u : E, |ψ u| := fun z ↦ by
          have hrew : ∀ y : E,
              ‖((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) *
                (ψ (ε⁻¹ • (y - z)) : ℂ) * (w z : ℂ)‖ =
              |w z| * (ε ^ (-(d : ℝ)) * |ψ (ε⁻¹ • (y - z))|) := fun y ↦ by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.rpow_nonneg hε.le _), Circle.norm_coe, mul_one]
            ring
          have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
          have hdet : |(ε⁻¹ ^ d)⁻¹| = ε ^ d := by
            rw [abs_of_pos (by positivity), inv_pow, inv_inv]
          simp_rw [hrew, integral_const_mul,
            integral_sub_right_eq_self (fun y : E ↦ |ψ (ε⁻¹ • y)|) z,
            volume.integral_comp_smul (fun u : E ↦ |ψ u|) ε⁻¹]
          rw [hdim, Real.rpow_neg hε.le, Real.rpow_natCast, smul_eq_mul, hdet,
            ← mul_assoc (ε ^ d)⁻¹ (ε ^ d), inv_mul_cancel₀ (pow_ne_zero d hε.ne'), one_mul]
          exact mul_le_mul_of_nonneg_right (hw_bdd z) (integral_nonneg fun _ ↦ abs_nonneg _)
        have hsm_norm : StronglyMeasurable (Function.uncurry fun (z y : E) ↦
            ‖((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) *
              (ψ (ε⁻¹ • (y - z)) : ℂ) * (w z : ℂ)‖) :=
          (by fun_prop : Continuous fun p : E × E ↦
            ‖((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪p.2, ξ⟫) : ℂ) *
              (ψ (ε⁻¹ • (p.2 - p.1)) : ℂ) * (w p.1 : ℂ)‖).stronglyMeasurable
        refine (integrable_const (Mw * ∫ u : E, |ψ u|)).mono'
          hsm_norm.integral_prod_right.aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hconst z
    · exact (by fun_prop : Continuous fun p : E × E ↦
        ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪p.2, ξ⟫) : ℂ) *
          (ψ (ε⁻¹ • (p.2 - p.1)) : ℂ) * (w p.1 : ℂ)).aestronglyMeasurable
  rw [Real.fourier_eq]
  have hterm : ∀ y : E,
      𝐞 (-⟪y, ξ⟫) • ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * w z ∂μ : ℝ) : ℂ) =
      ∫ z : E, ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) *
        (ψ (ε⁻¹ • (y - z)) : ℂ) * (w z : ℂ) ∂μ := fun y ↦ by
    have hof : ((∫ z : E, ψ (ε⁻¹ • (y - z)) * w z ∂μ : ℝ) : ℂ) =
        ∫ z : E, (ψ (ε⁻¹ • (y - z)) : ℂ) * (w z : ℂ) ∂μ := by
      dsimp only [E]
      refine Eq.trans integral_ofReal.symm ?_
      congr 1 with z
      exact Complex.ofReal_mul _ _
    rw [Complex.ofReal_mul, hof, Circle.smul_def, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul]
    congr 1 with z
    ring
  rw [funext hterm, integral_integral_swap hprod, ← integral_mul_const]
  congr 1 with z
  have hphase : ∀ y : E,
      ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) *
        (ψ (ε⁻¹ • (y - z)) : ℂ) * (w z : ℂ) =
      ((w z : ℂ) * (𝐞 (-⟪z, ξ⟫) : ℂ)) *
        (((ε ^ (-(d : ℝ)) : ℝ) : ℂ) *
          ((𝐞 (-⟪ε⁻¹ • (y - z), ε • ξ⟫) : ℂ) * (ψ (ε⁻¹ • (y - z)) : ℂ))) := fun y ↦ by
    have hinner : -⟪y, ξ⟫ = -⟪z, ξ⟫ + -⟪ε⁻¹ • (y - z), ε • ξ⟫ := by
      rw [inner_smul_left, inner_smul_right, inner_sub_left, RCLike.conj_to_real,
        ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      ring
    rw [hinner, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hfac : ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ y : E, (𝐞 (-⟪ε⁻¹ • (y - z), ε • ξ⟫) : ℂ) * (ψ (ε⁻¹ • (y - z)) : ℂ) =
      𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ) := by
    have hdet : |(ε⁻¹ ^ d)⁻¹| = ε ^ d := by
      rw [abs_of_pos (by positivity), inv_pow, inv_inv]
    rw [integral_sub_right_eq_self
        (fun y : E ↦ (𝐞 (-⟪ε⁻¹ • y, ε • ξ⟫) : ℂ) * (ψ (ε⁻¹ • y) : ℂ)) z,
      volume.integral_comp_smul (fun u : E ↦ (𝐞 (-⟪u, ε • ξ⟫) : ℂ) * (ψ u : ℂ)) ε⁻¹,
      hdim, Real.rpow_neg hε.le, Real.rpow_natCast, Complex.real_smul, hdet,
      Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hε.ne')), one_mul,
      Real.fourier_eq]
    congr 1 with u
  rw [funext hphase, integral_const_mul, integral_const_mul, hfac]

/-- **Uniform Salem decay for mollified measures and coordinate-weighted mollified densities**:
for a compactly supported finite Salem measure `μ` on `ℝ^d` (`α > 0`), a nonnegative unit-integral
Schwartz mollifier `ψ`, and any direction `v : ℝ^d`, both `𝓕 (μ^ε)` and
`𝓕 (fun y ↦ μ^ε(y) * ⟪y, v⟫)` satisfy a uniform decay bound `C' * (1 + ‖ξ‖) ^ (-α / 2)` for all
`ε ∈ (0, 1]` and all `ξ ∈ ℝ^d`. -/
theorem uniform_salemDecay_mollified_and_coord {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {R : ℝ} (hR : 0 < R) (hsupp : μ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hμ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-α / 2))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∫ x, ψ x = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ C' > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖𝓕 (fun y ↦ (mollifiedMeasureDensity μ ψ ε y : ℂ)) ξ‖ ≤ C' * (1 + ‖ξ‖) ^ (-α / 2) ∧
      ‖𝓕 (fun y ↦ ((mollifiedMeasureDensity μ ψ ε y * ⟪y, v⟫ : ℝ) : ℂ)) ξ‖ ≤
        C' * (1 + ‖ξ‖) ^ (-α / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₁, hC₁_pos, hμ₁⟩ := norm_fourierMeasure_le_one_add hα hC hμ
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let χ : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hχ_one : ∀ z ∈ closedBall (0 : E) R, χ z = 1 := fun z hz ↦ b.one_of_mem_closedBall hz
  have hinner_tg : Function.HasTemperateGrowth (fun z : E ↦ ⟪z, v⟫) :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  let χv : 𝓢(E, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun z : E ↦ ⟪z, v⟫) χ
  let ψv : 𝓢(E, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun u : E ↦ ⟪u, v⟫) ψ
  have hχv_eq : ∀ z ∈ closedBall (0 : E) R, χv z = ⟪z, v⟫ := fun z hz ↦ by
    change (SchwartzMap.smulLeftCLM ℝ (fun z : E ↦ ⟪z, v⟫) χ) z = ⟪z, v⟫
    rw [SchwartzMap.smulLeftCLM_apply_apply hinner_tg, smul_eq_mul, hχ_one z hz, mul_one]
  obtain ⟨C₂, hC₂_pos, hμ₂⟩ := salemDecay_mul_schwartz hα hC hμ χv
  let Mψv : ℝ := ∫ u : E, |ψv u|
  have hMψv : 0 ≤ Mψv := integral_nonneg fun _ ↦ abs_nonneg _
  let C' : ℝ := max C₁ (C₂ + C₁ * Mψv)
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C', hC'_pos, fun ε hε ξ ↦ ⟨?_, ?_⟩⟩
  · calc
      ‖𝓕 (fun y ↦ (mollifiedMeasureDensity μ ψ ε y : ℂ)) ξ‖
          ≤ ‖MeasureTheory.fourierMeasure μ ξ‖ :=
            norm_fourier_mollifiedMeasureDensity_le μ ψ hψ₀ hψ₁ hε.1 ξ
      _ ≤ C₁ * (1 + ‖ξ‖) ^ (-α / 2) := hμ₁ ξ
      _ ≤ C' * (1 + ‖ξ‖) ^ (-α / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (by linarith [norm_nonneg ξ]) _)
  · have hsplit : ∀ y : E,
        ((mollifiedMeasureDensity μ ψ ε y * ⟪y, v⟫ : ℝ) : ℂ) =
        ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ) +
        (ε : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ) := by
      intro y
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      have hae : ∀ᵐ z : E ∂μ,
          ψ (ε⁻¹ • (y - z)) * ⟪y, v⟫ =
          ψ (ε⁻¹ • (y - z)) * χv z + ε * ψv (ε⁻¹ • (y - z)) := by
        filter_upwards [ae_iff.mpr hsupp] with z hz
        have hψv_val : ψv (ε⁻¹ • (y - z)) = ⟪ε⁻¹ • (y - z), v⟫ * ψ (ε⁻¹ • (y - z)) := by
          change (SchwartzMap.smulLeftCLM ℝ (fun u : E ↦ ⟪u, v⟫) ψ) (ε⁻¹ • (y - z)) = _
          rw [SchwartzMap.smulLeftCLM_apply_apply hinner_tg, smul_eq_mul]
        rw [hχv_eq z hz, hψv_val, inner_smul_left, RCLike.conj_to_real, inner_sub_left]
        have hεne : ε ≠ 0 := hε.1.ne'
        field_simp [hεne]
        ring
      have hint1 : Integrable (fun z : E ↦ ψ (ε⁻¹ • (y - z)) * χv z) μ := by
        refine (integrable_const (SchwartzMap.seminorm ℝ 0 0 ψ *
          SchwartzMap.seminorm ℝ 0 0 χv)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ ψ _)
          (SchwartzMap.norm_le_seminorm ℝ χv z) (norm_nonneg _) (by positivity)
      have hint2 : Integrable (fun z : E ↦ ε * ψv (ε⁻¹ • (y - z))) μ := by
        refine (integrable_const (ε * SchwartzMap.seminorm ℝ 0 0 ψv)).mono' (by fun_prop)
          (ae_of_all _ fun z ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg hε.1.le]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψv _) hε.1.le
      rw [mollifiedMeasureDensity_def, mollifiedMeasureDensity_def, mul_assoc,
        ← integral_mul_const, integral_congr_ae hae, integral_add hint1 hint2,
        integral_const_mul]
      ring
    have hint_A : Integrable (fun y : E ↦
        ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ)) := by
      have hprod : Integrable (fun p : E × E ↦
          ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.1 - p.2)) * χv p.2) (volume.prod μ) := by
        rw [← Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
        · simp only [Function.comp_apply, Prod.swap_prod_mk]
          constructor
          · refine ae_of_all _ fun z ↦ ?_
            exact (((ψ.integrable.comp_smul (μ := volume)
              (inv_ne_zero hε.1.ne')).comp_sub_right z).const_mul _).mul_const _
          · have hsm_norm : StronglyMeasurable (Function.uncurry fun (z y : E) ↦
                ‖ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (y - z)) * χv z‖) :=
              (by fun_prop : Continuous fun p : E × E ↦
                ‖ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.2 - p.1)) * χv p.1‖).stronglyMeasurable
            refine (integrable_const (SchwartzMap.seminorm ℝ 0 0 χv * ∫ u : E, |ψ u|)).mono'
              hsm_norm.integral_prod_right.aestronglyMeasurable
              (ae_of_all _ fun z ↦ ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            have hrew : ∀ y : E, ‖ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (y - z)) * χv z‖ =
                |χv z| * (ε ^ (-(d : ℝ)) * |ψ (ε⁻¹ • (y - z))|) := fun y ↦ by
              simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
              ring
            have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
            have hdet : |(ε⁻¹ ^ d)⁻¹| = ε ^ d := by
              have hεpos : 0 < ε := hε.1
              rw [abs_of_pos (by positivity), inv_pow, inv_inv]
            simp_rw [hrew, integral_const_mul,
              integral_sub_right_eq_self (fun y : E ↦ |ψ (ε⁻¹ • y)|) z,
              volume.integral_comp_smul (fun u : E ↦ |ψ u|) ε⁻¹]
            rw [hdim, Real.rpow_neg hε.1.le, Real.rpow_natCast, smul_eq_mul, hdet,
              ← mul_assoc (ε ^ d)⁻¹ (ε ^ d), inv_mul_cancel₀ (pow_ne_zero d hε.1.ne'), one_mul]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ χv z)
              (integral_nonneg fun _ ↦ abs_nonneg _)
        · exact (by fun_prop : Continuous fun p : E × E ↦
            ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.2 - p.1)) * χv p.1).aestronglyMeasurable
      have hleft_real : Integrable (fun y : E ↦
          ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ) := by
        refine hprod.integral_prod_left.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
        congr 1 with z
        ring
      exact hleft_real.ofReal
    have hint_B : Integrable (fun y : E ↦
        (ε : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ)) := by
      have hprod : Integrable (fun p : E × E ↦
          ε ^ (-(d : ℝ)) * ψv (ε⁻¹ • (p.1 - p.2))) (volume.prod μ) := by
        rw [← Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
        · simp only [Function.comp_apply, Prod.swap_prod_mk]
          constructor
          · refine ae_of_all _ fun z ↦ ?_
            exact ((ψv.integrable.comp_smul (μ := volume)
              (inv_ne_zero hε.1.ne')).comp_sub_right z).const_mul _
          · have hconst : ∀ z : E,
                ∫ y : E, ‖ε ^ (-(d : ℝ)) * ψv (ε⁻¹ • (y - z))‖ = Mψv := fun z ↦ by
              simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.1.le _)]
              have hdim : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
              have hdet : |(ε⁻¹ ^ d)⁻¹| = ε ^ d := by
                have hεpos : 0 < ε := hε.1
                rw [abs_of_pos (by positivity), inv_pow, inv_inv]
              rw [integral_const_mul,
                integral_sub_right_eq_self (fun y : E ↦ |ψv (ε⁻¹ • y)|) z,
                volume.integral_comp_smul (fun u : E ↦ |ψv u|) ε⁻¹]
              rw [hdim, Real.rpow_neg hε.1.le, Real.rpow_natCast, smul_eq_mul, hdet, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero d hε.1.ne'), one_mul]
            rw [funext hconst]
            exact integrable_const Mψv
        · exact (by fun_prop : Continuous fun p : E × E ↦
            ε ^ (-(d : ℝ)) * ψv (ε⁻¹ • (p.2 - p.1))).aestronglyMeasurable
      have hleft := hprod.integral_prod_left
      simp_rw [integral_const_mul] at hleft
      exact hleft.ofReal.const_mul (ε : ℂ)
    have hfour_add :
        𝓕 (fun y : E ↦ ((mollifiedMeasureDensity μ ψ ε y * ⟪y, v⟫ : ℝ) : ℂ)) ξ =
        𝓕 (fun y : E ↦ ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ)) ξ +
        (ε : ℂ) * 𝓕 (fun y : E ↦ (mollifiedMeasureDensity μ ψv ε y : ℂ)) ξ := by
      rw [funext hsplit, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
      have hsmul : ∀ y : E,
          𝐞 (-⟪y, ξ⟫) • (((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ) +
            (ε : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ)) =
          (𝐞 (-⟪y, ξ⟫) : ℂ) *
            ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ) +
          (ε : ℂ) * ((𝐞 (-⟪y, ξ⟫) : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ)) :=
        fun y ↦ by rw [Circle.smul_def]; ring
      have hint_four_A : Integrable (fun y : E ↦
          (𝐞 (-⟪y, ξ⟫) : ℂ) *
            ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ)) := by
        dsimp only [E] at hint_A ⊢
        refine hint_A.norm.mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul hint_A.aestronglyMeasurable)
          (ae_of_all _ fun y ↦ ?_)
        rw [norm_mul, Circle.norm_coe, one_mul]
      have hint_four_B : Integrable (fun y : E ↦
          (ε : ℂ) * ((𝐞 (-⟪y, ξ⟫) : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ))) := by
        dsimp only [E] at hint_B ⊢
        have hB1 : Integrable (fun y ↦ (mollifiedMeasureDensity μ ψv ε y : ℂ)) := by
          simpa [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hε.1.ne')] using
            hint_B.const_mul ((ε : ℂ)⁻¹)
        have hint_b : Integrable (fun y ↦
            (𝐞 (-⟪y, ξ⟫) : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ)) := by
          refine hB1.norm.mono'
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul hB1.aestronglyMeasurable)
            (ae_of_all _ fun y ↦ ?_)
          rw [norm_mul, Circle.norm_coe, one_mul]
        exact hint_b.const_mul (ε : ℂ)
      have hA_eq :
          (∫ y : E, (𝐞 (-⟪y, ξ⟫) : ℂ) *
            ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ)) =
          (∫ y : E, 𝐞 (-⟪y, ξ⟫) •
            ((ε ^ (-(d : ℝ)) * ∫ z : E, ψ (ε⁻¹ • (y - z)) * χv z ∂μ : ℝ) : ℂ)) := by
        congr 1 with y
      have hB_eq :
          (∫ y : E, (𝐞 (-⟪y, ξ⟫) : ℂ) * ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ)) =
          (∫ y : E, 𝐞 (-⟪y, ξ⟫) • ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ)) := by
        congr 1 with y
      rw [funext hsmul, integral_add hint_four_A hint_four_B, integral_const_mul, hA_eq, hB_eq]
    have hfour_B :
        𝓕 (fun y : E ↦ (mollifiedMeasureDensity μ ψv ε y : ℂ)) ξ =
        MeasureTheory.fourierMeasure μ ξ * 𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ) := by
      have hconst1 : ∀ y : E,
          ((mollifiedMeasureDensity μ ψv ε y : ℝ) : ℂ) =
          ((ε ^ (-(d : ℝ)) * ∫ z : E, ψv (ε⁻¹ • (y - z)) * χ z ∂μ : ℝ) : ℂ) := fun y ↦ by
        congr 1
        rw [mollifiedMeasureDensity_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_iff.mpr hsupp] with z hz
        rw [hχ_one z hz, mul_one]
      rw [funext hconst1, fourier_mollifiedWeighted_eq μ χ ψv hε.1 ξ]
      congr 1
      rw [MeasureTheory.fourierMeasure_def]
      simp_rw [expChar_eq_fourierChar]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hsupp] with z hz
      rw [hχ_one z hz, Complex.ofReal_one, one_mul]
    rw [hfour_add, fourier_mollifiedWeighted_eq μ χv ψ hε.1 ξ, hfour_B]
    have hψ_bdd : ‖𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ)‖ ≤ 1 := by
      calc
        ‖𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ)‖ ≤ ∫ u : E, ‖(ψ u : ℂ)‖ :=
          Real.norm_fourier_le_integral_norm _ _
        _ = ∫ u : E, ψ u := integral_congr_ae (ae_of_all _ fun u ↦ by
            simp [Complex.norm_real, Real.norm_of_nonneg (hψ₀ u)])
        _ = 1 := hψ₁
    have hψv_bdd : ‖𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ)‖ ≤ Mψv := by
      calc
        ‖𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ)‖ ≤ ∫ u : E, ‖(ψv u : ℂ)‖ :=
          Real.norm_fourier_le_integral_norm _ _
        _ = Mψv := integral_congr_ae (ae_of_all _ fun u ↦ by simp [Complex.norm_real])
    have hterm1 :
        ‖∫ z : E, (χv z : ℂ) * (𝐞 (-⟪z, ξ⟫) : ℂ) ∂μ‖ *
          ‖𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ)‖ ≤ C₂ * (1 + ‖ξ‖) ^ (-α / 2) :=
      (mul_le_mul (hμ₂ ξ) hψ_bdd (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hterm2 :
        ε * (‖MeasureTheory.fourierMeasure μ ξ‖ * ‖𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ)‖) ≤
          1 * (C₁ * (1 + ‖ξ‖) ^ (-α / 2) * Mψv) := by
      refine mul_le_mul hε.2
        (mul_le_mul (hμ₁ ξ) hψv_bdd (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one
    calc
      ‖(∫ z : E, (χv z : ℂ) * (𝐞 (-⟪z, ξ⟫) : ℂ) ∂μ) * 𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ) +
          (ε : ℂ) * (MeasureTheory.fourierMeasure μ ξ *
            𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ))‖
          ≤ ‖(∫ z : E, (χv z : ℂ) * (𝐞 (-⟪z, ξ⟫) : ℂ) ∂μ) *
                𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ)‖ +
            ‖(ε : ℂ) * (MeasureTheory.fourierMeasure μ ξ *
              𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ))‖ :=
            norm_add_le _ _
      _ = ‖∫ z : E, (χv z : ℂ) * (𝐞 (-⟪z, ξ⟫) : ℂ) ∂μ‖ *
            ‖𝓕 (fun u : E ↦ (ψ u : ℂ)) (ε • ξ)‖ +
          ε * (‖MeasureTheory.fourierMeasure μ ξ‖ * ‖𝓕 (fun u : E ↦ (ψv u : ℂ)) (ε • ξ)‖) := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
      _ ≤ C₂ * (1 + ‖ξ‖) ^ (-α / 2) + 1 * (C₁ * (1 + ‖ξ‖) ^ (-α / 2) * Mψv) :=
            add_le_add hterm1 hterm2
      _ = (C₂ + C₁ * Mψv) * (1 + ‖ξ‖) ^ (-α / 2) := by ring
      _ ≤ C' * (1 + ‖ξ‖) ^ (-α / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (by linarith [norm_nonneg ξ]) _)

end SalemMultipliers

end Papers.arxiv_2111_12327
