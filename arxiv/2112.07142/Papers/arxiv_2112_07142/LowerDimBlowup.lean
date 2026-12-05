module

/- Source paper attribution (adapted work):
Adapted by AI-generated Lean 4 formalization from: Ryo Ikehata,
"$L^{2}$-blowup estimates of the plate equation", arXiv:2112.07142
(https://arxiv.org/abs/2112.07142). Copyright © 2021 Ryo Ikehata.
Source distributed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
This adapted formalization is provided without warranties of any kind
(Section 5, Disclaimer of Warranties, CC BY 4.0) and does not imply
endorsement by the original author. -/

public import PaperLib.Analysis.PDE.BiharmonicWave.Basic
public import PaperLib.Analysis.PDE.BiharmonicWave.Energy
public import PaperLib.Analysis.PDE.BiharmonicWave.Multiplier
public import PaperLib.Analysis.PDE.BiharmonicWave.Solution

import PaperLib.Analysis.Fourier.WeightedMoment.Oscillatory
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Low-Dimensional $L^2$-Blowup Estimates for the Whole-Space Plate Equation

This module formalizes the low-dimensional $L^2$-growth and blowup estimates for energy solutions
of the homogeneous whole-space biharmonic plate equation $u_{tt} + \Delta^2 u = 0$ on
$\mathbb{R}^n$ ($1 \le n \le 4$) with initial data $(u_0, u_1) \in W^{2,2}(\mathbb{R}^n) \times
L^2(\mathbb{R}^n)$:

1. **Combined initial-data norm** (`Papers.arxiv_2112_07142.ikehataInitNorm`):
   $I_{0,n}(u_0, u_1) = \|u_0\|_{L^2} + \|u_0\|_{L^1} + \|u_1\|_{L^2} + \|u_1\|_{L^1}$.
2. **Low-frequency $L^2$-lower bounds** (`Papers.arxiv_2112_07142.lemma_three_one`,
   `Papers.arxiv_2112_07142.lemma_three_two`):
   for $(u_0, u_1) \in L^1 \times L^{1,1}$ and $P = \int_{\mathbb{R}^n} u_1$, the Fourier
   transform $w(t) = \mathcal{F}_{\mathrm{ang}}(u(t))$ satisfies
   $\|w(t)\|_{L^2}^2 \ge C P^2 t^{2 - n/2}$ for $n \ge 1$, and
   $\|w(t)\|_{L^2}^2 \ge C P^2 \log t$ for $n = 4$ (via the $e^{-r^2}$ multiplier and the
   Ikehata–Onodera oscillatory lower bound).
3. **Frequency-localized $L^2$-upper bounds** (`Papers.arxiv_2112_07142.lemma_four_one`,
   `Papers.arxiv_2112_07142.lemma_four_two`):
   for $(u_0, u_1) \in (L^1 \cap L^2) \times (L^1 \cap L^2)$,
   $\|w(t)\|_{L^2}^2 \le C (\|u_0\|_{L^2}^2 + \|u_0\|_{L^1}^2 + \|u_1\|_{L^2}^2 +
   \|u_1\|_{L^1}^2) t^{2 - n/2}$ for $n \in \{1, 2, 3\}$ and
   $\|w(t)\|_{L^2}^2 \le C (\|u_0\|_{L^2}^2 + \|u_0\|_{L^1}^2 + \|u_1\|_{L^2}^2 +
   \|u_1\|_{L^1}^2) \log t$ for $n = 4$.
4. **Main low-dimensional $L^2$-blowup theorems** (`Papers.arxiv_2112_07142.theorem_one_one_upper`,
   `Papers.arxiv_2112_07142.theorem_one_one_lower`, `Papers.arxiv_2112_07142.theorem_one_one`,
   `Papers.arxiv_2112_07142.theorem_one_two_upper`, `Papers.arxiv_2112_07142.theorem_one_two_lower`,
   `Papers.arxiv_2112_07142.theorem_one_two`):
   converting the Fourier-side estimates to $\|u(t)\|_{L^2}$ via angular Plancherel, yielding sharp
   growth rates $t^{1 - n/4}$ for $n \in \{1, 2, 3\}$ and $\sqrt{\log t}$ for $n = 4$.

## Main declarations

* `Papers.arxiv_2112_07142.ikehataInitNorm`, `Papers.arxiv_2112_07142.ikehataInitNorm_def`,
  `Papers.arxiv_2112_07142.ikehataInitNorm_nonneg`.
* `Papers.arxiv_2112_07142.lemma_three_one`, `Papers.arxiv_2112_07142.lemma_three_two`.
* `Papers.arxiv_2112_07142.lemma_four_one`, `Papers.arxiv_2112_07142.lemma_four_two`.
* `Papers.arxiv_2112_07142.theorem_one_one_upper`, `Papers.arxiv_2112_07142.theorem_one_one_lower`,
  `Papers.arxiv_2112_07142.theorem_one_one`.
* `Papers.arxiv_2112_07142.theorem_one_two_upper`, `Papers.arxiv_2112_07142.theorem_one_two_lower`,
  `Papers.arxiv_2112_07142.theorem_one_two`.

## Source correspondence

* `main.tex`:
  * Section 1 (`I_{0,n}`): `Papers.arxiv_2112_07142.ikehataInitNorm`.
  * Section 1, Theorem 1.1: `Papers.arxiv_2112_07142.theorem_one_one_upper`,
    `Papers.arxiv_2112_07142.theorem_one_one_lower`, `Papers.arxiv_2112_07142.theorem_one_one`.
  * Section 1, Theorem 1.2: `Papers.arxiv_2112_07142.theorem_one_two_upper`,
    `Papers.arxiv_2112_07142.theorem_one_two_lower`, `Papers.arxiv_2112_07142.theorem_one_two`.
  * Section 3, Lemma 3.1 and Lemma 3.2: `Papers.arxiv_2112_07142.lemma_three_one`,
    `Papers.arxiv_2112_07142.lemma_three_two`.
  * Section 4, Lemma 4.1 and Lemma 4.2: `Papers.arxiv_2112_07142.lemma_four_one`,
    `Papers.arxiv_2112_07142.lemma_four_two`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_07142

open MeasureTheory Metric Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Initial-Data Norm $I_{0,n}$ -/

/-- The combined $L^2 \cap L^1$ initial-data norm $I_{0,n}(u_0, u_1) = \|u_0\|_{L^2} +
\|u_0\|_{L^1} + \|u_1\|_{L^2} + \|u_1\|_{L^1}$ on $\mathbb{R}^n$. -/
def ikehataInitNorm {n : ℕ}
    (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))) : ℝ :=
  ‖Wkp.value 2 u₀‖ + (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) +
    ‖u₁‖ + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|)

/-- Definitional unfolding of `Papers.arxiv_2112_07142.ikehataInitNorm`. -/
theorem ikehataInitNorm_def {n : ℕ}
    (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))) :
    ikehataInitNorm u₀ u₁ =
      ‖Wkp.value 2 u₀‖ + (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) +
        ‖u₁‖ + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) :=
  rfl

/-- `Papers.arxiv_2112_07142.ikehataInitNorm` is always nonnegative. -/
theorem ikehataInitNorm_nonneg {n : ℕ}
    (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))) :
    0 ≤ ikehataInitNorm u₀ u₁ := by
  rw [ikehataInitNorm_def]
  have h1 : 0 ≤ ∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  positivity

/-! ### Private Bridges and Analytical Helpers -/

section Helpers

private lemma angFourierL2_toComplexLp_ae_eq {n : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (angFourierL2 (toComplexLp f) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) := by
  have h2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) 2 volume :=
    (Lp.memLp (toComplexLp f)).ae_eq (coeFn_toComplexLp f)
  have hlp : h2.toLp (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) = toComplexLp f :=
    Lp.ext (by filter_upwards [h2.coeFn_toLp, coeFn_toComplexLp f] with x h1 h2'; rw [h1, h2'])
  rw [← hlp]; exact angFourierL2_toLp_ae_eq hf.ofReal h2

private lemma norm_sq_angFourierL2_toComplexLp {n : ℕ}
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))) :
    ‖angFourierL2 (toComplexLp f)‖ ^ 2 = (2 * π) ^ n * ‖f‖ ^ 2 := by
  rw [norm_sq_angFourierL2, finrank_euclideanSpace_fin, norm_toComplexLp]

private lemma sq_norm_angFourier_ofReal_le {n : ℕ}
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin n), |(f : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_angFourier_le _ ξ).trans_eq
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_))) 2
  dsimp only; rw [Complex.norm_real, Real.norm_eq_abs]

private lemma sq_norm_add_ge_half_sub (a b : ℂ) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have hsq : ‖a‖ ^ 2 ≤ (‖a + b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (calc ‖a‖ = ‖(a + b) - b‖ := by ring_nf
      _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le _ _) 2
  nlinarith [sq_nonneg (‖a + b‖ - ‖b‖)]

private lemma toSphere_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩
  exact mul_pos (Nat.cast_pos.mpr hn) (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)

private lemma mul_sinc_sq_le_sq (t θ : ℝ) : (t * Real.sinc θ) ^ 2 ≤ t ^ 2 := by
  rw [← sq_abs (t * Real.sinc θ), ← sq_abs t, abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)) 2

private lemma integrable_sinc_sq_mul_norm_sq {n : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ)) (t : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
      ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2) := by
  have hL2 := ((Lp.memLp (angFourierL2 (toComplexLp f))).ae_eq
    (angFourierL2_toComplexLp_ae_eq hf)).integrable_norm_pow two_ne_zero
  refine (hL2.const_mul (t ^ 2)).mono' (((continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul (continuous_norm.pow 2)))).pow 2).aestronglyMeasurable.mul
    hL2.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_sinc_sq_le_sq t _) (sq_nonneg _)

private lemma integrable_cos_sq_mul_norm_sq {n : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (t : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (Real.cos (t * ‖ξ‖ ^ 2)) ^ 2 * ‖(g : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := by
  have hL2 := (Lp.memLp g).integrable_norm_pow two_ne_zero
  refine hL2.mono' (((Real.continuous_cos.comp (continuous_const.mul (continuous_norm.pow 2))).pow
    2).aestronglyMeasurable.mul hL2.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)

private lemma integral_cos_sq_angFourierL2_le {n : ℕ}
    (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2) (t : ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), (Real.cos (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤ (2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2 := by
  refine (integral_mono
    (integrable_cos_sq_mul_norm_sq (angFourierL2 (toComplexLp (Wkp.value 2 u₀))) t)
    ((Lp.memLp (angFourierL2 (toComplexLp (Wkp.value 2 u₀)))).integrable_norm_pow two_ne_zero)
    fun ξ ↦ mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)).trans_eq ?_
  rw [Lp.integral_norm_sq_eq_norm_sq, norm_sq_angFourierL2_toComplexLp]

private lemma plateSolution_fourier_lower_ae {n : ℕ}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hu : IsPlateEnergySolution u u₀ u₁)
    (hu₁ : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) (t : ℝ) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      (1 / 2 : ℝ) * ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2) -
        (Real.cos (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
  filter_upwards [angFourierL2_plateSolution_ae_eq hu t,
    angFourierL2_toComplexLp_ae_eq hu₁] with ξ hsol hw1
  rw [hsol, hw1]
  have h := sq_norm_add_ge_half_sub
    (((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ)
    (((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      (angFourierL2 (toComplexLp (Wkp.value 2 u₀)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ)
  rw [add_comm] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h; linarith

private lemma plateSolution_fourier_upper_max {n : ℕ}
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hu : IsPlateEnergySolution u u₀ u₁)
    (hu₁ : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ))
    {t c₁ c₂ factor : ℝ} (hfac : 1 ≤ factor)
    (hF : ∫ ξ : EuclideanSpace ℝ (Fin n), (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
      (c₁ * (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 + c₂ * ‖u₁‖ ^ 2) * factor) :
    ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 ≤
      2 * max ((2 * π) ^ n) (max c₁ c₂) *
        (‖Wkp.value 2 u₀‖ ^ 2 +
          (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 +
          ‖u₁‖ ^ 2 + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2) * factor := by
  have hw_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := (Lp.memLp _).integrable_norm_pow two_ne_zero
  have h0_int := (integrable_cos_sq_mul_norm_sq
    (angFourierL2 (toComplexLp (Wkp.value 2 u₀))) t).const_mul 2
  have h1_int := (integrable_sinc_sq_mul_norm_sq hu₁ t).const_mul 2
  have hae : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
        2 * ((Real.cos (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) :
            EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) +
        2 * ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2) := by
    filter_upwards [angFourierL2_plateSolution_ae_eq hu t,
      angFourierL2_toComplexLp_ae_eq hu₁] with ξ hsol hw1
    rw [hsol, hw1]
    have hsq : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
      have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have h := hsq (((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        (angFourierL2 (toComplexLp (Wkp.value 2 u₀)) : EuclideanSpace ℝ (Fin n) → ℂ) ξ)
      (((t * Real.sinc (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
        angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h; linarith
  have h_upper := integral_mono_ae hw_int (h0_int.add h1_int) hae
  dsimp only [Pi.add_apply] at h_upper
  rw [Lp.integral_norm_sq_eq_norm_sq, integral_add h0_int h1_int,
    integral_const_mul, integral_const_mul] at h_upper
  have hcos_le := integral_cos_sq_angFourierL2_le u₀ t
  have hcos_fac := le_mul_of_one_le_right (by positivity :
    0 ≤ (2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2) hfac
  let M := max ((2 * π) ^ n) (max c₁ c₂)
  let L₁ := ∫ x : EuclideanSpace ℝ (Fin n), |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|
  have hM1 : (2 * π) ^ n ≤ M := le_max_left _ _
  have hM2 : c₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : c₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM1
  have hfac_nn : 0 ≤ factor := zero_le_one.trans hfac
  have hadd : 0 ≤ 2 * M * (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 *
      factor := by positivity
  calc ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2
      ≤ 2 * ((2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2 * factor) +
          2 * ((c₁ * L₁ ^ 2 + c₂ * ‖u₁‖ ^ 2) * factor) := by linarith
    _ ≤ 2 * (M * ‖Wkp.value 2 u₀‖ ^ 2 * factor) +
          2 * ((M * L₁ ^ 2 + M * ‖u₁‖ ^ 2) * factor) := by gcongr
    _ ≤ _ := by linarith

private lemma integrable_exp_neg_norm_sq {n : ℕ} :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖ξ‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin n)) (b := (1 : ℂ)) zero_lt_one 0 0
  refine (Complex.reCLM.integrable_comp hc).congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Function.comp_apply]; rw [Complex.reCLM_apply]
  simp only [zero_mul, add_zero, neg_mul, one_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integrable_exp_neg_norm_sq_div_norm_sq_finFour :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) := by
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) volume :=
    ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.div
      (continuous_norm.pow 2).measurable).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_closedBall_norm_rpow (n := 4) (by norm_num) (α := -2)
      (by norm_num) 1).mono' hmeas.restrict (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ξ 0 with rfl | _
    · simp
    · rw [div_eq_mul_inv, show (‖ξ‖ ^ 2)⁻¹ = ‖ξ‖ ^ (-2 : ℝ) by
        rw [Real.rpow_neg (norm_nonneg _), show (2 : ℝ) = (2 : ℕ) by rfl, Real.rpow_natCast]]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖]))
  · refine integrable_exp_neg_norm_sq.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (Real.exp_pos _).le (one_le_pow₀ hξ.le)

private lemma integral_exp_neg_norm_sq_mul_sinc_sq_finFour_ge {t : ℝ} (ht : Real.exp 1 ≤ t) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ *
        (Real.exp (-1) / 8) * Real.log t ≤
      ∫ ξ : EuclideanSpace ℝ (Fin 4),
        Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 := by
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2) :=
    (integrable_exp_neg_norm_sq.const_mul (t ^ 2)).mono'
      (((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul ((continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul (continuous_norm.pow 2)))).pow
        2)).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (mul_sinc_sq_le_sq t _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _))
  rw [integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hinner : ∀ r ∈ Ioi (0 : ℝ), r ^ (4 - 1) • ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2) *
          (t * Real.sinc (t * ‖r • (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ *
        (Real.exp (-r ^ 2) * (Real.sin (t * r ^ 2)) ^ 2 / r) := fun r (hr : 0 < r) ↦ by
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2) *
          (t * Real.sinc (t * ‖r • (u : EuclideanSpace ℝ (Fin 4))‖ ^ 2)) ^ 2 =
          Real.exp (-r ^ 2) * (t * Real.sinc (t * r ^ 2)) ^ 2 := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
    simp_rw [hconst, integral_const, smul_eq_mul]
    have ht0 : t ≠ 0 := (lt_of_lt_of_le (Real.exp_pos 1) ht).ne'
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    rw [show t * Real.sinc (t * r ^ 2) = Real.sin (t * r ^ 2) / r ^ 2 by
      rw [Real.sinc_of_ne_zero (mul_ne_zero ht0 hr2)]; field_simp [ht0, hr2],
      div_pow, show (r ^ 2) ^ 2 = r ^ 4 by ring, show (4 : ℕ) - 1 = 3 from rfl]
    field_simp [hr.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_exp_neg_sq_mul_sin_sq_div_ge_log ht)
    (toSphere_real_univ_pos (by norm_num)).le

private lemma integral_le_cover_fin {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f) (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (hA : ∀ i, MeasurableSet (A i))
    (hcov : ∀ ξ, ∃ i, ξ ∈ A i) :
    ∫ ξ, f ξ ≤ ∑ i, ∫ ξ in A i, f ξ := by
  have hi : ∀ i, Integrable ((A i).indicator f) := fun i ↦ hf.indicator (hA i)
  refine (integral_mono hf (integrable_finsetSum Finset.univ fun i _ ↦ hi i) fun ξ ↦ ?_).trans_eq
    ((integral_finsetSum Finset.univ fun i _ ↦ hi i).trans
      (Finset.sum_congr rfl fun i _ ↦ integral_indicator (hA i)))
  obtain ⟨i₀, hi₀⟩ := hcov ξ
  exact (indicator_of_mem hi₀ f).symm.trans_le (Finset.single_le_sum
    (fun j _ ↦ indicator_nonneg (fun _ _ ↦ hf_nn _) _) (Finset.mem_univ i₀))

private lemma setIntegral_sinc_sq_ball_le {n : ℕ} (hn : 1 ≤ n)
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ)) {t R : ℝ} (hR : 0 < R) :
    ∫ ξ in closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ * R ^ n / n) *
        t ^ 2 * (∫ x : EuclideanSpace ℝ (Fin n), |(f : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L1 := ∫ x : EuclideanSpace ℝ (Fin n), |(f : EuclideanSpace ℝ (Fin n) → ℝ) x|
  refine (setIntegral_mono_on ((integrable_sinc_sq_mul_norm_sq hf t).integrableOn)
    ((integrableOn_closedBall_norm_rpow hn (α := 0) (by linarith) R).const_mul (t ^ 2 * L1 ^ 2))
    measurableSet_closedBall fun ξ _ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact mul_le_mul (mul_sinc_sq_le_sq t _) (sq_norm_angFourier_ofReal_le f ξ)
        (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [integral_const_mul, integral_closedBall_norm_rpow hn hR (α := 0) (by linarith),
    add_zero, Real.rpow_natCast]; ring

private lemma setIntegral_sinc_sq_annulus_le {n : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ)) {t r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂},
        (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin n), |(f : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 *
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, ‖ξ‖ ^ (-4 : ℝ) := by
  let L1 := ∫ x : EuclideanSpace ℝ (Fin n), |(f : EuclideanSpace ℝ (Fin n) → ℝ) x|
  refine (setIntegral_mono_on ((integrable_sinc_sq_mul_norm_sq hf t).integrableOn)
    ((integrableOn_annulus_norm_rpow hr₁ (α := -4)).const_mul (L1 ^ 2))
    ((measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)) fun ξ hξ ↦ ?_).trans_eq
    (integral_const_mul _ _)
  have hsinc : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 ≤ ‖ξ‖ ^ (-4 : ℝ) := by
    rw [mul_sinc_mul_norm_sq_eq_sin_div_norm_sq (norm_pos_iff.mp (hr₁.trans_le hξ.1)), div_pow,
      Real.rpow_neg (norm_nonneg _), show (4 : ℝ) = (4 : ℕ) by rfl, Real.rpow_natCast,
      div_eq_mul_inv, show (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ 4 by ring]
    exact mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one _)
  exact (mul_le_mul hsinc (sq_norm_angFourier_ofReal_le f ξ) (sq_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm _ _)

private lemma setIntegral_sinc_sq_tail_le {n : ℕ}
    {f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hf : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ)) {t R : ℝ} (hR : 0 < R) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | R ≤ ‖ξ‖},
        (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
      R ^ (-4 : ℝ) * ((2 * π) ^ n * ‖f‖ ^ 2) := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {ξ | R ≤ ‖ξ‖}
  have hL2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2) :=
    ((Lp.memLp (angFourierL2 (toComplexLp f))).ae_eq
      (angFourierL2_toComplexLp_ae_eq hf)).integrable_norm_pow two_ne_zero
  have h1 : ∫ ξ in A, (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
      ∫ ξ in A, R ^ (-4 : ℝ) *
        ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 := by
    refine setIntegral_mono_on (integrable_sinc_sq_mul_norm_sq hf t).integrableOn
      (hL2.const_mul (R ^ (-4 : ℝ))).integrableOn
      (measurableSet_le measurable_const continuous_norm.measurable) fun ξ (hξ : R ≤ ‖ξ‖) ↦ ?_
    have hsinc : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 ≤ R ^ (-4 : ℝ) := by
      rw [mul_sinc_mul_norm_sq_eq_sin_div_norm_sq (norm_pos_iff.mp (hR.trans_le hξ)), div_pow,
        show (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ 4 by ring, div_eq_mul_inv]
      refine (mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one _)).trans ?_
      rw [Real.rpow_neg hR.le, show (4 : ℝ) = (4 : ℕ) by rfl, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hR 4) (pow_le_pow_left₀ hR.le hξ 4)
    exact mul_le_mul_of_nonneg_right hsinc (sq_nonneg _)
  refine h1.trans ((integral_const_mul _ _).le.trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg hR.le _)))
  have hfull : ∫ ξ : EuclideanSpace ℝ (Fin n),
      ‖angFourier (fun x ↦ ((f : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 =
      (2 * π) ^ n * ‖f‖ ^ 2 := by
    rw [← norm_sq_angFourierL2_toComplexLp f, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      (angFourierL2_toComplexLp_ae_eq hf |>.mono fun _ h ↦ by dsimp only; rw [h])
  rw [← hfull]; exact setIntegral_le_integral hL2 (ae_of_all _ fun _ ↦ sq_nonneg _)

private lemma lowFreq_ball_lower_step {n : ℕ} (hn : 1 ≤ n)
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))}
    (hu : IsPlateEnergySolution u u₀ u₁)
    (hu₀_L1 : Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ))
    (hu₁_L11 : MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) {t : ℝ} (ht1 : 1 ≤ t) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        (1 / 2 : ℝ) ^ n / (16 * n)) *
        (∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 *
        t ^ (2 - (n : ℝ) / 2) -
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        (1 / 2 : ℝ) ^ (n + 2) / (2 * ((n : ℝ) + 2)) *
        (weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume) ^ 2) *
        t ^ (1 - (n : ℝ) / 2) -
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ *
        (1 / 2 : ℝ) ^ n / n *
        (∫ x : EuclideanSpace ℝ (Fin n),
          |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2) *
        t ^ (-(n : ℝ) / 2) ≤
      ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let ω := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ
  let P := ∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x
  let W₁ := weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume
  let L₀ := ∫ x : EuclideanSpace ℝ (Fin n), |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|
  let δ₀ : ℝ := 1 / 2
  let R : ℝ := δ₀ * t ^ (-(1 / 2 : ℝ))
  have hR : 0 < R := by positivity
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R
  have hR_pow : R ^ n = δ₀ ^ n * t ^ (-(n : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]; congr 2; ring
  have hw_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) := (Lp.memLp _).integrable_norm_pow two_ne_zero
  have hu₁_L1 : Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) := hu₁_L11.integrable
  have hpt_ae : ∀ᵐ ξ ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict B),
      (1 / 16 : ℝ) * t ^ 2 * P ^ 2 -
        (1 / 2 : ℝ) * t ^ 2 * W₁ ^ 2 * ‖ξ‖ ^ (2 : ℝ) - L₀ ^ 2 * ‖ξ‖ ^ (0 : ℝ) ≤
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 (u t))) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (plateSolution_fourier_lower_ae hu hu₁_L1 t),
      ae_restrict_of_ae (angFourierL2_toComplexLp_ae_eq hu₀_L1)] with ξ hξ hlow hw0_ξ
    rw [mem_closedBall_zero_iff] at hξ
    have hR_sq : R ^ 2 = δ₀ ^ 2 * t⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hangle : t * ‖ξ‖ ^ 2 ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ 2) ht_pos.le).trans_eq
        (by rw [hR_sq]; dsimp [δ₀]; field_simp [ht_pos.ne']; ring)
    have hsinc_sq_ge : (1 / 4 : ℝ) ≤ (Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 := by
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ t * ‖ξ‖ ^ 2)
        (by linarith) (by linarith : t * ‖ξ‖ ^ 2 ≤ π / 3)
      rw [Real.cos_pi_div_three] at hcos
      have hs := hcos.trans (Real.cos_le_sinc (by rw [abs_of_nonneg (by positivity)]; linarith))
      nlinarith
    have hw1_ge : (1 / 2 : ℝ) * P ^ 2 -
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ - (P : ℂ)‖ ^ 2 ≤
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2 := by
      have h := sq_norm_add_ge_half_sub (P : ℂ)
        (angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ - (P : ℂ))
      rwa [show (P : ℂ) + (angFourier _ ξ - (P : ℂ)) = angFourier _ ξ by ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    have herr1 : ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ -
        (P : ℂ)‖ ^ 2 ≤ W₁ ^ 2 * ‖ξ‖ ^ (2 : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_angFourier_ofReal_sub_integral_one_le hu₁_L11 ξ)
        2).trans_eq (by dsimp [W₁]; rw [mul_pow, mul_comm (‖ξ‖ ^ 2), ← Real.rpow_two ‖ξ‖])
    have hterm1 : (1 / 16 : ℝ) * t ^ 2 * P ^ 2 ≤
        (1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 * ((1 / 2 : ℝ) * P ^ 2) := by
      rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left hsinc_sq_ge
        (by positivity : 0 ≤ (1 / 4 : ℝ) * t ^ 2 * P ^ 2)]
    have hterm2 : (1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ - (P : ℂ)‖ ^ 2 ≤
        (1 / 2 : ℝ) * t ^ 2 * W₁ ^ 2 * ‖ξ‖ ^ (2 : ℝ) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (mul_sinc_sq_le_sq t _) (by positivity)) herr1
        (sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hterm3 : (Real.cos (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖(angFourierL2 (toComplexLp (Wkp.value 2 u₀)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤ L₀ ^ 2 * ‖ξ‖ ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one, hw0_ξ]
      exact (mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one _)).trans
        (sq_norm_angFourier_ofReal_le (Wkp.value 2 u₀) ξ)
    have hmul_w1 := mul_le_mul_of_nonneg_left hw1_ge (by positivity :
      0 ≤ (1 / 2 : ℝ) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2)
    linarith
  have hi_a : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 16 : ℝ) * t ^ 2 * P ^ 2)
      B volume := integrableOn_const measure_closedBall_lt_top.ne
  have hi_b : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * t ^ 2 * W₁ ^ 2 * ‖ξ‖ ^ (2 : ℝ)) B volume :=
    (integrableOn_closedBall_norm_rpow hn (α := 2) (by linarith) R).const_mul _
  have hi_c : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ L₀ ^ 2 * ‖ξ‖ ^ (0 : ℝ))
      B volume := (integrableOn_closedBall_norm_rpow hn (α := 0) (by linarith) R).const_mul _
  have hi_ab : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 / 16 : ℝ) * t ^ 2 * P ^ 2 - (1 / 2 : ℝ) * t ^ 2 * W₁ ^ 2 * ‖ξ‖ ^ (2 : ℝ)) B volume :=
    hi_a.sub hi_b
  have h_int_B := setIntegral_mono_ae_restrict (hi_ab.sub hi_c) hw_int.integrableOn hpt_ae
  dsimp only [Pi.sub_apply] at h_int_B
  rw [integral_sub hi_ab hi_c, integral_sub hi_a hi_b] at h_int_B
  have ha : ∫ _ in B, (1 / 16 : ℝ) * t ^ 2 * P ^ 2 =
      (ω * δ₀ ^ n / (16 * n)) * P ^ 2 * t ^ (2 - (n : ℝ) / 2) := by
    have h0 := integral_closedBall_norm_rpow hn hR (α := 0) (by linarith)
    simp only [Real.rpow_zero, add_zero, Real.rpow_natCast, setIntegral_const,
      smul_eq_mul, mul_one] at h0
    rw [setIntegral_const, smul_eq_mul, h0, hR_pow,
      show t ^ 2 * t ^ (-(n : ℝ) / 2) = t ^ (2 - (n : ℝ) / 2) by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; ring |>.symm]
    dsimp [ω]; ring
  have hb : ∫ ξ in B, (1 / 2 : ℝ) * t ^ 2 * W₁ ^ 2 * ‖ξ‖ ^ (2 : ℝ) =
      (ω * δ₀ ^ (n + 2) / (2 * ((n : ℝ) + 2)) * W₁ ^ 2) * t ^ (1 - (n : ℝ) / 2) := by
    have hR_pow2 : R ^ ((n : ℝ) + 2) = δ₀ ^ (n + 2) * t ^ (-1 - (n : ℝ) / 2) := by
      rw [show (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]; congr 2; push_cast; ring
    rw [integral_const_mul, integral_closedBall_norm_rpow hn hR (α := 2) (by linarith), hR_pow2]
    have ht1' : t ^ 2 * t ^ (-1 - (n : ℝ) / 2) = t ^ (1 - (n : ℝ) / 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; ring
    dsimp [ω]; rw [← ht1']; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
  have hc : ∫ ξ in B, L₀ ^ 2 * ‖ξ‖ ^ (0 : ℝ) = (ω * δ₀ ^ n / n * L₀ ^ 2) * t ^ (-(n : ℝ) / 2) := by
    rw [integral_const_mul, integral_closedBall_norm_rpow hn hR (α := 0) (by linarith),
      add_zero, Real.rpow_natCast, hR_pow]; ring
  rw [ha, hb, hc] at h_int_B
  refine h_int_B.trans ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact setIntegral_le_integral hw_int (ae_of_all _ fun _ ↦ sq_nonneg _)

private lemma finFour_err_integrand_le
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))}
    (hu₁_L11 : MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ -
          ((∫ x : EuclideanSpace ℝ (Fin 4), (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℝ) : ℂ)‖ ^ 2 ≤
      (weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) volume) ^ 2 *
        (Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) := by
  have herr := pow_le_pow_left₀ (norm_nonneg _)
    (norm_angFourier_ofReal_sub_integral_one_le hu₁_L11 ξ) 2
  rw [mul_pow] at herr
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [← integral_complex_ofReal]
  · have hsinc : (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 ≤ 1 / ‖ξ‖ ^ 4 := by
      rw [mul_sinc_mul_norm_sq_eq_sin_div_norm_sq hξ, div_pow, show (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ 4 by ring]
      exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hsinc (Real.exp_pos _).le) herr
      (sq_nonneg _) (by positivity)).trans_eq ?_
    have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ; field_simp [hnorm]

private lemma finFour_weighted_lower_step
    {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2}
    {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2}
    {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))}
    (hu : IsPlateEnergySolution u u₀ u₁)
    (hu₁_L11 : MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ))
    {t : ℝ} (hte : Real.exp 1 ≤ t) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ * Real.exp (-1) / 32) *
        (∫ x : EuclideanSpace ℝ (Fin 4), (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x) ^ 2 * Real.log t -
        ((1 / 2 : ℝ) * (weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) volume) ^ 2 *
          (∫ ξ : EuclideanSpace ℝ (Fin 4), Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ 2) +
          (2 * π) ^ 4 * ‖Wkp.value 2 u₀‖ ^ 2) ≤
      ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 := by
  let ω₄ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ
  let P := ∫ x : EuclideanSpace ℝ (Fin 4), (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x
  let W₁ := weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) volume
  let E₄ := ∫ ξ : EuclideanSpace ℝ (Fin 4), Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ 2
  have hu₁_L1 : Integrable (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) := hu₁_L11.integrable
  have h1_int := (integrable_sinc_sq_mul_norm_sq hu₁_L1 t).const_mul (1 / 2 : ℝ)
  have h0_int := integrable_cos_sq_mul_norm_sq (angFourierL2 (toComplexLp (Wkp.value 2 u₀))) t
  have h_int1 := integral_mono_ae (h1_int.sub h0_int)
    ((Lp.memLp (angFourierL2 (toComplexLp (Wkp.value 2 (u t))))).integrable_norm_pow two_ne_zero)
    (plateSolution_fourier_lower_ae hu hu₁_L1 t)
  dsimp only [Pi.sub_apply] at h_int1
  rw [integral_sub h1_int h0_int, integral_const_mul, Lp.integral_norm_sq_eq_norm_sq] at h_int1
  have hcos_le := integral_cos_sq_angFourierL2_le u₀ t
  let M₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun ξ ↦
    Real.exp (-‖ξ‖ ^ 2) * (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2
  let M₂ : EuclideanSpace ℝ (Fin 4) → ℝ := fun ξ ↦
    M₁ ξ * ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ - (P : ℂ)‖ ^ 2
  have hM₁_int : Integrable M₁ :=
    (integrable_exp_neg_norm_sq.const_mul (t ^ 2)).mono'
      (((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul ((continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul (continuous_norm.pow 2)))).pow
        2)).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (by dsimp [M₁]; positivity)]
      exact (mul_le_mul_of_nonneg_left (mul_sinc_sq_le_sq t _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _))
  have hM₂_int : Integrable M₂ := by
    have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ - (P : ℂ) :=
      (continuous_angFourier hu₁_L1.ofReal).sub continuous_const
    refine (integrable_exp_neg_norm_sq_div_norm_sq_finFour.const_mul (W₁ ^ 2)).mono'
      (((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul ((continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul (continuous_norm.pow 2)))).pow 2)).mul
        (hcont.norm.pow 2)).aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (by dsimp [M₂, M₁]; positivity)]
      exact finFour_err_integrand_le hu₁_L11 t ξ)
  have hM₂_bound : ∫ ξ, M₂ ξ ≤ W₁ ^ 2 * E₄ :=
    (integral_mono hM₂_int (integrable_exp_neg_norm_sq_div_norm_sq_finFour.const_mul (W₁ ^ 2))
      (finFour_err_integrand_le hu₁_L11 t)).trans_eq (integral_const_mul _ _)
  have hpt2 : ∀ ξ : EuclideanSpace ℝ (Fin 4),
      (1 / 4 : ℝ) * P ^ 2 * M₁ ξ - (1 / 2 : ℝ) * M₂ ξ ≤
        (1 / 2 : ℝ) * ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ‖ ^ 2) := fun ξ ↦ by
    have hexp : Real.exp (-‖ξ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ξ‖])
    have hsq := sq_norm_add_ge_half_sub (P : ℂ)
      (angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ - (P : ℂ))
    rw [show (P : ℂ) + (angFourier _ ξ - (P : ℂ)) = angFourier _ ξ by ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by dsimp [M₁]; positivity : 0 ≤ (1 / 2 : ℝ) * M₁ ξ)
    have hdrop : (1 / 2 : ℝ) * M₁ ξ *
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ‖ ^ 2 ≤
        (1 / 2 : ℝ) * ((t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
          ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ‖ ^ 2) := by
      dsimp [M₁]; rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hexp) (sq_nonneg _)
    have heqL : (1 / 4 : ℝ) * P ^ 2 * M₁ ξ - (1 / 2 : ℝ) * M₂ ξ =
        (1 / 2 : ℝ) * M₁ ξ * ((1 / 2 : ℝ) * P ^ 2 -
          ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ - (P : ℂ)‖ ^ 2) := by
      dsimp [M₁, M₂]; ring
    linarith
  have hiL1 := hM₁_int.const_mul ((1 / 4 : ℝ) * P ^ 2)
  have hiL2 := hM₂_int.const_mul (1 / 2 : ℝ)
  have h_int2 := integral_mono (hiL1.sub hiL2)
    ((integrable_sinc_sq_mul_norm_sq hu₁_L1 t).const_mul (1 / 2 : ℝ)) hpt2
  dsimp only [Pi.sub_apply] at h_int2
  rw [integral_sub hiL1 hiL2, integral_const_mul, integral_const_mul,
    integral_const_mul] at h_int2
  have hm1 : (ω₄ * Real.exp (-1) / 32) * P ^ 2 * Real.log t ≤ (1 / 4 : ℝ) * P ^ 2 * ∫ ξ, M₁ ξ :=
    (show (ω₄ * Real.exp (-1) / 32) * P ^ 2 * Real.log t =
      (1 / 4 : ℝ) * P ^ 2 * (ω₄ * (Real.exp (-1) / 8) * Real.log t) by
      dsimp [ω₄]; ring).trans_le (mul_le_mul_of_nonneg_left
      (integral_exp_neg_norm_sq_mul_sinc_sq_finFour_ge hte) (by positivity))
  have hm2 : (1 / 2 : ℝ) * ∫ ξ, M₂ ξ ≤ (1 / 2 : ℝ) * W₁ ^ 2 * E₄ := by
    linarith [mul_le_mul_of_nonneg_left hM₂_bound (by positivity : (0 : ℝ) ≤ 1 / 2)]
  dsimp only [ω₄, P, W₁, E₄] at hm1 hm2 hcos_le h_int1 h_int2
  linarith

private lemma l2_norm_le_of_angFourierL2_sq_le {n : ℕ} {C factor sqrtFactor : ℝ}
    (hC : 0 ≤ C) (hsf : 0 ≤ sqrtFactor) (hsqrt : sqrtFactor ^ 2 = factor)
    (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
    (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)))
    (v : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)))
    (hv : ‖angFourierL2 (toComplexLp v)‖ ^ 2 ≤
      C * (‖Wkp.value 2 u₀‖ ^ 2 +
        (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 +
        ‖u₁‖ ^ 2 + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2) * factor) :
    ‖v‖ ≤ Real.sqrt (C / (2 * π) ^ n) * ikehataInitNorm u₀ u₁ * sqrtFactor := by
  have hpi : 0 < (2 * π) ^ n := by positivity
  have hsum : ‖Wkp.value 2 u₀‖ ^ 2 +
      (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 +
      ‖u₁‖ ^ 2 + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 ≤
      (ikehataInitNorm u₀ u₁) ^ 2 := by
    rw [ikehataInitNorm_def]
    have h1 : 0 ≤ ‖Wkp.value 2 u₀‖ := norm_nonneg _
    have h2 : 0 ≤ ∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have h3 : 0 ≤ ‖u₁‖ := norm_nonneg _
    have h4 : 0 ≤ ∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4,
      mul_nonneg h2 h3, mul_nonneg h2 h4, mul_nonneg h3 h4]
  have hv_sq : ‖v‖ ^ 2 ≤ (C / (2 * π) ^ n) * (ikehataInitNorm u₀ u₁) ^ 2 * factor := by
    rw [norm_sq_angFourierL2_toComplexLp] at hv
    have h2 : ‖v‖ ^ 2 ≤ (C / (2 * π) ^ n) * (‖Wkp.value 2 u₀‖ ^ 2 +
        (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 +
        ‖u₁‖ ^ 2 + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2) * factor := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hpi]; exact hv
    have hfac : 0 ≤ factor := hsqrt ▸ sq_nonneg sqrtFactor
    exact h2.trans (by gcongr)
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (C / (2 * π) ^ n) * ikehataInitNorm u₀ u₁ * sqrtFactor) ^ 2 :=
    hv_sq.trans_eq (by conv_rhs => rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsqrt])
  have h_init := ikehataInitNorm_nonneg u₀ u₁
  exact le_of_sq_le_sq hsq (by positivity)

private lemma l2_norm_ge_of_angFourierL2_sq_ge {n : ℕ} {C P factor sqrtFactor : ℝ}
    (hC : 0 ≤ C) (hsqrt : sqrtFactor ^ 2 = factor)
    (v : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)))
    (hv : C * P ^ 2 * factor ≤ ‖angFourierL2 (toComplexLp v)‖ ^ 2) :
    Real.sqrt (C / (2 * π) ^ n) * |P| * sqrtFactor ≤ ‖v‖ := by
  have hpi : 0 < (2 * π) ^ n := by positivity
  have h1 : (C / (2 * π) ^ n) * P ^ 2 * factor ≤ ‖v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' hpi,
      ← norm_sq_angFourierL2_toComplexLp v]; exact hv
  have hsq : (Real.sqrt (C / (2 * π) ^ n) * |P| * sqrtFactor) ^ 2 ≤ ‖v‖ ^ 2 :=
    le_of_eq_of_le (by conv_lhs =>
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, hsqrt]) h1
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end Helpers

/-! ### Section 3: Low-Frequency $L^2$-Lower Bounds -/

/-- **Low-frequency $L^2$-lower bound for $n \ge 1$**: there exists $C > 0$ depending only on $n$
such that for every energy solution $u$ of the biharmonic plate equation on $\mathbb{R}^n$ with
$u_0 \in L^1(\mathbb{R}^n)$ and $u_1 \in L^{1,1}(\mathbb{R}^n)$, there exists $t_0 \ge 1$
with $\|\mathcal{F}_{\mathrm{ang}}(u(t))\|_{L^2}^2 \ge C \bigl(\int u_1\bigr)^2 t^{2 - n/2}$
for all $t \ge t_0$. -/
theorem lemma_three_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0,
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) →
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
        ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀,
          C * (∫ x, (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x) ^ 2 * t ^ (2 - (n : ℝ) / 2) ≤
            ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 := by
  let ω : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ
  have hω : 0 < ω := toSphere_real_univ_pos hn
  let c₀ : ℝ := ω * (1 / 2 : ℝ) ^ n / (16 * n)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀ / 2, by positivity, fun u u₀ u₁ hu hu₀_L1 hu₁_L11 ↦ ?_⟩
  let P : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x
  rcases eq_or_ne P 0 with hP0 | hP0
  · refine ⟨1, le_rfl, fun t _ ↦ ?_⟩
    rw [show (∫ x, (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x) = P from rfl, hP0,
      zero_pow two_ne_zero, mul_zero, zero_mul]
    exact sq_nonneg _
  · let W₁ : ℝ := weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) volume
    let L₀ : ℝ :=
      ∫ x : EuclideanSpace ℝ (Fin n), |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|
    let K₁ : ℝ := ω * (1 / 2 : ℝ) ^ (n + 2) / (2 * ((n : ℝ) + 2)) * W₁ ^ 2
    let K₀ : ℝ := ω * (1 / 2 : ℝ) ^ n / n * L₀ ^ 2
    have hK₁ : 0 ≤ K₁ := by positivity
    have hK₀ : 0 ≤ K₀ := by positivity
    refine ⟨max 1 (2 * (K₁ + K₀) / (c₀ * P ^ 2)), le_max_left _ _, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hstep := lowFreq_ball_lower_step hn hu hu₀_L1 hu₁_L11 ht1
    have ht_inv : (K₁ + K₀) * t⁻¹ ≤ (c₀ / 2) * P ^ 2 := by
      have hle_t : 2 * (K₁ + K₀) / (c₀ * P ^ 2) ≤ t := (le_max_right _ _).trans ht
      rw [div_le_iff₀ (mul_pos hc₀ (sq_pos_of_ne_zero hP0))] at hle_t
      rw [mul_inv_le_iff₀ ht_pos]; nlinarith
    have ht_pow1 : t ^ (1 - (n : ℝ) / 2) = t⁻¹ * t ^ (2 - (n : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
    have ht_pow0 : t ^ (-(n : ℝ) / 2) ≤ t⁻¹ * t ^ (2 - (n : ℝ) / 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have herr_sum : K₁ * t ^ (1 - (n : ℝ) / 2) + K₀ * t ^ (-(n : ℝ) / 2) ≤
        (c₀ / 2) * P ^ 2 * t ^ (2 - (n : ℝ) / 2) :=
      calc _ ≤ K₁ * (t⁻¹ * t ^ (2 - (n : ℝ) / 2)) + K₀ * (t⁻¹ * t ^ (2 - (n : ℝ) / 2)) := by
              rw [ht_pow1]; gcongr
        _ = ((K₁ + K₀) * t⁻¹) * t ^ (2 - (n : ℝ) / 2) := by ring
        _ ≤ ((c₀ / 2) * P ^ 2) * t ^ (2 - (n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right ht_inv (Real.rpow_pos_of_pos ht_pos _).le
    linarith

/-- **Low-frequency $L^2$-lower bound for $n = 4$**: there exists $C > 0$ such that for every
energy solution $u$ of the biharmonic plate equation on $\mathbb{R}^4$ with
$u_0 \in L^1(\mathbb{R}^4)$ and $u_1 \in L^{1,1}(\mathbb{R}^4)$, there exists $t_0 \ge e$
with $\|\mathcal{F}_{\mathrm{ang}}(u(t))\|_{L^2}^2 \ge C \bigl(\int u_1\bigr)^2 \log t$
for all $t \ge t_0$. -/
theorem lemma_three_two :
    ∃ C > 0,
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        ∃ t₀ : ℝ, Real.exp 1 ≤ t₀ ∧ ∀ t ≥ t₀,
          C * (∫ x, (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x) ^ 2 * Real.log t ≤
            ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 := by
  let ω₄ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ
  have hω₄ : 0 < ω₄ := toSphere_real_univ_pos (by norm_num)
  let c₄ : ℝ := ω₄ * Real.exp (-1) / 32
  have hc₄ : 0 < c₄ := by positivity
  refine ⟨c₄ / 2, by positivity, fun u u₀ u₁ hu hu₀_L1 hu₁_L11 ↦ ?_⟩
  let P : ℝ := ∫ x : EuclideanSpace ℝ (Fin 4), (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x
  rcases eq_or_ne P 0 with hP0 | hP0
  · refine ⟨Real.exp 1, le_rfl, fun t _ ↦ ?_⟩
    rw [show (∫ x, (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x) = P from rfl, hP0,
      zero_pow two_ne_zero, mul_zero, zero_mul]
    exact sq_nonneg _
  · let W₁ : ℝ := weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) volume
    let E₄ : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin 4), Real.exp (-‖ξ‖ ^ 2) / ‖ξ‖ ^ 2
    let K : ℝ := (1 / 2 : ℝ) * W₁ ^ 2 * E₄ + (2 * π) ^ 4 * ‖Wkp.value 2 u₀‖ ^ 2
    refine ⟨max (Real.exp 1) (Real.exp (2 * K / (c₄ * P ^ 2))), le_max_left _ _, fun t ht ↦ ?_⟩
    have hte : Real.exp 1 ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) hte
    have hstep := finFour_weighted_lower_step hu hu₁_L11 hte
    change c₄ * P ^ 2 * Real.log t - K ≤ _ at hstep
    have hlog_ge : 2 * K / (c₄ * P ^ 2) ≤ Real.log t :=
      (Real.le_log_iff_exp_le ht_pos).mpr ((le_max_right _ _).trans ht)
    rw [div_le_iff₀ (mul_pos hc₄ (sq_pos_of_ne_zero hP0))] at hlog_ge
    linarith

/-! ### Section 4: Frequency-Localized $L^2$-Upper Bounds -/

/-- **Frequency-localized $L^2$-upper bound for $n = 1, 2, 3$**: there exist $C > 0$ and
$t_0 \ge 1$ depending only on $n$ such that for every energy solution $u$ of the biharmonic plate
equation on $\mathbb{R}^n$ ($n \in \{1, 2, 3\}$) with $u_0 \in L^1(\mathbb{R}^n)$ and
$u_1 \in L^1(\mathbb{R}^n)$,
$\|\mathcal{F}_{\mathrm{ang}}(u(t))\|_{L^2}^2 \le C (\|u_0\|_{L^2}^2 + \|u_0\|_{L^1}^2 +
\|u_1\|_{L^2}^2 + \|u_1\|_{L^1}^2) t^{2 - n/2}$ for all $t \ge t_0$. -/
theorem lemma_four_one {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    ∃ C > 0, ∃ t₀ : ℝ, 1 ≤ t₀ ∧
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) →
        Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
        ∀ t ≥ t₀,
          ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 ≤
            C * (‖Wkp.value 2 u₀‖ ^ 2 +
              (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2 +
              ‖u₁‖ ^ 2 + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ^ 2) *
              t ^ (2 - (n : ℝ) / 2) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl <;> omega
  have hn4 : (n : ℝ) < 4 := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hn_exp : (1 / 2 : ℝ) ≤ 2 - (n : ℝ) / 2 := by rcases hn with rfl | rfl | rfl <;> norm_num
  let ω : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ
  have hω : 0 < ω := toSphere_real_univ_pos hn1
  let δ₀ : ℝ := 1 / 2
  let c_low : ℝ := ω * δ₀ ^ n / n
  let c_mid : ℝ := ω * δ₀ ^ ((n : ℝ) - 4) / (4 - n)
  let c_high : ℝ := δ₀ ^ (-4 : ℝ) * (2 * π) ^ n
  refine ⟨2 * max ((2 * π) ^ n) (max (c_low + c_mid) c_high), lt_of_lt_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)), 1, le_rfl,
    fun u u₀ u₁ hu hu₀_L1 hu₁_L1 t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let r₁ : ℝ := δ₀ * t ^ (-(1 / 2 : ℝ))
  let r₂ : ℝ := δ₀ * t ^ (-(1 / 8 : ℝ))
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hr₁₂ : r₁ ≤ r₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) (by positivity)
  let F₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
      ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ^ 2
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)) := ![closedBall 0 r₁,
    {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, {ξ | r₂ ≤ ‖ξ‖}]
  have hF₁_cover := integral_le_cover_fin (integrable_sinc_sq_mul_norm_sq hu₁_L1 t)
    (fun ξ ↦ by dsimp [F₁]; positivity) A (fun i ↦ by
      fin_cases i
      · exact measurableSet_closedBall
      · exact (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      · exact measurableSet_le measurable_const continuous_norm.measurable) fun ξ ↦ by
      rcases le_or_gt ‖ξ‖ r₁ with h1 | h1
      · exact ⟨0, mem_closedBall_zero_iff.mpr h1⟩
      · rcases le_or_gt ‖ξ‖ r₂ with h2 | h2
        · exact ⟨1, ⟨h1.le, h2⟩⟩
        · exact ⟨2, h2.le⟩
  rw [Fin.sum_univ_three] at hF₁_cover
  let L₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), |(u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x|
  have h_ball : ∫ ξ in A 0, F₁ ξ ≤ c_low * L₁ ^ 2 * t ^ (2 - (n : ℝ) / 2) := by
    refine (setIntegral_sinc_sq_ball_le hn1 hu₁_L1 hr₁).trans_eq ?_
    rw [show r₁ ^ n = δ₀ ^ n * t ^ (-(n : ℝ) / 2) by
        rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]; congr 2; ring,
      show ω * (δ₀ ^ n * t ^ (-(n : ℝ) / 2)) / n * t ^ 2 * L₁ ^ 2 =
        c_low * L₁ ^ 2 * (t ^ (-(n : ℝ) / 2) * t ^ 2) by dsimp [c_low, ω]; ring,
      show t ^ (-(n : ℝ) / 2) * t ^ 2 = t ^ (2 - (n : ℝ) / 2) by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; ring]
  have h_mid : ∫ ξ in A 1, F₁ ξ ≤ c_mid * L₁ ^ 2 * t ^ (2 - (n : ℝ) / 2) := by
    have h1 := setIntegral_sinc_sq_annulus_le hu₁_L1 (t := t) (r₂ := r₂) hr₁
    rw [integral_annulus_norm_rpow hn1 hr₁ hr₁₂ (α := -4) (by linarith)] at h1
    have hdiff : (r₂ ^ ((n : ℝ) + -4) - r₁ ^ ((n : ℝ) + -4)) / ((n : ℝ) + -4) ≤
        r₁ ^ ((n : ℝ) + -4) / (4 - n) := by
      rw [show (r₂ ^ ((n : ℝ) + -4) - r₁ ^ ((n : ℝ) + -4)) / ((n : ℝ) + -4) =
          r₁ ^ ((n : ℝ) + -4) / (4 - n) - r₂ ^ ((n : ℝ) + -4) / (4 - n) by
        have hnz : (n : ℝ) + -4 ≠ 0 := by linarith
        have hnz2 : (4 : ℝ) - n ≠ 0 := by linarith
        field_simp [hnz, hnz2]; ring]
      exact sub_le_self _ (div_nonneg (Real.rpow_nonneg hr₂.le _) (by linarith))
    have hω_le : ω * (r₂ ^ ((n : ℝ) + -4) - r₁ ^ ((n : ℝ) + -4)) / ((n : ℝ) + -4) ≤
        c_mid * t ^ (2 - (n : ℝ) / 2) := by
      rw [mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left hdiff (by dsimp [ω]; exact hω.le)).trans_eq ?_
      rw [show r₁ ^ ((n : ℝ) + -4) = δ₀ ^ ((n : ℝ) - 4) * t ^ (2 - (n : ℝ) / 2) by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
          ← Real.rpow_mul ht_pos.le, show (n : ℝ) + -4 = (n : ℝ) - 4 by ring,
          show -(1 / 2 : ℝ) * ((n : ℝ) - 4) = 2 - (n : ℝ) / 2 by ring]]
      dsimp [c_mid]; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hω_le (sq_nonneg _)).trans_eq (by ring))
  have h_tail : ∫ ξ in A 2, F₁ ξ ≤ c_high * ‖u₁‖ ^ 2 * t ^ (2 - (n : ℝ) / 2) := by
    have h1 := setIntegral_sinc_sq_tail_le hu₁_L1 (t := t) hr₂
    rw [show r₂ ^ (-4 : ℝ) = δ₀ ^ (-4 : ℝ) * t ^ (1 / 2 : ℝ) by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, show -(1 / 8 : ℝ) * (-4 : ℝ) = 1 / 2 by norm_num]] at h1
    exact h1.trans ((by dsimp [c_high]; ring :
        δ₀ ^ (-4 : ℝ) * t ^ (1 / 2 : ℝ) * ((2 * π) ^ n * ‖u₁‖ ^ 2) =
          c_high * ‖u₁‖ ^ 2 * t ^ (1 / 2 : ℝ)).le.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hn_exp) (by positivity)))
  exact plateSolution_fourier_upper_max hu hu₁_L1 (Real.one_le_rpow ht (by linarith))
    (by dsimp [L₁]; linarith)

/-- **Frequency-localized $L^2$-upper bound for $n = 4$**: there exist $C > 0$ and $t_0 \ge e^e$
such that for every energy solution $u$ of the biharmonic plate equation on $\mathbb{R}^4$ with
$u_0 \in L^1(\mathbb{R}^4)$ and $u_1 \in L^1(\mathbb{R}^4)$,
$\|\mathcal{F}_{\mathrm{ang}}(u(t))\|_{L^2}^2 \le C (\|u_0\|_{L^2}^2 + \|u_0\|_{L^1}^2 +
\|u_1\|_{L^2}^2 + \|u_1\|_{L^1}^2) \log t$ for all $t \ge t_0$. -/
theorem lemma_four_two :
    ∃ C > 0, ∃ t₀ : ℝ, Real.exp (Real.exp 1) ≤ t₀ ∧
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        Integrable (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        ∀ t ≥ t₀,
          ‖angFourierL2 (toComplexLp (Wkp.value 2 (u t)))‖ ^ 2 ≤
            C * (‖Wkp.value 2 u₀‖ ^ 2 +
              (∫ x, |(Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) x|) ^ 2 +
              ‖u₁‖ ^ 2 + (∫ x, |(u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x|) ^ 2) *
              Real.log t := by
  let ω₄ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real Set.univ
  have hω₄ : 0 < ω₄ := toSphere_real_univ_pos (by norm_num)
  let δ₀ : ℝ := 1 / 2
  let c_low : ℝ := ω₄ * δ₀ ^ 4 / 4
  let c_mid : ℝ := ω₄ / 2
  let c_high : ℝ := δ₀ ^ (-4 : ℝ) * (2 * π) ^ 4
  refine ⟨2 * max ((2 * π) ^ 4) (max (c_low + c_mid) c_high), lt_of_lt_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)),
    Real.exp (Real.exp 1), le_rfl, fun u u₀ u₁ hu hu₀_L1 hu₁_L1 t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have h_log_ge_one : 1 ≤ Real.log t :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans ((Real.le_log_iff_exp_le ht_pos).mpr ht)
  have h_log_pos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one h_log_ge_one
  have h_loglog_nn : 0 ≤ Real.log (Real.log t) := Real.log_nonneg h_log_ge_one
  have h_log_le_t : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
  let r₁ : ℝ := δ₀ * t ^ (-(1 / 2 : ℝ))
  let r₂ : ℝ := δ₀ * t ^ (-(1 / 4 : ℝ))
  let r₃ : ℝ := δ₀ * (Real.log t) ^ (-(1 / 4 : ℝ))
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  have hr₃ : 0 < r₃ := by positivity
  have hr₁₂ : r₁ ≤ r₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (h_log_ge_one.trans h_log_le_t) (by norm_num)) (by positivity)
  have hr₂₃ : r₂ ≤ r₃ := mul_le_mul_of_nonneg_left (by
    rw [Real.rpow_neg ht_pos.le, Real.rpow_neg h_log_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos h_log_pos _)
      (Real.rpow_le_rpow h_log_pos.le h_log_le_t (by norm_num))) (by positivity)
  let F₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun ξ ↦
    (t * Real.sinc (t * ‖ξ‖ ^ 2)) ^ 2 *
      ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x : ℂ)) ξ‖ ^ 2
  let A : Fin 4 → Set (EuclideanSpace ℝ (Fin 4)) := ![closedBall 0 r₁,
    {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, {ξ | r₂ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₃}, {ξ | r₃ ≤ ‖ξ‖}]
  have hF₁_cover := integral_le_cover_fin (integrable_sinc_sq_mul_norm_sq hu₁_L1 t)
    (fun ξ ↦ by dsimp [F₁]; positivity) A (fun i ↦ by
      fin_cases i
      · exact measurableSet_closedBall
      · exact (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      · exact (measurableSet_le measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      · exact measurableSet_le measurable_const continuous_norm.measurable) fun ξ ↦ by
      rcases le_or_gt ‖ξ‖ r₁ with h1 | h1
      · exact ⟨0, mem_closedBall_zero_iff.mpr h1⟩
      · rcases le_or_gt ‖ξ‖ r₂ with h2 | h2
        · exact ⟨1, ⟨h1.le, h2⟩⟩
        · rcases le_or_gt ‖ξ‖ r₃ with h3 | h3
          · exact ⟨2, ⟨h2.le, h3⟩⟩
          · exact ⟨3, h3.le⟩
  rw [Fin.sum_univ_four] at hF₁_cover
  let L₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 4), |(u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x|
  have h_ball : ∫ ξ in A 0, F₁ ξ ≤ c_low * L₁ ^ 2 * Real.log t := by
    have hb := setIntegral_sinc_sq_ball_le (n := 4) (by norm_num) hu₁_L1 hr₁ (t := t)
    have hr1_pow : r₁ ^ 4 * t ^ 2 = δ₀ ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le,
        show -(1 / 2 : ℝ) * (4 : ℕ) = -2 by norm_num, mul_assoc, ← Real.rpow_natCast t 2,
        ← Real.rpow_add ht_pos, show (-2 : ℝ) + ((2 : ℕ) : ℝ) = 0 by norm_num,
        Real.rpow_zero, mul_one]
    change ∫ ξ in A 0, F₁ ξ ≤ _; dsimp only [A, Matrix.cons_val_zero]
    rw [show (ω₄ * r₁ ^ 4 / ↑(4 : ℕ)) * t ^ 2 * L₁ ^ 2 = c_low * L₁ ^ 2 by
      calc _ = (ω₄ * (r₁ ^ 4 * t ^ 2) / 4) * L₁ ^ 2 := by push_cast; ring
        _ = c_low * L₁ ^ 2 := by rw [hr1_pow]] at hb
    exact hb.trans (le_mul_of_one_le_right (by positivity) h_log_ge_one)
  have h_mid1 : ∫ ξ in A 1, F₁ ξ ≤ (ω₄ / 4) * L₁ ^ 2 * Real.log t := by
    have h1 := setIntegral_sinc_sq_annulus_le hu₁_L1 (t := t) (r₂ := r₂) hr₁
    rw [integral_annulus_norm_rpow_of_add_eq_zero (n := 4) (by norm_num)
      hr₁ hr₁₂ (α := -4) (by norm_num), show r₂ / r₁ = t ^ (1 / 4 : ℝ) by
        dsimp [r₁, r₂]; rw [mul_div_mul_left _ _ (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos,
          show -(1 / 4 : ℝ) + -(-(1 / 2 : ℝ)) = 1 / 4 by norm_num],
      Real.log_rpow ht_pos] at h1
    change ∫ ξ in A 1, F₁ ξ ≤ _; dsimp only [A, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact h1.trans_eq (by dsimp [ω₄, L₁]; ring)
  have h_mid2 : ∫ ξ in A 2, F₁ ξ ≤ (ω₄ / 4) * L₁ ^ 2 * Real.log t := by
    have h1 := setIntegral_sinc_sq_annulus_le hu₁_L1 (t := t) (r₂ := r₃) hr₂
    rw [integral_annulus_norm_rpow_of_add_eq_zero (n := 4) (by norm_num)
      hr₂ hr₂₃ (α := -4) (by norm_num), show r₃ / r₂ = (t / Real.log t) ^ (1 / 4 : ℝ) by
        dsimp [r₂, r₃]; rw [mul_div_mul_left _ _ (by positivity), Real.rpow_neg h_log_pos.le,
          Real.rpow_neg ht_pos.le, inv_div_inv, Real.div_rpow ht_pos.le h_log_pos.le],
      Real.log_rpow (div_pos ht_pos h_log_pos), Real.log_div ht_pos.ne' h_log_pos.ne'] at h1
    change ∫ ξ in A 2, F₁ ξ ≤ _
    dsimp only [A, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hmul : (1 / 4 : ℝ) * (Real.log t - Real.log (Real.log t)) ≤ (1 / 4 : ℝ) * Real.log t := by
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hω₄.le)
      (sq_nonneg _)).trans_eq (by ring))
  have h_tail : ∫ ξ in A 3, F₁ ξ ≤ c_high * ‖u₁‖ ^ 2 * Real.log t := by
    have h1 := setIntegral_sinc_sq_tail_le hu₁_L1 (t := t) hr₃
    rw [show r₃ ^ (-4 : ℝ) = δ₀ ^ (-4 : ℝ) * Real.log t by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h_log_pos.le _),
        ← Real.rpow_mul h_log_pos.le, show -(1 / 4 : ℝ) * (-4 : ℝ) = 1 by norm_num,
        Real.rpow_one]] at h1
    change ∫ ξ in A 3, F₁ ξ ≤ _
    dsimp only [A, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact h1.trans_eq (by dsimp [c_high]; ring)
  have hmid_sum : ω₄ / 4 * L₁ ^ 2 * Real.log t + ω₄ / 4 * L₁ ^ 2 * Real.log t =
      c_mid * L₁ ^ 2 * Real.log t := by dsimp [c_mid]; ring
  exact plateSolution_fourier_upper_max hu hu₁_L1 h_log_ge_one (by dsimp [L₁]; linarith)

/-! ### Section 1: Main Low-Dimensional $L^2$-Blowup Theorems -/

/-- **Upper $L^2$-growth estimate in dimensions $n = 1, 2, 3$**: there exist $C_1 > 0$ and
$t_0 \ge 1$ depending only on $n$ such that for every energy solution $u$ of the biharmonic plate
equation on $\mathbb{R}^n$ with $u_0 \in L^1(\mathbb{R}^n)$ and $u_1 \in L^1(\mathbb{R}^n)$,
$\|u(t)\|_{L^2} \le C_1 I_{0,n}(u_0, u_1) t^{1 - n/4}$ for all $t \ge t_0$. -/
theorem theorem_one_one_upper {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    ∃ C₁ > 0, ∃ t₀ : ℝ, 1 ≤ t₀ ∧
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) →
        Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
        ∀ t ≥ t₀,
          ‖Wkp.value 2 (u t)‖ ≤ C₁ * ikehataInitNorm u₀ u₁ * t ^ (1 - (n : ℝ) / 4) := by
  obtain ⟨C, hC, t₀, ht₀, hlem⟩ := lemma_four_one hn
  refine ⟨Real.sqrt (C / (2 * π) ^ n), Real.sqrt_pos.mpr (by positivity), t₀, ht₀,
    fun u u₀ u₁ hu hu₀ hu₁ t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ht₀.trans ht)
  refine l2_norm_le_of_angFourierL2_sq_le hC.le (Real.rpow_nonneg ht_pos.le _) ?_ u₀ u₁ _
    (hlem u u₀ u₁ hu hu₀ hu₁ t ht)
  rw [← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]; congr 1; ring

/-- **Lower $L^2$-blowup estimate in dimensions $n = 1, 2, 3$**: there exists $C_2 > 0$ depending
only on $n$ such that for every energy solution $u$ of the biharmonic plate equation on
$\mathbb{R}^n$ with $u_0 \in L^1(\mathbb{R}^n)$ and $u_1 \in L^{1,1}(\mathbb{R}^n)$, there
exists $t_0 \ge 1$ with $C_2 \bigl|\int u_1\bigr| t^{1 - n/4} \le \|u(t)\|_{L^2}$ for all
$t \ge t_0$. -/
theorem theorem_one_one_lower {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    ∃ C₂ > 0,
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) →
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
        ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀,
          C₂ * |∫ x, (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x| * t ^ (1 - (n : ℝ) / 4) ≤
            ‖Wkp.value 2 (u t)‖ := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl | rfl <;> omega
  obtain ⟨C, hC, hlem⟩ := lemma_three_one hn1
  refine ⟨Real.sqrt (C / (2 * π) ^ n), Real.sqrt_pos.mpr (by positivity),
    fun u u₀ u₁ hu hu₀ hu₁ ↦ ?_⟩
  obtain ⟨t₀, ht₀, hbound⟩ := hlem u u₀ u₁ hu hu₀ hu₁
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (ht₀.trans ht)
  refine l2_norm_ge_of_angFourierL2_sq_ge hC.le ?_ _ (hbound t ht)
  rw [← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]; congr 1; ring

/-- **Sharp low-dimensional $L^2$-growth and blowup in dimensions $n = 1, 2, 3$**: combines the
upper $L^1 \times L^1$ bound $C_1 I_{0,n}(u_0, u_1) t^{1 - n/4}$ and the lower $L^1 \times L^{1,1}$
bound $C_2 \bigl|\int u_1\bigr| t^{1 - n/4}$ for energy solutions of the whole-space plate
equation, with constants $C_1, C_2 > 0$ depending only on $n$. -/
theorem theorem_one_one {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        ((Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
            Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) →
          ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀,
            ‖Wkp.value 2 (u t)‖ ≤ C₁ * ikehataInitNorm u₀ u₁ * t ^ (1 - (n : ℝ) / 4)) ∧
        ((Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
            MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) →
          ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t ≥ t₀,
            C₂ * |∫ x, (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x| * t ^ (1 - (n : ℝ) / 4) ≤
              ‖Wkp.value 2 (u t)‖) := by
  obtain ⟨C₁, hC₁, t₀, ht₀, hup⟩ := theorem_one_one_upper hn
  obtain ⟨C₂, hC₂, hlo⟩ := theorem_one_one_lower hn
  refine ⟨C₁, hC₁, C₂, hC₂, fun u u₀ u₁ hu ↦ ⟨fun h1 ↦ ⟨t₀, ht₀, hup u u₀ u₁ hu h1.1 h1.2⟩,
    fun h2 ↦ hlo u u₀ u₁ hu h2.1 h2.2⟩⟩

/-- **Upper $L^2$-growth estimate in dimension $n = 4$**: there exist $C_1 > 0$ and $t_0 \ge e^e$
such that for every energy solution $u$ of the biharmonic plate equation on $\mathbb{R}^4$ with
$u_0 \in L^1(\mathbb{R}^4)$ and $u_1 \in L^1(\mathbb{R}^4)$,
$\|u(t)\|_{L^2} \le C_1 I_{0,4}(u_0, u_1) \sqrt{\log t}$ for all $t \ge t_0$. -/
theorem theorem_one_two_upper :
    ∃ C₁ > 0, ∃ t₀ : ℝ, Real.exp (Real.exp 1) ≤ t₀ ∧
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        Integrable (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        ∀ t ≥ t₀,
          ‖Wkp.value 2 (u t)‖ ≤ C₁ * ikehataInitNorm u₀ u₁ * Real.sqrt (Real.log t) := by
  obtain ⟨C, hC, t₀, ht₀, hlem⟩ := lemma_four_two
  refine ⟨Real.sqrt (C / (2 * π) ^ 4), Real.sqrt_pos.mpr (by positivity), t₀, ht₀,
    fun u u₀ u₁ hu hu₀ hu₁ t ht ↦ ?_⟩
  have h_log_nn : 0 ≤ Real.log t :=
    Real.log_nonneg ((Real.one_lt_exp_iff.mpr (Real.exp_pos 1).gt).le.trans (ht₀.trans ht))
  exact l2_norm_le_of_angFourierL2_sq_le hC.le (Real.sqrt_nonneg _) (Real.sq_sqrt h_log_nn)
    u₀ u₁ _ (hlem u u₀ u₁ hu hu₀ hu₁ t ht)

/-- **Lower $L^2$-blowup estimate in dimension $n = 4$**: there exists $C_2 > 0$ such that for
every energy solution $u$ of the biharmonic plate equation on $\mathbb{R}^4$ with
$u_0 \in L^1(\mathbb{R}^4)$ and $u_1 \in L^{1,1}(\mathbb{R}^4)$, there exists $t_0 \ge e$ with
$C_2 \bigl|\int u_1\bigr| \sqrt{\log t} \le \|u(t)\|_{L^2}$ for all $t \ge t_0$. -/
theorem theorem_one_two_lower :
    ∃ C₂ > 0,
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) →
        ∃ t₀ : ℝ, Real.exp 1 ≤ t₀ ∧ ∀ t ≥ t₀,
          C₂ * |∫ x, (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x| * Real.sqrt (Real.log t) ≤
            ‖Wkp.value 2 (u t)‖ := by
  obtain ⟨C, hC, hlem⟩ := lemma_three_two
  refine ⟨Real.sqrt (C / (2 * π) ^ 4), Real.sqrt_pos.mpr (by positivity),
    fun u u₀ u₁ hu hu₀ hu₁ ↦ ?_⟩
  obtain ⟨t₀, ht₀, hbound⟩ := hlem u u₀ u₁ hu hu₀ hu₁
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  have h_log_nn : 0 ≤ Real.log t :=
    Real.log_nonneg ((Real.one_lt_exp_iff.mpr zero_lt_one).le.trans (ht₀.trans ht))
  exact l2_norm_ge_of_angFourierL2_sq_ge hC.le (Real.sq_sqrt h_log_nn) _ (hbound t ht)

/-- **Sharp critical-dimension $L^2$-blowup in dimension $n = 4$**: combines the upper
$L^1 \times L^1$ bound $C_1 I_{0,4}(u_0, u_1) \sqrt{\log t}$ and the lower $L^1 \times L^{1,1}$
bound $C_2 \bigl|\int u_1\bigr| \sqrt{\log t}$ for energy solutions of the whole-space plate
equation on $\mathbb{R}^4$. -/
theorem theorem_one_two :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
        (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set _))),
        IsPlateEnergySolution u u₀ u₁ →
        ((Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) ∧
            Integrable (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ)) →
          ∃ t₀ : ℝ, Real.exp (Real.exp 1) ≤ t₀ ∧ ∀ t ≥ t₀,
            ‖Wkp.value 2 (u t)‖ ≤ C₁ * ikehataInitNorm u₀ u₁ * Real.sqrt (Real.log t)) ∧
        ((Integrable (Wkp.value 2 u₀ : EuclideanSpace ℝ (Fin 4) → ℝ) ∧
            MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ)) →
          ∃ t₀ : ℝ, Real.exp 1 ≤ t₀ ∧ ∀ t ≥ t₀,
            C₂ * |∫ x, (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x| * Real.sqrt (Real.log t) ≤
              ‖Wkp.value 2 (u t)‖) := by
  obtain ⟨C₁, hC₁, t₀, ht₀, hup⟩ := theorem_one_two_upper
  obtain ⟨C₂, hC₂, hlo⟩ := theorem_one_two_lower
  refine ⟨C₁, hC₁, C₂, hC₂, fun u u₀ u₁ hu ↦ ⟨fun h1 ↦ ⟨t₀, ht₀, hup u u₀ u₁ hu h1.1 h1.2⟩,
    fun h2 ↦ hlo u u₀ u₁ hu h2.1 h2.2⟩⟩

end Papers.arxiv_2112_07142
