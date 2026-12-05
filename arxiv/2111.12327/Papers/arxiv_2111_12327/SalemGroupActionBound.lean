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

public import Papers.arxiv_2111_12327.GroupActionBound

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mollified Salem Measures and Uniform Group-Action Bound

Formalization of Section 2.2 of Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, lines 246 and 333–363):

1. **Fourier transform of Borel measures and mollification (`MeasureTheory.fourierMeasure`,
   `MeasureTheory.norm_fourierMeasure_le`, `mollifiedMeasureDensity`,
   `norm_fourier_mollifiedMeasureDensity_le`)**: convolving a finite Borel measure $\mu$ on
   $\mathbb{R}^d$ with a nonnegative Schwartz mollifier $\psi_\varepsilon(x) = \varepsilon^{-d}
   \psi(x/\varepsilon)$ ($\int \psi = 1$) yields
   $\widehat{\mu * \psi_\varepsilon}(\xi) = \widehat{\mu}(\xi) \widehat{\psi}(\varepsilon\xi)$,
   so $|\widehat{\mu * \psi_\varepsilon}(\xi)| \le |\widehat{\mu}(\xi)| \le \mu(\mathbb{R}^d)$.
2. **Uniform group-action bound for Salem measures (`uniform_groupAction_bound_of_salemDecay`)**:
   when $\mu_1, \mu_2$ satisfy Salem Fourier decay $|\widehat{\mu_j}(\xi)| \le C_0 |\xi|^{-s/2}$
   for some $d/2 < s < d$, the Proposition 2.3 group-action integral of $\mu_1^\varepsilon$ and
   $\mu_2^\varepsilon$ over $[a, b] \times \mathbb{R}^d$ ($0 < a \le b$) is bounded uniformly in
   $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2111_12327.mollifiedMeasureDensity`: the smoothed density
  `ε ^ (-d : ℝ) * ∫ y, ψ (ε⁻¹ • (x - y)) ∂μ`.
- `Papers.arxiv_2111_12327.norm_fourier_mollifiedMeasureDensity_le`: uniform domination
  `‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ≤ ‖MeasureTheory.fourierMeasure μ ξ‖`.
- `Papers.arxiv_2111_12327.uniform_groupAction_bound_of_salemDecay`: uniform upper bound
  independent of `ε > 0` for the Section 2.2 group-action integral of mollified Salem measures.

## Source correspondence

- `main.tex` (Section 2.1, line 246, and Section 2.2, lines 334–362):
  `MeasureTheory.fourierMeasure`, `MeasureTheory.norm_fourierMeasure_le`,
  `mollifiedMeasureDensity`, `norm_fourier_mollifiedMeasureDensity_le`,
  `uniform_groupAction_bound_of_salemDecay`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap Pointwise

namespace Papers.arxiv_2111_12327

section MollificationDefinitions

variable {d : ℕ}

/-- The mollified density `(μ * ψ_ε)(x) = ε ^ (-d : ℝ) * ∫ y, ψ (ε⁻¹ • (x - y)) ∂μ` of a finite
Borel measure `μ` on `ℝ^d` against a Schwartz mollifier `ψ` at scale `ε > 0`. -/
@[expose] noncomputable def mollifiedMeasureDensity (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε ^ (-(d : ℝ)) * ∫ y : EuclideanSpace ℝ (Fin d), ψ (ε⁻¹ • (x - y)) ∂μ

lemma mollifiedMeasureDensity_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mollifiedMeasureDensity μ ψ ε x =
      ε ^ (-(d : ℝ)) * ∫ y : EuclideanSpace ℝ (Fin d), ψ (ε⁻¹ • (x - y)) ∂μ :=
  rfl

@[simp]
lemma mollifiedMeasureDensity_zero_measure (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mollifiedMeasureDensity (0 : Measure (EuclideanSpace ℝ (Fin d))) ψ ε x = 0 := by
  simp [mollifiedMeasureDensity_def]

@[simp]
lemma mollifiedMeasureDensity_zero_mollifier (μ : Measure (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mollifiedMeasureDensity μ (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) ε x = 0 := by
  simp [mollifiedMeasureDensity_def]

end MollificationDefinitions

section PrivateHelpers

variable {d : ℕ}

private lemma measurePreserving_smul_pos {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (ENNReal.ofReal (t⁻¹ ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  measurable := measurable_const_smul t
  map_eq := by
    ext s hs
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) ⁻¹' s = t⁻¹ • s := by
      ext x
      simp only [mem_preimage, mem_smul_set]
      constructor
      · intro hx
        refine ⟨t • x, hx, ?_⟩
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      · rintro ⟨y, hy, rfl⟩
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
        exact hy
    rw [Measure.map_apply (measurable_const_smul t) hs, hpre,
      Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht.le),
      finrank_euclideanSpace_fin, smul_apply, smul_eq_mul]

private lemma integral_comp_smul_sub_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x : EuclideanSpace ℝ (Fin d), g (t • x - z) =
      (t ^ d)⁻¹ • ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d), t • x - z = t • (x - t⁻¹ • z) := by
    intro x
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  simp_rw [hshift, integral_sub_right_eq_self (fun x ↦ g (t • x)) (t⁻¹ • z)]
  have hemp : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
  have hmp := measurePreserving_smul_pos (d := d) ht
  have h1 := hmp.integral_comp hemp g
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr ht.le) d),
    inv_pow] at h1
  exact h1

private lemma integrable_comp_smul_sub_pos {E : Type*} [NormedAddCommGroup E]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : Integrable g) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x - z)) := by
  have hshift : (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x - z)) =
      fun x ↦ g (t • (x - t⁻¹ • z)) := by
    ext x
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hshift]
  have hemp : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
  have hmp := measurePreserving_smul_pos (d := d) ht
  have hsmul : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x)) :=
    (hmp.integrable_comp_emb hemp).mpr (hg.smul_measure (by simp))
  exact hsmul.comp_sub_right (t⁻¹ • z)

private lemma integrable_mollifiedMeasureDensity
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollifiedMeasureDensity μ ψ ε) := by
  have hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.1 - p.2))) (volume.prod μ) := by
    rw [← Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
    · simp only [Function.comp_apply, Prod.swap_prod_mk]
      constructor
      · refine ae_of_all _ fun y ↦ ?_
        have hsub : (fun x : EuclideanSpace ℝ (Fin d) ↦ ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (x - y))) =
            fun x ↦ ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • x - ε⁻¹ • y) := by ext x; rw [smul_sub]
        rw [hsub]
        exact (integrable_comp_smul_sub_pos (inv_pos.mpr hε) (ε⁻¹ • y) ψ.integrable).const_mul _
      · have hconst : ∀ y : EuclideanSpace ℝ (Fin d),
            ∫ x : EuclideanSpace ℝ (Fin d), ‖ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (x - y))‖ =
              ∫ w : EuclideanSpace ℝ (Fin d), |ψ w| := by
          intro y
          have hsub : ∀ x : EuclideanSpace ℝ (Fin d), ε⁻¹ • (x - y) = ε⁻¹ • x - ε⁻¹ • y :=
            fun x ↦ smul_sub ε⁻¹ x y
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hε.le _), hsub]
          rw [integral_const_mul,
            integral_comp_smul_sub_pos (inv_pos.mpr hε) (ε⁻¹ • y) (fun w ↦ |ψ w|),
            smul_eq_mul, inv_pow, inv_inv, Real.rpow_neg hε.le, Real.rpow_natCast,
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hε.ne'), one_mul]
        rw [funext hconst]
        exact integrable_const _
    · exact (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε ^ (-(d : ℝ)) * ψ (ε⁻¹ • (p.2 - p.1)))).aestronglyMeasurable
  have hint_left := hprod.integral_prod_left
  simp_rw [integral_const_mul] at hint_left
  exact hint_left

private lemma memLp_two_mollifiedMeasureDensity
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    MemLp (mollifiedMeasureDensity μ ψ ε) 2 := by
  have hint := integrable_mollifiedMeasureDensity μ ψ hε
  set C : ℝ := ε ^ (-(d : ℝ)) * SchwartzMap.seminorm ℝ 0 0 ψ * μ.real univ
  have hC : 0 ≤ C := by positivity
  have hbdd : ∀ x, ‖mollifiedMeasureDensity μ ψ ε x‖ ≤ C := by
    intro x
    rw [mollifiedMeasureDensity_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hε.le _), ← Real.norm_eq_abs]
    calc
      ε ^ (-(d : ℝ)) * ‖∫ y, ψ (ε⁻¹ • (x - y)) ∂μ‖
          ≤ ε ^ (-(d : ℝ)) * ∫ y, ‖ψ (ε⁻¹ • (x - y))‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (Real.rpow_nonneg hε.le _)
      _ ≤ ε ^ (-(d : ℝ)) *
            ∫ _ : EuclideanSpace ℝ (Fin d), SchwartzMap.seminorm ℝ 0 0 ψ ∂μ :=
            mul_le_mul_of_nonneg_left
              (integral_mono_of_nonneg (ae_of_all _ fun y ↦ norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun y ↦ by
                  simpa using SchwartzMap.le_seminorm ℝ 0 0 ψ (ε⁻¹ • (x - y))))
              (Real.rpow_nonneg hε.le _)
      _ = C := by simp only [C, integral_const, Measure.real, smul_eq_mul]; ring
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine (hint.norm.const_mul C).mono' (hint.aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)

private lemma fourier_mollifiedMeasureDensity_eq
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ =
      MeasureTheory.fourierMeasure μ ξ * 𝓕 (fun x ↦ (ψ x : ℂ)) (ε • ξ) := by
  rw [Real.fourier_eq]
  have hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪p.1, ξ⟫) : ℂ) * (ψ (ε⁻¹ • (p.1 - p.2)) : ℂ))
      (volume.prod μ) := by
    rw [← Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding, integrable_prod_iff]
    · simp only [Function.comp_apply, Prod.swap_prod_mk]
      constructor
      · refine ae_of_all _ fun y ↦ ?_
        have hdom_y : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ε ^ (-(d : ℝ)) * |ψ (ε⁻¹ • x - ε⁻¹ • y)|) :=
          (integrable_comp_smul_sub_pos (inv_pos.mpr hε) (ε⁻¹ • y)
            ψ.integrable.abs).const_mul _
        have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
            ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) *
              (ψ (ε⁻¹ • (x - y)) : ℂ)) := by fun_prop
        refine hdom_y.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hε.le _), Circle.norm_coe, mul_one, smul_sub]
        exact le_rfl
      · have hconst : ∀ y : EuclideanSpace ℝ (Fin d),
            ∫ x : EuclideanSpace ℝ (Fin d),
              ‖((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) *
                (ψ (ε⁻¹ • (x - y)) : ℂ)‖ =
              ∫ w : EuclideanSpace ℝ (Fin d), |ψ w| := by
          intro y
          have hsub : ∀ x : EuclideanSpace ℝ (Fin d), ε⁻¹ • (x - y) = ε⁻¹ • x - ε⁻¹ • y :=
            fun x ↦ smul_sub ε⁻¹ x y
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hε.le _), Circle.norm_coe, mul_one, hsub]
          rw [integral_const_mul,
            integral_comp_smul_sub_pos (inv_pos.mpr hε) (ε⁻¹ • y) (fun w ↦ |ψ w|),
            smul_eq_mul, inv_pow, inv_inv, Real.rpow_neg hε.le, Real.rpow_natCast,
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hε.ne'), one_mul]
        rw [funext hconst]
        exact integrable_const _
    · exact (by fun_prop : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪p.2, ξ⟫) : ℂ) *
          (ψ (ε⁻¹ • (p.2 - p.1)) : ℂ))).aestronglyMeasurable
  have hterm : ∀ x : EuclideanSpace ℝ (Fin d),
      𝐞 (-⟪x, ξ⟫) • (mollifiedMeasureDensity μ ψ ε x : ℂ) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) *
            (ψ (ε⁻¹ • (x - y)) : ℂ) ∂μ := by
    intro x
    have hint_eq : ((∫ y : EuclideanSpace ℝ (Fin d), ψ (ε⁻¹ • (x - y)) ∂μ : ℝ) : ℂ) =
        ∫ y : EuclideanSpace ℝ (Fin d), (ψ (ε⁻¹ • (x - y)) : ℂ) ∂μ :=
      (integral_ofReal (f := fun y ↦ ψ (ε⁻¹ • (x - y)))).symm
    rw [mollifiedMeasureDensity_def, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul,
      hint_eq, ← integral_const_mul, ← integral_const_mul]
    congr 1 with y
    ring
  rw [funext hterm, integral_integral_swap hprod,
    MeasureTheory.fourierMeasure_def]
  simp_rw [expChar_eq_fourierChar]
  rw [← integral_mul_const]
  congr 1 with y
  have hphase : ∀ x : EuclideanSpace ℝ (Fin d),
      ((ε ^ (-(d : ℝ)) : ℝ) : ℂ) * (𝐞 (-⟪x, ξ⟫) : ℂ) * (ψ (ε⁻¹ • (x - y)) : ℂ) =
        (𝐞 (-⟪y, ξ⟫) : ℂ) *
          (((ε ^ (-(d : ℝ)) : ℝ) : ℂ) *
            ((𝐞 (-⟪ε⁻¹ • (x - y), ε • ξ⟫) : ℂ) * (ψ (ε⁻¹ • (x - y)) : ℂ))) := by
    intro x
    have hinner : -⟪x, ξ⟫ = -⟪y, ξ⟫ + -⟪ε⁻¹ • (x - y), ε • ξ⟫ := by
      rw [inner_smul_left, inner_smul_right, inner_sub_left, RCLike.conj_to_real,
        ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      ring
    rw [hinner, Real.fourierChar.map_add_eq_mul, Circle.coe_mul]
    ring
  rw [funext hphase]
  have hsub : ∀ x : EuclideanSpace ℝ (Fin d),
      (𝐞 (-⟪ε⁻¹ • (x - y), ε • ξ⟫) : ℂ) * (ψ (ε⁻¹ • (x - y)) : ℂ) =
        (𝐞 (-⟪ε⁻¹ • x - ε⁻¹ • y, ε • ξ⟫) : ℂ) * (ψ (ε⁻¹ • x - ε⁻¹ • y) : ℂ) := fun x ↦ by
    rw [smul_sub]
  rw [integral_const_mul, integral_const_mul, funext hsub,
    integral_comp_smul_sub_pos (inv_pos.mpr hε) (ε⁻¹ • y)
      (fun w ↦ (𝐞 (-⟪w, ε • ξ⟫) : ℂ) * (ψ w : ℂ)),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_inv, inv_pow, inv_inv,
    Real.rpow_neg hε.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
    inv_mul_cancel_left₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hε.ne')),
    Real.fourier_eq]
  simp [Circle.smul_def, smul_eq_mul]

end PrivateHelpers

section MainTheorems

variable {d : ℕ}

/-- **Mollifier Fourier domination (`arXiv:2111.12327`, line 342)**: for a finite Borel measure
`μ` on `ℝ^d`, a nonnegative Schwartz mollifier `ψ` with `∫ x, ψ x = 1`, and `ε > 0`,
`‖𝓕 (mollifiedMeasureDensity μ ψ ε) ξ‖ ≤ ‖MeasureTheory.fourierMeasure μ ξ‖`. -/
theorem norm_fourier_mollifiedMeasureDensity_le
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∫ x, ψ x = 1)
    {ε : ℝ} (hε : 0 < ε) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun x ↦ (mollifiedMeasureDensity μ ψ ε x : ℂ)) ξ‖ ≤
      ‖MeasureTheory.fourierMeasure μ ξ‖ := by
  rw [fourier_mollifiedMeasureDensity_eq μ ψ hε ξ, norm_mul]
  have hψ_bound : ‖𝓕 (fun x ↦ (ψ x : ℂ)) (ε • ξ)‖ ≤ 1 := by
    calc
      ‖𝓕 (fun x ↦ (ψ x : ℂ)) (ε • ξ)‖ ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖(ψ x : ℂ)‖ :=
        Real.norm_fourier_le_integral_norm _ _
      _ = ∫ x : EuclideanSpace ℝ (Fin d), ψ x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [Complex.norm_real, Real.norm_of_nonneg (hψ₀ x)])
      _ = 1 := hψ₁
  exact (mul_le_mul_of_nonneg_left hψ_bound (norm_nonneg _)).trans_eq (mul_one _)

/-- **Uniform group-action bound for Salem measures (Section 2.2 of `arXiv:2111.12327`,
lines 334–362)**: given `1 ≤ d`, `d / 2 < s < d`, and finite Borel measures `μ₁, μ₂` satisfying
`‖MeasureTheory.fourierMeasure μⱼ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2)` for `ξ ≠ 0`, there exists `M : ℝ`
independent of `ε > 0` bounding the Proposition 2.3 group-action integral of
`mollifiedMeasureDensity μ₁ ψ ε` and `mollifiedMeasureDensity μ₂ ψ ε`. -/
theorem uniform_groupAction_bound_of_salemDecay (hd : 1 ≤ d)
    {s : ℝ} (hs_low : (d : ℝ) / 2 < s) (hs_high : s < (d : ℝ))
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {C₀ : ℝ}
    (hμ₁ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure μ₁ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2))
    (hμ₂ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ‖MeasureTheory.fourierMeasure μ₂ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hψ₀ : ∀ x, 0 ≤ ψ x) (hψ₁ : ∫ x, ψ x = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hφ₀ : ∀ t z, 0 ≤ φ t z) (hφ₁ : ∀ t z, φ t z ≤ 1) :
    ∃ M : ℝ, ∀ {ε : ℝ}, 0 < ε →
      ∫ t in Icc a b, t⁻¹ * ∫ z, φ t z *
        (∫ x, mollifiedMeasureDensity μ₁ ψ ε x *
          mollifiedMeasureDensity μ₁ ψ ε (t • x - z)) *
        (∫ x, mollifiedMeasureDensity μ₂ ψ ε x *
          mollifiedMeasureDensity μ₂ ψ ε (t • x - z)) ≤ M := by
  have hs_pos : 0 < s := lt_trans (by positivity) hs_low
  set μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin d)) := ![μ₁, μ₂]
  have hμ_decay : ∀ (i : Fin 2) (ξ : EuclideanSpace ℝ (Fin d)),
      ξ ≠ 0 → ‖MeasureTheory.fourierMeasure (μ i) ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2) := by
    intro i; fin_cases i
    · exact hμ₁
    · exact hμ₂
  set S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ
  have hS : 0 ≤ S := measureReal_nonneg
  set C₁ : ℝ := C₀ ^ 2 * (b - a) * a ^ (-s - 1)
  have hC₁ : 0 ≤ C₁ := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  set M : ℝ := (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ _j : Fin 2,
    C₁ * S * ((μ i).real univ ^ 2 * ((d : ℝ) - s)⁻¹ + C₀ ^ 2 * (2 * s - (d : ℝ))⁻¹)
  refine ⟨M, fun {ε} hε ↦ ?_⟩
  set f₁ε := mollifiedMeasureDensity μ₁ ψ ε
  set f₂ε := mollifiedMeasureDensity μ₂ ψ ε
  have hf₁ε_nonneg : ∀ x, 0 ≤ f₁ε x := fun x ↦
    mul_nonneg (Real.rpow_nonneg hε.le _) (integral_nonneg fun y ↦ hψ₀ _)
  have hf₂ε_nonneg : ∀ x, 0 ≤ f₂ε x := fun x ↦
    mul_nonneg (Real.rpow_nonneg hε.le _) (integral_nonneg fun y ↦ hψ₀ _)
  have hprop := proposition_2_3_bound_of_memLp hd
    (integrable_mollifiedMeasureDensity μ₁ ψ hε) (memLp_two_mollifiedMeasureDensity μ₁ ψ hε)
    hf₁ε_nonneg
    (integrable_mollifiedMeasureDensity μ₂ ψ hε) (memLp_two_mollifiedMeasureDensity μ₂ ψ hε)
    hf₂ε_nonneg ha hab φ hφ₀ hφ₁
  refine hprop.trans ?_
  simp only [M]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (by positivity)
  have hterm_bound : ∀ (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      (∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖MeasureTheory.fourierMeasure ν₁ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2)) →
      (∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
        ‖MeasureTheory.fourierMeasure ν₂ ξ‖ ≤ C₀ * ‖ξ‖ ^ (-s / 2)) →
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
            (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
          ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
            ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
              (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
      C₁ * S * (ν₁.real univ ^ 2 * ((d : ℝ) - s)⁻¹ + C₀ ^ 2 * (2 * s - (d : ℝ))⁻¹) := by
    intro ν₁ ν₂ _ _ hν₁ hν₂
    have hinner_u : ∀ (r : ℝ) (hr : 0 < r) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
          ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
            (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume ≤ C₁ * r ^ (-s) := by
      intro r hr ω
      have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      have hω_ne : (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
        intro h0
        simp [h0] at hω_norm
      have hub : ∀ u ∈ Icc (r * a) (r * b),
          u⁻¹ * ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
            (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ≤
            C₀ ^ 2 * a ^ (-s - 1) * r ^ (-s - 1) := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hr ha) hu.1
        have huω_ne : u • (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := smul_ne_zero hu_pos.ne' hω_ne
        have huω_norm : ‖u • (ω : EuclideanSpace ℝ (Fin d))‖ = u := by
          rw [norm_smul, Real.norm_of_nonneg hu_pos.le, hω_norm, mul_one]
        have hfour_u : ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
            (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ≤ C₀ * u ^ (-s / 2) := by
          calc
            ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                (u • (ω : EuclideanSpace ℝ (Fin d)))‖
                ≤ ‖MeasureTheory.fourierMeasure ν₂ (u • (ω : EuclideanSpace ℝ (Fin d)))‖ :=
                  norm_fourier_mollifiedMeasureDensity_le ν₂ ψ hψ₀ hψ₁ hε _
            _ ≤ C₀ * ‖u • (ω : EuclideanSpace ℝ (Fin d))‖ ^ (-s / 2) := hν₂ _ huω_ne
            _ = C₀ * u ^ (-s / 2) := by rw [huω_norm]
        have hsq_u : ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
            (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ≤ C₀ ^ 2 * u ^ (-s) := by
          calc
            ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2
                ≤ (C₀ * u ^ (-s / 2)) ^ 2 := by gcongr
            _ = C₀ ^ 2 * (u ^ (-s / 2)) ^ 2 := by ring
            _ = C₀ ^ 2 * u ^ (-s) := by
                  congr 1
                  rw [sq, ← Real.rpow_add hu_pos]
                  congr 1
                  ring
        have hrpow_mono : u ^ (-s) ≤ (r * a) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hr ha) hu.1 (by linarith)
        have hinv_mono : u⁻¹ ≤ (r * a)⁻¹ := inv_anti₀ (mul_pos hr ha) hu.1
        calc
          u⁻¹ * ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
              (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2
              ≤ (r * a)⁻¹ * (C₀ ^ 2 * (r * a) ^ (-s)) :=
                mul_le_mul hinv_mono
                  (hsq_u.trans (mul_le_mul_of_nonneg_left hrpow_mono (sq_nonneg C₀)))
                  (sq_nonneg _) (inv_nonneg.mpr (mul_pos hr ha).le)
          _ = C₀ ^ 2 * (a⁻¹ * a ^ (-s)) * (r⁻¹ * r ^ (-s)) := by
                rw [mul_inv, Real.mul_rpow hr.le ha.le]
                ring
          _ = C₀ ^ 2 * a ^ (-s - 1) * r ^ (-s - 1) := by
                rw [← Real.rpow_neg_one a, ← Real.rpow_add ha, ← Real.rpow_neg_one r,
                  ← Real.rpow_add hr]
                ring_nf
      calc
        ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
            ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
              (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume
            ≤ ∫ _ : ℝ in Icc (r * a) (r * b), C₀ ^ 2 * a ^ (-s - 1) * r ^ (-s - 1) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp))
                measurableSet_Icc hub
              have hf_cont : Continuous
                  (𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))) :=
                VectorFourier.fourierIntegral_continuous
                  Real.continuous_fourierChar (innerSL ℝ).continuous₂
                  (integrable_mollifiedMeasureDensity ν₂ ψ hε).ofReal
              have hcont_u : ContinuousOn (fun u : ℝ ↦ u⁻¹ *
                  ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                    (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2) (Icc (r * a) (r * b)) :=
                ContinuousOn.mul
                  (ContinuousOn.inv₀ continuousOn_id fun u hu ↦
                    (lt_of_lt_of_le (mul_pos hr ha) hu.1).ne')
                  (by fun_prop)
              exact hcont_u.integrableOn_Icc
        _ = (volume.real (Icc (r * a) (r * b))) * (C₀ ^ 2 * a ^ (-s - 1) * r ^ (-s - 1)) := by
              simp [smul_eq_mul]
        _ = (r * b - r * a) * (C₀ ^ 2 * a ^ (-s - 1) * r ^ (-s - 1)) := by
              rw [Real.volume_real_Icc,
                max_eq_left (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hab hr.le))]
        _ = C₁ * (r * r ^ (-s - 1)) := by
              simp only [C₁]
              ring
        _ = C₁ * r ^ (-s) := by
              congr 1
              conv_lhs => arg 1; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr]
              ring_nf
    set g : ℝ → ℝ := fun r ↦ r ^ (d - 1) *
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
          (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
        ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
          ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
            (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    set h_dom : ℝ → ℝ := fun r ↦
      if r ≤ 1 then C₁ * S * ν₁.real univ ^ 2 * r ^ ((d : ℝ) - s - 1)
      else C₁ * S * C₀ ^ 2 * r ^ ((d : ℝ) - 2 * s - 1)
    have hg_le_hdom : ∀ r ∈ Ioi (0 : ℝ), g r ≤ h_dom r := by
      intro r (hr : 0 < r)
      have hr_pow : r ^ (d - 1) = r ^ ((d : ℝ) - 1) := by
        have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simp [Nat.cast_sub hd]
        rw [← Real.rpow_natCast, hd1]
      have hsph_le : ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
            (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
          ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
            ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
              (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
          S * ((if r ≤ 1 then ν₁.real univ ^ 2 else C₀ ^ 2 * r ^ (-s)) * (C₁ * r ^ (-s))) := by
        have hpt : ∀ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
              (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
            ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
              ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume ≤
            (if r ≤ 1 then ν₁.real univ ^ 2 else C₀ ^ 2 * r ^ (-s)) * (C₁ * r ^ (-s)) := by
          intro ω
          refine mul_le_mul ?_ (hinner_u r hr ω)
            (setIntegral_nonneg measurableSet_Icc fun u hu ↦ mul_nonneg (inv_nonneg.mpr
              (le_trans (mul_pos hr ha).le hu.1)) (sq_nonneg _))
            (by split_ifs <;> positivity)
          split_ifs with hr1
          · have hbnd : ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ≤ ν₁.real univ :=
              (norm_fourier_mollifiedMeasureDensity_le ν₁ ψ hψ₀ hψ₁ hε _).trans
                (MeasureTheory.norm_fourierMeasure_le ν₁ _)
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg measureReal_nonneg]
              exact hbnd)
          · have hω_norm : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
            have hω_ne : (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ by simp [h0] at hω_norm
            have hrω_ne : r • (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := smul_ne_zero hr.ne' hω_ne
            have hrω_norm : ‖r • (ω : EuclideanSpace ℝ (Fin d))‖ = r := by
              rw [norm_smul, Real.norm_of_nonneg hr.le, hω_norm, mul_one]
            have hbnd : ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ≤ C₀ * r ^ (-s / 2) :=
              (norm_fourier_mollifiedMeasureDensity_le ν₁ ψ hψ₀ hψ₁ hε _).trans
                ((hν₁ _ hrω_ne).trans_eq (by rw [hrω_norm]))
            calc
              ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                  (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2
                  ≤ (C₀ * r ^ (-s / 2)) ^ 2 := by gcongr
              _ = C₀ ^ 2 * r ^ (-s) := by
                  rw [mul_pow]
                  congr 1
                  rw [sq, ← Real.rpow_add hr]
                  congr 1
                  ring
        calc
          ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
              ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
                ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                  (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume
              ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
              ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                  (if r ≤ 1 then ν₁.real univ ^ 2 else C₀ ^ 2 * r ^ (-s)) * (C₁ * r ^ (-s))
                  ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
                integral_mono_of_nonneg (ae_of_all _ fun ω ↦ mul_nonneg (sq_nonneg _)
                  (setIntegral_nonneg measurableSet_Icc fun u hu ↦
                    mul_nonneg (inv_nonneg.mpr (le_trans (mul_pos hr ha).le hu.1)) (sq_nonneg _)))
                  (integrable_const _) (ae_of_all _ hpt)
          _ = S * ((if r ≤ 1 then ν₁.real univ ^ 2 else C₀ ^ 2 * r ^ (-s)) * (C₁ * r ^ (-s))) := by
                simp [S, smul_eq_mul]
      simp only [g, h_dom, hr_pow]
      calc
        r ^ ((d : ℝ) - 1) *
            ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
              ∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
                ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                  (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume
              ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
            ≤ r ^ ((d : ℝ) - 1) *
                (S * ((if r ≤ 1 then ν₁.real univ ^ 2 else C₀ ^ 2 * r ^ (-s)) * (C₁ * r ^ (-s)))) :=
              mul_le_mul_of_nonneg_left hsph_le (Real.rpow_nonneg hr.le _)
        _ = if r ≤ 1 then C₁ * S * ν₁.real univ ^ 2 * r ^ ((d : ℝ) - s - 1)
            else C₁ * S * C₀ ^ 2 * r ^ ((d : ℝ) - 2 * s - 1) := by
            split_ifs with hr1
            · have hradd : r ^ ((d : ℝ) - 1) * r ^ (-s) = r ^ ((d : ℝ) - s - 1) := by
                rw [← Real.rpow_add hr]
                ring_nf
              calc
                r ^ ((d : ℝ) - 1) * (S * ((ν₁.real univ ^ 2 * (C₁ * r ^ (-s)))))
                    = C₁ * S * ν₁.real univ ^ 2 * (r ^ ((d : ℝ) - 1) * r ^ (-s)) := by ring
                _ = C₁ * S * ν₁.real univ ^ 2 * r ^ ((d : ℝ) - s - 1) := by rw [hradd]
            · have hradd :
                  r ^ ((d : ℝ) - 1) * r ^ (-s) * r ^ (-s) = r ^ ((d : ℝ) - 2 * s - 1) := by
                rw [← Real.rpow_add hr, ← Real.rpow_add hr]
                ring_nf
              calc
                r ^ ((d : ℝ) - 1) * (S * ((C₀ ^ 2 * r ^ (-s)) * (C₁ * r ^ (-s))))
                    = C₁ * S * C₀ ^ 2 * (r ^ ((d : ℝ) - 1) * r ^ (-s) * r ^ (-s)) := by ring
                _ = C₁ * S * C₀ ^ 2 * r ^ ((d : ℝ) - 2 * s - 1) := by rw [hradd]
    have hsplit_Ioi : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi_same
    have hint_low : IntegrableOn
        (fun r : ℝ ↦ C₁ * S * ν₁.real univ ^ 2 * r ^ ((d : ℝ) - s - 1)) (Ioc (0 : ℝ) 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith)).const_mul _
    have hint_high : IntegrableOn
        (fun r : ℝ ↦ C₁ * S * C₀ ^ 2 * r ^ ((d : ℝ) - 2 * s - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    have hint_hdom : IntegrableOn h_dom (Ioi (0 : ℝ)) := by
      rw [hsplit_Ioi]
      exact (hint_low.congr_fun (fun r hr ↦ by simp [h_dom, hr.2]) measurableSet_Ioc).union
        (hint_high.congr_fun (fun r hr ↦ by simp [h_dom, not_le.mpr hr]) measurableSet_Ioi)
    have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := by
      have hg_nonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r := fun r hr ↦
        mul_nonneg (pow_nonneg hr.out.le _)
          (integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _)
            (setIntegral_nonneg measurableSet_Icc fun u hu ↦
              mul_nonneg (inv_nonneg.mpr (le_trans (mul_pos hr ha).le hu.1)) (sq_nonneg _)))
      have hg_meas : Measurable g := by
        have hFi_cont : Continuous
            (𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (integrable_mollifiedMeasureDensity ν₁ ψ hε).ofReal
        have hFj_cont : Continuous
            (𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (integrable_mollifiedMeasureDensity ν₂ ψ hε).ofReal
        have hmeas_prod : Measurable
            (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                (p.1 • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
              ∫ u : ℝ in Icc (p.1 * a) (p.1 * b), u⁻¹ *
                ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                  (u • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume) := by
          have h1 : Measurable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₁ ψ ε x : ℂ))
                (p.1 • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) := by fun_prop
          have h2 : Measurable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
              ∫ u : ℝ in Icc (p.1 * a) (p.1 * b), u⁻¹ *
                ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                  (u • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume) := by
            have hsub : ∀ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                (∫ u : ℝ in Icc (p.1 * a) (p.1 * b), u⁻¹ *
                  ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                    (u • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2 ∂volume) =
                ∫ u : ℝ, (Icc (p.1 * a) (p.1 * b)).indicator
                  (fun u ↦ u⁻¹ * ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                    (u • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) u := fun p ↦
              (integral_indicator measurableSet_Icc).symm
            simp_rw [hsub]
            refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
            refine Measurable.stronglyMeasurable ?_
            have hset_meas : MeasurableSet
                {q : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × ℝ |
                  q.2 ∈ Icc (q.1.1 * a) (q.1.1 * b)} :=
              (measurableSet_le (by fun_prop) (by fun_prop)).inter
                (measurableSet_le (by fun_prop) (by fun_prop))
            have hind_eq : (Function.uncurry fun (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
                (u : ℝ) ↦
                (Icc (p.1 * a) (p.1 * b)).indicator
                  (fun u ↦ u⁻¹ * ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                    (u • (p.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) u) =
                {q : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × ℝ |
                  q.2 ∈ Icc (q.1.1 * a) (q.1.1 * b)}.indicator
                  (fun q ↦ q.2⁻¹ * ‖𝓕 (fun x ↦ (mollifiedMeasureDensity ν₂ ψ ε x : ℂ))
                    (q.2 • (q.1.2 : EuclideanSpace ℝ (Fin d)))‖ ^ 2) := by
              ext ⟨p, u⟩
              simp [indicator]
            rw [hind_eq]
            exact Measurable.indicator (by fun_prop) hset_meas
          exact h1.mul h2
        exact (measurable_id.pow_const _).mul
          (StronglyMeasurable.measurable
            (StronglyMeasurable.integral_prod_right hmeas_prod.stronglyMeasurable))
      exact hint_hdom.mono' hg_meas.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
          rw [Real.norm_of_nonneg (hg_nonneg r hr)]
          exact hg_le_hdom r hr)
    calc
      ∫ r in Ioi (0 : ℝ), g r ≤ ∫ r in Ioi (0 : ℝ), h_dom r :=
        setIntegral_mono_on hint_g hint_hdom measurableSet_Ioi hg_le_hdom
      _ = (∫ r in Ioc (0 : ℝ) 1, h_dom r) + (∫ r in Ioi (1 : ℝ), h_dom r) := by
        rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ioi
          (hint_hdom.mono_set (hsplit_Ioi ▸ subset_union_left))
          (hint_hdom.mono_set (hsplit_Ioi ▸ subset_union_right))]
      _ = (∫ r in Ioc (0 : ℝ) 1, C₁ * S * ν₁.real univ ^ 2 * r ^ ((d : ℝ) - s - 1)) +
            (∫ r in Ioi (1 : ℝ), C₁ * S * C₀ ^ 2 * r ^ ((d : ℝ) - 2 * s - 1)) := by
        congr 1
        · exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp [h_dom, hr.2]
        · exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by simp [h_dom, not_le.mpr hr]
      _ = C₁ * S * (ν₁.real univ ^ 2 * ((d : ℝ) - s)⁻¹ + C₀ ^ 2 * (2 * s - (d : ℝ))⁻¹) := by
        have h1 : (∫ r in Ioc (0 : ℝ) 1, r ^ ((d : ℝ) - s - 1)) = ((d : ℝ) - s)⁻¹ := by
          rw [← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith))]
          have hds : (d : ℝ) - s - 1 + 1 = (d : ℝ) - s := by ring
          rw [hds, Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
        have h2 : (∫ r in Ioi (1 : ℝ), r ^ ((d : ℝ) - 2 * s - 1)) = (2 * s - (d : ℝ))⁻¹ := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          have h2s : (d : ℝ) - 2 * s - 1 + 1 = -(2 * s - (d : ℝ)) := by ring
          rw [h2s, neg_div_neg_eq, one_div]
        rw [integral_const_mul, integral_const_mul, h1, h2]
        ring
  fin_cases i <;> fin_cases j <;>
    first | exact hterm_bound μ₁ μ₁ hμ₁ hμ₁ | exact hterm_bound μ₁ μ₂ hμ₁ hμ₂ |
      exact hterm_bound μ₂ μ₁ hμ₂ hμ₁ | exact hterm_bound μ₂ μ₂ hμ₂ hμ₂

end MainTheorems

end Papers.arxiv_2111_12327
