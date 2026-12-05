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

public import Papers.arxiv_2111_12327.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Group-Action Correlation Identity and Proposition 2.3

Formalization of Section 2.1 of Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, lines 245–332):

1. **Dilation-translation self-correlation (`groupActionCorr`)**: for a real Schwartz function
   $f \in \mathcal{S}(\mathbb{R}^d)$, scale $t > 0$, and translation $z \in \mathbb{R}^d$,
   $$C_f(t, z) = \int_{\mathbb{R}^d} f(x) f(tx - z) \, dx.$$
2. **Plancherel identities (`groupActionCorr_eq_integral_fourier`,
   `integral_prod_groupActionCorr_eq`)**: Plancherel in $x$ expresses $C_f(t, z)$ as
   $\int_{\mathbb{R}^d} \widehat{f}(t\xi) \overline{\widehat{f}(\xi)}
     e^{2\pi i \langle z, \xi \rangle} \, d\xi$,
   and Plancherel in $z$ expresses $\int_{\mathbb{R}^d} C_{f_1}(t, z) C_{f_2}(t, z) \, dz$ as
   $\int_{\mathbb{R}^d} \widehat{f_1}(t\xi) \overline{\widehat{f_1}(\xi)}
     \widehat{f_2}(-t\xi) \overline{\widehat{f_2}(-\xi)} \, d\xi$.
3. **Proposition 2.3 (`proposition_2_3_bound`)**: for nonnegative Schwartz functions
   $f_1, f_2 \in \mathcal{S}(\mathbb{R}^d)$ ($1 \le d$), $0 < a \le b$,
   and $0 \le \phi(t, z) \le 1$,
   $$\int_a^b t^{-1} \int_{\mathbb{R}^d} \phi(t, z) C_{f_1}(t, z) C_{f_2}(t, z) \, dz \, dt
     \le \frac{1}{4} \sum_{i,j=1}^2 \int_0^\infty \int_{\mathbb{S}^{d-1}}
       |\widehat{f_i}(r\omega)|^2 \int_{ra}^{rb} |\widehat{f_j}(u\omega)|^2 \frac{du}{u}
       \, d\omega \, r^{d-1} \, dr.$$

## Main declarations

- `Papers.arxiv_2111_12327.groupActionCorr`: the dilation-translation self-correlation
  `∫ x, f x * f (t • x - z)` for `f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)`.
- `Papers.arxiv_2111_12327.groupActionCorr_eq_integral_fourier`: Plancherel identity in `x`.
- `Papers.arxiv_2111_12327.integral_prod_groupActionCorr_eq`: Plancherel identity in `z`.
- `Papers.arxiv_2111_12327.proposition_2_3_bound`: Proposition 2.3 polar-coordinate Fourier
  upper bound.

## Source correspondence

- `main.tex` (Section 2.1, Proposition 2.3, lines 265–331):
  `groupActionCorr`, `groupActionCorr_eq_integral_fourier`, `integral_prod_groupActionCorr_eq`,
  `proposition_2_3_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace SchwartzMap Pointwise

namespace Papers.arxiv_2111_12327

section GroupActionDefinitions

variable {d : ℕ}

/-- The dilation-translation self-correlation `∫ x, f x * f (t • x - z)` of a Schwartz function
`f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` at scale `t : ℝ` and translation `z`. -/
@[expose] noncomputable def groupActionCorr (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), f x * f (t • x - z)

lemma groupActionCorr_def (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    groupActionCorr f t z = ∫ x : EuclideanSpace ℝ (Fin d), f x * f (t • x - z) :=
  rfl

@[simp]
lemma groupActionCorr_zero (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    groupActionCorr (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) t z = 0 := by
  simp [groupActionCorr_def]

end GroupActionDefinitions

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

private lemma integral_comp_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x : EuclideanSpace ℝ (Fin d), g (t • x) =
      (t ^ d)⁻¹ • ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  have hemp : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
  have hmp := measurePreserving_smul_pos (d := d) ht
  have h1 := hmp.integral_comp hemp g
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr ht.le) d),
    inv_pow] at h1
  exact h1

private lemma integral_comp_smul_sub_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x : EuclideanSpace ℝ (Fin d), g (t • x - z) =
      (t ^ d)⁻¹ • ∫ y : EuclideanSpace ℝ (Fin d), g y := by
  have hshift : ∀ x : EuclideanSpace ℝ (Fin d), t • x - z = t • (x - t⁻¹ • z) := by
    intro x
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  simp_rw [hshift, integral_sub_right_eq_self (fun x ↦ g (t • x)) (t⁻¹ • z)]
  exact integral_comp_smul_pos ht g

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

private lemma memLp_two_comp_smul_sub_pos {E : Type*} [NormedAddCommGroup E]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → E} (hg : MemLp g 2) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x - z)) 2 := by
  have hshift : (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x - z)) =
      fun x ↦ g (t • (x - t⁻¹ • z)) := by
    ext x
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hshift]
  have hmp_sub := measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (t⁻¹ • z)
  have hmp_smul := measurePreserving_smul_pos (d := d) ht
  have hg_smul : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x)) 2 := by
    rw [MemLp]
    have heq : eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ g (t • x)) 2 volume =
        eLpNorm g 2 (ENNReal.ofReal (t⁻¹ ^ d) • volume) :=
      eLpNorm_comp_measurePreserving (p := 2) (hg.aestronglyMeasurable.smul_measure _) hmp_smul
    have hlt : eLpNorm g 2 (ENNReal.ofReal (t⁻¹ ^ d) • volume) < ⊤ := by
      rw [eLpNorm_smul_measure_of_ne_zero (by positivity)]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp))
        hg.eLpNorm_lt_top
    exact heq.trans_lt hlt
  exact hg_smul.comp_measurePreserving hmp_sub

private lemma fourier_comp_smul_sub_pos {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ f (t • x - z)) ξ =
      (𝐞 (-⟪z, t⁻¹ • ξ⟫) : ℂ) * ((t ^ d)⁻¹ : ℂ) * 𝓕 f (t⁻¹ • ξ) := by
  rw [Real.fourier_eq]
  have hterm : ∀ x : EuclideanSpace ℝ (Fin d),
      𝐞 (-⟪x, ξ⟫) • f (t • x - z) =
        (𝐞 (-⟪z, t⁻¹ • ξ⟫) : ℂ) * (𝐞 (-⟪t • x - z, t⁻¹ • ξ⟫) • f (t • x - z)) := by
    intro x
    have hx : x = t⁻¹ • (t • x - z) + t⁻¹ • z := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, sub_add_cancel]
    have hinner : -⟪x, ξ⟫ = -⟪z, t⁻¹ • ξ⟫ + -⟪t • x - z, t⁻¹ • ξ⟫ := by
      conv_lhs => rw [hx]
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real]
      ring
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, hinner,
      Real.fourierChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  simp_rw [hterm]
  rw [integral_const_mul,
    integral_comp_smul_sub_pos ht z (fun y ↦ 𝐞 (-⟪y, t⁻¹ • ξ⟫) • f y),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc, ← Real.fourier_eq]

private lemma fourier_real_neg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (f x : ℂ)) (-ξ) = star (𝓕 (fun x ↦ (f x : ℂ)) ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, Complex.star_def, ← integral_conj]
  congr 1 with x
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    Complex.conj_ofReal, inner_neg_right, neg_neg, ← Circle.coe_inv_eq_conj,
    Real.fourierChar.map_neg_eq_inv, inv_inv]

private lemma plancherel_memLp_two {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) (hg₁ : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ, star (𝓕 f ξ) * 𝓕 g ξ = ∫ x, star (f x) * g x := by
  have hinner : inner ℂ (𝓕 (hf₂.toLp f)) (𝓕 (hg₂.toLp g)) =
      inner ℂ (hf₂.toLp f) (hg₂.toLp g) :=
    (Lp.fourierTransformₗᵢ (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)).inner_map_map _ _
  rw [L2.inner_def, L2.inner_def] at hinner
  have hlhs : (∫ ξ, inner ℂ ((𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) ξ)
      ((𝓕 (hg₂.toLp g) : Lp ℂ 2 volume) ξ)) = ∫ ξ, star (𝓕 f ξ) * 𝓕 g ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_fourier_toLp hf₂, hg₁.coeFn_fourier_toLp hg₂] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    rfl
  have hrhs : (∫ x, inner ℂ ((hf₂.toLp f : Lp ℂ 2 volume) x)
      ((hg₂.toLp g : Lp ℂ 2 volume) x)) = ∫ x, star (f x) * g x := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    rfl
  rw [hlhs, hrhs] at hinner
  exact hinner

private lemma corr_memLp_eq_integral_fourier {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) :
    ((∫ x, f x * f (t • x - z) : ℝ) : ℂ) =
      ∫ ξ, 𝓕 (fun x ↦ (f x : ℂ)) (t • ξ) *
        star (𝓕 (fun x ↦ (f x : ℂ)) ξ) * (𝐞 ⟪z, ξ⟫ : ℂ) := by
  set fℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f x : ℂ)
  set gℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f (t • x - z) : ℂ)
  have hfℂ₁ : Integrable fℂ := hf₁.ofReal
  have hfℂ₂ : MemLp fℂ 2 := hf₂.ofReal
  have hgℂ₁ : Integrable gℂ := (integrable_comp_smul_sub_pos ht z hf₁).ofReal
  have hgℂ₂ : MemLp gℂ 2 := (memLp_two_comp_smul_sub_pos ht z hf₂).ofReal
  have hlhs : ((∫ x, f x * f (t • x - z) : ℝ) : ℂ) = ∫ x, star (gℂ x) * fℂ x :=
    (integral_ofReal (f := fun x ↦ f x * f (t • x - z))).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ by simp [fℂ, gℂ, mul_comm]))
  rw [hlhs, ← plancherel_memLp_two hgℂ₁ hgℂ₂ hfℂ₁ hfℂ₂]
  have hrewrite : ∀ ξ : EuclideanSpace ℝ (Fin d),
      star (𝓕 gℂ ξ) * 𝓕 fℂ ξ =
        ((t ^ d)⁻¹ : ℂ) *
          (𝓕 fℂ ξ * star (𝓕 fℂ (t⁻¹ • ξ)) * (𝐞 ⟪z, t⁻¹ • ξ⟫ : ℂ)) := by
    intro ξ
    have hconj : star (𝐞 (-⟪z, t⁻¹ • ξ⟫) : ℂ) = (𝐞 ⟪z, t⁻¹ • ξ⟫ : ℂ) := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj,
        Real.fourierChar.map_neg_eq_inv, inv_inv]
    change star (𝓕 (fun x ↦ fℂ (t • x - z)) ξ) * 𝓕 fℂ ξ = _
    rw [fourier_comp_smul_sub_pos ht z fℂ ξ, star_mul, star_mul, hconj,
      Complex.star_def, map_inv₀, map_pow, Complex.conj_ofReal]
    ring
  rw [funext hrewrite, integral_const_mul]
  have hscale := integral_comp_smul_pos (d := d) (inv_pos.mpr ht)
    (fun η : EuclideanSpace ℝ (Fin d) ↦
      𝓕 fℂ (t • η) * star (𝓕 fℂ η) * (𝐞 ⟪z, η⟫ : ℂ))
  have hsimp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      𝓕 fℂ (t • (t⁻¹ • ξ)) * star (𝓕 fℂ (t⁻¹ • ξ)) * (𝐞 ⟪z, t⁻¹ • ξ⟫ : ℂ)) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        𝓕 fℂ ξ * star (𝓕 fℂ (t⁻¹ • ξ)) * (𝐞 ⟪z, t⁻¹ • ξ⟫ : ℂ) := by
    ext ξ
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hsimp] at hscale
  have hscalar : ((t ^ d)⁻¹ : ℂ) * (((t⁻¹ ^ d)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    rw [inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr ht.ne'))]
  rw [hscale, Complex.real_smul, ← mul_assoc, hscalar, one_mul]

private lemma integrable_corr_memLp {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f) (t : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x, f x * f (t • x - z)) := by
  have hshift : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (t • p.2 - p.1, p.2))
      (volume.prod volume) (volume.prod volume) := by
    refine ⟨by fun_prop, ?_⟩
    symm
    apply Measure.prod_eq
    intro s t' hs ht'
    have hpre_meas : MeasurableSet
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (t • p.2 - p.1, p.2)) ⁻¹'
          (s ×ˢ t')) :=
      measurableSet_preimage (by fun_prop) (hs.prod ht')
    rw [Measure.map_apply (by fun_prop) (hs.prod ht'), Measure.prod_apply_symm hpre_meas]
    calc
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
          volume ((fun x ↦ (x, y)) ⁻¹' ((fun p ↦ (t • p.2 - p.1, p.2)) ⁻¹' (s ×ˢ t')))
          = ∫⁻ y, t'.indicator (fun _ ↦ volume s) y := by
            congr 1 with y
            have hpre_y :
                (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, y)) ⁻¹'
                  ((fun p ↦ (t • p.2 - p.1, p.2)) ⁻¹' (s ×ˢ t')) =
                {x : EuclideanSpace ℝ (Fin d) | t • y - x ∈ s ∧ y ∈ t'} := rfl
            rw [hpre_y]
            by_cases hy : y ∈ t'
            · have hset : {x : EuclideanSpace ℝ (Fin d) | t • y - x ∈ s ∧ y ∈ t'} =
                  (fun x ↦ -x + t • y) ⁻¹' s := by
                ext x; simp [hy, sub_eq_neg_add]
              rw [indicator_of_mem hy, hset]
              have hneg : Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) volume = volume :=
                Measure.map_neg_eq_self volume
              have hadd := (measurePreserving_add_right volume (t • y)).measure_preimage
                hs.nullMeasurableSet
              have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ -x + t • y) ⁻¹' s =
                  (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) ⁻¹'
                    ((fun x : EuclideanSpace ℝ (Fin d) ↦ x + t • y) ⁻¹' s) := rfl
              rw [hcomp, ← Measure.map_apply measurable_neg
                (measurable_add_const _ hs), hneg, hadd]
            · have hset : {x : EuclideanSpace ℝ (Fin d) | t • y - x ∈ s ∧ y ∈ t'} = ∅ := by
                ext x; simp [hy]
              rw [indicator_of_notMem hy, hset, measure_empty]
      _ = volume s * volume t' := by
            rw [lintegral_indicator ht', setLIntegral_const, mul_comm]
  have hswap : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.2 * f q.1)
      (volume.prod volume) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr (hf₁.mul_prod hf₁)
  have hemp : MeasurableEmbedding
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (t • p.2 - p.1, p.2)) :=
    Homeomorph.measurableEmbedding
      { toFun := fun p ↦ (t • p.2 - p.1, p.2)
        invFun := fun q ↦ (t • q.2 - q.1, q.2)
        left_inv := fun ⟨z, x⟩ ↦ by ext <;> simp [sub_sub_cancel]
        right_inv := fun ⟨u, x⟩ ↦ by ext <;> simp [sub_sub_cancel]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f p.2 * f (t • p.2 - p.1)) (volume.prod volume) :=
    (hshift.integrable_comp_emb hemp).mpr hswap
  exact hprod.integral_prod_left

private lemma integral_prod_corr_memLp_eq {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f₁) (hf₁₂ : MemLp f₁ 2) (hf₂ : Integrable f₂) (hf₂₂ : MemLp f₂ 2)
    {t : ℝ} (ht : 0 < t) :
    ((∫ z : EuclideanSpace ℝ (Fin d),
        (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) : ℝ) : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
          star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
          𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
          star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ)) := by
  set f₁ℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f₁ x : ℂ)
  set f₂ℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f₂ x : ℂ)
  set H₁ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ 𝓕 f₁ℂ (t • ξ) * star (𝓕 f₁ℂ ξ)
  set H₂ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ 𝓕 f₂ℂ (t • ξ) * star (𝓕 f₂ℂ ξ)
  have hF₁_two : MemLp (𝓕 f₁ℂ) 2 := hf₁.ofReal.memLp_fourier_two hf₁₂.ofReal
  have hF₂_two : MemLp (𝓕 f₂ℂ) 2 := hf₂.ofReal.memLp_fourier_two hf₂₂.ofReal
  have hH₁_int : Integrable H₁ := by
    have h1 : MemLp (fun ξ ↦ 𝓕 f₁ℂ (t • ξ)) 2 := by
      simpa using memLp_two_comp_smul_sub_pos ht 0 hF₁_two
    exact h1.integrable_mul hF₁_two.star
  have hH₂_int : Integrable H₂ := by
    have h1 : MemLp (fun ξ ↦ 𝓕 f₂ℂ (t • ξ)) 2 := by
      simpa using memLp_two_comp_smul_sub_pos ht 0 hF₂_two
    exact h1.integrable_mul hF₂_two.star
  have hH₁_two : MemLp H₁ 2 := by
    refine (hF₁_two.norm.const_mul (∫ x, ‖f₁ℂ x‖)).mono' hH₁_int.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    calc
      ‖H₁ ξ‖ = ‖𝓕 f₁ℂ (t • ξ)‖ * ‖𝓕 f₁ℂ ξ‖ := by simp [H₁]
      _ ≤ (∫ x, ‖f₁ℂ x‖) * ‖𝓕 f₁ℂ ξ‖ :=
        mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm f₁ℂ (t • ξ))
          (norm_nonneg _)
  have hH₂_two : MemLp H₂ 2 := by
    refine (hF₂_two.norm.const_mul (∫ x, ‖f₂ℂ x‖)).mono' hH₂_int.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    calc
      ‖H₂ ξ‖ = ‖𝓕 f₂ℂ (t • ξ)‖ * ‖𝓕 f₂ℂ ξ‖ := by simp [H₂]
      _ ≤ (∫ x, ‖f₂ℂ x‖) * ‖𝓕 f₂ℂ ξ‖ :=
        mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm f₂ℂ (t • ξ))
          (norm_nonneg _)
  have hcorr₁ : ∀ z, ((∫ x, f₁ x * f₁ (t • x - z) : ℝ) : ℂ) = 𝓕 H₁ (-z) := by
    intro z
    rw [corr_memLp_eq_integral_fourier hf₁ hf₁₂ ht z, Real.fourier_eq]
    congr 1 with ξ
    rw [Circle.smul_def, smul_eq_mul, inner_neg_right, neg_neg, real_inner_comm, mul_comm]
  have hcorr₂ : ∀ z, ((∫ x, f₂ x * f₂ (t • x - z) : ℝ) : ℂ) = 𝓕 H₂ (-z) := by
    intro z
    rw [corr_memLp_eq_integral_fourier hf₂ hf₂₂ ht z, Real.fourier_eq]
    congr 1 with ξ
    rw [Circle.smul_def, smul_eq_mul, inner_neg_right, neg_neg, real_inner_comm, mul_comm]
  have hstar₂ : ∀ z, star (𝓕 H₂ (-z)) = 𝓕 H₂ (-z) := by
    intro z
    rw [← hcorr₂ z, Complex.star_def, Complex.conj_ofReal]
  calc
    ((∫ z, (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) : ℝ) : ℂ)
        = ∫ z, ((∫ x, f₁ x * f₁ (t • x - z) : ℝ) : ℂ) *
            ((∫ x, f₂ x * f₂ (t • x - z) : ℝ) : ℂ) :=
          (integral_ofReal
            (f := fun z ↦ (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)))).symm.trans
            (integral_congr_ae (ae_of_all _ fun z ↦ Complex.ofReal_mul _ _))
    _ = ∫ z, star (𝓕 H₂ (-z)) * 𝓕 H₁ (-z) := by
          congr 1 with z
          rw [hcorr₁ z, hcorr₂ z, hstar₂ z, mul_comm]
    _ = ∫ z, star (𝓕 H₂ z) * 𝓕 H₁ z := by
          simpa using (Measure.measurePreserving_neg
            (volume : Measure (EuclideanSpace ℝ (Fin d)))).integral_comp
            (Homeomorph.neg _).measurableEmbedding (fun z ↦ star (𝓕 H₂ z) * 𝓕 H₁ z)
    _ = ∫ ξ, star (H₂ ξ) * H₁ ξ := plancherel_memLp_two hH₂_int hH₂_two hH₁_int hH₁_two
    _ = ∫ ξ, 𝓕 f₁ℂ (t • ξ) * star (𝓕 f₁ℂ ξ) *
          𝓕 f₂ℂ (-(t • ξ)) * star (𝓕 f₂ℂ (-ξ)) := by
          congr 1 with ξ
          have hneg1 : 𝓕 f₂ℂ (-(t • ξ)) = star (𝓕 f₂ℂ (t • ξ)) := fourier_real_neg f₂ (t • ξ)
          have hneg2 : star (𝓕 f₂ℂ (-ξ)) = 𝓕 f₂ℂ ξ := by
            rw [fourier_real_neg f₂ ξ, star_star]
          rw [hneg1, hneg2]
          simp only [H₁, H₂, star_mul, star_star]
          ring

private lemma integral_polar_euclideanSpace (hd : 1 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), g ξ =
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
        ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          g (r • (ω : EuclideanSpace ℝ (Fin d)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)))
      (volume.comap
        (Subtype.val : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) → EuclideanSpace ℝ (Fin d)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (.volumeIoiPow (d - 1))) := by
    convert (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
    omega
  have hemp := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hsimp_pt : ∀ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _),
      g ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x).2.1 •
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x).1.1) = g x.1 := by
    intro x
    simp [homeomorphUnitSphereProd, homeomorphSphereProd,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  have hg_comp : Integrable
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦ g (p.2.1 • p.1.1))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod (.volumeIoiPow (d - 1))) := by
    rw [← hmp.integrable_comp_emb hemp]
    exact ((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hg.integrableOn).congr (ae_of_all _ fun x ↦ (hsimp_pt x).symm)
  calc
    ∫ ξ : EuclideanSpace ℝ (Fin d), g ξ
        = ∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _), g x.1
            ∂(volume.comap (Subtype.val :
              ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set _) → EuclideanSpace ℝ (Fin d))) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl g,
            restrict_compl_singleton]
    _ = ∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ), g (p.2.1 • p.1.1)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
            (.volumeIoiPow (d - 1))) := by
          have hint_eq := hmp.integral_comp hemp
            (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦ g (p.2.1 • p.1.1))
          simp_rw [hsimp_pt] at hint_eq
          exact hint_eq
    _ = ∫ r : Ioi (0 : ℝ), ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g (r.1 • ω.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ∂(.volumeIoiPow (d - 1)) :=
          integral_prod_symm _ hg_comp
    _ = ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
          ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g (r • ω.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
          simp only [Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul,
            integral_subtype_comap measurableSet_Ioi fun r ↦
              Real.toNNReal (r ^ (d - 1)) •
                ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, g (r • ω.1)
                ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere,
            setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_]
          · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
          · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma integral_Icc_mul_rescale {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) (h : ℝ → ℝ) :
    ∫ t in Icc a b, t⁻¹ * h (r * t) = ∫ u in Icc (r * a) (r * b), u⁻¹ * h u := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hab hr.le)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (r⁻¹ * u)⁻¹ * h u) hr.ne' (a := a) (b := b)
  simp only [smul_eq_mul] at hcomp
  have hsimp : ∀ t : ℝ, (r⁻¹ * (r * t))⁻¹ * h (r * t) = t⁻¹ * h (r * t) := by
    intro t
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  simp_rw [hsimp] at hcomp
  rw [hcomp, ← intervalIntegral.integral_const_mul]
  congr 1 with u
  rw [mul_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private lemma integrable_norm_fourier_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 (fun x ↦ (f x : ℂ)) ξ‖ ^ 2) := by
  have hF : MemLp (𝓕 (fun x ↦ (f x : ℂ))) 2 := hf₁.ofReal.memLp_fourier_two hf₂.ofReal
  simp only [sq]
  exact hF.norm.integrable_mul hF.norm

private lemma integrableOn_fourier_pair_prod {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2) (hg₁ : Integrable g)
    {a b : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1⁻¹ * (‖𝓕 (fun x ↦ (f x : ℂ)) p.2‖ ^ 2 * ‖𝓕 (fun x ↦ (g x : ℂ)) (p.1 • p.2)‖ ^ 2))
      (Icc a b ×ˢ univ) ((volume : Measure ℝ).prod volume) := by
  set fℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (f x : ℂ)
  set gℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  set B : ℝ := a⁻¹ * (∫ x, ‖gℂ x‖) ^ 2
  have hB : 0 ≤ B := by positivity
  have hcont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1⁻¹ * (‖𝓕 fℂ p.2‖ ^ 2 * ‖𝓕 gℂ (p.1 • p.2)‖ ^ 2))
      (Icc a b ×ˢ univ) := by
    have hf_cont : Continuous (𝓕 fℂ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hf₁.ofReal
    have hg_cont : Continuous (𝓕 gℂ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg₁.ofReal
    refine ContinuousOn.mul (ContinuousOn.inv₀ continuous_fst.continuousOn fun p hp ↦ ?_)
      (by fun_prop)
    exact (lt_of_lt_of_le ha hp.1.1).ne'
  have hdom : IntegrableOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ B * ‖𝓕 fℂ p.2‖ ^ 2)
      (Icc a b ×ˢ univ) ((volume : Measure ℝ).prod volume) := by
    rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ]
    have hfin : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
    exact (integrable_const B).mul_prod (integrable_norm_fourier_sq hf₁ hf₂)
  refine hdom.mono' (hcont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with ⟨t, ξ⟩ hp
  have ht : a ≤ t := hp.1.1
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    t⁻¹ * (‖𝓕 fℂ ξ‖ ^ 2 * ‖𝓕 gℂ (t • ξ)‖ ^ 2)
        ≤ a⁻¹ * (‖𝓕 fℂ ξ‖ ^ 2 * (∫ x, ‖gℂ x‖) ^ 2) := by
          gcongr
          exact Real.norm_fourier_le_integral_norm gℂ (t • ξ)
    _ = B * ‖𝓕 fℂ ξ‖ ^ 2 := by simp [B]; ring

/-- `L¹ ∩ L²` version of Proposition 2.3 (`arXiv:2111.12327`, lines 265–331), used both for
Schwartz inputs and for mollified finite Borel measures. -/
theorem proposition_2_3_bound_of_memLp (hd : 1 ≤ d)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁_int : Integrable f₁) (hf₁_two : MemLp f₁ 2) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₂_int : Integrable f₂) (hf₂_two : MemLp f₂ 2) (hf₂_nonneg : ∀ x, 0 ≤ f₂ x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ₀ : ∀ t z, 0 ≤ φ t z) (hφ₁ : ∀ t z, φ t z ≤ 1) :
    ∫ t in Icc a b, t⁻¹ * ∫ z, φ t z *
        (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) ≤
      (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
          ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖𝓕 (fun x ↦ ((![f₁, f₂] i) x : ℂ))
              (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
            (∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
              ‖𝓕 (fun x ↦ ((![f₁, f₂] j) x : ℂ))
                (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  set fn : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := ![f₁, f₂]
  have hfn_int : ∀ i : Fin 2, Integrable (fn i) := by
    intro i; fin_cases i <;> assumption
  have hfn_two : ∀ i : Fin 2, MemLp (fn i) 2 := by
    intro i; fin_cases i <;> assumption
  have hcorr_nonneg : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ x, 0 ≤ g x) (t : ℝ) z,
      0 ≤ ∫ x, g x * g (t • x - z) := fun g hg t z ↦
    integral_nonneg fun x ↦ mul_nonneg (hg x) (hg _)
  set U : ℝ → ℝ := fun t ↦
    t⁻¹ * ∫ z, (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z))
  set V : ℝ → ℝ := fun t ↦
    t⁻¹ * ((1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2)
  have hU_nonneg : ∀ t ∈ Icc a b, 0 ≤ U t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (integral_nonneg fun z ↦ mul_nonneg
        (hcorr_nonneg f₁ hf₁_nonneg t z) (hcorr_nonneg f₂ hf₂_nonneg t z))
  have hU_le_V : ∀ t ∈ Icc a b, U t ≤ V t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_pos.le)
    have hfour := integral_prod_corr_memLp_eq hf₁_int hf₁_two hf₂_int hf₂_two ht_pos
    have hre : (∫ z, (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z))) =
        (∫ ξ : EuclideanSpace ℝ (Fin d),
          𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
            star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
            𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
            star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))).re := by
      have := congr_arg Complex.re hfour
      simpa using this
    let T : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun i j ξ ↦
      ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2
    have hterm_int : ∀ i j : Fin 2, Integrable (T i j) := by
      intro i j
      have hFj_cont : Continuous (𝓕 (fun x ↦ (fn j x : ℂ))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (hfn_int j).ofReal
      have hmeas_j : AEStronglyMeasurable
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2)
          volume :=
        Continuous.aestronglyMeasurable (by fun_prop)
      have hswapped := (integrable_norm_fourier_sq (hfn_int i) (hfn_two i)).bdd_mul
        (f := fun ξ ↦ ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) hmeas_j
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (integral_nonneg fun x : EuclideanSpace ℝ (Fin d) ↦
                norm_nonneg (fn j x : ℂ))]
            exact Real.norm_fourier_le_integral_norm _ _))
      exact hswapped.congr (ae_of_all _ fun ξ ↦ mul_comm _ _)
    have hrhs_eq : (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, ∫ ξ, T i j ξ =
        ∫ ξ, ((1 / 4 : ℝ) • ((T 0 0 + T 0 1) + (T 1 0 + T 1 1))) ξ := by
      simp only [Pi.smul_apply, Pi.add_apply]
      rw [integral_smul,
        integral_add (f := fun ξ ↦ T 0 0 ξ + T 0 1 ξ) (g := fun ξ ↦ T 1 0 ξ + T 1 1 ξ)
          ((hterm_int 0 0).add (hterm_int 0 1)) ((hterm_int 1 0).add (hterm_int 1 1)),
        integral_add (hterm_int 0 0) (hterm_int 0 1),
        integral_add (hterm_int 1 0) (hterm_int 1 1)]
      simp only [Fin.sum_univ_two, smul_eq_mul]
    rw [hre, hrhs_eq]
    have hint_four : Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
            star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
            𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
            star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))) := by
      have hf₁_four : MemLp (𝓕 (fun x ↦ (f₁ x : ℂ))) 2 :=
        hf₁_int.ofReal.memLp_fourier_two hf₁_two.ofReal
      have hf₂_four : MemLp (𝓕 (fun x ↦ (f₂ x : ℂ))) 2 :=
        hf₂_int.ofReal.memLp_fourier_two hf₂_two.ofReal
      have h1 : MemLp (fun ξ ↦ 𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ)) 2 := by
        simpa using memLp_two_comp_smul_sub_pos ht_pos 0 hf₁_four
      have h2 : MemLp (fun ξ ↦ 𝓕 (fun x ↦ (f₂ x : ℂ)) (t • ξ)) 2 := by
        simpa using memLp_two_comp_smul_sub_pos ht_pos 0 hf₂_four
      have h12 : Integrable
          (fun ξ ↦ 𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) * 𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ))) := by
        have h2neg : MemLp (fun ξ ↦ 𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ))) 2 := by
          rw [funext fun ξ ↦ fourier_real_neg f₂ (t • ξ)]
          exact h2.star
        exact h1.integrable_mul h2neg
      have hbound : ∀ ξ,
          ‖star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) * star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))‖ ≤
            (∫ x, ‖(f₁ x : ℂ)‖) * (∫ x, ‖(f₂ x : ℂ)‖) := by
        intro ξ
        rw [norm_mul, norm_star, norm_star]
        exact mul_le_mul (Real.norm_fourier_le_integral_norm _ _)
          (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _) (by positivity)
      have hmeas_neg : AEStronglyMeasurable
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦ star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))) volume :=
        hf₂_four.star.aestronglyMeasurable.comp_measurePreserving
          (Measure.measurePreserving_neg volume)
      have hmul := h12.bdd_mul (hf₁_four.star.aestronglyMeasurable.mul hmeas_neg)
        (ae_of_all _ hbound)
      refine hmul.congr (ae_of_all _ fun ξ ↦ ?_)
      simp only [Pi.mul_apply, Pi.star_apply]
      ring
    have hint_rhs_sum : Integrable
        ((1 / 4 : ℝ) • ((T 0 0 + T 0 1) + (T 1 0 + T 1 1))) :=
      (((hterm_int 0 0).add (hterm_int 0 1)).add
        ((hterm_int 1 0).add (hterm_int 1 1))).smul (1 / 4 : ℝ)
    rw [← RCLike.re_eq_complex_re, ← integral_re hint_four]
    refine integral_mono hint_four.re hint_rhs_sum fun ξ ↦ ?_
    set a₁ := ‖𝓕 (fun x ↦ (f₁ x : ℂ)) ξ‖
    set a₂ := ‖𝓕 (fun x ↦ (f₂ x : ℂ)) ξ‖
    set b₁ := ‖𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ)‖
    set b₂ := ‖𝓕 (fun x ↦ (f₂ x : ℂ)) (t • ξ)‖
    have hre_le :
        (𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
          star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
          𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
          star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))).re ≤ (a₁ * a₂) * (b₁ * b₂) := by
      calc
        (𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
            star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
            𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
            star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))).re
            ≤ ‖𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
                star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
                𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
                star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ))‖ := Complex.re_le_norm _
        _ = (a₁ * a₂) * (b₁ * b₂) := by
            simp only [norm_mul, norm_star, fourier_real_neg, a₁, a₂, b₁, b₂]
            ring
    have ham1 : a₁ * a₂ ≤ (a₁ ^ 2 + a₂ ^ 2) / 2 := two_mul_le_add_sq a₁ a₂ |> fun h ↦ by linarith
    have ham2 : b₁ * b₂ ≤ (b₁ ^ 2 + b₂ ^ 2) / 2 := two_mul_le_add_sq b₁ b₂ |> fun h ↦ by linarith
    have hsum : ((1 / 4 : ℝ) • ((T 0 0 + T 0 1) + (T 1 0 + T 1 1))) ξ =
        ((a₁ ^ 2 + a₂ ^ 2) / 2) * ((b₁ ^ 2 + b₂ ^ 2) / 2) := by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T,
        Matrix.cons_val_zero, Matrix.cons_val_one, fn, a₁, a₂, b₁, b₂]
      ring
    rw [hsum]
    exact hre_le.trans (mul_le_mul ham1 ham2 (by positivity) (by positivity))
  let W_ij : Fin 2 → Fin 2 → ℝ → ℝ := fun i j t ↦
    t⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin d),
      ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2
  have hij_int : ∀ i j : Fin 2, IntegrableOn (W_ij i j) (Icc a b) := by
    intro i j
    have hprod := integrableOn_fourier_pair_prod (b := b) (hfn_int i) (hfn_two i) (hfn_int j) ha
    rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hprod
    rw [IntegrableOn]
    simpa only [W_ij, integral_const_mul] using hprod.integral_prod_left
  have hV_eq_sum : V = (1 / 4 : ℝ) • ((W_ij 0 0 + W_ij 0 1) + (W_ij 1 0 + W_ij 1 1)) := by
    ext t
    simp only [V, W_ij, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have hV_int : IntegrableOn V (Icc a b) := by
    rw [hV_eq_sum]
    exact (((hij_int 0 0).add (hij_int 0 1)).add
      ((hij_int 1 0).add (hij_int 1 1))).smul (1 / 4 : ℝ)
  have hstep1 : ∫ t in Icc a b, t⁻¹ * ∫ z, φ t z *
      (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) ≤ ∫ t in Icc a b, V t := by
    by_cases hint : IntegrableOn
        (fun t ↦ t⁻¹ * ∫ z, φ t z *
          (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z))) (Icc a b)
    · refine setIntegral_mono_on hint hV_int measurableSet_Icc fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
      have hzt : t⁻¹ * ∫ z, φ t z *
          (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) ≤ U t := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_pos.le)
        have hint_z : Integrable
            (fun z ↦ (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z))) := by
          have h1 := integrable_corr_memLp hf₁_int t
          set H₂ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
            𝓕 (fun x ↦ (f₂ x : ℂ)) (t • ξ) * star (𝓕 (fun x ↦ (f₂ x : ℂ)) ξ)
          have hF₂_two : MemLp (𝓕 (fun x ↦ (f₂ x : ℂ))) 2 :=
            hf₂_int.ofReal.memLp_fourier_two hf₂_two.ofReal
          have hH₂_int : Integrable H₂ := by
            have h2 : MemLp (fun ξ ↦ 𝓕 (fun x ↦ (f₂ x : ℂ)) (t • ξ)) 2 := by
              simpa using memLp_two_comp_smul_sub_pos ht_pos 0 hF₂_two
            exact h2.integrable_mul hF₂_two.star
          have h2_meas : AEStronglyMeasurable
              (fun z ↦ ∫ x, f₂ x * f₂ (t • x - z)) volume := by
            have hconv : (fun z ↦ ∫ x, f₂ x * f₂ (t • x - z)) =
                fun z ↦ (𝓕 H₂ (-z)).re := by
              ext z
              have := congr_arg Complex.re
                (corr_memLp_eq_integral_fourier hf₂_int hf₂_two ht_pos z)
              simpa [H₂, Real.fourier_eq, Circle.smul_def, smul_eq_mul, inner_neg_right,
                neg_neg, real_inner_comm, mul_comm] using this
            rw [hconv]
            exact Complex.continuous_re.comp_aestronglyMeasurable
              ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
                (innerSL ℝ).continuous₂ hH₂_int).comp continuous_neg).aestronglyMeasurable
          have hswapped := h1.bdd_mul h2_meas (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, ← Real.norm_eq_abs, ← Complex.norm_real,
              corr_memLp_eq_integral_fourier hf₂_int hf₂_two ht_pos z]
            calc
              ‖∫ ξ, H₂ ξ * (𝐞 ⟪z, ξ⟫ : ℂ)‖ ≤ ∫ ξ, ‖H₂ ξ * (𝐞 ⟪z, ξ⟫ : ℂ)‖ :=
                norm_integral_le_integral_norm _
              _ = ∫ ξ, ‖H₂ ξ‖ := by simp [Circle.norm_coe])
          exact hswapped.congr (ae_of_all _ fun z ↦ mul_comm _ _)
        have hnonneg_φ : 0 ≤ ∫ z, φ t z *
            (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) :=
          integral_nonneg fun z ↦ mul_nonneg
            (mul_nonneg (hφ₀ t z) (hcorr_nonneg f₁ hf₁_nonneg t z))
            (hcorr_nonneg f₂ hf₂_nonneg t z)
        by_cases hint_φz : Integrable
            (fun z ↦ φ t z * (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)))
        · refine integral_mono hint_φz hint_z fun z ↦ ?_
          have hc1 := hcorr_nonneg f₁ hf₁_nonneg t z
          have hc2 := hcorr_nonneg f₂ hf₂_nonneg t z
          calc
            φ t z * (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z))
                ≤ 1 * (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) := by
                  gcongr
                  exact hφ₁ t z
            _ = (∫ x, f₁ x * f₁ (t • x - z)) * (∫ x, f₂ x * f₂ (t • x - z)) := by ring
        · rw [integral_undef hint_φz] at hnonneg_φ ⊢
          exact hnonneg_φ.trans (integral_nonneg fun z ↦ mul_nonneg
            (hcorr_nonneg f₁ hf₁_nonneg t z) (hcorr_nonneg f₂ hf₂_nonneg t z))
      exact hzt.trans (hU_le_V t ht)
    · rw [integral_undef hint]
      exact setIntegral_nonneg measurableSet_Icc fun t ht ↦
        (hU_nonneg t ht).trans (hU_le_V t ht)
  have hV_eq : ∫ t in Icc a b, V t =
      (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
          ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖𝓕 (fun x ↦ (fn i x : ℂ)) (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
            (∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
              ‖𝓕 (fun x ↦ (fn j x : ℂ)) (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
    have hij_eq : ∀ i j : Fin 2,
        (∫ t in Icc a b, W_ij i j t) =
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
          ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖𝓕 (fun x ↦ (fn i x : ℂ)) (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
            (∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
              ‖𝓕 (fun x ↦ (fn j x : ℂ)) (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
      intro i j
      have hprod := integrableOn_fourier_pair_prod (b := b) (hfn_int i) (hfn_two i) (hfn_int j) ha
      rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hprod
      have hswap := integral_integral_swap
        (f := fun (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) ↦
          t⁻¹ * (‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
            ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2)) hprod
      have hswap_lhs : (∫ t in Icc a b, W_ij i j t) =
          ∫ t in Icc a b, ∫ ξ : EuclideanSpace ℝ (Fin d),
            t⁻¹ * (‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        simp only [W_ij, integral_const_mul]
      have hswap_rhs : (∫ ξ : EuclideanSpace ℝ (Fin d), ∫ t in Icc a b,
            t⁻¹ * (‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2)) =
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              ∫ t in Icc a b, t⁻¹ * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2 := by
        congr 1 with ξ
        have hpull : ∀ t : ℝ,
            t⁻¹ * (‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) =
            ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              (t⁻¹ * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) := fun t ↦ by ring
        simp_rw [hpull, integral_const_mul]
      rw [hswap_lhs, hswap, hswap_rhs]
      have hξ_int : Integrable
          (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              ∫ t in Icc a b, t⁻¹ * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) := by
        refine hprod.integral_prod_right.congr (ae_of_all _ fun ξ ↦ ?_)
        have hpull : ∀ t : ℝ,
            t⁻¹ * (‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) =
            ‖𝓕 (fun x ↦ (fn i x : ℂ)) ξ‖ ^ 2 *
              (t⁻¹ * ‖𝓕 (fun x ↦ (fn j x : ℂ)) (t • ξ)‖ ^ 2) := fun t ↦ by ring
        simp_rw [hpull, integral_const_mul]
      rw [integral_polar_euclideanSpace hd hξ_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hsmul_assoc : ∀ t : ℝ, (t • (r • (ω : EuclideanSpace ℝ (Fin d)))) =
          (r * t) • (ω : EuclideanSpace ℝ (Fin d)) := by
        intro t
        rw [smul_smul, mul_comm]
      simp_rw [hsmul_assoc]
      rw [integral_Icc_mul_rescale hr hab
        (fun u : ℝ ↦ ‖𝓕 (fun x ↦ (fn j x : ℂ)) (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2)]
    rw [hV_eq_sum]
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [integral_smul,
      integral_add (f := fun t ↦ W_ij 0 0 t + W_ij 0 1 t) (g := fun t ↦ W_ij 1 0 t + W_ij 1 1 t)
        ((hij_int 0 0).add (hij_int 0 1)) ((hij_int 1 0).add (hij_int 1 1)),
      integral_add (hij_int 0 0) (hij_int 0 1),
      integral_add (hij_int 1 0) (hij_int 1 1),
      hij_eq 0 0, hij_eq 0 1, hij_eq 1 0, hij_eq 1 1]
    simp only [Fin.sum_univ_two, smul_eq_mul]
  exact hstep1.trans_eq hV_eq

end PrivateHelpers

section MainTheorems

variable {d : ℕ}

/-- **Plancherel identity in `x` (Section 2.1 of `arXiv:2111.12327`, lines 282–292)**:
for `f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` and `t > 0`,
`∫ x, f x * f (t • x - z) = ∫ ξ, 𝓕 f (t • ξ) * star (𝓕 f ξ) * 𝐞 ⟪z, ξ⟫`. -/
theorem groupActionCorr_eq_integral_fourier
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin d)) :
    (groupActionCorr f t z : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (fun x ↦ (f x : ℂ)) (t • ξ) *
          star (𝓕 (fun x ↦ (f x : ℂ)) ξ) *
          (𝐞 ⟪z, ξ⟫ : ℂ) :=
  corr_memLp_eq_integral_fourier f.integrable (f.memLp 2) ht z

/-- **Plancherel identity in `z` (Section 2.1 of `arXiv:2111.12327`, lines 303–309)**:
for `f₁, f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` and `t > 0`,
`∫ z, groupActionCorr f₁ t z * groupActionCorr f₂ t z =
  ∫ ξ, 𝓕 f₁ (t • ξ) * star (𝓕 f₁ ξ) * 𝓕 f₂ (-t • ξ) * star (𝓕 f₂ (-ξ))`. -/
theorem integral_prod_groupActionCorr_eq
    (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {t : ℝ} (ht : 0 < t) :
    ((∫ z : EuclideanSpace ℝ (Fin d),
        groupActionCorr f₁ t z * groupActionCorr f₂ t z : ℝ) : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (fun x ↦ (f₁ x : ℂ)) (t • ξ) *
          star (𝓕 (fun x ↦ (f₁ x : ℂ)) ξ) *
          𝓕 (fun x ↦ (f₂ x : ℂ)) (-(t • ξ)) *
          star (𝓕 (fun x ↦ (f₂ x : ℂ)) (-ξ)) :=
  integral_prod_corr_memLp_eq f₁.integrable (f₁.memLp 2) f₂.integrable (f₂.memLp 2) ht

/-- **Proposition 2.3 (`arXiv:2111.12327`, lines 265–331)**: for nonnegative Schwartz functions
`f₁, f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)` (`1 ≤ d`), `0 < a ≤ b`, and `0 ≤ φ t z ≤ 1`,
`∫ t in Icc a b, t⁻¹ * ∫ z, φ t z * groupActionCorr f₁ t z * groupActionCorr f₂ t z` is bounded by
`(1 / 4) * ∑ i, ∑ j, ∫ r in Ioi 0, r ^ (d - 1) * ∫ ω, |𝓕 fᵢ (r • ω)| ^ 2 *
  ∫ u in Icc (r * a) (r * b), u⁻¹ * |𝓕 fⱼ (u • ω)| ^ 2`. -/
theorem proposition_2_3_bound (hd : 1 ≤ d)
    (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ₀ : ∀ t z, 0 ≤ φ t z) (hφ₁ : ∀ t z, φ t z ≤ 1) :
    ∫ t in Icc a b, t⁻¹ * ∫ z, φ t z * groupActionCorr f₁ t z * groupActionCorr f₂ t z ≤
      (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
          ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ‖𝓕 (fun x ↦ ((![f₁, f₂] i : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) x : ℂ))
              (r • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2 *
            (∫ u : ℝ in Icc (r * a) (r * b), u⁻¹ *
              ‖𝓕 (fun x ↦ ((![f₁, f₂] j : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) x : ℂ))
                (u • (ω : EuclideanSpace ℝ (Fin d)))‖ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
  proposition_2_3_bound_of_memLp hd f₁.integrable (f₁.memLp 2) hf₁
    f₂.integrable (f₂.memLp 2) hf₂ ha hab φ hφ₀ hφ₁

end MainTheorems

end Papers.arxiv_2111_12327
