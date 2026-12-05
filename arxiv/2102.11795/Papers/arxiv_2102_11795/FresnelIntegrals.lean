module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.FresnelSector
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shifted and Full-Line Fresnel Integrals

This module extends the half-line Fresnel contour rotation theorems from `FresnelSector` to
quadratic phase factors $e^{ia(y - y_1)^2}$ with $a > 0$ and $y_1 \in \mathbb{R}$, both on the
positive half-line $(0, \infty)$ (`Corollary 2.2`) and on the full real line $\mathbb{R}$
(`Corollary 2.3`), and establishes sector-shift containment lemmas used in the Green's function
initial-value and continuous-dependence proofs.

## Main declarations

* `Papers.«arxiv-2102.11795».fresnelHalfLine_quadShift_tendsto_of_expNormBound`: Corollary 2.2 (i)
  for $\lim_{\varepsilon \to 0^+} \int_0^\infty e^{-\varepsilon(y-y_0)^2} e^{ia(y-y_1)^2} f(y)\,dy$.
* `Papers.«arxiv-2102.11795».fresnelHalfLine_quadShift_tendsto_of_expImBound`: Corollary 2.2 (ii)
  for $\lim_{R \to \infty} \int_0^R e^{ia(y-y_1)^2} f(y)\,dy$.
* `Papers.«arxiv-2102.11795».fresnelReal_quadShift_tendsto_of_expNormBound`: Corollary 2.3 (i)
  for $\lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} e^{-\varepsilon(y-y_0)^2} e^{ia(y-y_1)^2}
  f(y)\,dy$.
* `Papers.«arxiv-2102.11795».fresnelReal_quadShift_tendsto_of_expImBound`: Corollary 2.3 (ii)
  for $\lim_{R_1, R_2 \to \infty} \int_{-R_1}^{R_2} e^{ia(y-y_1)^2} f(y)\,dy$.
* `Papers.«arxiv-2102.11795».add_sectorPlus_mem_sectorPlus`,
  `Papers.«arxiv-2102.11795».sub_sectorPlus_mem_doubleSector`,
  `Papers.«arxiv-2102.11795».exists_doubleSector_shift_subset`: Sector-shift containment lemmas.

## Source correspondence

* `cor_Fresnel_integral` (`main.tex:279-303`):
  `fresnelHalfLine_quadShift_tendsto_of_expNormBound` and
  `fresnelHalfLine_quadShift_tendsto_of_expImBound`.
* Corollary 2.3 (`main.tex:344-371`):
  `fresnelReal_quadShift_tendsto_of_expNormBound` and
  `fresnelReal_quadShift_tendsto_of_expImBound`.

Note: In the proof of Corollary 2.2, the rescaled auxiliary function
$g(z) = e^{i(-2z\sqrt{a}y_1 + a y_1^2)} f(z / \sqrt{a})$ is naturally holomorphic on the
rescaled open domain $\sqrt{a}\,\Omega \supseteq S_\alpha^+$ rather than on $\Omega$ itself.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

private lemma re_I_mul_scaleShift (s y₁ : ℝ) (z : ℂ) :
    (Complex.I * (-2 * z * (s : ℂ) * (y₁ : ℂ) + ((s ^ 2 : ℝ) : ℂ) * (y₁ : ℂ) ^ 2)).re =
      2 * z.im * s * y₁ := by
  simp only [sq, mul_re, add_re, neg_re, mul_im, add_im, neg_im,
    I_re, I_im, ofReal_re, ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

private lemma exp_I_mul_sq_mul_scaleShift {s : ℝ} (hs : s ≠ 0) (y₁ : ℝ) (z : ℂ) :
    Complex.exp (Complex.I * z ^ 2) *
        Complex.exp (Complex.I * (-2 * z * (s : ℂ) * (y₁ : ℂ) + ((s ^ 2 : ℝ) : ℂ) * (y₁ : ℂ) ^ 2)) =
      Complex.exp (Complex.I * ((s ^ 2 : ℝ) : ℂ) * (z / (s : ℂ) - (y₁ : ℂ)) ^ 2) := by
  rw [← Complex.exp_add]
  congr 1
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  push_cast
  field_simp [hsc]
  ring

private lemma preimage_mulRight_Ioi {s : ℝ} (hs : 0 < s) :
    (fun y : ℝ => y * s) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
  ext y
  simp only [mem_preimage, mem_Ioi]
  exact mul_pos_iff_of_pos_right hs

private lemma integrableOn_mul_right_Ioi_iff {s : ℝ} (hs : 0 < s) (h : ℝ → ℂ) :
    IntegrableOn (fun y : ℝ => h (y * s)) (Ioi 0) ↔ IntegrableOn h (Ioi 0) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulRight₀ s hs.ne'
  have hmap : Measure.map (⇑e) volume = ENNReal.ofReal s⁻¹ • volume := by
    have heq : (⇑e : ℝ → ℝ) = (s • ·) := funext fun y => mul_comm y s
    rw [heq, Measure.map_addHaar_smul volume hs.ne']
    simp [abs_of_pos hs]
  have hpre : e ⁻¹' Ioi (0 : ℝ) = Ioi 0 := preimage_mulRight_Ioi hs
  have hiff := integrableOn_map_equiv (μ := volume) (f := h) (s := Ioi (0 : ℝ)) e
  rw [hmap, hpre] at hiff
  constructor
  · intro hh
    have hsmul : IntegrableOn h (Ioi 0) (ENNReal.ofReal s⁻¹ • volume) := hiff.mpr hh
    have hpos : ENNReal.ofReal s⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hs)).ne'
    have hfin : ENNReal.ofReal s⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [IntegrableOn, Measure.restrict_smul] at hsmul
    exact (MeasureTheory.integrable_smul_measure hpos hfin).mp hsmul
  · intro hh
    have hsmul : IntegrableOn h (Ioi 0) (ENNReal.ofReal s⁻¹ • volume) := by
      simpa [IntegrableOn, Measure.restrict_smul] using hh.smul_measure ENNReal.ofReal_ne_top
    exact hiff.mp hsmul

private lemma integral_mul_right_Ioi {s : ℝ} (hs : 0 < s) (h : ℝ → ℂ) :
    ∫ y in Ioi (0 : ℝ), h (y * s) = ((s⁻¹ : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), h x := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulRight₀ s hs.ne'
  have hmap : Measure.map (⇑e) volume = ENNReal.ofReal s⁻¹ • volume := by
    have heq : (⇑e : ℝ → ℝ) = (s • ·) := funext fun y => mul_comm y s
    rw [heq, Measure.map_addHaar_smul volume hs.ne']
    simp [abs_of_pos hs]
  have hpre : e ⁻¹' Ioi (0 : ℝ) = Ioi 0 := preimage_mulRight_Ioi hs
  have h1 := setIntegral_map_equiv (μ := volume) (f := h) (s := Ioi (0 : ℝ)) e
  rw [hmap, hpre, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), Complex.real_smul] at h1
  exact h1.symm

/-- **Corollary 2.2 (i)** (`cor_Fresnel_integral`, `Eq_Fresnel_integralcc`):
For $a > 0$, $y_1 \in \mathbb{R}$, and $f$ holomorphic on an open set $\Omega \supseteq S_\alpha^+$
($\alpha \in (0, \pi/2)$) with $|f(z)| \le A e^{B|z|}$ on $S_\alpha^+$, the shifted half-line
Fresnel integral converges as $\varepsilon \to 0^+$ to the rotated contour integral along
$y e^{i\alpha}$, with both integrands absolutely integrable. -/
theorem fresnelHalfLine_quadShift_tendsto_of_expNormBound {Ω : Set ℂ} {f : ℂ → ℂ}
    {a y₁ α A B : ℝ} (ha : 0 < a) (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    (hS : sectorPlus α ⊆ Ω) (hf : DifferentiableOn ℂ f Ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ sectorPlus α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) (y₀ : ℝ) :
    (∀ ε : ℝ, 0 < ε → IntegrableOn (fun y : ℝ =>
      Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (Ioi 0)) ∧
    IntegrableOn (fun y : ℝ =>
      Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) ∧
    Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
        Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
  let s : ℝ := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hs_sq : s ^ 2 = a := Real.sq_sqrt ha.le
  let Ω' : Set ℂ := (fun z : ℂ => z / (s : ℂ)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.div_const _)
  have hS' : sectorPlus α ⊆ Ω' := fun z hz =>
    hS (by
      simpa [div_eq_inv_mul, Complex.real_smul] using smul_pos_mem_sectorPlus (inv_pos.mpr hs) hz)
  let g : ℂ → ℂ := fun z =>
    Complex.exp (Complex.I * (-2 * z * (s : ℂ) * (y₁ : ℂ) + (a : ℂ) * (y₁ : ℂ) ^ 2)) *
      f (z / (s : ℂ))
  have hg_holo : DifferentiableOn ℂ g Ω' := by
    have hf' : DifferentiableOn ℂ (fun z : ℂ => f (z / (s : ℂ))) Ω' :=
      hf.comp (differentiable_id.div_const _).differentiableOn fun z hz => hz
    have he' : Differentiable ℂ (fun z : ℂ =>
        Complex.exp (Complex.I * (-2 * z * (s : ℂ) * (y₁ : ℂ) + (a : ℂ) * (y₁ : ℂ) ^ 2))) :=
      Complex.differentiable_exp.comp
        (differentiable_const _ |>.mul
          ((((differentiable_const _ |>.mul differentiable_id).mul (differentiable_const _)).mul
            (differentiable_const _)).add (differentiable_const _)))
    exact he'.differentiableOn.mul hf'
  have hg_bound : ∀ z ∈ sectorPlus α,
      ‖g z‖ ≤ A * Real.exp ((2 * s * |y₁| + B / s) * ‖z‖) := by
    intro z hz
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, ← hs_sq, re_I_mul_scaleShift]
    have hz_div : z / (s : ℂ) ∈ sectorPlus α := by
      simpa [div_eq_inv_mul, Complex.real_smul] using smul_pos_mem_sectorPlus (inv_pos.mpr hs) hz
    have hfb := hbound _ hz_div
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le] at hfb
    have him_le : 2 * z.im * s * y₁ ≤ 2 * s * |y₁| * ‖z‖ := by
      have h1 : z.im * y₁ ≤ |z.im| * |y₁| :=
        (le_abs_self _).trans (by rw [abs_mul])
      have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h3 : |z.im| * |y₁| ≤ ‖z‖ * |y₁| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      have h4 : 2 * s * (z.im * y₁) ≤ 2 * s * (‖z‖ * |y₁|) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      linarith
    calc
      Real.exp (2 * z.im * s * y₁) * ‖f (z / (s : ℂ))‖
        ≤ Real.exp (2 * z.im * s * y₁) * (A * Real.exp (B * (‖z‖ / s))) := by gcongr
      _ = A * (Real.exp (2 * z.im * s * y₁) * Real.exp (B * (‖z‖ / s))) := by ring
      _ = A * Real.exp (2 * z.im * s * y₁ + B * (‖z‖ / s)) := by rw [← Real.exp_add]
      _ ≤ A * Real.exp ((2 * s * |y₁| + B / s) * ‖z‖) := by
          gcongr
          linarith [show B * (‖z‖ / s) = (B / s) * ‖z‖ by ring]
  have hB' : 0 ≤ 2 * s * |y₁| + B / s := by positivity
  obtain ⟨hint1, hint2, hlim⟩ :=
    fresnelHalfLine_tendsto_of_expNormBound hΩ' hα₀ hαπ hS' hg_holo hA hB' hg_bound (s * y₀)
  have hpt_real : ∀ (ε y : ℝ),
      Complex.exp (-((ε / a : ℝ) : ℂ) * (((y * s : ℝ) : ℂ) - ((s * y₀ : ℝ) : ℂ)) ^ 2) *
        (Complex.exp (Complex.I * ((y * s : ℝ) : ℂ) ^ 2) * g ((y * s : ℝ) : ℂ)) =
      Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (y₀ : ℂ)) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - (y₁ : ℂ)) ^ 2) * f y := by
    intro ε y
    dsimp only [g]
    have h1 : Complex.exp (Complex.I * ((y * s : ℝ) : ℂ) ^ 2) *
        Complex.exp (Complex.I * (-2 * ((y * s : ℝ) : ℂ) * (s : ℂ) * (y₁ : ℂ) +
          (a : ℂ) * (y₁ : ℂ) ^ 2)) =
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - (y₁ : ℂ)) ^ 2) := by
      have hid := exp_I_mul_sq_mul_scaleShift hs.ne' y₁ ((y * s : ℝ) : ℂ)
      rw [hs_sq] at hid
      have hdiv : ((y * s : ℝ) : ℂ) / (s : ℂ) = (y : ℂ) := by
        push_cast
        exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')
      rwa [hdiv] at hid
    have hdiv2 : ((y * s : ℝ) : ℂ) / (s : ℂ) = (y : ℂ) := by
      push_cast
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')
    have h2 : (-((ε / a : ℝ) : ℂ) * (((y * s : ℝ) : ℂ) - ((s * y₀ : ℝ) : ℂ)) ^ 2) =
        (-((ε : ℝ) : ℂ) * ((y : ℂ) - (y₀ : ℂ)) ^ 2) := by
      rw [← hs_sq]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    calc
      Complex.exp (-((ε / a : ℝ) : ℂ) * (((y * s : ℝ) : ℂ) - ((s * y₀ : ℝ) : ℂ)) ^ 2) *
          (Complex.exp (Complex.I * ((y * s : ℝ) : ℂ) ^ 2) *
            (Complex.exp (Complex.I * (-2 * ((y * s : ℝ) : ℂ) * (s : ℂ) * (y₁ : ℂ) +
              (a : ℂ) * (y₁ : ℂ) ^ 2)) * f (((y * s : ℝ) : ℂ) / (s : ℂ))))
        = Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (y₀ : ℂ)) ^ 2) *
            ((Complex.exp (Complex.I * ((y * s : ℝ) : ℂ) ^ 2) *
              Complex.exp (Complex.I * (-2 * ((y * s : ℝ) : ℂ) * (s : ℂ) * (y₁ : ℂ) +
                (a : ℂ) * (y₁ : ℂ) ^ 2))) * f y) := by
          rw [h2, hdiv2, mul_assoc (Complex.exp (Complex.I * ((y * s : ℝ) : ℂ) ^ 2))]
      _ = Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - (y₀ : ℂ)) ^ 2) *
            Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - (y₁ : ℂ)) ^ 2) * f y := by
          rw [h1]; ring
  have hpt_ray : ∀ y : ℝ,
      Complex.exp (Complex.I * (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        g (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α)) =
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    intro y
    dsimp only [g]
    rw [← mul_assoc]
    have hid :=
      exp_I_mul_sq_mul_scaleShift hs.ne' y₁ (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α))
    rw [hs_sq] at hid
    have hdiv : (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α)) / (s : ℂ) =
        (y : ℂ) * Complex.exp (Complex.I * α) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    rw [hdiv] at hid
    rw [hid, hdiv]
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    have hi := (integrableOn_mul_right_Ioi_iff hs _).mpr (hint1 (ε / a) (div_pos hε ha))
    refine hi.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simpa [mul_assoc] using hpt_real ε y
  · have hi := (integrableOn_mul_right_Ioi_iff hs _).mpr hint2
    exact hi.congr_fun (fun y _ => hpt_ray y) measurableSet_Ioi
  · have hscale_eps : Tendsto (fun ε : ℝ => ε / a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuous_id.div_const a).tendsto 0 |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact div_pos hε ha
    have hlim' := (hlim.comp hscale_eps).const_mul ((s⁻¹ : ℝ) : ℂ)
    have hlim_lhs : Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
        Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
        (𝓝[>] 0)
        (𝓝 (((s⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * α) * ∫ x in Ioi (0 : ℝ),
          Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
            g ((x : ℂ) * Complex.exp (Complex.I * α))))) := by
      refine hlim'.congr fun ε => ?_
      dsimp only [Function.comp_def]
      rw [← integral_mul_right_Ioi hs]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      simpa [mul_assoc] using hpt_real ε y
    have hrhs_eq : ((s⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * α) * ∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          g ((x : ℂ) * Complex.exp (Complex.I * α))) =
        Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
      have hint_eq : ((s⁻¹ : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
          Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
            g ((x : ℂ) * Complex.exp (Complex.I * α)) =
          ∫ y in Ioi (0 : ℝ),
            Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
              f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
        rw [← integral_mul_right_Ioi hs]
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ => hpt_ray y
      calc
        ((s⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * α) * ∫ x in Ioi (0 : ℝ),
            Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
              g ((x : ℂ) * Complex.exp (Complex.I * α)))
          = Complex.exp (Complex.I * α) * (((s⁻¹ : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
              Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
                g ((x : ℂ) * Complex.exp (Complex.I * α))) := by ring
        _ = Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
              Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
                f ((y : ℂ) * Complex.exp (Complex.I * α)) := by rw [hint_eq]
    rwa [hrhs_eq] at hlim_lhs

/-- **Corollary 2.2 (ii)** (`cor_Fresnel_integral`, `Eq_Fresnel_integral_Im22cc`):
For $a > 0$, $y_1 \in \mathbb{R}$, and $f$ holomorphic on an open set $\Omega \supseteq S_\alpha^+$
($\alpha \in (0, \pi/2)$) with $|f(z)| \le A e^{B \mathrm{Im}(z)}$ on $S_\alpha^+$, the
improper shifted half-line Fresnel integral converges as $R \to \infty$ to the rotated contour
integral along $y e^{i\alpha}$. -/
theorem fresnelHalfLine_quadShift_tendsto_of_expImBound {Ω : Set ℂ} {f : ℂ → ℂ}
    {a y₁ α A B : ℝ} (ha : 0 < a) (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    (hS : sectorPlus α ⊆ Ω) (hf : DifferentiableOn ℂ f Ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ sectorPlus α, ‖f z‖ ≤ A * Real.exp (B * z.im)) :
    (∀ R : ℝ, 0 < R → IntervalIntegrable
      (fun y : ℝ => Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y) volume 0 R) ∧
    IntegrableOn (fun y : ℝ =>
      Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) (Ioi 0) ∧
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R,
        Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      atTop
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
  let s : ℝ := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hs_sq : s ^ 2 = a := Real.sq_sqrt ha.le
  let Ω' : Set ℂ := (fun z : ℂ => z / (s : ℂ)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_id.div_const _)
  have hS' : sectorPlus α ⊆ Ω' := fun z hz =>
    hS (by
      simpa [div_eq_inv_mul, Complex.real_smul] using smul_pos_mem_sectorPlus (inv_pos.mpr hs) hz)
  let g : ℂ → ℂ := fun z =>
    Complex.exp (Complex.I * (-2 * z * (s : ℂ) * (y₁ : ℂ) + (a : ℂ) * (y₁ : ℂ) ^ 2)) *
      f (z / (s : ℂ))
  have hg_holo : DifferentiableOn ℂ g Ω' := by
    have hf' : DifferentiableOn ℂ (fun z : ℂ => f (z / (s : ℂ))) Ω' :=
      hf.comp (differentiable_id.div_const _).differentiableOn fun z hz => hz
    have he' : Differentiable ℂ (fun z : ℂ =>
        Complex.exp (Complex.I * (-2 * z * (s : ℂ) * (y₁ : ℂ) + (a : ℂ) * (y₁ : ℂ) ^ 2))) :=
      Complex.differentiable_exp.comp
        (differentiable_const _ |>.mul
          ((((differentiable_const _ |>.mul differentiable_id).mul (differentiable_const _)).mul
            (differentiable_const _)).add (differentiable_const _)))
    exact he'.differentiableOn.mul hf'
  have hg_bound : ∀ z ∈ sectorPlus α,
      ‖g z‖ ≤ A * Real.exp ((2 * s * |y₁| + B / s) * z.im) := by
    intro z hz
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, ← hs_sq, re_I_mul_scaleShift]
    have hz_div : z / (s : ℂ) ∈ sectorPlus α := by
      simpa [div_eq_inv_mul, Complex.real_smul] using smul_pos_mem_sectorPlus (inv_pos.mpr hs) hz
    have hfb := hbound _ hz_div
    have him_div : (z / (s : ℂ)).im = z.im / s := by
      rw [Complex.div_ofReal_im]
    rw [him_div] at hfb
    have hzim : 0 ≤ z.im := ((mem_sectorPlus_iff_re_im hα₀.le hαπ).mp hz).2.1
    have him_le : 2 * z.im * s * y₁ ≤ 2 * s * |y₁| * z.im := by
      have h1 : z.im * y₁ ≤ z.im * |y₁| :=
        mul_le_mul_of_nonneg_left (le_abs_self y₁) hzim
      have h2 : 2 * s * (z.im * y₁) ≤ 2 * s * (z.im * |y₁|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    calc
      Real.exp (2 * z.im * s * y₁) * ‖f (z / (s : ℂ))‖
        ≤ Real.exp (2 * z.im * s * y₁) * (A * Real.exp (B * (z.im / s))) := by gcongr
      _ = A * (Real.exp (2 * z.im * s * y₁) * Real.exp (B * (z.im / s))) := by ring
      _ = A * Real.exp (2 * z.im * s * y₁ + B * (z.im / s)) := by rw [← Real.exp_add]
      _ ≤ A * Real.exp ((2 * s * |y₁| + B / s) * z.im) := by
          gcongr
          linarith [show B * (z.im / s) = (B / s) * z.im by ring]
  have hB' : 0 ≤ 2 * s * |y₁| + B / s := by positivity
  obtain ⟨_, hint2, hlim⟩ :=
    fresnelHalfLine_tendsto_of_expImBound hΩ' hα₀ hαπ hS' hg_holo hA hB' hg_bound
  have hpt_real : ∀ y : ℝ,
      Complex.exp (Complex.I * ((y * s : ℝ) : ℂ) ^ 2) * g ((y * s : ℝ) : ℂ) =
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - (y₁ : ℂ)) ^ 2) * f y := by
    intro y
    dsimp only [g]
    rw [← mul_assoc]
    have hid := exp_I_mul_sq_mul_scaleShift hs.ne' y₁ ((y * s : ℝ) : ℂ)
    rw [hs_sq] at hid
    have hdiv : ((y * s : ℝ) : ℂ) / (s : ℂ) = (y : ℂ) := by
      push_cast
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')
    rw [hdiv] at hid
    rw [hid, hdiv]
  have hpt_ray : ∀ y : ℝ,
      Complex.exp (Complex.I * (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
        g (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α)) =
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    intro y
    dsimp only [g]
    rw [← mul_assoc]
    have hid :=
      exp_I_mul_sq_mul_scaleShift hs.ne' y₁ (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α))
    rw [hs_sq] at hid
    have hdiv : (((y * s : ℝ) : ℂ) * Complex.exp (Complex.I * α)) / (s : ℂ) =
        (y : ℂ) * Complex.exp (Complex.I * α) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    rw [hdiv] at hid
    rw [hid, hdiv]
  have hint_seg : ∀ R : ℝ, 0 < R → IntervalIntegrable
      (fun y : ℝ => Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y) volume 0 R := by
    intro R hR
    have hcont : ContinuousOn (fun y : ℝ => Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
        (Icc 0 R) := by
      have hf' : ContinuousOn (fun y : ℝ => f y) (Icc 0 R) :=
        hf.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy =>
          hS (ofReal_nonneg_mem_sectorPlus hα₀.le hy.1)
      have he' : Continuous (fun y : ℝ =>
          Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - (y₁ : ℂ)) ^ 2)) :=
        Complex.continuous_exp.comp
          (continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).pow 2))
      exact he'.continuousOn.mul hf'
    exact hcont.intervalIntegrable_of_Icc hR.le
  refine ⟨hint_seg, ?_, ?_⟩
  · have hi := (integrableOn_mul_right_Ioi_iff hs _).mpr hint2
    exact hi.congr_fun (fun y _ => hpt_ray y) measurableSet_Ioi
  · have hR_tendsto : Tendsto (fun R : ℝ => R * s) atTop atTop :=
      Tendsto.atTop_mul_const hs tendsto_id
    have hlim' := (hlim.comp hR_tendsto).const_mul ((s⁻¹ : ℝ) : ℂ)
    have hlim_lhs : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R,
        Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
        atTop
        (𝓝 (((s⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * α) * ∫ x in Ioi (0 : ℝ),
          Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
            g ((x : ℂ) * Complex.exp (Complex.I * α))))) := by
      refine hlim'.congr fun R => ?_
      dsimp only [Function.comp_def]
      have hcomp := intervalIntegral.integral_comp_mul_right
        (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ) ^ 2) * g x) hs.ne' (a := (0 : ℝ)) (b := R)
      rw [zero_mul, Complex.real_smul] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun y _ => hpt_real y
    have hrhs_eq : ((s⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * α) * ∫ x in Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
          g ((x : ℂ) * Complex.exp (Complex.I * α))) =
        Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
      have hint_eq : ((s⁻¹ : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
          Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
            g ((x : ℂ) * Complex.exp (Complex.I * α)) =
          ∫ y in Ioi (0 : ℝ),
            Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
              f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
        rw [← integral_mul_right_Ioi hs]
        exact setIntegral_congr_fun measurableSet_Ioi fun y _ => hpt_ray y
      calc
        ((s⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * α) * ∫ x in Ioi (0 : ℝ),
            Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
              g ((x : ℂ) * Complex.exp (Complex.I * α)))
          = Complex.exp (Complex.I * α) * (((s⁻¹ : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ),
              Complex.exp (Complex.I * ((x : ℂ) * Complex.exp (Complex.I * α)) ^ 2) *
                g ((x : ℂ) * Complex.exp (Complex.I * α))) := by ring
        _ = Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
              Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
                f ((y : ℂ) * Complex.exp (Complex.I * α)) := by rw [hint_eq]
    rwa [hrhs_eq] at hlim_lhs

private lemma integrableOn_Iic_iff_neg (h : ℝ → ℂ) :
    IntegrableOn h (Iic (0 : ℝ)) ↔ IntegrableOn (fun y : ℝ => h (-y)) (Ioi 0) := by
  rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hpre : e ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
    ext y; simp [e]
  have hmap : Measure.map (⇑e) volume = volume := Measure.map_neg_eq_self volume
  have hiff := integrableOn_map_equiv (μ := volume) (f := h) (s := Iio (0 : ℝ)) e
  rw [hmap, hpre] at hiff
  exact hiff

private lemma integral_Iic_eq_integral_Ioi_neg (h : ℝ → ℂ) :
    ∫ y in Iic (0 : ℝ), h y = ∫ y in Ioi (0 : ℝ), h (-y) := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.neg ℝ
  have hpre : e ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
    ext y; simp [e]
  have hmap : Measure.map (⇑e) volume = volume := Measure.map_neg_eq_self volume
  have h1 := setIntegral_map_equiv (μ := volume) (f := h) (s := Iio (0 : ℝ)) e
  rw [hmap, hpre] at h1
  exact h1

/-- **Corollary 2.3 (i)** (`cor_Fresnel_integral_R`, `Eq_Fresnel_integral_R-`):
For $a > 0$, $y_1 \in \mathbb{R}$, and $f$ holomorphic on an open set $\Omega \supseteq S_\alpha$
($\alpha \in (0, \pi/2)$) with $|f(z)| \le A e^{B|z|}$ on $S_\alpha$, the Gaussian-regularized
full-line Fresnel integral converges as $\varepsilon \to 0^+$ to the rotated contour integral
along $y e^{i\alpha}$, with both integrands absolutely integrable. -/
theorem fresnelReal_quadShift_tendsto_of_expNormBound {Ω : Set ℂ} {f : ℂ → ℂ}
    {a y₁ α A B : ℝ} (ha : 0 < a) (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    (hS : doubleSector α ⊆ Ω) (hf : DifferentiableOn ℂ f Ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)) (y₀ : ℝ) :
    (∀ ε : ℝ, 0 < ε → Integrable (fun y : ℝ =>
      Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)) ∧
    Integrable (fun y : ℝ =>
      Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) ∧
    Tendsto (fun ε : ℝ => ∫ y : ℝ,
        Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y : ℝ,
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
  have hS_pos : sectorPlus α ⊆ Ω := (sectorPlus_subset_doubleSector α).trans hS
  have hb_pos : ∀ z ∈ sectorPlus α, ‖f z‖ ≤ A * Real.exp (B * ‖z‖) :=
    fun z hz => hbound z (sectorPlus_subset_doubleSector α hz)
  obtain ⟨hint1_p, hint2_p, hlim_p⟩ :=
    fresnelHalfLine_quadShift_tendsto_of_expNormBound ha hΩ hα₀ hαπ hS_pos hf hA hB hb_pos y₀
  let Ω_neg : Set ℂ := (fun z : ℂ => -z) ⁻¹' Ω
  have hΩ_neg : IsOpen Ω_neg := hΩ.preimage continuous_neg
  have hS_neg : sectorPlus α ⊆ Ω_neg := fun z hz =>
    hS (neg_mem_doubleSector (sectorPlus_subset_doubleSector α hz))
  let f_neg : ℂ → ℂ := fun z => f (-z)
  have hf_neg : DifferentiableOn ℂ f_neg Ω_neg :=
    hf.comp differentiable_neg.differentiableOn fun z hz => hz
  have hb_neg : ∀ z ∈ sectorPlus α, ‖f_neg z‖ ≤ A * Real.exp (B * ‖z‖) := by
    intro z hz
    simpa [f_neg] using hbound (-z) (neg_mem_doubleSector (sectorPlus_subset_doubleSector α hz))
  obtain ⟨hint1_n, hint2_n, hlim_n⟩ :=
    fresnelHalfLine_quadShift_tendsto_of_expNormBound (y₁ := -y₁) ha hΩ_neg hα₀ hαπ hS_neg hf_neg
      hA hB hb_neg (-y₀)
  have hrefl_real : ∀ (ε y : ℝ),
      Complex.exp (-((ε : ℝ) : ℂ) * (((-y : ℝ) : ℂ) - (y₀ : ℂ)) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * (((-y : ℝ) : ℂ) - (y₁ : ℂ)) ^ 2) * f ((-y : ℝ) : ℂ) =
      Complex.exp (-((ε : ℝ) : ℂ) * ((y : ℂ) - ((-y₀ : ℝ) : ℂ)) ^ 2) *
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - ((-y₁ : ℝ) : ℂ)) ^ 2) * f_neg y := by
    intro ε y
    dsimp only [f_neg]
    push_cast
    congr 1
    congr 1 <;> congr 2 <;> ring
  have hrefl_ray : ∀ y : ℝ,
      Complex.exp (Complex.I * (a : ℂ) * (((-y : ℝ) : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f (((-y : ℝ) : ℂ) * Complex.exp (Complex.I * α)) =
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * α) - (-y₁ : ℝ)) ^ 2) *
        f_neg ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    intro y
    dsimp only [f_neg]
    push_cast
    congr 1
    · congr 2; ring
    · congr 1; ring
  have hint_real : ∀ ε : ℝ, 0 < ε → Integrable (fun y : ℝ =>
      Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y) := by
    intro ε hε
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ (hint1_p ε hε)
    rw [integrableOn_Iic_iff_neg]
    exact (hint1_n ε hε).congr_fun (fun y _ => (hrefl_real ε y).symm) measurableSet_Ioi
  have hint_ray : Integrable (fun y : ℝ =>
      Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ hint2_p
    rw [integrableOn_Iic_iff_neg]
    exact hint2_n.congr_fun (fun y _ => (hrefl_ray y).symm) measurableSet_Ioi
  refine ⟨hint_real, hint_ray, ?_⟩
  have hlim_n' : Tendsto (fun ε : ℝ => ∫ y in Iic (0 : ℝ),
      Complex.exp (-ε * (y - y₀) ^ 2) * Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Iic (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
    rw [integral_Iic_eq_integral_Ioi_neg]
    refine (hlim_n.congr fun ε => ?_).trans ?_
    · rw [integral_Iic_eq_integral_Ioi_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ => (hrefl_real ε y).symm
    · rw [setIntegral_congr_fun measurableSet_Ioi fun y _ => hrefl_ray y]
  have hsum := hlim_n'.add hlim_p
  have hrhs_sum : (Complex.exp (Complex.I * α) * ∫ y in Iic (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α))) +
      Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)) =
      Complex.exp (Complex.I * α) * ∫ y : ℝ,
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    have hsplit : ∫ y : ℝ,
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α)) =
        (∫ y in Iic (0 : ℝ),
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α))) +
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_ray.integrableOn hint_ray.integrableOn, Iic_union_Ioi, setIntegral_univ]
    simp [hsplit, mul_add]
  rw [hrhs_sum] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_real ε hε).integrableOn (hint_real ε hε).integrableOn, Iic_union_Ioi, setIntegral_univ]

/-- **Corollary 2.3 (ii)** (`cor_Fresnel_integral_R`, `Eq_Fresnel_integral_Im-`):
For $a > 0$, $y_1 \in \mathbb{R}$, and $f$ holomorphic on an open set $\Omega \supseteq S_\alpha$
($\alpha \in (0, \pi/2)$) with $|f(z)| \le A e^{B |\mathrm{Im}(z)|}$ on $S_\alpha$, the
improper full-line Fresnel integral $\int_{-R_1}^{R_2} e^{ia(y - y_1)^2} f(y)\,dy$ converges as
$R_1, R_2 \to \infty$ to the rotated contour integral along $y e^{i\alpha}$. -/
theorem fresnelReal_quadShift_tendsto_of_expImBound {Ω : Set ℂ} {f : ℂ → ℂ}
    {a y₁ α A B : ℝ} (ha : 0 < a) (hΩ : IsOpen Ω) (hα₀ : 0 < α) (hαπ : α < Real.pi / 2)
    (hS : doubleSector α ⊆ Ω) (hf : DifferentiableOn ℂ f Ω) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ doubleSector α, ‖f z‖ ≤ A * Real.exp (B * |z.im|)) :
    (∀ R₁ R₂ : ℝ, IntervalIntegrable
      (fun y : ℝ => Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y) volume (-R₁) R₂) ∧
    Integrable (fun y : ℝ =>
      Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) ∧
    Tendsto (fun p : ℝ × ℝ => ∫ y in (-p.1)..p.2,
        Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (atTop ×ˢ atTop)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y : ℝ,
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
  have hS_pos : sectorPlus α ⊆ Ω := (sectorPlus_subset_doubleSector α).trans hS
  have hb_pos : ∀ z ∈ sectorPlus α, ‖f z‖ ≤ A * Real.exp (B * z.im) := by
    intro z hz
    have hzim : 0 ≤ z.im := ((mem_sectorPlus_iff_re_im hα₀.le hαπ).mp hz).2.1
    simpa [abs_of_nonneg hzim] using hbound z (sectorPlus_subset_doubleSector α hz)
  obtain ⟨_, hint2_p, hlim_p⟩ :=
    fresnelHalfLine_quadShift_tendsto_of_expImBound ha hΩ hα₀ hαπ hS_pos hf hA hB hb_pos
  let Ω_neg : Set ℂ := (fun z : ℂ => -z) ⁻¹' Ω
  have hΩ_neg : IsOpen Ω_neg := hΩ.preimage continuous_neg
  have hS_neg : sectorPlus α ⊆ Ω_neg := fun z hz =>
    hS (neg_mem_doubleSector (sectorPlus_subset_doubleSector α hz))
  let f_neg : ℂ → ℂ := fun z => f (-z)
  have hf_neg : DifferentiableOn ℂ f_neg Ω_neg :=
    hf.comp differentiable_neg.differentiableOn fun z hz => hz
  have hb_neg : ∀ z ∈ sectorPlus α, ‖f_neg z‖ ≤ A * Real.exp (B * z.im) := by
    intro z hz
    have hzim : 0 ≤ z.im := ((mem_sectorPlus_iff_re_im hα₀.le hαπ).mp hz).2.1
    have h := hbound (-z) (neg_mem_doubleSector (sectorPlus_subset_doubleSector α hz))
    simpa [f_neg, abs_of_nonneg hzim] using h
  obtain ⟨_, hint2_n, hlim_n⟩ :=
    fresnelHalfLine_quadShift_tendsto_of_expImBound (y₁ := -y₁) ha hΩ_neg hα₀ hαπ hS_neg hf_neg
      hA hB hb_neg
  have hcont_real : Continuous (fun y : ℝ =>
      Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y) := by
    have hf' : Continuous (fun y : ℝ => f y) :=
      hf.continuousOn.comp_continuous Complex.continuous_ofReal fun _ =>
        hS (ofReal_mem_doubleSector hα₀.le)
    have he' : Continuous (fun y : ℝ =>
        Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - (y₁ : ℂ)) ^ 2)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).pow 2))
    exact he'.mul hf'
  have hint_seg : ∀ R₁ R₂ : ℝ, IntervalIntegrable
      (fun y : ℝ => Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y) volume (-R₁) R₂ :=
    fun R₁ R₂ => hcont_real.intervalIntegrable (-R₁) R₂
  have hrefl_real : ∀ y : ℝ,
      Complex.exp (Complex.I * (a : ℂ) * (((-y : ℝ) : ℂ) - (y₁ : ℂ)) ^ 2) * f ((-y : ℝ) : ℂ) =
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - ((-y₁ : ℝ) : ℂ)) ^ 2) * f_neg y := by
    intro y
    dsimp only [f_neg]
    push_cast
    congr 1
    congr 2
    ring
  have hrefl_ray : ∀ y : ℝ,
      Complex.exp (Complex.I * (a : ℂ) * (((-y : ℝ) : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f (((-y : ℝ) : ℂ) * Complex.exp (Complex.I * α)) =
      Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * α) - (-y₁ : ℝ)) ^ 2) *
        f_neg ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    intro y
    dsimp only [f_neg]
    push_cast
    congr 1
    · congr 2; ring
    · congr 1; ring
  have hint_ray : Integrable (fun y : ℝ =>
      Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
        f ((y : ℂ) * Complex.exp (Complex.I * α))) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ hint2_p
    rw [integrableOn_Iic_iff_neg]
    exact hint2_n.congr_fun (fun y _ => (hrefl_ray y).symm) measurableSet_Ioi
  refine ⟨hint_seg, hint_ray, ?_⟩
  have hlim1 : Tendsto (fun p : ℝ × ℝ => ∫ y in (-p.1)..0,
      Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (atTop ×ˢ atTop)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Iic (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) := by
    have hcomp := hlim_n.comp (tendsto_fst (β := ℝ) (g := atTop))
    rw [integral_Iic_eq_integral_Ioi_neg]
    refine (hcomp.congr fun p => ?_).trans ?_
    · dsimp only [Function.comp_def]
      have hneg := intervalIntegral.integral_comp_neg
        (fun y : ℝ => Complex.exp (Complex.I * (a : ℂ) * ((y : ℂ) - ((-y₁ : ℝ) : ℂ)) ^ 2) * f_neg y)
        (a := -p.1) (b := 0)
      rw [neg_neg, neg_zero] at hneg
      rw [← hneg]
      exact intervalIntegral.integral_congr fun y _ => by
        dsimp only [f_neg]
        push_cast
        rw [neg_neg]
        congr 1
        congr 2
        ring
    · rw [setIntegral_congr_fun measurableSet_Ioi fun y _ => hrefl_ray y]
  have hlim2 : Tendsto (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2,
      Complex.exp (Complex.I * a * (y - y₁) ^ 2) * f y)
      (atTop ×ˢ atTop)
      (𝓝 (Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)))) :=
    hlim_p.comp tendsto_snd
  have hsum := hlim1.add hlim2
  have hrhs_sum : (Complex.exp (Complex.I * α) * ∫ y in Iic (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α))) +
      Complex.exp (Complex.I * α) * ∫ y in Ioi (0 : ℝ),
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)) =
      Complex.exp (Complex.I * α) * ∫ y : ℝ,
        Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
          f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
    have hsplit : ∫ y : ℝ,
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α)) =
        (∫ y in Iic (0 : ℝ),
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α))) +
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (Complex.I * a * ((y : ℂ) * Complex.exp (Complex.I * α) - y₁) ^ 2) *
            f ((y : ℂ) * Complex.exp (Complex.I * α)) := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_ray.integrableOn hint_ray.integrableOn, Iic_union_Ioi, setIntegral_univ]
    simp [hsplit, mul_add]
  rw [hrhs_sum] at hsum
  refine hsum.congr fun p => ?_
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint_seg p.1 0) (hcont_real.intervalIntegrable 0 p.2)

/-- Shifting $S_\alpha^+$ ($\alpha \in [0, \pi/2)$) to the right by $y_2 \ge 0$ stays inside
$S_\alpha^+$. -/
lemma add_sectorPlus_mem_sectorPlus {α y₂ : ℝ} (hα₀ : 0 ≤ α) (hαπ : α < Real.pi / 2)
    (hy₂ : 0 ≤ y₂) {z : ℂ} (hz : z ∈ sectorPlus α) :
    (y₂ : ℂ) + z ∈ sectorPlus α := by
  rw [mem_sectorPlus_iff_re_im hα₀ hαπ] at hz ⊢
  obtain ⟨hre, him, htan⟩ := hz
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
  have htan_nn : 0 ≤ Real.tan α := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hαπ.le
  exact ⟨by linarith, him, by nlinarith⟩

/-- Shifting $-S_\alpha^+$ ($\alpha \in [0, \pi/2)$) to the left by $y_1 \le 0$ stays inside
$S_\alpha$. -/
lemma sub_sectorPlus_mem_doubleSector {α y₁ : ℝ} (hα₀ : 0 ≤ α) (hαπ : α < Real.pi / 2)
    (hy₁ : y₁ ≤ 0) {z : ℂ} (hz : z ∈ sectorPlus α) :
    (y₁ : ℂ) - z ∈ doubleSector α := by
  have hneg : -((y₁ : ℂ) - z) = ((-y₁ : ℝ) : ℂ) + z := by push_cast; ring
  have hmem : ((-y₁ : ℝ) : ℂ) + z ∈ sectorPlus α :=
    add_sectorPlus_mem_sectorPlus hα₀ hαπ (by linarith) hz
  rw [← hneg] at hmem
  simpa using neg_mem_doubleSector (sectorPlus_subset_doubleSector α hmem)

/-- For any open set $\Omega \supseteq S_\alpha$ ($\alpha \in (0, \pi/2)$) and every
$x \in \mathbb{R}$, there exists $\beta \in (0, \alpha]$ such that the shifted double sector
$x + S_\beta$ is contained in $\Omega$. -/
lemma exists_doubleSector_shift_subset {Ω : Set ℂ} {α : ℝ} (hΩ : IsOpen Ω)
    (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) (hS : doubleSector α ⊆ Ω) (x : ℝ) :
    ∃ β ∈ Ioc (0 : ℝ) α, ∀ z ∈ doubleSector β, (x : ℂ) + z ∈ Ω := by
  let M : ℝ := max 1 (2 * |x|)
  have hM_pos : 0 < M := by positivity
  let K : Set ℂ := (fun y : ℝ => (y : ℂ)) '' Icc (x - M) (x + M)
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ Ω := by
    rintro _ ⟨_, _, rfl⟩
    exact hS (ofReal_mem_doubleSector hα₀.le)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_comp.exists_thickening_subset_open hΩ hK_sub
  let t₀ : ℝ := min (Real.tan α / 2) (δ / (2 * M))
  have ht₀_pos : 0 < t₀ := by
    have : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
    positivity
  let β : ℝ := Real.arctan t₀
  have hβ_pos : 0 < β := Real.arctan_pos.mpr ht₀_pos
  have hβ_le_α : β ≤ α := by
    have htan_le : t₀ ≤ Real.tan α := (min_le_left _ _).trans (by
      have : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
      linarith)
    have hle := Real.arctan_mono htan_le
    rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hαπ] at hle
  have hβ_lt_pi2 : β < Real.pi / 2 := hβ_le_α.trans_lt hαπ
  refine ⟨β, ⟨hβ_pos, hβ_le_α⟩, ?_⟩
  have htanβ : Real.tan β = t₀ := Real.tan_arctan t₀
  have hplus : ∀ w ∈ sectorPlus β, (x : ℂ) + w ∈ Ω := by
    intro w hw
    rw [mem_sectorPlus_iff_re_im hβ_pos.le hβ_lt_pi2] at hw
    obtain ⟨hw_re, hw_im, hw_tan⟩ := hw
    rw [htanβ] at hw_tan
    by_cases hwM : w.re ≤ M
    · have hmemK : ((x + w.re : ℝ) : ℂ) ∈ K :=
        ⟨x + w.re, ⟨by linarith, by linarith⟩, rfl⟩
      have hdist : dist ((x : ℂ) + w) ((x + w.re : ℝ) : ℂ) < δ := by
        rw [dist_eq_norm]
        have hdiff : ((x : ℂ) + w) - ((x + w.re : ℝ) : ℂ) = Complex.I * (w.im : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hw_im]
        have ht₀_le : t₀ ≤ δ / (2 * M) := min_le_right _ _
        have h1 : w.im ≤ t₀ * M := hw_tan.trans (mul_le_mul_of_nonneg_left hwM ht₀_pos.le)
        have h2 : t₀ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right ht₀_le hM_pos.le
        have h3 : (δ / (2 * M)) * M = δ / 2 := by field_simp [hM_pos.ne']
        linarith
      exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨_, hmemK, hdist⟩)
    · push Not at hwM
      have hsec : (x : ℂ) + w ∈ sectorPlus α := by
        rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
        simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
        have hxM : |x| ≤ M / 2 := by
          have : 2 * |x| ≤ M := le_max_right _ _
          linarith
        have hre_pos : w.re / 2 ≤ x + w.re := by
          linarith [neg_le_abs x]
        have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
        have ht₀_le : t₀ ≤ Real.tan α / 2 := min_le_left _ _
        have h1 : w.im ≤ (Real.tan α / 2) * w.re :=
          hw_tan.trans (mul_le_mul_of_nonneg_right ht₀_le hw_re)
        have h2 : (w.re / 2) * Real.tan α ≤ (x + w.re) * Real.tan α :=
          mul_le_mul_of_nonneg_right hre_pos htan_pos.le
        have hhalf : (Real.tan α / 2) * w.re = (w.re / 2) * Real.tan α := by ring
        exact ⟨by linarith, hw_im, by linarith⟩
      exact hS (sectorPlus_subset_doubleSector α hsec)
  intro z hz
  rw [mem_doubleSector_iff] at hz
  rcases hz with hz | hz
  · exact hplus z hz
  · have hneg_sec : -z ∈ sectorPlus β := hz
    rw [mem_sectorPlus_iff_re_im hβ_pos.le hβ_lt_pi2] at hneg_sec
    obtain ⟨hre_n, him_n, htan_n⟩ := hneg_sec
    simp only [neg_re, neg_im] at hre_n him_n htan_n
    rw [htanβ] at htan_n
    by_cases hzM : -z.re ≤ M
    · have hmemK : ((x + z.re : ℝ) : ℂ) ∈ K :=
        ⟨x + z.re, ⟨by linarith, by linarith⟩, rfl⟩
      have hdist : dist ((x : ℂ) + z) ((x + z.re : ℝ) : ℂ) < δ := by
        rw [dist_eq_norm]
        have hdiff : ((x : ℂ) + z) - ((x + z.re : ℝ) : ℂ) = Complex.I * (z.im : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonpos (by linarith)]
        have ht₀_le : t₀ ≤ δ / (2 * M) := min_le_right _ _
        have h1 : -z.im ≤ t₀ * M := htan_n.trans (mul_le_mul_of_nonneg_left hzM ht₀_pos.le)
        have h2 : t₀ * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right ht₀_le hM_pos.le
        have h3 : (δ / (2 * M)) * M = δ / 2 := by field_simp [hM_pos.ne']
        linarith
      exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨_, hmemK, hdist⟩)
    · push Not at hzM
      have hsec : -((x : ℂ) + z) ∈ sectorPlus α := by
        rw [mem_sectorPlus_iff_re_im hα₀.le hαπ]
        simp only [neg_add_rev, add_re, neg_re, ofReal_re, add_im, neg_im, ofReal_im, neg_zero,
          add_zero]
        have hxM : |x| ≤ M / 2 := by
          have : 2 * |x| ≤ M := le_max_right _ _
          linarith
        have hre_pos : (-z.re) / 2 ≤ -z.re + -x := by
          linarith [le_abs_self x]
        have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hαπ
        have ht₀_le : t₀ ≤ Real.tan α / 2 := min_le_left _ _
        have h1 : -z.im ≤ (Real.tan α / 2) * (-z.re) :=
          htan_n.trans (mul_le_mul_of_nonneg_right ht₀_le hre_n)
        have h2 : ((-z.re) / 2) * Real.tan α ≤ (-z.re + -x) * Real.tan α :=
          mul_le_mul_of_nonneg_right hre_pos htan_pos.le
        exact ⟨by linarith, him_n,
          by linarith [show (Real.tan α / 2) * (-z.re) = ((-z.re) / 2) * Real.tan α by ring]⟩
      have hmem_d : (x : ℂ) + z ∈ doubleSector α := by
        simpa using neg_mem_doubleSector (sectorPlus_subset_doubleSector α hsec)
      exact hS hmem_d

end Papers.arxiv_2102_11795

