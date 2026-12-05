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

public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import Papers.arxiv_2109_02494.JacobiTheta

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Phase Retrieval Approximations Beyond $V_\beta^\infty(\varphi)$

Formalization of Section 4.4 (`sec:beyond_V`, `main.tex:1365-1435`) of Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms:

1. **Proposition 4.12** (compactly supported signals in $L^4[-a, a]$, `beyondVProjOp`,
   `prop_beyond_V_compact_support`):
   - Square-integrability and support bounds for $f_\omega = (T_\omega f)\overline{f}$ when
     $f \in L^4(\mathbb{R})$ vanishes outside $[-a, a]$.
   - Paley–Wiener band-limitation of $t \mapsto \mathcal{G}_\sigma f(x, t)$ to $[-a, a]$ and of
     the spectrogram slice $t \mapsto |\mathcal{G}_\sigma f(x, t)|^2$ to $[-2a, 2a] \subseteq
     [-\frac{1}{2h}, \frac{1}{2h}]$ whenever $a h \le \frac{1}{4}$.
   - Shannon's Fourier-coefficient identity on `AddCircle (1 / h)`
     (`shannon_fourierCoeff_gaborTransform_eq`):
     $$h \sum_{j \in \mathbb{Z}} |\mathcal{G}_\sigma f(x, h j)|^2 e^{-2\pi i \omega h j}
       = \int_{\mathbb{R}} |\mathcal{G}_\sigma f(x, t)|^2 e^{-2\pi i \omega t}\,dt
       = \langle T_x \varphi^\sigma_\omega, f_\omega \rangle_{L^2}$$
     for $|\omega| \le \frac{1}{2h}$ (with Mathlib's conjugate-first inner product).
   - Identification of the infinite-lattice operator $\mathcal{P}_\omega(f)$ with the orthogonal
     projection of $f_\omega$ onto $V_{\beta/2}^2(\varphi^\sigma_\omega)$.
2. **Band-limited signals in Paley–Wiener spaces $PW_a^2(\mathbb{R})$**:
   - Bandwidth doubling under tensor products (`prop_paleyWiener_tensorProd_bandwidth`):
     $f \in PW_a^2(\mathbb{R}) \implies f_\omega \in PW_{2a}^2(\mathbb{R})$.
   - Spectrogram frequency-localization and Gaussian decay (`prop_paleyWiener_gabor_decay`,
     `prop_paleyWiener_gabor_decay_of_one_le`):
     $$|\mathcal{G}_\sigma f(x, t)| \le \sqrt{a}\,\|\widehat{f}\|_{L^2}
       \sup_{s \in [t - a/2, t + a/2]} |\widehat{\varphi^\sigma}(s)|
       = \sqrt{a}\,\sigma\sqrt{2\pi}\,\|\widehat{f}\|_{L^2}
         \exp\!\big(-2\pi^2 \sigma^2 \max(0, |t| - a/2)^2\big).$$

## Verified source discrepancies
In `main.tex:1370, 1390` (`arXiv:2109.02494v4`), the discrete Fourier sum in $\mathcal{P}_\omega$
is written with $e^{+2\pi i \omega h j}$ and stated for all $\omega \in \mathbb{R}$. Matching
$\mathcal{F}(|\mathcal{G}_\sigma f(\frac{\beta}{2}n, \cdot)|^2)(\omega) =
\int_{\mathbb{R}} |\mathcal{G}_\sigma f(\frac{\beta}{2}n, t)|^2 e^{-2\pi i \omega t}\,dt$
requires the sign $e^{-2\pi i \omega h j}$ together with the Nyquist frequency restriction
$|\omega| \le \frac{1}{2h}$ (since the $(1/h)$-periodic trigonometric series repeats outside
$[-\frac{1}{2h}, \frac{1}{2h}]$); see `Papers/arxiv_2109_02494/README.md`. In `main.tex:1422`,
Cauchy–Schwarz on $[-a/2, a/2]$ yields the sharper factor $\sqrt{a}$ (bounded above by $a$ when
$a \ge 1$).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Infinite-Lattice Projection Operator and Compactly Supported $L^4$ Signals -/

/-- Infinite-lattice reconstruction operator $\mathcal{P}_\omega(f) \in L^2(\mathbb{R})$ for a
signal restricted to $[-a, a]$:
$$\mathcal{P}_\omega(f) = h \sum_{n \in \mathbb{Z}} \sum_{j \in \mathbb{Z}}
  |\mathcal{G}_\sigma (f \mathbf{1}_{[-a,a]})(\tfrac{\beta}{2}n, h j)|^2
  e^{-2\pi i \omega h j} T_{\frac{\beta}{2}n}\widetilde{\varphi^\sigma_\omega}.$$
Uses the Fourier sign $e^{-2\pi i \omega h j}$ matching
$\mathcal{F}(|\mathcal{G}_\sigma f(\frac{\beta}{2}n, \cdot)|^2)(\omega)$ on the Nyquist
interval $|\omega| \le \frac{1}{2h}$. -/
def beyondVProjOp (σ β a h : ℝ) (ω : ℝ) (f : ℝ → ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if hpos : 0 < σ ∧ 0 < β then
    (h : ℂ) • ∑' n : ℤ,
      (∑' j : ℤ,
        ((‖gaborTransform σ ((Set.Icc (-a) a).indicator f) (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) •
      Gabor.translateLp (β / 2 * n)
        ((dualTensorGaussian_memLp_two hpos.1 hpos.2 ω).toLp (dualTensorGaussian σ β ω))
  else 0

theorem beyondVProjOp_def (σ β a h : ℝ) (ω : ℝ) (f : ℝ → ℂ) :
    beyondVProjOp σ β a h ω f =
      if hpos : 0 < σ ∧ 0 < β then
        (h : ℂ) • ∑' n : ℤ,
          (∑' j : ℤ,
            ((‖gaborTransform σ ((Set.Icc (-a) a).indicator f)
              (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) •
          Gabor.translateLp (β / 2 * n)
            ((dualTensorGaussian_memLp_two hpos.1 hpos.2 ω).toLp (dualTensorGaussian σ β ω))
      else 0 := by
  unfold beyondVProjOp; rfl

/-- Evaluation of `beyondVProjOp` when $\sigma, \beta > 0$ and $f$ vanishes outside $[-a, a]$. -/
theorem beyondVProjOp_of_support_Icc {σ β a : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (h ω : ℝ)
    {f : ℝ → ℂ} (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) :
    beyondVProjOp σ β a h ω f =
      (h : ℂ) • ∑' n : ℤ,
        (∑' j : ℤ,
          ((‖gaborTransform σ f (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) •
        Gabor.translateLp (β / 2 * n)
          ((dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω)) := by
  have hind : (Set.Icc (-a) a).indicator f = f := by
    ext t
    by_cases ht : t ∈ Set.Icc (-a) a
    · exact Set.indicator_of_mem ht f
    · rw [Set.indicator_of_notMem ht, hf_supp t ht]
  rw [beyondVProjOp_def, dite_eq_left_of_eq_true (eq_true ⟨hσ, hβ⟩), hind]

/-- If $f \in L^4(\mathbb{R})$, then $f_\omega = (T_\omega f)\overline{f} \in L^2(\mathbb{R})$ for
every $\omega \in \mathbb{R}$. -/
theorem memLp_two_tensorProd_of_memLp_four {f : ℝ → ℂ} (hf : MemLp f 4 volume) (ω : ℝ) :
    MemLp (tensorProd f ω) 2 volume := by
  have hf_shift : MemLp (fun t : ℝ ↦ f (t - ω)) 4 volume :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume ω)
  have hsq_f : MemLp (fun t : ℝ ↦ ‖f t‖ ^ 2) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      ((continuous_pow 2).comp_aestronglyMeasurable hf.norm.aestronglyMeasurable)).mpr ?_
    have hint4 := hf.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    refine hint4.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (sq_nonneg _),
      ← Real.rpow_natCast ‖f t‖ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hsq_shift : MemLp (fun t : ℝ ↦ ‖f (t - ω)‖ ^ 2) 2 volume :=
    hsq_f.comp_measurePreserving (measurePreserving_sub_right volume ω)
  have hmeas : AEStronglyMeasurable (tensorProd f ω) volume := by
    rw [show tensorProd f ω = fun t ↦ f (t - ω) * star (f t) from funext (tensorProd_apply f ω)]
    exact hf_shift.aestronglyMeasurable.mul
      (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine (hsq_shift.integrable_mul hsq_f).congr (.of_forall fun t ↦ ?_)
  simp only [Pi.mul_apply, tensorProd_apply, norm_mul, norm_star, mul_pow]

/-- Support localization of $f_\omega$: if $f$ vanishes outside $[-a, a]$, then
$f_\omega(t) \neq 0$ implies both $t \in [-a, a]$ and $t - \omega \in [-a, a]$. -/
theorem tensorProd_support_of_support_Icc {a ω : ℝ} {f : ℝ → ℂ}
    (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) {t : ℝ} (ht : tensorProd f ω t ≠ 0) :
    t ∈ Set.Icc (-a) a ∧ t - ω ∈ Set.Icc (-a) a := by
  rw [tensorProd_apply] at ht
  refine ⟨?_, ?_⟩
  · by_contra hnot
    exact ht (by rw [hf_supp t hnot, star_zero, mul_zero])
  · by_contra hnot
    exact ht (by rw [hf_supp (t - ω) hnot, zero_mul])

/-- If $f$ vanishes outside $[-a, a]$, then $f_\omega$ also vanishes outside $[-a, a]$. -/
theorem tensorProd_eq_zero_outside_Icc {a ω : ℝ} {f : ℝ → ℂ}
    (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) {t : ℝ} (ht : t ∉ Set.Icc (-a) a) :
    tensorProd f ω t = 0 := by
  rw [tensorProd_apply, hf_supp t ht, star_zero, mul_zero]

/-- If $f$ vanishes outside $[-a, a]$ with $0 \le a$, then $f_\omega$ vanishes outside
$[-2a, 2a]$. -/
theorem tensorProd_eq_zero_outside_two_mul_Icc {a ω : ℝ} (ha : 0 ≤ a) {f : ℝ → ℂ}
    (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) {t : ℝ} (ht : t ∉ Set.Icc (-(2 * a)) (2 * a)) :
    tensorProd f ω t = 0 :=
  tensorProd_eq_zero_outside_Icc hf_supp fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- When $|\omega| \ge 2a$ and $f$ vanishes outside $[-a, a]$, $f_\omega$ vanishes almost
everywhere on $\mathbb{R}$ (at every point except possibly $\pm a$). -/
theorem tensorProd_ae_eq_zero_of_two_mul_le_abs {a ω : ℝ}
    {f : ℝ → ℂ} (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (hω : 2 * a ≤ |ω|) :
    tensorProd f ω =ᵐ[volume] 0 := by
  have hne_a : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
  have hne_na : ∀ᵐ t : ℝ ∂volume, t ≠ -a := by rw [ae_iff]; simp
  filter_upwards [hne_a, hne_na] with t hta htna
  by_contra hnz
  obtain ⟨ht1, ht2⟩ := tensorProd_support_of_support_Icc hf_supp hnz
  rcases le_abs.mp hω with hpos | hneg
  · exact hta (by linarith [ht1.2, ht2.1])
  · exact htna (by linarith [ht1.1, ht2.2])

private lemma memLp_two_and_integrable_of_memLp_four_support_Icc {a : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 4 volume) (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) :
    MemLp f 2 volume ∧ Integrable f volume := by
  have : Fact (volume (Set.Icc (-a) a) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hind : (Set.Icc (-a) a).indicator f = f := by
    ext t
    by_cases ht : t ∈ Set.Icc (-a) a
    · exact Set.indicator_of_mem ht f
    · rw [Set.indicator_of_notMem ht, hf_supp t ht]
  have hf_rest4 : MemLp f 4 (volume.restrict (Set.Icc (-a) a)) := hf.restrict (Set.Icc (-a) a)
  have hf_rest2 : MemLp f 2 (volume.restrict (Set.Icc (-a) a)) :=
    hf_rest4.mono_exponent (by norm_num)
  have hf_rest1 : IntegrableOn f (Set.Icc (-a) a) volume :=
    hf_rest2.integrable one_le_two
  refine ⟨?_, ?_⟩
  · rw [← hind, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact hf_rest2
  · rw [← hind]
    exact hf_rest1.integrable_indicator measurableSet_Icc

private lemma norm_gaussianPhi_le_one (σ u : ℝ) : ‖gaussianPhi σ u‖ ≤ 1 := by
  rw [norm_gaussianPhi]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg u)) (by positivity))

private lemma gaborWindowed_integrable_and_memLp {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) volume ∧
      MemLp (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) 2 volume := by
  have hg_sub : MemLp (fun u : ℝ ↦ star (gaussianPhi σ (u - x))) 2 volume := by
    have htr := (memLp_two_gaussianPhi hσ).comp_measurePreserving
      (measurePreserving_sub_right volume x)
    exact htr.norm.mono'
      (continuous_star.comp ((continuous_gaussianPhi σ).comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable
      (.of_forall fun u ↦ by simp)
  refine ⟨hf.integrable_mul hg_sub, ?_⟩
  refine hf.norm.mono'
    (hf.aestronglyMeasurable.mul
      (continuous_star.comp ((continuous_gaussianPhi σ).comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (.of_forall fun u ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_gaussianPhi_le_one σ (u - x))

private lemma fourier_gaborWindowed_eq (σ : ℝ) (f : ℝ → ℂ) (x t : ℝ) :
    𝓕 (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) t = gaborTransform σ f x t := by
  rw [Real.fourier_eq', gaborTransform_apply]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2; push_cast; ring

private lemma continuous_fourier_of_integrable {g : ℝ → ℂ} (hg : Integrable g volume) :
    Continuous (𝓕 g) := by
  have heq : 𝓕 g = fun ξ : ℝ ↦ 𝓕⁻ g (-ξ) :=
    funext fun ξ ↦ by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [heq]
  exact hg.continuous_fourierInv.comp continuous_neg

/-- Continuity of $t \mapsto \mathcal{G}_\sigma f(x, t)$ for $\sigma > 0$ and $f \in L^2$. -/
theorem continuous_gaborTransform_of_memLp_two {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (x : ℝ) : Continuous (gaborTransform σ f x) := by
  have heq : gaborTransform σ f x = 𝓕 (fun u : ℝ ↦ f u * star (gaussianPhi σ (u - x))) :=
    funext (fun t ↦ (fourier_gaborWindowed_eq σ f x t).symm)
  rw [heq]
  exact continuous_fourier_of_integrable (gaborWindowed_integrable_and_memLp hσ hf x).1

/-- Spectrogram Fourier identity in $L^2(\mathbb{R})$: for $\sigma > 0$,
$f \in L^2(\mathbb{R})$, and $f_\omega \in L^2(\mathbb{R})$,
$$\int_{\mathbb{R}} |\mathcal{G}_\sigma f(x, t)|^2 e^{-2\pi i \omega t}\,dt
  = \langle T_x \varphi^\sigma_\omega, f_\omega \rangle_{L^2}.$$ -/
theorem fourier_norm_sq_gaborTransform_eq_inner {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) {ω : ℝ} (hfw : MemLp (tensorProd f ω) 2 volume) (x : ℝ) :
    ∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) =
      ⟪Gabor.translateLp x ((memLp_two_tensorProd_gaussianPhi hσ ω).toLp
          (tensorProd (gaussianPhi σ) ω)),
        hfw.toLp (tensorProd f ω)⟫_ℂ := by
  let Φ : ℝ → ℂ := fun u ↦ f u * star (gaussianPhi σ (u - x))
  let Ψ : ℝ → ℂ := fun u ↦ Φ (u + ω)
  obtain ⟨hΦ1, hΦ2⟩ := gaborWindowed_integrable_and_memLp hσ hf x
  have hΨ1 : Integrable Ψ volume := hΦ1.comp_add_right ω
  have hΨ2 : MemLp Ψ 2 volume :=
    hΦ2.comp_measurePreserving (measurePreserving_add_right volume ω)
  have hft_Ψ : ∀ t : ℝ, 𝓕 Ψ t =
      Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) * gaborTransform σ f x t :=
    fun t ↦ by
      rw [Real.fourier_eq', ← integral_sub_right_eq_self _ ω, gaborTransform_apply,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only [Ψ, Φ]
      simp only [sub_add_cancel, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [show Complex.exp (((-2 * Real.pi * (t * (u - ω)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ)) from by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
  have hplanch := (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map (hΨ2.toLp Ψ) (hΦ2.toLp Φ)
  rw [L2.inner_def, L2.inner_def] at hplanch
  have hlhs : (∫ t : ℝ, ⟪((Lp.fourierTransformₗᵢ ℝ ℂ (hΨ2.toLp Ψ) : ℝ → ℂ) t),
        ((Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φ) : ℝ → ℂ) t)⟫_ℂ) =
      ∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
    have hΨ_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (hΨ2.toLp Ψ) : ℝ → ℂ) =ᵐ[volume] 𝓕 Ψ :=
      hΨ1.coeFn_fourier_toLp hΨ2
    have hΦ_ae : (Lp.fourierTransformₗᵢ ℝ ℂ (hΦ2.toLp Φ) : ℝ → ℂ) =ᵐ[volume] 𝓕 Φ :=
      hΦ1.coeFn_fourier_toLp hΦ2
    refine integral_congr_ae ?_
    filter_upwards [hΨ_ae, hΦ_ae] with t h1 h2
    rw [h1, h2, hft_Ψ t, fourier_gaborWindowed_eq σ f x t, RCLike.inner_apply,
      starRingEnd_apply, star_mul',
      show star (Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) from by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat],
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    ring
  have hrhs : (∫ u : ℝ, ⟪((hΨ2.toLp Ψ : ℝ → ℂ) u), ((hΦ2.toLp Φ : ℝ → ℂ) u)⟫_ℂ) =
      ⟪Gabor.translateLp x ((memLp_two_tensorProd_gaussianPhi hσ ω).toLp
          (tensorProd (gaussianPhi σ) ω)),
        hfw.toLp (tensorProd f ω)⟫_ℂ := by
    have hae1 : (∫ u : ℝ, ⟪((hΨ2.toLp Ψ : ℝ → ℂ) u), ((hΦ2.toLp Φ : ℝ → ℂ) u)⟫_ℂ) =
        ∫ u : ℝ, Φ u * star (Ψ u) := by
      refine integral_congr_ae ?_
      filter_upwards [hΨ2.coeFn_toLp, hΦ2.coeFn_toLp] with u h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    rw [hae1, ← integral_sub_right_eq_self _ ω, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_translateLp_toLp x (memLp_two_tensorProd_gaussianPhi hσ ω),
      hfw.coeFn_toLp] with u htr hfw_u
    rw [htr, hfw_u, RCLike.inner_apply, starRingEnd_apply]
    dsimp only [Ψ, Φ]
    rw [sub_add_cancel, tensorProd_apply, Gabor.translateFun_apply, tensorProd_apply,
      star_mul', star_mul', star_star, show u - x - ω = u - ω - x by ring]
    ring
  rw [← hlhs, ← hrhs, hplanch]

/-- If $f \in L^4(\mathbb{R})$ vanishes outside $[-a, a]$, then for every $x \in \mathbb{R}$,
$t \mapsto \mathcal{G}_\sigma f(x, t)$ lies in $PW^2_a$ (`MeasureTheory.IsPaleyWiener a`). -/
theorem isPaleyWiener_gaborTransform_of_support_Icc {σ a : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℂ} (hf : MemLp f 4 volume) (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (x : ℝ) :
    MeasureTheory.IsPaleyWiener a (gaborTransform σ f x) := by
  obtain ⟨hf2, _⟩ := memLp_two_and_integrable_of_memLp_four_support_Icc hf hf_supp
  obtain ⟨hΦ1, hΦ2⟩ := gaborWindowed_integrable_and_memLp hσ hf2 x
  let h : ℝ → ℂ := fun ξ ↦ f (-ξ) * star (gaussianPhi σ (-ξ - x))
  have hh1 : Integrable h volume := hΦ1.comp_neg
  have hh2 : MemLp h 2 volume := hΦ2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hfinv : ∀ t : ℝ, 𝓕⁻ h t = gaborTransform σ f x t := fun t ↦ by
    rw [Real.fourierInv_eq', ← integral_neg_eq_self, gaborTransform_apply]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [h]
    simp only [neg_neg, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2; push_cast; ring
  have hg_ae := (coeFn_fourierInv_toLp hh1 hh2).trans (.of_forall hfinv)
  have hg_mem : MemLp (gaborTransform σ f x) 2 volume :=
    (Lp.memLp ((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hh2.toLp h))).ae_eq hg_ae
  refine (MeasureTheory.isPaleyWiener_iff_lp hg_mem).mpr ?_
  have hF := coeFn_fourier_eq_of_ae_eq_fourierInv hh1
    (hg_mem.coeFn_toLp.trans (.of_forall fun t ↦ (hfinv t).symm))
  rw [MeasureTheory.Lp.isPaleyWiener_iff]
  filter_upwards [hF] with ξ hξ hlt
  rw [hξ]
  have hnot : -ξ ∉ Set.Icc (-a) a := by
    intro hmem
    have habs : |ξ| ≤ a := by rw [← abs_neg]; exact abs_le.mpr hmem
    linarith
  dsimp only [h]
  rw [hf_supp (-ξ) hnot, zero_mul]

/-- If $f \in L^4(\mathbb{R})$ vanishes outside $[-a, a]$, then for every $x \in \mathbb{R}$,
$t \mapsto |\mathcal{G}_\sigma f(x, t)|^2$ is band-limited with half-bandwidth $2a$. -/
theorem isPaleyWiener_norm_sq_gaborTransform_of_support_Icc {σ a : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℂ} (hf : MemLp f 4 volume) (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (x : ℝ) :
    MeasureTheory.IsPaleyWiener (2 * a) (fun t ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ)) :=
  (isPaleyWiener_gaborTransform_of_support_Icc hσ hf hf_supp x).norm_sq

/-- Under $h > 0$ and $a h \le \frac{1}{4}$, the spectrogram slice
$t \mapsto |\mathcal{G}_\sigma f(x, t)|^2$ lies in $PW^2_{1/(2h)}$. -/
theorem isPaleyWiener_nyquist_norm_sq_gaborTransform {σ a h : ℝ} (hσ : 0 < σ) (hh : 0 < h)
    (hah : a * h ≤ 1 / 4) {f : ℝ → ℂ} (hf : MemLp f 4 volume)
    (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (x : ℝ) :
    MeasureTheory.IsPaleyWiener (1 / (2 * h))
      (fun t ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ)) := by
  have hle : 2 * a ≤ 1 / (2 * h) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact (isPaleyWiener_norm_sq_gaborTransform_of_support_Icc hσ hf hf_supp x).mono hle

/-! ### 2. Shannon's Fourier-Coefficient Identity and Orthogonal Projection -/

/-- Summability of spectrogram grid samples $j \mapsto |\mathcal{G}_\sigma f(x, h j)|^2$ when
$f \in L^4[-a, a]$ and $a h \le \frac{1}{4}$, deduced from Parseval's identity on
`AddCircle (1 / h)`. -/
theorem summable_norm_sq_gaborTransform_lattice {σ a h : ℝ} (hσ : 0 < σ)
    (hh : 0 < h) (hah : a * h ≤ 1 / 4) {f : ℝ → ℂ} (hf : MemLp f 4 volume)
    (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (x : ℝ) :
    Summable (fun j : ℤ ↦ ‖gaborTransform σ f x (h * j)‖ ^ 2) := by
  obtain ⟨hf2, _⟩ := memLp_two_and_integrable_of_memLp_four_support_Icc hf hf_supp
  obtain ⟨_, hΦ2⟩ := gaborWindowed_integrable_and_memLp hσ hf2 x
  let Φ : ℝ → ℂ := fun u ↦ f u * star (gaussianPhi σ (u - x))
  let B : ℝ := 1 / (2 * h)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hnegB : -B < B := by linarith
  have ha_lt_B : a < B := by
    dsimp only [B]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hlen : B - -B = 1 / h := by dsimp only [B]; ring
  have hcoeff : ∀ j : ℤ, fourierCoeffOn hnegB Φ j = (h : ℂ) * gaborTransform σ f x (h * j) :=
    fun j ↦ by
      rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hnegB.le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, gaborTransform_apply]
      have hdiv : (1 : ℝ) / (B - -B) = h := by rw [hlen, one_div_one_div]
      rw [hdiv, Complex.real_smul, ← integral_indicator measurableSet_Icc]
      congr 1
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Icc (-B) B
      · rw [Set.indicator_of_mem hu, smul_eq_mul, hlen, fourier_coe_apply]
        dsimp only [Φ]
        rw [mul_comm]
        congr 2; push_cast; rw [div_eq_mul_inv, one_div, inv_inv]; ring
      · have hu_a : u ∉ Set.Icc (-a) a := fun hua ↦ hu ⟨by linarith [hua.1], by linarith [hua.2]⟩
        rw [Set.indicator_of_notMem hu]
        dsimp only
        rw [hf_supp u hu_a, zero_mul, zero_mul]
  have hparseval := (hasSum_sq_fourierCoeffOn hnegB (hΦ2.restrict (Set.Ioc (-B) B))).summable
  have hparseval' : Summable (fun j : ℤ ↦ h ^ 2 * ‖gaborTransform σ f x (h * j)‖ ^ 2) :=
    hparseval.congr fun j ↦ by
      rw [hcoeff j, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, mul_pow]
  exact (summable_mul_left_iff (pow_pos hh 2).ne').mp hparseval'

/-- **Shannon's Fourier-coefficient identity** on `AddCircle (1 / h)`: if $f \in L^4(\mathbb{R})$
vanishes outside $[-a, a]$, $a h \le \frac{1}{4}$, and $|\omega| \le \frac{1}{2h}$, then for every
$x \in \mathbb{R}$,
$$h \sum_{j \in \mathbb{Z}} |\mathcal{G}_\sigma f(x, h j)|^2 e^{-2\pi i \omega h j}
  = \int_{\mathbb{R}} |\mathcal{G}_\sigma f(x, t)|^2 e^{-2\pi i \omega t}\,dt.$$ -/
theorem shannon_fourierCoeff_gaborTransform_eq {σ a h ω : ℝ} (hσ : 0 < σ)
    (hh : 0 < h) (hah : a * h ≤ 1 / 4) (hω : |ω| ≤ 1 / (2 * h))
    {f : ℝ → ℂ} (hf : MemLp f 4 volume) (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (x : ℝ) :
    (h : ℂ) * (∑' j : ℤ,
        ((‖gaborTransform σ f x (h * j)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) =
      ∫ t : ℝ, ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) := by
  obtain ⟨hf2, _⟩ := memLp_two_and_integrable_of_memLp_four_support_Icc hf hf_supp
  let g : ℝ → ℂ := fun t ↦ ((‖gaborTransform σ f x t‖ ^ 2 : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_gaborTransform_of_memLp_two hσ hf2 x).norm.pow 2)
  let B : ℝ := 1 / (2 * h)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hnegB : -B < B := by linarith
  let T : ℝ := 1 / h
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have : Fact (0 < T) := ⟨hT_pos⟩
  have hBT : -B + T = B := by dsimp only [B, T]; ring
  have hg_pw : MeasureTheory.IsPaleyWiener B g :=
    isPaleyWiener_nyquist_norm_sq_gaborTransform hσ hh hah hf hf_supp x
  have hg_int : Integrable g volume :=
    (isPaleyWiener_gaborTransform_of_support_Icc hσ hf hf_supp x).integrable_norm_sq
  let w : ℝ → ℂ := 𝓕 g
  have hw_eq : ∀ ξ : ℝ, w ξ = ∫ t : ℝ, g t *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) := fun ξ ↦ by
    dsimp only [w]
    rw [Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 2; push_cast; ring
  have hw_cont : Continuous w := continuous_fourier_of_integrable hg_int
  have hw_ae : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hg_pw.memLp_two.toLp g)) : ℝ → ℂ) =ᵐ[volume] w :=
    hg_int.coeFn_fourier_toLp hg_pw.memLp_two
  have hg_inv : ∀ t : ℝ, g t = ∫ ξ in Set.Icc (-B) B,
      w ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := fun t ↦ by
    rw [hg_pw.eq_paleyWienerExt_of_continuous hg_cont t, MeasureTheory.Lp.paleyWienerExt_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hw_ae] with ξ hξ
    rw [hξ]
  let c : ℤ → ℂ := fun k ↦ (h : ℂ) * g (h * (-k : ℤ))
  have hc_norm_sum : Summable (fun k : ℤ ↦ ‖c k‖) := by
    have hs := (summable_norm_sq_gaborTransform_lattice hσ hh hah hf hf_supp x).mul_left h
    have hs' := (Equiv.neg ℤ).summable_iff.mpr hs
    refine hs'.congr fun k ↦ ?_
    simp only [c, g, Function.comp_apply, Equiv.neg_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (sq_nonneg _)]
  let S : AddCircle T → ℂ := fun z ↦ ∑' k : ℤ, @fourier T k z • c k
  have hS_cont : Continuous S :=
    continuous_tsum (fun k ↦ ((@fourier T k).continuous).smul continuous_const) hc_norm_sum
      fun k z ↦ by rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have hS_coeff : fourierCoeff S = c := fourierCoeff_tsum_fourier_smul hc_norm_sum
  let U : AddCircle T → ℂ := AddCircle.liftIoc T (-B) w
  have hw_mem_Ioc : MemLp w 2 (volume.restrict (Set.Ioc (-B) (-B + T))) := by
    have : Fact (volume (Set.Ioc (-B) (-B + T)) < ⊤) := ⟨measure_Ioc_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hw_cont.norm.continuousOn
    refine MemLp.of_bound hw_cont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    exact hM ⟨ξ, Ioc_subset_Icc_self hξ, rfl⟩
  have hU_mem : MemLp U 2 (@AddCircle.haarAddCircle T _) := hw_mem_Ioc.memLp_liftIoc.haarAddCircle
  have hS_mem : MemLp S 2 (@AddCircle.haarAddCircle T _) := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hS_cont.norm.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable M
      (.of_forall fun z ↦ hM ⟨z, mem_univ z, rfl⟩)
  have hU_coeff : ∀ k : ℤ, fourierCoeff U k = c k := fun k ↦ by
    have hlt : -B < -B + T := by linarith
    rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral,
      intervalIntegral.integral_of_le hlt.le, hBT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsub : B - -B = T := by dsimp only [B, T]; ring
    have hinvT : (1 : ℝ) / (B - -B) = h := by rw [hsub]; dsimp only [T]; exact one_div_one_div h
    rw [hinvT, Complex.real_smul]
    dsimp only [c]
    rw [hg_inv (h * (-k : ℤ))]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hsub, fourier_coe_apply, mul_comm]
    congr 2; dsimp only [T]; push_cast; rw [div_eq_mul_inv, one_div, inv_inv]; ring
  have hLP_eq : hS_mem.toLp S = hU_mem.toLp U := by
    apply (@fourierBasis T _).repr.injective
    ext k
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hS_mem.coeFn_toLp,
      fourierCoeff_congr_ae hU_mem.coeFn_toLp, congrFun hS_coeff k, hU_coeff k]
  have hSU_ae : S =ᵐ[@AddCircle.haarAddCircle T _] U :=
    hS_mem.coeFn_toLp.symm.trans (hLP_eq ▸ hU_mem.coeFn_toLp)
  have hdiff_zero : ∫ ξ in Set.Ioo (-B) B, ‖S (ξ : AddCircle T) - w ξ‖ ^ 2 = 0 := by
    have hz : ∫ z : AddCircle T, ‖S z - U z‖ ^ 2 ∂(@AddCircle.haarAddCircle T _) = 0 := by
      have hae0 : (fun z : AddCircle T ↦ ‖S z - U z‖ ^ 2) =ᵐ[@AddCircle.haarAddCircle T _]
          fun _ ↦ (0 : ℝ) :=
        hSU_ae.mono fun z hz ↦ by dsimp only; rw [hz, sub_self, norm_zero, sq, mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      mul_eq_zero_iff_left (inv_ne_zero hT_pos.ne')] at hz
    have hpre := AddCircle.integral_preimage T (-B) (fun z ↦ ‖S z - U z‖ ^ 2)
    have hIoc : ∫ ξ in Set.Ioc (-B) (-B + T), ‖S (ξ : AddCircle T) - w ξ‖ ^ 2 = 0 := by
      rw [← hz, ← hpre]
      exact setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ by
        simp only [U, AddCircle.liftIoc_coe_apply hξ]
    rwa [hBT, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hIoc
  have hS_real_cont : Continuous (fun ξ : ℝ ↦ S (ξ : AddCircle T)) :=
    hS_cont.comp (AddCircle.continuous_mk' T)
  have hd_cont : Continuous (fun ξ : ℝ ↦ ‖S (ξ : AddCircle T) - w ξ‖ ^ 2) :=
    (hS_real_cont.sub hw_cont).norm.pow 2
  have hd_ae : (fun ξ : ℝ ↦ ‖S (ξ : AddCircle T) - w ξ‖ ^ 2) =ᵐ[
      volume.restrict (Set.Ioo (-B) B)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp hdiff_zero
  have h_eqOn_Ioo : Set.EqOn (fun ξ : ℝ ↦ S (ξ : AddCircle T)) w (Set.Ioo (-B) B) := by
    intro ξ₀ hξ₀
    by_contra hne
    let O : Set ℝ := {ξ : ℝ | S (ξ : AddCircle T) ≠ w ξ} ∩ Set.Ioo (-B) B
    have hO_open : IsOpen O := (isOpen_ne_fun hS_real_cont hw_cont).inter isOpen_Ioo
    have hO_null : volume O = 0 := by
      have hae_univ := (ae_restrict_iff' measurableSet_Ioo).mp hd_ae
      refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp hae_univ)
      intro hall
      have hsq0 : ‖S (ξ : AddCircle T) - w ξ‖ ^ 2 = 0 := hall hξ.2
      exact hξ.1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))
    exact (hO_open.measure_pos volume ⟨ξ₀, hne, hξ₀⟩).ne' hO_null
  have h_eqOn_Icc : Set.EqOn (fun ξ : ℝ ↦ S (ξ : AddCircle T)) w (Set.Icc (-B) B) := by
    rw [← closure_Ioo hnegB.ne]
    exact h_eqOn_Ioo.closure hS_real_cont hw_cont
  have hω_mem : ω ∈ Set.Icc (-B) B := abs_le.mp hω
  have heval : S (ω : AddCircle T) = ∫ t : ℝ, g t *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) :=
    (h_eqOn_Icc hω_mem).trans (hw_eq ω)
  rw [← heval]
  dsimp only [S]
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ @fourier T k (ω : AddCircle T) • c k),
    ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp only [c, g]
  simp only [Equiv.neg_apply, neg_neg, smul_eq_mul, fourier_coe_apply]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-j : ℤ) : ℂ) * (ω : ℂ) / (T : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ)) := by
    congr 1; dsimp only [T]; push_cast; rw [div_eq_mul_inv, one_div, inv_inv]; ring
  rw [hexp]
  ring

/-- Combined Shannon Fourier-coefficient and inner-product identity at $x = \frac{\beta}{2} n$. -/
theorem shannon_fourierCoeff_gaborTransform_half_beta {σ β a h ω : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hah : a * h ≤ 1 / 4) (hω : |ω| ≤ 1 / (2 * h))
    {f : ℝ → ℂ} (hf : MemLp f 4 volume) (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) (n : ℤ) :
    (h : ℂ) * (∑' j : ℤ,
        ((‖gaborTransform σ f (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) =
      ⟪Gabor.translateLp (β / 2 * n) ((memLp_two_tensorProd_gaussianPhi hσ ω).toLp
          (tensorProd (gaussianPhi σ) ω)),
        (memLp_two_tensorProd_of_memLp_four hf ω).toLp (tensorProd f ω)⟫_ℂ := by
  obtain ⟨hf2, _⟩ := memLp_two_and_integrable_of_memLp_four_support_Icc hf hf_supp
  rw [shannon_fourierCoeff_gaborTransform_eq hσ hh hah hω hf hf_supp (β / 2 * n),
    fourier_norm_sq_gaborTransform_eq_inner hσ hf2 (memLp_two_tensorProd_of_memLp_four hf ω)
      (β / 2 * n)]

/-- Orthogonal projection onto $V_{\beta/2}^2(\varphi^\sigma_\omega)$ expanded in the canonical
biorthogonal dual basis $(T_{(\beta/2)n}\widetilde{\varphi^\sigma_\omega})_{n \in \mathbb{Z}}$:
$$P_{V_{\beta/2}^2(\varphi^\sigma_\omega)}(u)
  = \sum_{n \in \mathbb{Z}} \langle T_{\frac{\beta}{2}n}\varphi^\sigma_\omega, u \rangle_{L^2}
    \, T_{\frac{\beta}{2}n}\widetilde{\varphi^\sigma_\omega}.$$ -/
theorem hasSum_starProjection_shiftInvariantSubspaceLp_tensorProd {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℤ ↦
        ⟪Gabor.translateLp (β / 2 * n)
            ((memLp_two_tensorProd_gaussianPhi hσ ω).toLp (tensorProd (gaussianPhi σ) ω)), u⟫_ℂ •
          Gabor.translateLp (β / 2 * n)
            ((dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω)))
      ((shiftInvariantSubspaceLp (β / 2)
        (memLp_two_tensorProd_gaussianPhi hσ ω)).starProjection u) := by
  let V := shiftInvariantSubspaceLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω)
  have hu_mem : V.starProjection u ∈ V := Submodule.starProjection_apply_mem V u
  have hsum := hasSum_inner_phi_dualGeneratorLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω)
    (half_pos hβ) (isRieszBasis_tensorProd_gaussianPhi hσ hβ ω) hu_mem
  rw [← dualTensorGaussian_toLp_eq_dualGeneratorLp hσ hβ ω] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hshift_mem : Gabor.translateLp (β / 2 * n)
      ((memLp_two_tensorProd_gaussianPhi hσ ω).toLp (tensorProd (gaussianPhi σ) ω)) ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have horth := inner_eq_zero_symm.mp
    (Submodule.starProjection_inner_eq_zero u _ hshift_mem)
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [horth]

/-- Orthogonal-projection identity for the infinite-lattice operator $\mathcal{P}_\omega$: let
$\sigma, \beta, h > 0$ and $a \in \mathbb{R}$ (in particular $a > 0$) satisfy $a h \le \frac{1}{4}$
and $|\omega| \le \frac{1}{2h}$. For every $f \in L^4(\mathbb{R})$ supported in $[-a, a]$,
$\mathcal{P}_\omega(f)$ (`beyondVProjOp`) equals the orthogonal projection of
$f_\omega \in L^2(\mathbb{R})$ onto $V_{\beta/2}^2(\varphi^\sigma_\omega)$. -/
theorem prop_beyond_V_compact_support {σ β a h ω : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hh : 0 < h)
    (hah : a * h ≤ 1 / 4) (hω : |ω| ≤ 1 / (2 * h))
    {f : ℝ → ℂ} (hf : MemLp f 4 volume) (hf_supp : ∀ t ∉ Set.Icc (-a) a, f t = 0) :
    beyondVProjOp σ β a h ω f =
      (shiftInvariantSubspaceLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω)).starProjection
        ((memLp_two_tensorProd_of_memLp_four hf ω).toLp (tensorProd f ω)) := by
  let V := shiftInvariantSubspaceLp (β / 2) (memLp_two_tensorProd_gaussianPhi hσ ω)
  let fwLp := (memLp_two_tensorProd_of_memLp_four hf ω).toLp (tensorProd f ω)
  let φtildeLp := (dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω)
  let s : ℤ → ℂ := fun n ↦ ∑' j : ℤ,
    ((‖gaborTransform σ f (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))
  have hproj := hasSum_starProjection_shiftInvariantSubspaceLp_tensorProd hσ hβ ω fwLp
  have hterm : (fun n : ℤ ↦
        ⟪Gabor.translateLp (β / 2 * n)
            ((memLp_two_tensorProd_gaussianPhi hσ ω).toLp (tensorProd (gaussianPhi σ) ω)),
          fwLp⟫_ℂ • Gabor.translateLp (β / 2 * n) φtildeLp) =
      fun n : ℤ ↦ (h : ℂ) • (s n • Gabor.translateLp (β / 2 * n) φtildeLp) := by
    ext n
    rw [← shannon_fourierCoeff_gaborTransform_half_beta hσ hh hah hω hf hf_supp n, mul_smul]
  rw [hterm] at hproj
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hscaled : HasSum (fun n : ℤ ↦ s n • Gabor.translateLp (β / 2 * n) φtildeLp)
      ((h : ℂ)⁻¹ • V.starProjection fwLp) := by
    have h1 := hproj.const_smul (h : ℂ)⁻¹
    refine h1.congr_fun fun n ↦ ?_
    rw [inv_smul_smul₀ hh_ne]
  rw [beyondVProjOp_of_support_Icc hσ hβ h ω hf_supp, hscaled.tsum_eq, smul_inv_smul₀ hh_ne]

/-! ### 3. Band-Limited Signals in Paley–Wiener Spaces -/

/-- Tensor-product bandwidth doubling: if $f \in PW_a^2(\mathbb{R})$
(`MeasureTheory.IsPaleyWiener (a / 2) f`), then $f_\omega \in PW_{2a}^2(\mathbb{R})$
(`MeasureTheory.IsPaleyWiener a (tensorProd f ω)`) for every $\omega \in \mathbb{R}$. -/
theorem prop_paleyWiener_tensorProd_bandwidth {a : ℝ} {f : ℝ → ℂ}
    (hf : MeasureTheory.IsPaleyWiener (a / 2) f) (ω : ℝ) :
    MeasureTheory.IsPaleyWiener a (tensorProd f ω) := by
  have htr_lp : MeasureTheory.Lp.IsPaleyWiener (a / 2)
      (Gabor.translateLp ω (hf.memLp_two.toLp f)) :=
    hf.lp_isPaleyWiener.translate ω
  have htr : MeasureTheory.IsPaleyWiener (a / 2) (Gabor.translateFun ω f) :=
    htr_lp.isPaleyWiener_coeFn.of_ae_eq (Gabor.coeFn_translateLp_toLp ω hf.memLp_two)
  have hmul := htr.mul_star hf
  rwa [add_halves a, show (fun t : ℝ ↦ Gabor.translateFun ω f t * star (f t)) = tensorProd f ω from
    (funext (tensorProd_def f ω)).symm] at hmul

/-- Exact supremum of $|\widehat{\varphi^\sigma}|$ on $[t - a/2, t + a/2]$ for $\sigma > 0$ and
$a \ge 0$:
$$\sup_{s \in [t - a/2, t + a/2]} |\mathcal{F}\varphi^\sigma(s)|
  = \sigma \sqrt{2\pi} \exp\!\big(-2\pi^2 \sigma^2 \max(0, |t| - a/2)^2\big).$$ -/
theorem linfNormOn_fourierTransform_gaussianPhi {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) (t : ℝ) :
    linfNormOn (Set.Icc (t - a / 2) (t + a / 2)) (𝓕 (gaussianPhi σ)) =
      σ * Real.sqrt (2 * Real.pi) *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2) := by
  let I : Set ℝ := Set.Icc (t - a / 2) (t + a / 2)
  have hI_ne : I.Nonempty := ⟨t, by linarith, by linarith⟩
  have hnorm : ∀ s : ℝ, ‖𝓕 (gaussianPhi σ) s‖ =
      σ * Real.sqrt (2 * Real.pi) * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * s ^ 2) := fun s ↦ by
    rw [fourierTransform_gaussianPhi hσ s, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 2; ring
  have hbdd : BddAbove (Set.range fun s : I ↦ ‖𝓕 (gaussianPhi σ) s.1‖) := by
    refine ⟨σ * Real.sqrt (2 * Real.pi), ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [hnorm s.1]
    have hnonneg : 0 ≤ 2 * Real.pi ^ 2 * σ ^ 2 * (s.1 : ℝ) ^ 2 := by positivity
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith))
  refine le_antisymm (linfNormOn_le hI_ne fun s hs ↦ ?_) ?_
  · rw [hnorm s]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hst : |t - s| ≤ a / 2 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have htri : |t| ≤ |t - s| + |s| := by
      calc |t| = |(t - s) + s| := by ring_nf
        _ ≤ |t - s| + |s| := abs_add_le _ _
    have hmax_le : max 0 (|t| - a / 2) ≤ |s| := max_le (abs_nonneg s) (by linarith)
    have hsq_le : (max 0 (|t| - a / 2)) ^ 2 ≤ s ^ 2 := by
      calc (max 0 (|t| - a / 2)) ^ 2 ≤ |s| ^ 2 :=
            pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
        _ = s ^ 2 := sq_abs s
    have hcoeff_nonpos : -2 * Real.pi ^ 2 * σ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg Real.pi, sq_nonneg σ]
    exact mul_le_mul_of_nonpos_left hsq_le hcoeff_nonpos
  · by_cases hmid : |t| ≤ a / 2
    · obtain ⟨ht1, ht2⟩ := abs_le.mp hmid
      have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
      have hmax0 : max 0 (|t| - a / 2) = 0 := max_eq_left (by linarith)
      calc σ * Real.sqrt (2 * Real.pi) *
            Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2)
          = ‖𝓕 (gaussianPhi σ) 0‖ := by rw [hmax0, hnorm 0]
        _ ≤ linfNormOn I (𝓕 (gaussianPhi σ)) := norm_le_linfNormOn hbdd h0_mem
    · push Not at hmid
      rcases lt_abs.mp hmid with ht_pos | ht_neg
      · have hs_mem : t - a / 2 ∈ I := ⟨le_rfl, by linarith⟩
        have hmax_pos : max 0 (|t| - a / 2) = t - a / 2 := by
          rw [abs_of_pos (by linarith), max_eq_right (by linarith)]
        calc σ * Real.sqrt (2 * Real.pi) *
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2)
            = ‖𝓕 (gaussianPhi σ) (t - a / 2)‖ := by rw [hmax_pos, hnorm (t - a / 2)]
          _ ≤ linfNormOn I (𝓕 (gaussianPhi σ)) := norm_le_linfNormOn hbdd hs_mem
      · have hs_mem : t + a / 2 ∈ I := ⟨by linarith, le_rfl⟩
        have hmax_neg : max 0 (|t| - a / 2) = -(t + a / 2) := by
          rw [abs_of_neg (by linarith), max_eq_right (by linarith)]
          ring
        calc σ * Real.sqrt (2 * Real.pi) *
              Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2)
            = ‖𝓕 (gaussianPhi σ) (t + a / 2)‖ := by
              rw [hmax_neg, neg_sq, hnorm (t + a / 2)]
          _ ≤ linfNormOn I (𝓕 (gaussianPhi σ)) := norm_le_linfNormOn hbdd hs_mem

private lemma setIntegral_norm_le_sqrt_mul_norm {a : ℝ} (ha : 0 ≤ a)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ ξ in Set.Icc (-(a / 2)) (a / 2), ‖(g : ℝ → ℂ) ξ‖ ≤ Real.sqrt a * ‖g‖ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-(a / 2)) (a / 2))
  have : Fact (volume (Set.Icc (-(a / 2)) (a / 2)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hmem1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa using memLp_const (μ := μ) (p := 2) (1 : ℝ)
  have hmem2 : MemLp (fun ξ : ℝ ↦ ‖(g : ℝ → ℂ) ξ‖) (ENNReal.ofReal 2) μ := by
    simpa using (Lp.memLp g).norm.restrict (Set.Icc (-(a / 2)) (a / 2))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _) hmem1 hmem2
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at hH
  have hμ : μ.real Set.univ = a := by
    simp only [μ, measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]
    rw [max_eq_left (by linarith)]
    ring
  rw [hμ, ← Real.sqrt_eq_rpow] at hH
  have hsq_le : ∫ ξ in Set.Icc (-(a / 2)) (a / 2), ‖(g : ℝ → ℂ) ξ‖ ^ (2 : ℝ) ≤ ‖g‖ ^ 2 := by
    have hcast : (fun ξ : ℝ ↦ ‖(g : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) = fun ξ : ℝ ↦ ‖(g : ℝ → ℂ) ξ‖ ^ 2 :=
      funext fun ξ ↦ Real.rpow_two _
    have hnorm_sq : ‖g‖ ^ 2 = ∫ ξ : ℝ, ‖(g : ℝ → ℂ) ξ‖ ^ 2 := by
      have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      exact integral_congr_ae (.of_forall fun ξ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g ξ))
    rw [hcast, hnorm_sq]
    exact setIntegral_le_integral (Lp.memLp g).norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
  calc ∫ ξ in Set.Icc (-(a / 2)) (a / 2), ‖(g : ℝ → ℂ) ξ‖
      ≤ Real.sqrt a * (∫ ξ in Set.Icc (-(a / 2)) (a / 2),
          ‖(g : ℝ → ℂ) ξ‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := hH
    _ ≤ Real.sqrt a * (‖g‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
    _ = Real.sqrt a * ‖g‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg g)]

/-- **Gaussian Gabor decay for band-limited signals**: if $a > 0$, $\sigma > 0$,
and $f \in PW_a^2(\mathbb{R})$ (`MeasureTheory.IsPaleyWiener (a / 2) f`), then for every
$x, t \in \mathbb{R}$,
$$|\mathcal{G}_\sigma f(x, t)| \le \sqrt{a}\,\|\widehat{f}\|_{L^2}
  \sup_{s \in [t - a/2, t + a/2]} |\widehat{\varphi^\sigma}(s)|$$
and consequently
$$|\mathcal{G}_\sigma f(x, t)| \le \sqrt{a}\,\sigma\sqrt{2\pi}\,\|\widehat{f}\|_{L^2}
  \exp\!\big(-2\pi^2 \sigma^2 \max(0, |t| - a/2)^2\big).$$ -/
theorem prop_paleyWiener_gabor_decay {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf : MeasureTheory.IsPaleyWiener (a / 2) f) (x t : ℝ) :
    ‖gaborTransform σ f x t‖ ≤
        Real.sqrt a * ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ *
          linfNormOn (Set.Icc (t - a / 2) (t + a / 2)) (𝓕 (gaussianPhi σ)) ∧
      ‖gaborTransform σ f x t‖ ≤
        Real.sqrt a * σ * Real.sqrt (2 * Real.pi) *
          ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2) := by
  let φLp : Lp ℂ 2 (volume : Measure ℝ) := (memLp_two_gaussianPhi hσ).toLp (gaussianPhi σ)
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  let φHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ φLp
  let fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ fLp
  let I_t : Set ℝ := Set.Icc (t - a / 2) (t + a / 2)
  let M : ℝ := linfNormOn I_t (𝓕 (gaussianPhi σ))
  have hM_nonneg : 0 ≤ M := linfNormOn_nonneg I_t (𝓕 (gaussianPhi σ))
  have hstft : gaborTransform σ f x t =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) *
        ⟪Gabor.timeFreqShiftLp t (-x) φHat, fHat⟫_ℂ := by
    rw [gaborTransform_def,
      ← Gabor.stft_toLp_eq_stftFun (memLp_two_gaussianPhi hσ) hf.memLp_two x t,
      Gabor.stft_apply, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map,
      Gabor.fourierTransform_timeFreqShiftLp, inner_smul_left]
    congr 1
    rw [starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -2 * Real.pi * Complex.I * (x : ℂ) * (t : ℂ) =
      ((-2 * Real.pi * x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hφHat_ae : (φHat : ℝ → ℂ) =ᵐ[volume] 𝓕 (gaussianPhi σ) :=
    (integrable_gaussianPhi hσ).coeFn_fourier_toLp (memLp_two_gaussianPhi hσ)
  have htfs_ae : (⇑(Gabor.timeFreqShiftLp t (-x) φHat) : ℝ → ℂ) =ᵐ[volume]
      Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) := by
    filter_upwards [Gabor.coeFn_timeFreqShiftLp t (-x) φHat,
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp hφHat_ae]
      with ξ h1 h2
    simp only [Function.comp_apply, Gabor.timeFreqShiftFun_apply] at h1 h2 ⊢
    rw [h1, h2]
  have hinner_eq : ⟪Gabor.timeFreqShiftLp t (-x) φHat, fHat⟫_ℂ =
      ∫ ξ in Set.Icc (-(a / 2)) (a / 2),
        star (Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) ξ) * (fHat : ℝ → ℂ) ξ := by
    rw [L2.inner_def, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [htfs_ae, MeasureTheory.Lp.isPaleyWiener_iff.mp hf.lp_isPaleyWiener]
      with ξ h1 hpw
    by_cases hmem : ξ ∈ Set.Icc (-(a / 2)) (a / 2)
    · rw [Set.indicator_of_mem hmem, h1, RCLike.inner_apply, starRingEnd_apply, mul_comm]
    · have hlt : a / 2 < |ξ| := by
        by_contra hle
        exact hmem (abs_le.mp (not_lt.mp hle))
      rw [Set.indicator_of_notMem hmem, hpw hlt, inner_zero_right]
  have hbdd : BddAbove (Set.range fun s : I_t ↦ ‖𝓕 (gaussianPhi σ) s.1‖) := by
    refine ⟨σ * Real.sqrt (2 * Real.pi), ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp only
    rw [fourierTransform_gaussianPhi hσ s.1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have h1 : ‖gaborTransform σ f x t‖ ≤ Real.sqrt a * ‖fHat‖ * M := by
    rw [hstft, norm_mul, hexp_norm, one_mul, hinner_eq]
    have hint_fHat : IntegrableOn (fun ξ : ℝ ↦ ‖(fHat : ℝ → ℂ) ξ‖)
        (Set.Icc (-(a / 2)) (a / 2)) volume := by
      have : Fact (volume (Set.Icc (-(a / 2)) (a / 2)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      exact ((Lp.memLp fHat).norm.restrict _).integrable one_le_two
    have hpt : ∀ ξ ∈ Set.Icc (-(a / 2)) (a / 2),
        ‖star (Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) ξ) * (fHat : ℝ → ℂ) ξ‖ ≤
          M * ‖(fHat : ℝ → ℂ) ξ‖ := fun ξ hξ ↦ by
      rw [norm_mul, norm_star, Gabor.timeFreqShiftFun_apply, norm_mul,
        show (2 : ℂ) * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * (ξ : ℂ) =
          ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsymm : 𝓕 (gaussianPhi σ) (ξ - t) = 𝓕 (gaussianPhi σ) (t - ξ) := by
        rw [fourierTransform_gaussianPhi hσ, fourierTransform_gaussianPhi hσ]
        congr 2; push_cast; ring
      rw [hsymm]
      have hmem_t : t - ξ ∈ I_t := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      exact mul_le_mul_of_nonneg_right (norm_le_linfNormOn hbdd hmem_t) (norm_nonneg _)
    have hint_lhs : IntegrableOn
        (fun ξ : ℝ ↦ star (Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) ξ) *
          (fHat : ℝ → ℂ) ξ)
        (Set.Icc (-(a / 2)) (a / 2)) volume := by
      have hcont_tfs : Continuous (fun ξ : ℝ ↦
          star (Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) ξ)) := by
        simp_rw [Gabor.timeFreqShiftFun_apply, fourierTransform_gaussianPhi hσ]
        fun_prop
      refine (hint_fHat.const_mul M).mono'
        (hcont_tfs.aestronglyMeasurable.mul (Lp.memLp fHat).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      exact hpt ξ hξ
    calc ‖∫ ξ in Set.Icc (-(a / 2)) (a / 2),
            star (Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) ξ) * (fHat : ℝ → ℂ) ξ‖
        ≤ ∫ ξ in Set.Icc (-(a / 2)) (a / 2),
            ‖star (Gabor.timeFreqShiftFun t (-x) (𝓕 (gaussianPhi σ)) ξ) * (fHat : ℝ → ℂ) ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in Set.Icc (-(a / 2)) (a / 2), M * ‖(fHat : ℝ → ℂ) ξ‖ := by
          refine integral_mono_ae hint_lhs.norm (hint_fHat.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
          exact hpt ξ hξ
      _ = M * ∫ ξ in Set.Icc (-(a / 2)) (a / 2), ‖(fHat : ℝ → ℂ) ξ‖ := integral_const_mul M _
      _ ≤ M * (Real.sqrt a * ‖fHat‖) :=
          mul_le_mul_of_nonneg_left (setIntegral_norm_le_sqrt_mul_norm ha.le fHat) hM_nonneg
      _ = Real.sqrt a * ‖fHat‖ * M := by ring
  refine ⟨h1, ?_⟩
  calc ‖gaborTransform σ f x t‖
      ≤ Real.sqrt a * ‖fHat‖ * M := h1
    _ = Real.sqrt a * σ * Real.sqrt (2 * Real.pi) * ‖fHat‖ *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2) := by
        dsimp only [M, I_t]
        rw [linfNormOn_fourierTransform_gaussianPhi hσ ha.le t]
        ring

/-- Specialization of `prop_paleyWiener_gabor_decay` with prefactor $a$ whenever $a \ge 1$. -/
theorem prop_paleyWiener_gabor_decay_of_one_le {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) {f : ℝ → ℂ}
    (hf : MeasureTheory.IsPaleyWiener (a / 2) f) (x t : ℝ) :
    ‖gaborTransform σ f x t‖ ≤
        a * ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ *
          linfNormOn (Set.Icc (t - a / 2) (t + a / 2)) (𝓕 (gaussianPhi σ)) ∧
      ‖gaborTransform σ f x t‖ ≤
        a * σ * Real.sqrt (2 * Real.pi) *
          ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hsqrt_le : Real.sqrt a ≤ a := by
    nth_rw 2 [← Real.sqrt_sq ha_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨h1, h2⟩ := prop_paleyWiener_gabor_decay ha_pos hσ hf x t
  have hnn := linfNormOn_nonneg (Set.Icc (t - a / 2) (t + a / 2)) (𝓕 (gaussianPhi σ))
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `prop_beyond_V_compact_support`: the indicator signal
$f = \mathbf{1}_{[-1, 1]} \in L^4[-1, 1]$ with $\sigma = \beta = a = 1$, $h = \frac{1}{4}$, and
$\omega = 0$ satisfies all hypotheses of `prop_beyond_V_compact_support` and has nonzero
infinite-lattice projection `beyondVProjOp 1 1 1 (1 / 4) 0 f ≠ 0`. -/
theorem exists_nonzero_compact_support_beyondVProjOp :
    ∃ f : ℝ → ℂ, MemLp f 4 volume ∧ (∀ t ∉ Set.Icc (-1 : ℝ) 1, f t = 0) ∧
      beyondVProjOp 1 1 1 (1 / 4) 0 f ≠ 0 := by
  let f : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))
  have hf_mem : MemLp f 4 volume :=
    memLp_indicator_const 4 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr isCompact_Icc.measure_lt_top.ne)
  have hf_supp : ∀ t ∉ Set.Icc (-1 : ℝ) 1, f t = 0 := fun t ht ↦ Set.indicator_of_notMem ht _
  refine ⟨f, hf_mem, hf_supp, ?_⟩
  rw [prop_beyond_V_compact_support zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) hf_mem hf_supp]
  intro hproj_zero
  let V := shiftInvariantSubspaceLp ((1 : ℝ) / 2)
    (memLp_two_tensorProd_gaussianPhi zero_lt_one 0)
  let fwLp := (memLp_two_tensorProd_of_memLp_four hf_mem 0).toLp (tensorProd f 0)
  let φ₀Lp := (memLp_two_tensorProd_gaussianPhi zero_lt_one 0).toLp (tensorProd (gaussianPhi 1) 0)
  have hφ₀_mem : φ₀Lp ∈ V := by
    dsimp only [V]
    rw [shiftInvariantSubspaceLp_def]
    have h := Submodule.le_topologicalClosure
      (Submodule.span ℂ (Set.range fun n : ℤ ↦ Gabor.translateLp ((1 : ℝ) / 2 * n) φ₀Lp))
      (Submodule.subset_span ⟨0, rfl⟩)
    simpa only [Int.cast_zero, mul_zero, Gabor.translateLp_zero] using h
  have horth := Submodule.starProjection_inner_eq_zero fwLp φ₀Lp hφ₀_mem
  rw [show V.starProjection fwLp = 0 from hproj_zero, sub_zero] at horth
  have hre0 : RCLike.re ⟪fwLp, φ₀Lp⟫_ℂ = 0 := by rw [horth, map_zero]
  have hre_eq : RCLike.re ⟪fwLp, φ₀Lp⟫_ℂ =
      ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-t ^ 2) := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner fwLp φ₀Lp),
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_tensorProd_of_memLp_four hf_mem 0).coeFn_toLp,
      (memLp_two_tensorProd_gaussianPhi zero_lt_one 0).coeFn_toLp] with t h1 h2
    rw [h1, h2, tensorProd_zero, tensorProd_zero, norm_gaussianPhi]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht, show f t = 1 from Set.indicator_of_mem ht _,
        norm_one, one_pow, Complex.ofReal_one, ← Real.exp_nat_mul,
        RCLike.inner_apply (𝕜 := ℂ), map_one, mul_one, RCLike.re_to_complex,
        Complex.ofReal_re]
      congr 1; push_cast; ring
    · simp [f, ht]
  have hpos_int : 0 < ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-t ^ 2) := by
    have hlow : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Real.exp (-1) ≤ Real.exp (-t ^ 2) := fun t ht ↦
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Icc (-1 : ℝ) 1) volume :=
      (Continuous.integrableOn_Icc (by fun_prop))
    have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) (Set.Icc (-1 : ℝ) 1) volume :=
      (Continuous.integrableOn_Icc continuous_const)
    have hle := setIntegral_mono_on hint_const hint_exp measurableSet_Icc hlow
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by norm_num)] at hle
    exact (mul_pos (by norm_num) (Real.exp_pos (-1))).trans_le hle
  linarith

/-- Non-vacuity witness for the Paley–Wiener results (`prop_paleyWiener_tensorProd_bandwidth` and
`prop_paleyWiener_gabor_decay`): for every $a > 0$, $\sigma > 0$, and $\omega \in \mathbb{R}$,
there exists a continuous nonzero signal $f \in PW_a^2(\mathbb{R})$ with $f_\omega \in
PW_{2a}^2(\mathbb{R})$ and positive spectral $L^2$ norm satisfying the Gaussian Gabor bound. -/
theorem exists_nonzero_paleyWiener_beyondV {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (ω : ℝ) :
    ∃ (f : ℝ → ℂ) (hf : MeasureTheory.IsPaleyWiener (a / 2) f),
      Continuous f ∧ 0 < ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ ∧
      MeasureTheory.IsPaleyWiener a (tensorProd f ω) ∧
      ∀ x t : ℝ, ‖gaborTransform σ f x t‖ ≤
        Real.sqrt a * σ * Real.sqrt (2 * Real.pi) *
          ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (max 0 (|t| - a / 2)) ^ 2) := by
  obtain ⟨f, hf_cont, hf_ne, hf_pw⟩ := MeasureTheory.exists_nonzero_isPaleyWiener (half_pos ha)
  refine ⟨f, hf_pw, hf_cont, ?_, prop_paleyWiener_tensorProd_bandwidth hf_pw ω,
    fun x t ↦ (prop_paleyWiener_gabor_decay ha hσ hf_pw x t).2⟩
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, norm_pos_iff]
  intro hlp0
  have hae0 : f =ᵐ[volume] 0 :=
    hf_pw.memLp_two.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero ℂ 2 volume)
  exact hf_ne ((hf_cont.ae_eq_iff_eq volume continuous_const).mp hae0)

end Papers.arxiv_2109_02494
end
