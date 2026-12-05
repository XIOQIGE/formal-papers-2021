module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.HypocoercivityAlgebra
public import Papers.arxiv_2108_11602.StripSobolev

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Explicit Errata Counterexamples on Genuine Mode and Strip Carriers

Formal counterexamples on `ModeL2`, `StripL2`, and smooth $C^\infty \cap L^2(\mathbb{T} \times
\mathbb{R})$ fields demonstrating the four source discrepancies in `arXiv:2108.11602` together with
the corresponding repaired bounds under standard Lean axioms:

1. **Missing $\nu^2$ in Theorem 2.1**:
   `erratum_thmHypo_exponent_counterexample`, `erratum_thmHypo_exponent_counterexample_forall`,
   and `erratum_thmHypo_strip_counterexample`.
2. **Incorrect $\alpha - 4\beta$ vs $\alpha - 16\beta$ in `(330)`**:
   `erratum_I4_strip_counterexample` on `modeChirpedGaussian` and `stripChirpedGaussian`.
3. **Missing factor $1/3$ in `(342)`**: `erratum_I5_strip_counterexample` on `modeGaussian` and
   `stripGaussian`.
4. **Missing 1D Poincaré inequality on $\mathbb{T} \times \mathbb{R}$ in `(549)` and `(610)`**:
   `shearCounterStream`, `shearCounterVel`, `shearCounterVort`,
   `erratum_poincare_shear_counterexample`, `erratum_vorticity_velocity_nonunique`, and
   `erratum_biotSavart_no_bounded_shear_velocity` (showing why smooth $L^2$ vorticity
   $\delta (1 + y^2)^{-1/2}$ admits no bounded or $L^2$ shear velocity solving
   $-\partial_y u_s = \omega_{\mathrm{in}}$, explaining why Theorem 4.1's implicit
   $u_s(0) \in L^2$ / uniform shear bound is genuinely required).
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

/-! ### 1. Exact Modewise Gaussian Evaluations, Symmetries, and Smooth Strip Lifts -/

/-- `modeGaussian` is fixed by complex conjugation `modeConj`. -/
@[simp, grind =] theorem modeConj_modeGaussian : modeConj modeGaussian = modeGaussian :=
  Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeConj modeGaussian, coeFn_modeGaussian] with y h1 h2
    rw [h1, h2, Complex.conj_ofReal]

/-- Vertical derivative of `modeGaussian`: $\partial_y (e^{-y^2/2}) = -y e^{-y^2/2}$. -/
theorem modeDerivY_modeGaussian : modeDerivY modeGaussian = -modeMulY modeGaussian := by
  have hy1 := memModeY_of_memModeY2 memModeY2_modeGaussian
  suffices h : MemModeH1 modeGaussian ∧ modeDerivY modeGaussian = -modeMulY modeGaussian from h.2
  rw [memModeH1_iff_weakDeriv]; intro φ
  let f : ℝ → ℂ := fun y ↦ (Real.exp (-(y ^ 2) / 2) : ℂ)
  let f' : ℝ → ℂ := fun y ↦ -(y : ℂ) * f y
  have hf_d : ∀ y : ℝ, HasDerivAt f (f' y) y := fun y ↦ by
    have hin : HasDerivAt (fun z : ℝ ↦ -(z ^ 2) / 2) (-y) y := by
      simpa using (((hasDerivAt_pow 2 y).fun_neg).div_const 2).congr_deriv (by ring)
    exact ((hin.exp).ofReal_comp).congr_deriv (by dsimp [f, f']; push_cast; ring)
  have hf_m : MemLp f 2 volume := (Lp.memLp modeGaussian).ae_eq coeFn_modeGaussian
  have hf'_m : MemLp f' 2 volume := (Lp.memLp (-modeMulY modeGaussian)).ae_eq <| by
    filter_upwards [Lp.coeFn_neg (modeMulY modeGaussian), coeFn_modeMulY hy1,
      coeFn_modeGaussian] with y h1 h2 h3
    rw [h1, Pi.neg_apply, h2, h3]; dsimp [f, f']; ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ hf_d y) (fun y _ ↦ φ.hasDerivAt y)
    (hf_m.integrable_mul ((SchwartzMap.derivCLM ℂ ℂ φ).memLp 2 volume))
    (hf'_m.integrable_mul (φ.memLp 2 volume)) (hf_m.integrable_mul (φ.memLp 2 volume))
  rw [modeDerivY_schwartz φ, L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (hibp.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [coeFn_modeGaussian,
      (SchwartzMap.derivCLM ℂ ℂ φ).coeFn_toLp 2 volume] with y h1 h2
    rw [h1, h2, SchwartzMap.derivCLM_apply, RCLike.inner_apply]
    dsimp only [f]; rw [Complex.conj_ofReal]; ring
  · filter_upwards [Lp.coeFn_neg (modeMulY modeGaussian), coeFn_modeMulY hy1,
      coeFn_modeGaussian, φ.coeFn_toLp 2 volume] with y h1 h2 h3 h4
    rw [h1, Pi.neg_apply, h2, h3, h4, RCLike.inner_apply]
    dsimp only [f, f']; rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]; ring

/-- Exact squared first-moment norm $\|y g\|_{L^2}^2 = \frac{1}{2}\|g\|_{L^2}^2$ on
`modeGaussian`. -/
theorem norm_modeMulY_modeGaussian_sq_eq :
    ‖modeMulY modeGaussian‖ ^ 2 = (1 / 2) * ‖modeGaussian‖ ^ 2 := by
  have hibp := two_mul_re_inner_modeDerivY_modeMulY
    (memModeH1_of_memModeH2 memModeH2_modeGaussian) (memModeY_of_memModeY2 memModeY2_modeGaussian)
  rw [modeDerivY_modeGaussian, inner_neg_left, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.neg_re,
    Complex.ofReal_re] at hibp
  linarith

/-- Exact squared norm $\|y \partial_y g\|_{L^2}^2 = \frac{3}{4}\|g\|_{L^2}^2$ on
`modeGaussian`. -/
theorem norm_modeMulY_modeDerivY_modeGaussian_sq_eq :
    ‖modeMulY (modeDerivY modeGaussian)‖ ^ 2 = (3 / 4) * ‖modeGaussian‖ ^ 2 := by
  have hg2 := memModeH2_modeGaussian; have hy2 := memModeY2_modeGaussian
  have hdy := memModeY_modeDerivY hg2 hy2
  have hmy : modeMulY (modeDerivY modeGaussian) = -modeMulY2 modeGaussian := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeMulY hdy, Lp.coeFn_neg (modeMulY2 modeGaussian),
      coeFn_modeMulY2 hy2, modeDerivY_modeGaussian ▸ Lp.coeFn_neg (modeMulY modeGaussian),
      coeFn_modeMulY (memModeY_of_memModeY2 hy2)] with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.neg_apply, h3, h4, Pi.neg_apply, h5]; ring
  have hcub := two_mul_re_inner_modeMulY2_modeMulY_modeDerivY (memModeH1_of_memModeH2 hg2) hy2 hdy
  rw [hmy, inner_neg_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hcub
  rw [hmy, norm_neg]; linarith [norm_modeMulY_modeGaussian_sq_eq]

private lemma re_inner_I_mul_of_modeConj {u v : ModeL2} (hu : modeConj u = u)
    (hv : modeConj v = v) (j : ℤ) : (⟪u, (Complex.I * (j : ℂ)) • v⟫_ℂ).re = 0 := by
  have hconj : starRingEnd ℂ ⟪u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [inner_conj_symm]; conv_rhs => rw [← hu, ← hv, inner_modeConj]
  have him : (⟪u, v⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  rw [inner_smul_right]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, him]; ring

/-- The cross inner product vanishes on `modeGaussian` for every mode $j$. -/
@[simp, grind =] theorem modeCrossInner_modeGaussian (j : ℤ) :
    modeCrossInner j modeGaussian = 0 := by
  rw [modeCrossInner_def]
  exact re_inner_I_mul_of_modeConj
    (by rw [← modeDerivY_modeConj (memModeH1_of_memModeH2 memModeH2_modeGaussian),
      modeConj_modeGaussian])
    (by rw [← modeMulY_modeConj (memModeY_of_memModeY2 memModeY2_modeGaussian),
      modeConj_modeGaussian]) j

/-- The viscous cross inner product vanishes on `modeGaussian` for every mode $j$. -/
@[simp, grind =] theorem re_inner_modeLaplacian_modeMulY_deriv_modeGaussian (j : ℤ) :
    (⟪modeLaplacian j modeGaussian,
      (Complex.I * (j : ℂ)) • modeMulY (modeDerivY modeGaussian)⟫_ℂ).re = 0 := by
  have hd := memModeY_modeDerivY memModeH2_modeGaussian memModeY2_modeGaussian
  exact re_inner_I_mul_of_modeConj
    (by rw [← modeLaplacian_modeConj j memModeH2_modeGaussian, modeConj_modeGaussian])
    (by rw [← modeMulY_modeConj hd,
      ← modeDerivY_modeConj (memModeH1_of_memModeH2 memModeH2_modeGaussian),
      modeConj_modeGaussian]) j

/-- Conjugation symmetry of `modeHypoTermI4` between modes $j$ and $-j$. -/
theorem modeHypoTermI4_modeConj (α β ν t : ℝ) {j : ℤ} {w : ModeL2} (hw : MemModeH1 w)
    (hy : j ≠ 0 → MemModeY w) :
    modeHypoTermI4 α β ν t (-j) (modeConj w) = modeHypoTermI4 α β ν t j w := by
  have hy_norm : ((-j : ℤ) : ℝ) ^ 2 * ‖modeMulY (modeConj w)‖ ^ 2 =
      (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 := by
    by_cases hj : j = 0; · subst hj; simp
    · rw [modeMulY_modeConj (hy hj)]; simp
  rw [modeHypoTermI4_def, modeHypoTermI4_def, modeGradNormSq_modeConj hw,
    modeCrossInner_modeConj hw hy, hy_norm, modeStreamDy_neg_mode, modeStreamDy_modeConj,
    norm_modeConj, Int.cast_neg, neg_sq]

/-- Conjugation symmetry of `modeHypoTermI5` between modes $j$ and $-j$. -/
theorem modeHypoTermI5_modeConj (β γ ν t : ℝ) {j : ℤ} {w : ModeL2}
    (hy : j ≠ 0 → MemModeY w) :
    modeHypoTermI5 β γ ν t (-j) (modeConj w) = modeHypoTermI5 β γ ν t j w := by
  have hy_norm : ((-j : ℤ) : ℝ) ^ 2 * ‖modeMulY (modeConj w)‖ ^ 2 =
      (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 := by
    by_cases hj : j = 0; · subst hj; simp
    · rw [modeMulY_modeConj (hy hj)]; simp
  rw [modeHypoTermI5_def, modeHypoTermI5_def, hy_norm, modeStreamDy_neg_mode,
    modeStreamDy_modeConj, norm_modeConj, modeStreamGradDxNormSq_modeConj, Int.cast_neg, neg_sq]

private lemma modeHypoDerivRHS_neg_modeGaussian (α β γ ν t : ℝ) :
    modeHypoDerivRHS α β γ ν t (-1) modeGaussian =
      modeHypoDerivRHS α β γ ν t 1 modeGaussian := by
  rw [modeHypoDerivRHS_def, modeHypoDerivRHS_def, modeCrossInner_modeGaussian,
    modeCrossInner_modeGaussian, re_inner_modeLaplacian_modeMulY_deriv_modeGaussian,
    re_inner_modeLaplacian_modeMulY_deriv_modeGaussian, modeLaplacian_neg_mode,
    modeStreamDy_neg_mode, modeGradNormSq_def, modeGradNormSq_def, modeStreamGradDxNormSq_def,
    modeStreamGradDxNormSq_def, modeStreamDx_neg_mode, modeStreamDy_neg_mode]
  simp

/-- First-band Gaussian strip field `embedModePosCLM 1 modeGaussian` in `StripL2`. -/
def stripGaussian : StripL2 := embedModePosCLM 1 modeGaussian
lemma stripGaussian_def : stripGaussian = embedModePosCLM 1 modeGaussian := by rfl

/-- First-band chirped Gaussian strip field `embedModePosCLM 1 modeChirpedGaussian` in
`StripL2`. -/
def stripChirpedGaussian : StripL2 := embedModePosCLM 1 modeChirpedGaussian
lemma stripChirpedGaussian_def :
    stripChirpedGaussian = embedModePosCLM 1 modeChirpedGaussian := by rfl

/-- Classical smooth $L^2(\mathbb{T} \times \mathbb{R})$ representative of `stripGaussian`. -/
def stripGaussianClass (z : PeriodicStrip) : ℝ :=
  2 * Real.exp (-(z.2 ^ 2) / 2) * (fourier (1 : ℤ) z.1).re
lemma stripGaussianClass_def (z : PeriodicStrip) :
    stripGaussianClass z = 2 * Real.exp (-(z.2 ^ 2) / 2) * (fourier (1 : ℤ) z.1).re := by rfl

/-- Classical smooth $L^2(\mathbb{T} \times \mathbb{R})$ representative of
`stripChirpedGaussian`. -/
def stripChirpedClass (z : PeriodicStrip) : ℝ :=
  2 * (Complex.exp ((((-1 : ℂ) + 3 * Complex.I) / 2) * (z.2 : ℂ) ^ 2) *
    fourier (1 : ℤ) z.1).re
lemma stripChirpedClass_def (z : PeriodicStrip) :
    stripChirpedClass z =
      2 * (Complex.exp ((((-1 : ℂ) + 3 * Complex.I) / 2) * (z.2 : ℂ) ^ 2) *
        fourier (1 : ℤ) z.1).re := by rfl

/-- Smoothness ($C^\infty$) of `liftStrip stripGaussianClass`. -/
theorem contDiff_stripGaussianClass : ContDiff ℝ (⊤ : ℕ∞) (liftStrip stripGaussianClass) := by
  have heq : liftStrip stripGaussianClass =
      fun p : ℝ × ℝ ↦ 2 * Real.exp (-(p.2 ^ 2) / 2) * Real.cos p.1 := funext fun p ↦ by
    change 2 * Real.exp (-(p.2 ^ 2) / 2) * (fourier (1 : ℤ) (p.1 : Torus2Pi)).re = _
    rw [fourier_torus2Pi_coe, Int.cast_one, mul_one, mul_comm Complex.I (p.1 : ℂ),
      Complex.exp_ofReal_mul_I_re]
  rw [heq]
  exact (contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_snd.pow 2).neg.div_const 2))).mul
    (Real.contDiff_cos.comp contDiff_fst)

/-- Smoothness ($C^\infty$) of `liftStrip stripChirpedClass`. -/
theorem contDiff_stripChirpedClass : ContDiff ℝ (⊤ : ℕ∞) (liftStrip stripChirpedClass) := by
  have heq : liftStrip stripChirpedClass = fun p : ℝ × ℝ ↦
      2 * (Complex.exp ((((-1 : ℂ) + 3 * Complex.I) / 2) * (p.2 : ℂ) ^ 2) *
        Complex.exp (Complex.I * (p.1 : ℂ))).re := funext fun p ↦ by
    change 2 * (Complex.exp _ * fourier (1 : ℤ) (p.1 : Torus2Pi)).re = _
    rw [fourier_torus2Pi_coe, Int.cast_one, mul_one]
  rw [heq]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((Complex.contDiff_exp.comp
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2))).mul
      (Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)))))

private lemma ae_strip_of_ae_y' {P : ℝ → Prop} (h : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ z : PeriodicStrip ∂(volume : Measure PeriodicStrip), P z.2 := by
  rw [Measure.volume_eq_prod]
  exact (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually h

/-- `stripGaussianClass` belongs to $L^2(\mathbb{T} \times \mathbb{R})$ and represents
`stripGaussian`. -/
theorem memLp_stripGaussianClass :
    MemLp stripGaussianClass 2 (volume : Measure PeriodicStrip) := by
  refine (Lp.memLp stripGaussian).ae_eq ?_
  filter_upwards [coeFn_embedModePosCLM one_ne_zero modeGaussian,
    ae_strip_of_ae_y' coeFn_modeGaussian] with z h1 h2
  rw [stripGaussian_def, h1, h2, stripGaussianClass_def, Nat.cast_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

theorem memLp_stripGaussianClass_toLp_eq :
    memLp_stripGaussianClass.toLp stripGaussianClass = stripGaussian :=
  Lp.ext_iff.mpr <| by
    filter_upwards [memLp_stripGaussianClass.coeFn_toLp,
      coeFn_embedModePosCLM one_ne_zero modeGaussian,
      ae_strip_of_ae_y' coeFn_modeGaussian] with z h0 h1 h2
    rw [h0, stripGaussian_def, h1, h2, stripGaussianClass_def, Nat.cast_one,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- `stripChirpedClass` belongs to $L^2(\mathbb{T} \times \mathbb{R})$ and represents
`stripChirpedGaussian`. -/
theorem memLp_stripChirpedClass :
    MemLp stripChirpedClass 2 (volume : Measure PeriodicStrip) := by
  refine (Lp.memLp stripChirpedGaussian).ae_eq ?_
  filter_upwards [coeFn_embedModePosCLM one_ne_zero modeChirpedGaussian,
    ae_strip_of_ae_y' coeFn_modeChirpedGaussian] with z h1 h2
  rw [stripChirpedGaussian_def, h1, h2, stripChirpedClass_def, Nat.cast_one]

theorem memLp_stripChirpedClass_toLp_eq :
    memLp_stripChirpedClass.toLp stripChirpedClass = stripChirpedGaussian :=
  Lp.ext_iff.mpr <| by
    filter_upwards [memLp_stripChirpedClass.coeFn_toLp,
      coeFn_embedModePosCLM one_ne_zero modeChirpedGaussian,
      ae_strip_of_ae_y' coeFn_modeChirpedGaussian] with z h0 h1 h2
    rw [h0, stripChirpedGaussian_def, h1, h2, stripChirpedClass_def, Nat.cast_one]

private lemma embedModePosCLM_one_props {w : ModeL2} (hw_ne : w ≠ 0)
    (hw_dom : MemModePoiseuilleDomain 1 w) :
    embedModePosCLM 1 w ≠ 0 ∧ MemStripH1 (embedModePosCLM 1 w) ∧
      (∀ j : ℤ, MemModePoiseuilleDomain j (stripModeCLM j (embedModePosCLM 1 w))) ∧
      ‖stripPartialX (embedModePosCLM 1 w)‖ ^ 2 = 4 * Real.pi * ((1 : ℝ) ^ 2 * ‖w‖ ^ 2) ∧
      stripGradNormSq (embedModePosCLM 1 w) = 4 * Real.pi * modeGradNormSq 1 w ∧
      ‖stripPartialX (stripStreamDy (embedModePosCLM 1 w))‖ ^ 2 =
        4 * Real.pi * ((1 : ℝ) ^ 2 * ‖modeStreamDy 1 w‖ ^ 2) ∧
      ‖stripVelNonzeroX (embedModePosCLM 1 w)‖ ^ 2 +
        ‖stripVelNonzeroY (embedModePosCLM 1 w)‖ ^ 2 =
        4 * Real.pi * modeStreamGradDxNormSq 1 w := by
  set f : StripL2 := embedModePosCLM 1 w
  have hf1_nat : stripModeCLM ((1 : ℕ) : ℤ) f = w :=
    stripModeCLM_embedModePosCLM_pos one_ne_zero w
  have hf1 : stripModeCLM (1 : ℤ) f = w := by simpa only [Nat.cast_one] using hf1_nat
  have hf_proj : projModeL2 1 f = f := by
    rw [projModeL2_def, ContinuousLinearMap.comp_apply, hf1_nat]
  have hf_ne : f ≠ 0 := fun h0 ↦ hw_ne <| by
    have h1 := congrArg (stripModeCLM 1) h0; rwa [map_zero, hf1] at h1
  have hf_h1 : MemStripH1 f := by
    rw [← hf_proj]
    exact memStripH1_projModeL2_of_memModeH1 (hf1_nat ▸ memModeH1_of_memModeH2 hw_dom.1)
  have hf_dom : ∀ j : ℤ, MemModePoiseuilleDomain j (stripModeCLM j f) := fun j ↦ by
    by_cases hj : j.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp hj with rfl | rfl
      · simpa only [Nat.cast_one, hf1] using hw_dom
      · rw [Nat.cast_one, stripModeCLM_neg_eq_modeConj, hf1]
        exact memModePoiseuilleDomain_modeConj hw_dom
    · rw [stripModeCLM_embedModePosCLM_other one_ne_zero hj]; exact memModePoiseuilleDomain_zero j
  have hpx : ‖stripPartialX f‖ ^ 2 = 4 * Real.pi * ((1 : ℝ) ^ 2 * ‖w‖ ^ 2) := by
    conv_lhs => rw [← hf_proj]
    rw [norm_stripPartialX_projModeL2, mul_pow, norm_projModeL2_sq one_ne_zero f, hf1_nat]; ring
  have hgrad : stripGradNormSq f = 4 * Real.pi * modeGradNormSq 1 w := by
    conv_lhs => rw [← hf_proj]
    rw [stripGradNormSq_projModeL2 one_ne_zero (hf1_nat ▸ memModeH1_of_memModeH2 hw_dom.1),
      hf1_nat, modeGradNormSq_def]
    simp
  have hxdy : ‖stripPartialX (stripStreamDy f)‖ ^ 2 =
      4 * Real.pi * ((1 : ℝ) ^ 2 * ‖modeStreamDy 1 w‖ ^ 2) := by
    have hp : projModeL2 1 (stripStreamDy f) = stripStreamDy f := by
      rw [← stripStreamDy_projModeL2, hf_proj]
    conv_lhs => rw [← hp]
    rw [norm_stripPartialX_projModeL2, mul_pow, norm_projModeL2_sq one_ne_zero,
      stripModeCLM_stripStreamDy, hf1_nat, Nat.cast_one]; ring
  have hvel : ‖stripVelNonzeroX f‖ ^ 2 + ‖stripVelNonzeroY f‖ ^ 2 =
      4 * Real.pi * modeStreamGradDxNormSq 1 w := by
    rw [norm_stripVelNonzero_sq_eq_streamGrad_sq, ← hf_proj,
      norm_stripStreamGrad_projModeL2_sq one_ne_zero f, hf1_nat, Nat.cast_one,
      modeStreamGradDxNormSq_def]
    simp
  exact ⟨hf_ne, hf_h1, hf_dom, hpx, hgrad, hxdy, hvel⟩

private lemma stripModeSum_embedModePosCLM_one (F : ℤ → ModeL2 → ℝ) (w : ModeL2)
    (h0 : ∀ j, F j 0 = 0) (hconj : F (-1) (modeConj w) = F 1 w) :
    2 * Real.pi * ∑' j : ℤ, F j (stripModeCLM j (embedModePosCLM 1 w)) = 4 * Real.pi * F 1 w := by
  have hne : (-1 : ℤ) ≠ 1 := by decide
  have hf1 : stripModeCLM 1 (embedModePosCLM 1 w) = w := by
    simpa only [Nat.cast_one] using stripModeCLM_embedModePosCLM_pos one_ne_zero w
  rw [tsum_eq_sum (s := ({1, -1} : Finset ℤ)) fun j hj ↦ by
      have hnat : j.natAbs ≠ 1 := fun h ↦ by
        rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp at hj
      rw [stripModeCLM_embedModePosCLM_other one_ne_zero hnat, h0],
    Finset.sum_pair hne.symm, hf1, stripModeCLM_neg_eq_modeConj, hf1, hconj]
  ring

/-! ### 2. Counterexample 1: Missing $\nu^2$ in Theorem 2.1 -/

/-- Parseval sum of the modewise hypocoercivity time derivatives on `StripL2`. -/
def stripHypoDerivRHS (α β γ ν t : ℝ) (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, modeHypoDerivRHS α β γ ν t j (stripModeCLM j f)
lemma stripHypoDerivRHS_def (α β γ ν t : ℝ) (f : StripL2) :
    stripHypoDerivRHS α β γ ν t f =
      2 * Real.pi * ∑' j : ℤ, modeHypoDerivRHS α β γ ν t j (stripModeCLM j f) := by rfl

private lemma modeHypoDerivRHS_zero (α β γ ν t : ℝ) (j : ℤ) :
    modeHypoDerivRHS α β γ ν t j 0 = 0 := by
  rw [modeHypoDerivRHS_def]; simp [modeGradNormSq_zero, modeCrossInner_zero,
    modeStreamGradDxNormSq_zero]

private lemma modeHypoDerivRHS_modeGaussian_one (α β γ ν t : ℝ) :
    modeHypoDerivRHS α β γ ν t 1 modeGaussian =
      (-ν + α * ν / 2) * modeGradNormSq 1 modeGaussian +
        (-α * ν ^ 2 * ‖modeLaplacian 1 modeGaussian‖ ^ 2) * t +
        (-2 * β * ν * ‖modeGaussian‖ ^ 2 - 8 * β * ν * ‖modeStreamDy 1 modeGaussian‖ ^ 2 +
          (3 / 4) * γ * ν * ‖modeGaussian‖ ^ 2 +
          3 * γ * ν * modeStreamGradDxNormSq 1 modeGaussian) * t ^ 2 -
        (9 / 4) * γ * ν ^ 2 * ‖modeGaussian‖ ^ 2 * t ^ 3 := by
  rw [modeHypoDerivRHS_def, modeCrossInner_modeGaussian,
    re_inner_modeLaplacian_modeMulY_deriv_modeGaussian, Int.cast_one, one_pow, one_mul,
    norm_modeMulY_modeGaussian_sq_eq, norm_modeMulY_modeDerivY_modeGaussian_sq_eq]
  ring

/-- Universal counterexample to the missing-$\nu^2$ bound `(204)` for every
$\varepsilon \in (0, 1/36)$ and $\nu \in (0, 4/9)$ on `modeGaussian`. -/
theorem erratum_thmHypo_exponent_counterexample_forall {ε ν : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 36)
    (hν0 : 0 < ν) (hν : ν < 4 / 9) :
    SatisfiesHypoParamConds (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ∧
      MemModePoiseuilleDomain 1 modeGaussian ∧ modeGaussian ≠ 0 ∧
      ∃ t : ℝ, 0 < t ∧
        modeHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian >
          -(hypoGamma ε) * ν * t ^ 3 * ((1 : ℝ) ^ 2 * ‖modeGaussian‖ ^ 2) ∧
        modeHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian ≤
          -(hypoGamma ε) * ν ^ 2 * t ^ 3 * ((1 : ℝ) ^ 2 * ‖modeGaussian‖ ^ 2) := by
  have hcond := satisfiesHypoParamConds_of_lt hε0 hε
  refine ⟨hcond, memModePoiseuilleDomain_modeGaussian 1, modeGaussian_ne_zero, ?_⟩
  set α := hypoAlpha ε; set β := hypoBeta ε; set γ := hypoGamma ε
  set c₀ := (-ν + α * ν / 2) * modeGradNormSq 1 modeGaussian
  set c₁ := -α * ν ^ 2 * ‖modeLaplacian 1 modeGaussian‖ ^ 2
  set c₂ := -2 * β * ν * ‖modeGaussian‖ ^ 2 - 8 * β * ν * ‖modeStreamDy 1 modeGaussian‖ ^ 2 +
    (3 / 4) * γ * ν * ‖modeGaussian‖ ^ 2 + 3 * γ * ν * modeStreamGradDxNormSq 1 modeGaussian
  have hγ : 0 < γ := by rw [show γ = hypoGamma ε from rfl, hypoGamma_apply]; positivity
  have hg_pos : 0 < ‖modeGaussian‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr modeGaussian_ne_zero)
  set c₃ := γ * ν * (1 - (9 / 4) * ν) * ‖modeGaussian‖ ^ 2
  have hc₃ : 0 < c₃ := mul_pos (mul_pos (mul_pos hγ hν0) (by linarith)) hg_pos
  set t : ℝ := max 1 ((|c₀| + |c₁| + |c₂| + 1) / c₃)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have hct : |c₀| + |c₁| + |c₂| + 1 ≤ c₃ * t :=
    (div_le_iff₀ hc₃).mp (le_max_right _ _) |>.trans_eq (mul_comm _ _)
  have hbd0 : -|c₀| * t ^ 2 ≤ c₀ := by nlinarith [neg_abs_le c₀, abs_nonneg c₀]
  have hbd1 : -|c₁| * t ^ 2 ≤ c₁ * t := by
    have h1 : t ≤ t ^ 2 := by nlinarith
    have h2 : -|c₁| * t ^ 2 ≤ -|c₁| * t :=
      mul_le_mul_of_nonpos_left h1 (by linarith [abs_nonneg c₁])
    exact h2.trans (mul_le_mul_of_nonneg_right (neg_abs_le c₁) ht0.le)
  have hbd2 : -|c₂| * t ^ 2 ≤ c₂ * t ^ 2 := by nlinarith [neg_abs_le c₂, sq_nonneg t]
  have hdiff : modeHypoDerivRHS α β γ ν t 1 modeGaussian -
      (-γ * ν * t ^ 3 * ((1 : ℝ) ^ 2 * ‖modeGaussian‖ ^ 2)) =
      c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 := by
    rw [modeHypoDerivRHS_modeGaussian_one]; dsimp only [c₀, c₁, c₂, c₃]; ring
  have hpos : 0 < c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 := by
    have hmul : (|c₀| + |c₁| + |c₂| + 1) * t ^ 2 ≤ c₃ * t ^ 3 :=
      (mul_le_mul_of_nonneg_right hct (sq_nonneg t)).trans_eq (by ring)
    nlinarith
  have hrep := modeHypoDerivRHS_le hcond hν0.le ht0.le (memModePoiseuilleDomain_modeGaussian 1)
  rw [Int.cast_one] at hrep
  exact ⟨t, ht0, by linarith, hrep⟩

/-- Explicit counterexample to `(204)` at $\varepsilon = 1/40$, $\nu = 1/4$ on `modeGaussian`. -/
theorem erratum_thmHypo_exponent_counterexample :
    let ε : ℝ := 1 / 40; let ν : ℝ := 1 / 4
    0 < ε ∧ ε < 1 / 36 ∧ 0 < ν ∧ ν < 1 ∧
      SatisfiesHypoParamConds (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ∧
      MemModePoiseuilleDomain 1 modeGaussian ∧ modeGaussian ≠ 0 ∧
      ∃ t : ℝ, 0 < t ∧
        modeHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian >
          -(hypoGamma ε) * ν * t ^ 3 * ((1 : ℝ) ^ 2 * ‖modeGaussian‖ ^ 2) ∧
        modeHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian ≤
          -(hypoGamma ε) * ν ^ 2 * t ^ 3 * ((1 : ℝ) ^ 2 * ‖modeGaussian‖ ^ 2) := by
  obtain ⟨hcond, hdom, hne, ht⟩ := erratum_thmHypo_exponent_counterexample_forall
    (ε := (1 / 40 : ℝ)) (ν := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcond, hdom, hne, ht⟩

/-- Classical smooth $L^2(\mathbb{T} \times \mathbb{R})$ strip lift of Counterexample 1 on
`stripGaussian`. -/
theorem erratum_thmHypo_strip_counterexample :
    let ε : ℝ := 1 / 40; let ν : ℝ := 1 / 4
    ContDiff ℝ (⊤ : ℕ∞) (liftStrip stripGaussianClass) ∧
      memLp_stripGaussianClass.toLp stripGaussianClass = stripGaussian ∧
      stripGaussian ≠ 0 ∧ MemStripH1 stripGaussian ∧
      (∀ j : ℤ, MemModePoiseuilleDomain j (stripModeCLM j stripGaussian)) ∧
      ∃ t : ℝ, 0 < t ∧
        stripHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t stripGaussian >
          -(hypoGamma ε) * ν * t ^ 3 * ‖stripPartialX stripGaussian‖ ^ 2 ∧
        stripHypoDerivRHS (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ν t stripGaussian ≤
          -(hypoGamma ε) * ν ^ 2 * t ^ 3 * ‖stripPartialX stripGaussian‖ ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, t, ht0, hgt, hle⟩ := erratum_thmHypo_exponent_counterexample
  have hprops := embedModePosCLM_one_props modeGaussian_ne_zero
    (memModePoiseuilleDomain_modeGaussian 1)
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hsum := stripModeSum_embedModePosCLM_one
    (fun j w ↦ modeHypoDerivRHS (hypoAlpha (1 / 40)) (hypoBeta (1 / 40)) (hypoGamma (1 / 40))
      (1 / 4) t j w) modeGaussian (modeHypoDerivRHS_zero _ _ _ _ _) (by
      rw [modeConj_modeGaussian]; exact modeHypoDerivRHS_neg_modeGaussian _ _ _ _ _)
  refine ⟨contDiff_stripGaussianClass, memLp_stripGaussianClass_toLp_eq, hprops.1, hprops.2.1,
    hprops.2.2.1, t, ht0, ?_, ?_⟩
  · rw [stripGaussian_def, stripHypoDerivRHS_def, hsum, hprops.2.2.2.1]
    nlinarith [mul_lt_mul_of_pos_left hgt h4pi]
  · rw [stripGaussian_def, stripHypoDerivRHS_def, hsum, hprops.2.2.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hle h4pi.le]

/-! ### 3. Counterexample 2: Incorrect $\alpha - 4\beta$ vs $\alpha - 16\beta$ in `(330)` -/

/-- Parseval sum of the modewise hypocoercivity term $I_4$ on `StripL2`. -/
def stripHypoTermI4 (α β ν t : ℝ) (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, modeHypoTermI4 α β ν t j (stripModeCLM j f)
lemma stripHypoTermI4_def (α β ν t : ℝ) (f : StripL2) :
    stripHypoTermI4 α β ν t f =
      2 * Real.pi * ∑' j : ℤ, modeHypoTermI4 α β ν t j (stripModeCLM j f) := by rfl

private lemma modeHypoTermI4_zero (α β ν t : ℝ) (j : ℤ) :
    modeHypoTermI4 α β ν t j 0 = 0 := by
  rw [modeHypoTermI4_def]; simp [modeGradNormSq_zero, modeCrossInner_zero]

/-- Counterexample on `modeChirpedGaussian` and smooth strip field `stripChirpedGaussian`
showing `(330)` fails strictly at $\varepsilon = 1/40$, $\nu = 1/4$, $t = 4$ while the repaired
$\alpha - 16\beta$ bound holds. -/
theorem erratum_I4_strip_counterexample :
    let ε : ℝ := 1 / 40; let ν : ℝ := 1 / 4; let t : ℝ := 4
    0 < ε ∧ ε < 1 / 36 ∧ 0 < ν ∧ ν < 1 ∧
      SatisfiesHypoParamConds (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ∧
      modeChirpedGaussian ≠ 0 ∧ MemModePoiseuilleDomain 1 modeChirpedGaussian ∧
      ContDiff ℝ (⊤ : ℕ∞) (liftStrip stripChirpedClass) ∧
      memLp_stripChirpedClass.toLp stripChirpedClass = stripChirpedGaussian ∧
      stripChirpedGaussian ≠ 0 ∧ MemStripH1 stripChirpedGaussian ∧
      (∀ j : ℤ, MemModePoiseuilleDomain j (stripModeCLM j stripChirpedGaussian)) ∧
      modeHypoTermI4 (hypoAlpha ε) (hypoBeta ε) ν t 1 modeChirpedGaussian >
        -(ν / 2) * (hypoAlpha ε - 4 * hypoBeta ε) * modeGradNormSq 1 modeChirpedGaussian -
          (hypoBeta ε / 2) * ν * t ^ 2 * ((1 : ℝ) ^ 2 * ‖modeMulY modeChirpedGaussian‖ ^ 2) -
          2 * hypoBeta ε * ν * t ^ 2 * ((1 : ℝ) ^ 2 * ‖modeStreamDy 1 modeChirpedGaussian‖ ^ 2) ∧
      modeHypoTermI4 (hypoAlpha ε) (hypoBeta ε) ν t 1 modeChirpedGaussian ≤
        -(ν / 2) * (hypoAlpha ε - 16 * hypoBeta ε) * modeGradNormSq 1 modeChirpedGaussian -
          (hypoBeta ε / 2) * ν * t ^ 2 * ((1 : ℝ) ^ 2 * ‖modeMulY modeChirpedGaussian‖ ^ 2) -
          2 * hypoBeta ε * ν * t ^ 2 * ((1 : ℝ) ^ 2 * ‖modeStreamDy 1 modeChirpedGaussian‖ ^ 2) ∧
      stripHypoTermI4 (hypoAlpha ε) (hypoBeta ε) ν t stripChirpedGaussian >
        -(ν / 2) * (hypoAlpha ε - 4 * hypoBeta ε) * stripGradNormSq stripChirpedGaussian -
          (hypoBeta ε / 2) * ν * t ^ 2 *
            (4 * Real.pi * ((1 : ℝ) ^ 2 * ‖modeMulY modeChirpedGaussian‖ ^ 2)) -
          2 * hypoBeta ε * ν * t ^ 2 *
            ‖stripPartialX (stripStreamDy stripChirpedGaussian)‖ ^ 2 ∧
      stripHypoTermI4 (hypoAlpha ε) (hypoBeta ε) ν t stripChirpedGaussian ≤
        -(ν / 2) * (hypoAlpha ε - 16 * hypoBeta ε) * stripGradNormSq stripChirpedGaussian -
          (hypoBeta ε / 2) * ν * t ^ 2 *
            (4 * Real.pi * ((1 : ℝ) ^ 2 * ‖modeMulY modeChirpedGaussian‖ ^ 2)) -
          2 * hypoBeta ε * ν * t ^ 2 *
            ‖stripPartialX (stripStreamDy stripChirpedGaussian)‖ ^ 2 := by
  have hcond := satisfiesHypoParamConds_of_lt (ε := 1 / 40) (by norm_num) (by norm_num)
  have hβ : 0 < hypoBeta (1 / 40) := by rw [hypoBeta_apply]; positivity
  have hgt := modeHypoTermI4_gt_unrepaired (hypoAlpha (1 / 40)) hβ (by norm_num : (0 : ℝ) < 1 / 4)
  have hle := modeHypoTermI4_le_repaired hcond (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 4) 1 modeChirpedGaussian
  rw [Int.cast_one] at hle
  have hdom := memModePoiseuilleDomain_modeChirpedGaussian 1
  have hprops := embedModePosCLM_one_props modeChirpedGaussian_ne_zero hdom
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hsum := stripModeSum_embedModePosCLM_one
    (fun j w ↦ modeHypoTermI4 (hypoAlpha (1 / 40)) (hypoBeta (1 / 40)) (1 / 4) 4 j w)
    modeChirpedGaussian (modeHypoTermI4_zero _ _ _ _)
    (modeHypoTermI4_modeConj _ _ _ _ (memModeH1_of_memModeH2 hdom.1)
      (fun hj ↦ memModeY_of_memModeY2 (hdom.2 hj)))
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcond, modeChirpedGaussian_ne_zero,
    hdom, contDiff_stripChirpedClass, memLp_stripChirpedClass_toLp_eq, hprops.1, hprops.2.1,
    hprops.2.2.1, hgt, hle, ?_, ?_⟩
  · rw [stripChirpedGaussian_def, stripHypoTermI4_def, hsum, hprops.2.2.2.2.1,
      hprops.2.2.2.2.2.1]
    nlinarith [mul_lt_mul_of_pos_left hgt h4pi]
  · rw [stripChirpedGaussian_def, stripHypoTermI4_def, hsum, hprops.2.2.2.2.1,
      hprops.2.2.2.2.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hle h4pi.le]

/-! ### 4. Counterexample 3: Missing Factor $1/3$ in `(342)` -/

/-- Parseval sum of the modewise hypocoercivity term $I_5$ on `StripL2`. -/
def stripHypoTermI5 (β γ ν t : ℝ) (f : StripL2) : ℝ :=
  2 * Real.pi * ∑' j : ℤ, modeHypoTermI5 β γ ν t j (stripModeCLM j f)
lemma stripHypoTermI5_def (β γ ν t : ℝ) (f : StripL2) :
    stripHypoTermI5 β γ ν t f =
      2 * Real.pi * ∑' j : ℤ, modeHypoTermI5 β γ ν t j (stripModeCLM j f) := by rfl

private lemma modeHypoTermI5_zero (β γ ν t : ℝ) (j : ℤ) :
    modeHypoTermI5 β γ ν t j 0 = 0 := by
  rw [modeHypoTermI5_def]; simp [modeStreamGradDxNormSq_zero]

/-- Counterexample on `modeGaussian` and smooth strip field `stripGaussian` showing `(342)` fails
strictly at $\varepsilon = 1/100$, $\nu = 1/4$, $t = 1$ while the repaired $1/3$ bound holds. -/
theorem erratum_I5_strip_counterexample :
    let ε : ℝ := 1 / 100; let ν : ℝ := 1 / 4; let t : ℝ := 1
    0 < ε ∧ ε < 1 / 36 ∧ 0 < ν ∧ ν < 1 ∧
      SatisfiesHypoParamConds (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) ∧
      modeGaussian ≠ 0 ∧ MemModePoiseuilleDomain 1 modeGaussian ∧
      ContDiff ℝ (⊤ : ℕ∞) (liftStrip stripGaussianClass) ∧
      memLp_stripGaussianClass.toLp stripGaussianClass = stripGaussian ∧
      stripGaussian ≠ 0 ∧ MemStripH1 stripGaussian ∧
      (∀ j : ℤ, MemModePoiseuilleDomain j (stripModeCLM j stripGaussian)) ∧
      modeHypoTermI5 (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian >
        -(2 * hypoBeta ε - (9 / 2) * hypoGamma ε) * ν * t ^ 2 *
          ((1 : ℝ) ^ 2 * ‖modeMulY modeGaussian‖ ^ 2 +
            2 * modeStreamGradDxNormSq 1 modeGaussian) ∧
      modeHypoTermI5 (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian ≤
        -(1 / 3) * (2 * hypoBeta ε - (9 / 2) * hypoGamma ε) * ν * t ^ 2 *
          ((1 : ℝ) ^ 2 * ‖modeMulY modeGaussian‖ ^ 2 +
            2 * modeStreamGradDxNormSq 1 modeGaussian) ∧
      stripHypoTermI5 (hypoBeta ε) (hypoGamma ε) ν t stripGaussian >
        -(2 * hypoBeta ε - (9 / 2) * hypoGamma ε) * ν * t ^ 2 *
          (4 * Real.pi * ((1 : ℝ) ^ 2 * ‖modeMulY modeGaussian‖ ^ 2) +
            2 * (‖stripVelNonzeroX stripGaussian‖ ^ 2 +
              ‖stripVelNonzeroY stripGaussian‖ ^ 2)) ∧
      stripHypoTermI5 (hypoBeta ε) (hypoGamma ε) ν t stripGaussian ≤
        -(1 / 3) * (2 * hypoBeta ε - (9 / 2) * hypoGamma ε) * ν * t ^ 2 *
          (4 * Real.pi * ((1 : ℝ) ^ 2 * ‖modeMulY modeGaussian‖ ^ 2) +
            2 * (‖stripVelNonzeroX stripGaussian‖ ^ 2 +
              ‖stripVelNonzeroY stripGaussian‖ ^ 2)) := by
  have hcond := satisfiesHypoParamConds_of_lt (ε := 1 / 100) (by norm_num) (by norm_num)
  have hgt := modeHypoTermI5_gt_undivided (ε := (1 / 100 : ℝ)) (ν := (1 / 4 : ℝ)) (t := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) one_ne_zero
  have hdom := memModePoiseuilleDomain_modeGaussian 1
  have hle := modeHypoTermI5_le_repaired hcond (by norm_num : (0 : ℝ) ≤ 1 / 4) (1 : ℝ) 1
    (fun hj ↦ memModeY_of_memModeY2 (hdom.2 hj))
  rw [Int.cast_one] at hle
  have hprops := embedModePosCLM_one_props modeGaussian_ne_zero hdom
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hsum := stripModeSum_embedModePosCLM_one
    (fun j w ↦ modeHypoTermI5 (hypoBeta (1 / 100)) (hypoGamma (1 / 100)) (1 / 4) 1 j w)
    modeGaussian (modeHypoTermI5_zero _ _ _ _)
    (modeHypoTermI5_modeConj _ _ _ _ (fun hj ↦ memModeY_of_memModeY2 (hdom.2 hj)))
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcond, modeGaussian_ne_zero, hdom,
    contDiff_stripGaussianClass, memLp_stripGaussianClass_toLp_eq, hprops.1, hprops.2.1,
    hprops.2.2.1, hgt, hle, ?_, ?_⟩
  · rw [stripGaussian_def, stripHypoTermI5_def, hsum, hprops.2.2.2.2.2.2]
    nlinarith [mul_lt_mul_of_pos_left hgt h4pi]
  · rw [stripGaussian_def, stripHypoTermI5_def, hsum, hprops.2.2.2.2.2.2]
    nlinarith [mul_le_mul_of_nonneg_left hle h4pi.le]

/-! ### 5. Counterexample 4: Missing 1D Poincaré `(549)`, `(610)` and Non-Uniqueness -/

/-- Rescaled smooth shear stream function $\psi_R(x, y) = -R e^{-(y/R)^2/2}$. -/
def shearCounterStream (R : ℝ) (z : PeriodicStrip) : ℝ := -R * Real.exp (-(z.2 / R) ^ 2 / 2)
lemma shearCounterStream_def (R : ℝ) (z : PeriodicStrip) :
    shearCounterStream R z = -R * Real.exp (-(z.2 / R) ^ 2 / 2) := by rfl
@[simp, grind =] theorem shearCounterStream_apply (R : ℝ) (z : PeriodicStrip) :
    shearCounterStream R z = -R * Real.exp (-(z.2 / R) ^ 2 / 2) := by rfl

/-- Divergence-free shear velocity $u_R = \nabla^\perp \psi_R$ on `PeriodicStrip`. -/
def shearCounterVel (R : ℝ) : PeriodicStrip → ℝ × ℝ := perpGrad2D (shearCounterStream R)
lemma shearCounterVel_def (R : ℝ) :
    shearCounterVel R = perpGrad2D (shearCounterStream R) := by rfl
@[simp, grind =] theorem shearCounterVel_apply (R : ℝ) (z : PeriodicStrip) :
    shearCounterVel R z = perpGrad2D (shearCounterStream R) z := by rfl

/-- Shear vorticity $\omega_R = \Delta \psi_R$ on `PeriodicStrip`. -/
def shearCounterVort (R : ℝ) : PeriodicStrip → ℝ := laplacian2D (shearCounterStream R)
lemma shearCounterVort_def (R : ℝ) : shearCounterVort R = laplacian2D (shearCounterStream R) := by
  rfl
@[simp, grind =] theorem shearCounterVort_apply (R : ℝ) (z : PeriodicStrip) :
    shearCounterVort R z = laplacian2D (shearCounterStream R) z := by rfl

/-- Smoothness ($C^2$) of `liftStrip (shearCounterStream R)` for every $R \in \mathbb{R}$. -/
theorem contDiff_shearCounterStream (R : ℝ) :
    ContDiff ℝ 2 (liftStrip (shearCounterStream R)) := by
  have heq : liftStrip (shearCounterStream R) =
      fun p : ℝ × ℝ ↦ -R * Real.exp (-(p.2 / R) ^ 2 / 2) :=
    funext fun p ↦ shearCounterStream_apply R (p.1, p.2)
  rw [heq]
  exact contDiff_const.mul
    (Real.contDiff_exp.comp ((((contDiff_snd.div_const R).pow 2).neg).div_const 2))

private lemma hasDerivAt_shearCounterStream_y {R : ℝ} (hR : R ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -R * Real.exp (-(t / R) ^ 2 / 2))
      ((y / R) * Real.exp (-(y / R) ^ 2 / 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / R) ^ 2 / 2) (-(y / R) * R⁻¹) y := by
    have hq : HasDerivAt (fun t : ℝ ↦ t / R) R⁻¹ y := by
      simpa using (hasDerivAt_id' y).div_const R
    simpa [pow_one] using (((hq.pow 2).fun_neg).div_const 2).congr_deriv (by ring)
  exact ((h1.exp).const_mul (-R)).congr_deriv (by field_simp [hR])

/-- Explicit formula $u_R(x, y) = (-(y/R) e^{-(y/R)^2/2}, 0)$ for $R \ne 0$. -/
theorem shearCounterVel_eq {R : ℝ} (hR : R ≠ 0) (z : PeriodicStrip) :
    shearCounterVel R z = (-(z.2 / R) * Real.exp (-(z.2 / R) ^ 2 / 2), 0) := by
  rw [shearCounterVel_apply, perpGrad2D_def]
  ext
  · simp only
    rw [partialY_def, show (fun y : ℝ ↦ shearCounterStream R (z.1, y)) =
        fun y : ℝ ↦ -R * Real.exp (-(y / R) ^ 2 / 2) from
        funext fun y ↦ shearCounterStream_apply R _,
      (hasDerivAt_shearCounterStream_y hR z.2).deriv]; ring
  · simp only
    rw [show shearCounterStream R =
        fun p : PeriodicStrip ↦ -R * Real.exp (-(p.2 / R) ^ 2 / 2) from
      funext fun p ↦ shearCounterStream_apply R p]
    exact partialX_of_indep_x (fun y ↦ -R * Real.exp (-(y / R) ^ 2 / 2)) z

/-- Explicit formula $\omega_R(x, y) = R^{-1} (1 - (y/R)^2) e^{-(y/R)^2/2}$ for $R \ne 0$. -/
theorem shearCounterVort_eq {R : ℝ} (hR : R ≠ 0) (z : PeriodicStrip) :
    shearCounterVort R z = R⁻¹ * (1 - (z.2 / R) ^ 2) * Real.exp (-(z.2 / R) ^ 2 / 2) := by
  rw [shearCounterVort_apply, laplacian2D_def]
  have hx : partialX (shearCounterStream R) = 0 := by
    rw [show shearCounterStream R =
        fun p : PeriodicStrip ↦ -R * Real.exp (-(p.2 / R) ^ 2 / 2) from
      funext fun p ↦ shearCounterStream_apply R p]
    exact funext (partialX_of_indep_x (fun y ↦ -R * Real.exp (-(y / R) ^ 2 / 2)))
  have hy : partialY (shearCounterStream R) =
      fun p : PeriodicStrip ↦ (p.2 / R) * Real.exp (-(p.2 / R) ^ 2 / 2) := funext fun p ↦ by
    rw [partialY_def, show (fun y : ℝ ↦ shearCounterStream R (p.1, y)) =
        fun y : ℝ ↦ -R * Real.exp (-(y / R) ^ 2 / 2) from
      funext fun y ↦ shearCounterStream_apply R _]
    exact (hasDerivAt_shearCounterStream_y hR p.2).deriv
  rw [hx, partialX_zero, zero_add, hy, partialY_def]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y / R) R⁻¹ z.2 := by
    simpa using (hasDerivAt_id' z.2).div_const R
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y / R) ^ 2 / 2))
      (-(z.2 / R) * R⁻¹ * Real.exp (-(z.2 / R) ^ 2 / 2)) z.2 := by
    have hq : HasDerivAt (fun y : ℝ ↦ -(y / R) ^ 2 / 2) (-(z.2 / R) * R⁻¹) z.2 := by
      simpa [pow_one] using (((hd1.pow 2).fun_neg).div_const 2).congr_deriv (by ring)
    exact (hq.exp).congr_deriv (by ring)
  exact ((hd1.mul hd2).congr_deriv (by ring)).deriv

private lemma projZero_of_indep_x (g : ℝ → ℝ) (z : PeriodicStrip) :
    projZero (fun p : PeriodicStrip ↦ g p.2) z = g z.2 := by
  rw [projZero_def]; dsimp only
  rw [integral_torus2Pi_const, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- `shearCounterVort R` is a pure shear field: $\mathbb{P}_0 \omega_R = \omega_R$ and
$\mathbb{P}_{\neq} \omega_R = 0$. -/
theorem projZero_shearCounterVort {R : ℝ} (hR : R ≠ 0) (z : PeriodicStrip) :
    projZero (shearCounterVort R) z = shearCounterVort R z := by
  rw [funext (shearCounterVort_eq hR)]
  exact projZero_of_indep_x (fun y ↦ R⁻¹ * (1 - (y / R) ^ 2) * Real.exp (-(y / R) ^ 2 / 2)) z

theorem projNonzero_shearCounterVort {R : ℝ} (hR : R ≠ 0) (z : PeriodicStrip) :
    projNonzero (shearCounterVort R) z = 0 := by
  rw [projNonzero_def, projZero_shearCounterVort hR z, sub_self]

theorem projZero_shearCounterVel_fst {R : ℝ} (hR : R ≠ 0) (z : PeriodicStrip) :
    projZero (fun p ↦ (shearCounterVel R p).1) z = (shearCounterVel R z).1 := by
  rw [show (fun p ↦ (shearCounterVel R p).1) =
      fun p : PeriodicStrip ↦ -(p.2 / R) * Real.exp (-(p.2 / R) ^ 2 / 2) from
    funext fun p ↦ congrArg Prod.fst (shearCounterVel_eq hR p), shearCounterVel_eq hR z]
  exact projZero_of_indep_x (fun y ↦ -(y / R) * Real.exp (-(y / R) ^ 2 / 2)) z

private lemma norm_modeGaussian_sub_modeMulY2_sq :
    ‖modeGaussian - modeMulY2 modeGaussian‖ ^ 2 = (3 / 4) * ‖modeGaussian‖ ^ 2 := by
  have hy2 := memModeY2_modeGaussian; have hy1 := memModeY_of_memModeY2 hy2
  have hinner : (⟪modeGaussian, modeMulY2 modeGaussian⟫_ℂ).re = (1 / 2) * ‖modeGaussian‖ ^ 2 := by
    have heq : ⟪modeMulY2 modeGaussian, modeGaussian⟫_ℂ =
        ⟪modeMulY modeGaussian, modeMulY modeGaussian⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_modeMulY2 hy2, coeFn_modeMulY hy1] with y h2 h1
      rw [h2, h1, RCLike.inner_apply, RCLike.inner_apply]
      simp only [map_mul, map_pow, Complex.conj_ofReal]; ring
    rw [← inner_conj_symm modeGaussian (modeMulY2 modeGaussian), Complex.conj_re, heq,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, norm_modeMulY_modeGaussian_sq_eq]
  have hy2_norm : ‖modeMulY2 modeGaussian‖ ^ 2 = (3 / 4) * ‖modeGaussian‖ ^ 2 := by
    have hdy := memModeY_modeDerivY memModeH2_modeGaussian hy2
    have hmy : modeMulY (modeDerivY modeGaussian) = -modeMulY2 modeGaussian :=
      Lp.ext_iff.mpr <| by
        filter_upwards [coeFn_modeMulY hdy, Lp.coeFn_neg (modeMulY2 modeGaussian),
          coeFn_modeMulY2 hy2, modeDerivY_modeGaussian ▸ Lp.coeFn_neg (modeMulY modeGaussian),
          coeFn_modeMulY hy1] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.neg_apply, h3, h4, Pi.neg_apply, h5]; ring
    rw [← norm_neg (modeMulY2 modeGaussian), ← hmy, norm_modeMulY_modeDerivY_modeGaussian_sq_eq]
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hinner, hy2_norm]; ring

private lemma memLp_real_of_modeL2 {φ : ℝ → ℝ} (hcont : Continuous φ) (w : ModeL2)
    (hw : (w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (φ y : ℂ)) :
    MemLp φ 2 (volume : Measure ℝ) ∧ ‖w‖ ^ 2 = ∫ y : ℝ, φ y ^ 2 := by
  have hint : Integrable (fun y : ℝ ↦ φ y ^ 2) volume := by
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp
      (Lp.memLp w)).congr ?_
    filter_upwards [hw] with y hy; rw [hy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
      (hint.congr (.of_forall fun y ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])), ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, L2.inner_def, ← integral_re (L2.integrable_inner w w)]
  refine integral_congr_ae ?_
  filter_upwards [hw] with y hy
  rw [hy, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
    Complex.ofReal_re]; ring

private lemma strip_rescaled_props {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hφ : MemLp φ 2 (volume : Measure ℝ)) (c : ℝ) {g : PeriodicStrip → ℝ}
    (hg : ∀ z : PeriodicStrip, g z = c * φ (z.2 / R)) :
    MemLp g 2 (volume : Measure PeriodicStrip) ∧
      ∀ hm : MemLp g 2 (volume : Measure PeriodicStrip),
        projNonzeroL2 (hm.toLp g) = 0 ∧
        ‖hm.toLp g‖ ^ 2 = 2 * Real.pi * c ^ 2 * R * ∫ u : ℝ, φ u ^ 2 := by
  have hint0 : Integrable (fun u : ℝ ↦ φ u ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ).congr
      (.of_forall fun u ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hint_res : Integrable (fun y : ℝ ↦ (c * φ (R⁻¹ * y)) ^ 2) volume :=
    ((hint0.comp_mul_left' (inv_ne_zero hR.ne')).const_mul (c ^ 2)).congr
      (.of_forall fun y ↦ by dsimp only; ring)
  have hmeas_c : AEStronglyMeasurable (fun y : ℝ ↦ ((c * φ (y / R) : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (hcont.comp (continuous_id.div_const R)))).aestronglyMeasurable
  have hmem_c : MemLp (fun y : ℝ ↦ ((c * φ (y / R) : ℝ) : ℂ)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmeas_c).mpr <| hint_res.congr (.of_forall fun y ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_inv_mul])
  let a : ModeL2 := hmem_c.toLp (fun y : ℝ ↦ ((c * φ (y / R) : ℝ) : ℂ))
  have ha_im : ∀ᵐ y ∂volume, (a y).im = 0 := by
    filter_upwards [hmem_c.coeFn_toLp] with y hy; rw [hy, Complex.ofReal_im]
  have ha_sq : ‖a‖ ^ 2 = c ^ 2 * R * ∫ u : ℝ, φ u ^ 2 := by
    have hnorm : ‖a‖ ^ 2 = ∫ y : ℝ, (c * φ (R⁻¹ * y)) ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) a, L2.inner_def,
        ← integral_re (L2.integrable_inner a a)]
      refine integral_congr_ae ?_
      filter_upwards [hmem_c.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
        Complex.ofReal_re, div_eq_inv_mul]; ring
    have heq : (fun y : ℝ ↦ (c * φ (R⁻¹ * y)) ^ 2) = fun y ↦ c ^ 2 * (φ (R⁻¹ * y) ^ 2) :=
      funext fun y ↦ by ring
    rw [hnorm, heq, integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ ↦ φ u ^ 2) R⁻¹, inv_inv, abs_of_pos hR,
      smul_eq_mul]; ring
  have hmem_s : MemLp g 2 (volume : Measure PeriodicStrip) := by
    refine (Lp.memLp (embedModeZeroCLM a)).ae_eq ?_
    filter_upwards [coeFn_embedModeZeroCLM a,
      ae_strip_of_ae_y' hmem_c.coeFn_toLp] with z h1 h2
    rw [h1, h2, Complex.ofReal_re, hg z]
  refine ⟨hmem_s, fun hm ↦ ?_⟩
  have hto : hm.toLp g = embedModeZeroCLM a := Lp.ext_iff.mpr <| by
    filter_upwards [hm.coeFn_toLp, coeFn_embedModeZeroCLM a,
      ae_strip_of_ae_y' hmem_c.coeFn_toLp] with z h0 h1 h2
    rw [h0, h1, h2, Complex.ofReal_re, hg z]
  have hp0 : projNonzeroL2 (hm.toLp g) = 0 := hto ▸ stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_projNonzeroL2, map_zero]; split_ifs with hj; · rfl
    · exact stripModeCLM_embedModeZeroCLM_ne_zero hj a
  exact ⟨hp0, by rw [hto, norm_embedModeZeroCLM_sq_of_im_zero ha_im, ha_sq]; ring⟩

private lemma shearCounterVel_base_memLp :
    MemLp (fun u : ℝ ↦ -u * Real.exp (-(u ^ 2) / 2)) 2 (volume : Measure ℝ) ∧
      (1 / 2) * ‖modeGaussian‖ ^ 2 = ∫ u : ℝ, (-u * Real.exp (-(u ^ 2) / 2)) ^ 2 := by
  have hae : ((-modeMulY modeGaussian : ModeL2) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((-u * Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_neg (modeMulY modeGaussian),
      coeFn_modeMulY (memModeY_of_memModeY2 memModeY2_modeGaussian),
      coeFn_modeGaussian] with u h1 h2 h3
    rw [h1, Pi.neg_apply, h2, h3]; push_cast; ring
  obtain ⟨hm, hsq⟩ := memLp_real_of_modeL2 (by fun_prop) (-modeMulY modeGaussian) hae
  rw [norm_neg, norm_modeMulY_modeGaussian_sq_eq] at hsq; exact ⟨hm, hsq⟩

private lemma shearCounterVort_base_memLp :
    MemLp (fun u : ℝ ↦ (1 - u ^ 2) * Real.exp (-(u ^ 2) / 2)) 2 (volume : Measure ℝ) ∧
      (3 / 4) * ‖modeGaussian‖ ^ 2 = ∫ u : ℝ, ((1 - u ^ 2) * Real.exp (-(u ^ 2) / 2)) ^ 2 := by
  have hae : ((modeGaussian - modeMulY2 modeGaussian : ModeL2) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ (((1 - u ^ 2) * Real.exp (-(u ^ 2) / 2) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub modeGaussian (modeMulY2 modeGaussian),
      coeFn_modeGaussian, coeFn_modeMulY2 memModeY2_modeGaussian] with u h1 h2 h3
    rw [h1, Pi.sub_apply, h3, h2]; push_cast; ring
  obtain ⟨hm, hsq⟩ :=
    memLp_real_of_modeL2 (by fun_prop) (modeGaussian - modeMulY2 modeGaussian) hae
  rw [norm_modeGaussian_sub_modeMulY2_sq] at hsq; exact ⟨hm, hsq⟩

private lemma shearCounterVel_fst_scaled {R : ℝ} (hR : 0 < R) (z : PeriodicStrip) :
    (shearCounterVel R z).1 = 1 * (-(z.2 / R) * Real.exp (-((z.2 / R) ^ 2) / 2)) := by
  rw [congrArg Prod.fst (shearCounterVel_eq hR.ne' z)]; ring

private lemma shearCounterVort_scaled {R : ℝ} (hR : 0 < R) (z : PeriodicStrip) :
    shearCounterVort R z = R⁻¹ * ((1 - (z.2 / R) ^ 2) * Real.exp (-((z.2 / R) ^ 2) / 2)) := by
  rw [shearCounterVort_eq hR.ne' z]; ring

/-- $L^2(\mathbb{T} \times \mathbb{R})$ membership of `(shearCounterVel R ·).1` for $R > 0$. -/
theorem memLp_shearCounterVel_fst {R : ℝ} (hR : 0 < R) :
    MemLp (fun z ↦ (shearCounterVel R z).1) 2 (volume : Measure PeriodicStrip) :=
  (strip_rescaled_props hR (by fun_prop) shearCounterVel_base_memLp.1 1
    (shearCounterVel_fst_scaled hR)).1

/-- $L^2(\mathbb{T} \times \mathbb{R})$ membership of `shearCounterVort R` for $R > 0$. -/
theorem memLp_shearCounterVort {R : ℝ} (hR : 0 < R) :
    MemLp (shearCounterVort R) 2 (volume : Measure PeriodicStrip) :=
  (strip_rescaled_props hR (by fun_prop) shearCounterVort_base_memLp.1 R⁻¹
    (shearCounterVort_scaled hR)).1

theorem projNonzeroL2_shearCounterVel_fst {R : ℝ} (hR : 0 < R) :
    projNonzeroL2 ((memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1)) = 0 :=
  ((strip_rescaled_props hR (by fun_prop) shearCounterVel_base_memLp.1 1
    (shearCounterVel_fst_scaled hR)).2 (memLp_shearCounterVel_fst hR)).1

theorem projNonzeroL2_shearCounterVort {R : ℝ} (hR : 0 < R) :
    projNonzeroL2 ((memLp_shearCounterVort hR).toLp (shearCounterVort R)) = 0 :=
  ((strip_rescaled_props hR (by fun_prop) shearCounterVort_base_memLp.1 R⁻¹
    (shearCounterVort_scaled hR)).2 (memLp_shearCounterVort hR)).1

/-- Exact squared $L^2$ norm $\|u_{R,1}\|_{L^2}^2 = \pi R \|g\|_{L^2}^2$. -/
theorem norm_shearCounterVel_fst_sq {R : ℝ} (hR : 0 < R) :
    ‖(memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1)‖ ^ 2 =
      Real.pi * R * ‖modeGaussian‖ ^ 2 := by
  have h := ((strip_rescaled_props hR (by fun_prop) shearCounterVel_base_memLp.1 1
    (shearCounterVel_fst_scaled hR)).2 (memLp_shearCounterVel_fst hR)).2
  rw [h, ← shearCounterVel_base_memLp.2]; ring

/-- Exact squared $L^2$ norm $\|\omega_R\|_{L^2}^2 = \frac{3\pi}{2R} \|g\|_{L^2}^2$. -/
theorem norm_shearCounterVort_sq {R : ℝ} (hR : 0 < R) :
    ‖(memLp_shearCounterVort hR).toLp (shearCounterVort R)‖ ^ 2 =
      (3 * Real.pi / (2 * R)) * ‖modeGaussian‖ ^ 2 := by
  have h := ((strip_rescaled_props hR (by fun_prop) shearCounterVort_base_memLp.1 R⁻¹
    (shearCounterVort_scaled hR)).2 (memLp_shearCounterVort hR)).2
  rw [h, ← shearCounterVort_base_memLp.2]; field_simp [hR.ne']; ring

/-- Upper bound $\|\omega_R\|_{L^2}^2 \le \frac{4\pi}{R}\|g\|_{L^2}^2$. -/
theorem norm_shearCounterVort_sq_le {R : ℝ} (hR : 0 < R) :
    ‖(memLp_shearCounterVort hR).toLp (shearCounterVort R)‖ ^ 2 ≤
      (4 * Real.pi / R) * ‖modeGaussian‖ ^ 2 := by
  rw [norm_shearCounterVort_sq hR]
  have hle : 3 * Real.pi / (2 * R) ≤ 4 * Real.pi / R := by
    rw [div_le_div_iff₀ (by positivity) hR]; nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Essential boundedness of `(shearCounterVel R ·).1` in $L^\infty(\mathbb{T} \times \mathbb{R})$
for $R > 0$. -/
theorem eLpNorm_shearCounterVel_fst_top_ne_top {R : ℝ} (hR : 0 < R) :
    eLpNorm ((memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1)) ⊤ volume ≠
      ⊤ := by
  have hle : eLpNorm ((memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1))
      ⊤ volume ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [(memLp_shearCounterVel_fst hR).coeFn_toLp] with z hz
    rw [hz, congrArg Prod.fst (shearCounterVel_eq hR.ne' z), Real.norm_eq_abs, abs_mul, abs_neg]
    set u := z.2 / R
    have h1 : |u| ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have h2 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (u ^ 2 / 2)
    have h3 : |u| * Real.exp (-(u ^ 2) / 2) ≤ Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
    have h4 : Real.exp (u ^ 2 / 2) * Real.exp (-(u ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, show u ^ 2 / 2 + -(u ^ 2) / 2 = 0 by ring, Real.exp_zero]
    simpa [u, Real.norm_of_nonneg (Real.exp_nonneg _)] using h3.trans_eq h4
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Scale-invariant $L^\infty$ lower bound $\|u_{R,1}\|_{L^\infty} \ge \frac{1}{2} e^{-1/2}$ for
every $R > 0$. -/
theorem eLpNorm_shearCounterVel_fst_top_ge {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) / 2) ≤
      eLpNorm ((memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1)) ⊤
        volume := by
  let u₁ := (memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1)
  let c : ℝ := Real.exp (-(1 / 2 : ℝ)) / 2
  let S : Set PeriodicStrip := Set.univ ×ˢ Set.Icc (R / 2) R
  have hvol : (volume : Measure PeriodicStrip) S =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (R / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_torus2Pi_univ, Real.volume_Icc]
    congr 2; ring
  have hvol_ne : (volume : Measure PeriodicStrip) S ≠ 0 := by
    rw [hvol]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_contra hlt; push Not at hlt
  have hae : ∀ᵐ z ∂(volume : Measure PeriodicStrip),
      u₁ z = (shearCounterVel R z).1 ∧
        ‖u₁ z‖ₑ ≤ eLpNormEssSup (u₁ : PeriodicStrip → ℝ) volume :=
    (memLp_shearCounterVel_fst hR).coeFn_toLp.and ae_le_eLpNormEssSup
  have hsub : S ⊆ {z : PeriodicStrip | ¬ (u₁ z = (shearCounterVel R z).1 ∧
      ‖u₁ z‖ₑ ≤ eLpNormEssSup (u₁ : PeriodicStrip → ℝ) volume)} := fun z hz ⟨hz_eq, hz_le⟩ ↦ by
    have hq1 : 1 / 2 ≤ z.2 / R := by rw [le_div_iff₀ hR]; linarith [hz.2.1]
    have hq2 : z.2 / R ≤ 1 := (div_le_one hR).mpr hz.2.2
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(z.2 / R) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpt : c ≤ |(shearCounterVel R z).1| := by
      rw [congrArg Prod.fst (shearCounterVel_eq hR.ne' z), abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ z.2 / R), abs_of_nonneg (Real.exp_nonneg _)]
      dsimp only [c]; nlinarith [Real.exp_nonneg (-(1 / 2 : ℝ))]
    have h_enorm : ENNReal.ofReal c ≤ ‖u₁ z‖ₑ := by
      rw [hz_eq, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hpt
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u₁)] at hlt
    exact (lt_of_le_of_lt (h_enorm.trans hz_le) hlt).false
  exact hvol_ne (measure_mono_null hsub (ae_iff.mp hae))

/-- Explicit $R$-family witness for Counterexample 4: for every $C > 0$, choosing $R > 0$ large
gives a smooth $L^2(\mathbb{T} \times \mathbb{R})$ pure-shear pair violating both the 1D $L^2$
Poincaré inequality `(549)` and the $L^\infty$-by-$L^2$ bound `(610)`. -/
theorem erratum_poincare_shear_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (ψ : PeriodicStrip → ℝ) (u : PeriodicStrip → ℝ × ℝ) (ω : PeriodicStrip → ℝ)
      (hu : MemLp (fun z ↦ (u z).1) 2 (volume : Measure PeriodicStrip))
      (hω : MemLp ω 2 (volume : Measure PeriodicStrip)),
      ContDiff ℝ 2 (liftStrip ψ) ∧ (∀ z, ω z = laplacian2D ψ z) ∧
      (∀ z, u z = perpGrad2D ψ z) ∧ (∀ z, (u z).2 = 0) ∧
      (∀ z, projZero ω z = ω z ∧ projNonzero ω z = 0) ∧
      projNonzeroL2 (hu.toLp (fun z ↦ (u z).1)) = 0 ∧ projNonzeroL2 (hω.toLp ω) = 0 ∧
      ‖hu.toLp (fun z ↦ (u z).1)‖ ^ 2 > C * ‖hω.toLp ω‖ ^ 2 ∧
      (eLpNorm (hu.toLp (fun z ↦ (u z).1)) ⊤ volume).toReal ^ 2 > C * ‖hω.toLp ω‖ ^ 2 := by
  let c₀ : ℝ := (Real.exp (-(1 / 2 : ℝ)) / 2) ^ 2
  have hc₀ : 0 < c₀ := sq_pos_of_pos (by positivity)
  have hg_pos : 0 < ‖modeGaussian‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr modeGaussian_ne_zero)
  let R : ℝ := max 1 (max (2 * C) (2 * C * Real.pi * ‖modeGaussian‖ ^ 2 / c₀))
  have hR1 : 1 ≤ R := le_max_left _ _; have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_2C : 2 * C ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_linf : 2 * C * Real.pi * ‖modeGaussian‖ ^ 2 / c₀ ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨shearCounterStream R, shearCounterVel R, shearCounterVort R,
    memLp_shearCounterVel_fst hR, memLp_shearCounterVort hR, contDiff_shearCounterStream R,
    fun _ ↦ rfl, fun _ ↦ rfl, fun z ↦ congrArg Prod.snd (shearCounterVel_eq hR.ne' z),
    fun z ↦ ⟨projZero_shearCounterVort hR.ne' z, projNonzero_shearCounterVort hR.ne' z⟩,
    projNonzeroL2_shearCounterVel_fst hR, projNonzeroL2_shearCounterVort hR, ?_, ?_⟩
  · rw [norm_shearCounterVel_fst_sq hR, norm_shearCounterVort_sq hR]
    have hR2 : (3 / 2 : ℝ) * C < R ^ 2 := by nlinarith
    have hdiff : Real.pi * R * ‖modeGaussian‖ ^ 2 -
        C * ((3 * Real.pi / (2 * R)) * ‖modeGaussian‖ ^ 2) =
        (Real.pi * ‖modeGaussian‖ ^ 2 / R) * (R ^ 2 - (3 / 2) * C) := by
      field_simp [hR.ne']
    have hpos : 0 < (Real.pi * ‖modeGaussian‖ ^ 2 / R) * (R ^ 2 - (3 / 2) * C) :=
      mul_pos (div_pos (mul_pos Real.pi_pos hg_pos) hR) (by linarith)
    linarith
  · have htop_ge : Real.exp (-(1 / 2 : ℝ)) / 2 ≤
        (eLpNorm ((memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1))
          ⊤ volume).toReal := by
      have h1 := ENNReal.toReal_mono (eLpNorm_shearCounterVel_fst_top_ne_top hR)
        (eLpNorm_shearCounterVel_fst_top_ge hR)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hsq_ge : c₀ ≤
        (eLpNorm ((memLp_shearCounterVel_fst hR).toLp (fun z ↦ (shearCounterVel R z).1))
          ⊤ volume).toReal ^ 2 := pow_le_pow_left₀ (by positivity) htop_ge 2
    rw [norm_shearCounterVort_sq hR]
    have hmul : 2 * C * Real.pi * ‖modeGaussian‖ ^ 2 ≤ R * c₀ :=
      (div_le_iff₀ hc₀).mp hR_linf
    have h1 : 3 * C * Real.pi * ‖modeGaussian‖ ^ 2 < 2 * R * c₀ := by
      nlinarith [mul_pos hC (mul_pos Real.pi_pos hg_pos)]
    have hlt : C * ((3 * Real.pi / (2 * R)) * ‖modeGaussian‖ ^ 2) < c₀ :=
      calc C * ((3 * Real.pi / (2 * R)) * ‖modeGaussian‖ ^ 2) =
            (3 * C * Real.pi * ‖modeGaussian‖ ^ 2) / (2 * R) := by ring
        _ < (2 * R * c₀) / (2 * R) := div_lt_div_of_pos_right h1 (by positivity)
        _ = c₀ := by field_simp [hR.ne']
    exact hlt.trans_le hsq_ge

/-- Non-uniqueness of the Biot–Savart shear velocity from vorticity alone: for every
$\nu, c \in \mathbb{R}$, the linear stream $\psi(t, x, y) = -c y$ gives an exact solution of
`\eqref{IVP Poiseuille}` with zero vorticity ($\omega = 0$) and constant shear velocity
$u_s = (c, 0)$ of arbitrarily large $L^\infty$ norm $|c|$. -/
theorem erratum_vorticity_velocity_nonunique (ν c : ℝ) :
    IsPoiseuillePerturbationSolution ν 0 (fun _ z ↦ -c * z.2) (fun _ _ ↦ (c, 0)) ∧
      (∀ z : PeriodicStrip, (vecProjZero (fun _ ↦ (c, 0)) z).1 = c) ∧
      eLpNorm (fun z : PeriodicStrip ↦ (vecProjZero (fun _ ↦ (c, 0)) z).1) ⊤ volume =
        ENNReal.ofReal |c| ∧
      (eLpNorm (fun z : PeriodicStrip ↦ (vecProjZero (fun _ ↦ (c, 0)) z).1) ⊤ volume).toReal =
        |c| := by
  let ψ : ℝ → PeriodicStrip → ℝ := fun _ z ↦ -c * z.2
  have hpx : ∀ z : PeriodicStrip, partialX (fun p : PeriodicStrip ↦ -c * p.2) z = 0 :=
    partialX_of_indep_x (fun y ↦ -c * y)
  have hpy : ∀ z : PeriodicStrip, partialY (fun p : PeriodicStrip ↦ -c * p.2) z = -c := fun z ↦ by
    rw [partialY_def]; simp
  have hlap : ∀ z : PeriodicStrip, laplacian2D (fun p : PeriodicStrip ↦ -c * p.2) z = 0 :=
    fun z ↦ by
      rw [laplacian2D_def, show partialX (fun p : PeriodicStrip ↦ -c * p.2) = 0 from funext hpx,
        show partialY (fun p : PeriodicStrip ↦ -c * p.2) = fun _ ↦ -c from funext hpy]
      simp [partialX_zero, partialY_const]
  have hsol : IsPoiseuillePerturbationSolution ν 0 ψ (fun _ _ ↦ (c, 0)) := by
    refine ⟨contDiff_const, show ContDiff ℝ 2 (fun q : ℝ × (ℝ × ℝ) ↦ -c * q.2.2) by fun_prop,
      fun t _ z ↦ ?_, fun _ _ z ↦ (hlap z).symm, fun _ _ z ↦ ?_⟩
    · simp [partialT_def, advect2D_def, show partialX (ψ t) z = 0 from hpx z]
    · simp [perpGrad2D_def, show partialY (ψ _) z = -c from hpy z,
        show partialX (ψ _) z = 0 from hpx z]
  have hproj : ∀ z : PeriodicStrip, (vecProjZero (fun _ ↦ (c, 0)) z).1 = c := fun z ↦ by
    rw [vecProjZero_fst, projZero_def, integral_torus2Pi_const, smul_eq_mul,
      inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hne0 : (volume : Measure PeriodicStrip) ≠ 0 := fun h0 ↦ by
    have hvol : (volume : Measure PeriodicStrip) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) =
        ENNReal.ofReal (2 * Real.pi) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, volume_torus2Pi_univ, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one, mul_one]
    rw [h0] at hvol; exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' hvol.symm
  have hel : eLpNorm (fun z : PeriodicStrip ↦
      (vecProjZero (fun _ ↦ (c, 0)) z).1) ⊤ volume = ENNReal.ofReal |c| := by
    rw [show (fun z : PeriodicStrip ↦ (vecProjZero (fun _ ↦ (c, 0)) z).1) = fun _ ↦ c from
      funext hproj, eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const c hne0, Real.eNorm_eq_ofReal_abs]
  exact ⟨hsol, hproj, hel, by rw [hel, ENNReal.toReal_ofReal (abs_nonneg c)]⟩

/-- Smooth $L^2(\mathbb{T} \times \mathbb{R})$ pure-shear vorticity family
$\omega_\delta(x, y) = \delta (1 + y^2)^{-1/2}$. -/
def biotSavartCounterVort (δ : ℝ) (z : PeriodicStrip) : ℝ :=
  δ * (Real.sqrt (1 + z.2 ^ 2))⁻¹
lemma biotSavartCounterVort_def (δ : ℝ) :
    biotSavartCounterVort δ = fun z : PeriodicStrip ↦ δ * (Real.sqrt (1 + z.2 ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem biotSavartCounterVort_apply (δ : ℝ) (z : PeriodicStrip) :
    biotSavartCounterVort δ z = δ * (Real.sqrt (1 + z.2 ^ 2))⁻¹ := by rfl

/-- Smoothness ($C^2$) of `liftStrip (biotSavartCounterVort δ)` for every
$\delta \in \mathbb{R}$. -/
theorem contDiff_biotSavartCounterVort (δ : ℝ) :
    ContDiff ℝ 2 (liftStrip (biotSavartCounterVort δ)) := by
  have heq : liftStrip (biotSavartCounterVort δ) =
      fun p : ℝ × ℝ ↦ δ * (Real.sqrt (1 + p.2 ^ 2))⁻¹ := rfl
  rw [heq]
  have hrad : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt (1 + p.2 ^ 2)) :=
    (contDiff_const.add (contDiff_snd.pow 2)).sqrt fun p ↦ by positivity
  exact contDiff_const.mul (hrad.inv fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma memLp_invSqrtMode (δ : ℝ) :
    MemLp (fun y : ℝ ↦ ((δ * (Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ)) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  exact (integrable_inv_one_add_sq.const_mul (δ ^ 2)).congr (.of_forall fun y ↦ by
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity)])

private noncomputable def invSqrtMode (δ : ℝ) : ModeL2 :=
  (memLp_invSqrtMode δ).toLp (fun y : ℝ ↦ ((δ * (Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ))

private lemma coeFn_invSqrtMode (δ : ℝ) :
    (invSqrtMode δ : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ ((δ * (Real.sqrt (1 + y ^ 2))⁻¹ : ℝ) : ℂ) :=
  (memLp_invSqrtMode δ).coeFn_toLp

private lemma im_invSqrtMode (δ : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), (invSqrtMode δ y).im = 0 := by
  filter_upwards [coeFn_invSqrtMode δ] with y hy
  rw [hy, Complex.ofReal_im]

/-- $L^2(\mathbb{T} \times \mathbb{R})$ membership of `biotSavartCounterVort δ` for every
$\delta \in \mathbb{R}$. -/
theorem memLp_biotSavartCounterVort (δ : ℝ) :
    MemLp (biotSavartCounterVort δ) 2 (volume : Measure PeriodicStrip) := by
  refine (Lp.memLp (embedModeZeroCLM (invSqrtMode δ))).ae_eq ?_
  filter_upwards [coeFn_embedModeZeroCLM (invSqrtMode δ),
    ae_strip_of_ae_y' (coeFn_invSqrtMode δ)] with z h1 h2
  rw [h1, h2, Complex.ofReal_re, biotSavartCounterVort_apply]

/-- `StripL2` representative of `biotSavartCounterVort δ`. -/
def biotSavartCounterVortL2 (δ : ℝ) : StripL2 :=
  (memLp_biotSavartCounterVort δ).toLp (biotSavartCounterVort δ)
lemma biotSavartCounterVortL2_def (δ : ℝ) :
    biotSavartCounterVortL2 δ = (memLp_biotSavartCounterVort δ).toLp (biotSavartCounterVort δ) := by
  rfl

private lemma coeFn_biotSavartCounterVortL2 (δ : ℝ) :
    (biotSavartCounterVortL2 δ : PeriodicStrip → ℝ) =ᵐ[volume] biotSavartCounterVort δ :=
  (memLp_biotSavartCounterVort δ).coeFn_toLp

private lemma biotSavartCounterVortL2_eq_embedModeZeroCLM (δ : ℝ) :
    biotSavartCounterVortL2 δ = embedModeZeroCLM (invSqrtMode δ) := Lp.ext_iff.mpr <| by
  filter_upwards [coeFn_biotSavartCounterVortL2 δ,
    coeFn_embedModeZeroCLM (invSqrtMode δ),
    ae_strip_of_ae_y' (coeFn_invSqrtMode δ)] with z h0 h1 h2
  rw [h0, h1, h2, Complex.ofReal_re, biotSavartCounterVort_apply]

private lemma stripModeCLM_zero_biotSavartCounterVortL2 (δ : ℝ) :
    stripModeCLM 0 (biotSavartCounterVortL2 δ) = invSqrtMode δ := by
  rw [biotSavartCounterVortL2_eq_embedModeZeroCLM,
    stripModeCLM_embedModeZeroCLM_zero_of_im_zero (im_invSqrtMode δ)]

/-- `biotSavartCounterVortL2 δ` is fixed by `projZeroL2`. -/
theorem projZeroL2_biotSavartCounterVortL2 (δ : ℝ) :
    projZeroL2 (biotSavartCounterVortL2 δ) = biotSavartCounterVortL2 δ := by
  rw [projZeroL2_def, ContinuousLinearMap.comp_apply,
    stripModeCLM_zero_biotSavartCounterVortL2, biotSavartCounterVortL2_eq_embedModeZeroCLM]

/-- `biotSavartCounterVortL2 δ` has zero non-shear projection `projNonzeroL2`. -/
theorem projNonzeroL2_biotSavartCounterVortL2 (δ : ℝ) :
    projNonzeroL2 (biotSavartCounterVortL2 δ) = 0 := by
  rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply,
    projZeroL2_biotSavartCounterVortL2, sub_self]

private lemma log_le_sqrt_two_mul_integral_inv_sqrt {R : ℝ} (hR : 1 ≤ R) :
    (Real.sqrt 2)⁻¹ * Real.log R ≤ ∫ y in (1 : ℝ)..R, (Real.sqrt (1 + y ^ 2))⁻¹ := by
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt 2)⁻¹ * y⁻¹) volume 1 R := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (Real.sqrt 2)⁻¹ * y⁻¹) (Set.uIcc 1 R) := by
      refine continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ ?_)
      rw [Set.uIcc_of_le hR] at hy
      exact (lt_of_lt_of_le zero_lt_one hy.1).ne'
    exact hcont.intervalIntegrable
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (1 + y ^ 2))⁻¹) volume 1 R := by
    have hcont : Continuous (fun y : ℝ ↦ (Real.sqrt (1 + y ^ 2))⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hcont.intervalIntegrable 1 R
  have hmono : ∫ y in (1 : ℝ)..R, (Real.sqrt 2)⁻¹ * y⁻¹ ≤
      ∫ y in (1 : ℝ)..R, (Real.sqrt (1 + y ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on hR hint1 hint2 fun y hy ↦ ?_
    have hy1 : (1 : ℝ) ≤ y := hy.1
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hsq : 1 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
    have hrt : Real.sqrt (1 + y ^ 2) ≤ Real.sqrt 2 * y := by
      calc Real.sqrt (1 + y ^ 2) ≤ Real.sqrt (2 * y ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * Real.sqrt (y ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * y := by rw [Real.sqrt_sq hy0.le]
    have hinv := inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hrt
    simpa [mul_inv, mul_comm] using hinv
  have heval : ∫ y in (1 : ℝ)..R, (Real.sqrt 2)⁻¹ * y⁻¹ = (Real.sqrt 2)⁻¹ * Real.log R := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hR), div_one]
  exact heval ▸ hmono

/-- Nonexistence of a bounded or $L^2$ Biot–Savart shear velocity for the smooth
$L^2(\mathbb{T} \times \mathbb{R})$ pure-shear vorticity $\omega_\delta(x, y) =
\delta (1 + y^2)^{-1/2}$ ($\delta \ne 0$). -/
theorem erratum_biotSavart_no_bounded_shear_velocity {δ : ℝ} (hδ : δ ≠ 0) :
    (∀ u₀ : ℝ → ℝ, ContDiff ℝ 1 u₀ →
      (∀ y : ℝ, deriv u₀ y = -(biotSavartCounterVort δ (0, y))) →
      (¬ ∃ M : ℝ, ∀ y : ℝ, |u₀ y| ≤ M) ∧ ¬ MemLp u₀ 2 (volume : Measure ℝ)) ∧
    ¬ ∃ u_s : StripL2, MemStripH1 u_s ∧ stripPartialY u_s = -biotSavartCounterVortL2 δ := by
  refine ⟨fun u₀ hu₀_c1 hderiv ↦ ?_, fun ⟨u_s, hu_h1, hpy⟩ ↦ ?_⟩
  · let c : ℝ := |δ| * (Real.sqrt 2)⁻¹
    have hc : 0 < c := mul_pos (abs_pos.mpr hδ) (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    have hgrow : ∀ R : ℝ, 1 ≤ R → c * Real.log R ≤ |u₀ R| + |u₀ 1| := fun R hR ↦ by
      have hint : IntervalIntegrable (deriv u₀) volume 1 R :=
        (hu₀_c1.continuous_deriv le_rfl).intervalIntegrable 1 R
      have hftc : u₀ R - u₀ 1 = ∫ y in (1 : ℝ)..R, deriv u₀ y :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hu₀_c1.differentiable one_ne_zero y).hasDerivAt) hint).symm
      have heq_int : ∫ y in (1 : ℝ)..R, deriv u₀ y =
          -δ * ∫ y in (1 : ℝ)..R, (Real.sqrt (1 + y ^ 2))⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [hderiv y, biotSavartCounterVort_apply]; ring
      have hnonneg : 0 ≤ ∫ y in (1 : ℝ)..R, (Real.sqrt (1 + y ^ 2))⁻¹ :=
        intervalIntegral.integral_nonneg hR fun y _ ↦ by positivity
      have habs : |u₀ R - u₀ 1| = |δ| * ∫ y in (1 : ℝ)..R, (Real.sqrt (1 + y ^ 2))⁻¹ := by
        rw [hftc, heq_int, abs_mul, abs_neg, abs_of_nonneg hnonneg]
      have h1 := mul_le_mul_of_nonneg_left (log_le_sqrt_two_mul_integral_inv_sqrt hR)
        (abs_nonneg δ)
      rw [← mul_assoc] at h1
      exact h1.trans (habs ▸ abs_sub (u₀ R) (u₀ 1))
    refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hm ↦ ?_⟩
    · let R : ℝ := Real.exp ((max M 0 + |u₀ 1| + 1) / c)
      have hR1 : 1 ≤ R := Real.one_le_exp (div_nonneg (by positivity) hc.le)
      have hbd := hgrow R hR1
      have hlog : c * Real.log R = max M 0 + |u₀ 1| + 1 := by
        dsimp only [R]; rw [Real.log_exp]; field_simp [hc.ne']
      linarith [hM R, le_max_left M 0]
    · have hint_sq : Integrable (fun y : ℝ ↦ u₀ y ^ 2) volume := hm.integrable_sq
      let R₀ : ℝ := Real.exp ((1 + |u₀ 1|) / c)
      have hR₀1 : 1 ≤ R₀ := Real.one_le_exp (div_nonneg (by positivity) hc.le)
      have hR₀0 : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀1
      have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici R₀) volume := by
        refine hint_sq.integrableOn.mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
        have hyR₀ : R₀ ≤ y := hy
        have hy1 : 1 ≤ y := hR₀1.trans hyR₀
        have hlog : Real.log R₀ ≤ Real.log y := Real.log_le_log hR₀0 hyR₀
        have hbd := hgrow y hy1
        have h1_le : 1 + |u₀ 1| ≤ c * Real.log y := by
          have hl : c * Real.log R₀ = 1 + |u₀ 1| := by
            dsimp only [R₀]; rw [Real.log_exp]; field_simp [hc.ne']
          linarith [mul_le_mul_of_nonneg_left hlog hc.le]
        have habs1 : 1 ≤ |u₀ y| := by linarith
        rw [Real.norm_of_nonneg zero_le_one, ← sq_abs (u₀ y)]
        nlinarith
      rw [integrableOn_const_iff] at hconst
      have hlt : volume (Set.Ici R₀) < ⊤ := hconst.resolve_left (by norm_num)
      rw [Real.volume_Ici] at hlt
      exact lt_irrefl ⊤ hlt
  · let w : ModeL2 := stripModeCLM 0 u_s
    have hw_h1 : MemModeH1 w := (memStripH1_iff.mp hu_h1).1 0
    have hw_deriv : modeDerivY w = -invSqrtMode δ := by
      have h0 := congrArg (stripModeCLM 0) hpy
      rw [stripModeCLM_stripPartialY hu_h1 0, map_neg,
        stripModeCLM_zero_biotSavartCounterVortL2] at h0
      exact h0
    let c₀ : ℝ := |δ| * Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹
    have hc₀ : 0 < c₀ := mul_pos (mul_pos (abs_pos.mpr hδ) (Real.exp_pos _))
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    let R : ℝ := Real.exp ((‖w‖ * ‖modeGaussian‖ + 1) / c₀)
    have hR1 : 1 ≤ R := Real.one_le_exp (div_nonneg (by positivity) hc₀.le)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let c_gauss : ℝ := (2 * R ^ 2)⁻¹
    have hc_gauss : 0 < ((c_gauss : ℂ).re) := by
      rw [Complex.ofReal_re]; dsimp [c_gauss]; positivity
    let φ : SchwartzMap ℝ ℂ := SchwartzMap.gaussian hc_gauss
    have hφ_coe : (φ : ℝ → ℂ) = fun y : ℝ ↦ (Real.exp (-(c_gauss * y ^ 2)) : ℂ) := by
      ext y; rw [SchwartzMap.coe_gaussian_ofReal hc_gauss]; simp [Real.norm_eq_abs, sq_abs]
    have hφ_deriv : ∀ y : ℝ, deriv (φ : ℝ → ℂ) y =
        (((-(y / R ^ 2) * Real.exp (-(c_gauss * y ^ 2)) : ℝ) : ℂ)) := fun y ↦ by
      rw [hφ_coe]
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(c_gauss * t ^ 2)) (-(y / R ^ 2)) y := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
          simpa using hasDerivAt_pow 2 y
        refine ((h2.const_mul c_gauss).fun_neg).congr_deriv ?_
        dsimp only [c_gauss]; field_simp [hR0.ne']
      exact ((hd1.exp.congr_deriv (mul_comm _ _)).ofReal_comp).deriv
    have hdy_norm : ‖modeDerivY (φ.toLp 2 volume)‖ ≤ ‖modeGaussian‖ := by
      rw [modeDerivY_schwartz φ]
      set dφ : ModeL2 := (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume
      have hsq : ‖dφ‖ ^ 2 =
          ∫ y : ℝ, (-(y / R ^ 2) * Real.exp (-(c_gauss * y ^ 2))) ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) dφ, L2.inner_def,
          ← integral_re (L2.integrable_inner dφ dφ)]
        refine integral_congr_ae ?_
        filter_upwards [(SchwartzMap.derivCLM ℂ ℂ φ).coeFn_toLp 2 volume] with y hy
        rw [hy, SchwartzMap.derivCLM_apply, hφ_deriv y, RCLike.inner_apply,
          Complex.conj_ofReal, ← Complex.ofReal_mul, RCLike.re_to_complex,
          Complex.ofReal_re]; ring
      have heq : (fun y : ℝ ↦ (-(y / R ^ 2) * Real.exp (-(c_gauss * y ^ 2))) ^ 2) =
          fun y : ℝ ↦ R⁻¹ ^ 2 * (-(R⁻¹ * y) * Real.exp (-((R⁻¹ * y) ^ 2) / 2)) ^ 2 := by
        ext y; dsimp only [c_gauss]; field_simp [hR0.ne']
      rw [heq, integral_const_mul,
        Measure.integral_comp_mul_left (fun u : ℝ ↦ (-u * Real.exp (-(u ^ 2) / 2)) ^ 2) R⁻¹,
        inv_inv, abs_of_pos hR0, smul_eq_mul, ← shearCounterVel_base_memLp.2] at hsq
      have hle : ‖dφ‖ ^ 2 ≤ ‖modeGaussian‖ ^ 2 := by
        have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
        have hsimp : R⁻¹ ^ 2 * (R * ((1 / 2) * ‖modeGaussian‖ ^ 2)) =
            R⁻¹ * (1 / 2) * ‖modeGaussian‖ ^ 2 := by field_simp [hR0.ne']
        rw [hsimp] at hsq; rw [hsq]
        nlinarith [sq_nonneg ‖modeGaussian‖]
      nlinarith [norm_nonneg dφ, norm_nonneg modeGaussian]
    have hweak := (memModeH1_iff_weakDeriv.mp ⟨hw_h1, hw_deriv⟩) φ
    rw [inner_neg_left, neg_neg] at hweak
    have hupper : ‖⟪invSqrtMode δ, φ.toLp 2 volume⟫_ℂ‖ ≤ ‖w‖ * ‖modeGaussian‖ := by
      rw [← hweak]
      exact (norm_inner_le_norm w (modeDerivY (φ.toLp 2 volume))).trans
        (mul_le_mul_of_nonneg_left hdy_norm (norm_nonneg w))
    let f : ℝ → ℝ := fun y ↦ (Real.sqrt (1 + y ^ 2))⁻¹ * Real.exp (-(c_gauss * y ^ 2))
    have hf_int : Integrable f volume := by
      have hc : Integrable (fun y : ℝ ↦ δ * f y) volume := by
        refine (L2.integrable_inner (𝕜 := ℂ) (invSqrtMode δ) (φ.toLp 2 volume)).re.congr ?_
        filter_upwards [coeFn_invSqrtMode δ, φ.coeFn_toLp 2 volume] with y h1 h2
        rw [h1, h2, hφ_coe, RCLike.inner_apply, Complex.conj_ofReal]
        dsimp only [f]
        simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        ring
      exact (hc.const_mul δ⁻¹).congr (.of_forall fun y ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hδ, one_mul])
    have hre_eq : (⟪invSqrtMode δ, φ.toLp 2 volume⟫_ℂ).re = δ * ∫ y : ℝ, f y := by
      rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _),
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_invSqrtMode δ, φ.coeFn_toLp 2 volume] with y h1 h2
      rw [h1, h2, hφ_coe, RCLike.inner_apply, Complex.conj_ofReal]
      dsimp only [f]
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have hf_int_Icc : IntervalIntegrable f volume 1 R :=
      hf_int.intervalIntegrable
    have hg_int_Icc :
        IntervalIntegrable (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt (1 + y ^ 2))⁻¹)
          volume 1 R := by
      have hcont : Continuous (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt (1 + y ^ 2))⁻¹) :=
        continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y ↦
          (Real.sqrt_pos.mpr (by positivity)).ne')
      exact hcont.intervalIntegrable 1 R
    have hmono_Icc :
        ∫ y in (1 : ℝ)..R, Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt (1 + y ^ 2))⁻¹ ≤
          ∫ y in (1 : ℝ)..R, f y := by
      refine intervalIntegral.integral_mono_on hR1 hg_int_Icc hf_int_Icc fun y hy ↦ ?_
      have hy0 : 0 ≤ y := zero_le_one.trans hy.1
      have hyR : y ≤ R := hy.2
      have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(c_gauss * y ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : y ^ 2 ≤ R ^ 2 := by nlinarith
        have hdiv : c_gauss * y ^ 2 ≤ 1 / 2 := by
          dsimp only [c_gauss]
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
        linarith
      dsimp only [f]; rw [mul_comm (Real.exp (-(1 / 2 : ℝ)))]
      exact mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hIcc_le_univ : ∫ y in (1 : ℝ)..R, f y ≤ ∫ y : ℝ, f y := by
      rw [intervalIntegral.integral_of_le hR1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_le_integral hf_int (.of_forall fun y ↦ by
        dsimp only [f]; positivity)
    have hlower : c₀ * Real.log R ≤ ‖⟪invSqrtMode δ, φ.toLp 2 volume⟫_ℂ‖ := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ * Real.log R ≤ ∫ y : ℝ, f y := by
        have hmul := mul_le_mul_of_nonneg_left (log_le_sqrt_two_mul_integral_inv_sqrt hR1)
          (Real.exp_pos (-(1 / 2 : ℝ))).le
        rw [← intervalIntegral.integral_const_mul, ← mul_assoc] at hmul
        exact hmul.trans (hmono_Icc.trans hIcc_le_univ)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
      have hre_le : |(⟪invSqrtMode δ, φ.toLp 2 volume⟫_ℂ).re| ≤
          ‖⟪invSqrtMode δ, φ.toLp 2 volume⟫_ℂ‖ := Complex.abs_re_le_norm _
      rw [hre_eq, abs_mul] at hre_le
      calc c₀ * Real.log R =
            |δ| * (Real.exp (-(1 / 2 : ℝ)) * (Real.sqrt 2)⁻¹ * Real.log R) := by
              dsimp only [c₀]; ring
        _ ≤ |δ| * ∫ y : ℝ, f y := h2
        _ = |δ| * |∫ y : ℝ, f y| := by
              rw [abs_of_nonneg (integral_nonneg fun y ↦ by dsimp only [f]; positivity)]
        _ ≤ ‖⟪invSqrtMode δ, φ.toLp 2 volume⟫_ℂ‖ := hre_le
    have hlog : c₀ * Real.log R = ‖w‖ * ‖modeGaussian‖ + 1 := by
      dsimp only [R]; rw [Real.log_exp]; field_simp [hc₀.ne']
    linarith

end Papers.arxiv_2108_11602
