module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl C. Cowen, Christopher Felder,
   "Convexity of the Berezin range", arXiv:2109.12095, https://arxiv.org/abs/2109.12095, DOI:
   https://doi.org/10.1016/j.laa.2022.04.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HardyComposition

/-!
# Composition Operators on $H^2$ and Convexity of Their Berezin Ranges

This module formalizes Section 4 of Carl C. Cowen and Christopher Felder,
*Convexity of the Berezin Range* (`arXiv:2109.12095`,
`Berezin_Range_Cowen_Felder.tex`, lines 285–468), characterizing
when composition operators on the classical Hardy Hilbert space `TauCeti.HardySpace`
($H^2(\mathbb{D})$) induced by elliptic rotations and Blaschke disk automorphisms have convex
Berezin range, proved under standard Lean axioms.

## Main declarations

- **Elliptic rotation symbols and composition operators**:
  - `Papers.arxiv_2109_12095.ellipticSymbol`, `Papers.arxiv_2109_12095.ellipticSymbol_def`,
    `Papers.arxiv_2109_12095.ellipticSymbol_apply`,
    `Papers.arxiv_2109_12095.differentiableOn_ellipticSymbol`,
    `Papers.arxiv_2109_12095.mapsTo_ellipticSymbol`.
  - `Papers.arxiv_2109_12095.ellipticCompositionOp`,
    `Papers.arxiv_2109_12095.ellipticCompositionOp_def`,
    `Papers.arxiv_2109_12095.ellipticCompositionOp_eq_compositionOpRotation`,
    `Papers.arxiv_2109_12095.diskFunction_ellipticCompositionOp`.
  - `Papers.arxiv_2109_12095.berezinTransform_ellipticCompositionOp`,
    `Papers.arxiv_2109_12095.berezinRange_ellipticCompositionOp_one`,
    `Papers.arxiv_2109_12095.berezinRange_ellipticCompositionOp_neg_one`.
  - `Papers.arxiv_2109_12095.convex_berezinRange_ellipticCompositionOp_iff`,
    `Papers.arxiv_2109_12095.convex_berezinRange_ellipticCompositionOp_neg_one`,
    `Papers.arxiv_2109_12095.not_convex_berezinRange_ellipticCompositionOp_I`.
- **Blaschke factor symbols and composition operators**:
  - `Papers.arxiv_2109_12095.blaschkeSymbol`, `Papers.arxiv_2109_12095.blaschkeSymbol_def`,
    `Papers.arxiv_2109_12095.blaschkeSymbol_apply`,
    `Papers.arxiv_2109_12095.blaschkeSymbol_zero`,
    `Papers.arxiv_2109_12095.blaschkeSymbol_denom_ne_zero`,
    `Papers.arxiv_2109_12095.norm_sq_sub_norm_sq_blaschkeSymbol`,
    `Papers.arxiv_2109_12095.differentiableOn_blaschkeSymbol`,
    `Papers.arxiv_2109_12095.mapsTo_blaschkeSymbol`.
  - `Papers.arxiv_2109_12095.blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.blaschkeCompositionOp_def`,
    `Papers.arxiv_2109_12095.diskFunction_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.berezinTransform_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.berezinRange_blaschkeCompositionOp_zero`.
  - `Papers.arxiv_2109_12095.blaschkeBerezinConst`,
    `Papers.arxiv_2109_12095.blaschkeBerezinConst_def`,
    `Papers.arxiv_2109_12095.blaschkeBerezinConst_denom_pos`,
    `Papers.arxiv_2109_12095.blaschkeBerezinConst_pos`.
  - `Papers.arxiv_2109_12095.re_berezinTransform_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.im_berezinTransform_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.not_re_berezinTransform_blaschke_eq_misparenthesized`.
  - `Papers.arxiv_2109_12095.conj_mem_berezinRange_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.conj_image_berezinRange_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.ofReal_re_berezinTransform_mem_berezinRange_blaschke`.
  - `Papers.arxiv_2109_12095.radial_image_berezinTransform_blaschkeCompositionOp`,
    `Papers.arxiv_2109_12095.convex_berezinRange_blaschkeCompositionOp_iff`,
    `Papers.arxiv_2109_12095.not_convex_berezinRange_blaschkeCompositionOp_neg_half`.

## Source correspondence

In `Berezin_Range_Cowen_Felder.tex` (`arXiv:2109.12095`,
``, lines 285–468):
- Section 4.1 (`lines 295–334`):
  - Elliptic automorphism symbol $\varphi(z) = \zeta z$ and induced composition operator on $H^2$
    (`lines 296–300`): `ellipticSymbol`, `differentiableOn_ellipticSymbol`, `mapsTo_ellipticSymbol`,
    `ellipticCompositionOp`, `ellipticCompositionOp_eq_compositionOpRotation`.
  - Berezin transform formula (`lines 301–305`): `berezinTransform_ellipticCompositionOp`.
  - Explicit Berezin range evaluations at $\zeta = 1$ and $\zeta = -1$ (`lines 318–326`) and
    Figure 2 benchmark examples (`lines 308–312`): `berezinRange_ellipticCompositionOp_one`,
    `berezinRange_ellipticCompositionOp_neg_one`,
    `convex_berezinRange_ellipticCompositionOp_neg_one`,
    `not_convex_berezinRange_ellipticCompositionOp_I`.
  - Theorem 4.1 (``, `lines 313–333`):
    `convex_berezinRange_ellipticCompositionOp_iff`.
- Section 4.2 (`lines 337–467`):
  - Blaschke factor $\varphi_\alpha(z) = (z - \alpha)/(1 - \overline{\alpha}z)$ and composition
    operator $C_{\varphi_\alpha}$ (`lines 338–352`): `blaschkeSymbol`,
    `differentiableOn_blaschkeSymbol`, `mapsTo_blaschkeSymbol`, `blaschkeCompositionOp`,
    `berezinTransform_blaschkeCompositionOp`.
  - Normalization factor $c_{\alpha,z}$ and Lemma 4.2 (``, `lines 364–402`):
    `blaschkeBerezinConst`, `blaschkeBerezinConst_denom_pos`, `blaschkeBerezinConst_pos`,
    `re_berezinTransform_blaschkeCompositionOp`, `im_berezinTransform_blaschkeCompositionOp`,
    `not_re_berezinTransform_blaschke_eq_misparenthesized`.
  - Proposition 4.3 (``, `lines 407–419`):
    `conj_mem_berezinRange_blaschkeCompositionOp`,
    `conj_image_berezinRange_blaschkeCompositionOp`.
  - Corollary 4.4 (`lines 423–431`):
    `ofReal_re_berezinTransform_mem_berezinRange_blaschke`.
  - Radial image evaluation (`lines 449–456`), Theorem 4.5 (``, `lines 434–466`),
    and Figure 3 benchmark witness $\alpha = -1/2$ (`lines 355–361`):
    `berezinRange_blaschkeCompositionOp_zero`,
    `radial_image_berezinTransform_blaschkeCompositionOp`,
    `convex_berezinRange_blaschkeCompositionOp_iff`,
    `not_convex_berezinRange_blaschkeCompositionOp_neg_half`.

## Formalization notes

1. **Lemma 4.2 (``, line 367)**: the displayed real-part formula
   `c_{\alpha,z} (1 - |z|^2)(1 - \Re\{\overline{\alpha} z\}) + 2 (\Im\{\overline{\alpha}z\})^2)`
   omits an opening parenthesis after `c_{\alpha,z}` and places a stray closing parenthesis after
   `\Re\{\overline{\alpha} z\}`. Lines 398 and 453 give the intended parenthesization
   `c_{\alpha,z} ((1 - |z|^2)(1 - \Re\{\overline{\alpha} z\}) + 2 (\Im\{\overline{\alpha}z\})^2)`,
   proved in `re_berezinTransform_blaschkeCompositionOp`; the misparenthesized reading
   `c_{\alpha,z} (1 - |z|^2) ((1 - \Re\{\overline{\alpha} z\}) + 2 (\Im\{\overline{\alpha}z\})^2)`
   is disproved at $\alpha = i/2$, $z = 1/2$ in
   `not_re_berezinTransform_blaschke_eq_misparenthesized`.
2. **Proof note on Theorem 4.5 (``, lines 458–463)**: for $\alpha \neq 0$, the
   radial limit $\lim_{\rho \to 1^-} \tilde{C}_{\varphi_\alpha}(\rho e^{i\theta})$ equals $0$ along
   rays where $\Im(\overline{\alpha} e^{i\theta}) \neq 0$ (such as the perpendicular ray
   $z_\rho = \rho i \alpha / |\alpha|$ used in `convex_berezinRange_blaschkeCompositionOp_iff`),
   whereas along the collinear ray $z = r\alpha$ line 454 gives
   $\tilde{C}_{\varphi_\alpha}(r\alpha) = 1 - r|\alpha|^2 \to 1 \mp |\alpha| \neq 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12095

open Complex Metric Set

/-! ### Elliptic Rotation Symbols and Composition Operators -/

section Elliptic

/-- The elliptic rotation symbol `z ↦ ζ * z` on `ℂ` with multiplier `ζ : ℂ`. -/
def ellipticSymbol (ζ z : ℂ) : ℂ :=
  ζ * z

/-- Function-level definitional formula for `ellipticSymbol`. -/
theorem ellipticSymbol_def (ζ : ℂ) :
    ellipticSymbol ζ = fun z ↦ ζ * z := by
  ext z
  rw [ellipticSymbol]

/-- Pointwise evaluation formula for `ellipticSymbol`. -/
@[simp, grind =]
theorem ellipticSymbol_apply (ζ z : ℂ) :
    ellipticSymbol ζ z = ζ * z := by
  rw [ellipticSymbol]

/-- For every `ζ : ℂ`, the elliptic symbol `ellipticSymbol ζ` is complex differentiable on the open
unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ellipticSymbol (ζ : ℂ) :
    DifferentiableOn ℂ (ellipticSymbol ζ) (Metric.ball 0 1) := by
  rw [ellipticSymbol_def]
  exact ((differentiable_const ζ).mul differentiable_id).differentiableOn

/-- When `‖ζ‖ = 1`, `ellipticSymbol ζ` maps the open unit disk `Metric.ball (0 : ℂ) 1` into
itself. -/
theorem mapsTo_ellipticSymbol {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Set.MapsTo (ellipticSymbol ζ) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, ellipticSymbol_apply, norm_mul, hζ, one_mul]
  exact mem_ball_zero_iff.mp hz

/-- The bounded composition operator `C_{ζ ·}` on `TauCeti.HardySpace` induced by a unit-modulus
elliptic rotation `‖ζ‖ = 1`. -/
def ellipticCompositionOp {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.HardySpace.compositionOp (ellipticSymbol ζ)
    (differentiableOn_ellipticSymbol ζ) (mapsTo_ellipticSymbol hζ)

/-- Definitional formula for `ellipticCompositionOp`. -/
theorem ellipticCompositionOp_def {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ellipticCompositionOp hζ =
      TauCeti.HardySpace.compositionOp (ellipticSymbol ζ)
        (differentiableOn_ellipticSymbol ζ) (mapsTo_ellipticSymbol hζ) := by
  rw [ellipticCompositionOp]

/-- `ellipticCompositionOp hζ` coincides with the continuous linear map underlying the unitary
rotation operator `TauCeti.HardySpace.compositionOpRotation ζ hζ`. -/
theorem ellipticCompositionOp_eq_compositionOpRotation {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ellipticCompositionOp hζ =
      (TauCeti.HardySpace.compositionOpRotation ζ hζ :
        TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) := by
  rw [ellipticCompositionOp_def,
    TauCeti.HardySpace.toContinuousLinearMap_compositionOpRotation ζ hζ
      (differentiableOn_ellipticSymbol ζ) (mapsTo_ellipticSymbol hζ)]
  exact TauCeti.HardySpace.compositionOp_congr _ _ _ _ fun z _ ↦ rfl

/-- Pointwise evaluation of `ellipticCompositionOp hζ` on holomorphic disk functions inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem diskFunction_ellipticCompositionOp {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (x : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (ellipticCompositionOp hζ x).diskFunction z = x.diskFunction (ζ * z) := by
  rw [ellipticCompositionOp_def, TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz,
    ellipticSymbol_apply]

private lemma one_sub_norm_sq_mul_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - ((‖z‖ ^ 2 : ℝ) : ℂ) * ζ ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlt : ‖((‖z‖ ^ 2 : ℝ) : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hζ, mul_one]
    nlinarith [norm_nonneg z]
  intro h0
  have heq : ((‖z‖ ^ 2 : ℝ) : ℂ) * ζ = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Explicit Berezin transform formula for an elliptic rotation composition operator on `H²`:
for `‖ζ‖ = 1` and `z ∈ Metric.ball (0 : ℂ) 1`,
`berezinTransform (ellipticCompositionOp hζ) z = (1 - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2 * ζ)`. -/
theorem berezinTransform_ellipticCompositionOp {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.HardySpace.berezinTransform (ellipticCompositionOp hζ) z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - ((‖z‖ ^ 2 : ℝ) : ℂ) * ζ) := by
  rw [ellipticCompositionOp_def, TauCeti.HardySpace.berezinTransform_compositionOp _ _ hz,
    ellipticSymbol_apply]
  congr 1
  have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  calc 1 - starRingEnd ℂ z * (ζ * z)
      = 1 - (starRingEnd ℂ z * z) * ζ := by ring
    _ = 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) * ζ := by rw [hzz]

/-- At `ζ = 1`, the Berezin range of `ellipticCompositionOp` on `H²` is `{1}`. -/
theorem berezinRange_ellipticCompositionOp_one (hζ : ‖(1 : ℂ)‖ = 1) :
    TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ) = {(1 : ℂ)} := by
  have hcongr : ellipticCompositionOp hζ =
      TauCeti.HardySpace.compositionOp id differentiableOn_id (mapsTo_id (Metric.ball 0 1)) := by
    rw [ellipticCompositionOp_def]
    exact TauCeti.HardySpace.compositionOp_congr _ _ _ _ fun z _ ↦ by simp
  rw [hcongr, TauCeti.HardySpace.berezinRange_compositionOp_id]

/-- At `ζ = -1`, the Berezin range of `ellipticCompositionOp` on `H²` is the half-open real
interval `(0, 1]` embedded in `ℂ`. -/
theorem berezinRange_ellipticCompositionOp_neg_one (hζ : ‖(-1 : ℂ)‖ = 1) :
    TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ) =
      Complex.ofReal '' Set.Ioc (0 : ℝ) 1 := by
  ext w
  simp only [TauCeti.HardySpace.mem_berezinRange_iff, Set.mem_image, Set.mem_Ioc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [berezinTransform_ellipticCompositionOp hζ hz]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    refine ⟨(1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2), ⟨div_pos (by nlinarith [norm_nonneg z]) hpos, ?_⟩, ?_⟩
    · rw [div_le_one hpos]
      nlinarith [sq_nonneg ‖z‖]
    · push_cast
      congr 1
      ring
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hrad_nonneg : 0 ≤ (1 - t) / (1 + t) :=
      div_nonneg (by linarith) (by linarith)
    set r : ℝ := √((1 - t) / (1 + t))
    have hr_sq : r ^ 2 = (1 - t) / (1 + t) := Real.sq_sqrt hrad_nonneg
    have hr_lt : r < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
      linarith
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hr_lt
    refine ⟨(r : ℂ), hz, ?_⟩
    rw [berezinTransform_ellipticCompositionOp hζ hz]
    have hnorm : ‖(r : ℂ)‖ ^ 2 = (1 - t) / (1 + t) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hr_sq]
    rw [hnorm]
    have ht_add : (1 : ℝ) + t ≠ 0 := by linarith
    have hreal : (1 - (1 - t) / (1 + t)) / (1 + (1 - t) / (1 + t)) = t := by
      field_simp
      ring
    calc ((1 - (1 - t) / (1 + t) : ℝ) : ℂ) / (1 - (((1 - t) / (1 + t) : ℝ) : ℂ) * (-1))
        = (((1 - (1 - t) / (1 + t)) / (1 + (1 - t) / (1 + t)) : ℝ) : ℂ) := by
          push_cast
          congr 1
          ring
      _ = (t : ℂ) := by rw [hreal]

/-- Every point `w` in the Berezin range of `ellipticCompositionOp hζ` lies on the real-algebraic
locus `ζ.im * (w.re ^ 2 + w.im ^ 2 - w.re) + (1 - ζ.re) * w.im = 0`. -/
private lemma elliptic_berezin_locus {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {w : ℂ} (hw : w ∈ TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ)) :
    ζ.im * (w.re ^ 2 + w.im ^ 2 - w.re) + (1 - ζ.re) * w.im = 0 := by
  obtain ⟨z, hz, rfl⟩ := TauCeti.HardySpace.mem_berezinRange_iff.mp hw
  set s : ℝ := ‖z‖ ^ 2
  set d : ℂ := 1 - (s : ℂ) * ζ
  have hd_ne : d ≠ 0 := one_sub_norm_sq_mul_ne_zero hζ hz
  have hD_pos : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd_ne
  have hd_re : d.re = 1 - s * ζ.re := by simp [d]
  have hd_im : d.im = -(s * ζ.im) := by simp [d]
  have hD_eq : Complex.normSq d = (1 - s * ζ.re) ^ 2 + (s * ζ.im) ^ 2 := by
    rw [Complex.normSq_apply, hd_re, hd_im]; ring
  set w := TauCeti.HardySpace.berezinTransform (ellipticCompositionOp hζ) z
  have hw_eq : w = ((1 - s : ℝ) : ℂ) / d := berezinTransform_ellipticCompositionOp hζ hz
  have hw_re : w.re = (1 - s) * (1 - s * ζ.re) / Complex.normSq d := by
    rw [hw_eq, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hd_re]
    ring
  have hw_im : w.im = (1 - s) * (s * ζ.im) / Complex.normSq d := by
    rw [hw_eq, div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, hd_im]
    ring
  rw [hw_re, hw_im]
  have hne : Complex.normSq d ≠ 0 := hD_pos.ne'
  field_simp [hne]
  rw [hD_eq]
  ring

/-- For a unit-modulus complex number `‖ζ‖ = 1`, the Berezin range of the elliptic rotation
composition operator `ellipticCompositionOp hζ` on `H²` is convex if and only if
`ζ = 1 ∨ ζ = -1`. -/
theorem convex_berezinRange_ellipticCompositionOp_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Convex ℝ (TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ)) ↔ ζ = 1 ∨ ζ = -1 := by
  constructor
  · intro hconv
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hhalf_mem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    set w₁ := TauCeti.HardySpace.berezinTransform (ellipticCompositionOp hζ) 0
    set w₂ := TauCeti.HardySpace.berezinTransform (ellipticCompositionOp hζ) (1 / 2)
    have hw₁_mem : w₁ ∈ TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ) :=
      TauCeti.HardySpace.mem_berezinRange_iff.mpr ⟨0, h0_mem, rfl⟩
    have hw₂_mem : w₂ ∈ TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ) :=
      TauCeti.HardySpace.mem_berezinRange_iff.mpr ⟨1 / 2, hhalf_mem, rfl⟩
    set m : ℂ := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
    have hm_mem : m ∈ TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ) :=
      hconv hw₁_mem hw₂_mem (by norm_num) (by norm_num) (by norm_num)
    have hq₁ := elliptic_berezin_locus hζ hw₁_mem
    have hq₂ := elliptic_berezin_locus hζ hw₂_mem
    have hqm := elliptic_berezin_locus hζ hm_mem
    have hm_re : m.re = (w₁.re + w₂.re) / 2 := by
      simp only [m, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hm_im : m.im = (w₁.im + w₂.im) / 2 := by
      simp only [m, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
    rw [hm_re, hm_im] at hqm
    have hprod : ζ.im * ((w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with him0 | hdist0
    · have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        have hnsq : Complex.normSq ζ = 1 := by
          rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
        rw [Complex.normSq_apply] at hnsq
        linarith
      rw [him0] at hsq
      have hre_sq : ζ.re ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hre_sq with hre1 | hre_neg1
      · left; exact Complex.ext (by simp [hre1]) (by simp [him0])
      · right; exact Complex.ext (by simp [hre_neg1]) (by simp [him0])
    · left
      have hre_eq : w₁.re = w₂.re := by
        nlinarith [sq_nonneg (w₁.re - w₂.re), sq_nonneg (w₁.im - w₂.im)]
      have him_eq : w₁.im = w₂.im := by
        nlinarith [sq_nonneg (w₁.re - w₂.re), sq_nonneg (w₁.im - w₂.im)]
      have hw_eq : w₁ = w₂ := Complex.ext hre_eq him_eq
      have hw₁_val : w₁ = 1 := by
        dsimp only [w₁]
        rw [berezinTransform_ellipticCompositionOp hζ h0_mem]
        simp
      have hw₂_val : w₂ = (3 / 4 : ℂ) / (1 - (1 / 4 : ℂ) * ζ) := by
        dsimp only [w₂]
        rw [berezinTransform_ellipticCompositionOp hζ hhalf_mem]
        norm_num
      have hd_ne : 1 - ((‖(1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ ≠ 0 :=
        one_sub_norm_sq_mul_ne_zero hζ hhalf_mem
      have hd_ne' : 1 - (1 / 4 : ℂ) * ζ ≠ 0 := by
        norm_num at hd_ne
        exact hd_ne
      rw [hw₁_val, hw₂_val, eq_div_iff hd_ne', one_mul] at hw_eq
      linear_combination -(4 : ℂ) * hw_eq
  · rintro (rfl | rfl)
    · rw [berezinRange_ellipticCompositionOp_one hζ]
      exact convex_singleton (1 : ℂ)
    · rw [berezinRange_ellipticCompositionOp_neg_one hζ]
      exact (convex_Ioc (0 : ℝ) 1).linear_image Complex.ofRealLI.toLinearMap

/-- Non-degenerate positive benchmark witness: for `ζ = -1`, the Berezin range of
`ellipticCompositionOp` on `H²` is convex and contains at least two distinct points (`1 / 2` and
`1`). -/
theorem convex_berezinRange_ellipticCompositionOp_neg_one :
    ∃ hζ : ‖(-1 : ℂ)‖ = 1,
      Convex ℝ (TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ)) ∧
        Set.Nontrivial (TauCeti.HardySpace.berezinRange (ellipticCompositionOp hζ)) := by
  have hζ : ‖(-1 : ℂ)‖ = 1 := by simp
  refine ⟨hζ, (convex_berezinRange_ellipticCompositionOp_iff hζ).mpr (Or.inr rfl), ?_⟩
  rw [berezinRange_ellipticCompositionOp_neg_one hζ]
  refine ⟨((1 / 2 : ℝ) : ℂ), ⟨1 / 2, by norm_num, rfl⟩, (1 : ℂ), ⟨1, by norm_num, by simp⟩, ?_⟩
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Negative benchmark witness: for `ζ = Complex.I`, the Berezin range of `ellipticCompositionOp`
on `H²` is not convex. -/
theorem not_convex_berezinRange_ellipticCompositionOp_I :
    ¬ Convex ℝ (TauCeti.HardySpace.berezinRange (ellipticCompositionOp Complex.norm_I)) := by
  rw [convex_berezinRange_ellipticCompositionOp_iff Complex.norm_I]
  rintro (h | h) <;>
    · have him := congrArg Complex.im h
      norm_num at him

end Elliptic

/-! ### Blaschke Factor Symbols and Composition Operators -/

section Blaschke

/-- The Blaschke disk automorphism symbol `φ_α(z) = (z - α) / (1 - conj α * z)` associated with
parameter `α : ℂ`. -/
def blaschkeSymbol (α z : ℂ) : ℂ :=
  (z - α) / (1 - starRingEnd ℂ α * z)

/-- Function-level definitional formula for `blaschkeSymbol`. -/
theorem blaschkeSymbol_def (α : ℂ) :
    blaschkeSymbol α = fun z ↦ (z - α) / (1 - starRingEnd ℂ α * z) := by
  ext z
  rw [blaschkeSymbol]

/-- Pointwise evaluation formula for `blaschkeSymbol`. -/
@[simp, grind =]
theorem blaschkeSymbol_apply (α z : ℂ) :
    blaschkeSymbol α z = (z - α) / (1 - starRingEnd ℂ α * z) := by
  rw [blaschkeSymbol]

/-- At `α = 0`, `blaschkeSymbol 0` evaluates to the identity on `ℂ`. -/
theorem blaschkeSymbol_zero (z : ℂ) :
    blaschkeSymbol 0 z = z := by
  simp [blaschkeSymbol_apply]

/-- For `α, z ∈ Metric.ball (0 : ℂ) 1`, the denominator `1 - conj α * z` of `blaschkeSymbol α z`
is nonzero. -/
theorem blaschkeSymbol_denom_ne_zero {α z : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - starRingEnd ℂ α * z ≠ 0 := by
  have hα1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod : ‖starRingEnd ℂ α * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg α, norm_nonneg z]
  intro h0
  have heq : starRingEnd ℂ α * z = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hprod
  exact lt_irrefl 1 hprod

/-- Algebraic Blaschke norm identity:
`‖1 - conj α * z‖ ^ 2 - ‖z - α‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖z‖ ^ 2)` for all `α, z : ℂ`. -/
theorem norm_sq_sub_norm_sq_blaschkeSymbol (α z : ℂ) :
    ‖1 - starRingEnd ℂ α * z‖ ^ 2 - ‖z - α‖ ^ 2 = (1 - ‖α‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- For `α ∈ Metric.ball (0 : ℂ) 1`, `blaschkeSymbol α` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_blaschkeSymbol {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (blaschkeSymbol α) (Metric.ball 0 1) := by
  rw [blaschkeSymbol_def]
  exact (differentiableOn_id.sub (differentiableOn_const α)).div
    ((differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_const (starRingEnd ℂ α)).mul differentiableOn_id))
    fun z hz ↦ blaschkeSymbol_denom_ne_zero hα hz

/-- For `α ∈ Metric.ball (0 : ℂ) 1`, `blaschkeSymbol α` maps `Metric.ball (0 : ℂ) 1` into
itself. -/
theorem mapsTo_blaschkeSymbol {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Set.MapsTo (blaschkeSymbol α) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, blaschkeSymbol_apply, norm_div]
  have hα1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hdiff_pos : 0 < ‖1 - starRingEnd ℂ α * z‖ ^ 2 - ‖z - α‖ ^ 2 := by
    rw [norm_sq_sub_norm_sq_blaschkeSymbol]
    exact mul_pos (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg z])
  have hden_pos : 0 < ‖1 - starRingEnd ℂ α * z‖ :=
    norm_pos_iff.mpr (blaschkeSymbol_denom_ne_zero hα hz)
  rw [div_lt_one hden_pos]
  nlinarith [norm_nonneg (z - α)]

/-- The bounded composition operator `C_{φ_α}` on `TauCeti.HardySpace` induced by the Blaschke
factor `blaschkeSymbol α` for `α ∈ Metric.ball (0 : ℂ) 1`. -/
def blaschkeCompositionOp {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.HardySpace.compositionOp (blaschkeSymbol α)
    (differentiableOn_blaschkeSymbol hα) (mapsTo_blaschkeSymbol hα)

/-- Definitional formula for `blaschkeCompositionOp`. -/
theorem blaschkeCompositionOp_def {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeCompositionOp hα =
      TauCeti.HardySpace.compositionOp (blaschkeSymbol α)
        (differentiableOn_blaschkeSymbol hα) (mapsTo_blaschkeSymbol hα) := by
  rw [blaschkeCompositionOp]

/-- Pointwise evaluation of `blaschkeCompositionOp hα` on holomorphic disk functions inside
`Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem diskFunction_blaschkeCompositionOp {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (x : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (blaschkeCompositionOp hα x).diskFunction z = x.diskFunction (blaschkeSymbol α z) := by
  rw [blaschkeCompositionOp_def, TauCeti.HardySpace.diskFunction_compositionOp _ _ _ hz]

/-- Explicit Berezin transform formula for a Blaschke composition operator on `H²`:
for `α, z ∈ Metric.ball (0 : ℂ) 1`,
`berezinTransform (blaschkeCompositionOp hα) z = (1 - ‖z‖ ^ 2) / (1 - conj z * blaschkeSymbol α z)`.
-/
theorem berezinTransform_blaschkeCompositionOp {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ z * blaschkeSymbol α z) := by
  rw [blaschkeCompositionOp_def, TauCeti.HardySpace.berezinTransform_compositionOp _ _ hz]

/-- At `α = 0`, `blaschkeCompositionOp` reduces to the identity composition operator and has
Berezin range `{1}`. -/
theorem berezinRange_blaschkeCompositionOp_zero (hα : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) = {(1 : ℂ)} := by
  have hcongr : blaschkeCompositionOp hα =
      TauCeti.HardySpace.compositionOp id differentiableOn_id (mapsTo_id (Metric.ball 0 1)) := by
    rw [blaschkeCompositionOp_def]
    exact TauCeti.HardySpace.compositionOp_congr _ _ _ _ fun z _ ↦ by simp
  rw [hcongr, TauCeti.HardySpace.berezinRange_compositionOp_id]

/-- Positive real scaling factor
`c_{α, z} = (1 - ‖z‖ ^ 2) / ‖(1 - ‖z‖ ^ 2) + 2i Im(α * conj z)‖ ^ 2`
governing the real and imaginary parts of the Berezin transform of `blaschkeCompositionOp`. -/
def blaschkeBerezinConst (α z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((α * starRingEnd ℂ z).im : ℂ)‖ ^ 2

/-- Definitional formula for `blaschkeBerezinConst`. -/
theorem blaschkeBerezinConst_def (α z : ℂ) :
    blaschkeBerezinConst α z =
      (1 - ‖z‖ ^ 2) /
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((α * starRingEnd ℂ z).im : ℂ)‖ ^ 2 := by
  rw [blaschkeBerezinConst]

private lemma norm_sq_blaschkeBerezin_denom (α z : ℂ) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((α * starRingEnd ℂ z).im : ℂ)‖ ^ 2 =
      (1 - ‖z‖ ^ 2) ^ 2 + (2 * (α * starRingEnd ℂ z).im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- For `z ∈ Metric.ball (0 : ℂ) 1` and any `α : ℂ`, the denominator of `blaschkeBerezinConst α z`
is strictly positive. -/
theorem blaschkeBerezinConst_denom_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (α : ℂ) :
    0 < ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((α * starRingEnd ℂ z).im : ℂ)‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [norm_sq_blaschkeBerezin_denom]
  positivity

/-- For `z ∈ Metric.ball (0 : ℂ) 1` and any `α : ℂ`, `blaschkeBerezinConst α z` is strictly
positive. -/
theorem blaschkeBerezinConst_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (α : ℂ) :
    0 < blaschkeBerezinConst α z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [blaschkeBerezinConst_def]
  exact div_pos (by nlinarith [norm_nonneg z]) (blaschkeBerezinConst_denom_pos hz α)

/-- Cartesian decomposition of `berezinTransform (blaschkeCompositionOp hα) z` in terms of
`blaschkeBerezinConst α z`. -/
private lemma berezinTransform_blaschkeCompositionOp_eq_const_mul
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z =
      ((blaschkeBerezinConst α z *
          ((1 - ‖z‖ ^ 2) * (1 - (starRingEnd ℂ α * z).re) +
            2 * (starRingEnd ℂ α * z).im ^ 2) : ℝ) : ℂ) +
        Complex.I *
          ((blaschkeBerezinConst α z * (starRingEnd ℂ α * z).im *
              (1 + ‖z‖ ^ 2 - 2 * (starRingEnd ℂ α * z).re) : ℝ) : ℂ) := by
  rw [berezinTransform_blaschkeCompositionOp hα hz, blaschkeSymbol_apply, blaschkeBerezinConst_def]
  set d₁ : ℂ := 1 - starRingEnd ℂ α * z
  set D : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * Complex.I * ((α * starRingEnd ℂ z).im : ℂ)
  have hd₁_ne : d₁ ≠ 0 := blaschkeSymbol_denom_ne_zero hα hz
  have hD_norm_pos : 0 < ‖D‖ ^ 2 := blaschkeBerezinConst_denom_pos hz α
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hD_norm_pos
    exact lt_irrefl 0 hD_norm_pos
  have hnum_id : d₁ - starRingEnd ℂ z * (z - α) = D := by
    apply Complex.ext
    · simp only [d₁, D, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    · simp only [d₁, D, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have hden_eq : 1 - starRingEnd ℂ z * ((z - α) / d₁) = D / d₁ := by
    rw [← mul_div_assoc, one_sub_div hd₁_ne, hnum_id]
  rw [hden_eq, div_div_eq_mul_div]
  have hD_conj : D * starRingEnd ℂ D = ((‖D‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hmul_conj :
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * d₁) / D =
        (((1 - ‖z‖ ^ 2) / ‖D‖ ^ 2 : ℝ) : ℂ) * (d₁ * starRingEnd ℂ D) := by
    have hD2_ne : ((‖D‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_norm_pos.ne'
    rw [div_eq_iff hD_ne]
    calc (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * d₁)
        = (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / ((‖D‖ ^ 2 : ℝ) : ℂ)) * (d₁ * (D * starRingEnd ℂ D)) := by
          rw [hD_conj]; field_simp [hD2_ne]
      _ = (((1 - ‖z‖ ^ 2) / ‖D‖ ^ 2 : ℝ) : ℂ) * (d₁ * starRingEnd ℂ D) * D := by
          rw [Complex.ofReal_div]; ring
  rw [hmul_conj]
  apply Complex.ext
  · simp only [d₁, D, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    ring
  · simp only [d₁, D, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
      Complex.sub_re, Complex.mul_re]
    ring

/-- Explicit formula for the real part of the Berezin transform of `blaschkeCompositionOp hα` on
`Metric.ball (0 : ℂ) 1`. -/
theorem re_berezinTransform_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z).re =
      blaschkeBerezinConst α z *
        ((1 - ‖z‖ ^ 2) * (1 - (starRingEnd ℂ α * z).re) +
          2 * (starRingEnd ℂ α * z).im ^ 2) := by
  rw [berezinTransform_blaschkeCompositionOp_eq_const_mul hα hz]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]

/-- Explicit formula for the imaginary part of the Berezin transform of `blaschkeCompositionOp hα`
on `Metric.ball (0 : ℂ) 1`. -/
theorem im_berezinTransform_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z).im =
      blaschkeBerezinConst α z * (starRingEnd ℂ α * z).im *
        (1 + ‖z‖ ^ 2 - 2 * (starRingEnd ℂ α * z).re) := by
  rw [berezinTransform_blaschkeCompositionOp_eq_const_mul hα hz]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Counterexample refuting the misparenthesized real-part expression at `α = Complex.I / 2` and
`z = 1 / 2`: multiplying `2 * (conj α * z).im ^ 2` by `1 - ‖z‖ ^ 2` yields a strictly smaller value
than the true real part of `berezinTransform (blaschkeCompositionOp hα) z`. -/
theorem not_re_berezinTransform_blaschke_eq_misparenthesized :
    ∃ hα : Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1,
      (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
        (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) (1 / 2)).re ≠
          blaschkeBerezinConst (Complex.I / 2) (1 / 2) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) *
            ((1 - (starRingEnd ℂ (Complex.I / 2) * (1 / 2)).re) +
              2 * (starRingEnd ℂ (Complex.I / 2) * (1 / 2)).im ^ 2) := by
  have hα : Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I]
    norm_num
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  refine ⟨hα, hz, ?_⟩
  rw [re_berezinTransform_blaschkeCompositionOp hα hz]
  have hc_pos : 0 < blaschkeBerezinConst (Complex.I / 2) (1 / 2) :=
    blaschkeBerezinConst_pos hz (Complex.I / 2)
  have hre : (starRingEnd ℂ (Complex.I / 2) * (1 / 2 : ℂ)).re = 0 := by
    norm_num [map_div₀, Complex.conj_I, map_ofNat]
  have him : (starRingEnd ℂ (Complex.I / 2) * (1 / 2 : ℂ)).im = -1 / 4 := by
    norm_num [map_div₀, Complex.conj_I, map_ofNat]
  have hnorm : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  rw [hre, him, hnorm]
  intro heq
  nlinarith

/-- The Berezin range of `blaschkeCompositionOp hα` on `H²` is closed under complex conjugation. -/
theorem conj_mem_berezinRange_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∈ TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα)) :
    starRingEnd ℂ w ∈ TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [berezinRange_blaschkeCompositionOp_zero hα] at hw ⊢
    rw [Set.mem_singleton_iff.mp hw, map_one]
    exact Set.mem_singleton (1 : ℂ)
  · obtain ⟨z, hz, rfl⟩ := TauCeti.HardySpace.mem_berezinRange_iff.mp hw
    have hα_norm_ne : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα0
    have hconj_α_ne : starRingEnd ℂ α ≠ 0 := by
      intro h0
      apply hα0
      simpa only [starRingEnd_self_apply, map_zero] using congrArg (starRingEnd ℂ) h0
    set z' : ℂ := (α / starRingEnd ℂ α) * starRingEnd ℂ z
    have hz'_norm : ‖z'‖ = ‖z‖ := by
      rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj, div_self hα_norm_ne, one_mul]
    have hz' : z' ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz'_norm]
      exact mem_ball_zero_iff.mp hz
    have hconj_z' : starRingEnd ℂ z' = (starRingEnd ℂ α / α) * z := by
      simp only [z', map_mul, map_div₀, starRingEnd_self_apply]
    have hden_z' : 1 - starRingEnd ℂ α * z' = 1 - α * starRingEnd ℂ z := by
      simp only [z']
      field_simp [hconj_α_ne]
    have hden_ne : 1 - α * starRingEnd ℂ z ≠ 0 := by
      rw [← hden_z']
      exact blaschkeSymbol_denom_ne_zero hα hz'
    refine TauCeti.HardySpace.mem_berezinRange_iff.mpr ⟨z', hz', ?_⟩
    rw [berezinTransform_blaschkeCompositionOp hα hz',
      berezinTransform_blaschkeCompositionOp hα hz, map_div₀, Complex.conj_ofReal, hz'_norm]
    congr 1
    rw [hconj_z', blaschkeSymbol_apply, blaschkeSymbol_apply, hden_z', map_sub, map_one, map_mul,
      starRingEnd_self_apply, map_div₀, map_sub, map_sub, map_one, map_mul, starRingEnd_self_apply]
    dsimp only [z']
    field_simp [hα0, hconj_α_ne, hden_ne]

/-- Symmetry of the Berezin range of `blaschkeCompositionOp hα` about the real axis:
complex conjugation maps `berezinRange (blaschkeCompositionOp hα)` onto itself. -/
theorem conj_image_berezinRange_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    starRingEnd ℂ '' TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) =
      TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact conj_mem_berezinRange_blaschkeCompositionOp hα hu
  · intro hw
    exact ⟨starRingEnd ℂ w, conj_mem_berezinRange_blaschkeCompositionOp hα hw,
      starRingEnd_self_apply w⟩

/-- If the Berezin range of `blaschkeCompositionOp hα` on `H²` is convex, then for every
`z ∈ Metric.ball (0 : ℂ) 1`, the real part `(berezinTransform (blaschkeCompositionOp hα) z).re`
lies in `berezinRange (blaschkeCompositionOp hα)`. -/
theorem ofReal_re_berezinTransform_mem_berezinRange_blaschke
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (hconv : Convex ℝ (TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z).re : ℂ) ∈
      TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) := by
  set w := TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z
  have hw : w ∈ TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) :=
    TauCeti.HardySpace.mem_berezinRange_iff.mpr ⟨z, hz, rfl⟩
  have hw_conj : starRingEnd ℂ w ∈ TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα) :=
    conj_mem_berezinRange_blaschkeCompositionOp hα hw
  have hmid := hconv hw hw_conj (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • starRingEnd ℂ w = (w.re : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_im, zero_mul, add_zero]
      ring
  rwa [hmid_eq] at hmid

/-- Evaluation of `berezinTransform (blaschkeCompositionOp hα)` along the diameter `r • α`
(`r ∈ (-1 / ‖α‖, 1 / ‖α‖)`): `berezinTransform (blaschkeCompositionOp hα) (r * α) = 1 - r * ‖α‖^2`.
-/
private lemma berezinTransform_blaschkeCompositionOp_mul_self
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 / ‖α‖) (1 / ‖α‖)) :
    TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) ((r : ℂ) * α) =
      ((1 - r * ‖α‖ ^ 2 : ℝ) : ℂ) := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hr_abs : |r| * ‖α‖ < 1 := by
    rw [← lt_div_iff₀ hα_pos, abs_lt, ← neg_div]
    exact hr
  have hz : (r : ℂ) * α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hr_abs
  have hprod : starRingEnd ℂ α * ((r : ℂ) * α) = ((r * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    calc starRingEnd ℂ α * ((r : ℂ) * α)
        = (r : ℂ) * (starRingEnd ℂ α * α) := by ring
      _ = (r : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', Complex.ofReal_pow]
      _ = ((r * ‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hprod' : α * starRingEnd ℂ ((r : ℂ) * α) = ((r * ‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]
    calc α * ((r : ℂ) * starRingEnd ℂ α)
        = (r : ℂ) * (α * starRingEnd ℂ α) := by ring
      _ = (r : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      _ = ((r * ‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have him0 : (starRingEnd ℂ α * ((r : ℂ) * α)).im = 0 := by rw [hprod, Complex.ofReal_im]
  have him0' : (α * starRingEnd ℂ ((r : ℂ) * α)).im = 0 := by rw [hprod', Complex.ofReal_im]
  have hre_val : (starRingEnd ℂ α * ((r : ℂ) * α)).re = r * ‖α‖ ^ 2 := by
    rw [hprod, Complex.ofReal_re]
  have hz_norm : 1 - ‖(r : ℂ) * α‖ ^ 2 > 0 := by
    have hlt : ‖(r : ℂ) * α‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg ((r : ℂ) * α)]
  have hc_val : blaschkeBerezinConst α ((r : ℂ) * α) = 1 / (1 - ‖(r : ℂ) * α‖ ^ 2) := by
    rw [blaschkeBerezinConst_def, norm_sq_blaschkeBerezin_denom, him0']
    field_simp [hz_norm.ne']
    ring
  apply Complex.ext
  · rw [re_berezinTransform_blaschkeCompositionOp hα hz, hc_val, hre_val, him0,
      Complex.ofReal_re]
    field_simp [hz_norm.ne']
    ring
  · rw [im_berezinTransform_blaschkeCompositionOp hα hz, him0, Complex.ofReal_im]
    ring

/-- For `α ∈ Metric.ball (0 : ℂ) 1` with `α ≠ 0`, the image of the open diameter
`{r * α | r ∈ (-1 / ‖α‖, 1 / ‖α‖)}` under `berezinTransform (blaschkeCompositionOp hα)` is the
open real interval `(1 - ‖α‖, 1 + ‖α‖)` embedded in `ℂ`. -/
theorem radial_image_berezinTransform_blaschkeCompositionOp
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0) :
    {TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) ((r : ℂ) * α) |
      r ∈ Set.Ioo (-1 / ‖α‖) (1 / ‖α‖)} =
      Complex.ofReal '' Set.Ioo (1 - ‖α‖) (1 + ‖α‖) := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [berezinTransform_blaschkeCompositionOp_mul_self hα hα0 hr]
    refine ⟨1 - r * ‖α‖ ^ 2, ⟨?_, ?_⟩, rfl⟩
    · have hlt : r * ‖α‖ < 1 := by nlinarith [hr.2, div_mul_cancel₀ (1 : ℝ) hα_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right hlt hα_pos]
    · have hgt : -1 < r * ‖α‖ := by nlinarith [hr.1, div_mul_cancel₀ (-1 : ℝ) hα_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right hgt hα_pos]
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    set r : ℝ := (1 - y) / ‖α‖ ^ 2
    have hr : r ∈ Set.Ioo (-1 / ‖α‖) (1 / ‖α‖) := by
      dsimp only [r]
      refine ⟨?_, ?_⟩
      · rw [div_lt_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]
        nlinarith
      · rw [div_lt_div_iff₀ (sq_pos_of_pos hα_pos) hα_pos]
        nlinarith
    refine ⟨r, hr, ?_⟩
    rw [berezinTransform_blaschkeCompositionOp_mul_self hα hα0 hr]
    congr 1
    simp only [r]
    field_simp [hα_pos.ne']
    ring

/-- For `α ∈ Metric.ball (0 : ℂ) 1`, the Berezin range of the Blaschke composition operator
`blaschkeCompositionOp hα` on `H²` is convex if and only if `α = 0`. -/
theorem convex_berezinRange_blaschkeCompositionOp_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Convex ℝ (TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα)) ↔ α = 0 := by
  constructor
  · intro hconv
    by_contra hα0
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
    have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
    -- Step 1: Every real point of the Berezin range exceeds `1 - ‖α‖`.
    have hreal_gt : ∀ {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1),
        (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) w).im = 0 →
        1 - ‖α‖ < (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) w).re := by
      intro w hw him0
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hc_pos : 0 < blaschkeBerezinConst α w := blaschkeBerezinConst_pos hw α
      have hfac_pos : 0 < 1 + ‖w‖ ^ 2 - 2 * (starRingEnd ℂ α * w).re := by
        have hre_le : (starRingEnd ℂ α * w).re ≤ ‖α‖ * ‖w‖ := by
          calc (starRingEnd ℂ α * w).re
              ≤ ‖starRingEnd ℂ α * w‖ := Complex.re_le_norm _
            _ = ‖α‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
        have hsq : 0 < (1 - ‖w‖) ^ 2 + 2 * ‖w‖ * (1 - ‖α‖) := by
          have h1w : 0 < (1 - ‖w‖) ^ 2 := sq_pos_of_pos (by linarith)
          have h2w : 0 ≤ 2 * ‖w‖ * (1 - ‖α‖) :=
            mul_nonneg (mul_nonneg zero_le_two (norm_nonneg w)) (by linarith)
          linarith
        nlinarith
      rw [im_berezinTransform_blaschkeCompositionOp hα hw] at him0
      have hprod_im0 : (starRingEnd ℂ α * w).im = 0 := by
        have h1 : blaschkeBerezinConst α w * (starRingEnd ℂ α * w).im = 0 :=
          (mul_eq_zero.mp him0).resolve_right hfac_pos.ne'
        exact (mul_eq_zero.mp h1).resolve_left hc_pos.ne'
      set r : ℝ := (starRingEnd ℂ α * w).re / ‖α‖ ^ 2
      have hw_eq : w = (r : ℂ) * α := by
        set u : ℝ := (starRingEnd ℂ α * w).re
        have hprod_real : starRingEnd ℂ α * w = (u : ℂ) :=
          Complex.ext (by simp [u]) (by simp [hprod_im0])
        have hmul : (((‖α‖ ^ 2 : ℝ) : ℂ)) * w = (u : ℂ) * α := by
          calc (((‖α‖ ^ 2 : ℝ) : ℂ)) * w
              = (α * starRingEnd ℂ α) * w := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            _ = α * (starRingEnd ℂ α * w) := by ring
            _ = (u : ℂ) * α := by rw [hprod_real]; ring
        have hα_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
        have hα2_ne : ((‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hα_pos).ne'
        rw [← mul_right_inj' hα2_ne, hmul]
        simp only [r, u, Complex.ofReal_div, Complex.ofReal_pow]
        field_simp [hα_ne]
      have hr_mem : r ∈ Set.Ioo (-1 / ‖α‖) (1 / ‖α‖) := by
        have hr_norm : |r| * ‖α‖ < 1 := by
          have h := hw_lt
          rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
          exact h
        rw [← lt_div_iff₀ hα_pos, abs_lt, ← neg_div] at hr_norm
        exact hr_norm
      have hmem_rad :
          TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) w ∈
            Complex.ofReal '' Set.Ioo (1 - ‖α‖) (1 + ‖α‖) := by
        rw [← radial_image_berezinTransform_blaschkeCompositionOp hα hα0]
        exact ⟨r, hr_mem, by rw [← hw_eq]⟩
      obtain ⟨y, ⟨hy1, -⟩, hy_eq⟩ := hmem_rad
      have hre_y : (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) w).re = y := by
        rw [← hy_eq, Complex.ofReal_re]
      linarith
    -- Step 2: Along the perpendicular ray `z_ρ = ρ * I * (α / ‖α‖)`, the real part tends to `0`.
    let g : ℝ → ℝ := fun ρ ↦
      (1 - ρ ^ 2) * ((1 - ρ ^ 2) + 2 * ρ ^ 2 * ‖α‖ ^ 2) /
        ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * ‖α‖ ^ 2)
    have hg_cont : ContinuousAt g 1 := by
      dsimp only [g]
      have hden_ne : (1 - (1 : ℝ) ^ 2) ^ 2 + 4 * (1 : ℝ) ^ 2 * ‖α‖ ^ 2 ≠ 0 := by positivity
      fun_prop (disch := exact hden_ne)
    have hg1 : g 1 = 0 := by simp [g]
    obtain ⟨δ, hδ_pos, hδg⟩ :=
      Metric.continuousAt_iff.mp hg_cont (1 - ‖α‖) (by linarith)
    set ρ : ℝ := max (1 / 2) (1 - δ / 2)
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hρ1 : ρ < 1 := max_lt (by norm_num) (by linarith)
    have hρ_dist : dist ρ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have hge : 1 - δ / 2 ≤ ρ := le_max_right _ _
      linarith
    have hρ_lt : g ρ < 1 - ‖α‖ := by
      have hd := hδg hρ_dist
      rw [hg1, Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    set z : ℂ := (ρ : ℂ) * Complex.I * (α / (‖α‖ : ℂ))
    have hz_norm : ‖z‖ = ρ := by
      simp only [z, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hα_pos.le, mul_one,
        div_self hα_pos.ne']
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz_norm]
      exact hρ1
    have hconj_z : starRingEnd ℂ α * z = ((ρ * ‖α‖ : ℝ) : ℂ) * Complex.I := by
      have hα_ne : (‖α‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have hconj_α : starRingEnd ℂ α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      calc starRingEnd ℂ α * ((ρ : ℂ) * Complex.I * (α / (‖α‖ : ℂ)))
          = (ρ : ℂ) * Complex.I * ((starRingEnd ℂ α * α) / (‖α‖ : ℂ)) := by ring
        _ = (ρ : ℂ) * Complex.I * (((‖α‖ ^ 2 : ℝ) : ℂ) / (‖α‖ : ℂ)) := by rw [hconj_α]
        _ = ((ρ * ‖α‖ : ℝ) : ℂ) * Complex.I := by
          push_cast
          field_simp [hα_ne]
    have hconj_z' : α * starRingEnd ℂ z = -(((ρ * ‖α‖ : ℝ) : ℂ) * Complex.I) := by
      have h := congrArg (starRingEnd ℂ) hconj_z
      simpa only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
        Complex.conj_I, mul_neg] using h
    have hre_z : (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) z).re = g ρ := by
      rw [re_berezinTransform_blaschkeCompositionOp hα hz, blaschkeBerezinConst_def,
        norm_sq_blaschkeBerezin_denom, hz_norm]
      have h1 : (starRingEnd ℂ α * z).re = 0 := by rw [hconj_z]; simp
      have h2 : (starRingEnd ℂ α * z).im = ρ * ‖α‖ := by rw [hconj_z]; simp
      have h3 : (α * starRingEnd ℂ z).im = -(ρ * ‖α‖) := by rw [hconj_z']; simp
      rw [h1, h2, h3]
      dsimp only [g]
      have hden_pos : 0 < (1 - ρ ^ 2) ^ 2 + (2 * -(ρ * ‖α‖)) ^ 2 := by
        have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
        positivity
      have hden_eq : (1 - ρ ^ 2) ^ 2 + (2 * -(ρ * ‖α‖)) ^ 2 =
          (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * ‖α‖ ^ 2 := by ring
      rw [hden_eq]
      ring
    -- Step 3: Convexity puts `(berezinTransform ... z).re` into the Berezin range, contradiction!
    have hmem_re := ofReal_re_berezinTransform_mem_berezinRange_blaschke hα hconv hz
    obtain ⟨w, hw, hw_eq⟩ := TauCeti.HardySpace.mem_berezinRange_iff.mp hmem_re
    have hw_im : (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) w).im = 0 := by
      rw [hw_eq, Complex.ofReal_im]
    have hw_re : (TauCeti.HardySpace.berezinTransform (blaschkeCompositionOp hα) w).re = g ρ := by
      rw [hw_eq, Complex.ofReal_re, hre_z]
    linarith [hreal_gt hw hw_im]
  · rintro rfl
    rw [berezinRange_blaschkeCompositionOp_zero hα]
    exact convex_singleton (1 : ℂ)

/-- Concrete non-convexity benchmark witness: for `α = -1 / 2 ∈ Metric.ball (0 : ℂ) 1`, the
Berezin range of `blaschkeCompositionOp` on `H²` is not convex. -/
theorem not_convex_berezinRange_blaschkeCompositionOp_neg_half :
    ∃ hα : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1,
      ¬ Convex ℝ (TauCeti.HardySpace.berezinRange (blaschkeCompositionOp hα)) := by
  have hα : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  refine ⟨hα, ?_⟩
  rw [convex_berezinRange_blaschkeCompositionOp_iff hα]
  norm_num

end Blaschke

end Papers.arxiv_2109_12095

end
