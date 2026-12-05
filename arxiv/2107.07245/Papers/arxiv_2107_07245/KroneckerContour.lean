module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, "A simple evaluation of a
   theta value and the Kronecker limit formula", arXiv:2107.07245,
   https://arxiv.org/abs/2107.07245. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07245.KroneckerAux

import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Contour-Integral Representation of the Epstein Zeta Function

Auxiliary even kernel `g_s(z) = Q(z, 1) ^ (-s) + Q(z, -1) ^ (-s)`, horizontal strip estimates,
and the cotangent contour representation of `ζ(s, Q) - 2 a ^ (-s) ζ(2s) + 2 ζ(2s - 1) f(s)` along
`Im z = ε` from Section 3 (lines 275–296) of Fernando Chamizo, *A simple evaluation of a theta
value and the Kronecker limit formula* (`arXiv:2107.07245`, July 2021), formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07245.kroneckerG`: the auxiliary even kernel
  `g_s(z) = Q(z, 1) ^ (-s) + Q(z, -1) ^ (-s)`.
* `Papers.arxiv_2107_07245.differentiableOn_kroneckerG`: holomorphy of `kroneckerG Q s` on the
  horizontal strip `|Im z| < Im z_Q`.
* `Papers.arxiv_2107_07245.exists_norm_kroneckerG_le`: uniform polynomial decay of
  `kroneckerG Q s z` on closed sub-strips `|Im z| ≤ δ < Im z_Q` for `1 ≤ s`.
* `Papers.arxiv_2107_07245.kronecker_cotangent_sum`: horizontal-line cotangent representation of
  `ζ(s, Q) - 2 a ^ (-s) ζ(2s) + 2 ζ(2s - 1) f(s)` along `Im z = ε`.

## Source correspondence

* `main.tex` (`arXiv:2107.07245`), Section 3, lines 275–296:
  `kroneckerG`, `kronecker_cotangent_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2107_07245

open Complex Real MeasureTheory Filter Topology Set
open scoped BigOperators UpperHalfPlane Interval ComplexConjugate

/-! ### Auxiliary kernel `kroneckerG` and horizontal strip estimates -/

/-- Auxiliary even complex power kernel $g_s(z) = Q(z, 1)^{-s} + Q(z, -1)^{-s} =
(a z^2 + b z + c)^{-s} + (a z^2 - b z + c)^{-s}$. -/
noncomputable def kroneckerG (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  ((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)) ^ (-(s : ℂ)) +
    ((Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ)) ^ (-(s : ℂ))

/-- Definitional unfolding of `kroneckerG`. -/
theorem kroneckerG_def (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ) (z : ℂ) :
    kroneckerG Q s z =
      ((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)) ^ (-(s : ℂ)) +
        ((Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ)) ^ (-(s : ℂ)) := rfl

private lemma kroneckerG_neg (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ) (z : ℂ) :
    kroneckerG Q s (-z) = kroneckerG Q s z := by
  simp only [kroneckerG_def, neg_sq, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring_nf

private lemma norm_quad_pos_lower_bound {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {δ : ℝ} (hδ : δ < ((formRoot Q ha hD : ℂ)).im) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ z : ℂ, |z.im| ≤ δ →
      c₁ * (1 + z.re ^ 2) ≤ ‖(Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)‖ := by
  set zQ : ℂ := (formRoot Q ha hD : ℂ)
  set η : ℝ := zQ.im - δ
  have hη : 0 < η := sub_pos.mpr hδ
  set m : ℝ := min (η ^ 2) 1
  have hm : 0 < m := lt_min (sq_pos_of_pos hη) zero_lt_one
  set c₁ : ℝ := Q.a * m / (4 * (1 + zQ.re ^ 2))
  refine ⟨c₁, by positivity, fun z hz ↦ ?_⟩
  have hfac := form_eval_complex_eq_factor Q ha hD z
  have him1 : η ≤ ‖z - zQ‖ := by
    have habs : η ≤ |(z - zQ).im| := by
      rw [sub_im, abs_of_nonpos (by linarith [abs_le.mp hz])]; linarith [abs_le.mp hz]
    exact habs.trans (abs_im_le_norm _)
  have him2 : η ≤ ‖z - conj zQ‖ := by
    have habs : η ≤ |(z - conj zQ).im| := by
      rw [sub_im, conj_im, abs_of_nonneg (by linarith [abs_le.mp hz, (formRoot Q ha hD).2])]
      linarith [abs_le.mp hz, (formRoot Q ha hD).2]
    exact habs.trans (abs_im_le_norm _)
  have hre1 : |z.re - zQ.re| ≤ ‖z - zQ‖ := by simpa [sub_re] using abs_re_le_norm (z - zQ)
  have hre2 : |z.re - zQ.re| ≤ ‖z - conj zQ‖ := by
    simpa [sub_re, conj_re] using abs_re_le_norm (z - conj zQ)
  have hprod1 : η ^ 2 ≤ ‖z - zQ‖ * ‖z - conj zQ‖ := by
    nlinarith [norm_nonneg (z - zQ), norm_nonneg (z - conj zQ)]
  have hprod2 : (z.re - zQ.re) ^ 2 ≤ ‖z - zQ‖ * ‖z - conj zQ‖ := by
    rw [(show (z.re - zQ.re) ^ 2 = |z.re - zQ.re| * |z.re - zQ.re| by rw [← sq, sq_abs])]
    exact mul_le_mul hre1 hre2 (abs_nonneg _) (norm_nonneg _)
  have hquad_re : m * (1 + (z.re - zQ.re) ^ 2) ≤ 2 * (‖z - zQ‖ * ‖z - conj zQ‖) := by
    have h1 : m * 1 ≤ ‖z - zQ‖ * ‖z - conj zQ‖ := by
      rw [mul_one]; exact (min_le_left (η ^ 2) 1).trans hprod1
    have h2 : m * (z.re - zQ.re) ^ 2 ≤ ‖z - zQ‖ * ‖z - conj zQ‖ :=
      (mul_le_mul_of_nonneg_right (min_le_right (η ^ 2) 1) (sq_nonneg _)).trans
        (by simpa using hprod2)
    linarith
  have hzre : 1 + z.re ^ 2 ≤ 2 * (1 + zQ.re ^ 2) * (1 + (z.re - zQ.re) ^ 2) := by
    nlinarith [sq_nonneg (z.re - 2 * zQ.re), sq_nonneg zQ.re, sq_nonneg (z.re - zQ.re)]
  rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hden : 0 < 4 * (1 + zQ.re ^ 2) := by positivity
  dsimp [c₁]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  calc
    Q.a * m * (1 + z.re ^ 2)
        ≤ Q.a * m * (2 * (1 + zQ.re ^ 2) * (1 + (z.re - zQ.re) ^ 2)) := by gcongr
    _ = 2 * (1 + zQ.re ^ 2) * Q.a * (m * (1 + (z.re - zQ.re) ^ 2)) := by ring
    _ ≤ 2 * (1 + zQ.re ^ 2) * Q.a * (2 * (‖z - zQ‖ * ‖z - conj zQ‖)) := by gcongr
    _ = Q.a * ‖z - zQ‖ * ‖z - conj zQ‖ * (4 * (1 + zQ.re ^ 2)) := by ring

private lemma norm_quad_neg_lower_bound {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {δ : ℝ} (hδ : δ < ((formRoot Q ha hD : ℂ)).im) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ z : ℂ, |z.im| ≤ δ →
      c₁ * (1 + z.re ^ 2) ≤ ‖(Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ)‖ := by
  obtain ⟨c₁, hc₁, h⟩ := norm_quad_pos_lower_bound ha hD hδ
  refine ⟨c₁, hc₁, fun z hz ↦ ?_⟩
  have h1 := h (-z) (by simpa using hz)
  have heq : (Q.a : ℂ) * (-z) ^ 2 + (Q.b : ℂ) * (-z) + (Q.c : ℂ) =
      (Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ) := by ring
  rw [heq] at h1; simpa using h1

/-- On the horizontal strip `|Im z| < Im z_Q`, `a z^2 + b z + c` avoids `(-∞, 0]`. -/
theorem quad_pos_mem_slitPlane {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {z : ℂ} (hz : |z.im| < ((formRoot Q ha hD : ℂ)).im) :
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)).im = 0
  · left
    have him' : z.im * (2 * Q.a * z.re + Q.b) = 0 := by
      have : ((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)).im =
          z.im * (2 * Q.a * z.re + Q.b) := by
        simp [sq, add_im, mul_im, ofReal_re, ofReal_im]; ring
      linarith
    have hre_eq : 4 * Q.a * ((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)).re =
        (2 * Q.a * z.re + Q.b) ^ 2 + (-Q.discrim) - 4 * Q.a ^ 2 * z.im ^ 2 := by
      have hre : ((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)).re =
          Q.a * (z.re ^ 2 - z.im ^ 2) + Q.b * z.re + Q.c := by
        simp [sq, add_re, mul_re, ofReal_re, ofReal_im]
      rw [hre, TauCeti.BinaryQuadraticForm.discrim_def, discrim]; ring
    rcases mul_eq_zero.mp him' with hy0 | hx0
    · have hpos :
          0 < (2 * Q.a * z.re + Q.b) ^ 2 + (-Q.discrim) - 4 * Q.a ^ 2 * z.im ^ 2 := by
        rw [hy0]; nlinarith [sq_nonneg (2 * Q.a * z.re + Q.b)]
      nlinarith
    · have hy_lt : z.im ^ 2 < (√(-Q.discrim) / (2 * Q.a)) ^ 2 := by
        have habs : |z.im| < √(-Q.discrim) / (2 * Q.a) := by rw [← formRoot_im Q ha hD]; exact hz
        have hpos_r : 0 < √(-Q.discrim) / (2 * Q.a) :=
          div_pos (Real.sqrt_pos.mpr hD) (by positivity)
        have hsq : |z.im| ^ 2 < (√(-Q.discrim) / (2 * Q.a)) ^ 2 :=
          sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hpos_r])
        simpa [sq_abs] using hsq
      have hsqD : (√(-Q.discrim)) ^ 2 = -Q.discrim := Real.sq_sqrt hD.le
      have hpos :
          0 < (2 * Q.a * z.re + Q.b) ^ 2 + (-Q.discrim) - 4 * Q.a ^ 2 * z.im ^ 2 := by
        rw [hx0, zero_pow two_ne_zero, zero_add]
        have ha0 : Q.a ≠ 0 := ha.ne'
        rw [div_pow, hsqD] at hy_lt
        have hmul : 4 * Q.a ^ 2 * z.im ^ 2 < -Q.discrim := by
          have : 0 < 4 * Q.a ^ 2 := by positivity
          have hlt := (mul_lt_mul_iff_of_pos_left this).mpr hy_lt
          have hcancel : 4 * Q.a ^ 2 * (-Q.discrim / (2 * Q.a) ^ 2) = -Q.discrim := by
            field_simp [ha0]; ring
          linarith
        linarith
      nlinarith
  · exact Or.inr him

/-- On the horizontal strip `|Im z| < Im z_Q`, `a z^2 - b z + c` avoids `(-∞, 0]`. -/
theorem quad_neg_mem_slitPlane {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {z : ℂ} (hz : |z.im| < ((formRoot Q ha hD : ℂ)).im) :
    (Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ) ∈ Complex.slitPlane := by
  have h := quad_pos_mem_slitPlane ha hD (z := -z) (by simpa using hz)
  have heq : (Q.a : ℂ) * (-z) ^ 2 + (Q.b : ℂ) * (-z) + (Q.c : ℂ) =
      (Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ) := by ring
  rwa [heq] at h

/-- Holomorphy of `kroneckerG Q s` on the horizontal strip `|Im z| < Im z_Q`. -/
theorem differentiableOn_kroneckerG {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) (s : ℝ) :
    DifferentiableOn ℂ (kroneckerG Q s) {z : ℂ | |z.im| < ((formRoot Q ha hD : ℂ)).im} := by
  intro z hz
  have hd1 :
      DifferentiableAt ℂ (fun w : ℂ ↦ (Q.a : ℂ) * w ^ 2 + (Q.b : ℂ) * w + (Q.c : ℂ)) z := by
    fun_prop
  have hd2 :
      DifferentiableAt ℂ (fun w : ℂ ↦ (Q.a : ℂ) * w ^ 2 - (Q.b : ℂ) * w + (Q.c : ℂ)) z := by
    fun_prop
  have h1 := hd1.cpow_const (c := -(s : ℂ)) (quad_pos_mem_slitPlane ha hD hz)
  have h2 := hd2.cpow_const (c := -(s : ℂ)) (quad_neg_mem_slitPlane ha hD hz)
  exact (h1.add h2).differentiableWithinAt

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (r : ℝ) :
    ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, mul_re, Complex.log_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

/-- Uniform polynomial decay `‖kroneckerG Q s z‖ ≤ K ^ s * (1 + Re(z)^2) ^ (-s)` for `1 ≤ s`
and `|Im z| ≤ δ < Im z_Q`. -/
theorem exists_norm_kroneckerG_le {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {δ : ℝ} (hδ : δ < ((formRoot Q ha hD : ℂ)).im) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ {s : ℝ}, 1 ≤ s → ∀ {z : ℂ}, |z.im| ≤ δ →
      ‖kroneckerG Q s z‖ ≤ K ^ s * (1 + z.re ^ 2) ^ (-s) := by
  obtain ⟨c₁, hc₁, h1⟩ := norm_quad_pos_lower_bound ha hD hδ
  obtain ⟨c₂, hc₂, h2⟩ := norm_quad_neg_lower_bound ha hD hδ
  set c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  set B : ℝ := max c⁻¹ 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBc : c⁻¹ ≤ B := le_max_left _ _
  refine ⟨2 * B, by linarith, fun {s} hs {z} hz ↦ ?_⟩
  have hbase : (1 : ℝ) ≤ 1 + z.re ^ 2 := by linarith [sq_nonneg z.re]
  have hpos_rhs : 0 < c * (1 + z.re ^ 2) := mul_pos hc (by positivity)
  have hbound_term (w : ℂ) (hw : c * (1 + z.re ^ 2) ≤ ‖w‖) :
      ‖w ^ (-(s : ℂ))‖ ≤ B ^ s * (1 + z.re ^ 2) ^ (-s) := by
    have hw0 : w ≠ 0 := norm_pos_iff.mp (hpos_rhs.trans_le hw)
    rw [← Complex.ofReal_neg, norm_cpow_ofReal_of_ne_zero hw0 (-s)]
    calc
      ‖w‖ ^ (-s) ≤ (c * (1 + z.re ^ 2)) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos_rhs hw (by linarith)
      _ = c ^ (-s) * (1 + z.re ^ 2) ^ (-s) := Real.mul_rpow hc.le (by positivity)
      _ = (c⁻¹) ^ s * (1 + z.re ^ 2) ^ (-s) := by rw [Real.rpow_neg hc.le, Real.inv_rpow hc.le]
      _ ≤ B ^ s * (1 + z.re ^ 2) ^ (-s) := by gcongr
  have hb1 := hbound_term _
    ((mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity)).trans (h1 z hz))
  have hb2 := hbound_term _
    ((mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by positivity)).trans (h2 z hz))
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs
  calc
    ‖kroneckerG Q s z‖
        ≤ ‖((Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)) ^ (-(s : ℂ))‖ +
            ‖((Q.a : ℂ) * z ^ 2 - (Q.b : ℂ) * z + (Q.c : ℂ)) ^ (-(s : ℂ))‖ := norm_add_le _ _
    _ ≤ 2 * (B ^ s * (1 + z.re ^ 2) ^ (-s)) := by linarith
    _ ≤ (2 : ℝ) ^ s * (B ^ s * (1 + z.re ^ 2) ^ (-s)) := by gcongr
    _ = (2 * B) ^ s * (1 + z.re ^ 2) ^ (-s) := by
      rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc]

/-- Integrability of `x ↦ kroneckerG Q s (x + i y)` along horizontal lines inside the strip. -/
theorem integrable_kroneckerG_add_im {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) {y : ℝ}
    (hy : |y| < ((formRoot Q ha hD : ℂ)).im) :
    Integrable (fun x : ℝ ↦ kroneckerG Q s ((x : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨K, _, hK⟩ := exists_norm_kroneckerG_le ha hD hy
  have hint : Integrable (fun x : ℝ ↦ K ^ s * (1 + x ^ 2) ^ (-s)) :=
    (integrable_one_add_sq_neg_rpow (by linarith)).const_mul _
  have hcont : Continuous (fun x : ℝ ↦ kroneckerG Q s ((x : ℂ) + (y : ℂ) * I)) := by
    refine (differentiableOn_kroneckerG ha hD s).continuousOn.comp_continuous (by fun_prop)
      fun x ↦ ?_
    simpa using hy
  refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have h := hK hs.le (z := (x : ℂ) + (y : ℂ) * I) (by simp)
  simpa [add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, ofReal_im, I_im, mul_one,
    zero_add] using h

private lemma integral_kroneckerG_ofReal {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) :
    (∫ x : ℝ, kroneckerG Q s (x : ℂ)) = ((-2 * kroneckerF Q s : ℝ) : ℂ) := by
  have hpos (x : ℝ) : 0 < Q.eval x 1 := form_eval_pos_of_ne_zero ha hD (by simp)
  have heq : (fun x : ℝ ↦ kroneckerG Q s (x : ℂ)) =
      fun x : ℝ ↦ (((Q.eval x 1) ^ (-s) + (Q.eval (-x) 1) ^ (-s) : ℝ) : ℂ) := by
    ext x
    have h1 : (Q.a : ℂ) * (x : ℂ) ^ 2 + (Q.b : ℂ) * (x : ℂ) + (Q.c : ℂ) =
        ((Q.eval x 1 : ℝ) : ℂ) := by rw [TauCeti.BinaryQuadraticForm.eval_def]; push_cast; ring
    have h2 : (Q.a : ℂ) * (x : ℂ) ^ 2 - (Q.b : ℂ) * (x : ℂ) + (Q.c : ℂ) =
        ((Q.eval (-x) 1 : ℝ) : ℂ) := by rw [TauCeti.BinaryQuadraticForm.eval_def]; push_cast; ring
    rw [kroneckerG_def, h1, h2, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (hpos x).le,
      ← Complex.ofReal_cpow (hpos (-x)).le, Complex.ofReal_add]
  have hintG : Integrable (fun x : ℝ ↦ kroneckerG Q s (x : ℂ)) := by
    simpa using integrable_kroneckerG_add_im ha hD hs (y := 0) (by simpa using (formRoot Q ha hD).2)
  have hint_sum : Integrable (fun x : ℝ ↦ (Q.eval x 1) ^ (-s) + (Q.eval (-x) 1) ^ (-s)) := by
    refine (Complex.reCLM.integrable_comp hintG).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [Function.comp_def]; rw [congrFun heq x, ofReal_re]
  have hint1 : Integrable (fun x : ℝ ↦ (Q.eval x 1) ^ (-s)) := by
    refine hint_sum.mono' (Continuous.aestronglyMeasurable (by
      have hcont_eval : Continuous (fun x : ℝ ↦ Q.eval x 1) := by
        simp only [TauCeti.BinaryQuadraticForm.eval_def]; fun_prop
      exact hcont_eval.rpow_const fun x ↦ Or.inl (hpos x).ne')) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos x) _)]
    linarith [Real.rpow_pos_of_pos (hpos (-x)) (-s)]
  have hint2 : Integrable (fun x : ℝ ↦ (Q.eval (-x) 1) ^ (-s)) := hint1.comp_neg
  have hneg_eq : (∫ a : ℝ, Q.eval (-a) 1 ^ (-s)) = ∫ a : ℝ, Q.eval a 1 ^ (-s) :=
    MeasureTheory.integral_neg_eq_self (fun a ↦ Q.eval a 1 ^ (-s)) volume
  rw [heq]; simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.integral_comp_comm hint_sum, Complex.ofRealCLM_apply,
    integral_add hint1 hint2, hneg_eq, kroneckerF_def]
  simp; ring

private lemma convex_im_lt (r : ℝ) : Convex ℝ {z : ℂ | |z.im| < r} := by
  intro z₁ hz₁ z₂ hz₂ a b ha0 hb0 hab
  simp only [mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hz₁ hz₂ ⊢
  have habs : |a * z₁.im + b * z₂.im| ≤ a * |z₁.im| + b * |z₂.im| := by
    calc
      |a * z₁.im + b * z₂.im| ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
      _ = a * |z₁.im| + b * |z₂.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hz₂
  · have h1 : a * |z₁.im| < a * r := mul_lt_mul_of_pos_left hz₁ ha_pos
    have h2 : b * |z₂.im| ≤ b * r := mul_le_mul_of_nonneg_left hz₂.le hb0
    calc
      |a * z₁.im + b * z₂.im| ≤ a * |z₁.im| + b * |z₂.im| := habs
      _ < a * r + b * r := by linarith
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]

private lemma integral_kroneckerG_add_im_eq {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    (∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)) = ((-2 * kroneckerF Q s : ℝ) : ℂ) := by
  set y₀ : ℝ := ((formRoot Q ha hD : ℂ)).im
  have hy₀ : 0 < y₀ := (formRoot Q ha hD).2
  set Ω : Set ℂ := {z : ℂ | |z.im| < y₀}
  have hΩ_open : IsOpen Ω := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hΩ_star : StarConvex ℝ (0 : ℂ) Ω := (convex_im_lt y₀).starConvex (by simp [hy₀])
  obtain ⟨K, _, hK⟩ := exists_norm_kroneckerG_le ha hD hε
  have hrect (R : ℝ) :
      (∫ x in (-R)..R, kroneckerG Q s (x : ℂ)) -
        (∫ x in (-R)..R, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..ε, kroneckerG Q s ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..ε, kroneckerG Q s ((-R : ℂ) + (y : ℂ) * I)) = 0 := by
    let z₀ : ℂ := (-R : ℝ)
    let w₀ : ℂ := (R : ℝ) + (ε : ℂ) * I
    have hz₀_re : z₀.re = -R := by simp [z₀]
    have hz₀_im : z₀.im = 0 := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hw₀_im : w₀.im = ε := by simp [w₀]
    have hsubΩ : Rectangle z₀ w₀ ⊆ Ω := by
      intro p hp
      simp only [Rectangle, mem_reProdIm, hz₀_im, hw₀_im, uIcc_of_le hε0.le, mem_Icc] at hp
      simp only [Ω, mem_ofPred_eq, abs_of_nonneg hp.2.1]
      exact hp.2.2.trans_lt hε
    have hcauchy := TauCeti.Contour.cauchyTheorem_starConvex hΩ_star hΩ_open
      (differentiableOn_kroneckerG ha hD s) (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hsubΩ (Complex.rectBoundary_mem_rectangle t))
      ((Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm)
    have hsplit := Complex.integral_rectBoundary
      ((differentiableOn_kroneckerG ha hD s).continuousOn.mono
        (frontier_subset_closure.trans (by
          rw [(Complex.isClosed_rectangle z₀ w₀).closure_eq]; exact hsubΩ)))
    rw [hcauchy, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hsplit
    simpa [smul_eq_mul] using hsplit.symm
  have hbot : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, kroneckerG Q s (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, kroneckerG Q s (x : ℂ))) := by
    have hint0 : Integrable (fun x : ℝ ↦ kroneckerG Q s (x : ℂ)) := by
      simpa using integrable_kroneckerG_add_im ha hD hs (y := 0)
        (by simpa using (formRoot Q ha hD).2)
    exact intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have htop : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)) atTop
      (𝓝 (∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I))) :=
    intervalIntegral_tendsto_integral
      (integrable_kroneckerG_add_im ha hD hs (by rwa [abs_of_pos hε0]))
      tendsto_neg_atTop_atBot tendsto_id
  have hvert_bound (σ : ℝ) (hσ : |σ| = 1) (R : ℝ) :
      ‖I * ∫ y in (0 : ℝ)..ε, kroneckerG Q s ((σ * R : ℝ) + (y : ℂ) * I)‖ ≤
        K ^ s * ε * (1 + R ^ 2) ^ (-s) := by
    rw [norm_mul, norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := K ^ s * (1 + R ^ 2) ^ (-s))
      (a := 0) (b := ε) fun y hy ↦ by
        rw [uIoc_of_le hε0.le] at hy
        have him : |((σ * R : ℝ) + (y : ℂ) * I).im| ≤ ε := by
          simp [abs_of_nonneg hy.1.le, hy.2]
        have hre : (σ * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
        have h := hK hs.le him; simpa [hre] using h
    rw [abs_of_nonneg (sub_nonneg.mpr hε0.le), sub_zero] at hle
    calc
      ‖∫ y in (0 : ℝ)..ε, kroneckerG Q s ((σ * R : ℝ) + (y : ℂ) * I)‖
          ≤ K ^ s * (1 + R ^ 2) ^ (-s) * ε := by simpa [Complex.ofReal_mul] using hle
      _ = K ^ s * ε * (1 + R ^ 2) ^ (-s) := by ring
  have hvert_tendsto (σ : ℝ) (hσ : |σ| = 1) :
      Tendsto (fun R : ℝ ↦ I * ∫ y in (0 : ℝ)..ε, kroneckerG Q s ((σ * R : ℝ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbase : Tendsto (fun R : ℝ ↦ 1 + R ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)
    have hrpow : Tendsto (fun R : ℝ ↦ K ^ s * ε * (1 + R ^ 2) ^ (-s)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < s)).comp hbase).const_mul (K ^ s * ε)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow
      (fun _ ↦ norm_nonneg _) (fun R ↦ hvert_bound σ hσ R)
  have hright := hvert_tendsto 1 (by simp)
  have hleft := hvert_tendsto (-1) (by simp)
  simp only [one_mul, neg_mul, Complex.ofReal_neg] at hright hleft
  have hcomb := ((hbot.sub htop).add hright).sub hleft
  simp only [add_zero, sub_zero] at hcomb
  have hcomb0 : Tendsto
      (fun R : ℝ ↦ (∫ x in (-R)..R, kroneckerG Q s (x : ℂ)) -
        (∫ x in (-R)..R, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..ε, kroneckerG Q s ((R : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..ε, kroneckerG Q s ((-R : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 0) := tendsto_const_nhds.congr fun R ↦ (hrect R).symm
  rw [← sub_eq_zero.mp (tendsto_nhds_unique hcomb hcomb0), integral_kroneckerG_ofReal ha hD hs]

/-! ### Cotangent kernel, poles, residues, and horizontal contour representation -/

private noncomputable def cotKernel (n : ℕ) (z : ℂ) : ℂ :=
  I * Complex.cot (Real.pi * (n + 1 : ℂ) * z)

private lemma cotKernel_neg (n : ℕ) (z : ℂ) : cotKernel n (-z) = -cotKernel n z := by
  simp [cotKernel, mul_neg, Complex.cot_neg]

private lemma sin_pi_nat_succ_mul_eq_zero_iff (n : ℕ) (z : ℂ) :
    Complex.sin (Real.pi * (n + 1 : ℂ) * z) = 0 ↔ ∃ m : ℤ, z = (m : ℂ) / (n + 1 : ℂ) := by
  rw [Complex.sin_eq_zero_iff]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [eq_div_iff hn]
    apply mul_left_cancel₀ hpi
    calc
      (Real.pi : ℂ) * (z * (n + 1 : ℂ)) = Real.pi * (n + 1 : ℂ) * z := by ring
      _ = m * Real.pi := hm
      _ = Real.pi * m := by ring
  · rintro ⟨m, rfl⟩
    exact ⟨m, by field_simp [hn]⟩

private lemma differentiableAt_cotKernel {n : ℕ} {z : ℂ}
    (hz : ∀ m : ℤ, z ≠ (m : ℂ) / (n + 1 : ℂ)) : DifferentiableAt ℂ (cotKernel n) z := by
  have hsin : Complex.sin (Real.pi * (n + 1 : ℂ) * z) ≠ 0 := by
    intro h0; rcases (sin_pi_nat_succ_mul_eq_zero_iff n z).mp h0 with ⟨m, hm⟩; exact hz m hm
  have heq : cotKernel n = fun w : ℂ ↦
      I * (Complex.cos (Real.pi * (n + 1 : ℂ) * w) / Complex.sin (Real.pi * (n + 1 : ℂ) * w)) := by
    ext w; exact congrArg (I * ·) (Complex.cot_eq_cos_div_sin _)
  rw [heq]; fun_prop (disch := exact hsin)

private lemma norm_cotKernel_vertical_le (n R : ℕ) (y : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ‖cotKernel n (((σ * ((R : ℝ) + 1 / (2 * (n + 1 : ℝ))) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
  set x : ℝ := σ * ((R : ℝ) + 1 / (2 * (n + 1 : ℝ)))
  set w : ℂ := (n + 1 : ℂ) * ((x : ℂ) + (y : ℂ) * I)
  have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hx_mul : (n + 1 : ℝ) * x = σ * ((n + 1 : ℝ) * R + 1 / 2) := by
    dsimp [x]; field_simp [hn0]
  have hexp_im : Complex.exp (I * ((2 * Real.pi * ((n + 1 : ℝ) * x) : ℝ) : ℂ)) = -1 := by
    have hang : 2 * Real.pi * ((n + 1 : ℝ) * x) =
        ((σ * (2 * ((n + 1 : ℤ) * R) + 1) : ℝ) : ℝ) * Real.pi := by rw [hx_mul]; push_cast; ring
    have hint : ∃ k : ℤ, 2 * Real.pi * ((n + 1 : ℝ) * x) = (2 * k + 1 : ℝ) * Real.pi := by
      rcases hσ with rfl | rfl
      · exact ⟨(n + 1 : ℤ) * R, by rw [hang]; push_cast; ring⟩
      · exact ⟨-((n + 1 : ℤ) * R) - 1, by rw [hang]; push_cast; ring⟩
    rcases hint with ⟨k, hk⟩
    rw [hk, show I * (((2 * k + 1 : ℝ) * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * I) + Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  set r : ℝ := Real.exp (-2 * Real.pi * (n + 1 : ℝ) * y)
  have hr : 0 < r := Real.exp_pos _
  have hexp_w : Complex.exp (2 * Real.pi * I * w) = -((r : ℝ) : ℂ) := by
    have harg : 2 * Real.pi * I * w =
        I * ((2 * Real.pi * ((n + 1 : ℝ) * x) : ℝ) : ℂ) +
          ((-2 * Real.pi * (n + 1 : ℝ) * y : ℝ) : ℂ) := by
      dsimp [w]; push_cast; ring_nf
      linear_combination (2 * (Real.pi : ℂ) * (n + 1 : ℂ) * y) * I_sq
    rw [harg, Complex.exp_add, hexp_im, ← Complex.ofReal_exp]; dsimp [r]; ring
  have h1r : (1 : ℂ) + (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ofReal_ne_zero]; linarith
  have hcot : cotKernel n ((x : ℂ) + (y : ℂ) * I) = ((1 - r : ℝ) : ℂ) / ((1 + r : ℝ) : ℂ) := by
    have hpiw : Real.pi * (n + 1 : ℂ) * ((x : ℂ) + (y : ℂ) * I) = Real.pi * w := by dsimp [w]; ring
    rw [cotKernel, hpiw, Complex.cot_pi_eq_exp_ratio, hexp_w, sub_neg_eq_add]
    push_cast; field_simp [I_ne_zero, h1r]; ring
  rw [hcot, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1 + r), div_le_one (by linarith), abs_le]
  constructor <;> linarith

private lemma cos_int_mul_pi_ne_zero (m : ℤ) : Complex.cos ((m : ℂ) * Real.pi) ≠ 0 := by
  rw [Complex.cos]
  have h1 : Complex.exp ((m : ℂ) * Real.pi * I) = (-1 : ℂ) ^ m := by
    rw [show (m : ℂ) * Real.pi * I = (m : ℂ) * (Real.pi * I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h2 : Complex.exp (-((m : ℂ) * Real.pi) * I) = (-1 : ℂ) ^ m := by
    rw [neg_mul, Complex.exp_neg, h1, ← inv_zpow, inv_neg, inv_one]
  rw [h1, h2, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  exact zpow_ne_zero m (by norm_num)

private lemma residue_kroneckerG_mul_cotKernel {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) (s : ℝ) (n : ℕ) (m : ℤ) :
    TauCeti.Contour.residue (fun z ↦ kroneckerG Q s z * cotKernel n z)
      ((m : ℂ) / (n + 1 : ℂ)) =
      kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)) * I / (Real.pi * (n + 1 : ℂ)) := by
  set z₀ : ℂ := (m : ℂ) / (n + 1 : ℂ)
  have hy₀ : 0 < ((formRoot Q ha hD : ℂ)).im := (formRoot Q ha hD).2
  have hz₀_im : z₀.im = 0 := by
    dsimp [z₀]
    rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, intCast_im,
      zero_div]
  have hG_an : AnalyticAt ℂ (kroneckerG Q s) z₀ := by
    have hopen : IsOpen {z : ℂ | |z.im| < ((formRoot Q ha hD : ℂ)).im} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact (differentiableOn_kroneckerG ha hD s).analyticAt
      (hopen.mem_nhds (by simpa [hz₀_im] using hy₀))
  have hcot_mero : MeromorphicAt (cotKernel n) z₀ := by
    have heq : cotKernel n = fun z : ℂ ↦
        (I * Complex.cos (Real.pi * (n + 1 : ℂ) * z)) /
          Complex.sin (Real.pi * (n + 1 : ℂ) * z) := by
      ext z; simp [cotKernel, Complex.cot_eq_cos_div_sin, mul_div_assoc]
    rw [heq]
    exact ((by fun_prop : AnalyticAt ℂ
      (fun z : ℂ ↦ I * Complex.cos (Real.pi * (n + 1 : ℂ) * z)) z₀).meromorphicAt).div
      ((by fun_prop : AnalyticAt ℂ
        (fun z : ℂ ↦ Complex.sin (Real.pi * (n + 1 : ℂ) * z)) z₀).meromorphicAt)
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hG_an.meromorphicAt.mul hcot_mero) ?_
  have hsin0 : Complex.sin (Real.pi * (n + 1 : ℂ) * z₀) = 0 := by
    rw [sin_pi_nat_succ_mul_eq_zero_iff]; exact ⟨m, rfl⟩
  set c₀ : ℂ := Real.pi * (n + 1 : ℂ) * Complex.cos (Real.pi * (n + 1 : ℂ) * z₀)
  have hcos_ne : Complex.cos (Real.pi * (n + 1 : ℂ) * z₀) ≠ 0 := by
    have harg : Real.pi * (n + 1 : ℂ) * z₀ = (m : ℂ) * Real.pi := by
      dsimp [z₀]; have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n; field_simp [hn]
    rw [harg]; exact cos_int_mul_pi_ne_zero m
  have hc₀ : c₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (Nat.cast_add_one_ne_zero n))
      hcos_ne
  have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.sin (Real.pi * (n + 1 : ℂ) * z)) c₀ z₀ := by
    have hd1 :
        HasDerivAt (fun z : ℂ ↦ Real.pi * (n + 1 : ℂ) * z) (Real.pi * (n + 1 : ℂ)) z₀ := by
      simpa using (hasDerivAt_id z₀).const_mul (Real.pi * (n + 1 : ℂ))
    exact ((Complex.hasDerivAt_sin (Real.pi * (n + 1 : ℂ) * z₀)).comp z₀ hd1).congr_deriv
      (by dsimp [c₀]; ring)
  have hslope : Tendsto
      (fun z : ℂ ↦ Complex.sin (Real.pi * (n + 1 : ℂ) * z) / (z - z₀)) (𝓝[≠] z₀) (𝓝 c₀) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun z ↦ ?_
    rw [slope_def_field, hsin0, sub_zero]
  have hnum_tend : Tendsto
      (fun z : ℂ ↦ kroneckerG Q s z * I * Complex.cos (Real.pi * (n + 1 : ℂ) * z))
      (𝓝[≠] z₀) (𝓝 (kroneckerG Q s z₀ * I * Complex.cos (Real.pi * (n + 1 : ℂ) * z₀))) :=
    (((hG_an.continuousAt.mul continuousAt_const).mul (by fun_prop)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hprod := hnum_tend.mul (hslope.inv₀ hc₀)
  have hval : kroneckerG Q s z₀ * I * Complex.cos (Real.pi * (n + 1 : ℂ) * z₀) * c₀⁻¹ =
      kroneckerG Q s z₀ * I / (Real.pi * (n + 1 : ℂ)) := by
    dsimp [c₀]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    field_simp [hpi, hn, hcos_ne]
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ z₀)
  have hzsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  simp only [cotKernel, Complex.cot_eq_cos_div_sin]; field_simp [hzsub]

private lemma summable_kroneckerG_div {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) (n : ℕ) :
    Summable (fun m : ℤ ↦ kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))) := by
  obtain ⟨K, _, hK⟩ := exists_norm_kroneckerG_le ha hD (δ := 0)
    (by simpa using (formRoot Q ha hD).2)
  have hnat_bound (σ : ℝ) (hσ : |σ| = 1) :
      Summable (fun m : ℕ ↦ ‖kroneckerG Q s (((σ * (m : ℝ) : ℝ) : ℂ) / (n + 1 : ℂ))‖) := by
    rw [← summable_nat_add_iff 1]
    have hmaj :
        Summable (fun m : ℕ ↦ K ^ s * (n + 1 : ℝ) ^ (2 * s) * ((m + 1 : ℝ) ^ (2 * s))⁻¹) := by
      have hz := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * s)).mul_left
        (K ^ s * (n + 1 : ℝ) ^ (2 * s))
      rw [← summable_nat_add_iff 1] at hz; simpa using hz
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    set z : ℂ := ((σ * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) / (n + 1 : ℂ)
    have hzim : z.im = 0 := by
      dsimp [z]
      rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, ofReal_im,
        zero_div]
    have hzre : z.re = σ * (m + 1 : ℝ) / (n + 1 : ℝ) := by
      dsimp [z]
      rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, ofReal_re]
      push_cast; ring
    have hm_pos : (0 : ℝ) < m + 1 := by positivity
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hsq_le : ((m + 1 : ℝ) / (n + 1 : ℝ)) ^ 2 ≤ 1 + z.re ^ 2 := by
      rw [hzre]
      have hsq : (σ * (m + 1 : ℝ) / (n + 1 : ℝ)) ^ 2 = ((m + 1 : ℝ) / (n + 1 : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
      linarith
    have hrpow : (1 + z.re ^ 2) ^ (-s) ≤ (n + 1 : ℝ) ^ (2 * s) * ((m + 1 : ℝ) ^ (2 * s))⁻¹ := by
      calc
        (1 + z.re ^ 2) ^ (-s) ≤ (((m + 1 : ℝ) / (n + 1 : ℝ)) ^ 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
        _ = ((m + 1 : ℝ) / (n + 1 : ℝ)) ^ (-(2 * s)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ = (n + 1 : ℝ) ^ (2 * s) * ((m + 1 : ℝ) ^ (2 * s))⁻¹ := by
          rw [Real.div_rpow hm_pos.le hn_pos.le, Real.rpow_neg hm_pos.le,
            Real.rpow_neg hn_pos.le, inv_div_inv, div_eq_mul_inv, mul_comm]
    calc
      ‖kroneckerG Q s z‖ ≤ K ^ s * (1 + z.re ^ 2) ^ (-s) := hK hs.le (by simp [hzim])
      _ ≤ K ^ s * ((n + 1 : ℝ) ^ (2 * s) * ((m + 1 : ℝ) ^ (2 * s))⁻¹) := by gcongr
      _ = K ^ s * (n + 1 : ℝ) ^ (2 * s) * ((m + 1 : ℝ) ^ (2 * s))⁻¹ := by ring
  rw [← summable_norm_iff, summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat_bound 1 (by simp), by simpa using hnat_bound (-1) (by simp)⟩

private lemma tendsto_sum_Icc_kroneckerG_div {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) (n : ℕ) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto
      (fun R : ℕ ↦ ∑ m ∈ Finset.Icc (-(M R : ℤ)) (M R), kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)))
      atTop (𝓝 (∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)))) := by
  have hsets : Tendsto (fun R : ℕ ↦ Finset.Icc (-(M R : ℤ)) (M R)) atTop atTop := by
    rw [tendsto_atTop]
    intro s
    filter_upwards [tendsto_atTop.mp hM (s.sup Int.natAbs)] with R hR m hm
    have hle : m.natAbs ≤ M R := (Finset.le_sup hm).trans hR
    rw [Finset.mem_Icc]
    rcases Int.natAbs_eq m with h1 | h1 <;> omega
  exact (summable_kroneckerG_div ha hD hs n).hasSum.comp hsets

private lemma integrable_kroneckerG_mul_cotKernel_add_im {Q : TauCeti.BinaryQuadraticForm ℝ}
    (ha : 0 < Q.a) (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    Integrable (fun x : ℝ ↦
      kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) * cotKernel n ((x : ℂ) + (ε : ℂ) * I)) := by
  set t : ℝ := (n + 1 : ℝ) * ε
  have ht : 0 < t := by positivity
  set C : ℝ := Real.pi⁻¹ * (2 * Real.pi / (1 - Real.exp (-2 * Real.pi * t)) + Real.pi)
  have hG_int := integrable_kroneckerG_add_im ha hD hs (y := ε) (by rwa [abs_of_pos hε0])
  have hcont : Continuous (fun x : ℝ ↦
      kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) * cotKernel n ((x : ℂ) + (ε : ℂ) * I)) := by
    refine Continuous.mul ?_ ?_
    · refine (differentiableOn_kroneckerG ha hD s).continuousOn.comp_continuous (by fun_prop)
        fun x ↦ ?_
      simpa [abs_of_pos hε0] using hε
    · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hd : DifferentiableAt ℂ (cotKernel n) ((x : ℂ) + (ε : ℂ) * I) :=
        differentiableAt_cotKernel fun m hm ↦ by
          have him := congrArg Complex.im hm
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
            zero_add] at him
          have hzim : ((m : ℂ) / (n + 1 : ℂ)).im = 0 := by
            rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, intCast_im,
              zero_div]
          linarith
      have harg_cont : Continuous (fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * I) := by fun_prop
      exact ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ) + (ε : ℂ) * I)
        hd.continuousAt harg_cont.continuousAt
  refine (hG_int.norm.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  set u : ℂ := (n + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)
  have hu_im : t ≤ u.im := by
    dsimp [u, t]; simp [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
  have hcot_eq : cotKernel n ((x : ℂ) + (ε : ℂ) * I) =
      (I / (Real.pi : ℂ)) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [cotKernel, u]; field_simp [hpi]
  have hbound : ‖cotKernel n ((x : ℂ) + (ε : ℂ) * I)‖ ≤ C := by
    rw [hcot_eq, norm_mul, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, one_div]
    exact mul_le_mul_of_nonneg_left (TauCeti.norm_pi_mul_cot_pi_mul_le ht hu_im)
      (inv_nonneg.mpr Real.pi_pos.le)
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

private lemma tsum_int_kroneckerG_div_eq_integral_cotKernel
    {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a) (hD : 0 < -Q.discrim)
    {s : ℝ} (hs : 1 < s) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    (∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))) =
      (n + 1 : ℂ) * ∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        cotKernel n ((x : ℂ) + (ε : ℂ) * I) := by
  set y₀ : ℝ := ((formRoot Q ha hD : ℂ)).im
  have hy₀ : 0 < y₀ := (formRoot Q ha hD).2
  set y₁ : ℝ := (ε + y₀) / 2
  have hy₁_gt : ε < y₁ := by dsimp [y₁]; linarith
  have hy₁_lt : y₁ < y₀ := by dsimp [y₁]; linarith
  obtain ⟨K, _, hK⟩ := exists_norm_kroneckerG_le ha hD hε
  let h : ℂ → ℂ := fun z ↦ kroneckerG Q s z * cotKernel n z
  have hh_neg (z : ℂ) : h (-z) = -h z := by
    dsimp [h]; rw [kroneckerG_neg, cotKernel_neg, mul_neg]
  have hrect (R : ℕ) :
      -(2 / (n + 1 : ℂ)) *
          (∑ m ∈ Finset.Icc (-((n + 1 : ℤ) * (R : ℤ))) ((n + 1 : ℤ) * (R : ℤ)),
            kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))) =
        -2 * (∫ x in (-((R : ℝ) + 1 / (2 * (n + 1 : ℝ))))..((R : ℝ) + 1 / (2 * (n + 1 : ℝ))),
            h ((x : ℂ) + (ε : ℂ) * I)) +
          I * (∫ y in (-ε)..ε,
            h ((((R : ℝ) + 1 / (2 * (n + 1 : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (-ε)..ε,
            h (((-((R : ℝ) + 1 / (2 * (n + 1 : ℝ))) : ℝ) : ℂ) + (y : ℂ) * I)) := by
    set X : ℝ := (R : ℝ) + 1 / (2 * (n + 1 : ℝ))
    have hX : 0 < X := by positivity
    set X₁ : ℝ := X + 1 / (4 * (n + 1 : ℝ))
    let z₀ : ℂ := (-X : ℝ) + (-ε : ℝ) * I
    let w₀ : ℂ := (X : ℝ) + (ε : ℝ) * I
    have hz₀_re : z₀.re = -X := by simp [z₀]
    have hz₀_im : z₀.im = -ε := by simp [z₀]
    have hw₀_re : w₀.re = X := by simp [w₀]
    have hw₀_im : w₀.im = ε := by simp [w₀]
    let Ω : Set ℂ := Ioo (-X₁) X₁ ×ℂ Ioo (-y₁) y₁
    have hΩ_open : IsOpen Ω := isOpen_Ioo.reProdIm isOpen_Ioo
    have hX₁ : 0 < X₁ := by dsimp [X₁]; positivity
    have hy₁ : 0 < y₁ := by dsimp [y₁]; linarith
    have hΩ_star : StarConvex ℝ (0 : ℂ) Ω := by
      intro z hz a b ha0 hb0 hab
      simp only [Ω, mem_reProdIm, mem_Ioo, smul_zero, zero_add, smul_re, smul_im,
        smul_eq_mul] at hz ⊢
      rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · simp [hX₁, hy₁]
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    let I_R : Finset ℤ := Finset.Icc (-((n + 1 : ℤ) * (R : ℤ))) ((n + 1 : ℤ) * (R : ℤ))
    let S : Finset ℂ := I_R.image fun m : ℤ ↦ (m : ℂ) / (n + 1 : ℂ)
    have hsubΩ : Rectangle z₀ w₀ ⊆ Ω := by
      intro p hp
      simp only [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        uIcc_of_le (by linarith : -X ≤ X), uIcc_of_le (by linarith : -ε ≤ ε), mem_Icc] at hp
      have hstep : 0 < 1 / (4 * (n + 1 : ℝ)) := by positivity
      simp only [Ω, mem_reProdIm, mem_Ioo]
      dsimp [X₁]
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hp_open (p : ℂ) (hpS : p ∈ S) : p ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
      rcases Finset.mem_image.mp hpS with ⟨m, hm, rfl⟩
      rw [Finset.mem_Icc] at hm
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hre_m : ((m : ℂ) / (n + 1 : ℂ)).re = (m : ℝ) / (n + 1 : ℝ) := by
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, intCast_re]
      have him_m : ((m : ℂ) / (n + 1 : ℂ)).im = 0 := by
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im, intCast_im,
          zero_div]
      rw [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im, hre_m, him_m, mem_Ioo, mem_Ioo]
      refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
      · rw [lt_div_iff₀ hn_pos]
        have hm' : (-((n + 1 : ℝ) * (R : ℝ))) ≤ (m : ℝ) := by exact_mod_cast hm.1
        dsimp [X]; field_simp [hn_pos.ne']; linarith
      · rw [div_lt_iff₀ hn_pos]
        have hm' : (m : ℝ) ≤ (n + 1 : ℝ) * (R : ℝ) := by exact_mod_cast hm.2
        dsimp [X]; field_simp [hn_pos.ne']; linarith
    have hd_off : DifferentiableOn ℂ h (Ω \ (S : Set ℂ)) := by
      rintro z ⟨hzΩ, hzS⟩
      simp only [Ω, mem_reProdIm, mem_Ioo] at hzΩ
      have hzim : |z.im| < y₀ := (abs_lt.mpr hzΩ.2).trans hy₁_lt
      refine (((differentiableOn_kroneckerG ha hD s) z hzim).differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hzim)
        |>.mul (differentiableAt_cotKernel fun m hm ↦ hzS ?_)).differentiableWithinAt
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨m, ?_, hm.symm⟩
      rw [Finset.mem_Icc]
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hre_z : z.re = (m : ℝ) / (n + 1 : ℝ) := by
        rw [hm, show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, intCast_re]
      have hbounds := hzΩ.1
      rw [hre_z, lt_div_iff₀ hn_pos, div_lt_iff₀ hn_pos] at hbounds
      have h1 : (-((n + 1 : ℝ) * (R : ℝ)) - 3 / 4) < (m : ℝ) := by
        dsimp [X₁, X] at hbounds; field_simp [hn_pos.ne'] at hbounds; linarith
      have h2 : (m : ℝ) < (n + 1 : ℝ) * (R : ℝ) + 3 / 4 := by
        dsimp [X₁, X] at hbounds; field_simp [hn_pos.ne'] at hbounds; linarith
      have hi1 : -((n + 1 : ℤ) * (R : ℤ)) - 1 < m := by
        exact_mod_cast (by linarith : (-((n + 1 : ℝ) * (R : ℝ)) - 1) < (m : ℝ))
      have hi2 : m < (n + 1 : ℤ) * (R : ℤ) + 1 := by
        exact_mod_cast (by linarith : (m : ℝ) < (n + 1 : ℝ) * (R : ℝ) + 1)
      omega
    have hoff_curve : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (S : Set ℂ) := by
      intro t _ htS
      have hfr := Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t
      have hint_p := hp_open _ htS
      rw [← Complex.interior_rectangle (by linarith [hz₀_re, hw₀_re] : z₀.re ≤ w₀.re)
        (by linarith [hz₀_im, hw₀_im] : z₀.im ≤ w₀.im)] at hint_p
      exact disjoint_left.1 disjoint_interior_frontier hint_p hfr
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_starConvex hΩ_star hΩ_open hd_off
      (fun p hpS hpΩ ↦ by
        simp only [Ω, mem_reProdIm, mem_Ioo] at hpΩ
        have hpim : |p.im| < y₀ := (abs_lt.mpr hpΩ.2).trans hy₁_lt
        have hG_an : AnalyticAt ℂ (kroneckerG Q s) p :=
          (differentiableOn_kroneckerG ha hD s).analyticAt
            ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hpim)
        have hcot_eq : cotKernel n = fun z : ℂ ↦
            (I * Complex.cos (Real.pi * (n + 1 : ℂ) * z)) /
              Complex.sin (Real.pi * (n + 1 : ℂ) * z) := by
          ext z; simp [cotKernel, Complex.cot_eq_cos_div_sin, mul_div_assoc]
        have hcot_mero : MeromorphicAt (cotKernel n) p := by
          rw [hcot_eq]
          exact ((by fun_prop : AnalyticAt ℂ
            (fun z : ℂ ↦ I * Complex.cos (Real.pi * (n + 1 : ℂ) * z)) p).meromorphicAt).div
            ((by fun_prop : AnalyticAt ℂ
              (fun z : ℂ ↦ Complex.sin (Real.pi * (n + 1 : ℂ) * z)) p).meromorphicAt)
        exact hG_an.meromorphicAt.mul hcot_mero)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hsubΩ (Complex.rectBoundary_mem_rectangle t))
      ((Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm)
      hoff_curve
    have hmem_off (z : ℂ) (hz : z ∈ frontier (Rectangle z₀ w₀)) : z ∈ Ω \ (S : Set ℂ) :=
      ⟨hsubΩ (frontier_subset_closure.trans (by
        rw [(Complex.isClosed_rectangle z₀ w₀).closure_eq]) hz),
       fun hzS ↦ by
         have hint_p := hp_open z (Finset.mem_coe.mp hzS)
         rw [← Complex.interior_rectangle (by linarith [hz₀_re, hw₀_re] : z₀.re ≤ w₀.re)
           (by linarith [hz₀_im, hw₀_im] : z₀.im ≤ w₀.im)] at hint_p
         exact disjoint_left.1 disjoint_interior_frontier hint_p hz⟩
    have hsplit := Complex.integral_rectBoundary
      (fun z hz ↦ ((hd_off z (hmem_off z hz)).differentiableAt
        ((hΩ_open.sdiff S.finite_toSet.isClosed).mem_nhds
          (hmem_off z hz))).continuousAt.continuousWithinAt)
    have hbot_eq : (∫ x in z₀.re..w₀.re, h ((x : ℂ) + (z₀.im : ℂ) * I)) =
        -(∫ x in (-X)..X, h ((x : ℂ) + (ε : ℂ) * I)) := by
      rw [hz₀_re, hw₀_re, hz₀_im]
      have hneg_int := intervalIntegral.integral_comp_neg
        (fun x : ℝ ↦ h ((x : ℂ) + (-ε : ℝ) * I)) (a := -X) (b := X)
      rw [neg_neg] at hneg_int
      have hcongr : (∫ x in (-X)..X, h (((-x : ℝ) : ℂ) + (-ε : ℝ) * I)) =
          ∫ x in (-X)..X, -h ((x : ℂ) + (ε : ℂ) * I) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show ((-x : ℝ) : ℂ) + (-ε : ℝ) * I = -((x : ℂ) + (ε : ℂ) * I) by push_cast; ring,
          hh_neg]
      rw [← hneg_int, hcongr, intervalIntegral.integral_neg]
    have hsum_res :
        2 * Real.pi * I *
            (∑ p ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p *
              TauCeti.Contour.residue h p) =
          -(2 / (n + 1 : ℂ)) *
            ∑ m ∈ I_R, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)) := by
      have hinj : Set.InjOn (fun m : ℤ ↦ (m : ℂ) / (n + 1 : ℂ)) (I_R : Set ℤ) := by
        intro m₁ _ m₂ _ heq
        have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
        exact Int.cast_injective (div_left_inj₀ hn |>.mp heq)
      have hS_sum : (∑ p ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p *
            TauCeti.Contour.residue h p) =
          ∑ m ∈ I_R, (kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)) * I / (Real.pi * (n + 1 : ℂ))) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one
          (hp_open _ (Finset.mem_image_of_mem _ hm)), one_mul]
        exact residue_kroneckerG_mul_cotKernel ha hD s n m
      rw [hS_sum, Finset.mul_sum, Finset.mul_sum]
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      field_simp [hpi, hn]
      rw [Complex.I_sq]; ring
    rw [hsplit, hbot_eq, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hres_thm
    simp only [smul_eq_mul] at hres_thm
    rw [← hsum_res, ← hres_thm]
    ring
  have hM : Tendsto (fun R : ℕ ↦ (n + 1) * R) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ Nat.mul_le_mul_left _ hab) fun b ↦
      ⟨b, Nat.le_mul_of_pos_left b (Nat.succ_pos n)⟩
  have hlhs : Tendsto
      (fun R : ℕ ↦ -(2 / (n + 1 : ℂ)) *
        ∑ m ∈ Finset.Icc (-((n + 1 : ℤ) * (R : ℤ))) ((n + 1 : ℤ) * (R : ℤ)),
          kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)))
      atTop (𝓝 (-(2 / (n + 1 : ℂ)) * ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)))) := by
    have ht := (tendsto_sum_Icc_kroneckerG_div ha hD hs n hM).const_mul (-(2 / (n + 1 : ℂ)))
    refine ht.congr fun R ↦ ?_
    push_cast
    rfl
  have hX_tend : Tendsto (fun R : ℕ ↦ (R : ℝ) + 1 / (2 * (n + 1 : ℝ))) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hhoriz : Tendsto
      (fun R : ℕ ↦ -2 * ∫ x in (-((R : ℝ) + 1 / (2 * (n + 1 : ℝ))))..
          ((R : ℝ) + 1 / (2 * (n + 1 : ℝ))), h ((x : ℂ) + (ε : ℂ) * I))
      atTop (𝓝 (-2 * ∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I))) :=
    ((intervalIntegral_tendsto_integral
      (integrable_kroneckerG_mul_cotKernel_add_im ha hD hs n hε0 hε)
      tendsto_neg_atTop_atBot tendsto_id).comp hX_tend).const_mul (-2)
  have hvert_bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (R : ℕ) :
      ‖I * ∫ y in (-ε)..ε,
          h (((σ * ((R : ℝ) + 1 / (2 * (n + 1 : ℝ))) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        K ^ s * (2 * ε) * (1 + (R : ℝ) ^ 2) ^ (-s) := by
    rw [norm_mul, norm_I, one_mul]
    set X : ℝ := (R : ℝ) + 1 / (2 * (n + 1 : ℝ))
    have hX_ge : (R : ℝ) ≤ X := by
      dsimp [X]; linarith [show (0 : ℝ) ≤ 1 / (2 * (n + 1 : ℝ)) by positivity]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K ^ s * (1 + (R : ℝ) ^ 2) ^ (-s)) (a := -ε) (b := ε) fun y hy ↦ by
        rw [uIoc_of_le (by linarith : -ε ≤ ε)] at hy
        have him : |((σ * X : ℝ) + (y : ℂ) * I).im| ≤ ε := by
          simp only [add_im, ofReal_im, ofReal_re, mul_im, I_re, mul_zero, I_im, mul_one,
            zero_add, add_zero]
          exact abs_le.mpr ⟨hy.1.le, hy.2⟩
        have hre_sq : (R : ℝ) ^ 2 ≤ ((σ * X : ℝ) + (y : ℂ) * I).re ^ 2 := by
          simp only [add_re, ofReal_re, ofReal_im, mul_re, I_re, mul_zero, I_im, mul_one,
            sub_zero, add_zero]
          have hσ1 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
          rw [mul_pow, hσ1, one_mul]
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (Nat.cast_nonneg R), abs_of_nonneg (by positivity)]; exact hX_ge)
        have hG := (hK hs.le him).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + (R : ℝ) ^ 2)
            (by linarith : 1 + (R : ℝ) ^ 2 ≤ 1 + (((σ * X : ℝ) : ℂ) + (y : ℂ) * I).re ^ 2)
            (by linarith : -s ≤ 0))
          (by positivity))
        have hC := norm_cotKernel_vertical_le n R y hσ
        change ‖kroneckerG Q s (((σ * X : ℝ) : ℂ) + (y : ℂ) * I) *
            cotKernel n (((σ * X : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ _
        rw [norm_mul]
        calc
          ‖kroneckerG Q s ((σ * X : ℝ) + (y : ℂ) * I)‖ *
                ‖cotKernel n ((σ * X : ℝ) + (y : ℂ) * I)‖
              ≤ (K ^ s * (1 + (R : ℝ) ^ 2) ^ (-s)) * 1 :=
                mul_le_mul hG hC (norm_nonneg _) (by positivity)
          _ = K ^ s * (1 + (R : ℝ) ^ 2) ^ (-s) := mul_one _
    rw [abs_of_nonneg (by linarith : 0 ≤ ε - -ε), show ε - -ε = 2 * ε by ring] at hle
    calc
      ‖∫ y in (-ε)..ε, h ((σ * X : ℝ) + (y : ℂ) * I)‖
          ≤ K ^ s * (1 + (R : ℝ) ^ 2) ^ (-s) * (2 * ε) := hle
      _ = K ^ s * (2 * ε) * (1 + (R : ℝ) ^ 2) ^ (-s) := by ring
  have hvert_tendsto (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      Tendsto (fun R : ℕ ↦
          I * ∫ y in (-ε)..ε,
            h (((σ * ((R : ℝ) + 1 / (2 * (n + 1 : ℝ))) : ℝ) : ℂ) + (y : ℂ) * I))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbase : Tendsto (fun R : ℕ ↦ 1 + (R : ℝ) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have hrpow :
        Tendsto (fun R : ℕ ↦ K ^ s * (2 * ε) * (1 + (R : ℝ) ^ 2) ^ (-s)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < s)).comp hbase).const_mul (K ^ s * (2 * ε))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow
      (fun _ ↦ norm_nonneg _) (fun R ↦ hvert_bound σ hσ R)
  have hright := hvert_tendsto 1 (Or.inl rfl)
  have hleft := hvert_tendsto (-1) (Or.inr rfl)
  simp only [one_mul, neg_mul] at hright hleft
  have hrhs := (hhoriz.add hright).sub hleft
  simp only [add_zero, sub_zero] at hrhs
  have hlhs_eq : Tendsto
      (fun R : ℕ ↦ -(2 / (n + 1 : ℂ)) *
        ∑ m ∈ Finset.Icc (-((n + 1 : ℤ) * (R : ℤ))) ((n + 1 : ℤ) * (R : ℤ)),
          kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)))
      atTop (𝓝 (-2 * ∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I))) :=
    hrhs.congr fun R ↦ (hrect R).symm
  have heq := tendsto_nhds_unique hlhs hlhs_eq
  have hn : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  apply mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
  calc
    -2 * ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))
        = (n + 1 : ℂ) * (-(2 / (n + 1 : ℂ)) *
            ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))) := by field_simp [hn]
    _ = (n + 1 : ℂ) * (-2 * ∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I)) := by rw [heq]
    _ = -2 * ((n + 1 : ℂ) * ∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I)) := by ring

private noncomputable def epsteinTerm (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ)
    (m n : ℤ) : ℂ :=
  ((Q.eval (m : ℝ) (n : ℝ) : ℂ) ^ (-(s : ℂ)))

private def epsteinEquiv : (ℕ ⊕ ℕ) ⊕ ((ℕ × ℤ) ⊕ (ℕ × ℤ)) ≃ {p : ℤ × ℤ // p ≠ 0} where
  toFun
    | Sum.inl (Sum.inl k) => ⟨((k : ℤ) + 1, 0), fun h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega⟩
    | Sum.inl (Sum.inr k) => ⟨(-(k : ℤ) - 1, 0), fun h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega⟩
    | Sum.inr (Sum.inl (n, m)) => ⟨(m, (n : ℤ) + 1), fun h ↦ by
        have := congrArg Prod.snd h; dsimp at this; omega⟩
    | Sum.inr (Sum.inr (n, m)) => ⟨(m, -(n : ℤ) - 1), fun h ↦ by
        have := congrArg Prod.snd h; dsimp at this; omega⟩
  invFun v :=
    if v.1.2 = 0 then
      if 0 < v.1.1 then Sum.inl (Sum.inl (v.1.1.natAbs - 1))
      else Sum.inl (Sum.inr (v.1.1.natAbs - 1))
    else if 0 < v.1.2 then Sum.inr (Sum.inl (v.1.2.natAbs - 1, v.1.1))
    else Sum.inr (Sum.inr (v.1.2.natAbs - 1, v.1.1))
  left_inv x := by
    rcases x with (k | k) | (⟨n, m⟩ | ⟨n, m⟩)
    · simp [show (0 : ℤ) < (k : ℤ) + 1 by omega, show ((k : ℤ) + 1).natAbs - 1 = k by omega]
    · simp [show (-(k : ℤ) - 1).natAbs - 1 = k by omega]
    · have h1 : ((n : ℤ) + 1) ≠ 0 := by omega
      have h3 : (((n : ℤ) + 1).natAbs - 1) = n := by omega
      simp [h1, h3]
    · have h1 : (-(n : ℤ) - 1) ≠ 0 := by omega
      have h3 : ((-(n : ℤ) - 1).natAbs - 1) = n := by omega
      simp [h1, h3]
  right_inv := fun ⟨⟨m, n⟩, hmn⟩ ↦ by
    dsimp
    split_ifs with hn0 hm_pos hn_pos
    · subst hn0
      exact Subtype.ext (Prod.ext (by omega : ((m.natAbs - 1 : ℕ) : ℤ) + 1 = m) rfl)
    · subst hn0
      have hm0 : m ≠ 0 := fun h ↦ hmn (Prod.ext h rfl)
      exact Subtype.ext (Prod.ext (by omega : -((m.natAbs - 1 : ℕ) : ℤ) - 1 = m) rfl)
    · exact Subtype.ext (Prod.ext rfl (by omega : ((n.natAbs - 1 : ℕ) : ℤ) + 1 = n))
    · exact Subtype.ext (Prod.ext rfl (by omega : -((n.natAbs - 1 : ℕ) : ℤ) - 1 = n))

private lemma epstein_n_zero_term (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a) (s : ℝ)
    (k : ℕ) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ((Q.eval (σ * ((k + 1 : ℕ) : ℝ)) 0 : ℂ) ^ (-(s : ℂ))) =
      ((Q.a : ℂ) ^ (-(s : ℂ))) * ((k + 1 : ℂ) ^ (-2 * (s : ℂ))) := by
  have hev : Q.eval (σ * ((k + 1 : ℕ) : ℝ)) 0 = Q.a * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [TauCeti.BinaryQuadraticForm.eval_def]
    calc
      Q.a * (σ * ((k + 1 : ℕ) : ℝ)) ^ 2 + Q.b * (σ * ((k + 1 : ℕ) : ℝ)) * 0 + Q.c * 0 ^ 2
          = Q.a * σ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ = Q.a * ((k + 1 : ℕ) : ℝ) ^ 2 := by rw [hσ, mul_one]
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [hev, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
    Real.mul_rpow ha.le (sq_nonneg _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le,
    Complex.ofReal_mul, Complex.ofReal_cpow ha.le, Complex.ofReal_cpow hk_pos.le]
  push_cast; ring_nf

private lemma epstein_n_zero_sum (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    {s : ℝ} (hs : 1 < s) :
    (∑' k : ℕ, epsteinTerm Q s ((k : ℤ) + 1) 0) +
      (∑' k : ℕ, epsteinTerm Q s (-(k : ℤ) - 1) 0) =
    2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) := by
  have ht1 : (fun k : ℕ ↦ epsteinTerm Q s ((k : ℤ) + 1) 0) =
      fun k : ℕ ↦ ((Q.a : ℂ) ^ (-(s : ℂ))) * ((k + 1 : ℂ) ^ (-2 * (s : ℂ))) := by
    ext k
    have h := epstein_n_zero_term Q ha s k 1 (by norm_num)
    have harg : (((k : ℤ) + 1 : ℤ) : ℝ) = 1 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa [epsteinTerm, harg] using h
  have ht2 : (fun k : ℕ ↦ epsteinTerm Q s (-(k : ℤ) - 1) 0) =
      fun k : ℕ ↦ ((Q.a : ℂ) ^ (-(s : ℂ))) * ((k + 1 : ℂ) ^ (-2 * (s : ℂ))) := by
    ext k
    have h := epstein_n_zero_term Q ha s k (-1) (by norm_num)
    have harg : ((-(k : ℤ) - 1 : ℤ) : ℝ) = -1 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa [epsteinTerm, harg] using h
  rw [ht1, ht2, tsum_mul_left, ← two_mul]
  have hzeta_eq : riemannZeta (2 * (s : ℂ)) = ∑' k : ℕ, ((k + 1 : ℂ) ^ (-2 * (s : ℂ))) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]
    refine tsum_congr fun k ↦ ?_
    rw [one_div, ← Complex.cpow_neg]; congr 1; ring
  rw [hzeta_eq]; ring

private lemma epstein_n_nonzero_pair (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) (s : ℝ) (n : ℕ) (m : ℤ) :
    epsteinTerm Q s m ((n : ℤ) + 1) + epsteinTerm Q s m (-(n : ℤ) - 1) =
      ((n + 1 : ℂ) ^ (-2 * (s : ℂ))) * kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ne : (n : ℝ) + 1 ≠ 0 := hn_pos.ne'
  have hq1_pos : 0 < Q.eval ((m : ℝ) / ((n : ℝ) + 1)) 1 :=
    form_eval_pos_of_ne_zero ha hD (by simp)
  have hq2_pos : 0 < Q.eval ((m : ℝ) / ((n : ℝ) + 1)) (-1) :=
    form_eval_pos_of_ne_zero ha hD (by simp)
  have hq1 : Q.eval (m : ℝ) (((n : ℤ) + 1 : ℤ) : ℝ) =
      ((n : ℝ) + 1) ^ 2 * Q.eval ((m : ℝ) / ((n : ℝ) + 1)) 1 := by
    rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def]
    push_cast; field_simp [hn_ne]
  have hq2 : Q.eval (m : ℝ) ((-(n : ℤ) - 1 : ℤ) : ℝ) =
      ((n : ℝ) + 1) ^ 2 * Q.eval ((m : ℝ) / ((n : ℝ) + 1)) (-1) := by
    rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def]
    push_cast; field_simp [hn_ne]; ring
  have hquad1 : ((Q.eval ((m : ℝ) / ((n : ℝ) + 1)) 1 : ℝ) : ℂ) =
      (Q.a : ℂ) * ((m : ℂ) / (n + 1 : ℂ)) ^ 2 + (Q.b : ℂ) * ((m : ℂ) / (n + 1 : ℂ)) +
        (Q.c : ℂ) := by rw [TauCeti.BinaryQuadraticForm.eval_def]; push_cast; ring
  have hquad2 : ((Q.eval ((m : ℝ) / ((n : ℝ) + 1)) (-1) : ℝ) : ℂ) =
      (Q.a : ℂ) * ((m : ℂ) / (n + 1 : ℂ)) ^ 2 - (Q.b : ℂ) * ((m : ℂ) / (n + 1 : ℂ)) +
        (Q.c : ℂ) := by rw [TauCeti.BinaryQuadraticForm.eval_def]; push_cast; ring
  dsimp [epsteinTerm]
  rw [hq1, hq2, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (mul_nonneg (sq_nonneg _) hq1_pos.le),
    ← Complex.ofReal_cpow (mul_nonneg (sq_nonneg _) hq2_pos.le),
    Real.mul_rpow (sq_nonneg _) hq1_pos.le, Real.mul_rpow (sq_nonneg _) hq2_pos.le,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
    Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_cpow hn_pos.le, Complex.ofReal_cpow hq1_pos.le,
    Complex.ofReal_cpow hq2_pos.le, hquad1, hquad2, kroneckerG_def]
  push_cast; ring_nf

private lemma epsteinZeta_eq_tsum_epsteinTerm (Q : TauCeti.BinaryQuadraticForm ℝ) (s : ℝ) :
    epsteinZeta Q s = ∑' v : {p : ℤ × ℤ // p ≠ 0}, epsteinTerm Q s v.1.1 v.1.2 := rfl

private lemma summable_epsteinTerm {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) :
    Summable (fun v : {p : ℤ × ℤ // p ≠ 0} ↦ epsteinTerm Q s v.1.1 v.1.2) :=
  summable_epsteinZeta ha hD (s := (s : ℂ)) (by simpa using hs)

section
attribute [local irreducible] epsteinTerm

private lemma epsteinZeta_eq_tsum_kroneckerG_div {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) :
    epsteinZeta Q s =
      2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) +
        ∑' n : ℕ, ((n + 1 : ℂ) ^ (-2 * (s : ℂ))) *
          ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)) ∧
      Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-2 * (s : ℂ))) *
        ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))) := by
  have hall_sum :
      Summable (fun x ↦ epsteinTerm Q s (epsteinEquiv x).1.1 (epsteinEquiv x).1.2) :=
    epsteinEquiv.summable_iff.mpr (summable_epsteinTerm ha hD hs)
  have hinl :
      Summable (fun x ↦
        epsteinTerm Q s (epsteinEquiv (Sum.inl x)).1.1 (epsteinEquiv (Sum.inl x)).1.2) :=
    hall_sum.comp_injective Sum.inl_injective
  have hinr :
      Summable (fun x ↦
        epsteinTerm Q s (epsteinEquiv (Sum.inr x)).1.1 (epsteinEquiv (Sum.inr x)).1.2) :=
    hall_sum.comp_injective Sum.inr_injective
  have hinl_l : Summable (fun k : ℕ ↦ epsteinTerm Q s ((k : ℤ) + 1) 0) :=
    hinl.comp_injective Sum.inl_injective
  have hinl_r : Summable (fun k : ℕ ↦ epsteinTerm Q s (-(k : ℤ) - 1) 0) :=
    hinl.comp_injective Sum.inr_injective
  have hinr_l : Summable (fun p : ℕ × ℤ ↦ epsteinTerm Q s p.2 ((p.1 : ℤ) + 1)) :=
    hinr.comp_injective Sum.inl_injective
  have hinr_r : Summable (fun p : ℕ × ℤ ↦ epsteinTerm Q s p.2 (-(p.1 : ℤ) - 1)) :=
    hinr.comp_injective Sum.inr_injective
  have hsplit : epsteinZeta Q s =
      ((∑' k : ℕ, epsteinTerm Q s ((k : ℤ) + 1) 0) +
        (∑' k : ℕ, epsteinTerm Q s (-(k : ℤ) - 1) 0)) +
      ((∑' p : ℕ × ℤ, epsteinTerm Q s p.2 ((p.1 : ℤ) + 1)) +
        (∑' p : ℕ × ℤ, epsteinTerm Q s p.2 (-(p.1 : ℤ) - 1))) := by
    let g₁ : ℕ ⊕ ℕ → ℂ :=
      Sum.elim (fun k : ℕ ↦ epsteinTerm Q s ((k : ℤ) + 1) 0)
        (fun k : ℕ ↦ epsteinTerm Q s (-(k : ℤ) - 1) 0)
    let g₂ : (ℕ × ℤ) ⊕ (ℕ × ℤ) → ℂ :=
      Sum.elim (fun p : ℕ × ℤ ↦ epsteinTerm Q s p.2 ((p.1 : ℤ) + 1))
        (fun p : ℕ × ℤ ↦ epsteinTerm Q s p.2 (-(p.1 : ℤ) - 1))
    let g : (ℕ ⊕ ℕ) ⊕ ((ℕ × ℤ) ⊕ (ℕ × ℤ)) → ℂ := Sum.elim g₁ g₂
    have hg_eq :
        (fun x ↦ epsteinTerm Q s (epsteinEquiv x).1.1 (epsteinEquiv x).1.2) = g := by
      ext x; rcases x with (k | k) | (⟨n, m⟩ | ⟨n, m⟩) <;> rfl
    have hg₁_sum : (∑' x, g₁ x) =
        (∑' k : ℕ, epsteinTerm Q s ((k : ℤ) + 1) 0) +
          (∑' k : ℕ, epsteinTerm Q s (-(k : ℤ) - 1) 0) :=
      Summable.tsum_sum (f := g₁) hinl_l hinl_r
    have hg₂_sum : (∑' y, g₂ y) =
        (∑' p : ℕ × ℤ, epsteinTerm Q s p.2 ((p.1 : ℤ) + 1)) +
          (∑' p : ℕ × ℤ, epsteinTerm Q s p.2 (-(p.1 : ℤ) - 1)) :=
      Summable.tsum_sum (f := g₂) hinr_l hinr_r
    rw [epsteinZeta_eq_tsum_epsteinTerm, ← epsteinEquiv.tsum_eq, hg_eq,
      Summable.tsum_sum (f := g)
        (Summable.sum g₁ hinl_l hinl_r) (Summable.sum g₂ hinr_l hinr_r)]
    exact congrArg₂ (· + ·) hg₁_sum hg₂_sum
  have hterm_eq :
      (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-2 * (s : ℂ))) *
        ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ))) =
      fun n : ℕ ↦ (∑' m : ℤ, epsteinTerm Q s m ((n : ℤ) + 1)) +
        (∑' m : ℤ, epsteinTerm Q s m (-(n : ℤ) - 1)) := by
    ext n
    rw [← (hinr_l.prod_factor n).tsum_add (hinr_r.prod_factor n)]
    simp_rw [epstein_n_nonzero_pair Q ha hD s n]
    rw [tsum_mul_left]
  refine ⟨?_, ?_⟩
  · rw [hsplit, epstein_n_zero_sum Q ha hs, hinr_l.tsum_prod, hinr_r.tsum_prod,
      ← (hinr_l.prod).tsum_add (hinr_r.prod), hterm_eq]
  · rw [hterm_eq]
    exact (hinr_l.prod).add (hinr_r.prod)

end

/-- Horizontal-line cotangent representation of
`ζ(s, Q) - 2 a ^ (-s) ζ(2s) + 2 ζ(2s - 1) f(s)` along `Im z = ε`. -/
theorem kronecker_cotangent_sum (Q : TauCeti.BinaryQuadraticForm ℝ) (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    epsteinZeta Q s - 2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) +
        2 * riemannZeta (2 * s - 1) * (kroneckerF Q s : ℂ) =
      ∑' n : ℕ, ((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))) *
        ∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
          (I * Complex.cot (Real.pi * (n + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) - 1) := by
  obtain ⟨hep, hsum_div⟩ := epsteinZeta_eq_tsum_kroneckerG_div ha hD hs
  have hzeta_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1)))) := by
    have hnorm : Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1)))‖) := by
      have hz := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * s - 1)
      rw [← summable_nat_add_iff 1] at hz
      refine hz.congr fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hre : (-(2 * (s : ℂ) - 1)).re = -(2 * s - 1) := by simp
      rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hre, Real.rpow_neg hn_pos.le, inv_inj]
      push_cast; rfl
    exact hnorm.of_norm
  have hF_series :
      2 * riemannZeta (2 * s - 1) * (kroneckerF Q s : ℂ) =
        - ∑' n : ℕ, ((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))) *
          ∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) := by
    have hzeta_eq : riemannZeta (2 * (s : ℂ) - 1) =
        ∑' n : ℕ, ((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith)]
      refine tsum_congr fun n ↦ ?_; rw [one_div, ← Complex.cpow_neg]
    rw [mul_comm 2 (riemannZeta _), mul_assoc, hzeta_eq, ← hzeta_sum.tsum_mul_right _, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [integral_kroneckerG_add_im_eq ha hD hs hε0 hε]; push_cast; ring
  have hcot_term (n : ℕ) :
      ((n + 1 : ℂ) ^ (-2 * (s : ℂ))) * ∑' m : ℤ, kroneckerG Q s ((m : ℂ) / (n + 1 : ℂ)) =
        ((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))) *
          ∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
            cotKernel n ((x : ℂ) + (ε : ℂ) * I) := by
    rw [tsum_int_kroneckerG_div_eq_integral_cotKernel ha hD hs n hε0 hε, ← mul_assoc]
    congr 1
    have hn_ne : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [show -(2 * (s : ℂ) - 1) = (-2 * (s : ℂ)) + 1 by ring,
      Complex.cpow_add (-2 * (s : ℂ)) 1 hn_ne, Complex.cpow_one]
  have hsum1 : Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))) *
      ∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        cotKernel n ((x : ℂ) + (ε : ℂ) * I)) := by
    simp_rw [← hcot_term]; exact hsum_div
  rw [hep, add_sub_cancel_left]; simp_rw [hcot_term]
  rw [hF_series, ← sub_eq_add_neg, ← hsum1.tsum_sub (hzeta_sum.mul_right _)]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_sub, ← MeasureTheory.integral_sub
    (integrable_kroneckerG_mul_cotKernel_add_im ha hD hs n hε0 hε)
    (integrable_kroneckerG_add_im ha hD hs (by rwa [abs_of_pos hε0]))]
  congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [cotKernel]; ring

end Papers.arxiv_2107_07245
