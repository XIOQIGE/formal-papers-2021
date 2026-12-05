module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Chourasiya, Md Kashif Jamal,
   Bibekananda Maji, "A new Ramanujan-type identity for $L(2k+1,\chi_1)$", arXiv:2112.09322,
   https://arxiv.org/abs/2112.09322, DOI: https://doi.org/10.1007/s11139-022-00661-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09322.Preliminaries
public import Papers.arxiv_2112_09322.RamanujanPolynomials

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Grosswald's Identity and Its Prime-Character Analogues on the Upper Half-Plane

This module establishes under standard Lean axioms the modular transformation formulas on the
upper half-plane $\mathrm{Im}(z) > 0$ for the classical divisor Lambert series
`divisorLambertF w z` ($F_w(z)$) and the character-weighted Grosswald series
`grosswaldCharSeries p w z` ($\mathfrak{F}_{w, \chi_1}(z)$) across all odd integer weights:

* **Positive odd weights $2k + 1$ ($k \ge 1$)**: Grosswald's modular transformation formula for
  $F_{2k+1}(z) - z^{2k} F_{2k+1}(-1/z)$ in terms of $\zeta(2k+1)$ and the classical Ramanujan
  polynomial $R_{2k+1}(z)$, proved directly from the Mittag-Leffler partial-fraction expansion of
  $\pi \cot(\pi w)$ and unconditionally convergent double-series resummation on
  $\mathbb{N}_+ \times \mathbb{N}_+$, together with its prime-character analogue for
  $(z p)^{2k} \mathfrak{F}_{2k+1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{2k+1, \chi_1}(z)$ in terms
  of $L(2k+1, \chi_1)$ and the Ramanujan-type polynomial $\mathfrak{R}_{2k+1, p}(z)$;
* **Negative odd weights $-(2m + 1)$ ($m \ge 0$)**: the quasimodular $S$-transformation of
  $F_{-1}(z)$ via the weight-$2$ Eisenstein series $E_2$, the modular $S$-transformation of
  $F_{-(2m+1)}(z)$ ($m \ge 1$) via the level-$1$ Eisenstein series $E_{2m+2}$, and the unified
  negative-index character Grosswald identity for $\mathfrak{F}_{-(2m+1), \chi_1}(z)$ for all
  $m \ge 0$ (in which the weight-$2$ quasimodular anomaly cancels identically at $m = 0$);
* **Weight $1$ ($k = 0$)**: termwise differentiation $\frac{d}{dz} F_1(z) = 2\pi i\,F_{-1}(z)$ on
  $\mathrm{Im}(z) > 0$, the Dedekind-type logarithmic transformation formula for
  $F_1(-1/z) - F_1(z)$, and the resulting logarithmic transformation identity
  $\mathfrak{F}_{1, \chi_1}(-1/(p^2 z)) - \mathfrak{F}_{1, \chi_1}(z) =
  \frac{(p - 1)^2}{2p} \log(-i p z)$ for the character-weighted series at weight $1$.

## Main declarations

In `namespace Papers.arxiv_2112_09322`:
* `im_neg_one_div_pos`: preservation of $\mathrm{Im}(z) > 0$ under $z \mapsto -1/z$.
* `grosswald_identity`, `grosswald_identity_sum`: Grosswald's formula for $F_{2k+1}(z)$ on
  $\mathrm{Im}(z) > 0$ ($k \ge 1$).
* `grosswald_char_analogue`, `grosswald_char_analogue_sum`: prime-character Grosswald identity for
  $\mathfrak{F}_{2k+1, \chi_1}(z)$ on $\mathrm{Im}(z) > 0$ ($k \ge 1$).
* `divisorLambertF_neg_one_transform`, `divisorLambertF_neg_odd_of_pos_transform`:
  $S$-transformation formulas for $F_{-1}(z)$ and $F_{-(2m+1)}(z)$ ($m \ge 1$).
* `grosswald_char_analogue_neg`, `grosswald_char_analogue_neg_bernoulli`: unified negative-odd
  character Grosswald identity for $\mathfrak{F}_{-(2m+1), \chi_1}(z)$ ($m \ge 0$).
* `hasDerivAt_divisorLambertF_one`, `divisorLambertF_one_neg_inv_sub`,
  `grosswaldCharSeries_one_neg_inv_sub`: weight-$1$ derivative and logarithmic transformation
  identities for $F_1(z)$ and $\mathfrak{F}_{1, \chi_1}(z)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09322`):
* Section 1, Eq. (1.5): `grosswald_identity`, `grosswald_identity_sum`.
* Section 1, p. 3 (`E_{2k}(z)` relation) and Section 2, Corollary 2.5,
  Eq. (2.8), and Theorem 2.3 (`k < 0` regime):
  `divisorLambertF_neg_one_transform`, `divisorLambertF_neg_odd_of_pos_transform`,
  `grosswald_char_analogue_neg`, `grosswald_char_analogue_neg_bernoulli`.
* Section 2, Theorem 2.6 (`\label{thm_k=0}`, Eq. (2.9) `\label{identity_k_0}`), Corollary 2.7
  (Eq. (2.10) `\label{analogous to Dedekind}`), and Remark (`\label{Dedekind}`, Eq. (2.11)):
  `hasDerivAt_divisorLambertF_one`, `divisorLambertF_one_neg_inv_sub`,
  `grosswaldCharSeries_one_neg_inv_sub`.
* Section 2.1, Theorem 2.8 (`\label{thm_gen_grosswald_analogue}`, Eq. (2.12)
  `\label{eqn_gen_grosswald_analogue}`) and Section 4 proof (lines 664--677):
  `grosswald_char_analogue`, `grosswald_char_analogue_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_09322

open Finset Filter
open scoped Topology UpperHalfPlane ArithmeticFunction.sigma MatrixGroups

/-! ### Section 1: Upper-half-plane mapping helpers -/

private lemma ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

/-- The modular inversion $z \mapsto -1 / z$ preserves the upper half-plane $\mathrm{Im}(z) > 0$. -/
theorem im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

private lemma im_natCast_mul_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.im) :
    0 < ((m : ℂ) * z).im := by
  rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
  exact mul_pos (Nat.cast_pos.mpr hm) hz

private lemma im_natCast_sq_mul_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.im) :
    0 < ((m : ℂ) ^ 2 * z).im := by
  have hsq : ((m : ℂ) ^ 2) = (((m * m : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [hsq, Complex.im_ofReal_mul]
  exact mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hm hm)) hz

/-! ### Section 2: Classical Grosswald identity and Theorem 2.8 (`k ≥ 1`) -/

private noncomputable def cotDoubleTerm (k : ℕ) (w : ℂ) (x : ℕ+ × ℕ+) : ℂ :=
  1 / (((x.1 : ℂ) ^ 2 - (x.2 : ℂ) ^ 2 * w ^ 2) * (x.2 : ℂ) ^ (2 * k))

private lemma norm_pnat_add_mul_ge {w : ℂ} (hw : 0 < w.im) (m n : ℕ+) {s : ℂ}
    (hs_norm : ‖s‖ = ‖w‖) (hs_im : |s.im| = w.im) :
    min (1 / 2 : ℝ) (w.im / (2 * ‖w‖)) * (m : ℝ) ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s‖ := by
  have hw_norm : 0 < ‖w‖ := lt_of_lt_of_le hw (Complex.im_le_norm w)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
  by_cases hcase : (n : ℝ) * ‖w‖ ≤ (m : ℝ) / 2
  · have htri := norm_sub_le (((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s) (((n : ℕ) : ℂ) * s)
    rw [add_sub_cancel_right, Complex.norm_natCast, norm_mul, Complex.norm_natCast, hs_norm]
      at htri
    have h1 : (m : ℝ) / 2 ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s‖ := by linarith
    have h2 : min (1 / 2 : ℝ) (w.im / (2 * ‖w‖)) * (m : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hm_nonneg
    linarith
  · push Not at hcase
    have him_eq : (((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s).im = (n : ℝ) * s.im := by
      rw [Complex.add_im, Complex.natCast_im, zero_add, ← Complex.ofReal_natCast,
        Complex.im_ofReal_mul]
    have him_le : (n : ℝ) * w.im ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s‖ := by
      calc (n : ℝ) * w.im
          = |(n : ℝ) * s.im| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hs_im]
        _ = |(((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s).im| := by rw [him_eq]
        _ ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * s‖ := Complex.abs_im_le_norm _
    have hscale : w.im / (2 * ‖w‖) * (m : ℝ) ≤ (n : ℝ) * w.im := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm_nonneg).trans
      (hscale.trans him_le)

private lemma norm_sub_sq_mul_ge {w : ℂ} (hw : 0 < w.im) (m n : ℕ+) :
    (min (1 / 2 : ℝ) (w.im / (2 * ‖w‖))) ^ 2 * (m : ℝ) ^ 2 ≤
      ‖((m : ℕ) : ℂ) ^ 2 - ((n : ℕ) : ℂ) ^ 2 * w ^ 2‖ := by
  have hw_norm : 0 < ‖w‖ := lt_of_lt_of_le hw (Complex.im_le_norm w)
  let r : ℝ := min (1 / 2 : ℝ) (w.im / (2 * ‖w‖))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have h1 : r * (m : ℝ) ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * w‖ :=
    norm_pnat_add_mul_ge hw m n rfl (abs_of_pos hw)
  have h2 : r * (m : ℝ) ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * (-w)‖ :=
    norm_pnat_add_mul_ge hw m n (norm_neg w) (by rw [Complex.neg_im, abs_neg, abs_of_pos hw])
  have hfac : ((m : ℕ) : ℂ) ^ 2 - ((n : ℕ) : ℂ) ^ 2 * w ^ 2 =
      (((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * (-w)) * (((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * w) := by ring
  rw [hfac, norm_mul]
  calc r ^ 2 * (m : ℝ) ^ 2
      = (r * (m : ℝ)) * (r * (m : ℝ)) := by ring
    _ ≤ ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * (-w)‖ * ‖((m : ℕ) : ℂ) + ((n : ℕ) : ℂ) * w‖ :=
        mul_le_mul h2 h1 (by positivity) (by positivity)

private lemma sub_sq_mul_ne_zero {w : ℂ} (hw : 0 < w.im) (m n : ℕ+) :
    ((m : ℕ) : ℂ) ^ 2 - ((n : ℕ) : ℂ) ^ 2 * w ^ 2 ≠ 0 := by
  have hw_norm : 0 < ‖w‖ := lt_of_lt_of_le hw (Complex.im_le_norm w)
  have hpos : 0 < (min (1 / 2 : ℝ) (w.im / (2 * ‖w‖))) ^ 2 * (m : ℝ) ^ 2 := by
    have : 0 < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have : 0 < min (1 / 2 : ℝ) (w.im / (2 * ‖w‖)) := lt_min (by norm_num) (by positivity)
    positivity
  exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos (norm_sub_sq_mul_ge hw m n)).ne'

private lemma summable_cotDoubleTerm {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : 0 < w.im) :
    Summable (cotDoubleTerm k w) := by
  have hw_norm : 0 < ‖w‖ := lt_of_lt_of_le hw (Complex.im_le_norm w)
  let r : ℝ := min (1 / 2 : ℝ) (w.im / (2 * ‖w‖))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hp2 : Summable fun m : ℕ+ ↦ 1 / (m : ℝ) ^ 2 :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective PNat.coe_injective).congr
      fun m ↦ by simp [one_div]
  have hprod : Summable fun x : ℕ+ × ℕ+ ↦
      r⁻¹ ^ 2 * ((1 / (x.1 : ℝ) ^ 2) * (1 / (x.2 : ℝ) ^ 2)) :=
    (Summable.mul_of_nonneg hp2 hp2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine Summable.of_norm <| hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  have hm_pos : 0 < (x.1 : ℝ) := Nat.cast_pos.mpr x.1.pos
  have hn_pos : 0 < (x.2 : ℝ) := Nat.cast_pos.mpr x.2.pos
  have hn_pow : (x.2 : ℝ) ^ 2 ≤ (x.2 : ℝ) ^ (2 * k) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr x.2.pos) (by omega)
  have hden : (r ^ 2 * (x.1 : ℝ) ^ 2) * (x.2 : ℝ) ^ 2 ≤
      ‖(((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * w ^ 2) * ((x.2 : ℕ) : ℂ) ^ (2 * k)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (norm_sub_sq_mul_ge hw x.1 x.2) hn_pow (by positivity) (by positivity)
  rw [cotDoubleTerm, norm_div, norm_one]
  calc 1 / ‖(((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * w ^ 2) * ((x.2 : ℕ) : ℂ) ^ (2 * k)‖
      ≤ 1 / ((r ^ 2 * (x.1 : ℝ) ^ 2) * (x.2 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hden
    _ = r⁻¹ ^ 2 * ((1 / (x.1 : ℝ) ^ 2) * (1 / (x.2 : ℝ) ^ 2)) := by field_simp

private lemma exp_div_one_sub_exp_eq_cot {u : ℂ} (hu : 0 < u.im) :
    Complex.exp (2 * Real.pi * Complex.I * u) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * u)) =
      -(1 / 2 : ℂ) + Complex.I / (2 * Real.pi) * (Real.pi * Complex.cot (Real.pi * u)) := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨u, hu⟩
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hq_lt; exact lt_irrefl _ hq_lt
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcot : Complex.I * Complex.cot (Real.pi * u) = (q + 1) / (1 - q) := by
    rw [Complex.cot_pi_eq_exp_ratio u]
    change Complex.I * ((q + 1) / (Complex.I * (1 - q))) = (q + 1) / (1 - q)
    field_simp [hq1, Complex.I_ne_zero]
  calc q / (1 - q)
      = -(1 / 2 : ℂ) + (1 / 2 : ℂ) * ((q + 1) / (1 - q)) := by field_simp [hq1]; ring
    _ = -(1 / 2 : ℂ) + (1 / 2 : ℂ) * (Complex.I * Complex.cot (Real.pi * u)) := by rw [hcot]
    _ = -(1 / 2 : ℂ) + Complex.I / (2 * Real.pi) * (Real.pi * Complex.cot (Real.pi * u)) := by
        field_simp [hpi]

private lemma pi_mul_cot_pi_eq_sub_tsum {u : ℂ} (hu : 0 < u.im) :
    Real.pi * Complex.cot (Real.pi * u) =
      1 / u - 2 * u * ∑' m : ℕ+, 1 / ((m : ℂ) ^ 2 - u ^ 2) := by
  have hu_int : u ∈ Complex.integerComplement :=
    UpperHalfPlane.coe_mem_integerComplement ⟨u, hu⟩
  rw [cot_series_rep hu_int, ← tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hum1 : u - (m : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hu.ne'] at this
  have hum2 : u + (m : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hu.ne'] at this
  have hsq : (m : ℂ) ^ 2 - u ^ 2 = -(u - (m : ℂ)) * (u + (m : ℂ)) := by ring
  rw [hsq]
  field_simp [hum1, hum2]
  ring

private lemma summable_pnat_inv_pow {m : ℕ} (hm : 1 < m) :
    Summable fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ m) := by
  have hreal := (Real.summable_nat_pow_inv.mpr hm).comp_injective PNat.coe_injective
  refine Summable.of_norm <| hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  simp [norm_pow]

private lemma tsum_pnat_inv_pow_eq_zeta {m : ℕ} (hm : 1 < m) :
    (∑' n : ℕ+, (1 : ℂ) / ((n : ℕ) : ℂ) ^ m) = riemannZeta (m : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hm]
  have hsupp : Function.support (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ m) ⊆
      Set.range (PNat.val : ℕ+ → ℕ) :=
    fun n hn ↦ ⟨⟨n, Nat.pos_of_ne_zero fun h ↦ hn (by simp [h, show m ≠ 0 by omega])⟩, rfl⟩
  exact PNat.coe_injective.tsum_eq hsupp

private lemma divisorLambertF_odd_eq_cotDoubleTerm {k : ℕ} (hk : 1 ≤ k) {w : ℂ} (hw : 0 < w.im) :
    divisorLambertF (2 * (k : ℂ) + 1) w =
      -(1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) +
        Complex.I / (2 * Real.pi * w) * riemannZeta (2 * (k : ℂ) + 2) -
        Complex.I * w / Real.pi * ∑' x : ℕ+ × ℕ+, cotDoubleTerm k w x := by
  have hw0 : w ≠ 0 := ne_zero_of_im_pos hw
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs1 : Summable fun n : ℕ+ ↦ -(1 / 2 : ℂ) * (1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) :=
    (summable_pnat_inv_pow (by omega)).mul_left _
  have hs2 : Summable fun n : ℕ+ ↦
      Complex.I / (2 * Real.pi * w) * (1 / ((n : ℕ) : ℂ) ^ (2 * k + 2)) :=
    (summable_pnat_inv_pow (by omega)).mul_left _
  have hcot_swap : Summable fun x : ℕ+ × ℕ+ ↦ cotDoubleTerm k w (Prod.swap x) :=
    (summable_cotDoubleTerm hk hw).comp_injective Prod.swap_injective
  have hs3_raw : Summable fun n : ℕ+ ↦ ∑' m : ℕ+, cotDoubleTerm k w (m, n) := hcot_swap.prod
  have hs3 : Summable fun n : ℕ+ ↦
      Complex.I * w / Real.pi * ∑' m : ℕ+, cotDoubleTerm k w (m, n) :=
    hs3_raw.mul_left _
  have hdouble_eq : (∑' n : ℕ+, ∑' m : ℕ+, cotDoubleTerm k w (m, n)) =
      ∑' x : ℕ+ × ℕ+, cotDoubleTerm k w x := by
    calc (∑' n : ℕ+, ∑' m : ℕ+, cotDoubleTerm k w (m, n))
        = ∑' x : ℕ+ × ℕ+, cotDoubleTerm k w (Prod.swap x) := hcot_swap.tsum_prod.symm
      _ = ∑' x : ℕ+ × ℕ+, cotDoubleTerm k w x :=
          (Equiv.prodComm ℕ+ ℕ+).tsum_eq (cotDoubleTerm k w)
  rw [divisorLambertF_eq_tsum_div_exp (2 * (k : ℂ) + 1) hw]
  have hterm : ∀ n : ℕ+,
      ((n : ℕ) : ℂ) ^ (-(2 * (k : ℂ) + 1)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * w) /
            (1 - Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * w))) =
        -(1 / 2 : ℂ) * (1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) +
          Complex.I / (2 * Real.pi * w) * (1 / ((n : ℕ) : ℂ) ^ (2 * k + 2)) -
          Complex.I * w / Real.pi * ∑' m : ℕ+, cotDoubleTerm k w (m, n) := fun n ↦ by
    have hnw : 0 < (((n : ℕ) : ℂ) * w).im := im_natCast_mul_pos n.pos hw
    have hn0 : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hpow : ((n : ℕ) : ℂ) ^ (-(2 * (k : ℂ) + 1)) = 1 / ((n : ℕ) : ℂ) ^ (2 * k + 1) := by
      rw [show -(2 * (k : ℂ) + 1) = -((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_neg, Complex.cpow_natCast, one_div]
    have hinner : (1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) *
        (2 * (((n : ℕ) : ℂ) * w) * ∑' m : ℕ+, 1 / ((m : ℂ) ^ 2 - (((n : ℕ) : ℂ) * w) ^ 2)) =
        2 * w * ∑' m : ℕ+, cotDoubleTerm k w (m, n) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [cotDoubleTerm, pow_succ ((n : ℕ) : ℂ) (2 * k)]
      have hsub0 : ((m : ℕ) : ℂ) ^ 2 - ((n : ℕ) : ℂ) ^ 2 * w ^ 2 ≠ 0 := sub_sq_mul_ne_zero hw m n
      field_simp [hn0, hsub0]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℕ) : ℂ) * w =
          2 * Real.pi * Complex.I * (((n : ℕ) : ℂ) * w) by ring,
      exp_div_one_sub_exp_eq_cot hnw, pi_mul_cot_pi_eq_sub_tsum hnw, hpow]
    have hsplit : (1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) *
        (-(1 / 2 : ℂ) + Complex.I / (2 * Real.pi) *
          (1 / (((n : ℕ) : ℂ) * w) -
            2 * (((n : ℕ) : ℂ) * w) *
              ∑' m : ℕ+, 1 / ((m : ℂ) ^ 2 - (((n : ℕ) : ℂ) * w) ^ 2))) =
        -(1 / 2 : ℂ) * (1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) +
          (1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) *
            (Complex.I / (2 * Real.pi) * (1 / (((n : ℕ) : ℂ) * w))) -
          Complex.I / (2 * Real.pi) *
            ((1 / ((n : ℕ) : ℂ) ^ (2 * k + 1)) *
              (2 * (((n : ℕ) : ℂ) * w) *
                ∑' m : ℕ+, 1 / ((m : ℂ) ^ 2 - (((n : ℕ) : ℂ) * w) ^ 2))) := by ring
    rw [hsplit, hinner]
    congr 1
    · congr 1
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ ((n : ℕ) : ℂ) (2 * k + 1)]
      field_simp [hn0, hw0, hpi]
    · field_simp [hpi]
  rw [funext hterm, Summable.tsum_sub (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_pnat_inv_pow_eq_zeta (m := 2 * k + 1) (by omega),
    tsum_pnat_inv_pow_eq_zeta (m := 2 * k + 2) (by omega), hdouble_eq]
  push_cast
  rfl

private lemma cotDoubleTerm_partial_fraction {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im)
    (x : ℕ+ × ℕ+) :
    cotDoubleTerm k z x -
        z ^ (2 * k) /
          ((((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) * ((x.1 : ℕ) : ℂ) ^ (2 * k)) =
      ∑ j ∈ Finset.Icc 1 k,
        z ^ (2 * j - 2) / (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j)) := by
  have hm0 : ((x.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.ne_zero
  have hn0 : ((x.2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr x.2.ne_zero
  have hsub0 : ((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2 ≠ 0 :=
    sub_sq_mul_ne_zero hz x.1 x.2
  induction k, hk using Nat.le_induction with
  | base =>
    rw [cotDoubleTerm, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.mul_one, Nat.sub_self, pow_zero, Nat.add_sub_cancel]
    field_simp [hm0, hn0, hsub0]
  | succ k hk ih =>
    have hsplit : (∑ j ∈ Finset.Icc 1 (k + 1),
        z ^ (2 * j - 2) /
          (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * (k + 1) + 2 - 2 * j))) =
        (1 / ((x.2 : ℕ) : ℂ) ^ 2) *
          (∑ j ∈ Finset.Icc 1 k,
            z ^ (2 * j - 2) /
              (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j))) +
        z ^ (2 * k) / (((x.1 : ℕ) : ℂ) ^ (2 * k + 2) * ((x.2 : ℕ) : ℂ) ^ 2) := by
      rw [Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        rw [show 2 * (k + 1) + 2 - 2 * j = (2 * k + 2 - 2 * j) + 2 by omega, pow_add]
        ring
      · rw [show 2 * (k + 1) - 2 = 2 * k by omega,
          show 2 * (k + 1) + 2 - 2 * (k + 1) = 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    rw [hsplit, ← ih, cotDoubleTerm, cotDoubleTerm, show 2 * (k + 1) = 2 * k + 2 by omega,
      pow_add ((x.1 : ℕ) : ℂ) (2 * k) 2, pow_add ((x.2 : ℕ) : ℂ) (2 * k) 2, pow_add z (2 * k) 2]
    field_simp [hm0, hn0, hsub0]
    ring

private lemma riemannZeta_even_eq_bernoulli {m : ℕ} (hm : 1 ≤ m) :
    riemannZeta (2 * (m : ℂ)) =
      (-1 : ℂ) ^ (m + 1) * (1 / 2 : ℂ) * (2 * Real.pi : ℂ) ^ (2 * m) *
        ((bernoulli (2 * m) : ℂ) / (2 * m).factorial) := by
  have hm0 : m ≠ 0 := by omega
  rw [riemannZeta_two_mul_nat hm0]
  have h2 : (2 : ℂ) ^ (2 * m - 1) = (1 / 2 : ℂ) * (2 : ℂ) ^ (2 * m) := by
    conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    ring
  rw [h2, mul_pow]
  ring

private lemma boundary_zeta_eq_bernoulli (k : ℕ) (z : ℂ) (hz0 : z ≠ 0) :
    Complex.I / (2 * Real.pi * z) * riemannZeta (2 * (k : ℂ) + 2) * (1 + z ^ (2 * k + 2)) =
      (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z) *
        (((bernoulli 0 : ℂ) / (0 : ℕ).factorial) *
            ((bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial) * z ^ (2 * k + 2) +
          ((bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial) *
            ((bernoulli 0 : ℂ) / (0 : ℕ).factorial) * z ^ 0) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzeta := riemannZeta_even_eq_bernoulli (m := k + 1) (by omega)
  rw [show 2 * ((k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 2 by push_cast; ring,
    show 2 * (k + 1) = 2 * k + 2 by omega,
    show (-1 : ℂ) ^ (k + 1 + 1) = (-1 : ℂ) ^ k by
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num] at hzeta
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) =
      (-1 : ℂ) ^ k * Complex.I * (2 * (Real.pi : ℂ)) ^ (2 * k + 1) := by
    rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]; ring
  rw [hzeta, hI, bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    pow_succ (2 * (Real.pi : ℂ)) (2 * k + 1)]
  field_simp [hz0, hpi]
  ring

private lemma interior_zeta_eq_bernoulli {k j : ℕ} (hj : j ∈ Finset.Icc 1 k) (z : ℂ)
    (hz0 : z ≠ 0) :
    -(Complex.I * z / Real.pi) *
        (z ^ (2 * (k + 1 - j) - 2) * riemannZeta (2 * ((k + 1 - j : ℕ) : ℂ)) *
          riemannZeta (2 * (j : ℂ))) =
      (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z) *
        (((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
          z ^ (2 * k + 2 - 2 * j)) := by
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz1 := riemannZeta_even_eq_bernoulli (m := k + 1 - j) (by omega)
  have hz2 := riemannZeta_even_eq_bernoulli (m := j) hj1
  have hsign : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k + 1 - j + 1) * (-1 : ℂ) ^ (j + 1)) := by
    rw [← pow_add, show k + 1 - j + 1 + (j + 1) = k + 3 by omega, pow_add]; norm_num
  have hpi_pow : (2 * (Real.pi : ℂ)) ^ (2 * k + 1) =
      (2 * (Real.pi : ℂ)) ^ (2 * k + 2 - 2 * j) * (2 * (Real.pi : ℂ)) ^ (2 * j) /
        (2 * (Real.pi : ℂ)) := by
    rw [← pow_add, show 2 * k + 2 - 2 * j + 2 * j = (2 * k + 1) + 1 by omega, pow_succ]
    field_simp [hpi]
    ring
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k + 1) =
      -((-1 : ℂ) ^ (k + 1 - j + 1) * (-1 : ℂ) ^ (j + 1)) * Complex.I *
        ((2 * (Real.pi : ℂ)) ^ (2 * k + 2 - 2 * j) * (2 * (Real.pi : ℂ)) ^ (2 * j) /
          (2 * (Real.pi : ℂ))) := by
    rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq, ← hsign,
      ← hpi_pow]
    ring
  have hz_pow : z ^ (2 * k + 2 - 2 * j) = z ^ (2 * k - 2 * j) * z ^ 2 := by
    rw [← pow_add, show 2 * k - 2 * j + 2 = 2 * k + 2 - 2 * j by omega]
  rw [hz1, hz2, hI, show 2 * (k + 1 - j) - 2 = 2 * k - 2 * j by omega,
    show 2 * (k + 1 - j) = 2 * k + 2 - 2 * j by omega, hz_pow]
  field_simp [hz0, hpi]

private lemma sum_range_succ_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (k + 2), f j = f 0 + f (k + 1) + ∑ j ∈ Finset.Icc 1 k, f j := by
  induction k with
  | zero =>
    rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.sum_empty,
      Finset.sum_range_succ, Finset.sum_range_one, add_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 2), ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    abel

/-- **Grosswald's modular transformation formula**: for every integer $k \ge 1$ and $z$ in the upper
half-plane $\mathrm{Im}(z) > 0$,
$$F_{2k+1}(z) - z^{2k} F_{2k+1}\!\left(-\frac{1}{z}\right)
  = \frac{1}{2}\,\zeta(2k+1)\,(z^{2k} - 1)
    + \frac{(2\pi i)^{2k+1}}{2 z}\,R_{2k+1}(z).$$ -/
theorem grosswald_identity {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF (2 * (k : ℂ) + 1) z -
        z ^ (2 * k) * divisorLambertF (2 * (k : ℂ) + 1) (-1 / z) =
      (1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1) +
        (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z) *
          Polynomial.aeval z (ramanujanPolynomial k) := by
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz_inv : 0 < (-1 / z).im := im_neg_one_div_pos hz
  rw [divisorLambertF_odd_eq_cotDoubleTerm hk hz,
    divisorLambertF_odd_eq_cotDoubleTerm hk hz_inv]
  have hswap_eq : (∑' y : ℕ+ × ℕ+, cotDoubleTerm k (-1 / z) y) =
      ∑' x : ℕ+ × ℕ+, cotDoubleTerm k (-1 / z) (Prod.swap x) :=
    ((Equiv.prodComm ℕ+ ℕ+).tsum_eq (cotDoubleTerm k (-1 / z))).symm
  have hswap_summable : Summable fun x : ℕ+ × ℕ+ ↦
      z ^ (2 * k - 2) * cotDoubleTerm k (-1 / z) (Prod.swap x) :=
    ((summable_cotDoubleTerm hk hz_inv).comp_injective Prod.swap_injective).mul_left _
  have hswap_term : ∀ x : ℕ+ × ℕ+,
      z ^ (2 * k - 2) * cotDoubleTerm k (-1 / z) (Prod.swap x) =
        -(z ^ (2 * k) /
          ((((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) *
            ((x.1 : ℕ) : ℂ) ^ (2 * k))) := fun x ↦ by
    have hm0 : ((x.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.ne_zero
    have hsub0 : ((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2 ≠ 0 :=
      sub_sq_mul_ne_zero hz x.1 x.2
    have hsub_eq : ((x.2 : ℕ) : ℂ) ^ 2 - ((x.1 : ℕ) : ℂ) ^ 2 * (-1 / z) ^ 2 =
        -(((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) / z ^ 2 := by
      field_simp [hz0]; ring
    rw [cotDoubleTerm, Prod.fst_swap, Prod.snd_swap, hsub_eq,
      show z ^ (2 * k) = z ^ (2 * k - 2) * z ^ 2 by
        rw [← pow_add]; congr 1; omega]
    field_simp [hz0, hm0, hsub0]
  have hseries_diff : -(Complex.I * z / Real.pi) * (∑' x : ℕ+ × ℕ+, cotDoubleTerm k z x) -
      z ^ (2 * k) * (-(Complex.I * (-1 / z) / Real.pi) *
        ∑' y : ℕ+ × ℕ+, cotDoubleTerm k (-1 / z) y) =
      -(Complex.I * z / Real.pi) *
        ∑' x : ℕ+ × ℕ+, (cotDoubleTerm k z x -
          z ^ (2 * k) /
            ((((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) *
              ((x.1 : ℕ) : ℂ) ^ (2 * k))) := by
    have hpow_z : z ^ (2 * k) * (-(Complex.I * (-1 / z) / Real.pi)) =
        (Complex.I * z / Real.pi) * z ^ (2 * k - 2) := by
      rw [show z ^ (2 * k) = z ^ (2 * k - 2) * (z * z) by
        rw [show z * z = z ^ 2 by ring, ← pow_add]; congr 1; omega]
      field_simp [hz0, hpi]
    have htsum_swap : z ^ (2 * k - 2) * (∑' x : ℕ+ × ℕ+, cotDoubleTerm k (-1 / z) x.swap) =
        -∑' x : ℕ+ × ℕ+, z ^ (2 * k) /
          ((((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) *
            ((x.1 : ℕ) : ℂ) ^ (2 * k)) := by
      rw [← tsum_mul_left, funext hswap_term, tsum_neg]
    have hs_second : Summable fun x : ℕ+ × ℕ+ ↦
        z ^ (2 * k) /
          ((((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) *
            ((x.1 : ℕ) : ℂ) ^ (2 * k)) :=
      hswap_summable.neg.congr fun x ↦ by rw [hswap_term x, neg_neg]
    rw [hswap_eq, ← mul_assoc (z ^ (2 * k)), hpow_z, mul_assoc, htsum_swap, mul_neg,
      sub_neg_eq_add, Summable.tsum_sub (summable_cotDoubleTerm hk hz) hs_second]
    ring
  have hprod_j : ∀ j ∈ Finset.Icc 1 k,
      Summable (fun x : ℕ+ × ℕ+ ↦
        z ^ (2 * j - 2) /
          (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j))) ∧
      (∑' x : ℕ+ × ℕ+,
        z ^ (2 * j - 2) /
          (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j))) =
        z ^ (2 * j - 2) * riemannZeta (2 * (j : ℂ)) *
          riemannZeta (2 * ((k + 1 - j : ℕ) : ℂ)) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hs_m := summable_pnat_inv_pow (m := 2 * j) (by omega)
    have hs_n := summable_pnat_inv_pow (m := 2 * k + 2 - 2 * j) (by omega)
    have hmul_norm := Summable.mul_of_nonneg hs_m.norm hs_n.norm
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hs_mn : Summable fun x : ℕ+ × ℕ+ ↦
        (1 / ((x.1 : ℕ) : ℂ) ^ (2 * j)) * (1 / ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j)) :=
      Summable.of_norm (hmul_norm.congr fun x ↦ (norm_mul _ _).symm)
    have hs_scaled : Summable fun x : ℕ+ × ℕ+ ↦
        z ^ (2 * j - 2) /
          (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j)) :=
      (hs_mn.mul_left (z ^ (2 * j - 2))).congr fun x ↦ by ring
    refine ⟨hs_scaled, ?_⟩
    have hrewrite : (fun x : ℕ+ × ℕ+ ↦
        z ^ (2 * j - 2) /
          (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j))) =
        fun x : ℕ+ × ℕ+ ↦ z ^ (2 * j - 2) *
          ((1 / ((x.1 : ℕ) : ℂ) ^ (2 * j)) *
            (1 / ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j))) := by ext x; ring
    rw [hrewrite, tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hs_m.norm hs_n.norm,
      tsum_pnat_inv_pow_eq_zeta (m := 2 * j) (by omega),
      tsum_pnat_inv_pow_eq_zeta (m := 2 * k + 2 - 2 * j) (by omega),
      show ((2 * j : ℕ) : ℂ) = 2 * (j : ℂ) by push_cast; rfl,
      show ((2 * k + 2 - 2 * j : ℕ) : ℂ) = 2 * ((k + 1 - j : ℕ) : ℂ) by
        rw [show 2 * k + 2 - 2 * j = 2 * (k + 1 - j) by omega]; push_cast; rfl]
    ring
  have hseries_eval : -(Complex.I * z / Real.pi) *
      (∑' x : ℕ+ × ℕ+, (cotDoubleTerm k z x -
        z ^ (2 * k) /
          ((((x.1 : ℕ) : ℂ) ^ 2 - ((x.2 : ℕ) : ℂ) ^ 2 * z ^ 2) *
            ((x.1 : ℕ) : ℂ) ^ (2 * k)))) =
      (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z) *
        ∑ j ∈ Finset.Icc 1 k,
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
            z ^ (2 * k + 2 - 2 * j) := by
    rw [funext (cotDoubleTerm_partial_fraction hk hz),
      Summable.tsum_finsetSum (fun j hj ↦ (hprod_j j hj).1), Finset.mul_sum]
    have hreflect : ∀ f : ℕ → ℂ, ∑ j ∈ Finset.Icc 1 k, f j =
        ∑ j ∈ Finset.Icc 1 k, f (k + 1 - j) := fun f ↦ by
      refine Finset.sum_bij (fun j _ ↦ k + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i hi j hj _
        have := (Finset.mem_Icc.mp hi).2; have := (Finset.mem_Icc.mp hj).2; omega
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
        exact ⟨k + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
        rw [show k + 1 - (k + 1 - j) = j by omega]
    have hstep1 : (∑ j ∈ Finset.Icc 1 k, -(Complex.I * z / Real.pi) *
        ∑' x : ℕ+ × ℕ+,
          z ^ (2 * j - 2) /
            (((x.1 : ℕ) : ℂ) ^ (2 * j) * ((x.2 : ℕ) : ℂ) ^ (2 * k + 2 - 2 * j))) =
        ∑ j ∈ Finset.Icc 1 k, -(Complex.I * z / Real.pi) *
          (z ^ (2 * j - 2) * riemannZeta (2 * (j : ℂ)) *
            riemannZeta (2 * ((k + 1 - j : ℕ) : ℂ))) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(hprod_j j hj).2]
    rw [hstep1, hreflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    rw [show k + 1 - (k + 1 - j) = j by omega]
    exact interior_zeta_eq_bernoulli hj z hz0
  have hpoly_split : Polynomial.aeval z (ramanujanPolynomial k) =
      (((bernoulli 0 : ℂ) / (0 : ℕ).factorial) *
          ((bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial) * z ^ (2 * k + 2) +
        ((bernoulli (2 * k + 2) : ℂ) / (2 * k + 2).factorial) *
          ((bernoulli 0 : ℂ) / (0 : ℕ).factorial) * z ^ 0) +
      ∑ j ∈ Finset.Icc 1 k,
        ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
          z ^ (2 * k + 2 - 2 * j) := by
    rw [aeval_ramanujanPolynomial, sum_range_succ_succ]
    simp only [Nat.mul_zero, Nat.sub_zero, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.sub_self,
      map_mul, map_div₀, eq_ratCast, Rat.cast_natCast]
  have hbound_combine :
      Complex.I / (2 * Real.pi * z) * riemannZeta (2 * (k : ℂ) + 2) -
        z ^ (2 * k) * (Complex.I / (2 * Real.pi * (-1 / z)) * riemannZeta (2 * (k : ℂ) + 2)) =
      Complex.I / (2 * Real.pi * z) * riemannZeta (2 * (k : ℂ) + 2) * (1 + z ^ (2 * k + 2)) := by
    rw [pow_add z (2 * k) 2]
    field_simp [hz0, hpi]
    ring
  calc (-(1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) +
          Complex.I / (2 * Real.pi * z) * riemannZeta (2 * (k : ℂ) + 2) -
          Complex.I * z / Real.pi * ∑' x : ℕ+ × ℕ+, cotDoubleTerm k z x) -
        z ^ (2 * k) * (-(1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) +
          Complex.I / (2 * Real.pi * (-1 / z)) * riemannZeta (2 * (k : ℂ) + 2) -
          Complex.I * (-1 / z) / Real.pi * ∑' x : ℕ+ × ℕ+, cotDoubleTerm k (-1 / z) x)
      = (1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1) +
          (Complex.I / (2 * Real.pi * z) * riemannZeta (2 * (k : ℂ) + 2) -
            z ^ (2 * k) *
              (Complex.I / (2 * Real.pi * (-1 / z)) * riemannZeta (2 * (k : ℂ) + 2))) +
          (-(Complex.I * z / Real.pi) * (∑' x : ℕ+ × ℕ+, cotDoubleTerm k z x) -
            z ^ (2 * k) * (-(Complex.I * (-1 / z) / Real.pi) *
              ∑' y : ℕ+ × ℕ+, cotDoubleTerm k (-1 / z) y)) := by ring
    _ = _ := by
        rw [hbound_combine, boundary_zeta_eq_bernoulli k z hz0, hseries_diff, hseries_eval,
          hpoly_split]
        ring

/-- Expanded Bernoulli-sum form of Grosswald's modular transformation formula on the upper
half-plane $\mathrm{Im}(z) > 0$ for $k \ge 1$. -/
theorem grosswald_identity_sum {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF (2 * (k : ℂ) + 1) z -
        z ^ (2 * k) * divisorLambertF (2 * (k : ℂ) + 1) (-1 / z) =
      (1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1) +
        (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z) *
          ∑ j ∈ Finset.range (k + 2),
            z ^ (2 * k + 2 - 2 * j) *
              ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) := by
  rw [grosswald_identity hk hz, aeval_ramanujanPolynomial]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_div₀, eq_ratCast, Rat.cast_natCast]
  ring

/-- **Prime-character analogue of Grosswald's identity**: for a prime $p$, an integer $k \ge 1$,
and $z$ in the upper half-plane $\mathrm{Im}(z) > 0$,
$$(z p)^{2k}\,\mathfrak{F}_{2k+1, \chi_1}\!\left(-\frac{1}{p^2 z}\right)
    - \mathfrak{F}_{2k+1, \chi_1}(z)
  = \frac{p - 1}{2}\,L(2k + 1, \chi_1)\,\bigl((z p)^{2k} - 1\bigr)
    + \frac{(2\pi i)^{2k+1}}{2 z p^{2k+2}}\,\mathfrak{R}_{2k+1, p}(z).$$ -/
theorem grosswald_char_analogue {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) :
    (z * (p : ℂ)) ^ (2 * k) *
        grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
      grosswaldCharSeries p (2 * (k : ℂ) + 1) z =
      ((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) *
        ((z * (p : ℂ)) ^ (2 * k) - 1) +
      (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
        Polynomial.aeval z (ramanujanTypePoly p k) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hpz : 0 < ((p : ℂ) * z).im := im_natCast_mul_pos hp.pos hz
  have hp2z : 0 < ((p : ℂ) ^ 2 * z).im := im_natCast_sq_mul_pos hp.pos hz
  have hz' : 0 < (-1 / ((p : ℂ) ^ 2 * z)).im := im_neg_one_div_pos hp2z
  let w : ℂ := 2 * (k : ℂ) + 1
  have hw_ne_one : w ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hre
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hp_neg_w : (p : ℂ) ^ (-w) = ((p : ℂ) ^ (2 * k + 1))⁻¹ := by
    rw [show -w = -((2 * k + 1 : ℕ) : ℂ) by dsimp [w]; push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  have hp_one_sub_w : (p : ℂ) ^ (1 - w) = ((p : ℂ) ^ (2 * k))⁻¹ := by
    rw [show 1 - w = -((2 * k : ℕ) : ℂ) by dsimp [w]; push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  have harg1 : (p : ℂ) * (-1 / ((p : ℂ) ^ 2 * z)) = -1 / ((p : ℂ) * z) := by
    field_simp [hp0, hz0]
  have harg2 : (p : ℂ) ^ 2 * (-1 / ((p : ℂ) ^ 2 * z)) = -1 / z := by
    field_simp [hp0, hz0]
  have hcomb : (z * (p : ℂ)) ^ (2 * k) * grosswaldCharSeries p w (-1 / ((p : ℂ) ^ 2 * z)) -
      grosswaldCharSeries p w z =
      -(divisorLambertF w z - z ^ (2 * k) * divisorLambertF w (-1 / z)) +
        ((p : ℂ) + ((p : ℂ) ^ (2 * k + 1))⁻¹) *
          (divisorLambertF w ((p : ℂ) * z) -
            ((p : ℂ) * z) ^ (2 * k) * divisorLambertF w (-1 / ((p : ℂ) * z))) -
        ((p : ℂ) ^ (2 * k))⁻¹ *
          (divisorLambertF w ((p : ℂ) ^ 2 * z) -
            ((p : ℂ) ^ 2 * z) ^ (2 * k) * divisorLambertF w (-1 / ((p : ℂ) ^ 2 * z))) := by
    rw [grosswaldCharSeries_eq_linear_comb w hz', grosswaldCharSeries_eq_linear_comb w hz,
      hp_neg_w, hp_one_sub_w, harg1, harg2]
    field_simp [hp0]
    ring
  rw [show 2 * (k : ℂ) + 1 = w from rfl, hcomb]
  dsimp only [w]
  rw [grosswald_identity hk hz, grosswald_identity hk hpz, grosswald_identity hk hp2z,
    LFunction_trivChar_prime_eq hw_ne_one, hp_neg_w]
  have hzeta_part :
      -((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (z ^ (2 * k) - 1)) +
        ((p : ℂ) + ((p : ℂ) ^ (2 * k + 1))⁻¹) *
          ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (((p : ℂ) * z) ^ (2 * k) - 1)) -
        ((p : ℂ) ^ (2 * k))⁻¹ *
          ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (((p : ℂ) ^ 2 * z) ^ (2 * k) - 1)) =
      ((p : ℂ) - 1) / 2 * ((1 - ((p : ℂ) ^ (2 * k + 1))⁻¹) * riemannZeta (2 * (k : ℂ) + 1)) *
        ((z * (p : ℂ)) ^ (2 * k) - 1) := by
    rw [pow_succ (p : ℂ) (2 * k)]
    field_simp [hp0]
    ring
  have hpoly_part :
      -((2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z) *
          Polynomial.aeval z (ramanujanPolynomial k)) +
        ((p : ℂ) + ((p : ℂ) ^ (2 * k + 1))⁻¹) *
          ((2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * ((p : ℂ) * z)) *
            Polynomial.aeval ((p : ℂ) * z) (ramanujanPolynomial k)) -
        ((p : ℂ) ^ (2 * k))⁻¹ *
          ((2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * ((p : ℂ) ^ 2 * z)) *
            Polynomial.aeval ((p : ℂ) ^ 2 * z) (ramanujanPolynomial k)) =
      (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
        Polynomial.aeval z (ramanujanTypePoly p k) := by
    let C : ℂ := (2 * Real.pi * Complex.I) ^ (2 * k + 1)
    let b : ℕ → ℂ := fun j ↦
      algebraMap ℚ ℂ ((bernoulli (2 * j) / (2 * j).factorial) *
        (bernoulli (2 * k + 2 - 2 * j) / (2 * k + 2 - 2 * j).factorial))
    change -(C / (2 * z) * Polynomial.aeval z (ramanujanPolynomial k)) +
        ((p : ℂ) + ((p : ℂ) ^ (2 * k + 1))⁻¹) *
          (C / (2 * ((p : ℂ) * z)) * Polynomial.aeval ((p : ℂ) * z) (ramanujanPolynomial k)) -
        ((p : ℂ) ^ (2 * k))⁻¹ *
          (C / (2 * ((p : ℂ) ^ 2 * z)) *
            Polynomial.aeval ((p : ℂ) ^ 2 * z) (ramanujanPolynomial k)) =
      C / (2 * z * (p : ℂ) ^ (2 * k + 2)) * Polynomial.aeval z (ramanujanTypePoly p k)
    rw [aeval_ramanujanPolynomial, aeval_ramanujanPolynomial, aeval_ramanujanPolynomial,
      aeval_ramanujanTypePoly]
    have hsum_combine :
        -(C / (2 * z) * ∑ j ∈ Finset.range (k + 2), b j * z ^ (2 * k + 2 - 2 * j)) +
          ((p : ℂ) + ((p : ℂ) ^ (2 * k + 1))⁻¹) *
            (C / (2 * ((p : ℂ) * z)) *
              ∑ j ∈ Finset.range (k + 2), b j * ((p : ℂ) * z) ^ (2 * k + 2 - 2 * j)) -
          ((p : ℂ) ^ (2 * k))⁻¹ *
            (C / (2 * ((p : ℂ) ^ 2 * z)) *
              ∑ j ∈ Finset.range (k + 2), b j * ((p : ℂ) ^ 2 * z) ^ (2 * k + 2 - 2 * j)) =
        ∑ j ∈ Finset.range (k + 2),
          C / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
            ((((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) * b j *
              (p : ℂ) ^ (2 * k + 2 - 2 * j)) * z ^ (2 * k + 2 - 2 * j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let P1 : ℂ := (p : ℂ) ^ (2 * j)
      let P2 : ℂ := (p : ℂ) ^ (2 * k + 2 - 2 * j)
      have hP1 : P1 ≠ 0 := pow_ne_zero _ hp0
      have hP2 : P2 ≠ 0 := pow_ne_zero _ hp0
      have hp_k2 : (p : ℂ) ^ (2 * k + 2) = P1 * P2 := by
        dsimp [P1, P2]; rw [← pow_add]; congr 1; omega
      have hp_k1 : ((p : ℂ) ^ (2 * k + 1))⁻¹ = (p : ℂ) / (P1 * P2) := by
        have hmul : (p : ℂ) ^ (2 * k + 1) * (p : ℂ) = P1 * P2 := by
          rw [← pow_succ, hp_k2]
        rw [← hmul]; field_simp [hp0]
      have hp_k0 : ((p : ℂ) ^ (2 * k))⁻¹ = (p : ℂ) ^ 2 / (P1 * P2) := by
        have hmul : (p : ℂ) ^ (2 * k) * (p : ℂ) ^ 2 = P1 * P2 := by
          rw [← pow_add, hp_k2]
        rw [← hmul]; field_simp [hp0]
      have hpz1 : ((p : ℂ) * z) ^ (2 * k + 2 - 2 * j) = P2 * z ^ (2 * k + 2 - 2 * j) :=
        mul_pow (p : ℂ) z (2 * k + 2 - 2 * j)
      have hpz2 : ((p : ℂ) ^ 2 * z) ^ (2 * k + 2 - 2 * j) = P2 ^ 2 * z ^ (2 * k + 2 - 2 * j) := by
        rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul]
      rw [hp_k2, hp_k1, hp_k0, hpz1, hpz2]
      change -(C / (2 * z) * (b j * z ^ (2 * k + 2 - 2 * j))) +
          ((p : ℂ) + (p : ℂ) / (P1 * P2)) *
            (C / (2 * ((p : ℂ) * z)) * (b j * (P2 * z ^ (2 * k + 2 - 2 * j)))) -
          (p : ℂ) ^ 2 / (P1 * P2) *
            (C / (2 * ((p : ℂ) ^ 2 * z)) * (b j * (P2 ^ 2 * z ^ (2 * k + 2 - 2 * j)))) =
        C / (2 * z * (P1 * P2)) * (((P1 - 1) * (P2 - 1) * b j * P2) * z ^ (2 * k + 2 - 2 * j))
      field_simp [hp0, hz0, hP1, hP2]
      ring
    rw [hsum_combine, sum_range_succ_succ, Finset.mul_sum]
    simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero, zero_add,
      show 2 * k + 2 - 2 * (k + 1) = 0 by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    dsimp only [b]
    simp only [map_mul, map_sub, map_pow, map_natCast, map_one]
    ring
  linear_combination hzeta_part + hpoly_part

/-- Expanded Bernoulli-sum form of the prime-character Grosswald identity on the upper half-plane
$\mathrm{Im}(z) > 0$ for $k \ge 1$. -/
theorem grosswald_char_analogue_sum {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : 0 < z.im) :
    (z * (p : ℂ)) ^ (2 * k) *
        grosswaldCharSeries p (2 * (k : ℂ) + 1) (-1 / ((p : ℂ) ^ 2 * z)) -
      grosswaldCharSeries p (2 * (k : ℂ) + 1) z =
      ((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (2 * (k : ℂ) + 1) *
        ((z * (p : ℂ)) ^ (2 * k) - 1) +
      (2 * Real.pi * Complex.I) ^ (2 * k + 1) / (2 * z * (p : ℂ) ^ (2 * k + 2)) *
        ∑ j ∈ Finset.Icc 1 k,
          ((p : ℂ) ^ (2 * j) - 1) * ((p : ℂ) ^ (2 * k + 2 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (2 * k + 2 - 2 * j) : ℂ) / (2 * k + 2 - 2 * j).factorial) *
            ((p : ℂ) * z) ^ (2 * k + 2 - 2 * j) := by
  rw [grosswald_char_analogue hk hz, aeval_ramanujanTypePoly]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_sub, map_pow, map_natCast, map_one, map_div₀, eq_ratCast, mul_pow]
  ring

/-! ### Section 3: Negative odd index `-(2m + 1)` (`m : ℕ`) via Eisenstein series -/

private lemma divisorLambertF_neg_natCast_eq_sigma_cexp (r : ℕ) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF (-(r : ℂ)) z =
      ∑' n : ℕ+, (σ r n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (⟨z, hz⟩ : ℍ)) ^ (n : ℕ) := by
  rw [divisorLambertF_def]
  refine tsum_congr fun n ↦ ?_
  rw [neg_neg, ArithmeticFunction.complexSigma_natCast]
  congr 1
  change Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * z) =
    Complex.exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ)
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

open ModularForm in
/-- **Quasimodular $S$-transformation of $F_{-1}(z)$**: for every $z$ in the upper half-plane
$\mathrm{Im}(z) > 0$,
$$F_{-1}(z) - z^{-2} F_{-1}\!\left(-\frac{1}{z}\right)
  = \frac{B_2}{4}\,(1 - z^{-2}) + \frac{1}{4\pi i z}.$$ -/
theorem divisorLambertF_neg_one_transform {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF (-1) z - z ^ (-2 : ℤ) * divisorLambertF (-1) (-1 / z) =
      (bernoulli 2 : ℂ) / 4 * (1 - z ^ (-2 : ℤ)) + 1 / (4 * Real.pi * Complex.I * z) := by
  let τ : ℍ := ⟨z, hz⟩
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / z := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-z)⁻¹ = -1 / z
    field_simp [hz0]
  have hF_E2 : ∀ u : ℍ, divisorLambertF (-1) (u : ℂ) =
      (1 - EisensteinSeries.E2 u) / 24 := fun u ↦ by
    have h1 := divisorLambertF_neg_natCast_eq_sigma_cexp 1 u.2
    simp only [Nat.cast_one] at h1
    have h2 := EisensteinSeries.E2_eq_tsum_cexp u
    rw [h1]
    linear_combination h2 / 24
  have hF_z : divisorLambertF (-1) z = (1 - EisensteinSeries.E2 τ) / 24 := hF_E2 τ
  have hF_inv : divisorLambertF (-1) (-1 / z) =
      (1 - EisensteinSeries.E2 (ModularGroup.S • τ)) / 24 := by
    rw [← hS_coe]; exact hF_E2 (ModularGroup.S • τ)
  have hE2_S : (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) τ =
      EisensteinSeries.E2 τ - (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I / z) := by
    have hact := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) τ
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2_S, τ] using hact
  have hslash : (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) τ =
      z ^ (-2 : ℤ) * EisensteinSeries.E2 (ModularGroup.S • τ) := by
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
    change EisensteinSeries.E2 (ModularGroup.S • τ) * z ^ (-2 : ℤ) = _
    ring
  rw [hslash, riemannZeta_two] at hE2_S
  have hb2 : (bernoulli 2 : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  rw [hF_z, hF_inv, hb2]
  have hdiff : EisensteinSeries.E2 τ - z ^ (-2 : ℤ) * EisensteinSeries.E2 (ModularGroup.S • τ) =
      (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) * (2 * Real.pi * Complex.I / z) := by
    linear_combination -hE2_S
  calc (1 - EisensteinSeries.E2 τ) / 24 -
        z ^ (-2 : ℤ) * ((1 - EisensteinSeries.E2 (ModularGroup.S • τ)) / 24)
      = (1 - z ^ (-2 : ℤ)) / 24 -
          (EisensteinSeries.E2 τ -
            z ^ (-2 : ℤ) * EisensteinSeries.E2 (ModularGroup.S • τ)) / 24 := by ring
    _ = (1 - z ^ (-2 : ℤ)) / 24 -
          ((1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) * (2 * Real.pi * Complex.I / z)) / 24 := by
        rw [hdiff]
    _ = (1 / 6 : ℂ) / 4 * (1 - z ^ (-2 : ℤ)) + 1 / (4 * Real.pi * Complex.I * z) := by
        field_simp [hz0, hpi, Complex.I_ne_zero]
        linear_combination -144 * z * Complex.I_sq

/-- **Modular $S$-transformation of $F_{-(2m+1)}(z)$ ($m \ge 1$)**: for every integer $m \ge 1$ and
$z$ in the upper half-plane $\mathrm{Im}(z) > 0$,
$$F_{-(2m+1)}(z) - z^{-(2m+2)} F_{-(2m+1)}\!\left(-\frac{1}{z}\right)
  = \frac{B_{2m+2}}{4m + 4}\,\bigl(1 - z^{-(2m+2)}\bigr).$$ -/
theorem divisorLambertF_neg_odd_of_pos_transform {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF (-(2 * (m : ℂ) + 1)) z -
        z ^ (-(2 * (m : ℤ) + 2)) * divisorLambertF (-(2 * (m : ℂ) + 1)) (-1 / z) =
      (bernoulli (2 * m + 2) : ℂ) / (4 * (m : ℂ) + 4) *
        (1 - z ^ (-(2 * (m : ℤ) + 2))) := by
  let K : ℕ := 2 * m + 2
  have hK3 : 3 ≤ K := by omega
  have hKeven : Even K := ⟨m + 1, by omega⟩
  let τ : ℍ := ⟨z, hz⟩
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hS_coe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / z := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-z)⁻¹ = -1 / z
    field_simp [hz0]
  have hb_pos := mul_bernoulli_even_pos (m := m + 1) (by omega)
  have hb_ne : (bernoulli K : ℂ) ≠ 0 := by
    rw [show K = 2 * (m + 1) by omega]
    exact Rat.cast_ne_zero.mpr fun h ↦ by rw [h, mul_zero] at hb_pos; exact lt_irrefl 0 hb_pos
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF_E : ∀ u : ℍ, divisorLambertF (-(2 * (m : ℂ) + 1)) (u : ℂ) =
      (bernoulli K : ℂ) / (2 * (K : ℂ)) * (1 - ModularForm.E hK3 u) := fun u ↦ by
    have hq := EisensteinSeries.q_expansion_bernoulli hK3 hKeven u
    simp_rw [zpow_natCast] at hq
    have h1 := divisorLambertF_neg_natCast_eq_sigma_cexp (K - 1) u.2
    rw [show ((K - 1 : ℕ) : ℂ) = 2 * (m : ℂ) + 1 by
      rw [show K - 1 = 2 * m + 1 by omega]; push_cast; ring] at h1
    rw [← h1] at hq
    have h2 : (2 * (K : ℂ) / (bernoulli K : ℂ)) *
        divisorLambertF (-(2 * (m : ℂ) + 1)) (u : ℂ) = 1 - ModularForm.E hK3 u := by
      linear_combination hq
    rw [← h2]
    field_simp [hb_ne, hK_ne]
  have hS_mod : z ^ (-(2 * (m : ℤ) + 2)) * ModularForm.E hK3 (ModularGroup.S • τ) =
      ModularForm.E hK3 τ := by
    have instSL : SlashInvariantFormClass (ModularForm 𝒮ℒ (K : ℤ)) 𝒮ℒ (K : ℤ) := inferInstance
    have : SlashInvariantFormClass (ModularForm 𝒮ℒ (K : ℤ))
        (CongruenceSubgroup.Gamma 1) (K : ℤ) :=
      CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ instSL
    have heq := SlashInvariantForm.slash_action_eqn_SL'' (ModularForm.E hK3)
      (CongruenceSubgroup.mem_Gamma_one ModularGroup.S) τ
    rw [ModularGroup.denom_S] at heq
    change z ^ (-(2 * (m : ℤ) + 2)) * ModularForm.E hK3 (ModularGroup.S • τ) = _
    rw [heq, show (-(2 * (m : ℤ) + 2)) = -(K : ℤ) by omega, ← mul_assoc,
      zpow_neg, inv_mul_cancel₀ (zpow_ne_zero (K : ℤ) hz0), one_mul]
  rw [hF_E τ, ← hS_coe, hF_E (ModularGroup.S • τ),
    show 4 * (m : ℂ) + 4 = 2 * (K : ℂ) by dsimp [K]; push_cast; ring]
  calc (bernoulli K : ℂ) / (2 * (K : ℂ)) * (1 - ModularForm.E hK3 τ) -
        z ^ (-(2 * (m : ℤ) + 2)) *
          ((bernoulli K : ℂ) / (2 * (K : ℂ)) * (1 - ModularForm.E hK3 (ModularGroup.S • τ)))
      = (bernoulli K : ℂ) / (2 * (K : ℂ)) *
          (1 - z ^ (-(2 * (m : ℤ) + 2)) -
            (ModularForm.E hK3 τ -
              z ^ (-(2 * (m : ℤ) + 2)) * ModularForm.E hK3 (ModularGroup.S • τ))) := by ring
    _ = (bernoulli K : ℂ) / (2 * (K : ℂ)) * (1 - z ^ (-(2 * (m : ℤ) + 2))) := by
        rw [hS_mod, sub_self, sub_zero]

private lemma divisorLambertF_neg_odd_transform_unified (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF (-(2 * (m : ℂ) + 1)) z -
        z ^ (-(2 * (m : ℤ) + 2)) * divisorLambertF (-(2 * (m : ℂ) + 1)) (-1 / z) =
      (bernoulli (2 * m + 2) : ℂ) / (4 * (m : ℂ) + 4) * (1 - z ^ (-(2 * (m : ℤ) + 2))) +
        if m = 0 then 1 / (4 * Real.pi * Complex.I * z) else 0 := by
  split_ifs with hm0
  · subst hm0; simpa using divisorLambertF_neg_one_transform hz
  · rw [add_zero]
    exact divisorLambertF_neg_odd_of_pos_transform (Nat.one_le_iff_ne_zero.mpr hm0) hz

/-- **Negative-odd character Grosswald identity**: for any prime $p$, natural number $m \ge 0$, and
$z$ in the upper half-plane $\mathrm{Im}(z) > 0$,
$$(z p)^{-(2m+2)}\,\mathfrak{F}_{-(2m+1), \chi_1}\!\left(-\frac{1}{p^2 z}\right)
    - \mathfrak{F}_{-(2m+1), \chi_1}(z)
  = \frac{p - 1}{2}\,L(-(2m + 1), \chi_1)\,\bigl((z p)^{-(2m+2)} - 1\bigr).$$ -/
theorem grosswald_char_analogue_neg {p : ℕ} [Fact p.Prime] (m : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2)) *
        grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) (-1 / ((p : ℂ) ^ 2 * z)) -
      grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) z =
      ((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (-(2 * (m : ℂ) + 1)) *
        ((z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2)) - 1) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpz : 0 < ((p : ℂ) * z).im := im_natCast_mul_pos hp.pos hz
  have hp2z : 0 < ((p : ℂ) ^ 2 * z).im := im_natCast_sq_mul_pos hp.pos hz
  have hz' : 0 < (-1 / ((p : ℂ) ^ 2 * z)).im := im_neg_one_div_pos hp2z
  let w : ℂ := -(2 * (m : ℂ) + 1)
  have hp_neg_w : (p : ℂ) ^ (-w) = (p : ℂ) ^ (2 * m + 1) := by
    rw [show -w = ((2 * m + 1 : ℕ) : ℂ) by dsimp [w]; push_cast; ring, Complex.cpow_natCast]
  have hp_one_sub_w : (p : ℂ) ^ (1 - w) = (p : ℂ) ^ (2 * m + 2) := by
    rw [show 1 - w = ((2 * m + 2 : ℕ) : ℂ) by dsimp [w]; push_cast; ring, Complex.cpow_natCast]
  have harg1 : (p : ℂ) * (-1 / ((p : ℂ) ^ 2 * z)) = -1 / ((p : ℂ) * z) := by
    field_simp [hp0, hz0]
  have harg2 : (p : ℂ) ^ 2 * (-1 / ((p : ℂ) ^ 2 * z)) = -1 / z := by
    field_simp [hp0, hz0]
  have hzpow_nat : ∀ u : ℂ, u ^ (-(2 * (m : ℤ) + 2)) = (u ^ (2 * m + 2))⁻¹ := fun u ↦ by
    rw [show (-(2 * (m : ℤ) + 2)) = -((2 * m + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hcomb : (z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2)) *
        grosswaldCharSeries p w (-1 / ((p : ℂ) ^ 2 * z)) -
      grosswaldCharSeries p w z =
      -(divisorLambertF w z - z ^ (-(2 * (m : ℤ) + 2)) * divisorLambertF w (-1 / z)) +
        ((p : ℂ) + (p : ℂ) ^ (2 * m + 1)) *
          (divisorLambertF w ((p : ℂ) * z) -
            ((p : ℂ) * z) ^ (-(2 * (m : ℤ) + 2)) * divisorLambertF w (-1 / ((p : ℂ) * z))) -
        (p : ℂ) ^ (2 * m + 2) *
          (divisorLambertF w ((p : ℂ) ^ 2 * z) -
            ((p : ℂ) ^ 2 * z) ^ (-(2 * (m : ℤ) + 2)) *
              divisorLambertF w (-1 / ((p : ℂ) ^ 2 * z))) := by
    rw [grosswaldCharSeries_eq_linear_comb w hz', grosswaldCharSeries_eq_linear_comb w hz,
      hp_neg_w, hp_one_sub_w, harg1, harg2]
    simp only [hzpow_nat, mul_pow, ← pow_mul (p : ℂ) 2,
      show 2 * (2 * m + 2) = (2 * m + 2) + (2 * m + 2) by omega, pow_add (p : ℂ) (2 * m + 2)]
    field_simp [hp0, hz0]
    ring
  rw [show -(2 * (m : ℂ) + 1) = w from rfl, hcomb]
  dsimp only [w]
  rw [divisorLambertF_neg_odd_transform_unified m hz,
    divisorLambertF_neg_odd_transform_unified m hpz,
    divisorLambertF_neg_odd_transform_unified m hp2z, LFunction_trivChar_prime_neg_odd m]
  have hanomaly :
      -(if m = 0 then 1 / (4 * Real.pi * Complex.I * z) else 0) +
        ((p : ℂ) + (p : ℂ) ^ (2 * m + 1)) *
          (if m = 0 then 1 / (4 * Real.pi * Complex.I * ((p : ℂ) * z)) else 0) -
        (p : ℂ) ^ (2 * m + 2) *
          (if m = 0 then 1 / (4 * Real.pi * Complex.I * ((p : ℂ) ^ 2 * z)) else 0) = 0 := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [↓reduceIte, Nat.mul_zero, zero_add, pow_one]
      field_simp [hp0, hz0, hpi, Complex.I_ne_zero]
      ring
    · simp [hm0]
  have hmain :
      -((bernoulli (2 * m + 2) : ℂ) / (4 * (m : ℂ) + 4) * (1 - z ^ (-(2 * (m : ℤ) + 2)))) +
        ((p : ℂ) + (p : ℂ) ^ (2 * m + 1)) *
          ((bernoulli (2 * m + 2) : ℂ) / (4 * (m : ℂ) + 4) *
            (1 - ((p : ℂ) * z) ^ (-(2 * (m : ℤ) + 2)))) -
        (p : ℂ) ^ (2 * m + 2) *
          ((bernoulli (2 * m + 2) : ℂ) / (4 * (m : ℂ) + 4) *
            (1 - ((p : ℂ) ^ 2 * z) ^ (-(2 * (m : ℤ) + 2)))) =
      ((p : ℂ) - 1) / 2 *
        (((p : ℂ) ^ (2 * m + 1) - 1) * ((bernoulli (2 * m + 2) : ℂ) / (2 * (m : ℂ) + 2))) *
        ((z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2)) - 1) := by
    have hm_den : (2 * (m : ℂ) + 2) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h4m_eq : (4 * (m : ℂ) + 4) = 2 * (2 * (m : ℂ) + 2) := by ring
    simp only [hzpow_nat, mul_pow, ← pow_mul (p : ℂ) 2,
      show 2 * (2 * m + 2) = (2 * m + 2) + (2 * m + 2) by omega, pow_add (p : ℂ) (2 * m + 2),
      h4m_eq]
    rw [pow_succ (p : ℂ) (2 * m + 1)]
    field_simp [hp0, hz0, hm_den]
    ring
  linear_combination hmain + hanomaly

/-- Explicit Bernoulli-number form of `grosswald_char_analogue_neg` for any prime $p$, $m \ge 0$,
and $z$ with $\mathrm{Im}(z) > 0$. -/
theorem grosswald_char_analogue_neg_bernoulli {p : ℕ} [Fact p.Prime] (m : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    (z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2)) *
        grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) (-1 / ((p : ℂ) ^ 2 * z)) -
      grosswaldCharSeries p (-(2 * (m : ℂ) + 1)) z =
      ((p : ℂ) - 1) * ((p : ℂ) ^ (2 * m + 1) - 1) *
        ((bernoulli (2 * m + 2) : ℂ) / (4 * (m : ℂ) + 4)) *
        ((z * (p : ℂ)) ^ (-(2 * (m : ℤ) + 2)) - 1) := by
  rw [grosswald_char_analogue_neg m hz, LFunction_trivChar_prime_neg_odd m,
    show 4 * (m : ℂ) + 4 = 2 * (2 * (m : ℂ) + 2) by ring, div_mul_eq_div_div_swap]
  ring

/-! ### Section 4: Weight `1` (`k = 0`) derivative and logarithmic transformation -/

private lemma natCast_mul_complexSigma_neg_one (n : ℕ+) :
    ((n : ℕ) : ℂ) * ArithmeticFunction.complexSigma (-1) n =
      ArithmeticFunction.complexSigma (-(-1)) n := by
  rw [ArithmeticFunction.complexSigma_apply, ArithmeticFunction.complexSigma_apply, Finset.mul_sum]
  have hbij : (∑ d ∈ (n : ℕ).divisors, ((n : ℕ) : ℂ) * (d : ℂ) ^ (-1 : ℂ)) =
      ∑ d ∈ (n : ℕ).divisors, (((n : ℕ) / d : ℕ) : ℂ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hdn : d ∣ (n : ℕ) := Nat.dvd_of_mem_divisors hd
    rw [Complex.cpow_neg_one, ← div_eq_mul_inv, Nat.cast_div hdn hd0]
  rw [hbij]
  refine Finset.sum_bij (fun d _ ↦ (n : ℕ) / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), n.ne_zero⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) n.ne_zero, heq,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) n.ne_zero]
  · intro d hd
    exact ⟨(n : ℕ) / d,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), n.ne_zero⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) n.ne_zero⟩
  · intro d _
    rw [neg_neg, Complex.cpow_one]

private lemma convex_im_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp_all
  · have h1 : a * c < a * x.im := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y.im := mul_le_mul_of_nonneg_left hy.le hb
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ < a * x.im + b * y.im := add_lt_add_of_lt_of_le h1 h2

/-- On the upper half-plane $\mathrm{Im}(z) > 0$, `divisorLambertF 1` is complex differentiable
with derivative $2\pi i\,F_{-1}(z)$. -/
theorem hasDerivAt_divisorLambertF_one {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (divisorLambertF 1) (2 * Real.pi * Complex.I * divisorLambertF (-1) z) z := by
  let ε : ℝ := z.im / 2
  have hε : 0 < ε := half_pos hz
  let U : Set ℂ := {y : ℂ | ε < y.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_pre : IsPreconnected U := (convex_im_gt ε).isPreconnected
  have hzU : z ∈ U := half_lt_self hz
  let w₀ : ℂ := Complex.I * (ε : ℂ)
  have hw₀_im : w₀.im = ε := by simp [w₀]
  have hw₀_pos : 0 < w₀.im := hw₀_im ▸ hε
  let g : ℕ+ → ℂ → ℂ := fun n y ↦
    ArithmeticFunction.complexSigma (-1) n *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * y)
  let g' : ℕ+ → ℂ → ℂ := fun n y ↦
    2 * Real.pi * Complex.I *
      (ArithmeticFunction.complexSigma (-(-1)) n *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * y))
  let u : ℕ+ → ℝ := fun n ↦
    2 * Real.pi *
      ‖ArithmeticFunction.complexSigma (-(-1)) n *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * w₀)‖
  have hu : Summable u := (summable_divisorLambertF (-1) hw₀_pos).norm.mul_left (2 * Real.pi)
  have hg_deriv : ∀ n (y : ℂ), y ∈ U → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have hlin : HasDerivAt (fun y : ℂ ↦ (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ)) * y)
        (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ)) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ))
    have hexp := (hlin.cexp).const_mul (ArithmeticFunction.complexSigma (-1) n)
    refine hexp.congr_deriv ?_
    dsimp only [g']
    rw [← natCast_mul_complexSigma_neg_one n]
    ring
  have hg_bound : ∀ n (y : ℂ), y ∈ U → ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    have hy_gt : ε < y.im := hy
    have hexp_re : ∀ v : ℂ,
        (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * v).re = -2 * Real.pi * (n : ℝ) * v.im :=
      fun v ↦ by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℕ) : ℂ) * v =
            ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (Complex.I * v) by push_cast; ring,
          Complex.re_ofReal_mul, Complex.I_mul_re]
        ring
    have hexp_le : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * y)‖ ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) * w₀)‖ := by
      rw [Complex.norm_exp, Complex.norm_exp, hexp_re y, hexp_re w₀, hw₀_im,
        Real.exp_le_exp]
      have h2pi_n : 0 < 2 * Real.pi * (n : ℝ) :=
        mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr n.pos)
      have hmul_lt := mul_lt_mul_of_pos_left hy_gt h2pi_n
      linarith
    dsimp only [g', u]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)) (by positivity)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu hU_open hU_pre hg_deriv hg_bound hzU
    (summable_divisorLambertF 1 hz) hzU
  have hfun_eq : (fun y ↦ ∑' n : ℕ+, g n y) = divisorLambertF 1 := by
    ext y; rw [divisorLambertF_def]
  have hval_eq : (∑' n : ℕ+, g' n z) = 2 * Real.pi * Complex.I * divisorLambertF (-1) z := by
    dsimp only [g']
    rw [tsum_mul_left, divisorLambertF_def]
  rwa [hfun_eq, hval_eq] at htsum

private lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.im) :
    -Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simpa using hz

/-- **Logarithmic $S$-transformation of $F_1(z)$**: for every $z$ in the upper half-plane
$\mathrm{Im}(z) > 0$,
$$F_1\!\left(-\frac{1}{z}\right) - F_1(z)
  = -\frac{\pi i}{12}\,\left(z + \frac{1}{z}\right) - \frac{1}{2}\,\log(-i z).$$ -/
theorem divisorLambertF_one_neg_inv_sub {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF 1 (-1 / z) - divisorLambertF 1 z =
      -(Real.pi * Complex.I / 12) * (z + 1 / z) - (1 / 2 : ℂ) * Complex.log (-Complex.I * z) := by
  let S : Set ℂ := {w : ℂ | 0 < w.im}
  let Φ : ℂ → ℂ := fun w ↦
    (divisorLambertF 1 (-1 / w) - divisorLambertF 1 w) -
      (-(Real.pi * Complex.I / 12) * (w + 1 / w) -
        (1 / 2 : ℂ) * Complex.log (-Complex.I * w))
  have hΦ_deriv : ∀ w ∈ S, HasFDerivWithinAt Φ (0 : ℂ →L[ℂ] ℂ) S w := by
    intro w hw
    have hw_im : 0 < w.im := hw
    have hw0 : w ≠ 0 := ne_zero_of_im_pos hw_im
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hinv : HasDerivAt (fun u : ℂ ↦ -1 / u) (w ^ (-2 : ℤ)) w := by
      have h1 : (fun u : ℂ ↦ -1 / u) = fun u ↦ -u⁻¹ := by ext u; ring
      have h2 : w ^ (-2 : ℤ) = -(-(w ^ 2)⁻¹) := by
        rw [neg_neg, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      rw [h1, h2]
      exact (hasDerivAt_inv hw0).neg
    have hF_inv : HasDerivAt (fun u : ℂ ↦ divisorLambertF 1 (-1 / u))
        ((2 * Real.pi * Complex.I * divisorLambertF (-1) (-1 / w)) * w ^ (-2 : ℤ)) w :=
      (hasDerivAt_divisorLambertF_one (im_neg_one_div_pos hw_im)).comp w hinv
    have hF_id := hasDerivAt_divisorLambertF_one hw_im
    have hlin : HasDerivAt (fun u : ℂ ↦ -(Real.pi * Complex.I / 12) * (u + 1 / u))
        (-(Real.pi * Complex.I / 12) * (1 - w ^ (-2 : ℤ))) w := by
      have h_inv1 : HasDerivAt (fun u : ℂ ↦ 1 / u) (-(w ^ (-2 : ℤ))) w := by
        have h1 : (fun u : ℂ ↦ 1 / u) = Inv.inv := by ext u; simp [one_div]
        have h2 : -(w ^ (-2 : ℤ)) = -(w ^ 2)⁻¹ := by
          rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        rw [h1, h2]
        exact hasDerivAt_inv hw0
      have hsum := (hasDerivAt_id' w).fun_add h_inv1
      rw [← sub_eq_add_neg] at hsum
      exact hsum.const_mul (-(Real.pi * Complex.I / 12))
    have hlog : HasDerivAt (fun u : ℂ ↦ (1 / 2 : ℂ) * Complex.log (-Complex.I * u))
        ((1 / 2 : ℂ) * ((-Complex.I) / (-Complex.I * w))) w := by
      have hmul : HasDerivAt (fun u : ℂ ↦ -Complex.I * u) (-Complex.I) w := by
        simpa using (hasDerivAt_id w).const_mul (-Complex.I)
      exact (hmul.clog (neg_I_mul_mem_slitPlane hw_im)).const_mul (1 / 2 : ℂ)
    have hΦ_d : HasDerivAt Φ
        (((2 * Real.pi * Complex.I * divisorLambertF (-1) (-1 / w)) * w ^ (-2 : ℤ) -
          2 * Real.pi * Complex.I * divisorLambertF (-1) w) -
        (-(Real.pi * Complex.I / 12) * (1 - w ^ (-2 : ℤ)) -
          (1 / 2 : ℂ) * (-Complex.I / (-Complex.I * w)))) w :=
      (hF_inv.fun_sub hF_id).fun_sub (hlin.fun_sub hlog)
    have hzero : ((2 * Real.pi * Complex.I * divisorLambertF (-1) (-1 / w)) * w ^ (-2 : ℤ) -
          2 * Real.pi * Complex.I * divisorLambertF (-1) w) -
        (-(Real.pi * Complex.I / 12) * (1 - w ^ (-2 : ℤ)) -
          (1 / 2 : ℂ) * (-Complex.I / (-Complex.I * w))) = 0 := by
      have htr := divisorLambertF_neg_one_transform hw_im
      have hb2 : (bernoulli 2 : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
      rw [hb2] at htr
      have hdiff : divisorLambertF (-1) (-1 / w) * w ^ (-2 : ℤ) - divisorLambertF (-1) w =
          -((1 / 6 : ℂ) / 4 * (1 - w ^ (-2 : ℤ)) + 1 / (4 * Real.pi * Complex.I * w)) := by
        linear_combination -htr
      calc ((2 * Real.pi * Complex.I * divisorLambertF (-1) (-1 / w)) * w ^ (-2 : ℤ) -
              2 * Real.pi * Complex.I * divisorLambertF (-1) w) -
            (-(Real.pi * Complex.I / 12) * (1 - w ^ (-2 : ℤ)) -
              (1 / 2 : ℂ) * (-Complex.I / (-Complex.I * w)))
          = 2 * Real.pi * Complex.I *
              (divisorLambertF (-1) (-1 / w) * w ^ (-2 : ℤ) - divisorLambertF (-1) w) -
            (-(Real.pi * Complex.I / 12) * (1 - w ^ (-2 : ℤ)) -
              (1 / 2 : ℂ) * (-Complex.I / (-Complex.I * w))) := by ring
        _ = 0 := by
            rw [hdiff]
            field_simp [hw0, hpi, Complex.I_ne_zero]
            ring
    rw [hzero] at hΦ_d
    have hclm0 : ContinuousLinearMap.toSpanSingleton ℂ (0 : ℂ) = 0 := by ext; simp
    exact (hclm0 ▸ hΦ_d.hasFDerivAt).hasFDerivWithinAt
  have hI_mem : Complex.I ∈ S := by simp [S]
  have hz_mem : z ∈ S := hz
  have hdist := (convex_im_gt 0).norm_image_sub_le_of_norm_hasFDerivWithin_le hΦ_deriv
    (C := 0) (fun _ _ ↦ by simp) hI_mem hz_mem
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdist
  have hΦ_I : Φ Complex.I = 0 := by
    have hnegI : -1 / Complex.I = Complex.I := by
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]
    have hsumI : Complex.I + 1 / Complex.I = 0 := by
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hmulI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    dsimp only [Φ]
    rw [hnegI, hsumI, hmulI]
    simp
  rw [hΦ_I] at hdist
  exact sub_eq_zero.mp hdist

/-- **Weight-$1$ character Grosswald identity**: for every prime $p$ and $z$ in the upper
half-plane $\mathrm{Im}(z) > 0$,
$$\mathfrak{F}_{1, \chi_1}\!\left(-\frac{1}{p^2 z}\right) - \mathfrak{F}_{1, \chi_1}(z)
  = \frac{(p - 1)^2}{2 p}\,\log(-i p z).$$ -/
theorem grosswaldCharSeries_one_neg_inv_sub {p : ℕ} [Fact p.Prime] {z : ℂ} (hz : 0 < z.im) :
    grosswaldCharSeries p 1 (-1 / ((p : ℂ) ^ 2 * z)) - grosswaldCharSeries p 1 z =
      ((p : ℂ) - 1) ^ 2 / (2 * (p : ℂ)) * Complex.log (-Complex.I * (p : ℂ) * z) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hpz : 0 < ((p : ℂ) * z).im := im_natCast_mul_pos hp.pos hz
  have hp2z : 0 < ((p : ℂ) ^ 2 * z).im := im_natCast_sq_mul_pos hp.pos hz
  have hz' : 0 < (-1 / ((p : ℂ) ^ 2 * z)).im := im_neg_one_div_pos hp2z
  have harg1 : (p : ℂ) * (-1 / ((p : ℂ) ^ 2 * z)) = -1 / ((p : ℂ) * z) := by
    field_simp [hp0, hz0]
  have harg2 : (p : ℂ) ^ 2 * (-1 / ((p : ℂ) ^ 2 * z)) = -1 / z := by
    field_simp [hp0, hz0]
  rw [grosswaldCharSeries_eq_linear_comb 1 hz', grosswaldCharSeries_eq_linear_comb 1 hz,
    sub_self, Complex.cpow_zero, Complex.cpow_neg_one, one_mul, one_mul, harg1, harg2]
  have hpair :
      (divisorLambertF 1 (-1 / ((p : ℂ) ^ 2 * z)) -
          ((p : ℂ) + (p : ℂ)⁻¹) * divisorLambertF 1 (-1 / ((p : ℂ) * z)) +
          divisorLambertF 1 (-1 / z)) -
        (divisorLambertF 1 z -
          ((p : ℂ) + (p : ℂ)⁻¹) * divisorLambertF 1 ((p : ℂ) * z) +
          divisorLambertF 1 ((p : ℂ) ^ 2 * z)) =
      (divisorLambertF 1 (-1 / ((p : ℂ) ^ 2 * z)) - divisorLambertF 1 ((p : ℂ) ^ 2 * z)) -
        ((p : ℂ) + (p : ℂ)⁻¹) *
          (divisorLambertF 1 (-1 / ((p : ℂ) * z)) - divisorLambertF 1 ((p : ℂ) * z)) +
        (divisorLambertF 1 (-1 / z) - divisorLambertF 1 z) := by ring
  rw [hpair, divisorLambertF_one_neg_inv_sub hp2z, divisorLambertF_one_neg_inv_sub hpz,
    divisorLambertF_one_neg_inv_sub hz]
  have hlog1 : Complex.log (-Complex.I * ((p : ℂ) ^ 2 * z)) =
      (Real.log p : ℂ) + Complex.log (-Complex.I * (p : ℂ) * z) := by
    rw [show -Complex.I * ((p : ℂ) ^ 2 * z) = ((p : ℝ) : ℂ) * (-Complex.I * (p : ℂ) * z) by
      push_cast; ring]
    exact Complex.log_ofReal_mul hp_pos
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hp0) hz0)
  have hlog2 : Complex.log (-Complex.I * (p : ℂ) * z) =
      (Real.log p : ℂ) + Complex.log (-Complex.I * z) := by
    rw [show -Complex.I * (p : ℂ) * z = ((p : ℝ) : ℂ) * (-Complex.I * z) by push_cast; ring]
    exact Complex.log_ofReal_mul hp_pos (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz0)
  rw [hlog1, show -Complex.I * ((p : ℂ) * z) = -Complex.I * (p : ℂ) * z by ring,
    show Complex.log (-Complex.I * z) =
      Complex.log (-Complex.I * (p : ℂ) * z) - (Real.log p : ℂ) by linear_combination -hlog2]
  field_simp [hp0, hz0]
  ring

end Papers.arxiv_2112_09322
