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

public import Papers.arxiv_2107_07245.KroneckerContour
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Kronecker's First Limit Formula via the Residue Theorem

Fourier expansion of the horizontal cotangent integrals, upper half-plane residue evaluation,
and proof of Kronecker's first limit formula (Proposition 3.1, `\label{kronecker}`) from
Fernando Chamizo, *A simple evaluation of a theta value and the Kronecker limit formula*
(`arXiv:2107.07245`, July 2021), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_07245.kronecker_L1`: evaluation of the first limit
  `L₁ = lim_{s → 1⁺} (√D / (4π)) (ζ(s, Q) + 2 ζ(2s - 1) f(s)) = -log ‖η(z_Q)‖²`.
* `Papers.arxiv_2107_07245.kroneckerLimitFormula`: Kronecker's first limit formula
  (Proposition 3.1, `\label{kronecker}`).

## Source correspondence

* `main.tex` (`arXiv:2107.07245`), Section 3:
  * Lines 297–333: `kronecker_L1`.
  * Proposition 3.1 (`\label{kronecker}`, lines 208–224): `kroneckerLimitFormula`.
-/

@[expose] public section

namespace Papers.arxiv_2107_07245

open Complex Real MeasureTheory Filter Topology Set
open scoped BigOperators UpperHalfPlane Interval ComplexConjugate

/-! ### Geometric series expansion of `i cot w - 1` and double-sum exchange -/

private lemma hasSum_I_mul_cot_sub_one {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℕ ↦ 2 * Complex.exp (2 * I * (k + 1 : ℂ) * w))
      (I * Complex.cot w - 1) := by
  set q : ℂ := Complex.exp (2 * I * w)
  have hq_norm : ‖q‖ < 1 := by
    have hre : (2 * I * w).re = -2 * w.im := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2]
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    linarith
  have hq1 : 1 - q ≠ 0 := by
    intro h0
    have hge : 1 - ‖q‖ ≤ ‖1 - q‖ := by simpa using norm_sub_norm_le (1 : ℂ) q
    rw [h0, norm_zero] at hge
    linarith
  have hcot_eq : I * Complex.cot w - 1 = 2 * q / (1 - q) := by
    set u : ℂ := Complex.exp (w * I)
    have hu : u ≠ 0 := Complex.exp_ne_zero _
    have hu2 : u ^ 2 = q := by
      dsimp [u, q]; rw [sq, ← Complex.exp_add]; congr 1; ring
    have huneg : Complex.exp (-w * I) = u⁻¹ := by
      dsimp [u]; rw [neg_mul, Complex.exp_neg]
    rw [Complex.cot_eq_cos_div_sin, Complex.cos, Complex.sin, huneg]
    change I * ((u + u⁻¹) / 2 / ((u⁻¹ - u) * I / 2)) - 1 = 2 * q / (1 - q)
    have hsub : u⁻¹ - u ≠ 0 := by
      intro h0
      have hu_eq : u⁻¹ = u := sub_eq_zero.mp h0
      have hu2_1 : u ^ 2 = 1 := by
        calc u ^ 2 = u * u := sq u
        _ = u * u⁻¹ := by rw [hu_eq]
        _ = 1 := mul_inv_cancel₀ hu
      rw [hu2] at hu2_1
      exact hq1 (sub_eq_zero.mpr hu2_1.symm)
    rw [← hu2]
    have h1u2 : 1 - u ^ 2 ≠ 0 := by rwa [hu2]
    field_simp [hu, hsub, I_ne_zero, h1u2]
    ring
  rw [hcot_eq, div_eq_mul_inv]
  refine ((hasSum_geometric_of_norm_lt_one hq_norm).mul_left (2 * q)).congr_fun fun k ↦ ?_
  dsimp [q]
  rw [← Complex.exp_nat_mul]
  calc
    2 * Complex.exp (2 * I * ((k : ℂ) + 1) * w)
        = 2 * Complex.exp (2 * I * w + (k : ℂ) * (2 * I * w)) := by congr 2; ring
    _ = 2 * (Complex.exp (2 * I * w) * Complex.exp ((k : ℂ) * (2 * I * w))) := by
        rw [Complex.exp_add]
    _ = 2 * Complex.exp (2 * I * w) * Complex.exp ((k : ℂ) * (2 * I * w)) := by ring

private lemma norm_exp_two_pi_I_mul_add_im (M : ℕ) (x ε : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I))‖ =
      Real.exp (-2 * Real.pi * (M : ℝ) * ε) := by
  rw [Complex.norm_exp]
  congr 1
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2]
  simp only [add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    natCast_re, natCast_im]
  ring

private lemma integrable_kroneckerG_mul_exp_add_im {Q : TauCeti.BinaryQuadraticForm ℝ}
    (ha : 0 < Q.a) (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) (M : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    Integrable (fun x : ℝ ↦
      2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I))) := by
  have hG := integrable_kroneckerG_add_im ha hD hs (y := ε) (by rwa [abs_of_pos hε0])
  have hcont : Continuous (fun x : ℝ ↦
      2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I))) := by
    refine (continuous_const.mul ?_).mul (by fun_prop)
    refine (differentiableOn_kroneckerG ha hD s).continuousOn.comp_continuous (by fun_prop)
      fun x ↦ ?_
    simpa [abs_of_pos hε0] using hε
  refine (hG.norm.const_mul (2 * Real.exp (-2 * Real.pi * (M : ℝ) * ε))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_exp_two_pi_I_mul_add_im]
  linarith [mul_nonneg
    (mul_nonneg zero_le_two (norm_nonneg (kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I))))
    (Real.exp_nonneg (-2 * Real.pi * (M : ℝ) * ε))]

private lemma integral_cot_term_eq_tsum {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {s : ℝ} (hs : 1 < s) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    (∫ x : ℝ, kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        (I * Complex.cot (Real.pi * (n + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) - 1)) =
      ∑' k : ℕ, ∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) := by
  let f : ℕ → ℝ → ℂ := fun k x ↦ 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
    Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I))
  have hpoint (x : ℝ) :
      kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
          (I * Complex.cot (Real.pi * (n + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) - 1) =
        ∑' k : ℕ, f k x := by
    have hw_im : 0 < (Real.pi * (n + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)).im := by
      have hn1 : (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hn1]
      simp only [add_im, mul_im, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      push_cast
      have hpin : 0 < Real.pi * ((n : ℝ) + 1) := by positivity
      nlinarith [hpin, hε0]
    have hs_cot := (hasSum_I_mul_cot_sub_one hw_im).mul_left
      (kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I))
    rw [← hs_cot.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]
    have hexp :
        Complex.exp (2 * I * (k + 1 : ℂ) *
          (Real.pi * (n + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I))) =
        Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) *
          ((x : ℂ) + (ε : ℂ) * I)) := by
      congr 1; ring
    rw [hexp]
    ring
  simp_rw [hpoint]
  obtain ⟨K, _, hK⟩ := exists_norm_kroneckerG_le ha hD hε
  set r : ℝ := Real.exp (-2 * Real.pi * ε)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (f k) volume := fun k ↦ by
    have h1 := integrable_kroneckerG_mul_exp_add_im ha hD hs ((n + 1) * (k + 1)) hε0 hε
    refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [f]
    have hexp :
        Complex.exp (2 * Real.pi * I * (((n + 1) * (k + 1) : ℕ) : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) =
        Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) := by
      congr 1; push_cast; ring
    rw [hexp]
  have hnorm_le (k : ℕ) (x : ℝ) :
      ‖f k x‖ ≤ (2 * K ^ s * r ^ (n + 1) * r ^ k) * (1 + x ^ 2) ^ (-s) := by
    dsimp [f]
    have hnorm_exp :
        ‖Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I))‖ =
          r ^ ((n + 1) * (k + 1)) := by
      have harg : 2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I) =
          2 * Real.pi * I * (((n + 1) * (k + 1) : ℕ) : ℂ) * ((x : ℂ) + (ε : ℂ) * I) := by
        push_cast; ring
      rw [harg, norm_exp_two_pi_I_mul_add_im]
      dsimp [r]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hpow_le : r ^ ((n + 1) * (k + 1)) ≤ r ^ (n + 1) * r ^ k := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hr0 hr1.le (by nlinarith)
    have hG := hK hs.le (z := (x : ℂ) + (ε : ℂ) * I)
      (by simp [abs_of_pos hε0])
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero] at hG
    rw [norm_mul, norm_mul, Complex.norm_ofNat, hnorm_exp]
    calc
      2 * ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ * r ^ ((n + 1) * (k + 1))
          ≤ 2 * (K ^ s * (1 + x ^ 2) ^ (-s)) * (r ^ (n + 1) * r ^ k) := by gcongr
      _ = (2 * K ^ s * r ^ (n + 1) * r ^ k) * (1 + x ^ 2) ^ (-s) := by ring
  have hsum_lint : (∑' k : ℕ, ∫⁻ x : ℝ, ‖f k x‖ₑ) ≠ ⊤ := by
    set C₀ : ℝ := 2 * K ^ s * r ^ (n + 1) * ∫ x : ℝ, (1 + x ^ 2) ^ (-s)
    have hC₀ : 0 ≤ C₀ := by
      dsimp [C₀]
      exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (by positivity) _)
    have hsum_real : Summable (fun k : ℕ ↦ C₀ * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C₀
    have hterm_lint (k : ℕ) : (∫⁻ x : ℝ, ‖f k x‖ₑ) ≤ ENNReal.ofReal (C₀ * r ^ k) := by
      have hint_fk : Integrable (fun x : ℝ ↦ ‖f k x‖) :=
        ((integrable_one_add_sq_neg_rpow (s := s) (by linarith)).const_mul _).mono'
          (hmeas k).norm (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact hnorm_le k x)
      have hlint_eq : (∫⁻ x : ℝ, ‖f k x‖ₑ) = ENNReal.ofReal (∫ x : ℝ, ‖f k x‖) := by
        simp_rw [← ofReal_norm]
        exact (ofReal_integral_eq_lintegral_ofReal hint_fk
          (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
      rw [hlint_eq]
      apply ENNReal.ofReal_le_ofReal
      have hle_int := MeasureTheory.integral_mono hint_fk
        ((integrable_one_add_sq_neg_rpow (s := s) (by linarith)).const_mul _) (hnorm_le k)
      rw [MeasureTheory.integral_const_mul] at hle_int
      calc
        ∫ x : ℝ, ‖f k x‖ ≤ (2 * K ^ s * r ^ (n + 1) * r ^ k) * ∫ x : ℝ, (1 + x ^ 2) ^ (-s) :=
          hle_int
        _ = C₀ * r ^ k := by dsimp [C₀]; ring
    have hle_sum : (∑' k : ℕ, ∫⁻ x : ℝ, ‖f k x‖ₑ) ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * r ^ k) :=
      tsum_le_tsum hterm_lint
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC₀ (pow_nonneg hr0 k)) hsum_real]
      at hle_sum
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_sum
  exact MeasureTheory.integral_tsum hmeas hsum_lint

/-! ### Passing `s → 1⁺` under the double sum and horizontal integral -/

private lemma integral_one_add_sq_inv :
    (∫ x : ℝ, (1 + x ^ 2) ^ (-1 : ℝ)) = Real.pi := by
  simp_rw [Real.rpow_neg_one]
  exact integral_univ_inv_one_add_sq

private lemma tendsto_kronecker_double_sum_nhdsGT_one
    {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a) (hD : 0 < -Q.discrim)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    Tendsto
      (fun s : ℝ ↦
        epsteinZeta Q s - 2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) +
          2 * riemannZeta (2 * s - 1) * (kroneckerF Q s : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑' p : ℕ × ℕ,
        (p.1 + 1 : ℂ)⁻¹ *
          ∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
            Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I)))) := by
  obtain ⟨K, hK2, hK⟩ := exists_norm_kroneckerG_le ha hD hε
  have hK1 : 1 ≤ K := by linarith
  set r : ℝ := Real.exp (-2 * Real.pi * ε)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let term : ℝ → ℕ × ℕ → ℂ := fun s p ↦
    ((p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))) *
      ∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
          ((x : ℂ) + (ε : ℂ) * I))
  let dom : ℕ × ℕ → ℝ := fun p ↦ (2 * K ^ (2 : ℝ) * Real.pi * r) * (r ^ p.1 * r ^ p.2)
  have hdom_sum : Summable dom := by
    have hs1 := summable_geometric_of_lt_one hr0 hr1
    exact (hs1.mul_of_nonneg hs1 (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)).mul_left _
  have hbound_unif : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ∀ p : ℕ × ℕ, ‖term s p‖ ≤ dom p := by
    have hmem : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT one_lt_two
    filter_upwards [hmem] with s hs p
    have hs1 : 1 ≤ s := hs.1.le
    have hs2 : s ≤ 2 := hs.2.le
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hpow_n : ‖((p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1)))‖ ≤ 1 := by
      rw [show (p.1 + 1 : ℂ) = (((p.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-(2 * (s : ℂ) - 1)).re = -(2 * s - 1) := by simp
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hint_le :
        ‖∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
          Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
            ((x : ℂ) + (ε : ℂ) * I))‖ ≤
        (2 * K ^ (2 : ℝ) * r * r ^ p.1 * r ^ p.2) * Real.pi := by
      calc
        ‖∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
            Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I))‖
            ≤ ∫ x : ℝ, ‖2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
                Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I))‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * K ^ (2 : ℝ) * r * r ^ p.1 * r ^ p.2) * (1 + x ^ 2) ^ (-1 : ℝ) := by
              refine MeasureTheory.integral_mono
                ((integrable_kroneckerG_mul_exp_add_im ha hD hs.1
                  ((p.1 + 1) * (p.2 + 1)) hε0 hε).congr
                  (Eventually.of_forall fun x ↦ by
                    dsimp only
                    have hexp :
                        Complex.exp (2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) *
                          ((x : ℂ) + (ε : ℂ) * I)) =
                        Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                          ((x : ℂ) + (ε : ℂ) * I)) := by
                      congr 1; push_cast; ring
                    rw [hexp])).norm
                ((integrable_one_add_sq_neg_rpow (by norm_num)).const_mul _) fun x ↦ ?_
              have hG := hK hs1 (z := (x : ℂ) + (ε : ℂ) * I) (by simp [abs_of_pos hε0])
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero] at hG
              have hKs : K ^ s ≤ K ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hs2
              have hxs : (1 + x ^ 2) ^ (-s) ≤ (1 + x ^ 2) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith)
              have hexp_norm :
                  ‖Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                    ((x : ℂ) + (ε : ℂ) * I))‖ = r ^ ((p.1 + 1) * (p.2 + 1)) := by
                have harg : 2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                    ((x : ℂ) + (ε : ℂ) * I) =
                    2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) *
                      ((x : ℂ) + (ε : ℂ) * I) := by
                  push_cast; ring
                rw [harg, norm_exp_two_pi_I_mul_add_im]
                dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              have hpow_le : r ^ ((p.1 + 1) * (p.2 + 1)) ≤ r * r ^ p.1 * r ^ p.2 := by
                rw [← pow_succ', ← pow_add]
                exact pow_le_pow_of_le_one hr0 hr1.le (by nlinarith)
              rw [norm_mul, norm_mul, Complex.norm_ofNat, hexp_norm]
              calc
                2 * ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ * r ^ ((p.1 + 1) * (p.2 + 1))
                    ≤ 2 * (K ^ (2 : ℝ) * (1 + x ^ 2) ^ (-1 : ℝ)) * (r * r ^ p.1 * r ^ p.2) := by
                      have hG' : ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ ≤
                          K ^ (2 : ℝ) * (1 + x ^ 2) ^ (-1 : ℝ) :=
                        hG.trans (mul_le_mul hKs hxs
                          (Real.rpow_nonneg (by positivity) _) (by positivity))
                      gcongr
                _ = (2 * K ^ (2 : ℝ) * r * r ^ p.1 * r ^ p.2) * (1 + x ^ 2) ^ (-1 : ℝ) := by ring
        _ = (2 * K ^ (2 : ℝ) * r * r ^ p.1 * r ^ p.2) * Real.pi := by
              rw [MeasureTheory.integral_const_mul, integral_one_add_sq_inv]
    dsimp [term, dom]
    rw [norm_mul]
    calc
      ‖(p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))‖ *
            ‖∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
              Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                ((x : ℂ) + (ε : ℂ) * I))‖
          ≤ 1 * ((2 * K ^ (2 : ℝ) * r * r ^ p.1 * r ^ p.2) * Real.pi) :=
            mul_le_mul hpow_n hint_le (norm_nonneg _) zero_le_one
      _ = (2 * K ^ (2 : ℝ) * Real.pi * r) * (r ^ p.1 * r ^ p.2) := by ring
  have hpoint_tend (p : ℕ × ℕ) : Tendsto (fun s : ℝ ↦ term s p) (𝓝[>] (1 : ℝ)) (𝓝 (term 1 p)) := by
    have hpow_tend :
        Tendsto (fun s : ℝ ↦ ((p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1)))) (𝓝[>] (1 : ℝ))
          (𝓝 ((p.1 + 1 : ℂ) ^ (-(2 * (1 : ℂ) - 1)))) := by
      have hn_ne : (p.1 + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero p.1
      have hcont : Continuous (fun s : ℝ ↦ ((p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1)))) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)
      exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hint_tend :
        Tendsto (fun s : ℝ ↦ ∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
            Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I)))
          (𝓝[>] (1 : ℝ))
          (𝓝 (∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
            Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I)))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun x : ℝ ↦ (2 * K ^ (2 : ℝ)) * (1 + x ^ 2) ^ (-1 : ℝ)) ?_ ?_
        ((integrable_one_add_sq_neg_rpow (by norm_num)).const_mul _) ?_
      · filter_upwards [Ioo_mem_nhdsGT one_lt_two] with s hs
        exact ((integrable_kroneckerG_mul_exp_add_im ha hD hs.1
          ((p.1 + 1) * (p.2 + 1)) hε0 hε).congr
          (Eventually.of_forall fun x ↦ by
            dsimp only
            have hexp :
                Complex.exp (2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I)) =
                Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I)) := by
              congr 1; push_cast; ring
            rw [hexp])).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT one_lt_two] with s hs
        filter_upwards with x
        have hG := hK hs.1.le (z := (x : ℂ) + (ε : ℂ) * I) (by simp [abs_of_pos hε0])
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero] at hG
        have hKs : K ^ s ≤ K ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hs.2.le
        have hxs : (1 + x ^ 2) ^ (-s) ≤ (1 + x ^ 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith [hs.1])
        have hexp_le :
            ‖Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I))‖ ≤ 1 := by
          have harg : 2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * ((x : ℂ) + (ε : ℂ) * I) =
              2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) * ((x : ℂ) + (ε : ℂ) * I) := by
            push_cast; ring
          rw [harg, norm_exp_two_pi_I_mul_add_im, Real.exp_le_one_iff]
          have : 0 ≤ 2 * Real.pi * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * ε := by positivity
          linarith
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc
          2 * ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ *
                ‖Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I))‖
              ≤ 2 * (K ^ (2 : ℝ) * (1 + x ^ 2) ^ (-1 : ℝ)) * 1 := by
                have hG' : ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ ≤
                    K ^ (2 : ℝ) * (1 + x ^ 2) ^ (-1 : ℝ) :=
                  hG.trans (mul_le_mul hKs hxs (Real.rpow_nonneg (by positivity) _) (by positivity))
                gcongr
          _ = (2 * K ^ (2 : ℝ)) * (1 + x ^ 2) ^ (-1 : ℝ) := by ring
      · filter_upwards with x
        have hopen : IsOpen {z : ℂ | |z.im| < ((formRoot Q ha hD : ℂ)).im} :=
          isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
        have hz_mem : ((x : ℂ) + (ε : ℂ) * I) ∈ {z : ℂ | |z.im| < ((formRoot Q ha hD : ℂ)).im} := by
          simpa [abs_of_pos hε0] using hε
        have hq1_ne : (Q.a : ℂ) * ((x : ℂ) + (ε : ℂ) * I) ^ 2 +
            (Q.b : ℂ) * ((x : ℂ) + (ε : ℂ) * I) + (Q.c : ℂ) ≠ 0 :=
          Complex.slitPlane_ne_zero (quad_pos_mem_slitPlane ha hD hz_mem)
        have hq2_ne : (Q.a : ℂ) * ((x : ℂ) + (ε : ℂ) * I) ^ 2 -
            (Q.b : ℂ) * ((x : ℂ) + (ε : ℂ) * I) + (Q.c : ℂ) ≠ 0 :=
          Complex.slitPlane_ne_zero (quad_neg_mem_slitPlane ha hD hz_mem)
        have hcontG : Continuous (fun s : ℝ ↦ kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)) := by
          simp only [kroneckerG_def]
          exact (Continuous.const_cpow (by fun_prop) (Or.inl hq1_ne)).add
            (Continuous.const_cpow (by fun_prop) (Or.inl hq2_ne))
        have hcont_all : Continuous (fun s : ℝ ↦ 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
            Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I))) :=
          (continuous_const.mul hcontG).mul continuous_const
        exact (hcont_all.tendsto 1).mono_left nhdsWithin_le_nhds
    exact hpow_tend.mul hint_tend
  have htsum_tend := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (1 : ℝ))
    hdom_sum hpoint_tend hbound_unif
  have hlim_simp : (∑' p : ℕ × ℕ, term 1 p) =
      ∑' p : ℕ × ℕ, (p.1 + 1 : ℂ)⁻¹ *
        ∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
          Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
            ((x : ℂ) + (ε : ℂ) * I)) := by
    refine tsum_congr fun p ↦ ?_
    dsimp [term]
    congr 1
    rw [show -(2 * (1 : ℂ) - 1) = (-1 : ℂ) by ring, Complex.cpow_neg_one]
  rw [hlim_simp] at htsum_tend
  refine htsum_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [kronecker_cotangent_sum Q ha hD hs hε0 hε]
  simp_rw [integral_cot_term_eq_tsum ha hD hs _ hε0 hε]
  have hsummable_prod : Summable (term s) := by
    let domS : ℕ × ℕ → ℝ := fun p ↦ (2 * K ^ s * Real.pi * r) * (r ^ p.1 * r ^ p.2)
    have hdomS : Summable domS := by
      have hs1 := summable_geometric_of_lt_one hr0 hr1
      exact (hs1.mul_of_nonneg hs1 (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)).mul_left _
    refine hdomS.of_norm_bounded fun p ↦ ?_
    have hn_pos : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hpow_n : ‖((p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1)))‖ ≤ 1 := by
      rw [show (p.1 + 1 : ℂ) = (((p.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-(2 * (s : ℂ) - 1)).re = -(2 * s - 1) := by simp
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hint_le :
        ‖∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
          Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
            ((x : ℂ) + (ε : ℂ) * I))‖ ≤
        (2 * K ^ s * r * r ^ p.1 * r ^ p.2) * Real.pi := by
      calc
        ‖∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
            Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
              ((x : ℂ) + (ε : ℂ) * I))‖
            ≤ ∫ x : ℝ, ‖2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
                Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I))‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * K ^ s * r * r ^ p.1 * r ^ p.2) * (1 + x ^ 2) ^ (-1 : ℝ) := by
              refine MeasureTheory.integral_mono
                ((integrable_kroneckerG_mul_exp_add_im ha hD hs
                  ((p.1 + 1) * (p.2 + 1)) hε0 hε).congr
                  (Eventually.of_forall fun x ↦ by
                    dsimp only
                    have hexp :
                        Complex.exp (2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) *
                          ((x : ℂ) + (ε : ℂ) * I)) =
                        Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                          ((x : ℂ) + (ε : ℂ) * I)) := by
                      congr 1; push_cast; ring
                    rw [hexp])).norm
                ((integrable_one_add_sq_neg_rpow (by norm_num)).const_mul _) fun x ↦ ?_
              have hG := hK hs.le (z := (x : ℂ) + (ε : ℂ) * I) (by simp [abs_of_pos hε0])
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero] at hG
              have hxs : (1 + x ^ 2) ^ (-s) ≤ (1 + x ^ 2) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg x]) (by linarith)
              have hexp_norm :
                  ‖Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                    ((x : ℂ) + (ε : ℂ) * I))‖ = r ^ ((p.1 + 1) * (p.2 + 1)) := by
                have harg : 2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                    ((x : ℂ) + (ε : ℂ) * I) =
                    2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) *
                      ((x : ℂ) + (ε : ℂ) * I) := by
                  push_cast; ring
                rw [harg, norm_exp_two_pi_I_mul_add_im]
                dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              have hpow_le : r ^ ((p.1 + 1) * (p.2 + 1)) ≤ r * r ^ p.1 * r ^ p.2 := by
                rw [← pow_succ', ← pow_add]
                exact pow_le_pow_of_le_one hr0 hr1.le (by nlinarith)
              rw [norm_mul, norm_mul, Complex.norm_ofNat, hexp_norm]
              calc
                2 * ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ * r ^ ((p.1 + 1) * (p.2 + 1))
                    ≤ 2 * (K ^ s * (1 + x ^ 2) ^ (-1 : ℝ)) * (r * r ^ p.1 * r ^ p.2) := by
                      have hG' : ‖kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I)‖ ≤
                          K ^ s * (1 + x ^ 2) ^ (-1 : ℝ) :=
                        hG.trans (mul_le_mul_of_nonneg_left hxs (by positivity))
                      gcongr
                _ = (2 * K ^ s * r * r ^ p.1 * r ^ p.2) * (1 + x ^ 2) ^ (-1 : ℝ) := by ring
        _ = (2 * K ^ s * r * r ^ p.1 * r ^ p.2) * Real.pi := by
              rw [MeasureTheory.integral_const_mul, integral_one_add_sq_inv]
    dsimp [term, domS]
    rw [norm_mul]
    calc
      ‖(p.1 + 1 : ℂ) ^ (-(2 * (s : ℂ) - 1))‖ *
            ‖∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
              Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                ((x : ℂ) + (ε : ℂ) * I))‖
          ≤ 1 * ((2 * K ^ s * r * r ^ p.1 * r ^ p.2) * Real.pi) :=
            mul_le_mul hpow_n hint_le (norm_nonneg _) zero_le_one
      _ = (2 * K ^ s * Real.pi * r) * (r ^ p.1 * r ^ p.2) := by ring
  have hmul (n : ℕ) :
      ((n : ℂ) + 1) ^ (-(2 * (s : ℂ) - 1)) *
        (∑' k : ℕ, ∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
          Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) *
            ((x : ℂ) + (ε : ℂ) * I))) =
      ∑' k : ℕ, term s (n, k) := by
    let c : ℂ := ((n : ℂ) + 1) ^ (-(2 * (s : ℂ) - 1))
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      rw [show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℂ)) by push_cast; rfl]
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
    have hsum_inner : Summable (fun k : ℕ ↦
        ∫ x : ℝ, 2 * kroneckerG Q s ((x : ℂ) + (ε : ℂ) * I) *
          Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) *
            ((x : ℂ) + (ε : ℂ) * I))) := by
      refine ((hsummable_prod.prod_factor n).div_const c).congr fun k ↦ ?_
      dsimp [term, c]
      exact mul_div_cancel_left₀ _ hc_ne
    simpa [term, c, smul_eq_mul] using (hsum_inner.tsum_const_smul c).symm
  simp_rw [hmul]
  exact hsummable_prod.tsum_prod' fun n ↦ hsummable_prod.prod_factor n

/-! ### Upper half-plane residue evaluation of the horizontal Fourier integral -/

private lemma norm_quad_factor_ge_of_away {a : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ} (hw₂ : w₂.im < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, 0 < z.im →
      (1 ≤ |z.re - w₁.re| ∨ 1 ≤ |z.im - w₁.im|) →
      c * (1 + z.re ^ 2) ≤ ‖(a : ℂ) * (z - w₁) * (z - w₂)‖ := by
  set δ : ℝ := -w₂.im
  have hδ : 0 < δ := neg_pos.mpr hw₂
  set d : ℝ := 1 + |w₁.re - w₂.re| / δ
  have hd : 1 ≤ d := by
    have : 0 ≤ |w₁.re - w₂.re| / δ := div_nonneg (abs_nonneg _) hδ.le
    linarith
  set K₀ : ℝ := 1 / δ + d
  have hK₀ : 0 < K₀ := by positivity
  set c : ℝ := a / (2 * (1 + w₁.re ^ 2) * K₀)
  refine ⟨c, by positivity, fun z hz haway ↦ ?_⟩
  have h1_ge : 1 ≤ ‖z - w₁‖ := by
    rcases haway with hre | him
    · exact hre.trans (by simpa [sub_re] using abs_re_le_norm (z - w₁))
    · exact him.trans (by simpa [sub_im] using abs_im_le_norm (z - w₁))
  have hre1 : |z.re - w₁.re| ≤ ‖z - w₁‖ := by simpa [sub_re] using abs_re_le_norm (z - w₁)
  have him2 : δ ≤ ‖z - w₂‖ := by
    have h1 : δ ≤ (z - w₂).im := by rw [sub_im]; dsimp [δ]; linarith
    exact h1.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hre2 : |z.re - w₂.re| ≤ ‖z - w₂‖ := by simpa [sub_re] using abs_re_le_norm (z - w₂)
  have h1_le_prod : 1 ≤ (1 / δ) * (‖z - w₁‖ * ‖z - w₂‖) := by
    have h1 : δ ≤ ‖z - w₁‖ * ‖z - w₂‖ := by
      calc
        δ = 1 * δ := (one_mul δ).symm
        _ ≤ ‖z - w₁‖ * ‖z - w₂‖ := mul_le_mul h1_ge him2 hδ.le (norm_nonneg _)
    calc
      1 = (1 / δ) * δ := by field_simp [hδ.ne']
      _ ≤ (1 / δ) * (‖z - w₁‖ * ‖z - w₂‖) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hre_w2 : |z.re - w₁.re| ≤ d * ‖z - w₂‖ := by
    have habs : |z.re - w₁.re| ≤ |z.re - w₂.re| + |w₁.re - w₂.re| := by
      have h1 := abs_add_le (z.re - w₂.re) (w₂.re - w₁.re)
      rw [sub_add_sub_cancel, abs_sub_comm w₂.re w₁.re] at h1
      exact h1
    have h2 : |w₁.re - w₂.re| ≤ (|w₁.re - w₂.re| / δ) * ‖z - w₂‖ := by
      calc
        |w₁.re - w₂.re| = (|w₁.re - w₂.re| / δ) * δ := by field_simp [hδ.ne']
        _ ≤ (|w₁.re - w₂.re| / δ) * ‖z - w₂‖ :=
          mul_le_mul_of_nonneg_left him2 (div_nonneg (abs_nonneg _) hδ.le)
    dsimp [d]
    nlinarith
  have hsq_diff : (z.re - w₁.re) ^ 2 ≤ d * (‖z - w₁‖ * ‖z - w₂‖) := by
    rw [← sq_abs, sq]
    calc
      |z.re - w₁.re| * |z.re - w₁.re|
          ≤ ‖z - w₁‖ * (d * ‖z - w₂‖) :=
            mul_le_mul hre1 hre_w2 (abs_nonneg _) (norm_nonneg _)
      _ = d * (‖z - w₁‖ * ‖z - w₂‖) := by ring
  have hsq_re : 1 + z.re ^ 2 ≤ 2 * (1 + w₁.re ^ 2) * (1 + (z.re - w₁.re) ^ 2) := by
    have h1 : z.re ^ 2 ≤ 2 * (z.re - w₁.re) ^ 2 + 2 * w₁.re ^ 2 := by
      nlinarith [sq_nonneg (z.re + w₁.re), sq_nonneg (z.re - 2 * w₁.re)]
    nlinarith [sq_nonneg w₁.re, sq_nonneg (z.re - w₁.re)]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hpos_den : 0 < 2 * (1 + w₁.re ^ 2) * K₀ := by positivity
  calc
    c * (1 + z.re ^ 2)
        ≤ c * (2 * (1 + w₁.re ^ 2) * (1 + (z.re - w₁.re) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_re (by positivity)
    _ ≤ c * (2 * (1 + w₁.re ^ 2) * (K₀ * (‖z - w₁‖ * ‖z - w₂‖))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          dsimp [K₀]
          linarith
    _ = a * ‖z - w₁‖ * ‖z - w₂‖ := by
          dsimp [c]; field_simp [hpos_den.ne']

private lemma residue_exp_div_quad {a : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ} (hne : w₁ ≠ w₂) (M : ℕ) :
    TauCeti.Contour.residue
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * I * (M : ℂ) * z) /
        ((a : ℂ) * (z - w₁) * (z - w₂))) w₁ =
      Complex.exp (2 * Real.pi * I * (M : ℂ) * w₁) / ((a : ℂ) * (w₁ - w₂)) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hw12 : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
  have hden_ne : (a : ℂ) * (w₁ - w₂) ≠ 0 := mul_ne_zero ha0 hw12
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul ?_ ?_
  · exact ((by fun_prop : AnalyticAt ℂ
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * I * (M : ℂ) * z)) w₁).meromorphicAt).div
      ((by fun_prop : AnalyticAt ℂ
        (fun z : ℂ ↦ (a : ℂ) * (z - w₁) * (z - w₂)) w₁).meromorphicAt)
  · have hcont : ContinuousAt
        (fun z : ℂ ↦ Complex.exp (2 * Real.pi * I * (M : ℂ) * z) / ((a : ℂ) * (z - w₂))) w₁ :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ w₁)
    have hzw1 : z - w₁ ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hzw1, ha0]

private lemma norm_quad_factor_ge_of_ne_im {a : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ} (hw₂ : w₂.im < 0)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≠ w₁.im) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      c * (1 + (x - w₁.re) ^ 2) ≤
        ‖(a : ℂ) * (((x : ℂ) + (y : ℂ) * I) - w₁) * (((x : ℂ) + (y : ℂ) * I) - w₂)‖ := by
  set η : ℝ := min (|y - w₁.im|) 1
  have hη : 0 < η := lt_min (abs_pos.mpr (sub_ne_zero.mpr hy)) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  set μ : ℝ := min (-w₂.im) 1
  have hμ : 0 < μ := lt_min (neg_pos.mpr hw₂) zero_lt_one
  have hμ1 : μ ≤ 1 := min_le_right _ _
  set d : ℝ := 1 + |w₁.re - w₂.re|
  have hd : 1 ≤ d := by linarith [abs_nonneg (w₁.re - w₂.re)]
  set c : ℝ := a * η * μ / (4 * d)
  refine ⟨c, by positivity, fun x ↦ ?_⟩
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have him1 : η ≤ ‖z - w₁‖ := by
    have h1 : η ≤ |(z - w₁).im| := by
      simp only [z, add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero, sub_im]
      exact min_le_left (|y - w₁.im|) 1
    exact h1.trans (abs_im_le_norm _)
  have hre1 : |x - w₁.re| ≤ ‖z - w₁‖ := by
    simpa [z, sub_re] using abs_re_le_norm (z - w₁)
  have him2 : μ ≤ ‖z - w₂‖ := by
    have h1 : μ ≤ |(z - w₂).im| := by
      simp only [z, add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero, sub_im]
      exact (min_le_left (-w₂.im) 1).trans (by
        rw [abs_of_nonneg (by linarith)]; linarith)
    exact h1.trans (abs_im_le_norm _)
  have hre2 : |x - w₂.re| ≤ ‖z - w₂‖ := by
    simpa [z, sub_re] using abs_re_le_norm (z - w₂)
  have hlin1 : η * (1 + |x - w₁.re|) ≤ 2 * ‖z - w₁‖ := by
    have : η * (1 + |x - w₁.re|) ≤ η + |x - w₁.re| := by
      nlinarith [abs_nonneg (x - w₁.re)]
    linarith
  have hlin2 : μ * (1 + |x - w₂.re|) ≤ 2 * ‖z - w₂‖ := by
    have : μ * (1 + |x - w₂.re|) ≤ μ + |x - w₂.re| := by
      nlinarith [abs_nonneg (x - w₂.re)]
    linarith
  have htri : 1 + |x - w₁.re| ≤ d * (1 + |x - w₂.re|) := by
    have habs : |x - w₁.re| ≤ |x - w₂.re| + |w₁.re - w₂.re| := by
      have h1 := abs_add_le (x - w₂.re) (w₂.re - w₁.re)
      rw [sub_add_sub_cancel, abs_sub_comm w₂.re w₁.re] at h1
      exact h1
    dsimp [d]
    nlinarith [abs_nonneg (x - w₂.re), abs_nonneg (w₁.re - w₂.re)]
  have hsq_lin : 1 + (x - w₁.re) ^ 2 ≤ (1 + |x - w₁.re|) ^ 2 := by
    rw [← sq_abs (x - w₁.re)]
    nlinarith [abs_nonneg (x - w₁.re)]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hprod_lin : (η * (1 + |x - w₁.re|)) * (μ * (1 + |x - w₂.re|)) ≤
      4 * ‖z - w₁‖ * ‖z - w₂‖ := by
    calc
      (η * (1 + |x - w₁.re|)) * (μ * (1 + |x - w₂.re|))
          ≤ (2 * ‖z - w₁‖) * (2 * ‖z - w₂‖) :=
            mul_le_mul hlin1 hlin2 (by positivity) (by positivity)
      _ = 4 * ‖z - w₁‖ * ‖z - w₂‖ := by ring
  have h4d : 0 < 4 * d := by positivity
  calc
    c * (1 + (x - w₁.re) ^ 2)
        ≤ c * (1 + |x - w₁.re|) ^ 2 := mul_le_mul_of_nonneg_left hsq_lin (by positivity)
    _ ≤ c * (d * ((1 + |x - w₁.re|) * (1 + |x - w₂.re|))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [abs_nonneg (x - w₁.re)]
    _ = ((η * (1 + |x - w₁.re|)) * (μ * (1 + |x - w₂.re|))) * a / 4 := by
          dsimp [c]; field_simp [h4d.ne']
    _ ≤ a * ‖z - w₁‖ * ‖z - w₂‖ := by
          calc
            ((η * (1 + |x - w₁.re|)) * (μ * (1 + |x - w₂.re|))) * a / 4
                ≤ (4 * ‖z - w₁‖ * ‖z - w₂‖) * a / 4 := by gcongr
            _ = a * ‖z - w₁‖ * ‖z - w₂‖ := by ring

private lemma integral_exp_div_quad_add_im {a : ℝ} (ha : 0 < a) {w₁ w₂ : ℂ} (_hw₁ : 0 < w₁.im)
    (hw₂ : w₂.im < 0) {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < w₁.im) :
    (∫ x : ℝ, Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
        ((a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - w₁) * (((x : ℂ) + (ε : ℂ) * I) - w₂))) =
      2 * Real.pi * I *
        (Complex.exp (2 * Real.pi * I * (M : ℂ) * w₁) / ((a : ℂ) * (w₁ - w₂))) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hne : w₁ ≠ w₂ := fun h ↦ by linarith [congrArg Complex.im h]
  let h : ℂ → ℂ := fun z ↦ Complex.exp (2 * Real.pi * I * (M : ℂ) * z) /
    ((a : ℂ) * (z - w₁) * (z - w₂))
  have hint_line {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≠ w₁.im) :
      Integrable (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I)) := by
    obtain ⟨c, hc, hc_ge⟩ := norm_quad_factor_ge_of_ne_im ha hw₂ hy0 hy
    have hdom : Integrable (fun x : ℝ ↦
        (Real.exp (-2 * Real.pi * (M : ℝ) * y) / c) * (1 + (x - w₁.re) ^ 2) ^ (-1 : ℝ)) :=
      ((integrable_one_add_sq_neg_rpow (by norm_num)).comp_sub_right w₁.re).const_mul _
    have hcont : Continuous (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * I)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
      have hge := hc_ge x
      intro h0; rw [h0, norm_zero] at hge
      have : 0 < c * (1 + (x - w₁.re) ^ 2) := by positivity
      linarith
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp [h]
    rw [norm_div, norm_exp_two_pi_I_mul_add_im, Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
    simpa [mul_comm c] using div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (hc_ge x)
  have hrect_lim (Y : ℝ) (hY : w₁.im + 1 ≤ Y) :
      (∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I)) - (∫ x : ℝ, h ((x : ℂ) + (Y : ℂ) * I)) =
        2 * Real.pi * I * TauCeti.Contour.residue h w₁ := by
    have hY0 : 0 < Y := by linarith
    have hεY : ε < Y := by linarith
    let R : ℕ → ℝ := fun k ↦ (k : ℝ) + |w₁.re| + |w₂.re| + 2
    have hR_lim : Tendsto R atTop atTop :=
      (tendsto_atTop_add_const_right atTop (|w₁.re| + |w₂.re| + 2)
        tendsto_natCast_atTop_atTop).congr fun k ↦ by dsimp [R]; ring
    have hrect (k : ℕ) :
        (∫ x in (-R k)..(R k), h ((x : ℂ) + (ε : ℂ) * I)) -
          (∫ x in (-R k)..(R k), h ((x : ℂ) + (Y : ℂ) * I)) +
          I * (∫ y in ε..Y, h ((R k : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in ε..Y, h ((-R k : ℂ) + (y : ℂ) * I)) =
        2 * Real.pi * I * TauCeti.Contour.residue h w₁ := by
      let z₀ : ℂ := (-R k : ℝ) + (ε : ℂ) * I
      let w₀ : ℂ := (R k : ℝ) + (Y : ℂ) * I
      have hz₀_re : z₀.re = -R k := by simp [z₀]
      have hz₀_im : z₀.im = ε := by simp [z₀]
      have hw₀_re : w₀.re = R k := by simp [w₀]
      have hw₀_im : w₀.im = Y := by simp [w₀]
      have hRk_gt1 : |w₁.re| + 1 < R k := by
        dsimp [R]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), abs_nonneg w₂.re]
      have hRk_gt2 : |w₂.re| + 1 < R k := by
        dsimp [R]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), abs_nonneg w₁.re]
      have hz₀_le_w₀_re : z₀.re ≤ w₀.re := by
        rw [hz₀_re, hw₀_re]; linarith [abs_nonneg w₁.re]
      have hz₀_le_w₀_im : z₀.im ≤ w₀.im := by
        rw [hz₀_im, hw₀_im]; exact hεY.le
      let Ω : Set ℂ := {z : ℂ | 0 < z.im}
      have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
      have hΩ_conv : Convex ℝ Ω := fun z₁ hz₁ z₂ hz₂ a b ha0 hb0 hab ↦ by
        simp only [Ω, mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hz₁ hz₂ ⊢
        rcases eq_or_lt_of_le ha0 with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; simpa using hz₂
        · nlinarith
      have hΩ_star : StarConvex ℝ (w₁.re + I) Ω := hΩ_conv.starConvex (by simp [Ω])
      let S : Finset ℂ := {w₁}
      have hsubΩ : Rectangle z₀ w₀ ⊆ Ω := by
        intro p hp
        simp only [Rectangle, mem_reProdIm, hz₀_im, hw₀_im, uIcc_of_le hεY.le, mem_Icc] at hp
        simp only [Ω, mem_ofPred_eq]; linarith [hp.2.1]
      have hp_open : ∀ p ∈ S, p ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
        intro p hp
        rw [Finset.mem_singleton.mp hp]
        simp only [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im, mem_Ioo]
        exact ⟨⟨by linarith [neg_abs_le w₁.re], by linarith [le_abs_self w₁.re]⟩, ⟨hε, by linarith⟩⟩
      have hd_off : DifferentiableOn ℂ h (Ω \ (S : Set ℂ)) := by
        intro z hz
        have hz_im : 0 < z.im := hz.1
        have hzw1 : z ≠ w₁ := by simpa [S] using hz.2
        have hzw2 : z ≠ w₂ := fun h0 ↦ by linarith [congrArg Complex.im h0]
        refine ((by fun_prop : DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.exp (2 * Real.pi * I * (M : ℂ) * w)) z).div
          (by fun_prop : DifferentiableAt ℂ
            (fun w : ℂ ↦ (a : ℂ) * (w - w₁) * (w - w₂)) z) ?_).differentiableWithinAt
        exact mul_ne_zero (mul_ne_zero ha0 (sub_ne_zero.mpr hzw1)) (sub_ne_zero.mpr hzw2)
      have hoff_curve : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (S : Set ℂ) := by
        intro t _ htS
        have hfr := Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t
        have hint_p := hp_open _ htS
        rw [← Complex.interior_rectangle hz₀_le_w₀_re hz₀_le_w₀_im] at hint_p
        exact disjoint_left.1 disjoint_interior_frontier hint_p hfr
      have hres_thm := TauCeti.Contour.classicalResidueTheorem_starConvex hΩ_star hΩ_open hd_off
        (fun p hpS _ ↦ by
          rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hpS)]
          exact ((by fun_prop : AnalyticAt ℂ
            (fun z : ℂ ↦ Complex.exp (2 * Real.pi * I * (M : ℂ) * z)) w₁).meromorphicAt).div
            ((by fun_prop : AnalyticAt ℂ
              (fun z : ℂ ↦ (a : ℂ) * (z - w₁) * (z - w₂)) w₁).meromorphicAt))
        (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
        (fun t _ ↦ hsubΩ (Complex.rectBoundary_mem_rectangle t))
        ((Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm)
        hoff_curve
      have hmem_off (z : ℂ) (hz : z ∈ frontier (Rectangle z₀ w₀)) : z ∈ Ω \ (S : Set ℂ) :=
        ⟨hsubΩ (frontier_subset_closure.trans (by
          rw [(Complex.isClosed_rectangle z₀ w₀).closure_eq]) hz),
         fun hzS ↦ by
           have hint_p := hp_open z (Finset.mem_coe.mp hzS)
           rw [← Complex.interior_rectangle hz₀_le_w₀_re hz₀_le_w₀_im] at hint_p
           exact disjoint_left.1 disjoint_interior_frontier hint_p hz⟩
      have hsplit := Complex.integral_rectBoundary
        (fun z hz ↦ ((hd_off z (hmem_off z hz)).differentiableAt
          ((hΩ_open.sdiff S.finite_toSet.isClosed).mem_nhds
            (hmem_off z hz))).continuousAt.continuousWithinAt)
      rw [hsplit, hz₀_re, hw₀_re, hz₀_im, hw₀_im, ofReal_neg] at hres_thm
      simp only [S, Finset.sum_singleton, TauCeti.Contour.windingNumber_rectBoundary_eq_one
        (hp_open w₁ (Finset.mem_singleton_self w₁)), one_mul, smul_eq_mul] at hres_thm
      exact hres_thm
    have hbot_tend : Tendsto (fun k : ℕ ↦ ∫ x in (-R k)..(R k), h ((x : ℂ) + (ε : ℂ) * I))
        atTop (𝓝 (∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral (hint_line hε0.le hε.ne)
        tendsto_neg_atTop_atBot tendsto_id).comp hR_lim
    have htop_tend : Tendsto (fun k : ℕ ↦ ∫ x in (-R k)..(R k), h ((x : ℂ) + (Y : ℂ) * I))
        atTop (𝓝 (∫ x : ℝ, h ((x : ℂ) + (Y : ℂ) * I))) :=
      (intervalIntegral_tendsto_integral (hint_line hY0.le (by linarith))
        tendsto_neg_atTop_atBot tendsto_id).comp hR_lim
    have hvert_zero (σ : ℝ) (hσ : |σ| = 1) :
        Tendsto (fun k : ℕ ↦ I * ∫ y in ε..Y, h ((σ * R k : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun k : ℕ ↦
          (Real.exp (-2 * Real.pi * (M : ℝ) * ε) / (a * ((k : ℝ) + 1) ^ 2)) * (Y - ε))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
        have h3 : Tendsto (fun k : ℕ ↦ a * ((k : ℝ) + 1) ^ 2) atTop atTop :=
          h2.const_mul_atTop ha
        have h4 : Tendsto (fun k : ℕ ↦ Real.exp (-2 * Real.pi * (M : ℝ) * ε) /
            (a * ((k : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop h3
        simpa using h4.mul_const (Y - ε)
      refine squeeze_zero_norm (fun k ↦ ?_) hdom
      rw [norm_mul, norm_I, one_mul]
      have hC_pos : 0 < Real.exp (-2 * Real.pi * (M : ℝ) * ε) / (a * ((k : ℝ) + 1) ^ 2) := by
        positivity
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ ↦ h ((σ * R k : ℝ) + (y : ℂ) * I))
        (C := Real.exp (-2 * Real.pi * (M : ℝ) * ε) / (a * ((k : ℝ) + 1) ^ 2))
        (a := ε) (b := Y) fun y hy ↦ by
          rw [uIoc_of_le hεY.le] at hy
          dsimp [h]
          rw [norm_div, norm_exp_two_pi_I_mul_add_im, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ha.le]
          have h1 : (k : ℝ) + 1 ≤ ‖((σ * R k : ℝ) + (y : ℂ) * I) - w₁‖ := by
            have habs : (k : ℝ) + 1 ≤ |σ * R k - w₁.re| := by
              have hσ1 : σ = 1 ∨ σ = -1 := abs_eq (by norm_num) |>.mp hσ
              dsimp [R]
              have hw1_le : w₁.re ≤ |w₁.re| := le_abs_self w₁.re
              have hneg_w1 : -|w₁.re| ≤ w₁.re := neg_abs_le w₁.re
              have hw2_nn : 0 ≤ |w₂.re| := abs_nonneg w₂.re
              rcases hσ1 with rfl | rfl
              · rw [one_mul, abs_of_nonneg (by linarith)]
                linarith
              · rw [neg_one_mul, abs_of_nonpos (by linarith)]
                linarith
            have hre_eq : (((σ * R k : ℝ) + (y : ℂ) * I) - w₁).re = σ * R k - w₁.re := by
              simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero]; ring
            exact habs.trans (hre_eq ▸ abs_re_le_norm _)
          have h2 : (k : ℝ) + 1 ≤ ‖((σ * R k : ℝ) + (y : ℂ) * I) - w₂‖ := by
            have habs : (k : ℝ) + 1 ≤ |σ * R k - w₂.re| := by
              have hσ1 : σ = 1 ∨ σ = -1 := abs_eq (by norm_num) |>.mp hσ
              dsimp [R]
              have hw2_le : w₂.re ≤ |w₂.re| := le_abs_self w₂.re
              have hneg_w2 : -|w₂.re| ≤ w₂.re := neg_abs_le w₂.re
              have hw1_nn : 0 ≤ |w₁.re| := abs_nonneg w₁.re
              rcases hσ1 with rfl | rfl
              · rw [one_mul, abs_of_nonneg (by linarith)]
                linarith
              · rw [neg_one_mul, abs_of_nonpos (by linarith)]
                linarith
            have hre_eq : (((σ * R k : ℝ) + (y : ℂ) * I) - w₂).re = σ * R k - w₂.re := by
              simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero]; ring
            exact habs.trans (hre_eq ▸ abs_re_le_norm _)
          have hden_le : a * ((k : ℝ) + 1) ^ 2 ≤
              a * ‖((σ * R k : ℝ) + (y : ℂ) * I) - w₁‖ *
                ‖((σ * R k : ℝ) + (y : ℂ) * I) - w₂‖ := by
            have : ((k : ℝ) + 1) ^ 2 ≤ ‖((σ * R k : ℝ) + (y : ℂ) * I) - w₁‖ *
                ‖((σ * R k : ℝ) + (y : ℂ) * I) - w₂‖ := by nlinarith
            nlinarith
          have hexp_le : Real.exp (-2 * Real.pi * (M : ℝ) * y) ≤
              Real.exp (-2 * Real.pi * (M : ℝ) * ε) := by
            rw [Real.exp_le_exp]
            have hpiM : 0 < 2 * Real.pi * (M : ℝ) := by positivity
            nlinarith [hpiM, hy.1]
          exact (div_le_div_of_nonneg_right hexp_le (by positivity)).trans
            (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden_le)
      rw [abs_of_nonneg (sub_nonneg.mpr hεY.le)] at hle
      simpa [Complex.ofReal_mul] using hle
    have hlim_all := ((hbot_tend.sub htop_tend).add (hvert_zero 1 abs_one)).sub
      (hvert_zero (-1) (by norm_num))
    simp only [one_mul, neg_one_mul, ofReal_neg, add_zero, sub_zero] at hlim_all
    exact tendsto_nhds_unique (hlim_all.congr fun k ↦ hrect k) tendsto_const_nhds
  obtain ⟨c, hc, hc_ge⟩ := norm_quad_factor_ge_of_away ha hw₂ (w₁ := w₁)
  let Y : ℕ → ℝ := fun k ↦ (k : ℝ) + w₁.im + 1
  have hY_ge (k : ℕ) : w₁.im + 1 ≤ Y k := by
    dsimp [Y]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hY_lim : Tendsto Y atTop atTop :=
    (tendsto_atTop_add_const_right atTop (w₁.im + 1) tendsto_natCast_atTop_atTop).congr
      fun k ↦ by dsimp [Y]; ring
  have htop_zero : Tendsto (fun k : ℕ ↦ ∫ x : ℝ, h ((x : ℂ) + (Y k : ℂ) * I)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun k : ℕ ↦ (Real.exp (-2 * Real.pi * (M : ℝ) * Y k) / c) * Real.pi)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (M : ℝ) * Y k) atTop atTop :=
        hY_lim.const_mul_atTop (by positivity)
      have h2 : Tendsto (fun k : ℕ ↦ Real.exp (-2 * Real.pi * (M : ℝ) * Y k)) atTop (𝓝 0) := by
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
        simpa [neg_mul, Function.comp_def] using hcomp
      simpa using (h2.div_const c).mul_const Real.pi
    refine squeeze_zero_norm (fun k ↦ ?_) hdom
    calc
      ‖∫ x : ℝ, h ((x : ℂ) + (Y k : ℂ) * I)‖
          ≤ ∫ x : ℝ, ‖h ((x : ℂ) + (Y k : ℂ) * I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (Real.exp (-2 * Real.pi * (M : ℝ) * Y k) / c) * (1 + x ^ 2) ^ (-1 : ℝ) := by
            refine MeasureTheory.integral_mono
              (hint_line (by linarith [hY_ge k]) (by linarith [hY_ge k])).norm
              ((integrable_one_add_sq_neg_rpow (by norm_num)).const_mul _) fun x ↦ ?_
            dsimp [h]
            rw [norm_div, norm_exp_two_pi_I_mul_add_im, Real.rpow_neg_one, ← div_eq_mul_inv,
              div_div]
            have him_pos : 0 < ((x : ℂ) + (Y k : ℂ) * I).im := by
              simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
                zero_add, add_zero]
              linarith [hY_ge k]
            have hge := hc_ge ((x : ℂ) + (Y k : ℂ) * I) him_pos
              (Or.inr (by
                simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
                  zero_add, add_zero, Y]
                rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
                linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
            simpa [mul_comm c] using
              div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hge
      _ = (Real.exp (-2 * Real.pi * (M : ℝ) * Y k) / c) * Real.pi := by
            rw [MeasureTheory.integral_const_mul, integral_one_add_sq_inv]
  have hconst_lim := tendsto_const_nhds (x := ∫ x : ℝ, h ((x : ℂ) + (ε : ℂ) * I)).sub htop_zero
  rw [sub_zero] at hconst_lim
  have hres_eq := tendsto_nhds_unique
    (hconst_lim.congr fun k ↦ hrect_lim (Y k) (hY_ge k)) tendsto_const_nhds
  rw [hres_eq, residue_exp_div_quad ha hne M]

private lemma integral_kroneckerG_one_mul_exp {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < ((formRoot Q ha hD : ℂ)).im) :
    (∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I))) =
      ((4 * Real.pi / √(-Q.discrim) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * I * (M : ℂ) * (formRoot Q ha hD : ℂ)) +
          Complex.exp (-2 * Real.pi * I * (M : ℂ) * conj (formRoot Q ha hD : ℂ))) := by
  set zQ : ℂ := (formRoot Q ha hD : ℂ)
  have hzQ_im : 0 < zQ.im := (formRoot Q ha hD).2
  have hconj_im : (conj zQ).im < 0 := by rw [conj_im]; linarith
  have hneg_conj_im : 0 < (-conj zQ).im := by rw [neg_im, conj_im]; linarith
  have hneg_zQ_im : (-zQ).im < 0 := by rw [neg_im]; linarith
  have hdiff : (Q.a : ℂ) * (zQ - conj zQ) = I * (√(-Q.discrim) : ℂ) := by
    have hsub : zQ - conj zQ = ((2 * zQ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [sub_re, sub_im, conj_re, conj_im]; ring
    rw [hsub, formRoot_im]
    have ha0 : (Q.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp [ha0]
  have hdiff2 : (Q.a : ℂ) * (-conj zQ - (-zQ)) = I * (√(-Q.discrim) : ℂ) := by
    have : -conj zQ - (-zQ) = zQ - conj zQ := by ring
    rw [this, hdiff]
  have hint1 := integral_exp_div_quad_add_im ha hzQ_im hconj_im hM hε0 hε
  have hint2 := integral_exp_div_quad_add_im ha hneg_conj_im hneg_zQ_im hM hε0
    (by simpa [neg_im, conj_im] using hε)
  have hsplit :
      (fun x : ℝ ↦ 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I))) =
      fun x : ℝ ↦
        2 * (Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
              ((Q.a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - zQ) *
                (((x : ℂ) + (ε : ℂ) * I) - conj zQ)) +
            Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
              ((Q.a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - (-conj zQ)) *
                (((x : ℂ) + (ε : ℂ) * I) - (-zQ)))) := by
    ext x
    have hf1 := form_eval_complex_eq_factor Q ha hD ((x : ℂ) + (ε : ℂ) * I)
    have hf2 := form_eval_complex_neg_eq_factor Q ha hD ((x : ℂ) + (ε : ℂ) * I)
    rw [kroneckerG_def, ofReal_one, Complex.cpow_neg_one, Complex.cpow_neg_one, hf1, hf2]
    dsimp [zQ]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hsum_int :
      (∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I))) =
      2 * (2 * Real.pi * I * (Complex.exp (2 * Real.pi * I * (M : ℂ) * zQ) /
            ((Q.a : ℂ) * (zQ - conj zQ))) +
          2 * Real.pi * I * (Complex.exp (2 * Real.pi * I * (M : ℂ) * (-conj zQ)) /
            ((Q.a : ℂ) * (-conj zQ - (-zQ))))) := by
    have hpiece1 : Integrable (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
          ((Q.a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - zQ) *
            (((x : ℂ) + (ε : ℂ) * I) - conj zQ))) := by
      obtain ⟨c, hc, hc_ge⟩ :=
        norm_quad_factor_ge_of_ne_im ha hconj_im (w₁ := zQ) hε0.le hε.ne
      have hdom : Integrable (fun x : ℝ ↦
          (Real.exp (-2 * Real.pi * (M : ℝ) * ε) / c) * (1 + (x - zQ.re) ^ 2) ^ (-1 : ℝ)) :=
        ((integrable_one_add_sq_neg_rpow (by norm_num)).comp_sub_right zQ.re).const_mul _
      have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
            ((Q.a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - zQ) *
              (((x : ℂ) + (ε : ℂ) * I) - conj zQ))) := by
        refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
        have hge := hc_ge x
        intro h0; rw [h0, norm_zero] at hge
        have : 0 < c * (1 + (x - zQ.re) ^ 2) := by positivity
        linarith
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [norm_div, norm_exp_two_pi_I_mul_add_im, Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
      simpa [mul_comm c] using
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (hc_ge x)
    have hpiece2 : Integrable (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
          ((Q.a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - (-conj zQ)) *
            (((x : ℂ) + (ε : ℂ) * I) - (-zQ)))) := by
      have hε' : ε ≠ (-conj zQ).im := by
        rw [neg_im, conj_im, neg_neg]; exact hε.ne
      obtain ⟨c, hc, hc_ge⟩ :=
        norm_quad_factor_ge_of_ne_im ha hneg_zQ_im (w₁ := -conj zQ) hε0.le hε'
      have hdom : Integrable (fun x : ℝ ↦
          (Real.exp (-2 * Real.pi * (M : ℝ) * ε) / c) *
            (1 + (x - (-conj zQ).re) ^ 2) ^ (-1 : ℝ)) :=
        ((integrable_one_add_sq_neg_rpow (by norm_num)).comp_sub_right (-conj zQ).re).const_mul _
      have hcont : Continuous (fun x : ℝ ↦
          Complex.exp (2 * Real.pi * I * (M : ℂ) * ((x : ℂ) + (ε : ℂ) * I)) /
            ((Q.a : ℂ) * (((x : ℂ) + (ε : ℂ) * I) - (-conj zQ)) *
              (((x : ℂ) + (ε : ℂ) * I) - (-zQ)))) := by
        refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
        have hge := hc_ge x
        intro h0; rw [h0, norm_zero] at hge
        have : 0 < c * (1 + (x - (-conj zQ).re) ^ 2) := by positivity
        linarith
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      rw [norm_div, norm_exp_two_pi_I_mul_add_im, Real.rpow_neg_one, ← div_eq_mul_inv, div_div]
      simpa [mul_comm c] using
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (hc_ge x)
    rw [hsplit, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hpiece1 hpiece2,
      hint1, hint2]
  rw [hsum_int, hdiff, hdiff2]
  have hDpos : (√(-Q.discrim) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
  have harg : 2 * Real.pi * I * (M : ℂ) * (-conj zQ) = -2 * Real.pi * I * (M : ℂ) * conj zQ := by
    ring
  rw [harg]
  push_cast
  field_simp [hDpos, I_ne_zero]
  ring

/-! ### Main theorems: `L₁` and Kronecker's first limit formula -/

/-- Evaluation of the first limit `L₁` in Chamizo's proof of Proposition 3.1 (`\label{kronecker}`,
`main.tex` lines 301–333):
`lim_{s → 1⁺} (√D / (4π)) (ζ(s, Q) + 2 ζ(2s - 1) f(s)) = -log ‖η(z_Q)‖²`. -/
theorem kronecker_L1 {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) :
    Tendsto
      (fun s : ℝ ↦
        √(-Q.discrim) / (4 * Real.pi) *
          ((epsteinZeta Q s).re + 2 * (riemannZeta (2 * s - 1)).re * kroneckerF Q s))
      (𝓝[>] (1 : ℝ))
      (𝓝 (-Real.log (‖ModularForm.eta (formRoot Q ha hD : ℂ)‖ ^ 2))) := by
  set zQ : ℂ := (formRoot Q ha hD : ℂ)
  have hzQ_im : 0 < zQ.im := (formRoot Q ha hD).2
  set ε : ℝ := zQ.im / 2
  have hε0 : 0 < ε := half_pos hzQ_im
  have hε : ε < zQ.im := half_lt_self hzQ_im
  have hdouble := tendsto_kronecker_double_sum_nhdsGT_one ha hD hε0 hε
  have hdouble_re := Complex.continuous_re.continuousAt.tendsto.comp hdouble
  have hzeta2_term : Tendsto
      (fun s : ℝ ↦ (2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s)).re)
      (𝓝[>] (1 : ℝ))
      (𝓝 ((2 * ((Q.a : ℂ) ^ (-(1 : ℂ))) * riemannZeta 2).re)) := by
    have hcont : ContinuousAt
        (fun s : ℝ ↦ (2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s)).re) 1 := by
      have ha_ne : (Q.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
      have h2_ne : (2 : ℂ) ≠ 1 := by norm_num
      have h2s : ContinuousAt (fun s : ℝ ↦ (2 : ℂ) * (s : ℂ)) 1 :=
        continuousAt_const.mul Complex.continuous_ofReal.continuousAt
      refine Complex.continuous_re.continuousAt.comp ?_
      refine (continuousAt_const.mul
        (ContinuousAt.const_cpow (by fun_prop) (Or.inl ha_ne))).mul ?_
      have hzeta2 : ContinuousAt riemannZeta ((2 : ℂ) * (1 : ℂ)) := by
        simpa using (differentiableAt_riemannZeta h2_ne).continuousAt
      exact ContinuousAt.comp (g := riemannZeta) (f := fun s : ℝ ↦ (2 : ℂ) * (s : ℂ))
        hzeta2 h2s
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using h1
  have hsum_tend := hdouble_re.add hzeta2_term
  have hscale := hsum_tend.const_mul (√(-Q.discrim) / (4 * Real.pi))
  have hL1_eq :
      (√(-Q.discrim) / (4 * Real.pi)) *
        ((∑' p : ℕ × ℕ,
            (p.1 + 1 : ℂ)⁻¹ *
              ∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
                Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I))).re +
          (2 * ((Q.a : ℂ) ^ (-(1 : ℂ))) * riemannZeta 2).re) =
      -Real.log (‖ModularForm.eta zQ‖ ^ 2) := by
    have hfirst :
        (√(-Q.discrim) / (4 * Real.pi)) *
          (2 * ((Q.a : ℂ) ^ (-(1 : ℂ))) * riemannZeta 2).re =
        Real.pi * √(-Q.discrim) / (12 * Q.a) := by
      rw [riemannZeta_two, Complex.cpow_neg_one, ← Complex.ofReal_inv]
      have hcast : 2 * ((Q.a⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 2 / 6) =
          ((2 * Q.a⁻¹ * (Real.pi ^ 2 / 6) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ofReal_re]
      field_simp [ha.ne', Real.pi_ne_zero]
      ring
    set q : ℂ := Complex.exp (2 * Real.pi * I * zQ)
    have hq_norm : ‖q‖ < 1 := by
      dsimp [q]
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      have hre : (2 * Real.pi * I * zQ).re = -2 * Real.pi * zQ.im := by
        simp [mul_comm, mul_left_comm]
      rw [hre]
      nlinarith [Real.pi_pos, hzQ_im]
    let termRes : ℕ × ℕ → ℂ := fun p ↦
      ((p.1 + 1 : ℂ)⁻¹) *
        (Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * zQ) +
          Complex.exp (-2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * conj zQ))
    have hres_summable : Summable termRes := by
      set r₀ : ℝ := Real.exp (-2 * Real.pi * zQ.im)
      have hr₀0 : 0 ≤ r₀ := Real.exp_nonneg _
      have hr₀1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hzQ_im])
      let domR : ℕ × ℕ → ℝ := fun p ↦ (2 * r₀) * (r₀ ^ p.1 * r₀ ^ p.2)
      have hdomR : Summable domR := by
        have hs1 := summable_geometric_of_lt_one hr₀0 hr₀1
        exact (hs1.mul_of_nonneg hs1
          (fun _ ↦ pow_nonneg hr₀0 _) (fun _ ↦ pow_nonneg hr₀0 _)).mul_left _
      refine hdomR.of_norm_bounded fun p ↦ ?_
      have hn_le : ‖(p.1 + 1 : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have h1 : (1 : ℝ) ≤ ‖(p.1 + 1 : ℂ)‖ := by
          have hpos : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
          rw [show (p.1 + 1 : ℂ) = (((p.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hpos.le]
          linarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)]
        exact inv_le_one_of_one_le₀ h1
      have he1 : ‖Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * zQ)‖ ≤
          r₀ * r₀ ^ p.1 * r₀ ^ p.2 := by
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * zQ).re =
            -2 * Real.pi * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * zQ.im := by
          have hn1 : (p.1 + 1 : ℂ) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          have hk1 : (p.2 + 1 : ℂ) = (((p.2 + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
          rw [hn1, hk1, h2]
          simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
            mul_zero, sub_zero, mul_one, zero_add, add_zero]
          push_cast; ring
        rw [hre]
        dsimp [r₀]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hge : (p.1 : ℝ) + (p.2 : ℝ) + 1 ≤ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) := by
          push_cast; nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1),
            (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
        have hpi_im : 0 ≤ 2 * Real.pi * zQ.im := by positivity
        nlinarith
      have he2 : ‖Complex.exp (-2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * conj zQ)‖ ≤
          r₀ * r₀ ^ p.1 * r₀ ^ p.2 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * conj zQ).re =
            -2 * Real.pi * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) * zQ.im := by
          have hn1 : (p.1 + 1 : ℂ) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          have hk1 : (p.2 + 1 : ℂ) = (((p.2 + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
          rw [hn1, hk1, h2]
          simp only [neg_mul, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re,
            conj_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
          push_cast; ring
        rw [hre]
        dsimp [r₀]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hge : (p.1 : ℝ) + (p.2 : ℝ) + 1 ≤ (((p.1 + 1) * (p.2 + 1) : ℕ) : ℝ) := by
          push_cast; nlinarith [(Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1),
            (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
        have hpi_im : 0 ≤ 2 * Real.pi * zQ.im := by positivity
        nlinarith
      dsimp [termRes, domR]
      rw [norm_mul]
      have hadd : ‖Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * zQ) +
          Complex.exp (-2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) * conj zQ)‖ ≤
          2 * (r₀ * r₀ ^ p.1 * r₀ ^ p.2) :=
        (norm_add_le _ _).trans (by linarith)
      calc
        ‖(p.1 + 1 : ℂ)⁻¹‖ * ‖_‖ ≤ 1 * (2 * (r₀ * r₀ ^ p.1 * r₀ ^ p.2)) :=
          mul_le_mul hn_le hadd (norm_nonneg _) zero_le_one
        _ = (2 * r₀) * (r₀ ^ p.1 * r₀ ^ p.2) := by ring
    have htsum_eq :
        (√(-Q.discrim) / (4 * Real.pi)) *
          (∑' p : ℕ × ℕ,
            (p.1 + 1 : ℂ)⁻¹ *
              ∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
                Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I))).re =
        (∑' p : ℕ × ℕ, termRes p).re := by
      have hcongr :
          (∑' p : ℕ × ℕ,
            (p.1 + 1 : ℂ)⁻¹ *
              ∫ x : ℝ, 2 * kroneckerG Q 1 ((x : ℂ) + (ε : ℂ) * I) *
                Complex.exp (2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) *
                  ((x : ℂ) + (ε : ℂ) * I))) =
          ((4 * Real.pi / √(-Q.discrim) : ℝ) : ℂ) * ∑' p : ℕ × ℕ, termRes p := by
        rw [← tsum_mul_left]
        refine tsum_congr fun p ↦ ?_
        have hM : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hint := integral_kroneckerG_one_mul_exp ha hD hM hε0 hε
        have harg : 2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) =
            2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) := by push_cast; ring
        have harg2 : -2 * Real.pi * I * (((p.1 + 1) * (p.2 + 1) : ℕ) : ℂ) =
            -2 * Real.pi * I * (p.1 + 1 : ℂ) * (p.2 + 1 : ℂ) := by push_cast; ring
        rw [← harg, hint, harg, harg2]
        dsimp [termRes, zQ]
        ring
      rw [hcongr, Complex.re_ofReal_mul]
      have hDpos : 0 < √(-Q.discrim) := Real.sqrt_pos.mpr hD
      field_simp [hDpos.ne', Real.pi_ne_zero]
    have hinner (k : ℕ) :
        (∑' n : ℕ, termRes (n, k)).re = -Real.log (‖1 - q ^ (k + 1)‖ ^ 2) := by
      set w : ℂ := q ^ (k + 1)
      have hw_norm : ‖w‖ < 1 := by
        dsimp [w]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm (Nat.succ_ne_zero k)
      have hconj_norm : ‖conj w‖ < 1 := by simpa [Complex.norm_conj] using hw_norm
      have hs1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * zQ))
          (-Complex.log (1 - w)) := by
        refine (Complex.hasSum_taylorSeries_neg_log' hw_norm).congr_fun fun n ↦ ?_
        dsimp [w, q]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, div_eq_mul_inv, mul_comm]
        congr 2; push_cast; ring
      have hs2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹) *
          Complex.exp (-2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * conj zQ))
          (-Complex.log (1 - conj w)) := by
        refine (Complex.hasSum_taylorSeries_neg_log' hconj_norm).congr_fun fun n ↦ ?_
        have hconj_w : conj w = Complex.exp (-2 * Real.pi * I * (k + 1 : ℂ) * conj zQ) := by
          dsimp [w, q]
          rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul]
          congr 1
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [hconj_w, ← Complex.exp_nat_mul, div_eq_mul_inv, mul_comm]
        congr 2; push_cast; ring
      have hboth :
          (∑' n : ℕ, termRes (n, k)) = -Complex.log (1 - w) + -Complex.log (1 - conj w) := by
        have hfun : (fun n : ℕ ↦ termRes (n, k)) = fun n : ℕ ↦
            ((n + 1 : ℂ)⁻¹) * Complex.exp (2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * zQ) +
              ((n + 1 : ℂ)⁻¹) *
                Complex.exp (-2 * Real.pi * I * (n + 1 : ℂ) * (k + 1 : ℂ) * conj zQ) := by
          ext n; dsimp [termRes]; ring
        rw [hfun, (hs1.add hs2).tsum_eq]
      rw [hboth, add_re, neg_re, neg_re, Complex.log_re, Complex.log_re]
      have hconj_1w : 1 - conj w = conj (1 - w) := by simp
      rw [hconj_1w, Complex.norm_conj]
      have h1w_pos : 0 < ‖1 - w‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have hw1 : w = 1 := sub_eq_zero.mp h0 |>.symm
        rw [hw1, norm_one] at hw_norm
        linarith
      rw [Real.log_pow]
      push_cast
      ring
    have houter :
        (∑' p : ℕ × ℕ, termRes p).re =
          -Real.log (‖∏' k : ℕ, (1 - q ^ (k + 1))‖ ^ 2) := by
      have hsum_k : Summable (fun k : ℕ ↦ ∑' n : ℕ, termRes (n, k)) :=
        hres_summable.prod_symm.prod
      have hswap_tsum : (∑' p : ℕ × ℕ, termRes p) = ∑' k : ℕ, ∑' n : ℕ, termRes (n, k) := by
        rw [← (Equiv.prodComm ℕ ℕ).tsum_eq termRes]
        have hcomm : Summable (fun q : ℕ × ℕ ↦ termRes ((Equiv.prodComm ℕ ℕ) q)) :=
          hres_summable.comp_injective (Equiv.prodComm ℕ ℕ).injective
        exact hcomm.tsum_prod' fun k ↦ hcomm.prod_factor k
      rw [hswap_tsum, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_k]
      simp only [Complex.reCLM_apply, hinner, tsum_neg]
      congr 1
      have hm : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) := by
        refine (TauCeti.multipliable_one_sub_pow_mul hq_norm (1 : ℂ)).congr fun k ↦ ?_
        rw [mul_one, pow_succ']
      have hp_norm : HasProd (fun k : ℕ ↦ ‖1 - q ^ (k + 1)‖ ^ 2)
          (‖∏' k : ℕ, (1 - q ^ (k + 1))‖ ^ 2) := by
        have hp1 := hm.hasProd.norm
        dsimp only [HasProd] at hp1 ⊢
        simpa only [sq, Finset.prod_mul_distrib, norm_prod] using hp1.mul hp1
      have hpos_k (k : ℕ) : 0 < ‖1 - q ^ (k + 1)‖ ^ 2 := by
        refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
        have hqk : q ^ (k + 1) = 1 := (sub_eq_zero.mp h0).symm
        have hk_lt : ‖q ^ (k + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm (Nat.succ_ne_zero k)
        rw [hqk, norm_one] at hk_lt
        linarith
      have hsum_log : Summable (fun k : ℕ ↦ Real.log (‖1 - q ^ (k + 1)‖ ^ 2)) := by
        have hs_geom : Summable (fun k : ℕ ↦ 4 * ‖q‖ ^ (k + 1)) :=
          ((summable_geometric_of_lt_one (norm_nonneg q) hq_norm).comp_injective
            (add_left_injective 1)).mul_left 4
        refine hs_geom.of_norm_bounded_eventually ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq_norm).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))] with k hk
        have hqk_norm : ‖q ^ (k + 1)‖ ≤ 1 / 2 := by
          rw [norm_pow, pow_succ']; nlinarith [norm_nonneg q, pow_nonneg (norm_nonneg q) k]
        rw [Real.log_pow, Nat.cast_ofNat, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1_sub : 1 - ‖q ^ (k + 1)‖ ≤ ‖1 - q ^ (k + 1)‖ := by
          simpa using norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
        have h1_add : ‖1 - q ^ (k + 1)‖ ≤ 1 + ‖q ^ (k + 1)‖ := by
          simpa using norm_sub_le (1 : ℂ) (q ^ (k + 1))
        have hlog_abs : |Real.log ‖1 - q ^ (k + 1)‖| ≤ 2 * ‖q ^ (k + 1)‖ := by
          rw [abs_le]
          constructor
          · have hge : 1 - ‖q ^ (k + 1)‖ ≥ 1 / 2 := by linarith
            have h1 : Real.log (1 - ‖q ^ (k + 1)‖) ≤ Real.log ‖1 - q ^ (k + 1)‖ :=
              Real.log_le_log (by linarith) h1_sub
            have h2 : -2 * ‖q ^ (k + 1)‖ ≤ Real.log (1 - ‖q ^ (k + 1)‖) := by
              have hinv := Real.log_le_sub_one_of_pos
                (inv_pos.mpr (by linarith : 0 < 1 - ‖q ^ (k + 1)‖))
              rw [Real.log_inv] at hinv
              have hpos1 : 0 < 1 - ‖q ^ (k + 1)‖ := by linarith
              have hbound : (1 - ‖q ^ (k + 1)‖)⁻¹ - 1 ≤ 2 * ‖q ^ (k + 1)‖ := by
                rw [inv_eq_one_div, div_sub_one hpos1.ne', div_le_iff₀ hpos1]
                nlinarith
              linarith
            linarith
          · exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        rw [norm_pow] at hlog_abs
        linarith
      have hp_exp := Real.hasProd_of_hasSum_log hpos_k hsum_log.hasSum
      have heq_exp := hp_norm.unique hp_exp
      rw [heq_exp, Real.log_exp]
    have heta_norm :
        ‖ModularForm.eta zQ‖ ^ 2 =
          Real.exp (-Real.pi * √(-Q.discrim) / (12 * Q.a)) *
            ‖∏' k : ℕ, (1 - q ^ (k + 1))‖ ^ 2 := by
      rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, norm_mul, mul_pow, Complex.norm_exp]
      have hre : (2 * Real.pi * I * zQ / 24).re = -Real.pi * zQ.im / 12 := by
        simp [mul_comm, mul_left_comm]
        ring
      rw [hre, formRoot_im, ← Real.exp_nat_mul]
      have hpow_arg : (2 : ℕ) * (-Real.pi * (√(-Q.discrim) / (2 * Q.a)) / 12) =
          -Real.pi * √(-Q.discrim) / (12 * Q.a) := by
        push_cast; field_simp [ha.ne']
      rw [hpow_arg]
    have hprod_ne : ‖∏' k : ℕ, (1 - q ^ (k + 1))‖ ^ 2 ≠ 0 := by
      intro h0
      have heta0 : ‖ModularForm.eta zQ‖ ^ 2 = 0 := by rw [heta_norm, h0, mul_zero]
      exact ModularForm.eta_ne_zero hzQ_im (norm_eq_zero.mp (sq_eq_zero_iff.mp heta0))
    rw [mul_add, hfirst, htsum_eq, houter, heta_norm,
      Real.log_mul (Real.exp_ne_zero _) hprod_ne, Real.log_exp]
    ring
  rw [hL1_eq] at hscale
  refine hscale.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  dsimp only [Function.comp_def]
  have hreal_part :
      (epsteinZeta Q s - 2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) +
          2 * riemannZeta (2 * s - 1) * (kroneckerF Q s : ℂ)).re +
        (2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s)).re =
      (epsteinZeta Q s).re + 2 * (riemannZeta (2 * s - 1)).re * kroneckerF Q s := by
    have hc :
        epsteinZeta Q s - 2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) +
          2 * riemannZeta (2 * s - 1) * (kroneckerF Q s : ℂ) +
        2 * ((Q.a : ℂ) ^ (-(s : ℂ))) * riemannZeta (2 * s) =
        epsteinZeta Q s + 2 * riemannZeta (2 * s - 1) * (kroneckerF Q s : ℂ) := by ring
    rw [← add_re, hc, add_re, mul_assoc,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, mul_comm (riemannZeta _),
      Complex.re_ofReal_mul]
    ring
  rw [hreal_part]

/-- **Proposition 3.1 (`\label{kronecker}`, Kronecker's first limit formula)** of Fernando Chamizo,
*A simple evaluation of a theta value and the Kronecker limit formula* (`arXiv:2107.07245`):
for any positive definite real binary quadratic form `Q(x, y) = a x² + b x y + c y²` with
`a > 0` and `D = 4ac - b² = -Q.discrim > 0`,
$$\lim_{s \to 1^+} \left(\frac{\sqrt{D}}{4\pi}\zeta(s, Q) - \zeta(2s - 1)\right)
  = \log \frac{\sqrt{a/D}}{|\eta(z_Q)|^2}, \qquad z_Q = \frac{-b + i\sqrt{D}}{2a}.$$ -/
theorem kroneckerLimitFormula {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hD : 0 < -Q.discrim) :
    Tendsto
      (fun s : ℝ ↦
        √(-Q.discrim) / (4 * Real.pi) * (epsteinZeta Q s).re - (riemannZeta (2 * s - 1)).re)
      (𝓝[>] (1 : ℝ))
      (𝓝 (Real.log (√(Q.a / (-Q.discrim)) / ‖ModularForm.eta (formRoot Q ha hD : ℂ)‖ ^ 2))) := by
  have hsub := (kronecker_L1 ha hD).sub (tendsto_kronecker_L2 ha hD)
  have hlim :
      -Real.log (‖ModularForm.eta (formRoot Q ha hD : ℂ)‖ ^ 2) -
        (-Real.log √(Q.a / (-Q.discrim))) =
      Real.log (√(Q.a / (-Q.discrim)) / ‖ModularForm.eta (formRoot Q ha hD : ℂ)‖ ^ 2) := by
    have heta_ne : ‖ModularForm.eta (formRoot Q ha hD : ℂ)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (ModularForm.eta_ne_zero (formRoot Q ha hD).2))
    have hsqrt_ne : √(Q.a / (-Q.discrim)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos ha hD)).ne'
    rw [Real.log_div hsqrt_ne heta_ne]
    ring
  rw [hlim] at hsub
  refine hsub.congr fun s ↦ ?_
  ring

end Papers.arxiv_2107_07245
