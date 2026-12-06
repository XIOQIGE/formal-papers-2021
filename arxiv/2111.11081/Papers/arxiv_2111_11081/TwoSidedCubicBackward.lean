module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.TwoSidedCubicBinet

import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2111_11081.Basic
import Papers.arxiv_2111_11081.DiophantineBounds

/-!
# Baker–Wüstholz Finiteness for the Backward Cubic Branch (Case 2 of Section 5)

This module formalizes Case 2 ($n, m < 0$ when $\alpha > 1$) of Section 5
(`Proof of Corllary \ref{c:Bravo}`) of Attila Pethő, *"Common values of a class of linear
recurrences"*, `arXiv:2111.11081`:

* `finite_bwdCubic_selfEqualities`: Proves that for $\alpha > 1$, there are only finitely many
  pairs $(n, m) \in \mathbb{N}^2$ with $n \neq m$ and $f_{-n} = f_{-m}$, combining the
  subdominant-decay bound for $f_{-v-d} - f_{-v}$ with Baker–Wüstholz linear forms in
  logarithms (`NumberField.bakerWustholz_norm_prod_zpow_sub_one`) over the fixed number field
  $\mathbb{Q}(B_1, \overline{B_1}, \beta, \overline{\beta}, \|\beta\|)$.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Polynomial Topology NumberField IntermediateField

namespace Papers.arxiv_2111_11081

private lemma norm_complex_log_le_of_bounds {w : ℂ} (hw_lo : (1 / 2 : ℝ) ≤ ‖w‖) (hw_hi : ‖w‖ ≤ 2) :
    ‖Complex.log w‖ ≤ Real.log 2 + Real.pi := by
  have hw_pos : 0 < ‖w‖ := by linarith
  have habs_log : |Real.log ‖w‖| ≤ Real.log 2 := by
    rw [abs_le]
    refine ⟨?_, Real.log_le_log hw_pos hw_hi⟩
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log ‖w‖ := Real.log_le_log (by norm_num) hw_lo
    rw [one_div, Real.log_inv] at h1
    linarith
  calc ‖Complex.log w‖
      ≤ |(Complex.log w).re| + |(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ Real.log 2 + Real.pi := add_le_add habs_log (Complex.abs_arg_le_pi w)

private lemma absLogHeight₁_nonneg_of_isAlgebraic {F : Type*} [Field F] [CharZero F]
    (σ : F →+* ℂ) {x : F} (hx : IsAlgebraic ℚ (σ x)) :
    0 ≤ NumberField.absLogHeight₁ x := by
  rw [← NumberField.absLogHeight₁_map σ x]
  rcases eq_or_ne (σ x) 0 with h0 | hx0
  · rw [h0, NumberField.absLogHeight₁_zero]
  · have h1 : NumberField.absLogHeight₁ (1 : ℂ) ≤
        NumberField.absLogHeight₁ (σ x) + NumberField.absLogHeight₁ (σ x)⁻¹ := by
      rw [← mul_inv_cancel₀ hx0]
      exact weilHeight_mul_le hx hx.inv
    rw [NumberField.absLogHeight₁_one, NumberField.absLogHeight₁_inv] at h1
    linarith

private lemma bwdCubic_baker_contradiction
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {α : ℝ} (hα_gt : 1 < α)
    {B₁ β : ℂ} {B₃ : ℝ} (hB₁_ne : B₁ ≠ 0) (hB₃_ne : B₃ ≠ 0)
    (hB₁_alg : IsAlgebraic ℚ B₁) (hB1c_alg : IsAlgebraic ℚ (starRingEnd ℂ B₁))
    (hβ_alg : IsAlgebraic ℚ β) (hβc_alg : IsAlgebraic ℚ (starRingEnd ℂ β))
    (hβ_gt : 1 < ‖β‖)
    {r : ℝ} {z : ℂ} (hr_def : r = ‖β‖) (hz_norm : ‖z‖ = 1) (hz_ne : z ≠ 0)
    (hβ_eq : β = (r : ℂ) * z) (hβc_eq : starRingEnd ℂ β = (r : ℂ) * z⁻¹)
    {kB₁ kB₁c kβ kβc kz : K}
    (hkB₁ : σ kB₁ = B₁) (hkB₁c : σ kB₁c = starRingEnd ℂ B₁)
    (hkβ : σ kβ = β) (hkβc : σ kβc = starRingEnd ℂ β) (hkz : σ kz = z)
    (hkz_ne : kz ≠ 0)
    {C_d : ℝ} (hCd_pos : 0 < C_d)
    {v d : ℕ} (hv_ge3 : (3 : ℝ) ≤ (v : ℝ)) (hd : 1 ≤ d)
    (hd_le : (d : ℝ) ≤ C_d * Real.log v)
    (hbin_eq :
      B₁ * β ^ (v + d) + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ (v + d) +
        (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ (v + d) =
      B₁ * β ^ v + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ v +
        (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ v)
    (hv_small :
      (Real.log (2 * |B₃| / (‖B₁‖ * (r - 1))) +
        (3 * (1 + NumberField.bakerWustholzConst 3 (Module.finrank ℚ K) *
          ((Real.log 2 + Real.pi + 1) *
            (NumberField.bakerModifiedHeight σ kz *
              (C_d * (NumberField.absLogHeight₁ kB₁ + NumberField.absLogHeight₁ kB₁ +
                NumberField.absLogHeight₁ kB₁c + NumberField.absLogHeight₁ kB₁c +
                NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc +
                3 * Real.log 2 + Real.pi + 2)))) *
          (Real.log 3 + 1))) * (Real.log v) ^ 2) / (v : ℝ) < Real.log (α * r)) :
    False := by
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hr_gt1 : 1 < r := hr_def ▸ hβ_gt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hv_ge_e : Real.exp 1 ≤ (v : ℝ) := by linarith [Real.exp_one_lt_three]
  have hlogv_ge1 : 1 ≤ Real.log (v : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (v : ℝ) := Real.log_le_log (Real.exp_pos 1) hv_ge_e
  let H_z : ℝ := NumberField.bakerModifiedHeight σ kz
  have hHz_pos : 0 < H_z := by
    dsimp only [H_z]
    rw [NumberField.bakerModifiedHeight_def]
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ))
      ((le_max_right _ _).trans (le_max_right _ _))
  let H_base : ℝ :=
    NumberField.absLogHeight₁ kB₁ + NumberField.absLogHeight₁ kB₁ +
      NumberField.absLogHeight₁ kB₁c + NumberField.absLogHeight₁ kB₁c +
      NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc +
      3 * Real.log 2 + Real.pi + 2
  have hHbase_pos : 0 < H_base := by
    dsimp only [H_base]
    have h1 := absLogHeight₁_nonneg_of_isAlgebraic σ (hkB₁.symm ▸ hB₁_alg)
    have h2 := absLogHeight₁_nonneg_of_isAlgebraic σ (hkB₁c.symm ▸ hB1c_alg)
    have h3 := absLogHeight₁_nonneg_of_isAlgebraic σ (hkβ.symm ▸ hβ_alg)
    have h4 := absLogHeight₁_nonneg_of_isAlgebraic σ (hkβc.symm ▸ hβc_alg)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [Real.pi_pos]
  let C_bw0 : ℝ := NumberField.bakerWustholzConst 3 (Module.finrank ℚ K)
  have hCbw0_pos : 0 < C_bw0 := NumberField.bakerWustholzConst_pos (by norm_num) Module.finrank_pos
  let C_u : ℝ := 2 * |B₃| / (‖B₁‖ * (r - 1))
  have hCu_pos : 0 < C_u :=
    div_pos (mul_pos zero_lt_two (abs_pos.mpr hB₃_ne))
      (mul_pos (norm_pos_iff.mpr hB₁_ne) (by linarith))
  let C_bw1 : ℝ :=
    3 * (1 + C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) * (Real.log 3 + 1))
  have hCbw1_pos : 0 < C_bw1 := by
    dsimp only [C_bw1]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  let numK : K := -(kB₁ * kβ ^ d - kB₁)
  let denK : K := kB₁c * kβc ^ d - kB₁c
  have hnum_σ : σ numK = -(B₁ * β ^ d - B₁) := by
    dsimp only [numK]
    simp only [map_neg, map_sub, map_mul, map_pow, hkB₁, hkβ]
  have hden_σ : σ denK = starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ d - starRingEnd ℂ B₁ := by
    dsimp only [denK]
    simp only [map_sub, map_mul, map_pow, hkB₁c, hkβc]
  have hden_ne : denK ≠ 0 := by
    intro h0
    have hval : σ denK = 0 := by rw [h0, map_zero]
    rw [hden_σ] at hval
    have hfac0 : starRingEnd ℂ B₁ * ((starRingEnd ℂ β) ^ d - 1) = 0 := by linear_combination hval
    rcases mul_eq_zero.mp hfac0 with h1 | h2
    · simp only [map_eq_zero] at h1
      exact hB₁_ne h1
    · have hnorm := congrArg norm (sub_eq_zero.mp h2)
      rw [norm_pow, Complex.norm_conj, norm_one] at hnorm
      have hgt : 1 < ‖β‖ ^ d := one_lt_pow₀ hβ_gt (by omega)
      linarith
  have hnum_ne : numK ≠ 0 := by
    intro h0
    have hval : σ numK = 0 := by rw [h0, map_zero]
    rw [hnum_σ] at hval
    have hfac0 : B₁ * (β ^ d - 1) = 0 := by linear_combination -hval
    rcases mul_eq_zero.mp hfac0 with h1 | h2
    · exact hB₁_ne h1
    · have hnorm := congrArg norm (sub_eq_zero.mp h2)
      rw [norm_pow, norm_one] at hnorm
      have hgt : 1 < ‖β‖ ^ d := one_lt_pow₀ hβ_gt (by omega)
      linarith
  let ηK : K := numK / denK
  have hη_ne : ηK ≠ 0 := div_ne_zero hnum_ne hden_ne
  have hden_val_ge : ‖B₁‖ * (r - 1) ≤ ‖σ denK‖ := by
    have hden_eq : σ denK = starRingEnd ℂ B₁ * ((starRingEnd ℂ β) ^ d - 1) := by
      rw [hden_σ]
      ring
    rw [hden_eq, norm_mul, Complex.norm_conj]
    have htri : ‖(starRingEnd ℂ β) ^ d‖ - ‖(1 : ℂ)‖ ≤ ‖(starRingEnd ℂ β) ^ d - 1‖ :=
      norm_sub_norm_le _ _
    rw [norm_pow, Complex.norm_conj, norm_one, ← hr_def] at htri
    have hrd : r ≤ r ^ d := by
      calc r = r ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ r ^ d := pow_le_pow_right₀ hr_gt1.le hd
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg B₁)
  have hden_val_pos : 0 < ‖σ denK‖ :=
    lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hB₁_ne) (by linarith)) hden_val_ge
  have hlin_id :
      σ denK * (σ ηK * z ^ (2 * v) - 1) * (r : ℂ) ^ v =
        (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ v * (((α : ℂ)⁻¹) ^ d - 1) * z ^ v := by
    have hη_val : σ denK * σ ηK = σ numK := by
      rw [← map_mul, show denK * ηK = numK from mul_div_cancel₀ numK hden_ne]
    calc σ denK * (σ ηK * z ^ (2 * v) - 1) * (r : ℂ) ^ v
        = (σ denK * σ ηK) * z ^ (2 * v) * (r : ℂ) ^ v - σ denK * (r : ℂ) ^ v := by ring
      _ = σ numK * z ^ (2 * v) * (r : ℂ) ^ v - σ denK * (r : ℂ) ^ v := by rw [hη_val]
      _ = z ^ v * ((B₁ * ((r : ℂ) ^ v * z ^ v) + starRingEnd ℂ B₁ * ((r : ℂ) ^ v * (z⁻¹) ^ v)) -
            (B₁ * ((r : ℂ) ^ (v + d) * z ^ (v + d)) +
              starRingEnd ℂ B₁ * ((r : ℂ) ^ (v + d) * (z⁻¹) ^ (v + d)))) := by
          rw [hnum_σ, hden_σ]
          have hz_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
          have hpow_z : z ^ (2 * v) = z ^ v * z ^ v := by rw [two_mul, pow_add]
          have hpow_zinv : z ^ v * (z⁻¹) ^ v = 1 := by
            rw [← mul_pow, hz_inv, one_pow]
          rw [hβc_eq, hβ_eq]
          simp only [mul_pow, pow_add (r : ℂ) v d, pow_add z v d, pow_add (z⁻¹) v d]
          linear_combination
            -(B₁ * (r : ℂ) ^ v * (r : ℂ) ^ d * z ^ d) * hpow_z +
            (B₁ * (r : ℂ) ^ v) * hpow_z +
            (starRingEnd ℂ B₁ * (r : ℂ) ^ v * (r : ℂ) ^ d * (z⁻¹) ^ d) * hpow_zinv -
            (starRingEnd ℂ B₁ * (r : ℂ) ^ v) * hpow_zinv
      _ = z ^ v * ((B₁ * β ^ v + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ v) -
            (B₁ * β ^ (v + d) + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ (v + d))) := by
          rw [hβc_eq, hβ_eq]
          simp only [mul_pow]
      _ = (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ v * (((α : ℂ)⁻¹) ^ d - 1) * z ^ v := by
          have hdiff : (B₁ * β ^ v + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ v) -
              (B₁ * β ^ (v + d) + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ (v + d)) =
              (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ v * (((α : ℂ)⁻¹) ^ d - 1) := by
            rw [pow_add β v d, pow_add (starRingEnd ℂ β) v d] at hbin_eq ⊢
            linear_combination -hbin_eq
          rw [hdiff]
          ring
  have hform_ne : σ ηK * z ^ (2 * v) - 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hlin_id
    have hαinv_ne : (α : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne')
    have h1_sub_ne : ((α : ℂ)⁻¹) ^ d - 1 ≠ 0 := by
      intro h1
      have hnorm := congrArg norm (sub_eq_zero.mp h1)
      rw [norm_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hnorm
      have hlt1 : (α⁻¹) ^ d < 1 := pow_lt_one₀ (inv_nonneg.mpr hα_pos.le)
        (inv_lt_one_of_one_lt₀ hα_gt) (by omega)
      linarith
    have hprod_ne : (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ v * (((α : ℂ)⁻¹) ^ d - 1) * z ^ v ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hB₃_ne)
        (pow_ne_zero v hαinv_ne)) h1_sub_ne) (pow_ne_zero v hz_ne)
    exact hprod_ne hlin_id.symm
  have hupper_norm : ‖σ ηK * z ^ (2 * v) - 1‖ ≤ C_u * ((α * r)⁻¹) ^ v := by
    have hnorm_eq := congrArg norm hlin_id
    simp only [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, Real.norm_eq_abs, norm_inv, abs_of_pos hα_pos] at hnorm_eq
    have h1_sub_le : ‖((α : ℂ)⁻¹) ^ d - 1‖ ≤ 2 := by
      calc ‖((α : ℂ)⁻¹) ^ d - 1‖ ≤ ‖((α : ℂ)⁻¹) ^ d‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = (α⁻¹) ^ d + 1 := by
          rw [norm_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        _ ≤ 1 + 1 := by
          gcongr
          exact pow_le_one₀ (inv_nonneg.mpr hα_pos.le) (inv_le_one_of_one_le₀ hα_gt.le)
        _ = 2 := by norm_num
    have hden_r_pos : 0 < ‖σ denK‖ * r ^ v := mul_pos hden_val_pos (pow_pos hr_pos v)
    have hstep1 : ‖σ ηK * z ^ (2 * v) - 1‖ ≤
        (|B₃| * (α⁻¹) ^ v * 2) / (‖σ denK‖ * r ^ v) := by
      rw [le_div_iff₀ hden_r_pos]
      calc ‖σ ηK * z ^ (2 * v) - 1‖ * (‖σ denK‖ * r ^ v)
          = ‖σ denK‖ * ‖σ ηK * z ^ (2 * v) - 1‖ * r ^ v := by ring
        _ = |B₃| * (α⁻¹) ^ v * ‖((α : ℂ)⁻¹) ^ d - 1‖ := hnorm_eq
        _ ≤ |B₃| * (α⁻¹) ^ v * 2 := mul_le_mul_of_nonneg_left h1_sub_le (by positivity)
    have hstep2 : (|B₃| * (α⁻¹) ^ v * 2) / (‖σ denK‖ * r ^ v) ≤
        (2 * |B₃| / (‖B₁‖ * (r - 1))) * ((α⁻¹) ^ v / r ^ v) := by
      rw [div_mul_div_comm]
      have ha_nn : 0 ≤ 2 * |B₃| * (α⁻¹) ^ v := by positivity
      have hb_pos : 0 < ‖B₁‖ * (r - 1) * r ^ v :=
        mul_pos (mul_pos (norm_pos_iff.mpr hB₁_ne) (by linarith)) (pow_pos hr_pos v)
      have hnum_eq : |B₃| * (α⁻¹) ^ v * 2 = 2 * |B₃| * (α⁻¹) ^ v := by ring
      rw [hnum_eq]
      exact div_le_div_of_nonneg_left ha_nn hb_pos
        (mul_le_mul_of_nonneg_right hden_val_ge (pow_nonneg hr_pos.le v))
    have hmul_inv : C_u * ((α * r)⁻¹) ^ v =
        (2 * |B₃| / (‖B₁‖ * (r - 1))) * ((α⁻¹) ^ v / r ^ v) := by
      dsimp only [C_u]
      rw [mul_inv, mul_pow, div_eq_mul_inv]
      ring
    rw [hmul_inv]
    exact hstep1.trans hstep2
  have hη_height : NumberField.bakerModifiedHeight σ ηK ≤ C_d * H_base * Real.log v := by
    have hnum_h : NumberField.absLogHeight₁ numK ≤
        NumberField.absLogHeight₁ kB₁ + (d : ℝ) * NumberField.absLogHeight₁ kβ +
          NumberField.absLogHeight₁ kB₁ + Real.log 2 := by
      rw [← NumberField.absLogHeight₁_map σ numK,
        ← NumberField.absLogHeight₁_map σ kB₁,
        ← NumberField.absLogHeight₁_map σ kβ,
        hnum_σ, hkB₁, hkβ]
      have hval : -(B₁ * β ^ d - B₁) = B₁ - B₁ * β ^ d := by ring
      rw [hval]
      calc NumberField.absLogHeight₁ (B₁ - B₁ * β ^ d)
          ≤ NumberField.absLogHeight₁ B₁ + NumberField.absLogHeight₁ (B₁ * β ^ d) + Real.log 2 :=
            weilHeight_sub_le hB₁_alg (hB₁_alg.mul (hβ_alg.pow d))
        _ ≤ NumberField.absLogHeight₁ B₁ +
              (NumberField.absLogHeight₁ B₁ + NumberField.absLogHeight₁ (β ^ d)) +
              Real.log 2 := by
            gcongr
            exact weilHeight_mul_le hB₁_alg (hβ_alg.pow d)
        _ = NumberField.absLogHeight₁ B₁ + (d : ℝ) * NumberField.absLogHeight₁ β +
              NumberField.absLogHeight₁ B₁ + Real.log 2 := by
            rw [weilHeight_pow_eq]
            ring
    have hden_h : NumberField.absLogHeight₁ denK ≤
        NumberField.absLogHeight₁ kB₁c + (d : ℝ) * NumberField.absLogHeight₁ kβc +
          NumberField.absLogHeight₁ kB₁c + Real.log 2 := by
      rw [← NumberField.absLogHeight₁_map σ denK,
        ← NumberField.absLogHeight₁_map σ kB₁c,
        ← NumberField.absLogHeight₁_map σ kβc,
        hden_σ, hkB₁c, hkβc]
      calc NumberField.absLogHeight₁ (starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ d - starRingEnd ℂ B₁)
          ≤ NumberField.absLogHeight₁ (starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ d) +
              NumberField.absLogHeight₁ (starRingEnd ℂ B₁) + Real.log 2 :=
            weilHeight_sub_le (hB1c_alg.mul (hβc_alg.pow d)) hB1c_alg
        _ ≤ (NumberField.absLogHeight₁ (starRingEnd ℂ B₁) +
              NumberField.absLogHeight₁ ((starRingEnd ℂ β) ^ d)) +
              NumberField.absLogHeight₁ (starRingEnd ℂ B₁) + Real.log 2 := by
            gcongr
            exact weilHeight_mul_le hB1c_alg (hβc_alg.pow d)
        _ = NumberField.absLogHeight₁ (starRingEnd ℂ B₁) +
              (d : ℝ) * NumberField.absLogHeight₁ (starRingEnd ℂ β) +
              NumberField.absLogHeight₁ (starRingEnd ℂ B₁) + Real.log 2 := by
            rw [weilHeight_pow_eq]
    have hη_log :
        NumberField.absLogHeight₁ ηK ≤ (d : ℝ) * (H_base - (Real.log 2 + Real.pi + 1)) := by
      rw [← NumberField.absLogHeight₁_map σ ηK]
      have hval : σ ηK = (σ numK) / (σ denK) := map_div₀ σ numK denK
      have hnum_alg : IsAlgebraic ℚ (σ numK) := by
        rw [hnum_σ]
        exact ((hB₁_alg.mul (hβ_alg.pow d)).sub hB₁_alg).neg
      have hden_alg : IsAlgebraic ℚ (σ denK) := by
        rw [hden_σ]
        exact (hB1c_alg.mul (hβc_alg.pow d)).sub hB1c_alg
      rw [hval]
      have h1 : NumberField.absLogHeight₁ ((σ numK) / (σ denK)) ≤
          NumberField.absLogHeight₁ numK + NumberField.absLogHeight₁ denK := by
        rw [← NumberField.absLogHeight₁_map σ numK, ← NumberField.absLogHeight₁_map σ denK]
        exact weilHeight_div_le hnum_alg hden_alg
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hB1_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkB₁.symm ▸ hB₁_alg)
      have hB1c_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkB₁c.symm ▸ hB1c_alg)
      have hβ_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkβ.symm ▸ hβ_alg)
      have hβc_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkβc.symm ▸ hβc_alg)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
      have hsum_le :
          NumberField.absLogHeight₁ numK + NumberField.absLogHeight₁ denK ≤
            (d : ℝ) * (H_base - (Real.log 2 + Real.pi + 1)) := by
        have h_coeff_le :
            2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
              NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc +
              2 * Real.log 2 ≤
            2 * (H_base - (Real.log 2 + Real.pi + 1)) := by
          dsimp only [H_base]
          linarith
        have h_num_den :
            NumberField.absLogHeight₁ numK + NumberField.absLogHeight₁ denK ≤
              (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                2 * Real.log 2) +
              (d : ℝ) * (NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc) := by
          linarith
        have h_const_mul :
            2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
              2 * Real.log 2 ≤
            (d : ℝ) * (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
              2 * Real.log 2) := by
          calc 2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                  2 * Real.log 2
              = 1 * (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                  2 * Real.log 2) := (one_mul _).symm
            _ ≤ (d : ℝ) * (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                  2 * Real.log 2) :=
                mul_le_mul_of_nonneg_right hd_ge1 (by linarith)
        have h_base_ge :
            (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
              2 * Real.log 2) +
            (NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc) ≤
            H_base - (Real.log 2 + Real.pi + 1) := by
          dsimp only [H_base]
          linarith
        calc NumberField.absLogHeight₁ numK + NumberField.absLogHeight₁ denK
            ≤ (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                2 * Real.log 2) +
              (d : ℝ) * (NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc) := h_num_den
          _ ≤ (d : ℝ) * (2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                2 * Real.log 2) +
              (d : ℝ) * (NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc) := by
              linarith
          _ = (d : ℝ) * ((2 * NumberField.absLogHeight₁ kB₁ + 2 * NumberField.absLogHeight₁ kB₁c +
                2 * Real.log 2) +
              (NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc)) := by ring
          _ ≤ (d : ℝ) * (H_base - (Real.log 2 + Real.pi + 1)) :=
              mul_le_mul_of_nonneg_left h_base_ge (zero_le_one.trans hd_ge1)
      exact h1.trans hsum_le
    rw [NumberField.bakerModifiedHeight_def]
    have hdK : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog_η : ‖Complex.log (σ ηK)‖ / (Module.finrank ℚ K : ℝ) ≤ Real.log 2 + Real.pi := by
      have h1 : ‖Complex.log (σ ηK)‖ ≤ Real.log 2 + Real.pi := by
        have hnorm_η : ‖σ ηK‖ ≤ 2 := by
          have htri : ‖σ ηK * z ^ (2 * v)‖ - ‖(1 : ℂ)‖ ≤ ‖σ ηK * z ^ (2 * v) - 1‖ :=
            norm_sub_norm_le _ _
          rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, norm_one] at htri
          have hcu_le1 : C_u * ((α * r)⁻¹) ^ v ≤ 1 := by
            have hlog_cu : Real.log C_u + C_bw1 * (Real.log v) ^ 2 < Real.log (α * r) * (v : ℝ) :=
              (div_lt_iff₀ (by positivity : (0 : ℝ) < (v : ℝ))).mp hv_small
            have hlog_le0 : Real.log (C_u * ((α * r)⁻¹) ^ v) ≤ Real.log 1 := by
              rw [Real.log_mul hCu_pos.ne' (pow_ne_zero v (inv_ne_zero (by positivity))),
                Real.log_pow, Real.log_inv, Real.log_one]
              have : 0 ≤ C_bw1 * (Real.log v) ^ 2 := by positivity
              linarith
            exact (Real.log_le_log_iff
              (mul_pos hCu_pos (pow_pos (inv_pos.mpr (by positivity)) v)) zero_lt_one).mp hlog_le0
          linarith
        have hnorm_ge_half : (1 / 2 : ℝ) ≤ ‖σ ηK‖ := by
          have htri : ‖(1 : ℂ)‖ - ‖σ ηK * z ^ (2 * v)‖ ≤ ‖σ ηK * z ^ (2 * v) - 1‖ := by
            rw [norm_sub_rev]
            exact norm_sub_norm_le _ _
          rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, norm_one] at htri
          have hcu_le_half : C_u * ((α * r)⁻¹) ^ v ≤ 1 / 2 := by
            have hlog_cu : Real.log C_u + C_bw1 * (Real.log v) ^ 2 < Real.log (α * r) * (v : ℝ) :=
              (div_lt_iff₀ (by positivity : (0 : ℝ) < (v : ℝ))).mp hv_small
            have hlog_le_half : Real.log (C_u * ((α * r)⁻¹) ^ v) ≤ Real.log (1 / 2 : ℝ) := by
              rw [Real.log_mul hCu_pos.ne' (pow_ne_zero v (inv_ne_zero (by positivity))),
                Real.log_pow, Real.log_inv]
              have hcbw1_ge3 : 3 ≤ C_bw1 := by
                dsimp only [C_bw1]
                have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
                have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
                have hpi : 0 < Real.pi := Real.pi_pos
                have hterm : 0 ≤ C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
                    (Real.log 3 + 1) := by positivity
                linarith
              have hlog_sq : 1 ≤ (Real.log v) ^ 2 := by
                calc (1 : ℝ) = 1 ^ 2 := by norm_num
                  _ ≤ (Real.log v) ^ 2 := sq_le_sq.mpr (by
                    rw [abs_one, abs_of_nonneg (zero_le_one.trans hlogv_ge1)]
                    exact hlogv_ge1)
              have hcbw_ge : 1 ≤ C_bw1 * (Real.log v) ^ 2 := by
                calc (1 : ℝ) ≤ 3 * 1 := by norm_num
                  _ ≤ C_bw1 * (Real.log v) ^ 2 :=
                    mul_le_mul hcbw1_ge3 hlog_sq zero_le_one (by linarith)
              have hlog_half : -1 ≤ Real.log (1 / 2 : ℝ) := by
                rw [one_div, Real.log_inv]
                linarith [Real.log_two_lt_d9]
              linarith
            exact (Real.log_le_log_iff
              (mul_pos hCu_pos (pow_pos (inv_pos.mpr (by positivity)) v))
              (by norm_num)).mp hlog_le_half
          linarith
        exact norm_complex_log_le_of_bounds hnorm_ge_half hnorm_η
      exact (div_le_self (by positivity) hdK).trans h1
    have hlog_le_d : Real.log 2 + Real.pi ≤ (d : ℝ) * (Real.log 2 + Real.pi + 1) := by
      have hpos : 0 ≤ Real.log 2 + Real.pi + 1 := by
        linarith [Real.log_nonneg one_le_two, Real.pi_pos]
      calc Real.log 2 + Real.pi ≤ 1 * (Real.log 2 + Real.pi + 1) := by linarith
        _ ≤ (d : ℝ) * (Real.log 2 + Real.pi + 1) := mul_le_mul_of_nonneg_right hd_ge1 hpos
    have hH_ge_logpi : Real.log 2 + Real.pi + 1 ≤ H_base := by
      dsimp only [H_base]
      have hB1_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkB₁.symm ▸ hB₁_alg)
      have hB1c_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkB₁c.symm ▸ hB1c_alg)
      have hβ_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkβ.symm ▸ hβ_alg)
      have hβc_nn := absLogHeight₁_nonneg_of_isAlgebraic σ (hkβc.symm ▸ hβc_alg)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [Real.pi_pos]
    have h1 :
        max (NumberField.absLogHeight₁ ηK)
          (max (‖Complex.log (σ ηK)‖ / (Module.finrank ℚ K : ℝ))
            (1 / (Module.finrank ℚ K : ℝ))) ≤ (d : ℝ) * H_base := by
      refine max_le ?_ (max_le ?_ ?_)
      · calc NumberField.absLogHeight₁ ηK
            ≤ (d : ℝ) * (H_base - (Real.log 2 + Real.pi + 1)) := hη_log
          _ ≤ (d : ℝ) * H_base :=
              mul_le_mul_of_nonneg_left
                (by linarith [Real.log_nonneg one_le_two, Real.pi_pos])
                (zero_le_one.trans hd_ge1)
      · calc ‖Complex.log (σ ηK)‖ / (Module.finrank ℚ K : ℝ)
            ≤ Real.log 2 + Real.pi := hlog_η
          _ ≤ (d : ℝ) * (Real.log 2 + Real.pi + 1) := hlog_le_d
          _ ≤ (d : ℝ) * H_base :=
              mul_le_mul_of_nonneg_left hH_ge_logpi (zero_le_one.trans hd_ge1)
      · calc 1 / (Module.finrank ℚ K : ℝ) ≤ 1 / 1 := div_le_div₀ zero_le_one le_rfl zero_lt_one hdK
          _ ≤ (d : ℝ) * H_base := by
              have hH_ge1 : (1 : ℝ) ≤ H_base := by
                linarith [Real.log_nonneg one_le_two, Real.pi_pos]
              calc (1 : ℝ) / 1 = 1 * 1 := by norm_num
                _ ≤ (d : ℝ) * H_base := mul_le_mul hd_ge1 hH_ge1 zero_le_one (by positivity)
    calc max (NumberField.absLogHeight₁ ηK)
          (max (‖Complex.log (σ ηK)‖ / (Module.finrank ℚ K : ℝ))
            (1 / (Module.finrank ℚ K : ℝ)))
        ≤ (d : ℝ) * H_base := h1
      _ ≤ (C_d * Real.log v) * H_base := mul_le_mul_of_nonneg_right hd_le hHbase_pos.le
      _ = C_d * H_base * Real.log v := by ring
  let α_vec : Fin 2 → K := ![kz, ηK]
  let b_vec : Fin 2 → ℤ := ![(2 * v : ℤ), 1]
  have hα_vec_ne : ∀ i : Fin 2, α_vec i ≠ 0 := by
    intro i
    fin_cases i
    · exact hkz_ne
    · exact hη_ne
  have hprod_eq : (∏ i : Fin 2, σ (α_vec i) ^ b_vec i) = σ ηK * z ^ (2 * v) := by
    rw [Fin.prod_univ_two]
    simp only [α_vec, b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, hkz]
    norm_cast
    ring
  have hprod_ne1 : (∏ i : Fin 2, σ (α_vec i) ^ b_vec i) ≠ 1 := by
    intro h1
    rw [hprod_eq] at h1
    exact hform_ne (sub_eq_zero.mpr h1)
  have hsup_le : (max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ)) ≤
      (v : ℝ) ^ 2 := by
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs) ≤ 2 * v := by
      have hv_pos : 1 ≤ v := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (v : ℝ))
      rw [Finset.sup_le_iff]
      intro i _
      fin_cases i
      · simp [b_vec, Int.natAbs_mul]
      · simp [b_vec]
        omega
    have hmax_le :
        (max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ)) ≤
          2 * (v : ℝ) := by
      refine max_le (by linarith) ?_
      have hcast : ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ) ≤ (2 * v : ℕ) := by
        exact_mod_cast hsup
      push_cast at hcast
      exact hcast
    have hv_sq : 3 * (v : ℝ) ≤ (v : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hv_ge3 (by linarith)
    linarith
  have hbw := NumberField.bakerWustholz_norm_prod_zpow_sub_one σ α_vec hα_vec_ne b_vec hprod_ne1
  rw [hprod_eq] at hbw
  have hmult_nonneg : 0 ≤ NumberField.bakerWustholzMultConst σ α_vec := by
    rw [NumberField.bakerWustholzMultConst_def]
    have h1 : 0 ≤ NumberField.bakerWustholzConst (2 + 1) (Module.finrank ℚ K) :=
      (NumberField.bakerWustholzConst_pos (by norm_num) Module.finrank_pos).le
    have h2 := NumberField.bakerModifiedHeight_nonneg σ (-1)
    have h3 : 0 ≤ ∏ i, NumberField.bakerModifiedHeight σ (α_vec i) :=
      Finset.prod_nonneg fun i _ ↦ NumberField.bakerModifiedHeight_nonneg σ (α_vec i)
    have h4 : 0 ≤ Real.log ((2 : ℝ) + 1) + 1 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (2 : ℝ) + 1)]
    positivity
  have hmult_le : NumberField.bakerWustholzMultConst σ α_vec *
      Real.log (Real.exp 1 * (v : ℝ) ^ 2) ≤ C_bw1 * (Real.log v) ^ 2 := by
    rw [NumberField.bakerWustholzMultConst_def, Fin.prod_univ_two]
    simp only [α_vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdK : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
    have hmod_neg1 : NumberField.bakerModifiedHeight σ (-1 : K) ≤ Real.log 2 + Real.pi + 1 := by
      rw [NumberField.bakerModifiedHeight_def]
      have hlog_neg1 : ‖Complex.log (σ (-1 : K))‖ ≤ Real.log 2 + Real.pi := by
        rw [map_neg, map_one, Complex.log_neg_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
        linarith [Real.log_nonneg one_le_two]
      have hht_neg1 : NumberField.absLogHeight₁ (-1 : K) = 0 := by
        rw [← NumberField.absLogHeight₁_map σ (-1 : K), map_neg, map_one]
        have h2 := weilHeight_pow_eq (-1 : ℂ) 2
        have h1 : (-1 : ℂ) ^ (2 : ℕ) = 1 := by norm_num
        rw [h1, NumberField.absLogHeight₁_one] at h2
        norm_num at h2
        linarith
      rw [hht_neg1]
      refine max_le (by positivity)
        (max_le ((div_le_self (norm_nonneg _) hdK).trans (hlog_neg1.trans (by linarith))) ?_)
      calc 1 / (Module.finrank ℚ K : ℝ) ≤ 1 / 1 := div_le_div₀ zero_le_one le_rfl zero_lt_one hdK
        _ ≤ Real.log 2 + Real.pi + 1 := by linarith [Real.log_nonneg one_le_two, Real.pi_pos]
    have hCneg1_pos : 0 < Real.log 2 + Real.pi + 1 := by
      linarith [Real.log_nonneg one_le_two, Real.pi_pos]
    have hmod_neg1_nn : 0 ≤ NumberField.bakerModifiedHeight σ (-1 : K) :=
      NumberField.bakerModifiedHeight_nonneg _ _
    have hmod_z_nn : 0 ≤ NumberField.bakerModifiedHeight σ kz := hHz_pos.le
    have hmod_η_nn : 0 ≤ NumberField.bakerModifiedHeight σ ηK :=
      NumberField.bakerModifiedHeight_nonneg _ _
    have hprod_le :
        NumberField.bakerWustholzConst (2 + 1) (Module.finrank ℚ K) *
          (NumberField.bakerModifiedHeight σ (-1) *
            (NumberField.bakerModifiedHeight σ kz * NumberField.bakerModifiedHeight σ ηK)) *
          (Real.log ((2 : ℕ) + 1) + 1) ≤
        C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
          (Real.log 3 + 1) * Real.log v := by
      have h1 : NumberField.bakerModifiedHeight σ kz * NumberField.bakerModifiedHeight σ ηK ≤
          H_z * (C_d * H_base * Real.log v) :=
        mul_le_mul_of_nonneg_left hη_height hmod_z_nn
      have h2 : NumberField.bakerModifiedHeight σ (-1) *
            (NumberField.bakerModifiedHeight σ kz * NumberField.bakerModifiedHeight σ ηK) ≤
          (Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base * Real.log v)) :=
        mul_le_mul hmod_neg1 h1 (mul_nonneg hmod_z_nn hmod_η_nn) hCneg1_pos.le
      have h3 : NumberField.bakerWustholzConst (2 + 1) (Module.finrank ℚ K) *
            (NumberField.bakerModifiedHeight σ (-1) *
              (NumberField.bakerModifiedHeight σ kz * NumberField.bakerModifiedHeight σ ηK)) ≤
          C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base * Real.log v))) :=
        mul_le_mul_of_nonneg_left h2 hCbw0_pos.le
      have hlog3_pos : 0 < Real.log 3 + 1 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
      have h4 := mul_le_mul_of_nonneg_right h3 hlog3_pos.le
      norm_num at h4 ⊢
      linarith
    have hlog_ev2 : Real.log (Real.exp 1 * (v : ℝ) ^ 2) ≤ 3 * Real.log (v : ℝ) := by
      have hev2 : Real.exp 1 * (v : ℝ) ^ 2 ≤ (v : ℝ) ^ 3 := by
        calc Real.exp 1 * (v : ℝ) ^ 2 ≤ (v : ℝ) * (v : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hv_ge_e (sq_nonneg _)
          _ = (v : ℝ) ^ 3 := by ring
      calc Real.log (Real.exp 1 * (v : ℝ) ^ 2)
          ≤ Real.log ((v : ℝ) ^ 3) :=
            Real.log_le_log (mul_pos (Real.exp_pos 1) (sq_pos_of_pos (by positivity))) hev2
        _ = 3 * Real.log (v : ℝ) := by rw [Real.log_pow]; norm_num
    have h1 : (1 + NumberField.bakerWustholzConst (2 + 1) (Module.finrank ℚ K) *
          (NumberField.bakerModifiedHeight σ (-1) *
            (NumberField.bakerModifiedHeight σ kz * NumberField.bakerModifiedHeight σ ηK)) *
          (Real.log ((2 : ℕ) + 1) + 1)) * Real.log (Real.exp 1 * (v : ℝ) ^ 2) ≤
        (1 + C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
            (Real.log 3 + 1) * Real.log v) * (3 * Real.log v) := by
      have hev2_ge1 : (1 : ℝ) ≤ Real.exp 1 * (v : ℝ) ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ Real.exp 1 * (v : ℝ) ^ 2 :=
              mul_le_mul (Real.one_le_exp zero_le_one) (one_le_pow₀ (by linarith))
                zero_le_one (Real.exp_pos 1).le
      refine mul_le_mul (by linarith) hlog_ev2 (Real.log_nonneg hev2_ge1) (by positivity)
    dsimp only [C_bw1]
    have hlogv_sq : Real.log (v : ℝ) ≤ (Real.log (v : ℝ)) ^ 2 := by
      calc Real.log (v : ℝ) = Real.log (v : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (v : ℝ) * Real.log (v : ℝ) :=
            mul_le_mul_of_nonneg_left hlogv_ge1 (zero_le_one.trans hlogv_ge1)
        _ = (Real.log (v : ℝ)) ^ 2 := (sq _).symm
    have hA_nn : 0 ≤ C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
        (Real.log 3 + 1) := by
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      positivity
    calc (1 + NumberField.bakerWustholzConst (2 + 1) (Module.finrank ℚ K) *
            (NumberField.bakerModifiedHeight σ (-1) *
              (NumberField.bakerModifiedHeight σ kz * NumberField.bakerModifiedHeight σ ηK)) *
            (Real.log ((2 : ℕ) + 1) + 1)) * Real.log (Real.exp 1 * (v : ℝ) ^ 2)
        ≤ (1 + C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
              (Real.log 3 + 1) * Real.log v) * (3 * Real.log v) := h1
      _ = 3 * Real.log v +
            3 * (C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
              (Real.log 3 + 1)) * (Real.log v) ^ 2 := by ring
      _ ≤ 3 * (Real.log v) ^ 2 +
            3 * (C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
              (Real.log 3 + 1)) * (Real.log v) ^ 2 := by gcongr
      _ = 3 * (1 + C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) *
              (Real.log 3 + 1)) * (Real.log v) ^ 2 := by ring
  have he_sup_le :
      Real.exp 1 * max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ) ≤
        Real.exp 1 * (v : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsup_le (Real.exp_pos 1).le
  have he_sup_pos :
      0 < Real.exp 1 * max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ) :=
    mul_pos (Real.exp_pos 1) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hev2_pos : 0 < Real.exp 1 * (v : ℝ) ^ 2 :=
    mul_pos (Real.exp_pos 1) (sq_pos_of_pos (by positivity))
  have hbw_rpow :
      (Real.exp 1 * (v : ℝ) ^ 2) ^ (-NumberField.bakerWustholzMultConst σ α_vec) ≤
        C_u * ((α * r)⁻¹) ^ v := by
    calc (Real.exp 1 * (v : ℝ) ^ 2) ^ (-NumberField.bakerWustholzMultConst σ α_vec)
        ≤ (Real.exp 1 *
            max (1 : ℝ) ((Finset.univ.sup fun i : Fin 2 ↦ (b_vec i).natAbs : ℕ) : ℝ)) ^
              (-NumberField.bakerWustholzMultConst σ α_vec) :=
          Real.rpow_le_rpow_of_nonpos he_sup_pos he_sup_le (neg_nonpos.mpr hmult_nonneg)
      _ ≤ ‖σ ηK * z ^ (2 * v) - 1‖ := hbw
      _ ≤ C_u * ((α * r)⁻¹) ^ v := hupper_norm
  have hlog_ineq := Real.log_le_log (Real.rpow_pos_of_pos hev2_pos _) hbw_rpow
  rw [Real.log_rpow hev2_pos _,
    Real.log_mul hCu_pos.ne' (pow_ne_zero v (inv_ne_zero (by positivity))),
    Real.log_pow, Real.log_inv] at hlog_ineq
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hmul_lt : Real.log C_u + C_bw1 * (Real.log v) ^ 2 < (v : ℝ) * Real.log (α * r) := by
    have h1 := (div_lt_iff₀ hv_pos).mp hv_small
    linarith
  linarith

/-! ### Baker–Wüstholz Finiteness of Backward Self-Equalities (Case 2) -/

/-- **Case 2 of Section 5**: When $\alpha > 1$, the backward branch $f_{-n}$ ($n \ge 0$) has only
finitely many self-equalities $f_{-n} = f_{-m}$ with $n \neq m$. -/
theorem finite_bwdCubic_selfEqualities {a b f₀ f₁ f₂ : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0)
    (hf_ne : f₀ ≠ 0 ∨ f₁ ≠ 0 ∨ f₂ ≠ 0)
    {α : ℝ} {γ : ℂ} (hα_gt : 1 < α) (hγ_im : γ.im ≠ 0)
    (hfac : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    {p : ℕ × ℕ |
      p.1 ≠ p.2 ∧
        twoSidedCubicSeq a b f₀ f₁ f₂ (-(p.1 : ℤ)) =
          twoSidedCubicSeq a b f₀ f₁ f₂ (-(p.2 : ℤ))}.Finite := by
  classical
  let g : ℕ → ℤ := fun n ↦ twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ))
  obtain ⟨B₁, B₃, hB₁_ne, hB₃_ne, hB₁_alg, _, hbinet⟩ :=
    bwdCubic_binet_and_nonvanishing hdisc hab hf_ne hα_gt hγ_im hfac
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ_im (by simp [h0])
  let β : ℂ := γ⁻¹
  have hβ_im : β.im ≠ 0 := by
    dsimp only [β]
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hγ_im) (Complex.normSq_pos.mpr hγ0).ne'
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
  have hmapF0 : (((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).coeff 0) = -1 := by
    rw [cubicFwdPoly_def]
    simp
  rw [hmapF0, poly_three_roots_expand] at hc0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
  norm_num at hc0
  have hprod_rel : α * ‖γ‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    have hconj : (γ * starRingEnd ℂ γ : ℂ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_one, ← hconj]
    linear_combination -hc0
  have hβ_gt : 1 < ‖β‖ := by
    dsimp only [β]
    rw [norm_inv]
    have hγ_lt1 : ‖γ‖ < 1 := by
      have : ‖γ‖ ^ 2 < 1 := by nlinarith [norm_nonneg γ]
      nlinarith [norm_nonneg γ]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hγ0)).mpr hγ_lt1
  have hF_minus_fac := cubicFwdPoly_neg_fac hα_pos hγ_im hfac
  have hFm_pair : HasSimpleConjugateDominantPair
      ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) β := by
    have hγc_ne_γ : starRingEnd ℂ γ ≠ γ := fun h ↦ hγ_im (Complex.conj_eq_iff_im.mp h)
    have hγ_ne_γc : γ ≠ starRingEnd ℂ γ := hγc_ne_γ.symm
    have hγc_ne_α : starRingEnd ℂ γ ≠ (α : ℂ) := by
      intro h
      have hn := congrArg norm h
      rw [Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hn
      have : ‖γ‖ < 1 := by nlinarith [norm_nonneg γ]
      linarith
    have hβ_norm_eq : ‖γ‖⁻¹ = ‖β‖ := by simp [β]
    refine ⟨((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero, hβ_im, ?_, ?_, ?_⟩
    · rw [hF_minus_fac, rootMultiplicity_mul (by
        rw [← hF_minus_fac]
        exact ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero),
        rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        rootMultiplicity_X_sub_C]
      have hne2 : β ≠ (α : ℂ)⁻¹ := by
        intro h
        have hn := congrArg norm h
        simp only [β, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hn
        have : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt
        linarith
      simp [β, rootMultiplicity_X_sub_C, hγ_ne_γc, hne2]
    · rw [hF_minus_fac, rootMultiplicity_mul (by
        rw [← hF_minus_fac]
        exact ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero),
        rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        rootMultiplicity_X_sub_C]
      simp [β, rootMultiplicity_X_sub_C, hγc_ne_γ, hγc_ne_α]
    · intro w hw hne1 hne2
      rw [mem_rootSet_of_ne ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero,
        Polynomial.aeval_def] at hw
      simp only [Algebra.algebraMap_self, Polynomial.eval₂_id, hF_minus_fac,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hw
      rcases hw with (h | h) | h
      · exact False.elim (hne1 h)
      · exact False.elim (hne2 h)
      · rw [h, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        have : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt
        linarith
  have hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β) := by
    intro hfin
    have hbeta_alg : IsAlgebraic ℚ β := by
      refine ⟨(cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ),
        ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hFm_pair.isRoot.eq_zero
    have hdisc_sym : cubicDiscriminant (-b) (-(-a)) < 0 := by
      simp only [cubicDiscriminant_def] at hdisc ⊢
      linarith
    have hFm_irred := irreducible_cubicFwdPoly_rat hdisc_sym (by omega)
    have hmin_β : minpoly ℚ β = (cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ) := by
      have hdvd_β : minpoly ℚ β ∣ (cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ) := by
        refine minpoly.dvd ℚ β ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
        have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
        rw [hcomp]
        exact hFm_pair.isRoot.eq_zero
      exact Polynomial.eq_of_monic_of_associated (minpoly.monic hbeta_alg.isIntegral)
        ((cubicFwdPoly_monic (-b) (-a)).map _)
        (associated_of_dvd_dvd hdvd_β
          ((minpoly.irreducible hbeta_alg.isIntegral).dvd_symm hFm_irred hdvd_β))
    have hR2_fac : ((X ^ 3 + C (-b) * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
        (X - C (-β)) * (X - C (starRingEnd ℂ (-β))) * (X - C (-((α : ℂ)⁻¹))) := by
      have h1 := hF_minus_fac
      rw [poly_three_roots_expand] at h1
      have hmapFm : ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) =
          X ^ 3 + C (b : ℂ) * X ^ 2 + C (a : ℂ) * X - C 1 := by
        rw [cubicFwdPoly_def]
        simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
      rw [hmapFm] at h1
      have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) h1
      have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) h1
      have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) h1
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        at hc2 hc1 hc0
      norm_num at hc2 hc1 hc0
      have hmapR : ((X ^ 3 + C (-b) * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
          X ^ 3 - C (b : ℂ) * X ^ 2 + C (a : ℂ) * X + C 1 := by
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, sub_eq_add_neg]
      have hβc : starRingEnd ℂ β = (starRingEnd ℂ γ)⁻¹ := by simp [β]
      rw [hmapR, poly_three_roots_expand]
      ext k
      rcases k with _ | _ | _ | _ | k
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          map_neg, hβc]
        norm_num
        linear_combination hc0
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          map_neg, hβc]
        norm_num
        linear_combination hc1
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          map_neg, hβc]
        norm_num
        linear_combination -hc2
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
    have hQ2_fac : ((X ^ 3 + C a * X ^ 2 + C (-b) * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
        (X - C ((-α : ℝ) : ℂ)) * (X - C (-γ)) * (X - C (starRingEnd ℂ (-γ))) := by
      have h1 := hfac
      rw [poly_three_roots_expand] at h1
      have hmapF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
          X ^ 3 - C (a : ℂ) * X ^ 2 - C (b : ℂ) * X - C 1 := by
        rw [cubicFwdPoly_def]
        simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
      rw [hmapF] at h1
      have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) h1
      have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) h1
      have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) h1
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        at hc2 hc1 hc0
      norm_num at hc2 hc1 hc0
      have hmapQ : ((X ^ 3 + C a * X ^ 2 + C (-b) * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
          X ^ 3 + C (a : ℂ) * X ^ 2 - C (b : ℂ) * X + C 1 := by
        simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, sub_eq_add_neg]
      rw [hmapQ, poly_three_roots_expand]
      ext k
      rcases k with _ | _ | _ | _ | k
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          map_neg]
        norm_num
        linear_combination hc0
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          map_neg]
        norm_num
        linear_combination hc1
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
          map_neg]
        norm_num
        linear_combination -hc2
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
      · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        norm_num
    have hQ2_house :
        0 < polyHouse ((X ^ 3 + C a * X ^ 2 + C (-b) * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) := by
      have hmem : ((-α : ℝ) : ℂ) ∈
          ((X ^ 3 + C a * X ^ 2 + C (-b) * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)).rootSet ℂ := by
        rw [mem_rootSet_of_ne (by
          intro h0
          have := congrArg (fun P : ℂ[X] ↦ P.eval 0) h0
          simp at this), aeval_def, eval₂_eq_eval_map]
        rw [hQ2_fac]
        simp
      have hle := norm_le_polyHouse hmem
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos] at hle
      linarith
    have hR2_house :
        0 < polyHouse ((X ^ 3 + C (-b) * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) := by
      have hmem : (-β) ∈
          ((X ^ 3 + C (-b) * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)).rootSet ℂ := by
        rw [mem_rootSet_of_ne (by
          intro h0
          have := congrArg (fun P : ℂ[X] ↦ P.eval 0) h0
          simp at this), aeval_def, eval₂_eq_eval_map]
        rw [hR2_fac]
        simp
      have hle := norm_le_polyHouse hmem
      rw [norm_neg] at hle
      linarith
    obtain ⟨_, _, _, _, _, hnot_conj_fam, _, _⟩ := characteristicPolys_family_two
      (by rw [abs_neg, abs_of_pos hα_pos]; exact hα_gt)
      (by simpa using hγ_im) hQ2_fac one_ne_zero one_ne_zero
      (by simpa [polyHouse_def, rootSet_one] using hQ2_house)
      (by simpa [polyHouse_def, rootSet_one] using hR2_house)
    have hneg_β : (-γ)⁻¹ = -β := by simp [β]
    rw [hneg_β] at hnot_conj_fam
    exact hnot_conj_fam (by simpa [div_neg, neg_div, neg_div_neg_eq] using hfin)
  have hg_sol : (LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).IsSolution g :=
    isSolution_cubicFwdPoly_of_step fun n ↦ by
      dsimp only [g]
      have h1 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 3 : ℕ) : ℤ)
      have h2 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 2 : ℕ) : ℤ)
      have h3 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 1 : ℕ) : ℤ)
      have h4 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ (n : ℤ)
      rw [h1, h2, h3, h4]
      exact twoSidedCubicSeq_add_three (-b) (-a) f₀
        (twoSidedCubicSeq a b f₀ f₁ f₂ (-1)) (twoSidedCubicSeq a b f₀ f₁ f₂ (-2)) n
  have hg_ne : g ≠ 0 := by
    intro h0
    have hf₀_zero : f₀ = 0 := congrFun h0 0
    have hg1_zero : g 1 = 0 := congrFun h0 1
    have hg2_zero : g 2 = 0 := congrFun h0 2
    have hstep2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
    change f₁ = a * f₀ + b * g 1 + g 2 at hstep2
    rw [hf₀_zero, hg1_zero, hg2_zero] at hstep2
    ring_nf at hstep2
    rcases hf_ne with h | h | h
    · exact h hf₀_zero
    · exact h hstep2
    · have hstep1 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-1)
      change f₂ = a * f₁ + b * f₀ + g 1 at hstep1
      rw [hf₀_zero, hstep2, hg1_zero] at hstep1
      ring_nf at hstep1
      exact h hstep1
  have hdisc_sym : cubicDiscriminant (-b) (-(-a)) < 0 := by
    simp only [cubicDiscriminant_def] at hdisc ⊢
    linarith
  have hFm_irred := irreducible_cubicFwdPoly_rat hdisc_sym (by omega)
  have hβ_min := isRoot_minCharPoly_of_irreducible_of_ne_zero
    (cubicFwdPoly_monic (-b) (-a)) hFm_irred hg_ne hg_sol hFm_pair.isRoot
  obtain ⟨_, _, _, c₆, c₇, M_bm, _, _, _, _, _, hc₆_pos, hc₇_pos, hM_bm_ge3, hb_bounds⟩ :=
    exists_complex_rec_abs_bounds (cubicFwdPoly_monic (-b) (-a))
      hFm_pair hβ_gt hnot_conj hg_sol hβ_min
  -- Step 1: Bound `d = u - v` in terms of `log v` whenever `g (v + d) = g v` and `v ≥ M_0`
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_gt
  have hlogβ_pos : 0 < Real.log ‖β‖ := Real.log_pos hβ_gt
  have hratio_log : Tendsto (fun x : ℝ ↦ (2 * c₆ * Real.log (2 * x)) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (2 * c₆) * (Real.log x ^ 1 / (1 * x + 0))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (2 * c₆)
    have h2 : Tendsto (fun x : ℝ ↦ (2 * c₆ * Real.log 2) / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h12 : Tendsto
        (fun x : ℝ ↦ (2 * c₆) * (Real.log x ^ 1 / (1 * x + 0)) + (2 * c₆ * Real.log 2) / x)
        atTop (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_mul (by norm_num) hx.ne']
    simp only [pow_one, one_mul, add_zero]
    ring
  obtain ⟨X_qtr, hX_qtr⟩ := eventually_atTop.mp
    (hratio_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let C_log : ℝ := max 0 (Real.log (2 * c₇) / Real.log ‖β‖)
  let C_d : ℝ := 4 * c₆ + C_log + 1
  have hCd_pos : 0 < C_d := by
    dsimp only [C_d, C_log]
    linarith [le_max_left (0 : ℝ) (Real.log (2 * c₇) / Real.log ‖β‖)]
  let M_step1 : ℕ := max M_bm (max (Nat.ceil X_qtr + 1) (Nat.ceil (2 * C_log) + 1))
  have hd_bound : ∀ v d : ℕ, M_step1 ≤ v → 1 ≤ d → g (v + d) = g v →
      (d : ℝ) ≤ C_d * Real.log v := by
    intro v d hv hd heq
    have hv_bm : M_bm ≤ v := (le_max_left _ _).trans hv
    have hv_ge3 : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (hM_bm_ge3.trans hv_bm)
    have hv_ge_e : Real.exp 1 ≤ (v : ℝ) := by linarith [Real.exp_one_lt_three]
    have hlogv_ge1 : 1 ≤ Real.log (v : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (v : ℝ) := Real.log_le_log (Real.exp_pos 1) hv_ge_e
    have hv_Xqtr : X_qtr ≤ (v : ℝ) := by
      have : Nat.ceil X_qtr + 1 ≤ v :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hv)
      have : (Nat.ceil X_qtr : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast this
      linarith [Nat.le_ceil X_qtr]
    have hv_Clog : 2 * C_log ≤ (v : ℝ) := by
      have : Nat.ceil (2 * C_log) + 1 ≤ v :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hv)
      have : (Nat.ceil (2 * C_log) : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast this
      linarith [Nat.le_ceil (2 * C_log)]
    have hlo := (hb_bounds (v + d) (by omega)).2.2.2.1
    have hhi := (hb_bounds v hv_bm).2.2.2.2
    have habs_eq : |(g (v + d) : ℝ)| = |(g v : ℝ)| := by exact_mod_cast congrArg abs heq
    rw [habs_eq] at hlo
    have hpow_le : ‖β‖ ^ ((v + d : ℝ) - 2 * c₆ * Real.log (v + d : ℕ)) ≤ 2 * c₇ * ‖β‖ ^ v := by
      have h1 := hlo.trans hhi
      push_cast at h1 ⊢
      exact h1
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hβ_pos _) hpow_le
    rw [Real.log_rpow hβ_pos, Real.log_mul (by positivity) (pow_ne_zero v hβ_pos.ne'),
      Real.log_pow] at hlog
    push_cast at hlog
    have hdiv : (d : ℝ) ≤ 2 * c₆ * Real.log ((v : ℝ) + (d : ℝ)) + C_log := by
      have hconst : Real.log (2 * c₇) / Real.log ‖β‖ ≤ C_log := le_max_right _ _
      have hmul : Real.log (2 * c₇) ≤ C_log * Real.log ‖β‖ :=
        (div_le_iff₀ hlogβ_pos).mp hconst
      have hdist :
          ((v : ℝ) + (d : ℝ) - 2 * c₆ * Real.log ((v : ℝ) + (d : ℝ))) * Real.log ‖β‖ =
            (v : ℝ) * Real.log ‖β‖ + (d : ℝ) * Real.log ‖β‖ -
              (2 * c₆ * Real.log ((v : ℝ) + (d : ℝ))) * Real.log ‖β‖ := by ring
      have hmul_d : (d : ℝ) * Real.log ‖β‖ ≤
          (2 * c₆ * Real.log ((v : ℝ) + (d : ℝ)) + C_log) * Real.log ‖β‖ := by
        have hrhs_eq : (2 * c₆ * Real.log ((v : ℝ) + (d : ℝ)) + C_log) * Real.log ‖β‖ =
            (2 * c₆ * Real.log ((v : ℝ) + (d : ℝ))) * Real.log ‖β‖ +
              C_log * Real.log ‖β‖ := by ring
        linarith
      exact le_of_mul_le_mul_right hmul_d hlogβ_pos
    have hvd_pos : (0 : ℝ) < (v : ℝ) + (d : ℝ) := by positivity
    have hd_le_v : (d : ℝ) ≤ (v : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hlog_le : Real.log ((v : ℝ) + (d : ℝ)) ≤ Real.log (2 * (d : ℝ)) :=
        Real.log_le_log hvd_pos (by linarith)
      have hqtr := (div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))).mp
        (hX_qtr (d : ℝ) (by linarith))
      have h1 : 2 * c₆ * Real.log ((v : ℝ) + (d : ℝ)) ≤
          2 * c₆ * Real.log (2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    have hvd_le_sq : (v : ℝ) + (d : ℝ) ≤ (v : ℝ) ^ 2 := by nlinarith
    have hlog_vd : Real.log ((v : ℝ) + (d : ℝ)) ≤ 2 * Real.log (v : ℝ) := by
      calc Real.log ((v : ℝ) + (d : ℝ)) ≤ Real.log ((v : ℝ) ^ 2) :=
            Real.log_le_log hvd_pos hvd_le_sq
        _ = 2 * Real.log (v : ℝ) := by rw [Real.log_pow]; norm_num
    have hClog_mul : C_log ≤ C_log * Real.log (v : ℝ) := by
      have hClog_nonneg : 0 ≤ C_log := le_max_left _ _
      calc C_log = C_log * 1 := (mul_one _).symm
        _ ≤ C_log * Real.log (v : ℝ) := mul_le_mul_of_nonneg_left hlogv_ge1 hClog_nonneg
    dsimp only [C_d]
    nlinarith
  -- Step 2: Baker–Wüstholz upper bound on `v` when `g (v + d) = g v` (`v ≥ M_step1`, `1 ≤ d`)
  let r : ℝ := ‖β‖
  let z : ℂ := β / (r : ℂ)
  have hr_pos : 0 < r := hβ_pos
  have hr_gt1 : 1 < r := hβ_gt
  have hrℂ_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z, r]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le, div_self hβ_pos.ne']
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
  have hβ_eq : β = (r : ℂ) * z := by
    dsimp only [z]
    rw [mul_div_cancel₀ _ hrℂ_ne]
  have hβc_eq : starRingEnd ℂ β = (r : ℂ) * z⁻¹ := by
    have hz_conj : starRingEnd ℂ z = z⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      norm_num
    calc starRingEnd ℂ β = starRingEnd ℂ ((r : ℂ) * z) := by rw [hβ_eq]
      _ = (r : ℂ) * starRingEnd ℂ z := by simp
      _ = (r : ℂ) * z⁻¹ := by rw [hz_conj]
  have hβ_alg : IsAlgebraic ℚ β := by
    refine ⟨(cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ),
      ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hcomp]
    exact hFm_pair.isRoot.eq_zero
  have hB1c_alg : IsAlgebraic ℚ (starRingEnd ℂ B₁) := isAlgebraic_starRingEnd hB₁_alg
  have hβc_alg : IsAlgebraic ℚ (starRingEnd ℂ β) := isAlgebraic_starRingEnd hβ_alg
  have hr_alg : IsAlgebraic ℚ (r : ℂ) := by
    have hsq : ((r : ℂ)) ^ 2 = β * starRingEnd ℂ β := by
      dsimp only [r]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have halg_sq : IsAlgebraic ℚ (((r : ℂ)) ^ 2) := by
      rw [hsq]
      exact hβ_alg.mul hβc_alg
    exact IsAlgebraic.of_pow (by decide) halg_sq
  let K : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ ({B₁, starRingEnd ℂ B₁, β, starRingEnd ℂ β, (r : ℂ)} : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hB₁_alg.isIntegral
    · exact hB1c_alg.isIntegral
    · exact hβ_alg.isIntegral
    · exact hβc_alg.isIntegral
    · exact hr_alg.isIntegral
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin_K }
  have hB1K : B₁ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hB1cK : starRingEnd ℂ B₁ ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hβK : β ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hβcK : starRingEnd ℂ β ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hrK : (r : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hzK : z ∈ K := K.div_mem hβK hrK
  let σ : K →+* ℂ := K.val
  let kB₁ : K := ⟨B₁, hB1K⟩
  let kB₁c : K := ⟨starRingEnd ℂ B₁, hB1cK⟩
  let kβ : K := ⟨β, hβK⟩
  let kβc : K := ⟨starRingEnd ℂ β, hβcK⟩
  let kz : K := ⟨z, hzK⟩
  have hkz_ne : kz ≠ 0 := fun h0 ↦ hz_ne (congrArg Subtype.val h0)
  let H_z : ℝ := NumberField.bakerModifiedHeight σ kz
  have hHz_pos : 0 < H_z := by
    dsimp only [H_z]
    rw [NumberField.bakerModifiedHeight_def]
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ))
      ((le_max_right _ _).trans (le_max_right _ _))
  let H_base : ℝ :=
    NumberField.absLogHeight₁ kB₁ + NumberField.absLogHeight₁ kB₁ +
      NumberField.absLogHeight₁ kB₁c + NumberField.absLogHeight₁ kB₁c +
      NumberField.absLogHeight₁ kβ + NumberField.absLogHeight₁ kβc +
      3 * Real.log 2 + Real.pi + 2
  have hHbase_pos : 0 < H_base := by
    dsimp only [H_base]
    have h1 := absLogHeight₁_nonneg_of_isAlgebraic σ (x := kB₁) hB₁_alg
    have h2 := absLogHeight₁_nonneg_of_isAlgebraic σ (x := kB₁c) hB1c_alg
    have h3 := absLogHeight₁_nonneg_of_isAlgebraic σ (x := kβ) hβ_alg
    have h4 := absLogHeight₁_nonneg_of_isAlgebraic σ (x := kβc) hβc_alg
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [Real.pi_pos]
  let C_bw0 : ℝ := NumberField.bakerWustholzConst 3 (Module.finrank ℚ K)
  have hCbw0_pos : 0 < C_bw0 := NumberField.bakerWustholzConst_pos (by norm_num) Module.finrank_pos
  let C_u : ℝ := 2 * |B₃| / (‖B₁‖ * (r - 1))
  have hCu_pos : 0 < C_u :=
    div_pos (mul_pos zero_lt_two (abs_pos.mpr hB₃_ne))
      (mul_pos (norm_pos_iff.mpr hB₁_ne) (by linarith))
  have har_gt1 : 1 < α * r := by nlinarith
  have hlogar_pos : 0 < Real.log (α * r) := Real.log_pos har_gt1
  let C_bw1 : ℝ :=
    3 * (1 + C_bw0 * ((Real.log 2 + Real.pi + 1) * (H_z * (C_d * H_base))) * (Real.log 3 + 1))
  have hCbw1_pos : 0 < C_bw1 := by
    dsimp only [C_bw1]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hlim_bw : Tendsto
      (fun v : ℕ ↦ (Real.log C_u + C_bw1 * (Real.log v) ^ 2) / (v : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log C_u / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ C_bw1 * (Real.log x ^ 2 / (1 * x + 0))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul C_bw1
    have h3 : Tendsto (fun x : ℝ ↦
        Real.log C_u / x + C_bw1 * (Real.log x ^ 2 / (1 * x + 0))) atTop (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    refine (h3.comp tendsto_natCast_atTop_atTop).congr fun v ↦ ?_
    simp only [Function.comp_apply, one_mul, add_zero]
    ring
  obtain ⟨V_bw, hV_bw⟩ := eventually_atTop.mp
    (hlim_bw.eventually (gt_mem_nhds hlogar_pos))
  have hv_upper : ∀ v d : ℕ, M_step1 ≤ v → 1 ≤ d → g (v + d) = g v → v < max V_bw 1 := by
    intro v d hv hd heq
    by_contra hge
    push Not at hge
    have hv_V : V_bw ≤ v := (le_max_left _ _).trans hge
    have hv_bm : M_bm ≤ v := (le_max_left _ _).trans hv
    have hv_ge3 : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (hM_bm_ge3.trans hv_bm)
    have hd_le : (d : ℝ) ≤ C_d * Real.log v := hd_bound v d hv hd heq
    have hbin_eq :
        B₁ * β ^ (v + d) + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ (v + d) +
          (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ (v + d) =
        B₁ * β ^ v + starRingEnd ℂ B₁ * (starRingEnd ℂ β) ^ v +
          (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ v := by
      rw [← hbinet (v + d), ← hbinet v]
      exact_mod_cast heq
    exact bwdCubic_baker_contradiction σ hα_gt hB₁_ne hB₃_ne hB₁_alg hB1c_alg hβ_alg hβc_alg
      hβ_gt rfl hz_norm hz_ne hβ_eq hβc_eq rfl rfl rfl rfl rfl hkz_ne hCd_pos
      hv_ge3 hd hd_le hbin_eq (hV_bw v hv_V)
  -- Step 3: Conclude finiteness by bounding both `i` and `j`
  let G_cap : ℝ := (Finset.range M_step1).sup'
    (Finset.nonempty_range_iff.mpr (by
      have : 3 ≤ M_step1 := hM_bm_ge3.trans (le_max_left _ _)
      omega))
    (fun k : ℕ ↦ max 1 |(g k : ℝ)|)
  have hlim_g : Tendsto (fun k : ℕ ↦ ‖β‖ ^ ((k : ℝ) - 2 * c₆ * Real.log k)) atTop atTop := by
    have hr : Tendsto (fun k : ℕ ↦ (2 * c₆ * Real.log k) / (k : ℝ)) atTop (nhds 0) := by
      have h0 :
          Tendsto (fun x : ℝ ↦ (2 * c₆) * (Real.log x ^ 1 / (1 * x + 0))) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (2 * c₆)
      refine (h0.comp tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
      simp [pow_one, mul_div_assoc]
    obtain ⟨K_r, hK_r⟩ := eventually_atTop.mp
      (hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hlim_rpow_half : Tendsto (fun k : ℕ ↦ ‖β‖ ^ ((k : ℝ) / 2)) atTop atTop := by
      have h0 : Tendsto (fun k : ℕ ↦ (‖β‖ ^ (1 / 2 : ℝ)) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt
          (Real.one_lt_rpow hβ_gt (by norm_num : (0 : ℝ) < 1 / 2))
      refine h0.congr fun k ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
      ring_nf
    refine tendsto_atTop_mono' atTop ?_ hlim_rpow_half
    filter_upwards [eventually_ge_atTop (max K_r 1)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h1 := (div_lt_iff₀ hk_pos).mp (hK_r k (le_of_max_le_left hk))
    exact Real.rpow_le_rpow_of_exponent_le hβ_gt.le (by linarith)
  obtain ⟨K_cap, hK_cap⟩ := eventually_atTop.mp (hlim_g.eventually (eventually_gt_atTop G_cap))
  let V_cap : ℕ := max M_step1 (max V_bw 1)
  let N_bwd : ℕ := max (V_cap + Nat.ceil (C_d * Real.log V_cap) + 2) (max M_bm K_cap)
  refine ((Finset.range N_bwd ×ˢ Finset.range N_bwd).finite_toSet).subset ?_
  rintro ⟨i, j⟩ ⟨hne, heq⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  have hpair_lt : ∀ v u : ℕ, v < u → g u = g v → v < N_bwd ∧ u < N_bwd := by
    intro v u hvu hguv
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hvu
    have hv_lt : v < V_cap := by
      by_contra hge
      push Not at hge
      have h1 := hv_upper v (d + 1) ((le_max_left _ _).trans hge) (by omega) hguv
      have h2 : max V_bw 1 ≤ v := (le_max_right _ _).trans hge
      omega
    have hu_lt : v + (d + 1) < N_bwd := by
      by_cases hv_m : M_step1 ≤ v
      · have hd1 := hd_bound v (d + 1) hv_m (by omega) hguv
        have hv_pos : (0 : ℝ) < (v : ℝ) := by
          have : 3 ≤ v := hM_bm_ge3.trans ((le_max_left _ _).trans hv_m)
          exact_mod_cast (by omega : 0 < v)
        have hlog_le : Real.log (v : ℝ) ≤ Real.log (V_cap : ℝ) :=
          Real.log_le_log hv_pos (Nat.cast_le.mpr hv_lt.le)
        have hd_le_ceil : ((d + 1 : ℕ) : ℝ) ≤ (Nat.ceil (C_d * Real.log V_cap) : ℝ) := by
          calc ((d + 1 : ℕ) : ℝ) ≤ C_d * Real.log v := hd1
            _ ≤ C_d * Real.log V_cap := mul_le_mul_of_nonneg_left hlog_le hCd_pos.le
            _ ≤ (Nat.ceil (C_d * Real.log V_cap) : ℝ) := Nat.le_ceil _
        have hd_nat : d + 1 ≤ Nat.ceil (C_d * Real.log V_cap) := by exact_mod_cast hd_le_ceil
        have hle_nbwd : V_cap + Nat.ceil (C_d * Real.log V_cap) + 2 ≤ N_bwd := le_max_left _ _
        omega
      · push Not at hv_m
        have hgv_le : |(g v : ℝ)| ≤ G_cap :=
          (le_max_right _ _).trans
            (Finset.le_sup' (fun k : ℕ ↦ max 1 |(g k : ℝ)|) (Finset.mem_range.mpr hv_m))
        by_contra hu_ge
        push Not at hu_ge
        have hu_rk : max M_bm K_cap ≤ v + (d + 1) := (le_max_right _ _).trans hu_ge
        have hu_bm : M_bm ≤ v + (d + 1) := (le_max_left _ _).trans hu_rk
        have hu_k : K_cap ≤ v + (d + 1) := (le_max_right _ _).trans hu_rk
        have hlo := (hb_bounds (v + (d + 1)) hu_bm).2.2.2.1
        have hgt := hK_cap (v + (d + 1)) hu_k
        have habs_eq : |(g (v + (d + 1)) : ℝ)| = |(g v : ℝ)| := by exact_mod_cast congrArg abs hguv
        linarith
    exact ⟨lt_of_lt_of_le hv_lt
      (le_trans (by omega : V_cap ≤ V_cap + Nat.ceil (C_d * Real.log V_cap) + 2)
        (le_max_left _ _)), hu_lt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hpair_lt i j hij heq.symm
  · exact False.elim (hne rfl)
  · exact (hpair_lt j i hji heq).symm

end Papers.arxiv_2111_11081
