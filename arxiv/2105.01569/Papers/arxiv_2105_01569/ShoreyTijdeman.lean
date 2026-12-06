module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, Florian Luca, Robert
   Tichy, "On the Shorey-Tijdeman Diophantine equation involving terms of Lucas sequences",
   arXiv:2105.01569, https://arxiv.org/abs/2105.01569, DOI:
   https://doi.org/10.1016/j.indag.2021.08.001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.Height.NumberField

/-!
# The Shorey–Tijdeman Exponent Bound for $A x^m + B y^m = C x^n + D y^n$

This module formalizes Theorem 1 of Ddamulira, Luca, and Tichy
(`arXiv:2105.01569v2`, *On the Shorey-Tijdeman Diophantine equation involving terms of Lucas
sequences*), originally due to Shorey and Tijdeman (1976), via the multiplicative Baker–Wüstholz
linear-forms-in-logarithms lower bound `NumberField.bakerWustholz_norm_prod_zpow_sub_one`.

## Main declarations

* `Papers.arxiv_2105_01569.shorey_tijdeman_bound`: Theorem 1 for
  nonzero integers $x, y$ with $|x| \ne |y|$ and $0 \le n < m$.
* `Papers.arxiv_2105_01569.shorey_tijdeman_bound_of_nonzero_at_zero`: variant replacing global
  nonvanishing $x, y \ne 0$ with the sharp guard $n = 0 \to x \ne 0 \wedge y \ne 0$.
* `Papers.arxiv_2105_01569.shorey_tijdeman_nonvacuous`: unconditional non-degenerate witness.
* `Papers.arxiv_2105_01569.theorem1_zero_pow_zero_witness`: witness showing that under Lean's
  convention $0^0 = 1$, $x = 0, y = 1, n = 0$ admits unbounded $m$ if $x \ne 0$ is omitted.

## Source correspondence

* `main.tex` (`arXiv:2105.01569v2`, Theorem 1, lines 115–125): `shorey_tijdeman_bound`,
  `shorey_tijdeman_bound_of_nonzero_at_zero`, `shorey_tijdeman_nonvacuous`,
  `theorem1_zero_pow_zero_witness`.
-/

public section

namespace Papers.arxiv_2105_01569

/-! ### Modified Height and Two-Term Baker–Wüstholz Estimates over $\mathbb{Q}$ -/

private lemma absLogHeight₁_ratDiv_le (u v : ℕ) :
    NumberField.absLogHeight₁ ((u : ℚ) / (v : ℚ)) ≤ Real.log u + Real.log v := by
  have hfin : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp [Module.finrank_self]
  rw [NumberField.absLogHeight₁_eq_div, hfin, div_one, div_eq_mul_inv]
  calc Height.logHeight₁ ((u : ℚ) * (v : ℚ)⁻¹)
    _ ≤ Height.logHeight₁ (u : ℚ) + Height.logHeight₁ (v : ℚ)⁻¹ :=
        Height.logHeight₁_mul_le _ _
    _ = NumberField.absLogHeight₁ (u : ℚ) + NumberField.absLogHeight₁ (v : ℚ)⁻¹ := by
        rw [NumberField.absLogHeight₁_eq_div, NumberField.absLogHeight₁_eq_div, hfin, div_one,
          div_one]
    _ = Real.log u + Real.log v := by
        rw [NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_natCast,
          NumberField.absLogHeight₁_natCast]

private lemma bakerModifiedHeight_ratDiv_le {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v) :
    NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((u : ℚ) / (v : ℚ)) ≤
      2 * Real.log (v : ℝ) := by
  have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have huv_r : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hlog_u_nonneg : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg hu1
  have hlog_v_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by linarith)
  have hlog_uv : Real.log (u : ℝ) ≤ Real.log (v : ℝ) := Real.log_le_log hu_pos huv_r
  have hfin : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp [Module.finrank_self]
  rw [NumberField.bakerModifiedHeight_def, hfin, div_one, div_one]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (absLogHeight₁_ratDiv_le u v).trans (by linarith)
  · have hcast :
        Rat.castHom ℂ ((u : ℚ) / (v : ℚ)) = (((u : ℝ) / (v : ℝ) : ℝ) : ℂ) := by
      rw [map_div₀, map_natCast, map_natCast]
      push_cast
      rfl
    rw [hcast, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs]
    have hdiv_le : (u : ℝ) / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr huv_r
    have hlog_nonpos : Real.log ((u : ℝ) / (v : ℝ)) ≤ 0 := Real.log_nonpos (by positivity) hdiv_le
    rw [abs_of_nonpos hlog_nonpos, Real.log_div hu_pos.ne' hv_pos.ne']
    linarith
  · have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2v : Real.log 2 ≤ Real.log (v : ℝ) := Real.log_le_log (by norm_num) hv2
    linarith

private noncomputable def bakerTwoTermConst (a b : ℤ) : ℝ :=
  2 + 2 * NumberField.bakerWustholzConst 3 (Module.finrank ℚ ℚ) *
    NumberField.bakerModifiedHeight (Rat.castHom ℂ) (-1) *
    NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((a.natAbs : ℚ) / (b.natAbs : ℚ)) *
    (Real.log 3 + 1)

private lemma two_le_bakerTwoTermConst (a b : ℤ) : 2 ≤ bakerTwoTermConst a b := by
  rw [bakerTwoTermConst]
  have hC : 0 ≤ NumberField.bakerWustholzConst 3 (Module.finrank ℚ ℚ) :=
    NumberField.bakerWustholzConst_nonneg _ _
  have hH1 : 0 ≤ NumberField.bakerModifiedHeight (Rat.castHom ℂ) (-1) :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have hH2 :
      0 ≤ NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((a.natAbs : ℚ) / (b.natAbs : ℚ)) :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have hL : 0 ≤ Real.log 3 + 1 := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hprod :
      0 ≤ 2 * NumberField.bakerWustholzConst 3 (Module.finrank ℚ ℚ) *
        NumberField.bakerModifiedHeight (Rat.castHom ℂ) (-1) *
        NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((a.natAbs : ℚ) / (b.natAbs : ℚ)) *
        (Real.log 3 + 1) := by positivity
  linarith

private lemma bakerWustholzMultConst_two_le (a b : ℤ) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : 2 ≤ v) :
    NumberField.bakerWustholzMultConst (Rat.castHom ℂ)
        ![(u : ℚ) / (v : ℚ), (a.natAbs : ℚ) / (b.natAbs : ℚ)] ≤
      bakerTwoTermConst a b * Real.log (v : ℝ) := by
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1_le_2logv : 1 ≤ 2 * Real.log (v : ℝ) := by
    have hlog2v : Real.log 2 ≤ Real.log (v : ℝ) := Real.log_le_log (by norm_num) hv2
    linarith
  have hH0 : NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((u : ℚ) / (v : ℚ)) ≤
      2 * Real.log (v : ℝ) :=
    bakerModifiedHeight_ratDiv_le hu huv hv
  have hC : 0 ≤ NumberField.bakerWustholzConst 3 (Module.finrank ℚ ℚ) :=
    NumberField.bakerWustholzConst_nonneg _ _
  have hH1 : 0 ≤ NumberField.bakerModifiedHeight (Rat.castHom ℂ) (-1) :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have hH2 :
      0 ≤ NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((a.natAbs : ℚ) / (b.natAbs : ℚ)) :=
    NumberField.bakerModifiedHeight_nonneg _ _
  have hL : 0 ≤ Real.log 3 + 1 := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  rw [NumberField.bakerWustholzMultConst_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num only
  have hmul :
      NumberField.bakerWustholzConst 3 (Module.finrank ℚ ℚ) *
          (NumberField.bakerModifiedHeight (Rat.castHom ℂ) (-1) *
            (NumberField.bakerModifiedHeight (Rat.castHom ℂ) ((u : ℚ) / (v : ℚ)) *
              NumberField.bakerModifiedHeight (Rat.castHom ℂ)
                ((a.natAbs : ℚ) / (b.natAbs : ℚ)))) *
          (Real.log 3 + 1) ≤
        NumberField.bakerWustholzConst 3 (Module.finrank ℚ ℚ) *
          (NumberField.bakerModifiedHeight (Rat.castHom ℂ) (-1) *
            ((2 * Real.log (v : ℝ)) *
              NumberField.bakerModifiedHeight (Rat.castHom ℂ)
                ((a.natAbs : ℚ) / (b.natAbs : ℚ)))) *
          (Real.log 3 + 1) := by
    gcongr
  rw [bakerTwoTermConst]
  linarith

private lemma baker_two_term_lower {a b u v : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : 1 ≤ |u|) (huv : |u| < |v|) {m : ℕ} (hm : 1 ≤ m)
    (hne : a * u ^ m + b * v ^ m ≠ 0) :
    (|b| : ℝ) * (|v| : ℝ) ^ m *
        (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst a b * Real.log (|v| : ℝ)) ≤
      (|a * u ^ m + b * v ^ m| : ℝ) := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv0 : v ≠ 0 := fun h ↦ by
    simp only [h, abs_zero] at huv
    linarith [abs_nonneg u]
  have hv2 : (2 : ℤ) ≤ |v| := Int.add_one_le_of_lt (lt_of_le_of_lt hu huv)
  have hu_nat : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu0
  have huv_nat : u.natAbs ≤ v.natAbs := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_natAbs]
    exact huv.le
  have hv2_nat : 2 ≤ v.natAbs := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact hv2
  have hU_eq : (u.natAbs : ℝ) = |(u : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hV_eq : (v.natAbs : ℝ) = |(v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hA_eq : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hB_eq : (b.natAbs : ℝ) = |(b : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hb_pos : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
  have hv_pos : (0 : ℝ) < |(v : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hv0)
  have hlogv_nonneg : 0 ≤ Real.log |(v : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast (by linarith : (1 : ℤ) ≤ |v|))
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hEM_ge1 : 1 ≤ Real.exp 1 * (m : ℝ) := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  let α : Fin 2 → ℚ := ![(u.natAbs : ℚ) / (v.natAbs : ℚ), (a.natAbs : ℚ) / (b.natAbs : ℚ)]
  let e : Fin 2 → ℤ := ![(m : ℤ), 1]
  have hα : ∀ i, α i ≠ 0 := by
    intro i
    fin_cases i
    · exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hu0))
        (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv0))
    · exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha))
        (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb))
  have hP_real :
      (∏ i : Fin 2, Rat.castHom ℂ (α i) ^ e i) =
        (((|(u : ℝ)| / |(v : ℝ)|) ^ m * (|(a : ℝ)| / |(b : ℝ)|) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_two]
    simp only [α, e, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast, zpow_one,
      map_div₀, map_natCast]
    rw [← Complex.ofReal_natCast u.natAbs, ← Complex.ofReal_natCast v.natAbs,
      ← Complex.ofReal_natCast a.natAbs, ← Complex.ofReal_natCast b.natAbs,
      hU_eq, hV_eq, hA_eq, hB_eq]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
  have htri :
      |(b : ℝ)| * |(v : ℝ)| ^ m *
          ‖(∏ i : Fin 2, Rat.castHom ℂ (α i) ^ e i) - 1‖ ≤
        (|a * u ^ m + b * v ^ m| : ℝ) := by
    rw [hP_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hbv_pos : 0 < |(b : ℝ)| * |(v : ℝ)| ^ m := mul_pos hb_pos (pow_pos hv_pos m)
    have hmul_abs :
        |(b : ℝ)| * |(v : ℝ)| ^ m *
            |(|(u : ℝ)| / |(v : ℝ)|) ^ m * (|(a : ℝ)| / |(b : ℝ)|) - 1| =
          abs (|(a : ℝ)| * |(u : ℝ)| ^ m - |(b : ℝ)| * |(v : ℝ)| ^ m) := by
      rw [← abs_of_pos hbv_pos, ← abs_mul, abs_of_pos hbv_pos]
      congr 1
      rw [div_pow]
      have hb0 : |(b : ℝ)| ≠ 0 := hb_pos.ne'
      have hv0' : |(v : ℝ)| ^ m ≠ 0 := pow_ne_zero m hv_pos.ne'
      field_simp
    rw [hmul_abs]
    have hrev :
        abs (|(a : ℝ)| * |(u : ℝ)| ^ m - |(b : ℝ)| * |(v : ℝ)| ^ m) ≤
          |(a * u ^ m + b * v ^ m : ℝ)| := by
      have h1 : |(a * u ^ m : ℝ)| = |(a : ℝ)| * |(u : ℝ)| ^ m := by
        rw [abs_mul, abs_pow]
      have h2 : |(-(b * v ^ m : ℝ))| = |(b : ℝ)| * |(v : ℝ)| ^ m := by
        rw [abs_neg, abs_mul, abs_pow]
      rw [← h1, ← h2]
      calc abs (|(a * u ^ m : ℝ)| - |-(b * v ^ m : ℝ)|)
        _ ≤ |(a * u ^ m : ℝ) - (-(b * v ^ m : ℝ))| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |(a * u ^ m + b * v ^ m : ℝ)| := by ring_nf
    exact_mod_cast hrev
  by_cases hprod1 : (∏ i : Fin 2, Rat.castHom ℂ (α i) ^ e i) = 1
  · have hP_one : (|(u : ℝ)| / |(v : ℝ)|) ^ m * (|(a : ℝ)| / |(b : ℝ)|) = 1 := by
      have h := hprod1
      rw [hP_real, ← Complex.ofReal_one] at h
      exact Complex.ofReal_injective h
    have heq_abs : |a * u ^ m| = |b * v ^ m| := by
      have hreal : |(a : ℝ)| * |(u : ℝ)| ^ m = |(b : ℝ)| * |(v : ℝ)| ^ m := by
        rw [div_pow] at hP_one
        have hb0 : |(b : ℝ)| ≠ 0 := hb_pos.ne'
        have hv0' : |(v : ℝ)| ^ m ≠ 0 := pow_ne_zero m hv_pos.ne'
        field_simp at hP_one
        linarith
      have hint : |a| * |u| ^ m = |b| * |v| ^ m := by exact_mod_cast hreal
      simpa [abs_mul, abs_pow] using hint
    have hsame : a * u ^ m = b * v ^ m := by
      rcases abs_eq_abs.mp heq_abs with h | h
      · exact h
      · exfalso; apply hne; linarith
    have hsum_abs : (|a * u ^ m + b * v ^ m| : ℝ) = 2 * |(b : ℝ)| * |(v : ℝ)| ^ m := by
      have h1 : |a * u ^ m + b * v ^ m| = 2 * |b| * |v| ^ m := by
        rw [hsame, ← two_mul, abs_mul, abs_of_nonneg (by norm_num), abs_mul, abs_pow, mul_assoc]
      exact_mod_cast h1
    have hrpow_le1 :
        (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst a b * Real.log |(v : ℝ)|) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hEM_ge1 ?_
      have hC2 := two_le_bakerTwoTermConst a b
      nlinarith
    have hbv_nonneg : 0 ≤ |(b : ℝ)| * |(v : ℝ)| ^ m := by positivity
    calc |(b : ℝ)| * |(v : ℝ)| ^ m *
          (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst a b * Real.log |(v : ℝ)|)
      _ ≤ |(b : ℝ)| * |(v : ℝ)| ^ m * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hbv_nonneg
      _ ≤ 2 * |(b : ℝ)| * |(v : ℝ)| ^ m := by nlinarith
      _ = (|a * u ^ m + b * v ^ m| : ℝ) := hsum_abs.symm
  · have hBW := NumberField.bakerWustholz_norm_prod_zpow_sub_one (Rat.castHom ℂ) α hα e hprod1
    have hsup :
        max 1 ((Finset.univ.sup fun i : Fin 2 ↦ (e i).natAbs : ℕ) : ℝ) = (m : ℝ) := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hnat : (Finset.univ.sup fun i : Fin 2 ↦ (e i).natAbs) = m := by
        rw [huniv, Finset.sup_insert, Finset.sup_singleton]
        simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Int.natAbs_natCast, Int.natAbs_one]
        exact max_eq_left hm
      rw [hnat, max_eq_right hm_ge1]
    rw [hsup] at hBW
    have hC_le :
        NumberField.bakerWustholzMultConst (Rat.castHom ℂ) α ≤
          bakerTwoTermConst a b * Real.log |(v : ℝ)| := by
      rw [← hV_eq]
      exact bakerWustholzMultConst_two_le a b hu_nat huv_nat hv2_nat
    have hrpow_le :
        (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst a b * Real.log |(v : ℝ)|) ≤
          (Real.exp 1 * (m : ℝ)) ^ (-NumberField.bakerWustholzMultConst (Rat.castHom ℂ) α) := by
      refine Real.rpow_le_rpow_of_exponent_le hEM_ge1 ?_
      linarith
    have hbv_nonneg : 0 ≤ |(b : ℝ)| * |(v : ℝ)| ^ m := by positivity
    exact (mul_le_mul_of_nonneg_left (hrpow_le.trans hBW) hbv_nonneg).trans htri

/-! ### Coprime Reduction and Vanishing Two-Term Case -/

private lemma coprime_gcd_div {u v : ℤ} (hu : u ≠ 0) :
    1 ≤ (Int.gcd u v : ℤ) ∧
      u = (Int.gcd u v : ℤ) * (u / (Int.gcd u v : ℤ)) ∧
      v = (Int.gcd u v : ℤ) * (v / (Int.gcd u v : ℤ)) ∧
      IsCoprime (u / (Int.gcd u v : ℤ)) (v / (Int.gcd u v : ℤ)) := by
  set d : ℤ := (Int.gcd u v : ℤ)
  have hd_pos : 0 < Int.gcd u v := Int.gcd_pos_of_ne_zero_left v hu
  have hd1 : 1 ≤ d := Int.ofNat_le.mpr hd_pos
  have hdu : d ∣ u := Int.gcd_dvd_left u v
  have hdv : d ∣ v := Int.gcd_dvd_right u v
  have hu_eq : u = d * (u / d) := (Int.mul_ediv_cancel' hdu).symm
  have hv_eq : v = d * (v / d) := (Int.mul_ediv_cancel' hdv).symm
  have hcop : IsCoprime (u / d) (v / d) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgcd_eq : Int.gcd u v = Int.gcd (d * (u / d)) (d * (v / d)) := by
      rw [← hu_eq, ← hv_eq]
    have hd_nat : d.natAbs = Int.gcd u v := Int.natAbs_natCast _
    have hmul_gcd :
        Int.gcd (d * (u / d)) (d * (v / d)) = Int.gcd u v * Int.gcd (u / d) (v / d) := by
      rw [Int.gcd_mul_left, hd_nat]
    rw [← hgcd_eq] at hmul_gcd
    have : Int.gcd u v * 1 = Int.gcd u v * Int.gcd (u / d) (v / d) := by
      rw [mul_one]; exact hmul_gcd
    exact (Nat.mul_left_cancel hd_pos this).symm
  exact ⟨hd1, hu_eq, hv_eq, hcop⟩

private lemma coprime_two_term_eq_zero_bound {a b u v : ℤ} (ha : a ≠ 0)
    (hu : 1 ≤ |u|) (huv : |u| < |v|) (hcop : IsCoprime u v) {m : ℕ}
    (heq : a * u ^ m + b * v ^ m = 0) : m ≤ a.natAbs := by
  have hdvd1 : v ^ m ∣ a * u ^ m := ⟨-b, by linarith⟩
  have hcop_pow : IsCoprime (u ^ m) (v ^ m) := hcop.pow
  have hdvd : v ^ m ∣ a := hcop_pow.symm.dvd_of_dvd_mul_right hdvd1
  have hdvd_nat : v.natAbs ^ m ∣ a.natAbs := by
    rw [← Int.natAbs_pow]
    exact Int.natAbs_dvd_natAbs.mpr hdvd
  have ha_nat_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hv2 : 2 ≤ v.natAbs := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    omega
  have h1 : 2 ^ m ≤ v.natAbs ^ m := Nat.pow_le_pow_left hv2 m
  have h2 : v.natAbs ^ m ≤ a.natAbs := Nat.le_of_dvd ha_nat_pos hdvd_nat
  exact (Nat.lt_two_pow_self (n := m)).le.trans (h1.trans h2)

private lemma two_term_eq_zero_bound {a b u v : ℤ} (ha : a ≠ 0)
    (hu : 1 ≤ |u|) (huv : |u| < |v|) {m : ℕ} (heq : a * u ^ m + b * v ^ m = 0) :
    m ≤ a.natAbs := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  obtain ⟨hd1, hu_eq, hv_eq, hcop⟩ := coprime_gcd_div hu0
  set d : ℤ := (Int.gcd u v : ℤ)
  set u₁ : ℤ := u / d
  set v₁ : ℤ := v / d
  have hd0 : d ≠ 0 := by omega
  have hmul : d ^ m * (a * u₁ ^ m + b * v₁ ^ m) = 0 := by
    calc d ^ m * (a * u₁ ^ m + b * v₁ ^ m)
      _ = a * (d * u₁) ^ m + b * (d * v₁) ^ m := by rw [mul_pow, mul_pow]; ring
      _ = a * u ^ m + b * v ^ m := by rw [← hu_eq, ← hv_eq]
      _ = 0 := heq
  have heq₁ : a * u₁ ^ m + b * v₁ ^ m = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m hd0)
  have hu₁_abs : |u| = d * |u₁| := by
    conv_lhs => rw [hu_eq, abs_mul, abs_of_pos (by omega : 0 < d)]
  have hv₁_abs : |v| = d * |v₁| := by
    conv_lhs => rw [hv_eq, abs_mul, abs_of_pos (by omega : 0 < d)]
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    apply hu0
    rw [hu_eq, h0, mul_zero]
  have hu₁_ge : 1 ≤ |u₁| := Int.one_le_abs hu₁_ne
  have huv₁ : |u₁| < |v₁| := by nlinarith
  exact coprime_two_term_eq_zero_bound ha hu₁_ge huv₁ hcop heq₁

/-! ### Bounding $m - n$, $n$, and $m$ in the Case $2 \le |x| < |y|$ -/

private lemma bound_diff_of_ge_two {A B C D x y : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hx2 : 2 ≤ |x|) (hxy : |x| < |y|) {m n : ℕ} (hnm : n < m)
    (heq : A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n)
    (hne : A * x ^ m + B * y ^ m ≠ 0) :
    ((m - n : ℕ) : ℝ) ≤
      bakerTwoTermConst A B * Real.log (Real.exp 1 * (m : ℝ)) +
        Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log 2 := by
  have hx1 : 1 ≤ |x| := by linarith
  have hm1 : 1 ≤ m := by omega
  have hy3 : (3 : ℤ) ≤ |y| := Int.add_one_le_of_lt (lt_of_le_of_lt hx2 hxy)
  have hy_ge2 : (2 : ℝ) ≤ (|y| : ℝ) := by exact_mod_cast (by linarith : (2 : ℤ) ≤ |y|)
  have hy_pos : (0 : ℝ) < (|y| : ℝ) := by linarith
  have hCD_ne : C * x ^ n + D * y ^ n ≠ 0 := by rwa [← heq]
  have hCD_pos_int : 1 ≤ |C| + |D| := by
    by_contra h
    have hle0 : |C| + |D| ≤ 0 := by linarith
    have hC0 : C = 0 := abs_eq_zero.mp (by linarith [abs_nonneg C, abs_nonneg D])
    have hD0 : D = 0 := abs_eq_zero.mp (by linarith [abs_nonneg C, abs_nonneg D])
    apply hCD_ne
    simp [hC0, hD0]
  have hCD_ge1 : (1 : ℝ) ≤ ((|C| + |D| : ℤ) : ℝ) := by exact_mod_cast hCD_pos_int
  have hCD_pos : (0 : ℝ) < ((|C| + |D| : ℤ) : ℝ) := by linarith
  have hlower := baker_two_term_lower hA hB hx1 hxy hm1 hne
  have hB_ge1 : (1 : ℝ) ≤ (|B| : ℝ) := by exact_mod_cast Int.one_le_abs hB
  have hupper_int : |C * x ^ n + D * y ^ n| ≤ (|C| + |D|) * |y| ^ n := by
    have hx_le_y : |x| ^ n ≤ |y| ^ n := pow_le_pow_left₀ (abs_nonneg x) hxy.le n
    calc |C * x ^ n + D * y ^ n|
      _ ≤ |C * x ^ n| + |D * y ^ n| := abs_add_le _ _
      _ = |C| * |x| ^ n + |D| * |y| ^ n := by rw [abs_mul, abs_mul, abs_pow, abs_pow]
      _ ≤ |C| * |y| ^ n + |D| * |y| ^ n := by gcongr
      _ = (|C| + |D|) * |y| ^ n := by ring
  have hupper : (|A * x ^ m + B * y ^ m| : ℝ) ≤ ((|C| + |D| : ℤ) : ℝ) * (|y| : ℝ) ^ n := by
    have h1 : (|A * x ^ m + B * y ^ m| : ℝ) = (|C * x ^ n + D * y ^ n| : ℝ) := by
      exact_mod_cast congrArg abs heq
    rw [h1]
    exact_mod_cast hupper_int
  have hm_split : (|y| : ℝ) ^ m = (|y| : ℝ) ^ n * (|y| : ℝ) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hnm.le]
  have hchain :
      (|y| : ℝ) ^ n *
          ((|y| : ℝ) ^ (m - n) *
            (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst A B * Real.log (|y| : ℝ))) ≤
        (|y| : ℝ) ^ n * ((|C| + |D| : ℤ) : ℝ) := by
    calc (|y| : ℝ) ^ n *
          ((|y| : ℝ) ^ (m - n) *
            (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst A B * Real.log (|y| : ℝ)))
      _ = 1 * (|y| : ℝ) ^ m *
            (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst A B * Real.log (|y| : ℝ)) := by
          rw [hm_split]; ring
      _ ≤ (|B| : ℝ) * (|y| : ℝ) ^ m *
            (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst A B * Real.log (|y| : ℝ)) := by
          gcongr
      _ ≤ (|A * x ^ m + B * y ^ m| : ℝ) := hlower
      _ ≤ ((|C| + |D| : ℤ) : ℝ) * (|y| : ℝ) ^ n := hupper
      _ = (|y| : ℝ) ^ n * ((|C| + |D| : ℤ) : ℝ) := by ring
  have hyn_pos : 0 < (|y| : ℝ) ^ n := pow_pos hy_pos n
  have hdiv := le_of_mul_le_mul_left hchain hyn_pos
  have hEM_pos : 0 < Real.exp 1 * (m : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  have hlog_lhs_pos :
      0 < (|y| : ℝ) ^ (m - n) *
        (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst A B * Real.log (|y| : ℝ)) := by positivity
  have hlog_le := Real.log_le_log hlog_lhs_pos hdiv
  rw [Real.log_mul (pow_pos hy_pos _).ne' (Real.rpow_pos_of_pos hEM_pos _).ne',
    Real.log_pow, Real.log_rpow hEM_pos] at hlog_le
  have hlogy_pos : 0 < Real.log (|y| : ℝ) := Real.log_pos (by linarith)
  have hdiv_logy :
      ((m - n : ℕ) : ℝ) - bakerTwoTermConst A B * Real.log (Real.exp 1 * (m : ℝ)) ≤
        Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log (|y| : ℝ) := by
    rw [le_div_iff₀ hlogy_pos]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2y : Real.log 2 ≤ Real.log (|y| : ℝ) := Real.log_le_log (by norm_num) hy_ge2
  have hlogCD_nonneg : 0 ≤ Real.log ((|C| + |D| : ℤ) : ℝ) := Real.log_nonneg hCD_ge1
  have hfrac_le :
      Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log (|y| : ℝ) ≤
        Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_left hlogCD_nonneg hlog2_pos hlog2y
  linarith

private lemma dvd_diff_of_coprime_eq {A B C D x y : ℤ} (hx : x ≠ 0)
    {m n : ℕ} (hnm : n < m)
    (heq : A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n) :
    (y / (Int.gcd x y : ℤ)) ^ n ∣ C - A * x ^ (m - n) := by
  obtain ⟨hd1, hx_eq, hy_eq, hcop⟩ := coprime_gcd_div hx
  set d : ℤ := (Int.gcd x y : ℤ)
  set x₁ : ℤ := x / d
  set y₁ : ℤ := y / d
  have hd0 : d ≠ 0 := by linarith
  set k : ℕ := m - n
  have hm_eq : m = n + k := (Nat.add_sub_cancel' hnm.le).symm
  have hxm : x ^ m = x ^ n * x ^ k := by rw [hm_eq, pow_add]
  have hym : y ^ m = y ^ n * y ^ k := by rw [hm_eq, pow_add]
  have hstep : x ^ n * (C - A * x ^ k) = y ^ n * (B * y ^ k - D) := by
    calc x ^ n * (C - A * x ^ k)
      _ = C * x ^ n - A * (x ^ n * x ^ k) := by ring
      _ = C * x ^ n - A * x ^ m := by rw [← hxm]
      _ = B * y ^ m - D * y ^ n := by linarith
      _ = B * (y ^ n * y ^ k) - D * y ^ n := by rw [← hym]
      _ = y ^ n * (B * y ^ k - D) := by ring
  have hstep₁ : d ^ n * (x₁ ^ n * (C - A * x ^ k)) = d ^ n * (y₁ ^ n * (B * y ^ k - D)) := by
    calc d ^ n * (x₁ ^ n * (C - A * x ^ k))
      _ = (d * x₁) ^ n * (C - A * x ^ k) := by rw [mul_pow]; ring
      _ = x ^ n * (C - A * x ^ k) := by rw [← hx_eq]
      _ = y ^ n * (B * y ^ k - D) := hstep
      _ = (d * y₁) ^ n * (B * y ^ k - D) := by rw [← hy_eq]
      _ = d ^ n * (y₁ ^ n * (B * y ^ k - D)) := by rw [mul_pow]; ring
  have hcancel : x₁ ^ n * (C - A * x ^ k) = y₁ ^ n * (B * y ^ k - D) :=
    mul_left_cancel₀ (pow_ne_zero n hd0) hstep₁
  have hdvd : y₁ ^ n ∣ x₁ ^ n * (C - A * x ^ k) := ⟨B * y ^ k - D, hcancel⟩
  exact hcop.pow.symm.dvd_of_dvd_mul_left hdvd

private lemma bound_n_of_ge_two {A B C D x y : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hx2 : 2 ≤ |x|) (hxy : |x| < |y|) {m n : ℕ} (hnm : n < m)
    (heq : A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n)
    (hAC : A * x ^ m ≠ C * x ^ n) :
    m ≤ A.natAbs ∨
      (n : ℝ) ≤
        bakerTwoTermConst A B * Real.log (Real.exp 1 * (m : ℝ)) +
          Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log 2 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx2
  obtain ⟨hd1, hx_eq, hy_eq, hcop⟩ := coprime_gcd_div hx0
  set d : ℤ := (Int.gcd x y : ℤ)
  set x₁ : ℤ := x / d
  set y₁ : ℤ := y / d
  have hd0 : d ≠ 0 := by linarith
  have hx₁_abs : |x| = d * |x₁| := by
    conv_lhs => rw [hx_eq, abs_mul, abs_of_pos (by linarith : 0 < d)]
  have hy₁_abs : |y| = d * |y₁| := by
    conv_lhs => rw [hy_eq, abs_mul, abs_of_pos (by linarith : 0 < d)]
  have hx₁_ne : x₁ ≠ 0 := fun h ↦ hx0 (by rw [hx_eq, h, mul_zero])
  have hx₁_ge1 : 1 ≤ |x₁| := Int.one_le_abs hx₁_ne
  have hxy₁ : |x₁| < |y₁| := by nlinarith
  have hy₁_ge2 : (2 : ℤ) ≤ |y₁| := by linarith
  set k : ℕ := m - n
  have hm_eq : m = n + k := (Nat.add_sub_cancel' hnm.le).symm
  by_cases hzero₁ : A * x₁ ^ m + B * y₁ ^ m = 0
  · exact Or.inl (coprime_two_term_eq_zero_bound hA hx₁_ge1 hxy₁ hcop hzero₁)
  · right
    have hdk_eq : d ^ k * (A * x₁ ^ m + B * y₁ ^ m) = C * x₁ ^ n + D * y₁ ^ n := by
      have hdn : d ^ n * (d ^ k * (A * x₁ ^ m + B * y₁ ^ m)) =
        d ^ n * (C * x₁ ^ n + D * y₁ ^ n) := by
        calc d ^ n * (d ^ k * (A * x₁ ^ m + B * y₁ ^ m))
          _ = d ^ m * (A * x₁ ^ m + B * y₁ ^ m) := by rw [hm_eq, pow_add]; ring
          _ = A * (d * x₁) ^ m + B * (d * y₁) ^ m := by rw [mul_pow, mul_pow]; ring
          _ = A * x ^ m + B * y ^ m := by rw [← hx_eq, ← hy_eq]
          _ = C * x ^ n + D * y ^ n := heq
          _ = C * (d * x₁) ^ n + D * (d * y₁) ^ n := by rw [← hx_eq, ← hy_eq]
          _ = d ^ n * (C * x₁ ^ n + D * y₁ ^ n) := by rw [mul_pow, mul_pow]; ring
      exact mul_left_cancel₀ (pow_ne_zero n hd0) hdn
    have hCD_ne : C * x₁ ^ n + D * y₁ ^ n ≠ 0 := by
      rw [← hdk_eq]
      exact mul_ne_zero (pow_ne_zero k hd0) hzero₁
    have hCD_pos_int : 1 ≤ |C| + |D| := by
      by_contra h
      have hle0 : |C| + |D| ≤ 0 := by linarith
      have hC0 : C = 0 := abs_eq_zero.mp (by linarith [abs_nonneg C, abs_nonneg D])
      have hD0 : D = 0 := abs_eq_zero.mp (by linarith [abs_nonneg C, abs_nonneg D])
      apply hCD_ne
      simp [hC0, hD0]
    have hCA_pos_int : 1 ≤ |C| + |A| := by
      have hA1 : 1 ≤ |A| := Int.one_le_abs hA
      have hC0 : 0 ≤ |C| := abs_nonneg C
      linarith
    have hC_Axk_ne : C - A * x ^ k ≠ 0 := by
      intro h0
      apply hAC
      have hCA : C = A * x ^ k := sub_eq_zero.mp h0
      calc A * x ^ m = x ^ n * (A * x ^ k) := by rw [hm_eq, pow_add]; ring
        _ = x ^ n * C := by rw [← hCA]
        _ = C * x ^ n := by ring
    have hdvd : y₁ ^ n ∣ C - A * x ^ k := dvd_diff_of_coprime_eq hx0 hnm heq
    have hy₁n_le : |y₁| ^ n ≤ (|C| + |A|) * (d ^ k * |y₁| ^ k) := by
      have hdvd_nat : y₁.natAbs ^ n ∣ (C - A * x ^ k).natAbs := by
        rw [← Int.natAbs_pow]
        exact Int.natAbs_dvd_natAbs.mpr hdvd
      have hle_abs : |y₁ ^ n| ≤ |C - A * x ^ k| := by
        have hnat := Nat.le_of_dvd (Int.natAbs_pos.mpr hC_Axk_ne) hdvd_nat
        rw [← Int.natAbs_pow] at hnat
        have hnat' : ((y₁ ^ n).natAbs : ℤ) ≤ ((C - A * x ^ k).natAbs : ℤ) := by
          exact_mod_cast hnat
        simpa [Int.natCast_natAbs] using hnat'
      rw [abs_pow] at hle_abs
      have hy_ge1 : (1 : ℤ) ≤ |y| ^ k := one_le_pow₀ (by linarith)
      have hx_le_y : |x| ^ k ≤ |y| ^ k := pow_le_pow_left₀ (abs_nonneg x) hxy.le k
      have hy_pow_eq : |y| ^ k = d ^ k * |y₁| ^ k := by
        rw [hy₁_abs, mul_pow]
      calc |y₁| ^ n
        _ ≤ |C - A * x ^ k| := hle_abs
        _ ≤ |C| + |A * x ^ k| := abs_sub _ _
        _ = |C| + |A| * |x| ^ k := by rw [abs_mul, abs_pow]
        _ ≤ |C| * |y| ^ k + |A| * |y| ^ k := by
            have hC1 : |C| ≤ |C| * |y| ^ k := le_mul_of_one_le_right (abs_nonneg C) hy_ge1
            gcongr
        _ = (|C| + |A|) * (d ^ k * |y₁| ^ k) := by rw [← hy_pow_eq]; ring
    have hm1 : 1 ≤ m := by omega
    have hlower := baker_two_term_lower hA hB hx₁_ge1 hxy₁ hm1 hzero₁
    have hB_ge1 : (1 : ℝ) ≤ (|B| : ℝ) := by exact_mod_cast Int.one_le_abs hB
    have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (by exact_mod_cast (by linarith : 0 < d)) k
    have hupper_int : |C * x₁ ^ n + D * y₁ ^ n| ≤ (|C| + |D|) * |y₁| ^ n := by
      have hx_le : |x₁| ^ n ≤ |y₁| ^ n := pow_le_pow_left₀ (abs_nonneg x₁) hxy₁.le n
      calc |C * x₁ ^ n + D * y₁ ^ n|
        _ ≤ |C * x₁ ^ n| + |D * y₁ ^ n| := abs_add_le _ _
        _ = |C| * |x₁| ^ n + |D| * |y₁| ^ n := by rw [abs_mul, abs_mul, abs_pow, abs_pow]
        _ ≤ |C| * |y₁| ^ n + |D| * |y₁| ^ n := by gcongr
        _ = (|C| + |D|) * |y₁| ^ n := by ring
    have hupper :
        (d : ℝ) ^ k * (|A * x₁ ^ m + B * y₁ ^ m| : ℝ) ≤
          ((|C| + |D| : ℤ) : ℝ) * (|y₁| : ℝ) ^ n := by
      have heq_abs : |(d ^ k * (A * x₁ ^ m + B * y₁ ^ m) : ℤ)| =
          d ^ k * |A * x₁ ^ m + B * y₁ ^ m| := by
        rw [abs_mul, abs_of_pos (pow_pos (by linarith : 0 < d) k)]
      have hcast_int :
          (d ^ k * |A * x₁ ^ m + B * y₁ ^ m| : ℤ) = |C * x₁ ^ n + D * y₁ ^ n| := by
        rw [← heq_abs, hdk_eq]
      have hcast :
          (d : ℝ) ^ k * (|A * x₁ ^ m + B * y₁ ^ m| : ℝ) =
            (|C * x₁ ^ n + D * y₁ ^ n| : ℝ) := by
        exact_mod_cast hcast_int
      rw [hcast]
      exact_mod_cast hupper_int
    have hy₁_pos : (0 : ℝ) < (|y₁| : ℝ) := by exact_mod_cast (by linarith : 0 < |y₁|)
    have hy₁n_pos : 0 < (|y₁| : ℝ) ^ n := pow_pos hy₁_pos n
    have hm_split : (|y₁| : ℝ) ^ m = (|y₁| : ℝ) ^ n * (|y₁| : ℝ) ^ k := by
      rw [hm_eq, pow_add]
    have hEM_pos : 0 < Real.exp 1 * (m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast hm1
      positivity
    set W : ℝ := (Real.exp 1 * (m : ℝ)) ^ (-bakerTwoTermConst A B * Real.log (|y₁| : ℝ))
    have hW_pos : 0 < W := Real.rpow_pos_of_pos hEM_pos _
    have hdk_y₁k_W :
        (|y₁| : ℝ) ^ n * ((d : ℝ) ^ k * (|y₁| : ℝ) ^ k * W) ≤
          (|y₁| : ℝ) ^ n * ((|C| + |D| : ℤ) : ℝ) := by
      calc (|y₁| : ℝ) ^ n * ((d : ℝ) ^ k * (|y₁| : ℝ) ^ k * W)
        _ = (d : ℝ) ^ k * (1 * (|y₁| : ℝ) ^ m * W) := by rw [hm_split]; ring
        _ ≤ (d : ℝ) ^ k * ((|B| : ℝ) * (|y₁| : ℝ) ^ m * W) := by gcongr
        _ ≤ (d : ℝ) ^ k * (|A * x₁ ^ m + B * y₁ ^ m| : ℝ) := by gcongr
        _ ≤ ((|C| + |D| : ℤ) : ℝ) * (|y₁| : ℝ) ^ n := hupper
        _ = (|y₁| : ℝ) ^ n * ((|C| + |D| : ℤ) : ℝ) := by ring
    have hdk_y₁k :
        (d : ℝ) ^ k * (|y₁| : ℝ) ^ k * W ≤ ((|C| + |D| : ℤ) : ℝ) :=
      le_of_mul_le_mul_left hdk_y₁k_W hy₁n_pos
    have hy₁n_real : (|y₁| : ℝ) ^ n ≤ ((|C| + |A| : ℤ) : ℝ) * ((d : ℝ) ^ k * (|y₁| : ℝ) ^ k) := by
      exact_mod_cast hy₁n_le
    have hCA_pos : (0 : ℝ) < ((|C| + |A| : ℤ) : ℝ) := by
      exact_mod_cast (by linarith : 0 < |C| + |A|)
    have hcomb :
        (|y₁| : ℝ) ^ n * W ≤ ((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ) := by
      calc (|y₁| : ℝ) ^ n * W
        _ ≤ (((|C| + |A| : ℤ) : ℝ) * ((d : ℝ) ^ k * (|y₁| : ℝ) ^ k)) * W :=
            mul_le_mul_of_nonneg_right hy₁n_real hW_pos.le
        _ = ((|C| + |A| : ℤ) : ℝ) * ((d : ℝ) ^ k * (|y₁| : ℝ) ^ k * W) := by ring
        _ ≤ ((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ) :=
            mul_le_mul_of_nonneg_left hdk_y₁k hCA_pos.le
    have hlog_le := Real.log_le_log (mul_pos hy₁n_pos hW_pos) hcomb
    rw [Real.log_mul hy₁n_pos.ne' hW_pos.ne', Real.log_pow] at hlog_le
    have hlogW : Real.log W =
        -bakerTwoTermConst A B * Real.log (|y₁| : ℝ) * Real.log (Real.exp 1 * (m : ℝ)) := by
      simp only [W, Real.log_rpow hEM_pos]
    rw [hlogW] at hlog_le
    have hlogy₁_pos : 0 < Real.log (|y₁| : ℝ) :=
      Real.log_pos (by exact_mod_cast (by linarith : (1 : ℤ) < |y₁|))
    have hdiv_logy₁ :
        (n : ℝ) - bakerTwoTermConst A B * Real.log (Real.exp 1 * (m : ℝ)) ≤
          Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log (|y₁| : ℝ) := by
      rw [le_div_iff₀ hlogy₁_pos]
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2y₁ : Real.log 2 ≤ Real.log (|y₁| : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hy₁_ge2)
    have hprod_ge1 : (1 : ℝ) ≤ ((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((|C| + |A| : ℤ) : ℝ) := by exact_mod_cast hCA_pos_int
      have h2 : (1 : ℝ) ≤ ((|C| + |D| : ℤ) : ℝ) := by exact_mod_cast hCD_pos_int
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hfrac_le :
        Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log (|y₁| : ℝ) ≤
          Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.log_nonneg hprod_ge1) hlog2_pos hlog2y₁
    linarith

private lemma real_le_of_le_mul_log {K₁ K₂ : ℝ} (hK₁ : 1 ≤ K₁)
    {m : ℕ} (hm : 1 ≤ m) (hle : (m : ℝ) ≤ K₁ * Real.log (Real.exp 1 * (m : ℝ)) + K₂) :
    (m : ℝ) ≤ 2 * (K₁ * Real.log (2 * Real.exp 1 * K₁) + K₂) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hK₁_pos : 0 < K₁ := by linarith
  set c : ℝ := (2 * Real.exp 1 * K₁)⁻¹
  have hc_pos : 0 < c := by positivity
  have hlog_sub : Real.log (c * (Real.exp 1 * (m : ℝ))) ≤ c * (Real.exp 1 * (m : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_eq :
      Real.log (Real.exp 1 * (m : ℝ)) =
        Real.log (c * (Real.exp 1 * (m : ℝ))) + Real.log (2 * Real.exp 1 * K₁) := by
    have hmul_eq : Real.exp 1 * (m : ℝ) = (c * (Real.exp 1 * (m : ℝ))) * (2 * Real.exp 1 * K₁) := by
      simp only [c]
      field_simp
    conv_lhs => rw [hmul_eq]
    exact Real.log_mul (by positivity) (by positivity)
  have hcm : K₁ * (c * (Real.exp 1 * (m : ℝ))) = (m : ℝ) / 2 := by
    simp only [c]
    field_simp
  have hbound :
      K₁ * Real.log (Real.exp 1 * (m : ℝ)) ≤
        (m : ℝ) / 2 - K₁ + K₁ * Real.log (2 * Real.exp 1 * K₁) := by
    rw [hlog_eq, mul_add]
    have := mul_le_mul_of_nonneg_left hlog_sub hK₁_pos.le
    linarith
  linarith

/-! ### Ordered Case $|x| < |y|$ and Main Theorems -/

private lemma shorey_tijdeman_ordered_bound {A B C D : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ E : ℕ, ∀ (x y : ℤ) (m n : ℕ),
      x ≠ 0 → y ≠ 0 → |x| < |y| → n < m →
      A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n →
      A * x ^ m ≠ C * x ^ n → m ≤ E := by
  let E₁ : ℕ := (|C| + |A|).natAbs + (|C| + |A| + |D|).natAbs
  let K₁ : ℝ := 2 * bakerTwoTermConst A B
  let K₂ : ℝ :=
    max 0 (Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log 2) +
      max 0 (Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log 2)
  let E₂ : ℕ := max A.natAbs (Nat.ceil (2 * (K₁ * Real.log (2 * Real.exp 1 * K₁) + K₂)))
  refine ⟨max E₁ E₂, fun x y m n hx hy hxy hnm heq hAC ↦ ?_⟩
  have hx_abs_ge1 : 1 ≤ |x| := Int.one_le_abs hx
  rcases eq_or_lt_of_le hx_abs_ge1 with hx1 | hx2
  · have hy2 : (2 : ℤ) ≤ |y| := by linarith
    have hfact : y ^ n * (B * y ^ (m - n) - D) = C * x ^ n - A * x ^ m := by
      have hym : y ^ m = y ^ n * y ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hnm.le]
      calc y ^ n * (B * y ^ (m - n) - D)
        _ = B * (y ^ n * y ^ (m - n)) - D * y ^ n := by ring
        _ = B * y ^ m - D * y ^ n := by rw [← hym]
        _ = C * x ^ n - A * x ^ m := by linarith
    have hrhs_ne : C * x ^ n - A * x ^ m ≠ 0 := sub_ne_zero.mpr hAC.symm
    have hfac_ne : B * y ^ (m - n) - D ≠ 0 := by
      intro h0
      apply hrhs_ne
      rw [← hfact, h0, mul_zero]
    have hfac_ge1 : 1 ≤ |B * y ^ (m - n) - D| := Int.one_le_abs hfac_ne
    have hxn_abs : |x ^ n| = 1 := by rw [abs_pow, ← hx1, one_pow]
    have hxm_abs : |x ^ m| = 1 := by rw [abs_pow, ← hx1, one_pow]
    have hrhs_le : |C * x ^ n - A * x ^ m| ≤ |C| + |A| := by
      calc |C * x ^ n - A * x ^ m|
        _ ≤ |C * x ^ n| + |A * x ^ m| := abs_sub _ _
        _ = |C| * |x ^ n| + |A| * |x ^ m| := by rw [abs_mul, abs_mul]
        _ = |C| + |A| := by rw [hxn_abs, hxm_abs, mul_one, mul_one]
    have hyn_le : |y| ^ n ≤ |C| + |A| := by
      have h1 : |y| ^ n ≤ |y| ^ n * |B * y ^ (m - n) - D| :=
        le_mul_of_one_le_right (pow_nonneg (abs_nonneg y) n) hfac_ge1
      have h2 : |y| ^ n * |B * y ^ (m - n) - D| = |C * x ^ n - A * x ^ m| := by
        rw [← abs_pow, ← abs_mul, hfact]
      linarith
    have hn_le : n ≤ (|C| + |A|).natAbs := by
      have hy_nat2 : 2 ≤ y.natAbs := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]
        exact hy2
      have h2n : (2 : ℕ) ^ n ≤ y.natAbs ^ n := Nat.pow_le_pow_left hy_nat2 n
      have hyn_nat : y.natAbs ^ n ≤ (|C| + |A|).natAbs := by
        have hCA_nonneg : 0 ≤ |C| + |A| := add_nonneg (abs_nonneg C) (abs_nonneg A)
        have hcast : ((y.natAbs ^ n : ℕ) : ℤ) ≤ ((|C| + |A|).natAbs : ℤ) := by
          push_cast
          rw [abs_of_nonneg hCA_nonneg]
          exact hyn_le
        exact Int.ofNat_le.mp hcast
      exact (Nat.lt_two_pow_self (n := n)).le.trans (h2n.trans hyn_nat)
    have hyk_le : |y| ^ (m - n) ≤ |C| + |A| + |D| := by
      have hyn_ge1 : 1 ≤ |y| ^ n := one_le_pow₀ (by linarith)
      have hB_ge1 : 1 ≤ |B| := Int.one_le_abs hB
      have h1 : |y| ^ (m - n) ≤ |B| * |y| ^ (m - n) :=
        le_mul_of_one_le_left (pow_nonneg (abs_nonneg y) _) hB_ge1
      have h2 : |B| * |y| ^ (m - n) ≤ |B * y ^ (m - n) - D| + |D| := by
        have htri : |B * y ^ (m - n)| ≤ |B * y ^ (m - n) - D| + |D| := by
          have := abs_add_le (B * y ^ (m - n) - D) D
          simpa [sub_add_cancel] using this
        simpa [abs_mul, abs_pow] using htri
      have h3 : |B * y ^ (m - n) - D| ≤ |C * x ^ n - A * x ^ m| := by
        have hle1 : |B * y ^ (m - n) - D| ≤ |y| ^ n * |B * y ^ (m - n) - D| :=
          le_mul_of_one_le_left (abs_nonneg _) hyn_ge1
        have h2' : |y| ^ n * |B * y ^ (m - n) - D| = |C * x ^ n - A * x ^ m| := by
          rw [← abs_pow, ← abs_mul, hfact]
        linarith
      linarith
    have hk_le : m - n ≤ (|C| + |A| + |D|).natAbs := by
      have hy_nat2 : 2 ≤ y.natAbs := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]
        exact hy2
      have h2k : (2 : ℕ) ^ (m - n) ≤ y.natAbs ^ (m - n) := Nat.pow_le_pow_left hy_nat2 (m - n)
      have hyk_nat : y.natAbs ^ (m - n) ≤ (|C| + |A| + |D|).natAbs := by
        have hCAD_nonneg : 0 ≤ |C| + |A| + |D| :=
          add_nonneg (add_nonneg (abs_nonneg C) (abs_nonneg A)) (abs_nonneg D)
        have hcast : ((y.natAbs ^ (m - n) : ℕ) : ℤ) ≤ ((|C| + |A| + |D|).natAbs : ℤ) := by
          push_cast
          rw [abs_of_nonneg hCAD_nonneg]
          exact hyk_le
        exact Int.ofNat_le.mp hcast
      exact (Nat.lt_two_pow_self (n := m - n)).le.trans (h2k.trans hyk_nat)
    have hm_le : m ≤ E₁ := by
      have : m = n + (m - n) := (Nat.add_sub_cancel' hnm.le).symm
      omega
    exact hm_le.trans (le_max_left E₁ E₂)
  · have hx2' : (2 : ℤ) ≤ |x| := Int.add_one_le_of_lt hx2
    by_cases hzero : A * x ^ m + B * y ^ m = 0
    · have hm_le : m ≤ A.natAbs := two_term_eq_zero_bound hA (by linarith) hxy hzero
      exact hm_le.trans ((le_max_left _ _).trans (le_max_right E₁ E₂))
    · have hk_bound := bound_diff_of_ge_two hA hB hx2' hxy hnm heq hzero
      rcases bound_n_of_ge_two hA hB hx2' hxy hnm heq hAC with hm_le | hn_bound
      · exact hm_le.trans ((le_max_left _ _).trans (le_max_right E₁ E₂))
      · have hm_real : (m : ℝ) ≤ K₁ * Real.log (Real.exp 1 * (m : ℝ)) + K₂ := by
          have hm_cast : (m : ℝ) = (n : ℝ) + ((m - n : ℕ) : ℝ) := by
            have : m = n + (m - n) := (Nat.add_sub_cancel' hnm.le).symm
            exact_mod_cast this
          have hmax1 :
              Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log 2 ≤
                max 0 (Real.log ((|C| + |D| : ℤ) : ℝ) / Real.log 2) :=
            le_max_right _ _
          have hmax2 :
              Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log 2 ≤
                max 0 (Real.log (((|C| + |A| : ℤ) : ℝ) * ((|C| + |D| : ℤ) : ℝ)) / Real.log 2) :=
            le_max_right _ _
          simp only [K₁, K₂]
          linarith
        have hK₁_ge1 : 1 ≤ K₁ := by
          have := two_le_bakerTwoTermConst A B
          simp only [K₁]
          linarith
        have hle_real := real_le_of_le_mul_log hK₁_ge1 (by omega : 1 ≤ m) hm_real
        have hm_ceil : m ≤ Nat.ceil (2 * (K₁ * Real.log (2 * Real.exp 1 * K₁) + K₂)) := by
          by_contra hlt
          have h1 : (Nat.ceil (2 * (K₁ * Real.log (2 * Real.exp 1 * K₁) + K₂)) : ℝ) < (m : ℝ) := by
            exact_mod_cast Nat.lt_of_not_le hlt
          linarith [Nat.le_ceil (2 * (K₁ * Real.log (2 * Real.exp 1 * K₁) + K₂))]
        exact hm_ceil.trans ((le_max_right _ _).trans (le_max_right E₁ E₂))

/-- **Theorem 1** (Shorey–Tijdeman): Given integers $A \ne 0$, $B \ne 0$, $C$, and $D$,
there exists a constant $E$ depending only on $A, B, C, D$ such that every solution in nonzero
integers $x, y$ with $|x| \ne |y|$ and integers $0 \le n < m$ to
$A x^m + B y^m = C x^n + D y^n$ with $A x^m \ne C x^n$ satisfies $m \le E$. -/
theorem shorey_tijdeman_bound {A B C D : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ E : ℕ, ∀ (x y : ℤ) (m n : ℕ),
      x ≠ 0 → y ≠ 0 → |x| ≠ |y| → n < m →
      A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n →
      A * x ^ m ≠ C * x ^ n → m ≤ E := by
  obtain ⟨E₁, hE₁⟩ := shorey_tijdeman_ordered_bound (C := C) (D := D) hA hB
  obtain ⟨E₂, hE₂⟩ := shorey_tijdeman_ordered_bound (C := D) (D := C) hB hA
  refine ⟨max E₁ E₂, fun x y m n hx hy hxy hnm heq hAC ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact (hE₁ x y m n hx hy hlt hnm heq hAC).trans (le_max_left E₁ E₂)
  · have hBD : B * y ^ m ≠ D * y ^ n := by
      intro h0
      apply hAC
      linarith
    have heq' : B * y ^ m + A * x ^ m = D * y ^ n + C * x ^ n := by linarith
    exact (hE₂ y x m n hy hx hgt hnm heq' hBD).trans (le_max_right E₁ E₂)

/-- Sharp variant of `shorey_tijdeman_bound` replacing global nonvanishing `x ≠ 0` and `y ≠ 0`
with the minimal boundary guard `n = 0 → x ≠ 0 ∧ y ≠ 0`. For `1 ≤ n`, nonvanishing of `x` and
`y` follows automatically from `A * x ^ m ≠ C * x ^ n` and
`A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n`. -/
theorem shorey_tijdeman_bound_of_nonzero_at_zero {A B C D : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ E : ℕ, ∀ (x y : ℤ) (m n : ℕ),
      (n = 0 → x ≠ 0 ∧ y ≠ 0) → |x| ≠ |y| → n < m →
      A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n →
      A * x ^ m ≠ C * x ^ n → m ≤ E := by
  obtain ⟨E, hE⟩ := shorey_tijdeman_bound (A := A) (B := B) (C := C) (D := D) hA hB
  refine ⟨E, fun x y m n h0 hxy hnm heq hAC ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hE x y m 0 (h0 rfl).1 (h0 rfl).2 hxy hnm heq hAC
  · have hx : x ≠ 0 := by
      intro hx0
      apply hAC
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      simp [hx0, zero_pow hm0, zero_pow hn0]
    have hy : y ≠ 0 := by
      intro hy0
      apply hAC
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      simp only [hy0, zero_pow hm0, zero_pow hn0, mul_zero, add_zero] at heq
      exact heq
    exact hE x y m n hx hy hxy hnm heq hAC

/-- Unconditional non-degenerate witness for `shorey_tijdeman_bound`:
$1 \cdot 2^3 + 1 \cdot 3^3 = 35 = 1 \cdot 2^1 + 11 \cdot 3^1$ with $1 \cdot 2^3 \ne 1 \cdot 2^1$. -/
theorem shorey_tijdeman_nonvacuous :
    ∃ (A B C D x y : ℤ) (m n : ℕ),
      A ≠ 0 ∧ B ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ |x| ≠ |y| ∧ n < m ∧
        A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n ∧
        A * x ^ m ≠ C * x ^ n :=
  ⟨1, 1, 1, 11, 2, 3, 3, 1, by norm_num⟩

/-- Under Lean's totalized convention $0^0 = 1$, omitting the nonzero hypothesis on $x$ allows
unbounded $m \ge 1$ for $(A, B, C, D, x, y, n) = (1, 1, 1, 0, 0, 1, 0)$. -/
theorem theorem1_zero_pow_zero_witness :
    ∃ (A B C D x y : ℤ) (n : ℕ),
      A ≠ 0 ∧ B ≠ 0 ∧ |x| ≠ |y| ∧
        ∀ m : ℕ, n < m →
          A * x ^ m + B * y ^ m = C * x ^ n + D * y ^ n ∧
          A * x ^ m ≠ C * x ^ n :=
  ⟨1, 1, 1, 0, 0, 1, 0, by norm_num, by norm_num, by norm_num, fun m hm ↦ by
    have hm0 : m ≠ 0 := by omega
    simp [zero_pow hm0]⟩

end Papers.arxiv_2105_01569
