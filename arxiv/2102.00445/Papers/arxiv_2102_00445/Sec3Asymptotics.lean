module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import Papers.arxiv_2102_00445.Sec3Diagonal

import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Section 3: Asymptotics of Convex Carlitz Polyominoes and Total Level Moments

Singularity-transfer asymptotics for convex Carlitz polyominoes by perimeter (Corollary 3.3,
`main.tex` lines 649–651) and total level moments $B(\nu) + U(\nu)$ over convex polyominoes
$\mathcal{CP}$ (Corollary 3.4, `main.tex` lines 659–661), proved in Lean with standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid Filter Asymptotics
open scoped Nat Topology Asymptotics PowerSeries

/-! ### 1. Binomial Power Series, Open-Disc Bounds, and Multichoose Estimates -/

private noncomputable def sec3BinSeries (α r : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.rescale (-r) (PowerSeries.binomialSeries ℝ (-α))

private lemma coeff_sec3BinSeries (α r : ℝ) (n : ℕ) :
    PowerSeries.coeff n (sec3BinSeries α r) = Ring.multichoose α n * r ^ n := by
  rw [sec3BinSeries, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    Ring.choose_neg', smul_eq_mul, mul_one, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow_natCast, neg_eq_neg_one_mul r, mul_pow,
    mul_comm ((-1 : ℝ) ^ n) (r ^ n), mul_assoc, ← mul_assoc ((-1 : ℝ) ^ n), ← mul_pow,
    show (-1 : ℝ) * (-1) = 1 by ring, one_pow, one_mul, mul_comm (r ^ n)]

private lemma constantCoeff_sec3BinSeries (α r : ℝ) :
    PowerSeries.constantCoeff (sec3BinSeries α r) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sec3BinSeries,
    Ring.multichoose_zero_right, pow_zero, mul_one]

private lemma sec3BinSeries_add (α β r : ℝ) :
    sec3BinSeries α r * sec3BinSeries β r = sec3BinSeries (α + β) r := by
  simp only [sec3BinSeries, ← map_mul, ← PowerSeries.binomialSeries_add, neg_add]

private lemma sec3BinSeries_zero (r : ℝ) : sec3BinSeries 0 r = 1 := by
  simp [sec3BinSeries, PowerSeries.binomialSeries_zero]

private lemma sec3BinSeries_neg_natCast (d : ℕ) (r : ℝ) :
    sec3BinSeries (-(d : ℝ)) r = (1 - PowerSeries.C r * PowerSeries.X) ^ d := by
  rw [sec3BinSeries, neg_neg, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one]
  have hX : PowerSeries.rescale (-r) (PowerSeries.X : ℝ⟦X⟧) =
      -(PowerSeries.C r * PowerSeries.X) := by
    ext n; rw [PowerSeries.coeff_rescale, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with h <;> simp [h]
  rw [hX, ← sub_eq_add_neg]

private lemma ps_inv_eq_of_mul_eq_one {f g : ℝ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1)
    (hfg : f * g = 1) : f⁻¹ = g := by
  have hne : f ≠ 0 := fun h0 ↦ by have hc := congrArg PowerSeries.constantCoeff h0; simp [hf] at hc
  exact mul_left_cancel₀ hne ((PowerSeries.mul_inv_cancel f (by simp [hf])).trans hfg.symm)

private lemma ps_inv_of_sq_eq_one {f g : ℝ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (hsq : (f * g) ^ 2 = 1 ^ 2) : f⁻¹ = g :=
  ps_inv_eq_of_mul_eq_one hf (PowerSeries.eq_of_sq_eq_of_constantCoeff
    (by simp [hf, hg]) (by simp [hf, hg]) hsq rfl)

private lemma inv_one_sub_C_mul_X_pow (d : ℕ) (r : ℝ) :
    ((1 - PowerSeries.C r * PowerSeries.X : ℝ⟦X⟧) ^ d)⁻¹ = sec3BinSeries (d : ℝ) r :=
  ps_inv_eq_of_mul_eq_one (by simp)
    (by rw [← sec3BinSeries_neg_natCast, sec3BinSeries_add, neg_add_cancel, sec3BinSeries_zero])

private lemma one_sub_C_mul_X_pow_mul_bin_sq (d : ℕ) (r : ℝ) :
    (1 - PowerSeries.C r * PowerSeries.X : ℝ⟦X⟧) ^ d *
      sec3BinSeries ((d : ℝ) / 2) r ^ 2 = 1 := by
  rw [sq, sec3BinSeries_add, show (d : ℝ) / 2 + (d : ℝ) / 2 = (d : ℝ) by ring,
    ← sec3BinSeries_neg_natCast, sec3BinSeries_add, neg_add_cancel, sec3BinSeries_zero]

private lemma inv_mul_of_constantCoeff_one {f g : ℝ⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    (f * g)⁻¹ = f⁻¹ * g⁻¹ :=
  ps_inv_eq_of_mul_eq_one (by simp [hf, hg]) (by
    rw [mul_mul_mul_comm, PowerSeries.mul_inv_cancel f (by simp [hf]),
      PowerSeries.mul_inv_cancel g (by simp [hg]), mul_one])

private lemma map_inv_of_constantCoeff_one {f : ℚ⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map (algebraMap ℚ ℝ) f⁻¹ = (PowerSeries.map (algebraMap ℚ ℝ) f)⁻¹ := by
  have h1 := congrArg (PowerSeries.map (algebraMap ℚ ℝ))
    (PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero))
  rw [map_mul, map_one] at h1
  have hcf : PowerSeries.constantCoeff (PowerSeries.map (algebraMap ℚ ℝ) f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hf, map_one]
  exact (ps_inv_eq_of_mul_eq_one hcf h1).symm

private lemma C_ne_zero_of_ne {r : ℝ} (hr : r ≠ 0) : (PowerSeries.C r : ℝ⟦X⟧) ≠ 0 :=
  fun h0 ↦ hr (by simpa using congrArg PowerSeries.constantCoeff h0)

private lemma multichoose_succ (α : ℝ) (n : ℕ) :
    Ring.multichoose α (n + 1) = (α + (n : ℝ)) / ((n : ℝ) + 1) * Ring.multichoose α n := by
  rw [Ring.multichoose_eq_prod_range_div_factorial, Ring.multichoose_eq_prod_range_div_factorial,
    Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma multichoose_three_halves_nonneg (n : ℕ) : 0 ≤ Ring.multichoose (3 / 2 : ℝ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [multichoose_succ]; exact mul_nonneg (div_nonneg (by positivity) (by positivity)) ih

private lemma multichoose_three_halves_le_succ (n : ℕ) :
    Ring.multichoose (3 / 2 : ℝ) n ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [multichoose_succ, Nat.cast_add, Nat.cast_one]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left ih
      (div_nonneg (by positivity : 0 ≤ 3 / 2 + (n : ℝ)) hpos.le)
    rw [div_mul_cancel₀ _ hpos.ne'] at h1; linarith

private lemma multichoose_three_halves_mono {m n : ℕ} (hmn : m ≤ n) :
    Ring.multichoose (3 / 2 : ℝ) m ≤ Ring.multichoose (3 / 2 : ℝ) n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_; rw [multichoose_succ]
    exact le_mul_of_one_le_left (multichoose_three_halves_nonneg k)
      ((le_div_iff₀ (by positivity)).mpr (by linarith))

private lemma abs_multichoose_neg_three_halves_le (n : ℕ) :
    |Ring.multichoose (-3 / 2 : ℝ) n| ≤ 3 / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [multichoose_succ, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hrat : |-3 / 2 + (n : ℝ)| / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity), abs_le]; constructor <;> linarith
      exact (mul_le_mul hrat ih (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma multichoose_three_eq (n : ℕ) :
    Ring.multichoose (3 : ℝ) n = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Ring.multichoose_succ_succ, Ring.multichoose_two,
      ← show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, ih]; push_cast; ring

private lemma multichoose_isBigO_rpow (α : ℝ) (hα : ∀ k : ℕ, α ≠ -(k : ℝ)) :
    (fun n : ℕ ↦ Ring.multichoose α n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) :=
  (Real.isEquivalent_multichoose hα).isBigO.trans
    (((Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (α - 1)) atTop).const_mul_left
      (Real.Gamma α)⁻¹).congr_left fun n ↦ by rw [div_eq_mul_inv, mul_comm])

private lemma rpow_sub_half_isLittleO_pow (k : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) - 1 / 2)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_sub hn_pos,
      show (k : ℝ) - 1 / 2 - k = -(1 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le,
      Real.sqrt_eq_rpow]
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (pow_ne_zero k (Nat.cast_pos.mpr hn).ne')

private lemma onOpenDisc_one_of_norm_coeff_le_nat_succ {f : ℝ⟦X⟧}
    (hf : ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ (n : ℝ) + 1) : f.OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]; intro r hr0 hr1; rw [PowerSeries.isRestricted_iff']
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_inv₀ hr0).mpr hr1)).congr fun n ↦ by
      rw [pow_one, inv_pow, div_inv_eq_mul]
  exact squeeze_zero (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
    (fun n ↦ mul_le_mul_of_nonneg_right (hf n) (pow_nonneg hr0.le n))
    (by simpa [add_mul, zero_add] using h1.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1))

private lemma coeff_X_pow_mul_sub {f : ℝ⟦X⟧} {k n : ℕ} (hk : k ≤ n) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = PowerSeries.coeff (n - k) f := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-! ### 2. Corollary 3.3: Convex Carlitz Polyominoes by Perimeter -/

private noncomputable def sec3RootA : ℝ := (3 + √5) / 2
private noncomputable def sec3RootB : ℝ := (3 - √5) / 2
private noncomputable def sec3C2 : ℝ := (7 - 3 * √5) / 20
private noncomputable def sec3C1 : ℝ := -69 / 40 + (153 / 200) * √5
private noncomputable def sec3P1R : ℝ⟦X⟧ := PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1
private noncomputable def sec3P2R : ℝ⟦X⟧ := PowerSeries.X ^ 2 + PowerSeries.X + 1
private noncomputable def sec3AR : ℝ⟦X⟧ :=
  PowerSeries.X ^ 8 - 3 * PowerSeries.X ^ 7 + 4 * PowerSeries.X ^ 5 + 3 * PowerSeries.X ^ 4 +
    4 * PowerSeries.X ^ 3 - 3 * PowerSeries.X + 1
private noncomputable def sec3BR : ℝ⟦X⟧ := PowerSeries.X ^ 2 - PowerSeries.X - 1
private noncomputable def sec3Q2Num : ℝ⟦X⟧ :=
  (PowerSeries.C 275 + PowerSeries.C (-123) * PowerSeries.C √5) +
    (PowerSeries.C (-815) + PowerSeries.C 361 * PowerSeries.C √5) * PowerSeries.X +
    (PowerSeries.C (-230) + PowerSeries.C 170 * PowerSeries.C √5) * PowerSeries.X ^ 2 +
    (PowerSeries.C (-220) + PowerSeries.C 200 * PowerSeries.C √5) * PowerSeries.X ^ 3 +
    (PowerSeries.C 2920 + PowerSeries.C (-1234) * PowerSeries.C √5) * PowerSeries.X ^ 4 +
    (PowerSeries.C 3535 + PowerSeries.C (-1543) * PowerSeries.C √5) * PowerSeries.X ^ 5 +
    (PowerSeries.C 3300 + PowerSeries.C (-1500) * PowerSeries.C √5) * PowerSeries.X ^ 6 +
    (PowerSeries.C 1500 + PowerSeries.C (-700) * PowerSeries.C √5) * PowerSeries.X ^ 7 +
    (PowerSeries.C 700 + PowerSeries.C (-300) * PowerSeries.C √5) * PowerSeries.X ^ 8
private noncomputable def sec3Q2R : ℝ⟦X⟧ := PowerSeries.C (1 / 200 : ℝ) * sec3Q2Num
private noncomputable def sec3SqrtR : ℝ⟦X⟧ :=
  PowerSeries.map (algebraMap ℚ ℝ)
    (PowerSeries.posSqrt ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1) *
      (PowerSeries.X ^ 2 + PowerSeries.X + 1)))

private lemma sec3Root_props :
    0 < sec3RootA ∧ 0 < sec3RootB ∧ sec3RootB < 1 ∧ sec3RootA + sec3RootB = 3 ∧
      sec3RootA * sec3RootB = 1 ∧ sec3C2 = sec3RootB ^ 2 / 10 ∧ 0 < sec3C2 := by
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hs2 : 2 < √5 := by nlinarith
  have hs3 : √5 < 3 := by nlinarith
  have hc2 : sec3C2 = sec3RootB ^ 2 / 10 := by
    dsimp only [sec3C2, sec3RootB]; linear_combination -hsq5 / 40
  refine ⟨by dsimp only [sec3RootA]; linarith, by dsimp only [sec3RootB]; linarith,
    by dsimp only [sec3RootB]; linarith, by dsimp only [sec3RootA, sec3RootB]; ring,
    by dsimp only [sec3RootA, sec3RootB]; linear_combination -hsq5 / 4, hc2, ?_⟩
  rw [hc2]; have hb0 : 0 < sec3RootB := by dsimp only [sec3RootB]; linarith
  positivity

private lemma sec3P1R_fac :
    sec3P1R = (1 - PowerSeries.C sec3RootA * PowerSeries.X) *
      (1 - PowerSeries.C sec3RootB * PowerSeries.X) := by
  obtain ⟨_, _, _, hsum, hmul, _, _⟩ := sec3Root_props
  rw [sec3P1R, show (1 - PowerSeries.C sec3RootA * PowerSeries.X) *
      (1 - PowerSeries.C sec3RootB * PowerSeries.X) =
      PowerSeries.C (sec3RootA * sec3RootB) * PowerSeries.X ^ 2 -
        PowerSeries.C (sec3RootA + sec3RootB) * PowerSeries.X + 1 by
    simp only [map_mul, map_add]; ring, hmul, hsum, map_one, one_mul]
  simp [map_ofNat]

private lemma cor3_3_poly_id {R : Type*} [CommRing R] {s5 X : R} (hs5 : s5 ^ 2 = 5) :
    1600 * (X ^ 2 * (X ^ 8 - 3 * X ^ 7 + 4 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 - 3 * X + 1)) =
      2 * (70 - 30 * s5) * (2 - (3 - s5) * X) ^ 2 * (X ^ 2 + X + 1) ^ 2 +
      (-345 + 153 * s5) * (2 - (3 + s5) * X) * (2 - (3 - s5) * X) ^ 2 * (X ^ 2 + X + 1) ^ 2 +
      2 * (2 - (3 + s5) * X) ^ 2 *
        ((275 - 123 * s5) + (-815 + 361 * s5) * X + (-230 + 170 * s5) * X ^ 2 +
          (-220 + 200 * s5) * X ^ 3 + (2920 - 1234 * s5) * X ^ 4 + (3535 - 1543 * s5) * X ^ 5 +
          (3300 - 1500 * s5) * X ^ 6 + (1500 - 700 * s5) * X ^ 7 + (700 - 300 * s5) * X ^ 8) := by
  have hs3 : s5 ^ 3 = 5 * s5 := by linear_combination s5 * hs5
  have hs4 : s5 ^ 4 = 25 := by linear_combination (s5 ^ 2 + 5) * hs5
  rw [← sub_eq_zero]; ring_nf; simp only [hs5, hs3, hs4]; ring

private lemma cor3_3_real_rat_id :
    PowerSeries.X ^ 2 * sec3AR =
      PowerSeries.C sec3C2 * (1 - PowerSeries.C sec3RootB * PowerSeries.X) ^ 2 * sec3P2R ^ 2 +
      PowerSeries.C sec3C1 * (1 - PowerSeries.C sec3RootA * PowerSeries.X) *
        (1 - PowerSeries.C sec3RootB * PowerSeries.X) ^ 2 * sec3P2R ^ 2 +
      (1 - PowerSeries.C sec3RootA * PowerSeries.X) ^ 2 * sec3Q2R := by
  have hC5 : (PowerSeries.C √5 : ℝ⟦X⟧) ^ 2 = 5 := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have hid := cor3_3_poly_id (X := (PowerSeries.X : ℝ⟦X⟧)) hC5
  refine mul_left_cancel₀ (C_ne_zero_of_ne (by norm_num : (1600 : ℝ) ≠ 0)) ?_
  rw [map_ofNat]
  have h2 : (2 : ℝ⟦X⟧) * PowerSeries.C (2⁻¹ : ℝ) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  have hCa : (2 : ℝ⟦X⟧) * (1 - PowerSeries.C sec3RootA * PowerSeries.X) =
      2 - (3 + PowerSeries.C √5) * PowerSeries.X := by
    rw [sec3RootA, show ((3 + √5) / 2 : ℝ) = 3 * 2⁻¹ + √5 * 2⁻¹ by ring, map_add, map_mul,
      map_mul, map_ofNat]
    linear_combination -3 * PowerSeries.X * h2 - PowerSeries.C √5 * PowerSeries.X * h2
  have hCb : (2 : ℝ⟦X⟧) * (1 - PowerSeries.C sec3RootB * PowerSeries.X) =
      2 - (3 - PowerSeries.C √5) * PowerSeries.X := by
    rw [sec3RootB, show ((3 - √5) / 2 : ℝ) = 3 * 2⁻¹ - √5 * 2⁻¹ by ring, map_sub, map_mul,
      map_mul, map_ofNat]
    linear_combination -3 * PowerSeries.X * h2 + PowerSeries.C √5 * PowerSeries.X * h2
  have hC_lin : ∀ (r p q : ℝ), 200 * r = p + q * √5 →
      (200 : ℝ⟦X⟧) * PowerSeries.C r = PowerSeries.C p + PowerSeries.C q * PowerSeries.C √5 :=
    fun r p q h ↦ by rw [← map_ofNat PowerSeries.C 200, ← map_mul, h, map_add, map_mul]
  have hc2_eq : (200 : ℝ⟦X⟧) * PowerSeries.C sec3C2 = 70 - 30 * PowerSeries.C √5 := by
    simpa [map_neg, map_ofNat, sub_eq_add_neg] using
      hC_lin sec3C2 70 (-30) (by dsimp only [sec3C2]; ring)
  have hc1_eq : (200 : ℝ⟦X⟧) * PowerSeries.C sec3C1 = -345 + 153 * PowerSeries.C √5 := by
    simpa [map_neg, map_ofNat] using hC_lin sec3C1 (-345) 153 (by dsimp only [sec3C1]; ring)
  have hQ2_eq : (200 : ℝ⟦X⟧) * sec3Q2R = sec3Q2Num := by
    rw [sec3Q2R, ← mul_assoc, ← map_ofNat PowerSeries.C 200, ← map_mul]; norm_num
  have hQ2_rw : sec3Q2Num =
      (275 - 123 * PowerSeries.C √5) + (-815 + 361 * PowerSeries.C √5) * PowerSeries.X +
      (-230 + 170 * PowerSeries.C √5) * PowerSeries.X ^ 2 +
      (-220 + 200 * PowerSeries.C √5) * PowerSeries.X ^ 3 +
      (2920 - 1234 * PowerSeries.C √5) * PowerSeries.X ^ 4 +
      (3535 - 1543 * PowerSeries.C √5) * PowerSeries.X ^ 5 +
      (3300 - 1500 * PowerSeries.C √5) * PowerSeries.X ^ 6 +
      (1500 - 700 * PowerSeries.C √5) * PowerSeries.X ^ 7 +
      (700 - 300 * PowerSeries.C √5) * PowerSeries.X ^ 8 := by
    rw [sec3Q2Num]; simp only [map_neg, map_ofNat]; ring
  change 1600 * (PowerSeries.X ^ 2 * sec3AR) = _
  rw [sec3AR, hid, ← sec3P2R, ← hQ2_rw, ← hCa, ← hCb, ← hc2_eq, ← hc1_eq, ← hQ2_eq]; ring

private lemma cor3_3_H_rat_onOpenDisc :
    (sec3Q2R * ((1 - PowerSeries.C sec3RootB * PowerSeries.X) ^ 2 *
      sec3P2R ^ 2)⁻¹).OnOpenDisc 1 := by
  obtain ⟨_, hb0, hb1, _, _, _, _⟩ := sec3Root_props
  have hQ2 : sec3Q2R.OnOpenDisc 1 := by
    have hc : ∀ (a b : ℝ), (PowerSeries.C a + PowerSeries.C b * PowerSeries.C √5).OnOpenDisc 1 :=
      fun a b ↦ (PowerSeries.onOpenDisc_C _).add
        ((PowerSeries.onOpenDisc_C _).mul (PowerSeries.onOpenDisc_C _))
    rw [sec3Q2R, sec3Q2Num]
    exact (PowerSeries.onOpenDisc_C _).mul
      (((((((((hc 275 (-123)).add ((hc (-815) 361).mul PowerSeries.onOpenDisc_X)).add
        ((hc (-230) 170).mul (PowerSeries.onOpenDisc_X.pow 2))).add
        ((hc (-220) 200).mul (PowerSeries.onOpenDisc_X.pow 3))).add
        ((hc 2920 (-1234)).mul (PowerSeries.onOpenDisc_X.pow 4))).add
        ((hc 3535 (-1543)).mul (PowerSeries.onOpenDisc_X.pow 5))).add
        ((hc 3300 (-1500)).mul (PowerSeries.onOpenDisc_X.pow 6))).add
        ((hc 1500 (-700)).mul (PowerSeries.onOpenDisc_X.pow 7))).add
        ((hc 700 (-300)).mul (PowerSeries.onOpenDisc_X.pow 8)))
  have hFb : (1 - PowerSeries.C sec3RootB * PowerSeries.X : ℝ⟦X⟧)⁻¹.OnOpenDisc 1 := by
    have hinv : (1 - PowerSeries.C sec3RootB * PowerSeries.X : ℝ⟦X⟧)⁻¹ =
        PowerSeries.mk fun n ↦ sec3RootB ^ n := by
      have h1 := inv_one_sub_C_mul_X_pow 1 sec3RootB; rw [pow_one] at h1
      rw [h1]; ext n; rw [PowerSeries.coeff_mk, coeff_sec3BinSeries]; simp
    rw [hinv]
    exact (PowerSeries.onOpenDisc_mk_pow sec3RootB).mono
      (by rw [Real.norm_of_nonneg hb0.le]; exact (one_le_inv₀ hb0).mpr hb1.le)
  have hFx3 : (PowerSeries.mk fun n : ℕ ↦ if 3 ∣ n then (1 : ℝ) else 0).OnOpenDisc 1 := by
    refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩; simp only [PowerSeries.coeff_mk]; split_ifs <;> norm_num
  have hP2_inv : sec3P2R⁻¹ = (1 - PowerSeries.X) *
      PowerSeries.mk fun n : ℕ ↦ if 3 ∣ n then (1 : ℝ) else 0 := by
    let F3 : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ if 3 ∣ n then (1 : ℝ) else 0
    have hF3_mul : (1 - PowerSeries.X ^ 3) * F3 = 1 := by
      ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
      rcases lt_or_ge n 3 with hn3 | hn3
      · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega), sub_zero]
        have hndiv : 3 ∣ n ↔ n = 0 := ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ by simp [h]⟩
        simp only [F3, PowerSeries.coeff_mk, hndiv]
      · rw [coeff_X_pow_mul_sub hn3, ite_eq_right_iff.mpr (by omega)]
        have hdiv : 3 ∣ n ↔ 3 ∣ n - 3 :=
          ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
        by_cases h3 : 3 ∣ n <;> simp [F3, h3, hdiv.mp, mt hdiv.mpr]
    exact ps_inv_eq_of_mul_eq_one (by simp [sec3P2R]) (by
      rw [← mul_assoc, show sec3P2R * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ 3 by
        rw [sec3P2R]; ring, hF3_mul])
  have hP2d : sec3P2R⁻¹.OnOpenDisc 1 := by
    rw [hP2_inv]; exact (PowerSeries.onOpenDisc_one.sub PowerSeries.onOpenDisc_X).mul hFx3
  rw [inv_mul_of_constantCoeff_one (by simp) (by simp [sec3P2R]),
    sq (1 - PowerSeries.C sec3RootB * PowerSeries.X : ℝ⟦X⟧),
    inv_mul_of_constantCoeff_one (by simp) (by simp), ← sq,
    sq sec3P2R, inv_mul_of_constantCoeff_one (by simp [sec3P2R]) (by simp [sec3P2R]), ← sq]
  exact hQ2.mul ((hFb.pow 2).mul (hP2d.pow 2))

private lemma cor3_3_rad_factor :
    (sec3P1R * sec3P2R * sec3SqrtR)⁻¹ =
      sec3BinSeries (3 / 2) sec3RootA *
        (sec3BinSeries (3 / 2) sec3RootB * sec3BinSeries (-3 / 2) 1 *
          PowerSeries.expand 3 (by norm_num) (sec3BinSeries (3 / 2) 1)) := by
  let F_a3 := sec3BinSeries (3 / 2) sec3RootA
  let F_b3 := sec3BinSeries (3 / 2) sec3RootB
  let F_m1 := sec3BinSeries (-3 / 2) 1
  let F_x3 := PowerSeries.expand 3 (by norm_num) (sec3BinSeries (3 / 2) 1)
  have hP12c_Q : PowerSeries.constantCoeff
      ((PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1 : ℚ⟦X⟧) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1)) = 1 := by simp
  have hs_sq : sec3SqrtR ^ 2 = sec3P1R * sec3P2R := by
    rw [sec3SqrtR, ← map_pow, PowerSeries.posSqrt_sq hP12c_Q]
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_X,
      sec3P1R, sec3P2R]
  have hs_c : PowerSeries.constantCoeff sec3SqrtR = 1 := by
    rw [sec3SqrtR, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_posSqrt, map_one]
  have hFa : (1 - PowerSeries.C sec3RootA * PowerSeries.X) ^ 3 * F_a3 ^ 2 = 1 := by
    simpa [Nat.cast_ofNat] using one_sub_C_mul_X_pow_mul_bin_sq 3 sec3RootA
  have hFb : (1 - PowerSeries.C sec3RootB * PowerSeries.X) ^ 3 * F_b3 ^ 2 = 1 := by
    simpa [Nat.cast_ofNat] using one_sub_C_mul_X_pow_mul_bin_sq 3 sec3RootB
  have hFm : F_m1 ^ 2 = (1 - PowerSeries.X) ^ 3 := by
    dsimp only [F_m1]; rw [sq, sec3BinSeries_add,
      show (-3 / 2 : ℝ) + (-3 / 2) = -((3 : ℕ) : ℝ) by norm_num, sec3BinSeries_neg_natCast]
    simp
  have hFx : (1 - PowerSeries.X ^ 3) ^ 3 * F_x3 ^ 2 = 1 := by
    have h0 := congrArg (PowerSeries.expand 3 (by norm_num)) (one_sub_C_mul_X_pow_mul_bin_sq 3 1)
    simpa only [Nat.cast_ofNat, map_mul, map_pow, map_sub, map_one, PowerSeries.expand_C,
      PowerSeries.expand_X, one_mul] using h0
  have h1mX3_ne : (1 - PowerSeries.X : ℝ⟦X⟧) ^ 3 ≠ 0 := fun h0 ↦ by
    have hc := congrArg PowerSeries.constantCoeff h0; simp at hc
  have hsq_eq : (sec3P1R * sec3P2R * sec3SqrtR * (F_a3 * (F_b3 * F_m1 * F_x3))) ^ 2 = 1 ^ 2 := by
    refine mul_left_cancel₀ h1mX3_ne ?_
    rw [one_pow, mul_one, mul_pow, mul_pow, hs_sq]
    have hP2_rel : (1 - PowerSeries.X) * sec3P2R = 1 - PowerSeries.X ^ 3 := by rw [sec3P2R]; ring
    have halg : ∀ u a b p s fa fb fm fx : ℝ⟦X⟧, u = 1 - PowerSeries.X → p = a * b →
        u ^ 3 * ((p * s) ^ 2 * (p * s) * (fa * (fb * fm * fx)) ^ 2) =
          (a ^ 3 * fa ^ 2) * (b ^ 3 * fb ^ 2) * ((u * s) ^ 3 * fx ^ 2) * fm ^ 2 := by
      intros; subst_vars; ring
    rw [halg (1 - PowerSeries.X) _ _ sec3P1R sec3P2R F_a3 F_b3 F_m1 F_x3 rfl sec3P1R_fac,
      hFa, hFb, hP2_rel, hFx, hFm]; ring
  exact ps_inv_of_sq_eq_one (by simp [sec3P1R, sec3P2R, hs_c])
    (by simp [constantCoeff_sec3BinSeries]) hsq_eq

private lemma cor3_3_rad_isLittleO :
    (fun n : ℕ ↦ PowerSeries.coeff n
      (PowerSeries.X ^ 4 * sec3BR ^ 2 * (sec3P1R * sec3P2R * sec3SqrtR)⁻¹)) =o[atTop]
      (fun n : ℕ ↦ sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n) := by
  let F_a3 := sec3BinSeries (3 / 2) sec3RootA
  let F_b3 := sec3BinSeries (3 / 2) sec3RootB
  let F_m1 := sec3BinSeries (-3 / 2) 1
  let F_x3 := PowerSeries.expand 3 (by norm_num) (sec3BinSeries (3 / 2) 1)
  let R_rad : ℝ⟦X⟧ := PowerSeries.X ^ 4 * sec3BR ^ 2 * F_b3 * F_m1 * F_x3
  have hRad_eq : PowerSeries.X ^ 4 * sec3BR ^ 2 * (sec3P1R * sec3P2R * sec3SqrtR)⁻¹ =
      F_a3 * R_rad := by rw [cor3_3_rad_factor]; dsimp only [F_a3, R_rad, F_b3, F_m1, F_x3]; ring
  obtain ⟨ha0, hb0, hb1, _, hab_mul, _, hc2_pos⟩ := sec3Root_props
  have hFb_disc : F_b3.OnOpenDisc 1 := onOpenDisc_one_of_norm_coeff_le_nat_succ fun n ↦ by
    dsimp only [F_b3]; rw [coeff_sec3BinSeries, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (multichoose_three_halves_nonneg n), abs_of_nonneg (pow_nonneg hb0.le n)]
    exact (mul_le_mul_of_nonneg_right (multichoose_three_halves_le_succ n)
      (pow_nonneg hb0.le n)).trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hb0.le hb1.le))
  have hFm_disc : F_m1.OnOpenDisc 1 :=
    PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨3 / 2, by
      rintro _ ⟨n, rfl⟩; dsimp only [F_m1]
      rw [coeff_sec3BinSeries, one_pow, mul_one, Real.norm_eq_abs]
      exact abs_multichoose_neg_three_halves_le n⟩
  have hFx_disc : F_x3.OnOpenDisc 1 := onOpenDisc_one_of_norm_coeff_le_nat_succ fun n ↦ by
    dsimp only [F_x3]; rw [PowerSeries.coeff_expand]; split_ifs
    · rw [coeff_sec3BinSeries, one_pow, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (multichoose_three_halves_nonneg _)]
      exact (multichoose_three_halves_le_succ _).trans
        (by exact_mod_cast Nat.succ_le_succ (Nat.div_le_self n 3))
    · rw [norm_zero]; positivity
  have hB_disc : sec3BR.OnOpenDisc 1 := by
    rw [sec3BR]; exact ((PowerSeries.onOpenDisc_X.pow 2).sub PowerSeries.onOpenDisc_X).sub
      PowerSeries.onOpenDisc_one
  have hR_disc : R_rad.OnOpenDisc 1 :=
    ((((PowerSeries.onOpenDisc_X.pow 4).mul (hB_disc.pow 2)).mul hFb_disc).mul hFm_disc).mul
      hFx_disc
  have hsum : Summable fun k : ℕ ↦ ‖PowerSeries.coeff k R_rad‖ * sec3RootB ^ k :=
    hR_disc.summable_norm_coeff_mul_pow (by rw [abs_of_pos hb0]; exact hb1)
  let M : ℝ := ∑' k : ℕ, ‖PowerSeries.coeff k R_rad‖ * sec3RootB ^ k
  have hbound : ∀ n : ℕ, ‖PowerSeries.coeff n (F_a3 * R_rad)‖ ≤
      M * (Ring.multichoose (3 / 2 : ℝ) n * sec3RootA ^ n) := fun n ↦ by
    rw [PowerSeries.coeff_mul]; refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ij ∈ Finset.antidiagonal n,
        ‖PowerSeries.coeff ij.1 F_a3 * PowerSeries.coeff ij.2 R_rad‖ ≤
          (Ring.multichoose (3 / 2 : ℝ) n * sec3RootA ^ n) *
            (‖PowerSeries.coeff ij.2 R_rad‖ * sec3RootB ^ ij.2) := fun ij hij ↦ by
      have hij_eq : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      have hapow : sec3RootA ^ ij.1 = sec3RootA ^ n * sec3RootB ^ ij.2 := by
        rw [← hij_eq, pow_add, mul_assoc, ← mul_pow, hab_mul, one_pow, mul_one]
      have hnn := multichoose_three_halves_nonneg ij.1
      have hmc := multichoose_three_halves_mono (show ij.1 ≤ n by omega)
      rw [norm_mul, coeff_sec3BinSeries, hapow, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show Ring.multichoose (3 / 2 : ℝ) ij.1 * (sec3RootA ^ n * sec3RootB ^ ij.2) *
          ‖PowerSeries.coeff ij.2 R_rad‖ = (Ring.multichoose (3 / 2 : ℝ) ij.1 * sec3RootA ^ n) *
            (‖PowerSeries.coeff ij.2 R_rad‖ * sec3RootB ^ ij.2) by ring]
      gcongr
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
    rw [(Finset.sum_image (f := fun k ↦ ‖PowerSeries.coeff k R_rad‖ * sec3RootB ^ k)
      (s := Finset.antidiagonal n) fun ij₁ h₁ ij₂ h₂ heq ↦ by
        have := Finset.mem_antidiagonal.mp h₁; have := Finset.mem_antidiagonal.mp h₂
        exact Prod.ext (by omega) heq).symm]
    have hts := hsum.sum_le_tsum ((Finset.antidiagonal n).image Prod.snd) fun k _ ↦
      mul_nonneg (norm_nonneg _) (pow_nonneg hb0.le k)
    exact (mul_le_mul_of_nonneg_left hts (mul_nonneg (multichoose_three_halves_nonneg n)
      (pow_nonneg ha0.le n))).trans_eq (by ring)
  have hO_rad : (fun n : ℕ ↦ PowerSeries.coeff n (F_a3 * R_rad)) =O[atTop]
      (fun n : ℕ ↦ Ring.multichoose (3 / 2 : ℝ) n * sec3RootA ^ n) :=
    Asymptotics.isBigO_iff.mpr ⟨M, Eventually.of_forall fun n ↦ (hbound n).trans (by
      rw [Real.norm_of_nonneg (mul_nonneg (multichoose_three_halves_nonneg n)
        (pow_nonneg ha0.le n))])⟩
  have hmc_o : (fun n : ℕ ↦ Ring.multichoose (3 / 2 : ℝ) n) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) + 1) :=
    ((multichoose_isBigO_rpow (3 / 2 : ℝ) fun k hk ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]).congr_right fun _ ↦ by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]).trans_isLittleO
      (((rpow_sub_half_isLittleO_pow 1).congr_left fun _ ↦ by
        rw [show ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 by norm_num]).trans_isBigO
        (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
          rw [pow_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg n),
            Real.norm_of_nonneg (by positivity)]; linarith⟩))
  rw [hRad_eq]
  exact ((Asymptotics.isLittleO_const_smul_right hc2_pos.ne').mpr (hO_rad.trans_isLittleO
    ((hmc_o.mul_isBigO (Asymptotics.isBigO_refl _ _)).congr_right fun _ ↦ rfl))).congr_right
    fun n ↦ by rw [smul_eq_mul, mul_assoc]

/-- **Corollary 3.3** (`main.tex` lines 649–651): as $n \to \infty$, the number of convex Carlitz
polyominoes of perimeter $2n$ is asymptotic to
$\frac{n + 1}{10} \left(\frac{3 + \sqrt{5}}{2}\right)^{n - 2}$. -/
theorem cor3_3_convex_carlitz_perim_isEquivalent :
    (fun n : ℕ ↦
        (Combinatorics.countingSeq (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1)
          (2 * n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((n : ℝ) + 1) / 10 * ((3 + √5) / 2) ^ ((n : ℤ) - 2)) := by
  obtain ⟨ha_pos, hb_pos, hb_lt, _, hab_mul, hc2_eq, hc2_pos⟩ := sec3Root_props
  let u_a : ℝ⟦X⟧ := 1 - PowerSeries.C sec3RootA * PowerSeries.X
  let u_b : ℝ⟦X⟧ := 1 - PowerSeries.C sec3RootB * PowerSeries.X
  let H_rat : ℝ⟦X⟧ := sec3Q2R * (u_b ^ 2 * sec3P2R ^ 2)⁻¹
  let Rad : ℝ⟦X⟧ := PowerSeries.X ^ 4 * sec3BR ^ 2 * (sec3P1R * sec3P2R * sec3SqrtR)⁻¹
  have hR_decomp : PowerSeries.X ^ 2 * sec3AR * (sec3P1R ^ 2 * sec3P2R ^ 2)⁻¹ =
      PowerSeries.C sec3C2 * (u_a ^ 2)⁻¹ + PowerSeries.C sec3C1 * u_a⁻¹ + H_rat := by
    have hD_ne : sec3P1R ^ 2 * sec3P2R ^ 2 ≠ 0 := fun h0 ↦ by
      have hc := congrArg PowerSeries.constantCoeff h0; simp [sec3P1R, sec3P2R] at hc
    refine mul_left_cancel₀ hD_ne ?_
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [sec3P1R, sec3P2R]), mul_one,
      cor3_3_real_rat_id, show sec3P1R ^ 2 * sec3P2R ^ 2 = u_a ^ 2 * (u_b ^ 2 * sec3P2R ^ 2) by
        rw [sec3P1R_fac]; ring, mul_add, mul_add,
      show u_a ^ 2 * (u_b ^ 2 * sec3P2R ^ 2) * (PowerSeries.C sec3C2 * (u_a ^ 2)⁻¹) =
        PowerSeries.C sec3C2 * (u_b ^ 2 * sec3P2R ^ 2) * (u_a ^ 2 * (u_a ^ 2)⁻¹) by ring,
      PowerSeries.mul_inv_cancel (u_a ^ 2) (by simp [u_a]), mul_one,
      show u_a ^ 2 * (u_b ^ 2 * sec3P2R ^ 2) * (PowerSeries.C sec3C1 * u_a⁻¹) =
        PowerSeries.C sec3C1 * u_a * (u_b ^ 2 * sec3P2R ^ 2) * (u_a * u_a⁻¹) by ring,
      PowerSeries.mul_inv_cancel u_a (by simp [u_a]), mul_one]
    dsimp only [H_rat]
    rw [show u_a ^ 2 * (u_b ^ 2 * sec3P2R ^ 2) * (sec3Q2R * (u_b ^ 2 * sec3P2R ^ 2)⁻¹) =
        u_a ^ 2 * sec3Q2R * (u_b ^ 2 * sec3P2R ^ 2 * (u_b ^ 2 * sec3P2R ^ 2)⁻¹) by ring,
      PowerSeries.mul_inv_cancel (u_b ^ 2 * sec3P2R ^ 2) (by simp [u_b, sec3P2R]), mul_one]; ring
  have hcount : ∀ n : ℕ,
      (Combinatorics.countingSeq (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1) (2 * n) : ℝ) =
      sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n +
        (sec3C1 * sec3RootA ^ n + PowerSeries.coeff n H_rat - PowerSeries.coeff n Rad) := by
    intro n
    have hexp := congrArg (PowerSeries.coeff (2 * n)) expand_two_diagEval_zero_zero_G_series
    rw [PowerSeries.coeff_expand, ite_eq_left_iff.mpr fun h ↦ absurd ⟨n, rfl⟩ h,
      Nat.mul_div_cancel_left n (by omega), Combinatorics.coeff_ogf,
      diagEval_zero_zero_G_series] at hexp
    have hcQ := congrArg (algebraMap ℚ ℝ) hexp
    simp only [map_natCast, ← PowerSeries.coeff_map] at hcQ
    rw [← hcQ, sec3_G_diag_00]
    simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, PowerSeries.map_X]
    rw [map_inv_of_constantCoeff_one (by simp),
      map_inv_of_constantCoeff_one
        (by rw [map_mul, map_mul, PowerSeries.constantCoeff_posSqrt]; simp)]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    change PowerSeries.coeff n (PowerSeries.X ^ 2 * sec3AR * (sec3P1R ^ 2 * sec3P2R ^ 2)⁻¹) -
      PowerSeries.coeff n Rad = _
    rw [hR_decomp, map_add, map_add,
      show PowerSeries.coeff n (PowerSeries.C sec3C2 * (u_a ^ 2)⁻¹) =
        sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n by
        rw [PowerSeries.coeff_C_mul, inv_one_sub_C_mul_X_pow, coeff_sec3BinSeries, Nat.cast_ofNat,
          Ring.multichoose_two, mul_assoc],
      show PowerSeries.coeff n (PowerSeries.C sec3C1 * u_a⁻¹) = sec3C1 * sec3RootA ^ n by
        rw [PowerSeries.coeff_C_mul, ← pow_one u_a, inv_one_sub_C_mul_X_pow, Nat.cast_one,
          coeff_sec3BinSeries, Ring.multichoose_one, one_mul]]
    ring
  have ho_t2 : (fun n : ℕ ↦ sec3C1 * sec3RootA ^ n) =o[atTop]
      (fun n : ℕ ↦ sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n) := by
    simpa [mul_assoc] using ((Asymptotics.isLittleO_const_left.mpr (Or.inr
      (Tendsto.comp tendsto_norm_atTop_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hc2_pos))))
      : (fun _ : ℕ ↦ sec3C1) =o[atTop] (fun n : ℕ ↦ sec3C2 * ((n : ℝ) + 1))).mul_isBigO
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ sec3RootA ^ n) atTop)
  have ho_H : (fun n : ℕ ↦ PowerSeries.coeff n H_rat) =o[atTop]
      (fun n : ℕ ↦ sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n) := by
    have hH0 := PowerSeries.isLittleO_coeff_rpow_mul_inv_pow hb_pos.ne'
      cor3_3_H_rat_onOpenDisc (by rw [Real.norm_of_nonneg hb_pos.le]; exact hb_lt) 1
    have hO1 : (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) * (sec3RootB ^ n)⁻¹) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) + 1) * sec3RootA ^ n) :=
      Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
        rw [Real.rpow_one, ← inv_pow, show sec3RootB⁻¹ = sec3RootA from
          inv_eq_of_mul_eq_one_right (mul_comm sec3RootA sec3RootB ▸ hab_mul), one_mul,
          Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ha_pos.le n)),
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha_pos.le n)⟩
    exact hH0.trans_isBigO ((hO1.const_mul_right hc2_pos.ne').congr_right fun _ ↦ by ring)
  have heq_main : (fun n : ℕ ↦
      (Combinatorics.countingSeq (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1)
        (2 * n) : ℝ)) ~[atTop] (fun n : ℕ ↦ sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n) :=
    IsEquivalent.congr_left
      (IsEquivalent.refl.add_isLittleO ((ho_t2.add ho_H).sub cor3_3_rad_isLittleO))
      (Eventually.of_forall fun n ↦ (hcount n).symm)
  refine heq_main.congr_right (Eventually.of_forall fun n ↦ ?_)
  change sec3C2 * ((n : ℝ) + 1) * sec3RootA ^ n = ((n : ℝ) + 1) / 10 * sec3RootA ^ ((n : ℤ) - 2)
  have hpow : sec3RootB ^ 2 * sec3RootA ^ n = sec3RootA ^ ((n : ℤ) - 2) := by
    rw [zpow_sub₀ ha_pos.ne', zpow_natCast, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast,
      show sec3RootB = sec3RootA⁻¹ from (inv_eq_of_mul_eq_one_right hab_mul).symm, inv_pow,
      div_eq_mul_inv, mul_comm (sec3RootA ^ n)]
  rw [hc2_eq]; linear_combination ((n : ℝ) + 1) / 10 * hpow

/-! ### 3. Corollary 3.4: Total Level Moment $B(\nu) + U(\nu)$ over $\mathcal{CP}$ -/

/-- Perimeter fibers of convex polyominoes $\mathcal{CP}$ are finite. -/
instance instIsLocallyFiniteSizePerimCP :
    Combinatorics.IsLocallyFiniteSize (fun ν : CP ↦ polyominoPerimeter ν.1) where
  finite_sizeFiber m :=
    (Combinatorics.IsLocallyFiniteSize.finite
      (w := fun ν : CP ↦ rowSemiPerim ν.1) (m / 2)).subset fun ν hν ↦ by
      rw [Combinatorics.mem_sizeFiber_iff] at hν ⊢
      have hp := polyominoPerimeter_eq_two_mul_rowSemiPerim ν; omega

private noncomputable def sec3Q4Num : ℝ⟦X⟧ :=
  -1 - 8 * PowerSeries.X - 112 * PowerSeries.X ^ 2 - 256 * PowerSeries.X ^ 4
private noncomputable def sec3Q4R : ℝ⟦X⟧ := PowerSeries.C (1 / 512 : ℝ) * sec3Q4Num
private noncomputable def sec3Sqrt4R : ℝ⟦X⟧ :=
  PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.posSqrt (1 - 4 * PowerSeries.X))

private lemma four_pow_isBigO_zpow :
    (fun n : ℕ ↦ (4 : ℝ) ^ n) =O[atTop] (fun n : ℕ ↦ (4 : ℝ) ^ ((n : ℤ) - 4)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨256, Eventually.of_forall fun n ↦ ?_⟩
  rw [show (4 : ℝ) ^ n = 256 * (4 : ℝ) ^ ((n : ℤ) - 4) by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num; ring,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)),
    Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]

private lemma cor3_4_real_rat_decomp :
    let u : ℝ⟦X⟧ := 1 - 4 * PowerSeries.X
    2 * PowerSeries.X ^ 3 * (16 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 3 +
        10 * PowerSeries.X ^ 2 - 5 * PowerSeries.X + 1) * (u ^ 3)⁻¹ =
      PowerSeries.C (1 / 128 : ℝ) * (u ^ 3)⁻¹ - PowerSeries.C (7 / 512 : ℝ) * (u ^ 2)⁻¹ +
        PowerSeries.C (1 / 128 : ℝ) * u⁻¹ + sec3Q4R := by
  intro u
  have hu_ne : u ^ 3 ≠ 0 := fun h0 ↦ by
    have hc := congrArg PowerSeries.constantCoeff h0; simp [u] at hc
  have hid : 512 * (2 * PowerSeries.X ^ 3 * (16 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 3 +
      10 * PowerSeries.X ^ 2 - 5 * PowerSeries.X + 1)) =
      4 - 7 * u + 4 * u ^ 2 + u ^ 3 * sec3Q4Num := by dsimp only [u, sec3Q4Num]; ring
  have hQ4_eq : (512 : ℝ⟦X⟧) * sec3Q4R = sec3Q4Num := by
    rw [sec3Q4R, ← mul_assoc, ← map_ofNat PowerSeries.C 512, ← map_mul]; norm_num
  have hCm : ∀ (a : ℝ) (b : ℕ), 512 * a = b → (512 : ℝ⟦X⟧) * PowerSeries.C a = (b : ℝ⟦X⟧) :=
    fun a b h ↦ by rw [← map_ofNat PowerSeries.C 512, ← map_mul, h, map_natCast]
  have hpoly : 2 * PowerSeries.X ^ 3 * (16 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 3 +
      10 * PowerSeries.X ^ 2 - 5 * PowerSeries.X + 1) =
      PowerSeries.C (1 / 128 : ℝ) - PowerSeries.C (7 / 512 : ℝ) * u +
      PowerSeries.C (1 / 128 : ℝ) * u ^ 2 + u ^ 3 * sec3Q4R := by
    refine mul_left_cancel₀ (C_ne_zero_of_ne (by norm_num : (512 : ℝ) ≠ 0)) ?_
    rw [map_ofNat, hid]
    linear_combination -(hCm (1 / 128) 4 (by norm_num)) + u * hCm (7 / 512) 7 (by norm_num) -
      u ^ 2 * hCm (1 / 128) 4 (by norm_num) - u ^ 3 * hQ4_eq
  have hinv3 := PowerSeries.mul_inv_cancel (u ^ 3) (by simp [u])
  have hinv2 := PowerSeries.mul_inv_cancel (u ^ 2) (by simp [u])
  have hinv1 := PowerSeries.mul_inv_cancel u (by simp [u])
  refine mul_left_cancel₀ hu_ne ?_; rw [mul_left_comm, hinv3, mul_one, hpoly]
  linear_combination -PowerSeries.C (1 / 128 : ℝ) * hinv3 +
    PowerSeries.C (7 / 512 : ℝ) * u * hinv2 - PowerSeries.C (1 / 128 : ℝ) * u ^ 2 * hinv1

private lemma cor3_4_rad_isLittleO :
    (fun n : ℕ ↦ PowerSeries.coeff n (4 * PowerSeries.X ^ 4 * (4 * PowerSeries.X ^ 2 - 1) *
      ((1 - 4 * PowerSeries.X) ^ 2 * sec3Sqrt4R)⁻¹)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) := by
  have hs0_c : PowerSeries.constantCoeff sec3Sqrt4R = 1 := by
    rw [sec3Sqrt4R, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_posSqrt, map_one]
  have hs0_sq : sec3Sqrt4R ^ 2 = 1 - 4 * PowerSeries.X := by
    rw [sec3Sqrt4R, ← map_pow, PowerSeries.posSqrt_sq (by simp), map_sub, map_one, map_mul,
      map_ofNat, PowerSeries.map_X]
  have hinv : ((1 - 4 * PowerSeries.X : ℝ⟦X⟧) ^ 2 * sec3Sqrt4R)⁻¹ = sec3BinSeries (5 / 2) 4 := by
    refine ps_inv_of_sq_eq_one (by simp [hs0_c]) (constantCoeff_sec3BinSeries _ _) ?_
    rw [one_pow, mul_pow, mul_pow, hs0_sq,
      show ((1 - 4 * PowerSeries.X : ℝ⟦X⟧) ^ 2) ^ 2 * (1 - 4 * PowerSeries.X) =
        (1 - PowerSeries.C (4 : ℝ) * PowerSeries.X) ^ 5 by simp [map_ofNat]; ring]
    simpa [Nat.cast_ofNat] using one_sub_C_mul_X_pow_mul_bin_sq 5 4
  have hRad_rw : 4 * PowerSeries.X ^ 4 * (4 * PowerSeries.X ^ 2 - 1) *
      ((1 - 4 * PowerSeries.X) ^ 2 * sec3Sqrt4R)⁻¹ =
      16 * (PowerSeries.X ^ 6 * sec3BinSeries (5 / 2) 4) -
      4 * (PowerSeries.X ^ 4 * sec3BinSeries (5 / 2) 4) := by rw [hinv]; ring
  have hcoeff6 : ∀ n : ℕ, 6 ≤ n →
      PowerSeries.coeff n (4 * PowerSeries.X ^ 4 * (4 * PowerSeries.X ^ 2 - 1) *
        ((1 - 4 * PowerSeries.X) ^ 2 * sec3Sqrt4R)⁻¹) =
        16 * (Ring.multichoose (5 / 2 : ℝ) (n - 6) * (4 : ℝ) ^ (n - 6)) -
        4 * (Ring.multichoose (5 / 2 : ℝ) (n - 4) * (4 : ℝ) ^ (n - 4)) := fun n hn ↦ by
    rw [hRad_rw, map_sub,
      show (16 : ℝ⟦X⟧) = PowerSeries.C 16 from (map_ofNat PowerSeries.C 16).symm,
      show (4 : ℝ⟦X⟧) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_X_pow_mul_sub hn,
      coeff_X_pow_mul_sub (by omega : 4 ≤ n), coeff_sec3BinSeries, coeff_sec3BinSeries]
  have hmc_o : (fun n : ℕ ↦ Ring.multichoose (5 / 2 : ℝ) n) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
    ((multichoose_isBigO_rpow (5 / 2 : ℝ) fun k hk ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]).congr_right fun _ ↦ by
      rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]).trans_isLittleO
      ((rpow_sub_half_isLittleO_pow 2).congr_left fun _ ↦ by
        rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num])
  have hsub_o : ∀ k : ℕ, (fun n : ℕ ↦ Ring.multichoose (5 / 2 : ℝ) (n - k)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := fun k ↦
    (hmc_o.comp_tendsto (tendsto_sub_atTop_nat k)).trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, by
      filter_upwards [eventually_ge_atTop k] with n hk
      simp only [Function.comp_apply, one_mul]
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n k) 2⟩)
  have hterm_o : ∀ (c : ℝ) (k : ℕ),
      (fun n : ℕ ↦ c * (Ring.multichoose (5 / 2 : ℝ) (n - k) * (4 : ℝ) ^ (n - k))) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) := fun c k ↦ by
    have hO : (fun n : ℕ ↦ c * (Ring.multichoose (5 / 2 : ℝ) (n - k) * (4 : ℝ) ^ (n - k)))
        =O[atTop]
        (fun n : ℕ ↦ Ring.multichoose (5 / 2 : ℝ) (n - k) * (4 : ℝ) ^ ((n : ℤ) - 4)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨|c| * (4 : ℝ) ^ ((4 : ℤ) - k), ?_⟩
      filter_upwards [eventually_ge_atTop k] with n hk
      have hpow : (4 : ℝ) ^ (n - k) = (4 : ℝ) ^ ((4 : ℤ) - k) * (4 : ℝ) ^ ((n : ℤ) - 4) := by
        rw [← zpow_natCast, Nat.cast_sub hk, ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
        congr 1; omega
      rw [hpow, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 4) ((4 : ℤ) - k))]
      exact le_of_eq (by ring)
    exact hO.trans_isLittleO ((hsub_o k).mul_isBigO (Asymptotics.isBigO_refl _ _))
  refine ((hterm_o 16 6).sub (hterm_o 4 4)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 6] with n hn; exact (hcoeff6 n hn).symm

/-- **Corollary 3.4** (`main.tex` lines 659–661): as $n \to \infty$, the total sum of
$B(\nu) + U(\nu)$ over all convex polyominoes $\nu \in \mathcal{CP}$ of perimeter $2n$ is
asymptotic to $n^2 4^{n - 4}$. -/
theorem cor3_4_total_level_moment_isEquivalent :
    (fun n : ℕ ↦
        ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
          (w := fun ν : CP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset,
          ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) := by
  let u : ℝ⟦X⟧ := 1 - 4 * PowerSeries.X
  let Rad : ℝ⟦X⟧ := 4 * PowerSeries.X ^ 4 * (4 * PowerSeries.X ^ 2 - 1) * (u ^ 2 * sec3Sqrt4R)⁻¹
  have h4X_eq : u = 1 - PowerSeries.C (4 : ℝ) * PowerSeries.X := by simp [u, map_ofNat]
  have hmom : ∀ n : ℕ,
      (∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
        (w := fun ν : CP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset,
        ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ)) =
      ((n : ℝ) + 2) * ((n : ℝ) + 1) * (4 : ℝ) ^ ((n : ℤ) - 4) +
        (-(7 / 512 : ℝ) * ((n : ℝ) + 1) * (4 : ℝ) ^ n +
          (1 / 128 : ℝ) * (4 : ℝ) ^ n + PowerSeries.coeff n sec3Q4R + PowerSeries.coeff n Rad) := by
    intro n
    have hfin : (Combinatorics.IsLocallyFiniteSize.finite
        (w := fun ν : CP ↦ polyominoPerimeter ν.1) (2 * n)).toFinset =
        (Combinatorics.IsLocallyFiniteSize.finite
          (w := fun ν : CP ↦ rowSemiPerim ν.1) n).toFinset := by
      ext ν; simp only [Set.Finite.mem_toFinset, Combinatorics.mem_sizeFiber_iff]
      rw [polyominoPerimeter_eq_two_mul_rowSemiPerim ν]; omega
    rw [hfin]
    have hq := congrArg (algebraMap ℚ ℝ) (coeff_snd_diagEvalDual_G_series n)
    rw [map_sum, Finset.sum_congr rfl fun ν _ ↦ (by simp :
      algebraMap ℚ ℝ ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℚ) =
        ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℝ))] at hq
    rw [← hq, show algebraMap ℚ ℝ (TrivSqZeroExt.snd
        (PowerSeries.coeff n (diagEvalDual G_series))) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.mk fun k ↦
        TrivSqZeroExt.snd (PowerSeries.coeff k (diagEvalDual G_series)))) by simp,
      sec3_dual_level_moment_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    rw [map_inv_of_constantCoeff_one (by simp),
      map_inv_of_constantCoeff_one (by rw [map_mul, PowerSeries.constantCoeff_posSqrt]; simp)]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X]
    rw [show (2 : ℝ⟦X⟧) * PowerSeries.X ^ 3 * (16 * PowerSeries.X ^ 4 - 12 * PowerSeries.X ^ 3 +
        10 * PowerSeries.X ^ 2 - 5 * PowerSeries.X + 1) * ((1 - 4 * PowerSeries.X) ^ 3)⁻¹ =
        PowerSeries.C (1 / 128 : ℝ) * (u ^ 3)⁻¹ - PowerSeries.C (7 / 512 : ℝ) * (u ^ 2)⁻¹ +
          PowerSeries.C (1 / 128 : ℝ) * u⁻¹ + sec3Q4R from cor3_4_real_rat_decomp]
    change PowerSeries.coeff n (PowerSeries.C (1 / 128 : ℝ) * (u ^ 3)⁻¹ -
        PowerSeries.C (7 / 512 : ℝ) * (u ^ 2)⁻¹ + PowerSeries.C (1 / 128 : ℝ) * u⁻¹ +
        sec3Q4R) + PowerSeries.coeff n Rad = _
    simp only [map_add, map_sub,
      show PowerSeries.coeff n (PowerSeries.C (1 / 128 : ℝ) * (u ^ 3)⁻¹) =
        ((n : ℝ) + 2) * ((n : ℝ) + 1) * (4 : ℝ) ^ ((n : ℤ) - 4) by
        rw [PowerSeries.coeff_C_mul, h4X_eq, inv_one_sub_C_mul_X_pow, coeff_sec3BinSeries,
          Nat.cast_ofNat, multichoose_three_eq,
          show (4 : ℝ) ^ ((n : ℤ) - 4) = (4 : ℝ) ^ n / 256 by
            rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num]; ring,
      show PowerSeries.coeff n (PowerSeries.C (7 / 512 : ℝ) * (u ^ 2)⁻¹) =
        (7 / 512 : ℝ) * ((n : ℝ) + 1) * (4 : ℝ) ^ n by
        rw [PowerSeries.coeff_C_mul, h4X_eq, inv_one_sub_C_mul_X_pow, Nat.cast_ofNat,
          coeff_sec3BinSeries, Ring.multichoose_two]; ring,
      show PowerSeries.coeff n (PowerSeries.C (1 / 128 : ℝ) * u⁻¹) =
        (1 / 128 : ℝ) * (4 : ℝ) ^ n by
        rw [PowerSeries.coeff_C_mul, h4X_eq, ← pow_one (1 - PowerSeries.C (4 : ℝ) * PowerSeries.X),
          inv_one_sub_C_mul_X_pow, Nat.cast_one, coeff_sec3BinSeries, Ring.multichoose_one,
          one_mul]]
    ring
  have hn1 : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · refine (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]; rw [sq, div_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact absurd h0 (pow_ne_zero 2 (Nat.cast_pos.mpr hn).ne')
  have hn0 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr (Tendsto.comp tendsto_norm_atTop_atTop
      ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)))
  have hmain_eq : (fun n : ℕ ↦ ((n : ℝ) + 2) * ((n : ℝ) + 1) * (4 : ℝ) ^ ((n : ℤ) - 4)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) :=
    ((IsEquivalent.refl.add_isLittleO
      ((hn1.const_mul_left 3).add (hn0.const_mul_left 2))).congr_left
        (Eventually.of_forall fun n ↦ by dsimp only [Pi.add_apply]; ring)).mul IsEquivalent.refl
  have ho_sub2 : (fun n : ℕ ↦ -(7 / 512 : ℝ) * ((n : ℝ) + 1) * (4 : ℝ) ^ n) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) :=
    (((hn1.add hn0).const_mul_left (-(7 / 512 : ℝ))).mul_isBigO four_pow_isBigO_zpow).congr_left
      fun n ↦ by ring
  have ho_sub1 : (fun n : ℕ ↦ (1 / 128 : ℝ) * (4 : ℝ) ^ n) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) :=
    ((hn0.const_mul_left (1 / 128 : ℝ)).mul_isBigO four_pow_isBigO_zpow).congr_left
      fun n ↦ by ring
  have ho_Q4 : (fun n : ℕ ↦ PowerSeries.coeff n sec3Q4R) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (4 : ℝ) ^ ((n : ℤ) - 4)) := by
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 5] with n hn
    rw [sec3Q4R, sec3Q4Num, PowerSeries.coeff_C_mul, ← map_ofNat PowerSeries.C 8,
      ← map_ofNat PowerSeries.C 112, ← map_ofNat PowerSeries.C 256]
    simp only [map_sub, map_neg, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 4 by omega]
  exact (hmain_eq.add_isLittleO
    (((ho_sub2.add ho_sub1).add ho_Q4).add cor3_4_rad_isLittleO)).congr_left
    (Eventually.of_forall fun n ↦ (hmom n).symm)

end Papers.arxiv_2102_00445
