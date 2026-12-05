module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.Bounds
public import Papers.arxiv_2107_00787.AlphaBetaRelations
public import Papers.arxiv_2107_00787.CuspVanishing
public import Papers.arxiv_2107_00787.DivisorBounds
public import Papers.arxiv_2107_00787.ModularIdentities

/-!
# Asymptotic Relations Between `N*`, `N`, and `\widetilde{N}` (Theorem 1.2)

This file establishes Theorem 1.2 (`mainth`, parts (i), (ii), and (iii)) of Akbary–Aygin
(`arXiv:2107.00787`) for all `1 < a`, `b : ℕ` with `4 ≤ a + b` and `Even (a + b)`:

* When `a + b = 4`, the pairs with `1 < a` are `(4, 0)`, `(3, 1)`, and `(2, 2)`. In all three
  cases the cusp parts vanish identically (`CuspVanishing`), so the ratios are constant sequences
  equal to their respective limits (including `(2, 2)`, avoiding the `lem4_1` discrepancy).
* When `6 ≤ a + b`, the Hecke cusp-form coefficient bound (`CuspFormClass.qExpansion_isBigO`)
  yields `γ_m, γ'_m = O(m^((a + b) / 4))`, and `DivisorBounds.tendsto_rpow_div_alpha_zero_of_six_le`
  forces the cusp-to-Eisenstein ratios to vanish as `n → ∞`.
-/

public section

open Complex Real Filter Topology Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators ModularForm UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Non-Vacuity and Positivity Helpers for Theorem 1.2 -/

/-- When `8 ∣ a + 3 * b` and `3 ≤ ν`, infinitely many `n : ℕ` satisfy
`2^ν ‖ (8 * n + a + 3 * b)`, so the subsequence filter in Theorem 1.2(ii) is `NeBot`. -/
theorem neBot_atTop_inf_factorization_two {a b ν : ℕ} (h8 : 8 ∣ a + 3 * b) (hν : 3 ≤ ν) :
    (atTop ⊓ 𝓟 { n : ℕ | (8 * n + a + 3 * b).factorization 2 = ν }).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  rw [Filter.mem_atTop_sets] at hU
  obtain ⟨N₀, hN₀⟩ := hU
  obtain ⟨q, hq⟩ := h8
  let m : ℕ := 2 * (N₀ + q) + 1
  have hm_odd : ¬ 2 ∣ m := by omega
  have hpow_ge : 1 ≤ 2 ^ (ν - 3) := Nat.one_le_two_pow
  have hmul_ge : q ≤ 2 ^ (ν - 3) * m := by
    have : m ≤ 2 ^ (ν - 3) * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  let n : ℕ := 2 ^ (ν - 3) * m - q
  have hn_ge : N₀ ≤ n := by
    have : m ≤ 2 ^ (ν - 3) * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hval : 8 * n + a + 3 * b = 2 ^ ν * m := by
    have hsplit : 8 * 2 ^ (ν - 3) = 2 ^ ν := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (ν - 3) = ν by omega]
    calc
      8 * n + a + 3 * b = 8 * (2 ^ (ν - 3) * m - q) + 8 * q := by omega
      _ = 8 * (2 ^ (ν - 3) * m) := by omega
      _ = (8 * 2 ^ (ν - 3)) * m := by ring
      _ = 2 ^ ν * m := by rw [hsplit]
  have hfac : (8 * n + a + 3 * b).factorization 2 = ν := by
    rw [hval, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm_odd, add_zero]
  exact ⟨n, hN₀ n hn_ge, hfac⟩

private lemma delta_pos {a b ν : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (hν : 3 ≤ ν) :
    0 < delta a b ν := by
  rw [delta_def]
  set e : ℕ := (a + b - 2) / 2
  have he_ge : 1 ≤ e := by omega
  have he_real : ((a + b : ℝ) - 2) / 2 = (e : ℝ) := by
    obtain ⟨t, ht⟩ := hab
    have h2 : 2 * e = a + b - 2 := by omega
    have h2R : 2 * (e : ℝ) = (a + b : ℝ) - 2 := by
      have hcast : ((2 * e : ℕ) : ℝ) = ((a + b - 2 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 2 ≤ a + b)] at hcast
      push_cast at hcast
      linarith
    linarith
  have hterm : ∀ j : ℕ, (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) =
      ((-1 : ℝ) ^ b * (2 : ℝ) ^ e) ^ j := fun j ↦ by
    rw [he_real, mul_pow, ← pow_mul, ← Nat.cast_mul, Real.rpow_natCast, mul_comm j e, pow_mul,
      pow_mul]
  set q : ℝ := (2 : ℝ) ^ e
  have hq2 : (2 : ℝ) ≤ q := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ e := pow_le_pow_right₀ (by norm_num) he_ge
  have hq2_sq : 4 ≤ q ^ 2 := by nlinarith
  have hq4_ge : 4 * q ≤ q ^ 4 := by
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    nlinarith
  have hIcc : Finset.Icc (ν - 1) ν = {ν - 1, ν} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  set m : ℕ := ν - 1 with hm_def
  have hν_eq : ν = m + 1 := by omega
  have hnum_eq : ∑ j ∈ Finset.Icc (ν - 1) ν,
        (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) =
      ((-1 : ℝ) ^ b * q) ^ m * (1 + (-1 : ℝ) ^ b * q) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, hIcc,
      Finset.sum_pair (by omega : ν - 1 ≠ ν), ← hm_def, hν_eq, pow_succ]
    ring
  have hden_eq : -2 + ∑ j ∈ Finset.range (ν + 1),
        (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) =
      -2 + ∑ j ∈ Finset.range (ν + 1), ((-1 : ℝ) ^ b * q) ^ j := by
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  rw [hnum_eq, hden_eq]
  rcases Nat.even_or_odd b with hb | hb
  · have hneg1 : (-1 : ℝ) ^ b = 1 := hb.neg_one_pow
    rw [hneg1, one_mul]
    have hnum_pos : 0 < q ^ m * (1 + q) := by positivity
    have hgeom := geom_sum_mul q (ν + 1)
    have hden_pos : 0 < -2 + ∑ j ∈ Finset.range (ν + 1), q ^ j := by
      have hmul : (-2 + ∑ j ∈ Finset.range (ν + 1), q ^ j) * (q - 1) =
          q ^ (ν + 1) - 2 * q + 1 := by linarith
      have h4 : 4 ≤ ν + 1 := by omega
      have hpow : q ^ 4 ≤ q ^ (ν + 1) := pow_le_pow_right₀ (by linarith) h4
      have hprod_pos : 0 < (-2 + ∑ j ∈ Finset.range (ν + 1), q ^ j) * (q - 1) := by linarith
      exact pos_of_mul_pos_left hprod_pos (by linarith)
    exact div_pos hnum_pos hden_pos
  · have hneg1 : (-1 : ℝ) ^ b = -1 := hb.neg_one_pow
    rw [hneg1, neg_one_mul]
    have hgeom := geom_sum_mul (-q) (ν + 1)
    have hsum_eq : (-2 + ∑ j ∈ Finset.range (ν + 1), (-q) ^ j) * (q + 1) =
        (-1 : ℝ) ^ ν * q ^ (ν + 1) - 2 * q - 1 := by
      have hpow_neg : (-q) ^ (ν + 1) = -((-1 : ℝ) ^ ν * q ^ (ν + 1)) := by
        rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring
      nlinarith
    have h4 : 4 ≤ ν + 1 := by omega
    have hpow : q ^ 4 ≤ q ^ (ν + 1) := pow_le_pow_right₀ (by linarith) h4
    rcases Nat.even_or_odd ν with hνe | hνo
    · have hν1 : Odd m := by obtain ⟨k, hk⟩ := hνe; exact ⟨k - 1, by omega⟩
      have hnum_pos : 0 < (-q) ^ m * (1 + -q) := by
        rw [neg_eq_neg_one_mul, mul_pow, hν1.neg_one_pow]
        have : 0 < q ^ m := by positivity
        nlinarith
      have hden_pos : 0 < -2 + ∑ j ∈ Finset.range (ν + 1), (-q) ^ j := by
        rw [hνe.neg_one_pow, one_mul] at hsum_eq
        have hprod_pos : 0 < (-2 + ∑ j ∈ Finset.range (ν + 1), (-q) ^ j) * (q + 1) := by linarith
        exact pos_of_mul_pos_left hprod_pos (by linarith)
      exact div_pos hnum_pos hden_pos
    · have hν1 : Even m := by obtain ⟨k, hk⟩ := hνo; exact ⟨k, by omega⟩
      have hnum_neg : (-q) ^ m * (1 + -q) < 0 := by
        rw [neg_eq_neg_one_mul, mul_pow, hν1.neg_one_pow, one_mul]
        have : 0 < q ^ m := by positivity
        nlinarith
      have hden_neg : -2 + ∑ j ∈ Finset.range (ν + 1), (-q) ^ j < 0 := by
        rw [hνo.neg_one_pow, neg_one_mul] at hsum_eq
        have hprod_neg : (-2 + ∑ j ∈ Finset.range (ν + 1), (-q) ^ j) * (q + 1) < 0 := by linarith
        nlinarith
      exact div_pos_of_neg_of_neg hnum_neg hden_neg

private lemma limitRatioN_pos {a b : ℕ} (hab4 : 4 ≤ a + b) : 0 < limitRatioN a b := by
  rw [limitRatioN_def]
  exact div_pos two_pos (limitRatioN_denom_pos hab4)

private lemma limitRatioNTilde_pos {a b : ℕ} (hab4 : 4 ≤ a + b) : 0 < limitRatioNTilde a b := by
  rw [limitRatioNTilde_def]
  exact div_pos two_pos (limitRatioNTilde_denom_pos hab4)

private lemma limitRatioNMod8_pos {a b ν : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (hν : 3 ≤ ν) : 0 < limitRatioNMod8 a b ν := by
  rw [limitRatioNMod8_def]
  exact div_pos (mul_pos two_pos (delta_pos hab4 hab hν)) (limitRatioNMod8_denom_pos hab4)

/-! ### Cusp-to-Eisenstein Decay for `6 ≤ a + b` -/

private lemma cusp_coeff_div_alpha_tendsto_zero {N a b A B : ℕ} [NeZero N]
    (ha : 1 < a) (hab6 : 6 ≤ a + b) (hab : Even (a + b)) (hA : 0 < A)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) ((a + b : ℤ) / 2))
    (hf : f ∈ ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) ((a + b : ℤ) / 2)) :
    Tendsto (fun n : ℕ ↦
      ‖(qExpansion 1 f).coeff (A * n + B)‖ / (alpha a b (8 * n + a + 3 * b) : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨g, rfl⟩ := hf
  have hbig := CuspFormClass.qExpansion_isBigO g
  have hw : ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma1 N
  rw [hw] at hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨M₀, hM₀⟩ := hC
  have hexp : (((((a + b : ℤ) / 2 : ℤ) : ℝ)) / 2) = (a + b : ℝ) / 4 := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
    have htZ : (a + b : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
    have htR : (a + b : ℝ) = 2 * (t : ℝ) := by exact_mod_cast ht
    rw [htZ, Int.mul_ediv_cancel_left _ (by decide), htR]
    push_cast; ring
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  set K : ℝ := max C 0 * ((A + B : ℕ) : ℝ) ^ ((a + b : ℝ) / 4)
  have hdec := tendsto_rpow_div_alpha_zero_of_six_le ha hab6 hab
  have hdec_abs : Tendsto
      (fun n : ℕ ↦ K * ((n : ℝ) ^ ((a + b : ℝ) / 4) / |(alpha a b (8 * n + a + 3 * b) : ℝ)|))
      atTop (𝓝 0) := by
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hdec
    have hmul := hnorm.const_mul K
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    dsimp only
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hp_pos : 0 < (n : ℝ) ^ ((a + b : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdec_abs
  refine eventually_atTop.mpr ⟨max M₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right M₀ 1) hn
  have hm_ge : M₀ ≤ A * n + B := by
    have hM : M₀ ≤ n := le_trans (le_max_left M₀ 1) hn
    have hAn : n ≤ A * n := Nat.le_mul_of_pos_left n hA
    omega
  have hbound := hM₀ (A * n + B) hm_ge
  rw [hexp, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hbound
  have hlin : ((A * n + B : ℕ) : ℝ) ≤ ((A + B : ℕ) : ℝ) * (n : ℝ) := by
    have hnat : A * n + B ≤ (A + B) * n := by nlinarith
    exact_mod_cast hnat
  have hrpow_le : ((A * n + B : ℕ) : ℝ) ^ ((a + b : ℝ) / 4) ≤
      ((A + B : ℕ) : ℝ) ^ ((a + b : ℝ) / 4) * (n : ℝ) ^ ((a + b : ℝ) / 4) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hlin (by positivity)
  have hnorm_le : ‖(qExpansion 1 (g : ModularForm ((Gamma1 N).map (mapGL ℝ))
        ((a + b : ℤ) / 2))).coeff (A * n + B)‖ ≤ K * (n : ℝ) ^ ((a + b : ℝ) / 4) := by
    calc
      ‖(qExpansion 1 (g : ModularForm ((Gamma1 N).map (mapGL ℝ))
          ((a + b : ℤ) / 2))).coeff (A * n + B)‖
          = ‖(qExpansion 1 g).coeff (A * n + B)‖ := rfl
      _ ≤ C * ((A * n + B : ℕ) : ℝ) ^ ((a + b : ℝ) / 4) := hbound
      _ ≤ max C 0 * ((A * n + B : ℕ) : ℝ) ^ ((a + b : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max C 0 * (((A + B : ℕ) : ℝ) ^ ((a + b : ℝ) / 4) * (n : ℝ) ^ ((a + b : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hrpow_le hC0
      _ = K * (n : ℝ) ^ ((a + b : ℝ) / 4) := by ring
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _)]
  have hα_pos := abs_alpha_eight_mul_add_pos ha (by omega : 4 ≤ a + b) hab n
  calc
    ‖(qExpansion 1 (g : ModularForm ((Gamma1 N).map (mapGL ℝ))
        ((a + b : ℤ) / 2))).coeff (A * n + B)‖ / |(alpha a b (8 * n + a + 3 * b) : ℝ)|
        ≤ (K * (n : ℝ) ^ ((a + b : ℝ) / 4)) / |(alpha a b (8 * n + a + 3 * b) : ℝ)| :=
          div_le_div_of_nonneg_right hnorm_le hα_pos.le
    _ = K * ((n : ℝ) ^ ((a + b : ℝ) / 4) / |(alpha a b (8 * n + a + 3 * b) : ℝ)|) := by ring

private lemma psi8_err_div_alpha_tendsto_zero {a b : ℕ} (ha : 1 < a) (hab6 : 6 ≤ a + b)
    (hab : Even (a + b)) :
    Tendsto (fun n : ℕ ↦
      ((NStar a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) -
        (alpha a b (8 * n + a + 3 * b) : ℝ)) / (alpha a b (8 * n + a + 3 * b) : ℝ))
      atTop (𝓝 0) := by
  have hab4 : 4 ≤ a + b := by omega
  have hcusp := psi8ModForm_sub_psi8Eis_mem_cuspFormSubmodule a b hab4 hab
  have hdec := cusp_coeff_div_alpha_tendsto_zero (A := 8) (B := a + 3 * b) ha hab6 hab
    (by decide) _ hcusp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hdec
  refine hnorm.congr fun n ↦ ?_
  have hcoeff : ((qExpansion 1 ⇑(psi8ModForm a b hab - psi8Eis a b hab4 hab)).coeff
        (8 * n + a + 3 * b)) =
      (((NStar a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) -
        (alpha a b (8 * n + a + 3 * b) : ℝ) : ℝ) : ℂ) := by
    have h2 : (2 : ℂ) ^ (a + b) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map 48), map_sub,
      TauCeti.ModularForm.qExpansionLinearMap_apply,
      TauCeti.ModularForm.qExpansionLinearMap_apply, map_sub]
    apply mul_left_cancel₀ h2
    rw [mul_sub, qExpansion_psi8ModForm_coeff, qExpansion_psi8Eis_coeff]
    push_cast
    field_simp
  have hceq : ‖(qExpansion 1 ⇑(psi8ModForm a b hab - psi8Eis a b hab4 hab)).coeff
        (8 * n + (a + 3 * b))‖ =
      |(NStar a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) -
        (alpha a b (8 * n + a + 3 * b) : ℝ)| := by
    rw [show 8 * n + (a + 3 * b) = 8 * n + a + 3 * b by omega, hcoeff, Complex.norm_real,
      Real.norm_eq_abs]
  rw [Real.norm_eq_abs, abs_div, hceq, Real.norm_eq_abs, abs_div, abs_abs]

private lemma phi_err_div_alpha_tendsto_zero {a b A B : ℕ} (ha : 1 < a) (hab6 : 6 ≤ a + b)
    (hab : Even (a + b)) (hA : 0 < A) :
    Tendsto (fun n : ℕ ↦
      ((N a b (A * n + B) : ℝ) - (beta a b (A * n + B) : ℝ)) /
        ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)))
      atTop (𝓝 0) := by
  have hab4 : 4 ≤ a + b := by omega
  have hcusp := phiModForm_sub_phiEis_mem_cuspFormSubmodule a b hab4 hab
  have hdec := cusp_coeff_div_alpha_tendsto_zero (A := A) (B := B) ha hab6 hab hA _ hcusp
  have hscaled := hdec.const_mul (((2 : ℝ) ^ (a + b))⁻¹)
  rw [mul_zero] at hscaled
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hscaled
  refine hnorm.congr fun n ↦ ?_
  have hcoeff : ((qExpansion 1 ⇑(phiModForm a b hab - phiEis a b hab4 hab)).coeff (A * n + B)) =
      (((N a b (A * n + B) : ℝ) - (beta a b (A * n + B) : ℝ) : ℝ) : ℂ) := by
    rw [← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map 12), map_sub,
      TauCeti.ModularForm.qExpansionLinearMap_apply,
      TauCeti.ModularForm.qExpansionLinearMap_apply, map_sub,
      qExpansion_phiModForm_coeff, qExpansion_phiEis_coeff]
    push_cast; rfl
  have hceq : ‖(qExpansion 1 ⇑(phiModForm a b hab - phiEis a b hab4 hab)).coeff (A * n + B)‖ =
      |(N a b (A * n + B) : ℝ) - (beta a b (A * n + B) : ℝ)| := by
    rw [hcoeff, Complex.norm_real, Real.norm_eq_abs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (a + b) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos h2pos, abs_div, hceq, abs_abs,
    Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h2pos]
  ring

private lemma ratio_of_err_div {p q α β c L : ℝ} (hc : c ≠ 0) (hα : α ≠ 0) (hL : L ≠ 0)
    (hrel : c * α = L * β) :
    (1 + (p / c - α) / α) / (L⁻¹ + (q - β) / (c * α)) = p / q := by
  have hβ : β = L⁻¹ * (c * α) := by rw [hrel]; field_simp
  have hnum : 1 + (p / c - α) / α = p / (c * α) := by field_simp; ring
  have hden : L⁻¹ + (q - β) / (c * α) = q / (c * α) := by rw [hβ]; field_simp; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero hc hα)]

private lemma weight_two_cusp_vanishing {a b : ℕ} (ha : 1 < a) (hab4 : a + b = 4) :
    psi8ModForm a b (by rw [hab4]; decide) = psi8Eis a b (by omega) (by rw [hab4]; decide) ∧
    phiModForm a b (by rw [hab4]; decide) = phiEis a b (by omega) (by rw [hab4]; decide) := by
  have hcases : (a = 4 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨psi8ModForm_eq_psi8Eis_4_0, phiModForm_eq_phiEis_4_0⟩
  · exact ⟨psi8ModForm_eq_psi8Eis_3_1, phiModForm_eq_phiEis_3_1⟩
  · exact ⟨psi8ModForm_eq_psi8Eis_2_2, phiModForm_eq_phiEis_2_2⟩

/-! ### Theorem 1.2 (`mainth`) -/

/-- **Theorem 1.2(i)** (`mainth`): for `1 < a`, `b : ℕ` with `4 ≤ a + b` even and
`¬ 8 ∣ a + 3 * b`,
`lim_{n → ∞} N*(a, b; 8n + a + 3b) / N(a, b; 8n + a + 3b) = limitRatioN a b`. -/
theorem theorem_mainth_i {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : ¬ 8 ∣ a + 3 * b) :
    Tendsto (fun n : ℕ ↦
      (NStar a b (8 * n + a + 3 * b) : ℝ) / (N a b (8 * n + a + 3 * b) : ℝ))
      atTop (𝓝 (limitRatioN a b)) := by
  have hL_pos : 0 < limitRatioN a b := limitRatioN_pos hab4
  by_cases h4eq : a + b = 4
  · obtain ⟨hpsi, hphi⟩ := weight_two_cusp_vanishing ha h4eq
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have h1 : (NStar a b (8 * n + a + 3 * b) : ℝ) =
        (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast NStar_eq_two_pow_mul_alpha_of_eq hpsi (8 * n + a + 3 * b)
    have h2 : (N a b (8 * n + a + 3 * b) : ℝ) = (beta a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast N_eq_beta_of_eq hphi (8 * n + a + 3 * b)
    have h3 := alpha_eq_limitRatioN_mul_beta hab4 hab h8 n
    have hα_ne : (alpha a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    have hβ_ne : (beta a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      intro hb0; rw [hb0, mul_zero, zero_div] at h3; exact hα_ne h3
    rw [h1, h2, h3]
    field_simp
  · have hab6 : 6 ≤ a + b := by obtain ⟨k, hk⟩ := hab; omega
    have he1 := psi8_err_div_alpha_tendsto_zero ha hab6 hab
    have he2 := phi_err_div_alpha_tendsto_zero (A := 8) (B := a + 3 * b) ha hab6 hab (by decide)
    have hnum : Tendsto (fun n : ℕ ↦ 1 +
        ((NStar a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) -
          (alpha a b (8 * n + a + 3 * b) : ℝ)) / (alpha a b (8 * n + a + 3 * b) : ℝ))
        atTop (𝓝 1) := by simpa using he1.const_add 1
    have hden : Tendsto (fun n : ℕ ↦ (limitRatioN a b)⁻¹ +
        ((N a b (8 * n + (a + 3 * b)) : ℝ) - (beta a b (8 * n + (a + 3 * b)) : ℝ)) /
          ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)))
        atTop (𝓝 (limitRatioN a b)⁻¹) := by simpa using he2.const_add (limitRatioN a b)⁻¹
    have hdiv := hnum.div hden (inv_ne_zero hL_pos.ne')
    rw [one_div, inv_inv] at hdiv
    refine hdiv.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    have h3 := alpha_eq_limitRatioN_mul_beta hab4 hab h8 n
    have hα_ne : (alpha a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    rw [show 8 * n + (a + 3 * b) = 8 * n + a + 3 * b by omega]
    exact ratio_of_err_div h2pos hα_ne hL_pos.ne' (by rw [h3]; field_simp)

/-- **Theorem 1.2(ii)** (`mainth`): for `1 < a`, `b : ℕ` with `4 ≤ a + b` even, `8 ∣ a + 3 * b`,
and fixed `3 ≤ ν`, along the subsequence `2^ν ‖ 8n + a + 3b`,
`lim N*(a, b; 8n + a + 3b) / N(a, b; 8n + a + 3b) = limitRatioNMod8 a b ν`. -/
theorem theorem_mainth_ii {a b ν : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : 8 ∣ a + 3 * b) (hν : 3 ≤ ν) :
    Tendsto (fun n : ℕ ↦
      (NStar a b (8 * n + a + 3 * b) : ℝ) / (N a b (8 * n + a + 3 * b) : ℝ))
      (atTop ⊓ 𝓟 { n : ℕ | (8 * n + a + 3 * b).factorization 2 = ν })
      (𝓝 (limitRatioNMod8 a b ν)) := by
  have hL_pos : 0 < limitRatioNMod8 a b ν := limitRatioNMod8_pos hab4 hab hν
  set F := atTop ⊓ 𝓟 { n : ℕ | (8 * n + a + 3 * b).factorization 2 = ν }
  have hev_ν : ∀ᶠ n in F, (8 * n + a + 3 * b).factorization 2 = ν :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  by_cases h4eq : a + b = 4
  · obtain ⟨hpsi, hphi⟩ := weight_two_cusp_vanishing ha h4eq
    refine tendsto_const_nhds.congr' (hev_ν.mono fun n hn ↦ ?_)
    dsimp only
    have h1 : (NStar a b (8 * n + a + 3 * b) : ℝ) =
        (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast NStar_eq_two_pow_mul_alpha_of_eq hpsi (8 * n + a + 3 * b)
    have h2 : (N a b (8 * n + a + 3 * b) : ℝ) = (beta a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast N_eq_beta_of_eq hphi (8 * n + a + 3 * b)
    have h3 := alpha_eq_limitRatioNMod8_mul_beta hab4 hab h8 n
    rw [hn] at h3
    have hα_ne : (alpha a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    have hβ_ne : (beta a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      intro hb0; rw [hb0, mul_zero, zero_div] at h3; exact hα_ne h3
    rw [h1, h2, h3]
    field_simp
  · have hab6 : 6 ≤ a + b := by obtain ⟨k, hk⟩ := hab; omega
    have hFle : F ≤ atTop := inf_le_left
    have he1 := (psi8_err_div_alpha_tendsto_zero ha hab6 hab).mono_left hFle
    have he2 := (phi_err_div_alpha_tendsto_zero (A := 8) (B := a + 3 * b) ha hab6 hab
      (by decide)).mono_left hFle
    have hnum : Tendsto (fun n : ℕ ↦ 1 +
        ((NStar a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) -
          (alpha a b (8 * n + a + 3 * b) : ℝ)) / (alpha a b (8 * n + a + 3 * b) : ℝ))
        F (𝓝 1) := by simpa using he1.const_add 1
    have hden : Tendsto (fun n : ℕ ↦ (limitRatioNMod8 a b ν)⁻¹ +
        ((N a b (8 * n + (a + 3 * b)) : ℝ) - (beta a b (8 * n + (a + 3 * b)) : ℝ)) /
          ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)))
        F (𝓝 (limitRatioNMod8 a b ν)⁻¹) := by
      simpa using he2.const_add (limitRatioNMod8 a b ν)⁻¹
    have hdiv := hnum.div hden (inv_ne_zero hL_pos.ne')
    rw [one_div, inv_inv] at hdiv
    refine hdiv.congr' (hev_ν.mono fun n hn ↦ ?_)
    dsimp only [Pi.div_apply]
    have h3 := alpha_eq_limitRatioNMod8_mul_beta hab4 hab h8 n
    rw [hn] at h3
    have hα_ne : (alpha a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    rw [show 8 * n + (a + 3 * b) = 8 * n + a + 3 * b by omega]
    exact ratio_of_err_div h2pos hα_ne hL_pos.ne' (by rw [h3]; field_simp)

/-- **Theorem 1.2(iii)** (`mainth`): for `1 < a`, `b : ℕ` with `4 ≤ a + b` even and
`4 ∣ a + 3 * b`,
`lim_{n → ∞} N*(a, b; 8n + a + 3b) / \widetilde{N}(a, b; 8n + a + 3b) = limitRatioNTilde a b`. -/
theorem theorem_mainth_iii {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : 4 ∣ a + 3 * b) :
    Tendsto (fun n : ℕ ↦
      (NStar a b (8 * n + a + 3 * b) : ℝ) / (NTilde a b (8 * n + a + 3 * b) : ℝ))
      atTop (𝓝 (limitRatioNTilde a b)) := by
  have hL_pos : 0 < limitRatioNTilde a b := limitRatioNTilde_pos hab4
  have hntR : ∀ n : ℕ, (NTilde a b (8 * n + a + 3 * b) : ℝ) =
      (N a b (8 * n + a + 3 * b) : ℝ) - (N a b (2 * n + (a + 3 * b) / 4) : ℝ) := fun n ↦ by
    have hdiv : 4 ∣ 8 * n + a + 3 * b := by
      obtain ⟨q, hq⟩ := h4; exact ⟨2 * n + q, by omega⟩
    have hq : (8 * n + a + 3 * b) / 4 = 2 * n + (a + 3 * b) / 4 := by omega
    have hle : N a b (2 * n + (a + 3 * b) / 4) ≤ N a b (8 * n + a + 3 * b) := by
      simpa only [hq] using N_div_four_le a b hdiv
    rw [NTilde_eight_mul_add a b n h4, Nat.cast_sub hle]
  by_cases h4eq : a + b = 4
  · obtain ⟨hpsi, hphi⟩ := weight_two_cusp_vanishing ha h4eq
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have h1 : (NStar a b (8 * n + a + 3 * b) : ℝ) =
        (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast NStar_eq_two_pow_mul_alpha_of_eq hpsi (8 * n + a + 3 * b)
    have h2a : (N a b (8 * n + a + 3 * b) : ℝ) = (beta a b (8 * n + a + 3 * b) : ℝ) := by
      exact_mod_cast N_eq_beta_of_eq hphi (8 * n + a + 3 * b)
    have h2b : (N a b (2 * n + (a + 3 * b) / 4) : ℝ) =
        (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) := by
      exact_mod_cast N_eq_beta_of_eq hphi (2 * n + (a + 3 * b) / 4)
    have h3 := alpha_eq_limitRatioNTilde_mul_beta_sub hab4 hab h4 n
    have hα_ne : (alpha a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    have hdiff_ne : (beta a b (8 * n + a + 3 * b) : ℝ) -
        (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) ≠ 0 := by
      intro hd; rw [hd, mul_zero, zero_div] at h3; exact hα_ne h3
    rw [hntR, h1, h2a, h2b, h3]
    field_simp
  · have hab6 : 6 ≤ a + b := by obtain ⟨k, hk⟩ := hab; omega
    have he1 := psi8_err_div_alpha_tendsto_zero ha hab6 hab
    have he2a := phi_err_div_alpha_tendsto_zero (A := 8) (B := a + 3 * b) ha hab6 hab (by decide)
    have he2b := phi_err_div_alpha_tendsto_zero (A := 2) (B := (a + 3 * b) / 4) ha hab6 hab
      (by decide)
    have he2 : Tendsto (fun n : ℕ ↦
        ((N a b (8 * n + (a + 3 * b)) : ℝ) - (beta a b (8 * n + (a + 3 * b)) : ℝ)) /
            ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)) -
          ((N a b (2 * n + (a + 3 * b) / 4) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ)) /
            ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)))
        atTop (𝓝 0) := by simpa using he2a.sub he2b
    have hnum : Tendsto (fun n : ℕ ↦ 1 +
        ((NStar a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) -
          (alpha a b (8 * n + a + 3 * b) : ℝ)) / (alpha a b (8 * n + a + 3 * b) : ℝ))
        atTop (𝓝 1) := by simpa using he1.const_add 1
    have hden : Tendsto (fun n : ℕ ↦ (limitRatioNTilde a b)⁻¹ +
        (((N a b (8 * n + (a + 3 * b)) : ℝ) - (beta a b (8 * n + (a + 3 * b)) : ℝ)) /
            ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)) -
          ((N a b (2 * n + (a + 3 * b) / 4) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ)) /
            ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ))))
        atTop (𝓝 (limitRatioNTilde a b)⁻¹) := by
      simpa using he2.const_add (limitRatioNTilde a b)⁻¹
    have hdiv := hnum.div hden (inv_ne_zero hL_pos.ne')
    rw [one_div, inv_inv] at hdiv
    refine hdiv.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    have h3 := alpha_eq_limitRatioNTilde_mul_beta_sub hab4 hab h4 n
    have hα_ne : (alpha a b (8 * n + a + 3 * b) : ℝ) ≠ 0 := by
      exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n
    have h2pos : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
    rw [hntR, show 8 * n + (a + 3 * b) = 8 * n + a + 3 * b by omega]
    have hsub : ((N a b (8 * n + a + 3 * b) : ℝ) - (beta a b (8 * n + a + 3 * b) : ℝ)) /
          ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)) -
        ((N a b (2 * n + (a + 3 * b) / 4) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ)) /
          ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)) =
        (((N a b (8 * n + a + 3 * b) : ℝ) - (N a b (2 * n + (a + 3 * b) / 4) : ℝ)) -
          ((beta a b (8 * n + a + 3 * b) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ))) /
          ((2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ)) := by ring
    rw [hsub]
    exact ratio_of_err_div h2pos hα_ne hL_pos.ne' (by rw [h3]; field_simp)

end Papers.arxiv_2107_00787
