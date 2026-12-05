module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_2107_08340.StandardCycleComposition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Identities for `f(A)`, Auxiliary Series `S, V, U, T`, and PDE for `T`

Following Subsection 3.2 (lines 1330–1439) of Guccione, Guccione, and Valqui
(`arXiv:2107.08340v1`), this module establishes the generalized binomial identities relating
`Q_1^{v₀}`, `f`, and `f(A)`, introduces the auxiliary series `S`, `V`, `U`, and `T`, proves the
representation `f̅(F) = T(x, f̅(y))`, and derives the first-order PDE satisfied by `T`.

## Main declarations

* `Papers.arxiv_2107_08340.smul_sccQ1_pow_eq_one_sub_inv`,
  `Papers.arxiv_2107_08340.smul_sccQ1_pow_eq_neg_binomialSeries_subst`,
  `Papers.arxiv_2107_08340.f_subst_sccInvA_pow_mul`,
  `Papers.arxiv_2107_08340.f_subst_sccInvA_eq_binomialSeries_subst`,
  `Papers.arxiv_2107_08340.coeff_f_subst_sccInvA`: identities relating `Q_1^{v₀}`, `f`, and
  `f(A)`.
* `Papers.arxiv_2107_08340.sccSeriesS`, `Papers.arxiv_2107_08340.sccSeriesV`,
  `Papers.arxiv_2107_08340.sccSeriesU`, `Papers.arxiv_2107_08340.sccSeriesT`,
  `Papers.arxiv_2107_08340.bivarYCoeff_zero_sccSeriesT`,
  `Papers.arxiv_2107_08340.overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesU`,
  `Papers.arxiv_2107_08340.overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesT`: auxiliary series
  `S, V, U, T` and representation `f̅(F) = T(f̅(y))`.
* `Papers.arxiv_2107_08340.one_add_X_one_mul_pderiv_one_sccSeriesT`,
  `Papers.arxiv_2107_08340.one_add_X_one_mul_pderiv_one_sccSeriesT_eq_bivarMapX`: first-order
  PDE `(1 + y) T_y = g(x) T_x + f(x)^{v₀} (T + 1)`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Subsection 3.2,
  lines 1330–1439):
  * ``, ``, ``,
    ``: `smul_sccQ1_pow_eq_one_sub_inv`, `smul_sccQ1_pow_mul_f_pow`,
    `smul_sccQ1_pow_eq_neg_binomialSeries_subst`, `f_subst_sccInvA_pow_mul`,
    `f_subst_sccInvA_pow_eq_inv`, `f_subst_sccInvA_eq_binomialSeries_subst`,
    `coeff_f_subst_sccInvA`
  * ``, ``, ``,
    ``, ``: `sccSeriesS`, `sccSeriesV`, `sccSeriesU`,
    `sccSeriesT`, `smul_sccQ1_pow_eq_sccSeriesS_subst`,
    `overF_bivarSwap_sccBigG_eq_subst_sccSeriesV`,
    `overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesU`,
    `overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesT`
  * ``: `one_add_X_one_mul_pderiv_one_sccSeriesT`,
    `one_add_X_one_mul_pderiv_one_sccSeriesT_eq_bivarMapX`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries

/-! ### 1. Identities Relating `Q_1^{v₀}`, `f`, and `f(A)` -/

section IdentitiesForFA

variable {K : Type*} [Field K] [CharZero K]

private lemma binomialSeries_pow (r : K) (n : ℕ) :
    PowerSeries.binomialSeries K r ^ n = PowerSeries.binomialSeries K ((n : K) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]
    push_cast; ring_nf

omit [CharZero K] in
private lemma binomialSeries_neg_nat_mul (v₀ : ℕ) :
    PowerSeries.binomialSeries K (-(v₀ : ℤ)) * (1 + X) ^ v₀ = 1 := by
  rw [← PowerSeries.binomialSeries_nat (R := ℤ) (A := K) v₀,
    ← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]

private lemma binomialSeries_neg_inv_pow_mul {v₀ : ℕ} (hv₀ : 1 ≤ v₀) :
    PowerSeries.binomialSeries K (-(1 / (v₀ : K))) ^ v₀ * (1 + X) = 1 := by
  have hv0_ne : (v₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [binomialSeries_pow, show (v₀ : K) * -(1 / (v₀ : K)) = (-1 : K) by field_simp,
    ← pow_one (1 + X : PowerSeries K), ← PowerSeries.binomialSeries_nat (R := K) (A := K) 1,
    ← PowerSeries.binomialSeries_add]
  norm_num

omit [CharZero K] in
private lemma constantCoeff_subst_of_zero {a : PowerSeries K}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries K) :
    PowerSeries.constantCoeff (f.subst a) = PowerSeries.constantCoeff f := by
  have hsub : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsub,
    finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd, smul_zero]

private lemma eq_of_pow_eq_pow_of_constantCoeff_eq_one {P Q : PowerSeries K} {v₀ : ℕ}
    (hv₀ : 1 ≤ v₀) (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1)
    (hpow : P ^ v₀ = Q ^ v₀) : P = Q := by
  have hmul : (P - Q) * (∑ i ∈ Finset.range v₀, P ^ i * Q ^ (v₀ - 1 - i)) = 0 := by
    rw [Commute.mul_geom_sum₂ (Commute.all P Q), hpow, sub_self]
  have hS_ne : (∑ i ∈ Finset.range v₀, P ^ i * Q ^ (v₀ - 1 - i)) ≠ 0 := by
    intro h0
    have hc := congrArg (constantCoeff (R := K)) h0
    simp only [map_sum, map_mul, map_pow, hP, hQ, one_pow, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, map_zero] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hS_ne)

/-- Identity `v₀ Q_1(x)^{v₀} = 1 - (f(x)^{v₀})⁻¹`. -/
theorem smul_sccQ1_pow_eq_one_sub_inv {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (v₀ : K) • sccQ1 f v₀ ^ v₀ = 1 - (f ^ v₀)⁻¹ := by
  have hv₀ : 1 ≤ v₀ := hf.one_le
  have hfv0_c : constantCoeff (f ^ v₀) = 1 := by rw [map_pow, hf.constantCoeff, one_pow]
  have hfv0_ne : constantCoeff (f ^ v₀) ≠ 0 := by rw [hfv0_c]; exact one_ne_zero
  have hinv_mul : (f ^ v₀)⁻¹ * f ^ v₀ = 1 := PowerSeries.inv_mul_cancel (f ^ v₀) hfv0_ne
  have hmul_inv : f ^ v₀ * (f ^ v₀)⁻¹ = 1 := PowerSeries.mul_inv_cancel (f ^ v₀) hfv0_ne
  set R : PowerSeries K := 1 - (f ^ v₀)⁻¹
  have hode : sccSmallG f v₀ * derivative R = (v₀ : K) • R := by
    have hderiv : derivative R = (f ^ v₀)⁻¹ ^ 2 * derivative (f ^ v₀) := by
      rw [show R = 1 - (f ^ v₀)⁻¹ from rfl, map_sub, derivative_one, zero_sub,
        PowerSeries.derivative_inv', neg_mul, neg_neg]
    have hpow_split : f ^ (v₀ - 1) * f = f ^ v₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hv₀]
    rw [hderiv, PowerSeries.derivative_pow]
    calc
      sccSmallG f v₀ * ((f ^ v₀)⁻¹ ^ 2 * ((v₀ : PowerSeries K) * f ^ (v₀ - 1) * derivative f))
          = (v₀ : PowerSeries K) * ((f ^ v₀)⁻¹ ^ 2 * (f ^ (v₀ - 1) *
              (sccSmallG f v₀ * derivative f))) := by ring
      _ = (v₀ : PowerSeries K) * ((f ^ v₀)⁻¹ ^ 2 * (f ^ (v₀ - 1) * (f * (f ^ v₀ - 1)))) := by
            rw [hf.sccSmallG_mul_derivative]
      _ = (v₀ : PowerSeries K) * ((f ^ v₀)⁻¹ * (((f ^ v₀)⁻¹ * (f ^ (v₀ - 1) * f)) *
            (f ^ v₀ - 1))) := by ring
      _ = (v₀ : PowerSeries K) * (1 - (f ^ v₀)⁻¹) := by
            rw [hpow_split, hinv_mul, one_mul, mul_sub, mul_one, hinv_mul]
      _ = (v₀ : K) • R := by
            rw [smul_eq_C_mul, map_natCast]
  have hfactor : R = X ^ v₀ * ((f ^ v₀)⁻¹ * sccShiftPowSubOne f v₀) := by
    calc
      R = (f ^ v₀)⁻¹ * f ^ v₀ - (f ^ v₀)⁻¹ := by rw [hinv_mul]
      _ = (f ^ v₀)⁻¹ * (f ^ v₀ - 1) := by ring
      _ = (f ^ v₀)⁻¹ * (X ^ v₀ * sccShiftPowSubOne f v₀) := by
            rw [X_pow_mul_sccShiftPowSubOne f hf.coeff_zero (fun _ ↦ hf.coeff_eq_zero_of_lt)]
      _ = X ^ v₀ * ((f ^ v₀)⁻¹ * sccShiftPowSubOne f v₀) := by ring
  have hinv_c : constantCoeff (f ^ v₀)⁻¹ = 1 := by
    have h := congrArg (constantCoeff (R := K)) hmul_inv
    rw [map_mul, map_one, hfv0_c, one_mul] at h; exact h
  have hcoeff_v0 : coeff v₀ R = (v₀ : K) := by
    rw [hfactor, PowerSeries.coeff_X_pow_mul']
    simp only [le_rfl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul,
      hinv_c, one_mul]
    exact constantCoeff_sccShiftPowSubOne hv₀ hf.coeff_zero (fun _ ↦ hf.coeff_eq_zero_of_lt)
      hf.coeff_self
  have hcls := eq_C_mul_sccQ1_pow_of_sccSmallG_mul_derivative hf hode
  rw [hcoeff_v0, ← smul_eq_C_mul] at hcls
  exact hcls.symm

/-- Inverse-free form `(v₀ Q_1(x)^{v₀}) f(x)^{v₀} = f(x)^{v₀} - 1`. -/
theorem smul_sccQ1_pow_mul_f_pow {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (v₀ : K) • sccQ1 f v₀ ^ v₀ * f ^ v₀ = f ^ v₀ - 1 := by
  have hfv0_ne : constantCoeff (f ^ v₀) ≠ 0 := by
    rw [map_pow, hf.constantCoeff, one_pow]; exact one_ne_zero
  rw [smul_sccQ1_pow_eq_one_sub_inv hf, sub_mul, one_mul, PowerSeries.inv_mul_cancel _ hfv0_ne]

omit [CharZero K] in
/-- Constant coefficient of `f - 1` vanishes under `IsStandardParamSeries f v₀`. -/
theorem IsStandardParamSeries.constantCoeff_sub_one {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) : PowerSeries.constantCoeff (f - 1) = 0 := by
  rw [map_sub, hf.constantCoeff, map_one, sub_self]

/-- Binomial-series expansion `v₀ Q_1(x)^{v₀} = -((1 + x)^{-v₀} - 1)|_{x = f(x) - 1}`. -/
theorem smul_sccQ1_pow_eq_neg_binomialSeries_subst {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (v₀ : K) • sccQ1 f v₀ ^ v₀ =
      -(PowerSeries.binomialSeries K (-(v₀ : ℤ)) - 1).subst (f - 1) := by
  have hfbar : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' hf.constantCoeff_sub_one
  have hfv0_ne : constantCoeff (f ^ v₀) ≠ 0 := by
    rw [map_pow, hf.constantCoeff, one_pow]; exact one_ne_zero
  have h1X : (1 + X : PowerSeries K).subst (f - 1) = f := by
    rw [PowerSeries.subst_add hfbar, PowerSeries.subst_X hfbar,
      show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C]
    change 1 + (f - 1) = f; ring
  have hpow : f ^ v₀ = ((1 + X : PowerSeries K) ^ v₀).subst (f - 1) := by
    rw [PowerSeries.subst_pow hfbar, h1X]
  have hmul : (PowerSeries.binomialSeries K (-(v₀ : ℤ))).subst (f - 1) * f ^ v₀ = 1 := by
    rw [hpow, ← PowerSeries.subst_mul hfbar, binomialSeries_neg_nat_mul v₀]
    simpa using PowerSeries.subst_C (a := f - 1) (1 : K)
  have hinv_eq : (PowerSeries.binomialSeries K (-(v₀ : ℤ))).subst (f - 1) = (f ^ v₀)⁻¹ := by
    have h := congrArg (· * (f ^ v₀)⁻¹) hmul
    simpa [mul_assoc, PowerSeries.mul_inv_cancel _ hfv0_ne] using h
  rw [smul_sccQ1_pow_eq_one_sub_inv hf, PowerSeries.subst_sub hfbar, hinv_eq,
    show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C]
  change 1 - (f ^ v₀)⁻¹ = -((f ^ v₀)⁻¹ - 1); ring

/-- Identity `f(A(x))^{v₀} (1 - v₀ x^{v₀}) = 1`. -/
theorem f_subst_sccInvA_pow_mul {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (f.subst (sccInvA f v₀)) ^ v₀ * (1 - (v₀ : K) • X ^ v₀) = 1 := by
  have hA : HasSubst (sccInvA f v₀) := hasSubst_sccInvA f v₀
  have hrel : f ^ v₀ * (1 - (v₀ : K) • sccQ1 f v₀ ^ v₀) = 1 := by
    linear_combination -smul_sccQ1_pow_mul_f_pow hf
  have hsub := congrArg (PowerSeries.subst (sccInvA f v₀)) hrel
  rw [PowerSeries.subst_mul hA, PowerSeries.subst_pow hA, PowerSeries.subst_sub hA,
    PowerSeries.subst_smul hA, PowerSeries.subst_pow hA, sccQ1_subst_sccInvA,
    show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C] at hsub
  exact hsub

/-- Inverse form `f(A(x))^{v₀} = (1 - v₀ x^{v₀})⁻¹`. -/
theorem f_subst_sccInvA_pow_eq_inv {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (f.subst (sccInvA f v₀)) ^ v₀ = (1 - (v₀ : K) • X ^ v₀)⁻¹ := by
  have hc : constantCoeff (1 - (v₀ : K) • X ^ v₀ : PowerSeries K) ≠ 0 := by
    rw [map_sub, map_one, constantCoeff_smul, map_pow, constantCoeff_X,
      zero_pow (by have := hf.one_le; omega), smul_zero, sub_zero]
    exact one_ne_zero
  have h := congrArg (· * (1 - (v₀ : K) • X ^ v₀)⁻¹) (f_subst_sccInvA_pow_mul hf)
  simpa [mul_assoc, PowerSeries.mul_inv_cancel _ hc] using h

/-- Generalized binomial series formula `f(A(x)) = (1 - v₀ x^{v₀})^{-1 / v₀}`. -/
theorem f_subst_sccInvA_eq_binomialSeries_subst {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    f.subst (sccInvA f v₀) =
      (PowerSeries.binomialSeries K (-(1 / (v₀ : K)))).subst (-((v₀ : K) • X ^ v₀)) := by
  have hv₀ : 1 ≤ v₀ := hf.one_le
  set arg : PowerSeries K := -((v₀ : K) • X ^ v₀)
  have harg0 : constantCoeff arg = 0 := by
    simp [arg, constantCoeff_smul, zero_pow (by omega : v₀ ≠ 0)]
  have harg : HasSubst arg := HasSubst.of_constantCoeff_zero' harg0
  set B : PowerSeries K := (PowerSeries.binomialSeries K (-(1 / (v₀ : K)))).subst arg
  have hBpow : B ^ v₀ * (1 - (v₀ : K) • X ^ v₀) = 1 := by
    have h1X : (1 + X : PowerSeries K).subst arg = 1 - (v₀ : K) • X ^ v₀ := by
      rw [PowerSeries.subst_add harg, PowerSeries.subst_X harg,
        show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C]
      change 1 + -((v₀ : K) • X ^ v₀) = 1 - (v₀ : K) • X ^ v₀; ring
    rw [← h1X, show B = (PowerSeries.binomialSeries K (-(1 / (v₀ : K)))).subst arg from rfl,
      ← PowerSeries.subst_pow harg, ← PowerSeries.subst_mul harg,
      binomialSeries_neg_inv_pow_mul hv₀]
    simpa using PowerSeries.subst_C (a := arg) (1 : K)
  have h1sub_ne : (1 - (v₀ : K) • X ^ v₀ : PowerSeries K) ≠ 0 := by
    intro h0
    have hc := congrArg (constantCoeff (R := K)) h0
    simp [constantCoeff_smul, zero_pow (by omega : v₀ ≠ 0)] at hc
  have hpow_eq : (f.subst (sccInvA f v₀)) ^ v₀ = B ^ v₀ :=
    mul_right_cancel₀ h1sub_ne ((f_subst_sccInvA_pow_mul hf).trans hBpow.symm)
  have hP1 : constantCoeff (f.subst (sccInvA f v₀)) = 1 := by
    rw [constantCoeff_subst_of_zero (constantCoeff_sccInvA f v₀), hf.constantCoeff]
  have hB1 : constantCoeff B = 1 := by
    rw [constantCoeff_subst_of_zero harg0, PowerSeries.binomialSeries_constantCoeff]
  exact eq_of_pow_eq_pow_of_constantCoeff_eq_one hv₀ hP1 hB1 hpow_eq

omit [CharZero K] in
private lemma neg_one_pow_mul_negOnePow_smul (k : ℕ) (x : K) :
    (-1 : K) ^ k * (Int.negOnePow k • x) = x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow]
  norm_num

/-- Coefficientwise expansion of `f(A(x))`:
`(f(A(x)))_n = \binom{1 / v₀ + k - 1}{k} v₀^k` when `n = v₀ k` and `0` otherwise. -/
theorem coeff_f_subst_sccInvA {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (n : ℕ) :
    coeff n (f.subst (sccInvA f v₀)) =
      if v₀ ∣ n then
        Ring.choose (1 / (v₀ : K) + (n / v₀ : ℕ) - 1) (n / v₀) * (v₀ : K) ^ (n / v₀)
      else 0 := by
  have hv₀ : 1 ≤ v₀ := hf.one_le
  set arg : PowerSeries K := -((v₀ : K) • X ^ v₀)
  have harg0 : constantCoeff arg = 0 := by
    simp [arg, constantCoeff_smul, zero_pow (by omega : v₀ ≠ 0)]
  have harg : HasSubst arg := HasSubst.of_constantCoeff_zero' harg0
  rw [f_subst_sccInvA_eq_binomialSeries_subst hf, PowerSeries.coeff_subst' harg]
  have hpow : ∀ d : ℕ, coeff n (arg ^ d) = if n = v₀ * d then (-(v₀ : K)) ^ d else 0 := by
    intro d
    have harg_eq : arg = (-(v₀ : K)) • X ^ v₀ := by simp [arg]
    rw [harg_eq, smul_pow, ← pow_mul, coeff_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  by_cases hdvd : v₀ ∣ n
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left k (by omega)]
    rw [finsum_eq_single _ k]
    · rw [hpow k, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), PowerSeries.binomialSeries_coeff,
        smul_eq_mul, smul_eq_mul, mul_one, Ring.choose_neg,
        show -(v₀ : K) = (-1 : K) * (v₀ : K) by ring, mul_pow]
      calc
        (Int.negOnePow k • Ring.choose (1 / (v₀ : K) + ↑k - 1) k) *
            ((-1 : K) ^ k * (v₀ : K) ^ k)
            = ((-1 : K) ^ k * (Int.negOnePow k • Ring.choose (1 / (v₀ : K) + ↑k - 1) k)) *
                (v₀ : K) ^ k := by ring
        _ = Ring.choose (1 / (v₀ : K) + ↑k - 1) k * (v₀ : K) ^ k := by
              rw [neg_one_pow_mul_negOnePow_smul]
    · intro d hd
      rw [hpow d, ite_eq_right_iff.mpr
        (fun heq ↦ absurd (Nat.eq_of_mul_eq_mul_left (by omega) heq).symm hd), smul_zero]
  · simp only [hdvd, ↓reduceIte]
    exact finsum_eq_zero_of_forall_eq_zero fun d ↦ by
      rw [hpow d, ite_eq_right_iff.mpr (fun heq ↦ absurd ⟨d, heq⟩ hdvd), smul_zero]

/-- Degree-`v₀ k` coefficient `(f(A(x)))_{v₀ k} = \binom{1 / v₀ + k - 1}{k} v₀^k`. -/
theorem coeff_mul_f_subst_sccInvA {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) (k : ℕ) :
    coeff (v₀ * k) (f.subst (sccInvA f v₀)) =
      Ring.choose (1 / (v₀ : K) + (k : K) - 1) k * (v₀ : K) ^ k := by
  have hv₀ : 0 < v₀ := hf.one_le
  rw [coeff_f_subst_sccInvA hf (v₀ * k)]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k hv₀]

end IdentitiesForFA

/-! ### 2. Auxiliary Series `S`, `V`, `U`, `T` and Representation `f̅(F) = T(f̅(y))` -/

section SeriesSVUT

variable {K : Type*} [Field K] [CharZero K]

/-- Univariate formal power series `S(y) = 1 - (1 + y)^{-v₀} = -∑_{k ≥ 1} \binom{-v₀}{k} y^k`. -/
def sccSeriesS (v₀ : ℕ) : PowerSeries K :=
  1 - PowerSeries.binomialSeries K (-(v₀ : ℤ))

omit [CharZero K] in
theorem sccSeriesS_def (v₀ : ℕ) :
    sccSeriesS (K := K) v₀ = 1 - PowerSeries.binomialSeries K (-(v₀ : ℤ)) := by rfl

omit [CharZero K] in
@[simp] theorem constantCoeff_sccSeriesS (v₀ : ℕ) :
    constantCoeff (sccSeriesS (K := K) v₀) = 0 := by
  rw [sccSeriesS_def, map_sub, map_one, PowerSeries.binomialSeries_constantCoeff, sub_self]

omit [CharZero K] in
@[simp] theorem coeff_zero_sccSeriesS (v₀ : ℕ) :
    coeff 0 (sccSeriesS (K := K) v₀) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sccSeriesS]

omit [CharZero K] in
/-- Substitution admissibility of `S(y)`. -/
theorem hasSubst_sccSeriesS (v₀ : ℕ) : HasSubst (sccSeriesS (K := K) v₀) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_sccSeriesS v₀)

omit [CharZero K] in
/-- Explicit coefficients of `S(y)`: `S_0 = 0` and `S_k = -\binom{-v₀}{k}` for `k ≥ 1`. -/
theorem coeff_sccSeriesS (v₀ k : ℕ) :
    coeff k (sccSeriesS (K := K) v₀) =
      if k = 0 then 0 else -((Ring.choose (-(v₀ : ℤ)) k : ℤ) : K) := by
  rw [sccSeriesS_def, map_sub, coeff_one, PowerSeries.binomialSeries_coeff, zsmul_eq_mul, mul_one]
  split_ifs with hk
  · subst hk; simp
  · simp

omit [CharZero K] in
@[simp] theorem coeff_one_sccSeriesS (v₀ : ℕ) :
    coeff 1 (sccSeriesS (K := K) v₀) = (v₀ : K) := by
  rw [coeff_sccSeriesS]
  simp only [one_ne_zero, ↓reduceIte, Ring.choose_one_right, Int.cast_neg, Int.cast_natCast,
    neg_neg]

/-- Univariate formal power series
`V(y) = (1 - y)^{-1 / v₀} - 1 = ∑_{k ≥ 1} \binom{1 / v₀ + k - 1}{k} y^k`. -/
def sccSeriesV (v₀ : ℕ) : PowerSeries K :=
  (PowerSeries.binomialSeries K (-(1 / (v₀ : K)))).subst (-X) - 1

theorem sccSeriesV_def (v₀ : ℕ) :
    sccSeriesV (K := K) v₀ =
      (PowerSeries.binomialSeries K (-(1 / (v₀ : K)))).subst (-X) - 1 := by rfl

@[simp] theorem constantCoeff_sccSeriesV (v₀ : ℕ) :
    constantCoeff (sccSeriesV (K := K) v₀) = 0 := by
  have hnegX : constantCoeff (-X : PowerSeries K) = 0 := by simp
  rw [sccSeriesV_def, map_sub, constantCoeff_subst_of_zero hnegX,
    PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]

@[simp] theorem coeff_zero_sccSeriesV (v₀ : ℕ) :
    coeff 0 (sccSeriesV (K := K) v₀) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sccSeriesV]

/-- Explicit coefficients of `V(y)`: `V_0 = 0` and `V_k = \binom{1 / v₀ + k - 1}{k}` for
`k ≥ 1`. -/
theorem coeff_sccSeriesV (v₀ k : ℕ) :
    coeff k (sccSeriesV (K := K) v₀) =
      if k = 0 then 0 else Ring.choose (1 / (v₀ : K) + (k : K) - 1) k := by
  have hnegX : (-X : PowerSeries K) = (-1 : K) • X := by simp
  rw [sccSeriesV_def, map_sub, hnegX, ← PowerSeries.rescale_eq_subst, coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_neg,
    neg_one_pow_mul_negOnePow_smul, coeff_one]
  split_ifs with hk
  · subst hk; simp
  · simp

@[simp] theorem coeff_one_sccSeriesV (v₀ : ℕ) :
    coeff 1 (sccSeriesV (K := K) v₀) = (v₀ : K)⁻¹ := by
  rw [coeff_sccSeriesV]
  simp

/-- Bivariate formal power series `U(x, y) = V(f(x)^{v₀} y)`. -/
def sccSeriesU (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K :=
  (sccSeriesV (K := K) v₀).subst (bivarOfX (f ^ v₀) * MvPowerSeries.X 1)

theorem sccSeriesU_def (f : PowerSeries K) (v₀ : ℕ) :
    sccSeriesU f v₀ = (sccSeriesV (K := K) v₀).subst (bivarOfX (f ^ v₀) * MvPowerSeries.X 1) := by
  rfl

/-- Bivariate formal power series `T(x, y) = U(x, S(y)) = V(f(x)^{v₀} S(y))`. -/
def sccSeriesT (f : PowerSeries K) (v₀ : ℕ) : MvPowerSeries (Fin 2) K :=
  (sccSeriesV (K := K) v₀).subst (bivarOfX (f ^ v₀) * bivarOfY (sccSeriesS (K := K) v₀))

theorem sccSeriesT_def (f : PowerSeries K) (v₀ : ℕ) :
    sccSeriesT f v₀ =
      (sccSeriesV (K := K) v₀).subst
        (bivarOfX (f ^ v₀) * bivarOfY (sccSeriesS (K := K) v₀)) := by
  rfl

/-- Substitution relation `T(x, y) = U(x, S(y))`. -/
theorem bivarSubstY_sccSeriesS_sccSeriesU (f : PowerSeries K) (v₀ : ℕ) :
    bivarSubstY (constantCoeff_sccSeriesS (K := K) v₀) (sccSeriesU f v₀) = sccSeriesT f v₀ := by
  have harg : PowerSeries.HasSubst (bivarOfX (f ^ v₀) * MvPowerSeries.X 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [map_mul])
  rw [sccSeriesU_def, sccSeriesT_def, bivarSubstY_powerSeriesSubst _ harg, map_mul,
    bivarSubstY_bivarOfX, bivarSubstY_X_one]

@[simp] theorem bivarYCoeff_zero_sccSeriesU (f : PowerSeries K) (v₀ : ℕ) :
    bivarYCoeff 0 (sccSeriesU f v₀) = 0 := by
  have hH0 : MvPowerSeries.constantCoeff (bivarOfX (f ^ v₀) * MvPowerSeries.X 1) = 0 := by
    simp [map_mul]
  rw [sccSeriesU_def, bivarYCoeff_zero_subst _ hH0, mul_comm, bivarYCoeff_zero_X_one_mul,
    PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_sccSeriesV v₀)]

@[simp] theorem bivarYCoeff_zero_sccSeriesT (f : PowerSeries K) (v₀ : ℕ) :
    bivarYCoeff 0 (sccSeriesT f v₀) = 0 := by
  have hH0 :
      MvPowerSeries.constantCoeff
        (bivarOfX (f ^ v₀) * bivarOfY (sccSeriesS (K := K) v₀)) = 0 := by
    simp [map_mul]
  rw [sccSeriesT_def, bivarYCoeff_zero_subst _ hH0, bivarYCoeff_bivarOfX_mul, bivarYCoeff_bivarOfY,
    coeff_zero_sccSeriesS, map_zero, mul_zero,
    PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_sccSeriesV v₀)]

/-- Linear `y`-coefficient `T_1(x) = f(x)^{v₀}` for `1 ≤ v₀`. -/
theorem bivarYCoeff_one_sccSeriesT (f : PowerSeries K) {v₀ : ℕ} (hv₀ : 1 ≤ v₀) :
    bivarYCoeff 1 (sccSeriesT f v₀) = f ^ v₀ := by
  have hH0 : bivarYCoeff 0 (bivarOfX (f ^ v₀) * bivarOfY (sccSeriesS (K := K) v₀)) = 0 := by
    rw [bivarYCoeff_bivarOfX_mul, bivarYCoeff_bivarOfY, coeff_zero_sccSeriesS, map_zero, mul_zero]
  have hv0_ne : (v₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sccSeriesT_def, bivarYCoeff_one_subst _ hH0, coeff_one_sccSeriesV, bivarYCoeff_bivarOfX_mul,
    bivarYCoeff_bivarOfY, coeff_one_sccSeriesS, mul_comm, ← smul_eq_C_mul, smul_smul,
    inv_mul_cancel₀ hv0_ne, one_smul]

/-- Identity `v₀ Q_1(x)^{v₀} = S(f̅(x))`. -/
theorem smul_sccQ1_pow_eq_sccSeriesS_subst {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (v₀ : K) • sccQ1 f v₀ ^ v₀ = (sccSeriesS (K := K) v₀).subst (f - 1) := by
  have hfbar : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' hf.constantCoeff_sub_one
  rw [smul_sccQ1_pow_eq_neg_binomialSeries_subst hf, sccSeriesS_def,
    PowerSeries.subst_sub hfbar, PowerSeries.subst_sub hfbar]
  ring

/-- `y`-variable version `v₀ Q_1(y)^{v₀} = S(f̅(y))` in `MvPowerSeries (Fin 2) K`. -/
theorem bivarOfY_smul_sccQ1_pow_eq {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    bivarOfY ((v₀ : K) • sccQ1 f v₀ ^ v₀) =
      bivarSubstY hf.constantCoeff_sub_one (bivarOfY (sccSeriesS (K := K) v₀)) := by
  rw [bivarSubstY_bivarOfY, smul_sccQ1_pow_eq_sccSeriesS_subst hf]

omit [CharZero K] in
/-- Vanishing constant coefficient of `v₀ Q_1(x)^{v₀}` for `1 ≤ v₀`. -/
theorem constantCoeff_smul_sccQ1_pow (f : PowerSeries K) {v₀ : ℕ} (hv₀ : 1 ≤ v₀) :
    constantCoeff ((v₀ : K) • sccQ1 f v₀ ^ v₀) = 0 := by
  rw [constantCoeff_smul, map_pow, constantCoeff_sccQ1, zero_pow (by omega), smul_zero]

/-- Series identity `f̅(F) = V(f(x)^{v₀} v₀ Q_1(y)^{v₀})`. -/
theorem overF_bivarSwap_sccBigG_eq_subst_sccSeriesV {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (f - 1).subst (bivarSwap (sccBigG f v₀)) =
      (sccSeriesV (K := K) v₀).subst
        (bivarOfX (f ^ v₀) * bivarOfY ((v₀ : K) • sccQ1 f v₀ ^ v₀)) := by
  have hv₀ : 1 ≤ v₀ := hf.one_le
  set M : MvPowerSeries (Fin 2) K := bivarOfY (sccQ1 f v₀) * bivarOfX f
  have hM0 : MvPowerSeries.constantCoeff M = 0 := by
    simp [M, map_mul, constantCoeff_bivarOfY, constantCoeff_sccQ1]
  have hM : PowerSeries.HasSubst M := PowerSeries.HasSubst.of_constantCoeff_zero hM0
  have hA : HasSubst (sccInvA f v₀) := hasSubst_sccInvA f v₀
  have hnegX : HasSubst (-X : PowerSeries K) := HasSubst.of_constantCoeff_zero' (by simp)
  have hvX : HasSubst ((v₀ : K) • X ^ v₀ : PowerSeries K) :=
    HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_smul, zero_pow (by omega : v₀ ≠ 0)])
  have hV_comp :
      (f - 1).subst (sccInvA f v₀) = (sccSeriesV (K := K) v₀).subst ((v₀ : K) • X ^ v₀) := by
    have hneg_sub :
        (-X : PowerSeries K).subst ((v₀ : K) • X ^ v₀ : PowerSeries K) =
          -((v₀ : K) • X ^ v₀) := by
      rw [show (-X : PowerSeries K) = (-1 : K) • X by simp, PowerSeries.subst_smul hvX,
        PowerSeries.subst_X hvX, neg_one_smul]
    rw [PowerSeries.subst_sub hA, f_subst_sccInvA_eq_binomialSeries_subst hf,
      sccSeriesV_def, PowerSeries.subst_sub hvX,
      PowerSeries.subst_comp_subst_apply hnegX hvX, hneg_sub,
      show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C, PowerSeries.subst_C]
  have hM_pow :
      ((v₀ : K) • X ^ v₀ : PowerSeries K).subst M =
        bivarOfX (f ^ v₀) * bivarOfY ((v₀ : K) • sccQ1 f v₀ ^ v₀) := by
    rw [PowerSeries.subst_smul hM, PowerSeries.subst_pow hM, PowerSeries.subst_X hM]
    simp [M, mul_pow, map_smul, map_pow, mul_comm, Algebra.mul_smul_comm]
  rw [bivarSwap_sccBigG_eq_subst_sccInvA hf,
    ← PowerSeries.subst_comp_subst_apply hA hM, hV_comp,
    PowerSeries.subst_comp_subst_apply hvX hM, hM_pow]

/-- Representation `f̅(F) = U(x, v₀ Q_1(y)^{v₀})`. -/
theorem overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesU {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (f - 1).subst (bivarSwap (sccBigG f v₀)) =
      bivarSubstY (constantCoeff_smul_sccQ1_pow f hf.one_le) (sccSeriesU f v₀) := by
  have harg : PowerSeries.HasSubst (bivarOfX (f ^ v₀) * MvPowerSeries.X 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [map_mul])
  rw [sccSeriesU_def, bivarSubstY_powerSeriesSubst _ harg, map_mul, bivarSubstY_bivarOfX,
    bivarSubstY_X_one, overF_bivarSwap_sccBigG_eq_subst_sccSeriesV hf]

/-- Representation `f̅(F) = T(x, f̅(y))`. -/
theorem overF_bivarSwap_sccBigG_eq_bivarSubstY_sccSeriesT {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (f - 1).subst (bivarSwap (sccBigG f v₀)) =
      bivarSubstY hf.constantCoeff_sub_one (sccSeriesT f v₀) := by
  have harg :
      PowerSeries.HasSubst (bivarOfX (f ^ v₀) * bivarOfY (sccSeriesS (K := K) v₀)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [map_mul])
  rw [sccSeriesT_def, bivarSubstY_powerSeriesSubst _ harg, map_mul, bivarSubstY_bivarOfX,
    bivarSubstY_bivarOfY, ← smul_sccQ1_pow_eq_sccSeriesS_subst hf,
    overF_bivarSwap_sccBigG_eq_subst_sccSeriesV hf]

end SeriesSVUT

/-! ### 3. First-Order PDE for `T` -/

section SeriesTPDE

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Differential equation `(1 + y) S'(y) = v₀ (1 - S(y))` for `sccSeriesS`. -/
theorem one_add_X_mul_derivative_sccSeriesS (v₀ : ℕ) :
    (1 + X) * derivative (sccSeriesS (K := K) v₀) =
      (v₀ : K) • (1 - sccSeriesS (K := K) v₀) := by
  rcases v₀ with _ | m
  · simp [sccSeriesS_def]
  · set v₀ : ℕ := m + 1
    have h1S : (1 - sccSeriesS (K := K) v₀) * (1 + X) ^ v₀ = 1 := by
      have hsub : 1 - sccSeriesS (K := K) v₀ = PowerSeries.binomialSeries K (-(v₀ : ℤ)) := by
        rw [sccSeriesS_def, sub_sub_cancel]
      rw [hsub, binomialSeries_neg_nat_mul v₀]
    have hderiv := congrArg (derivative (R := K)) h1S
    rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, zero_sub,
      PowerSeries.derivative_pow, map_add, derivative_one, derivative_X, zero_add, mul_one,
      smul_eq_mul, smul_eq_mul] at hderiv
    have hpow : (1 + X : PowerSeries K) ^ v₀ = (1 + X) ^ m * (1 + X) := pow_succ _ m
    have hfact :
        (1 + X : PowerSeries K) ^ m *
            ((v₀ : K) • (1 - sccSeriesS (K := K) v₀) -
              (1 + X) * derivative (sccSeriesS (K := K) v₀)) = 0 := by
      have hm : v₀ - 1 = m := by omega
      rw [hm, hpow] at hderiv
      rw [smul_eq_C_mul, map_natCast]
      linear_combination hderiv
    have h1X_ne : ((1 + X : PowerSeries K) ^ m) ≠ 0 := by
      intro h0
      have hc := congrArg (constantCoeff (R := K)) h0
      simp at hc
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left h1X_ne)).symm

/-- Differential equation `v₀ (1 - y) V'(y) = V(y) + 1` for `sccSeriesV` when `1 ≤ v₀`. -/
theorem smul_one_sub_X_mul_derivative_sccSeriesV {v₀ : ℕ} (hv₀ : 1 ≤ v₀) :
    (v₀ : K) • ((1 - X) * derivative (sccSeriesV (K := K) v₀)) =
      sccSeriesV (K := K) v₀ + 1 := by
  have hnegX0 : constantCoeff (-X : PowerSeries K) = 0 := by simp
  have hnegX : HasSubst (-X : PowerSeries K) := HasSubst.of_constantCoeff_zero' hnegX0
  set B : PowerSeries K := sccSeriesV (K := K) v₀ + 1
  have hB_eq : B = (PowerSeries.binomialSeries K (-(1 / (v₀ : K)))).subst (-X) := by
    simp [B, sccSeriesV_def]
  have hB_pow : B ^ v₀ * (1 - X) = 1 := by
    have h1X : (1 + X : PowerSeries K).subst (-X : PowerSeries K) = 1 - X := by
      rw [PowerSeries.subst_add hnegX, PowerSeries.subst_X hnegX,
        show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C]
      change 1 + -X = 1 - X; ring
    rw [hB_eq, ← h1X, ← PowerSeries.subst_pow hnegX, ← PowerSeries.subst_mul hnegX,
      binomialSeries_neg_inv_pow_mul hv₀]
    simpa using PowerSeries.subst_C (a := (-X : PowerSeries K)) (1 : K)
  have hderiv := congrArg (derivative (R := K)) hB_pow
  rw [Derivation.leibniz, derivative_one, PowerSeries.derivative_pow, map_sub, derivative_one,
    derivative_X, zero_sub, smul_eq_mul, smul_eq_mul] at hderiv
  have hB_split : B ^ v₀ = B ^ (v₀ - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel hv₀]
  have hfact :
      B ^ (v₀ - 1) * ((v₀ : K) • ((1 - X) * derivative B) - B) = 0 := by
    rw [smul_eq_C_mul, map_natCast]
    linear_combination hderiv + hB_split
  have hB_ne : B ^ (v₀ - 1) ≠ 0 := by
    intro h0
    have hc := congrArg (constantCoeff (R := K)) h0
    simp [B] at hc
  have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left hB_ne)
  have hdB : derivative B = derivative (sccSeriesV (K := K) v₀) := by simp [B]
  rw [hdB] at hres
  exact hres

/-- First-order PDE `(1 + y) T_y = g(x) T_x + f(x)^{v₀} (T + 1)` for `sccSeriesT f v₀`. -/
theorem one_add_X_one_mul_pderiv_one_sccSeriesT {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀) =
      bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccSeriesT f v₀) +
        bivarOfX (f ^ v₀) * (sccSeriesT f v₀ + 1) := by
  have hv₀ : 1 ≤ v₀ := hf.one_le
  set W : PowerSeries K := f ^ v₀
  set Wx : MvPowerSeries (Fin 2) K := bivarOfX W
  set Sy : MvPowerSeries (Fin 2) K := bivarOfY (sccSeriesS (K := K) v₀)
  set H : MvPowerSeries (Fin 2) K := Wx * Sy
  set V' : MvPowerSeries (Fin 2) K := (derivative (sccSeriesV (K := K) v₀)).subst H
  have hH0 : MvPowerSeries.constantCoeff H = 0 := by simp [H, Sy, map_mul]
  have hH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hH0
  have hgW : sccSmallG f v₀ * derivative W = (v₀ : K) • (W * (W - 1)) := by
    have hpow : f ^ (v₀ - 1) * f = W := by rw [← pow_succ, Nat.sub_add_cancel hv₀]
    rw [show W = f ^ v₀ from rfl, PowerSeries.derivative_pow, smul_eq_C_mul, map_natCast]
    calc
      sccSmallG f v₀ * ((v₀ : PowerSeries K) * f ^ (v₀ - 1) * derivative f)
          = (v₀ : PowerSeries K) * (f ^ (v₀ - 1) * (sccSmallG f v₀ * derivative f)) := by ring
      _ = (v₀ : PowerSeries K) * (f ^ (v₀ - 1) * (f * (f ^ v₀ - 1))) := by
            rw [hf.sccSmallG_mul_derivative]
      _ = (v₀ : PowerSeries K) * ((f ^ (v₀ - 1) * f) * (f ^ v₀ - 1)) := by ring
      _ = (v₀ : PowerSeries K) * (W * (W - 1)) := by rw [hpow]
  have hgWx :
      bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 Wx = (v₀ : K) • (Wx * (Wx - 1)) := by
    have h := congrArg (bivarOfX (K := K)) hgW
    simpa [Wx, map_mul, map_sub, map_one, map_smul, pderiv_zero_bivarOfX] using h
  have hSy : (1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 Sy = (v₀ : K) • (1 - Sy) := by
    have h := congrArg (bivarOfY (K := K)) (one_add_X_mul_derivative_sccSeriesS (K := K) v₀)
    simpa [Sy, map_add, map_mul, map_sub, map_one, map_smul, pderiv_one_bivarOfY] using h
  have hV_subst : (v₀ : K) • ((1 - H) * V') = sccSeriesT f v₀ + 1 := by
    have h := congrArg (PowerSeries.subst H)
      (smul_one_sub_X_mul_derivative_sccSeriesV (K := K) hv₀)
    rw [PowerSeries.subst_smul hH, PowerSeries.subst_mul hH, PowerSeries.subst_sub hH,
      PowerSeries.subst_X hH, PowerSeries.subst_add hH,
      show (1 : PowerSeries K) = C 1 from rfl, PowerSeries.subst_C] at h
    exact h
  have hTx :
      bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 (sccSeriesT f v₀) =
        (v₀ : K) • (V' * Wx * (Wx * Sy - Sy)) := by
    have hp0 : MvPowerSeries.pderiv 0 (sccSeriesT f v₀) =
        V' * (MvPowerSeries.pderiv 0 Wx * Sy) := by
      rw [sccSeriesT_def, pderiv_subst_of_constantCoeff_zero 0 (sccSeriesV (K := K) v₀) hH0]
      simp only [H, Sy, Derivation.leibniz, pderiv_zero_bivarOfY, smul_eq_mul, mul_zero,
        zero_add, V']
      ring
    rw [hp0, show bivarOfX (sccSmallG f v₀) * (V' * (MvPowerSeries.pderiv 0 Wx * Sy)) =
        V' * Sy * (bivarOfX (sccSmallG f v₀) * MvPowerSeries.pderiv 0 Wx) by ring,
      hgWx, mul_smul_comm]
    congr 1; ring
  have hTy :
      (1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀) =
        (v₀ : K) • (V' * Wx * (1 - Sy)) := by
    have hp1 : MvPowerSeries.pderiv 1 (sccSeriesT f v₀) =
        V' * (Wx * MvPowerSeries.pderiv 1 Sy) := by
      rw [sccSeriesT_def, pderiv_subst_of_constantCoeff_zero 1 (sccSeriesV (K := K) v₀) hH0]
      simp only [H, Wx, Derivation.leibniz, pderiv_one_bivarOfX, smul_eq_mul, mul_zero,
        add_zero, V']
    rw [hp1, show (1 + MvPowerSeries.X 1) * (V' * (Wx * MvPowerSeries.pderiv 1 Sy)) =
        V' * Wx * ((1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 Sy) by ring,
      hSy, mul_smul_comm]
  rw [hTy, hTx, ← hV_subst, mul_smul_comm, ← smul_add]
  congr 1; simp only [H]; ring

/-- Operator form `(1 + y) T_y = bivarMapX (g • d/dx) T + f(x)^{v₀} (T + 1)` of the PDE for
`sccSeriesT f v₀`. -/
theorem one_add_X_one_mul_pderiv_one_sccSeriesT_eq_bivarMapX {f : PowerSeries K} {v₀ : ℕ}
    (hf : IsStandardParamSeries f v₀) :
    (1 + MvPowerSeries.X 1) * MvPowerSeries.pderiv 1 (sccSeriesT f v₀) =
      bivarMapX ((LinearMap.mulLeft K (sccSmallG f v₀)).comp PowerSeries.derivative.toLinearMap)
          (sccSeriesT f v₀) +
        bivarOfX (f ^ v₀) * (sccSeriesT f v₀ + 1) := by
  rw [bivarMapX_comp, LinearMap.comp_apply, bivarMapX_derivative, bivarMapX_mulLeft]
  exact one_add_X_one_mul_pderiv_one_sccSeriesT hf

end SeriesTPDE

end Papers.arxiv_2107_08340

end

end
