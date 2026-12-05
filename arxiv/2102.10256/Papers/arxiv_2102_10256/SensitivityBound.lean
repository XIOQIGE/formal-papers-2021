module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.Defs

/-!
# Sensitivity Parameter Bounds

Exact value at `d = 1`, monotonicity in the defective count `d`, universal lower and parametric
upper bounds for general monotone measurement functions, and tight polynomial bounds for
fractional-slope test functions.

## Main declarations

- `sensitivityParam_one`: exact formula `H(f) = 1 / (f 1 - f 0)²` at `d = 1`.
- `sensitivityParam_le_of_le`: anti-monotonicity `H(f, d₂) ≤ H(f, d₁)` for `1 ≤ d₁ ≤ d₂`.
- `inv_sq_gap_le_sensitivityParam`: universal lower bound `1 / (f d - f 0)² ≤ H(f)`.
- `sensitivityParam_le_of_mem_Ioc`: parametric upper bound in terms of `ξ ∈ (0, 1]`.
- `sensitivityParam_bound`: main upper and lower bounds `1 / (f d - f 0)² ≤ H(f)` and
  `H(f) ≤ 16 / (f d - f 0)² * (log₂(log₂ d) + 2)² * d` for `2 ≤ d`.
- `sensitivityParam_powerLinearTestFn_le` & `sensitivityParam_powerLinearTestFn_le_general`:
  `H(powerLinearTestFn d w) ≤ 3 * d ^ w` for `27 ≤ d ^ w` and `≤ 27 * d ^ w` for all `1 ≤ d`,
  `w ∈ [0, 1]`.

## Source correspondence

In `arXiv:2102.10256`:
- `main_results.tex:25` (Footnote 3): `sensitivityParam_one`.
- `main_results.tex:23-30`, and
  `lem_sensi_para.tex:1-130`: `inv_sq_gap_le_sensitivityParam`,
  `sensitivityParam_le_of_mem_Ioc`, `sensitivityParam_bound`.
- `main_results.tex:42-55`, and `\label{eq:linear-alpha:function}`:
  `sensitivityParam_powerLinearTestFn_le` and `sensitivityParam_powerLinearTestFn_le_general`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open Finset Real Set

/-! ### Exact `d = 1` evaluation, monotonicity in `d`, and universal lower bound -/

/-- Exact value of the sensitivity parameter at `d = 1` (Footnote 3). -/
theorem sensitivityParam_one {f : ℕ → ℝ} (hf_lt : f 0 < f 1) :
    sensitivityParam f 1 = 1 / (f 1 - f 0) ^ 2 := by
  refine le_antisymm ?_ ?_
  · have h := sensitivityParam_le_of_lt (d := 1) (L := 0) (U := 1) zero_lt_one le_rfl hf_lt
    have hβ : intervalBeta 1 0 1 = 1 := by simp [intervalBeta_def]
    rw [hβ] at h
    exact h.trans_eq (by simp [one_div, inv_pow])
  · have hp : sensitivityPairs 1 = {(0, 1)} := by
      ext ⟨L, U⟩
      rw [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hmem
        obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hL, hU⟩ := Finset.mem_product.mp hprod
        rw [Finset.mem_Iic] at hL hU
        omega
      · rintro ⟨rfl, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Iic.mpr (by omega : 0 ≤ 1), Finset.mem_Iic.mpr le_rfl⟩,
            zero_lt_one⟩
    have hne : (sensitivityPairs 1).Nonempty := ⟨(0, 1), by simp [hp]⟩
    rw [sensitivityParam_def, dite_eq_left hne]
    simp only [hp, Finset.sup'_singleton]
    have hterm : sensitivityInvTerm f 1 0 1 =
        (intervalBeta 1 0 1 * (f 1 - f 0) / (((1 : ℕ) : ℝ) - (0 : ℕ))) ^ 2 := rfl
    rw [hterm, intervalBeta_def]
    simp [one_div]

/-- The sensitivity parameter is non-increasing in the defective count `d`. -/
theorem sensitivityParam_le_of_le {f : ℕ → ℝ} {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≤ d₂)
    (hf_mono : Monotone f) (hf_lt : f 0 < f d₁) :
    sensitivityParam f d₂ ≤ sensitivityParam f d₁ := by
  obtain ⟨L, U, hLU, hUd₁, hfLU, hEq⟩ := exists_lt_sensitivityParam_eq hd₁ hf_mono hf_lt
  have hle := sensitivityParam_le_of_lt (d := d₂) hLU (le_trans hUd₁ hd₁₂) hfLU
  rw [hEq]
  have hβ₁ : 0 < intervalBeta d₁ L U := intervalBeta_pos hLU hUd₁
  have hβ_le : intervalBeta d₁ L U ≤ intervalBeta d₂ L U := by
    rw [intervalBeta_def, intervalBeta_def]
    refine min_le_min le_rfl (min_le_min le_rfl (Real.sqrt_le_sqrt ?_))
    have hsub : d₁ - U ≤ d₂ - U := Nat.sub_le_sub_right hd₁₂ U
    exact_mod_cast Nat.add_le_add_right hsub 1
  have hβ₂ : 0 < intervalBeta d₂ L U := lt_of_lt_of_le hβ₁ hβ_le
  have hinv : 1 / intervalBeta d₂ L U ≤ 1 / intervalBeta d₁ L U :=
    one_div_le_one_div_of_le hβ₁ hβ_le
  have hnum : 0 ≤ ((U : ℝ) - L) / (f U - f L) :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU.le)) (sub_pos.mpr hfLU).le
  refine hle.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hnum) ?_ 2)
  exact mul_le_mul_of_nonneg_right hinv hnum

/-- Universal lower bound `1 / (f d - f 0)² ≤ H(f)` for monotone `f` with `f 0 < f d`. -/
theorem inv_sq_gap_le_sensitivityParam {f : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hf_mono : Monotone f) (hf_lt : f 0 < f d) :
    1 / (f d - f 0) ^ 2 ≤ sensitivityParam f d := by
  obtain ⟨L, U, hLU, hUd, hfLU, hEq⟩ := exists_lt_sensitivityParam_eq hd hf_mono hf_lt
  rw [hEq]
  have hβ_pos : 0 < intervalBeta d L U := intervalBeta_pos hLU hUd
  have hβ_le : intervalBeta d L U ≤ (U : ℝ) - L := by
    rw [intervalBeta_def]; exact min_le_left _ _
  have h1_le : 1 ≤ 1 / intervalBeta d L U * ((U : ℝ) - L) := by
    rw [one_div, inv_mul_eq_div, one_le_div hβ_pos]; exact hβ_le
  have hf_gap_le : f U - f L ≤ f d - f 0 :=
    sub_le_sub (hf_mono hUd) (hf_mono (Nat.zero_le L))
  have hf_gap_pos : 0 < f U - f L := sub_pos.mpr hfLU
  have hstep : 1 / (f d - f 0) ≤ 1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L)) := by
    calc 1 / (f d - f 0) ≤ 1 / (f U - f L) :=
          one_div_le_one_div_of_le hf_gap_pos hf_gap_le
      _ = 1 * (1 / (f U - f L)) := (one_mul _).symm
      _ ≤ (1 / intervalBeta d L U * ((U : ℝ) - L)) * (1 / (f U - f L)) :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = 1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L)) := by ring
  calc 1 / (f d - f 0) ^ 2 = (1 / (f d - f 0)) ^ 2 := by rw [one_div, one_div, inv_pow]
    _ ≤ (1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hstep 2

/-! ### Parametric upper bound via dyadic-exponent sequence -/

private def seqK (ξ : ℝ) : ℕ := Nat.ceil (Real.logb 2 (1 / ξ) + 1)

private lemma one_le_seqK {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) : 1 ≤ seqK ξ := by
  have h1 : 1 ≤ 1 / ξ := one_le_one_div hξ.1 hξ.2
  have hlog : 0 ≤ Real.logb 2 (1 / ξ) := Real.logb_nonneg (by norm_num) h1
  exact Nat.one_le_ceil_iff.mpr (by linarith)

private lemma seqK_le_logb_add_two {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) :
    (seqK ξ : ℝ) ≤ Real.logb 2 (1 / ξ) + 2 := by
  have h1 : 1 ≤ 1 / ξ := one_le_one_div hξ.1 hξ.2
  have hlog : 0 ≤ Real.logb 2 (1 / ξ) := Real.logb_nonneg (by norm_num) h1
  have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.logb 2 (1 / ξ) + 1)
  dsimp [seqK]
  linarith

private lemma two_rpow_neg_seqK_le {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) :
    (2 : ℝ) ^ (-(seqK ξ : ℝ) + 1) ≤ ξ := by
  have hceil : Real.logb 2 (1 / ξ) + 1 ≤ (seqK ξ : ℝ) := Nat.le_ceil _
  have hlog_le : Real.logb 2 (1 / ξ) ≤ (seqK ξ : ℝ) - 1 := by linarith
  have hpow : 1 / ξ ≤ (2 : ℝ) ^ ((seqK ξ : ℝ) - 1) := by
    calc 1 / ξ = (2 : ℝ) ^ Real.logb 2 (1 / ξ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hξ.1)).symm
      _ ≤ (2 : ℝ) ^ ((seqK ξ : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
  have hneg : (2 : ℝ) ^ (-(seqK ξ : ℝ) + 1) = 1 / (2 : ℝ) ^ ((seqK ξ : ℝ) - 1) := by
    rw [show -(seqK ξ : ℝ) + 1 = -((seqK ξ : ℝ) - 1) by ring,
      Real.rpow_neg (by norm_num), one_div]
  rw [hneg]
  calc 1 / (2 : ℝ) ^ ((seqK ξ : ℝ) - 1) ≤ 1 / (1 / ξ) :=
        one_div_le_one_div_of_le (one_div_pos.mpr hξ.1) hpow
    _ = ξ := one_div_one_div ξ

private def seqReal (d i : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1))

private lemma seqReal_pos {d : ℕ} (hd : 2 ≤ d) (i : ℕ) : 0 < seqReal d i := by
  have hd0 : (0 : ℝ) < d := by positivity
  dsimp [seqReal]
  positivity

private lemma seqReal_le_half_d {d : ℕ} (hd : 2 ≤ d) (i : ℕ) : seqReal d i ≤ (d : ℝ) / 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hexp : 1 - (2 : ℝ) ^ (-(i : ℝ) + 1) ≤ 1 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(i : ℝ) + 1) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hrpow : (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) ≤ (d : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hd1 hexp
  dsimp [seqReal]
  linarith

private def approxSeq (d k i : ℕ) : ℕ :=
  if i ≤ k then Nat.floor (seqReal d i) else Nat.ceil ((d : ℝ) / 2)

private lemma floor_half_eq (d : ℕ) : Nat.floor ((d : ℝ) / 2) = d / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · have h1 : ((2 * (d / 2) : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.mul_div_le d 2)
    push_cast at h1
    linarith
  · have h2 : ((d : ℕ) : ℝ) < ((2 * (d / 2) + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at h2
    linarith

private lemma ceil_half_eq {d : ℕ} (hd : 1 ≤ d) : Nat.ceil ((d : ℝ) / 2) = (d + 1) / 2 := by
  have hne : (d + 1) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hne]
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ (d + 1) / 2)]
    have h1 : ((2 * ((d + 1) / 2) : ℕ) : ℝ) < ((d + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at h1
    linarith
  · have h2 : ((d : ℕ) : ℝ) ≤ ((2 * ((d + 1) / 2) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h2
    linarith

private lemma approxSeq_one {d k : ℕ} (hk : 1 ≤ k) : approxSeq d k 1 = 0 := by
  simp [approxSeq, hk, seqReal]
  norm_num

private lemma approxSeq_succ_top {d k : ℕ} (hd : 1 ≤ d) : approxSeq d k (k + 1) = (d + 1) / 2 := by
  have hnot : ¬ k + 1 ≤ k := by omega
  simp [approxSeq, hnot, ceil_half_eq hd]

private lemma approxSeq_le_half {d k i : ℕ} (hd : 2 ≤ d) (hik : i ≤ k) :
    approxSeq d k i ≤ d / 2 := by
  simp only [approxSeq, hik, ↓reduceIte]
  rw [← floor_half_eq d]
  exact Nat.floor_mono (seqReal_le_half_d hd i)

private lemma approxSeq_sum_le {d k i : ℕ} (hd : 2 ≤ d) (hik : i ≤ k) :
    approxSeq d k i + approxSeq d k (i + 1) ≤ d := by
  have hi : approxSeq d k i ≤ d / 2 := approxSeq_le_half hd hik
  have hsucc : approxSeq d k (i + 1) ≤ (d + 1) / 2 := by
    by_cases h1 : i + 1 ≤ k
    · exact le_trans (approxSeq_le_half hd h1) (by omega)
    · have heq : i + 1 = k + 1 := by omega
      rw [heq, approxSeq_succ_top (by omega)]
  omega

private lemma approxSeq_sq_div_le {d : ℕ} (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1)
    {i : ℕ} (hik : i ≤ seqK ξ) :
    ((approxSeq d (seqK ξ) (i + 1) : ℝ)) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1) ≤
      2 * (d : ℝ) ^ (1 + ξ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hden_pos : (0 : ℝ) < (approxSeq d (seqK ξ) i : ℝ) + 1 := by positivity
  have hden_ge : seqReal d i ≤ (approxSeq d (seqK ξ) i : ℝ) + 1 := by
    simp only [approxSeq, hik, ↓reduceIte]
    exact (Nat.lt_floor_add_one (seqReal d i)).le
  by_cases hilt : i + 1 ≤ seqK ξ
  · have hnum_le : (approxSeq d (seqK ξ) (i + 1) : ℝ) ≤ seqReal d (i + 1) := by
      simp only [approxSeq, hilt, ↓reduceIte]
      exact Nat.floor_le (seqReal_pos hd (i + 1)).le
    have hstep1 :
        ((approxSeq d (seqK ξ) (i + 1) : ℝ)) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1) ≤
          (seqReal d (i + 1)) ^ 2 / seqReal d i := by
      calc ((approxSeq d (seqK ξ) (i + 1) : ℝ)) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1)
          ≤ (seqReal d (i + 1)) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hnum_le 2) hden_pos.le
        _ ≤ (seqReal d (i + 1)) ^ 2 / seqReal d i :=
            div_le_div_of_nonneg_left (sq_nonneg _) (seqReal_pos hd i) hden_ge
    have hexp_eq :
        2 * (1 - (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) + 1)) =
          1 + (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) := by
      have h2 : (2 : ℝ) ^ (-(i : ℝ) + 1) = 2 * (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) + 1) := by
        have hidx : -(i : ℝ) + 1 = (-((i + 1 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
        rw [hidx, Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      linarith
    have hratio_eq : (seqReal d (i + 1)) ^ 2 / seqReal d i = (d : ℝ) / 2 := by
      dsimp [seqReal]
      have hsq : ((d : ℝ) ^ (1 - (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) + 1))) ^ 2 =
          (d : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) := by
        rw [← Real.rpow_natCast ((d : ℝ) ^ _) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat,
          mul_comm, hexp_eq, Real.rpow_add hd_pos, Real.rpow_one]
      have hr_ne : (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hd_pos _).ne'
      calc ((1 / 2 : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) + 1))) ^ 2 /
              ((1 / 2 : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)))
          = (1 / 4 : ℝ) * ((d : ℝ) ^ (1 - (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ) + 1))) ^ 2 /
              ((1 / 2 : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1))) := by ring
        _ = (1 / 4 : ℝ) * ((d : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1))) /
              ((1 / 2 : ℝ) * (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1))) := by rw [hsq]
        _ = (d : ℝ) / 2 := by field_simp [hr_ne]; ring
    have hd_le_rpow : (d : ℝ) ≤ (d : ℝ) ^ (1 + ξ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hd1 (by linarith [hξ.1] : (1 : ℝ) ≤ 1 + ξ)
    linarith
  · have heq : i + 1 = seqK ξ + 1 := by omega
    have hnum_le : (approxSeq d (seqK ξ) (i + 1) : ℝ) ≤ d := by
      rw [heq, approxSeq_succ_top (by omega)]
      have hdiv : (d + 1) / 2 ≤ d := by omega
      exact_mod_cast hdiv
    have hstep1 :
        ((approxSeq d (seqK ξ) (i + 1) : ℝ)) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1) ≤
          (d : ℝ) ^ 2 / seqReal d i := by
      calc ((approxSeq d (seqK ξ) (i + 1) : ℝ)) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1)
          ≤ (d : ℝ) ^ 2 / ((approxSeq d (seqK ξ) i : ℝ) + 1) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hnum_le 2) hden_pos.le
        _ ≤ (d : ℝ) ^ 2 / seqReal d i :=
            div_le_div_of_nonneg_left (sq_nonneg _) (seqReal_pos hd i) hden_ge
    have hdsq : (d : ℝ) ^ 2 / seqReal d i = 2 * (d : ℝ) ^ (1 + (2 : ℝ) ^ (-(i : ℝ) + 1)) := by
      dsimp [seqReal]
      have hsplit : (d : ℝ) ^ 2 =
          (d : ℝ) ^ (1 + (2 : ℝ) ^ (-(i : ℝ) + 1)) *
            (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) := by
        rw [← Real.rpow_add hd_pos]
        have htwo : (1 + (2 : ℝ) ^ (-(i : ℝ) + 1)) + (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) = 2 := by ring
        rw [htwo, Real.rpow_two]
      have hr_ne : (d : ℝ) ^ (1 - (2 : ℝ) ^ (-(i : ℝ) + 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos hd_pos _).ne'
      rw [hsplit]
      field_simp [hr_ne]
    have hi_eq : i = seqK ξ := by omega
    have hexp_le : 1 + (2 : ℝ) ^ (-(i : ℝ) + 1) ≤ 1 + ξ := by
      rw [hi_eq]; linarith [two_rpow_neg_seqK_le hξ]
    have hrpow_le : (d : ℝ) ^ (1 + (2 : ℝ) ^ (-(i : ℝ) + 1)) ≤ (d : ℝ) ^ (1 + ξ) :=
      Real.rpow_le_rpow_of_exponent_le hd1 hexp_le
    linarith

private lemma exists_interval_gap {s : ℕ → ℕ} {g : ℕ → ℝ} {k : ℕ} {δ : ℝ}
    (hk : 1 ≤ k) (hδ : δ / 2 ≤ g (s (k + 1)) - g (s 1)) :
    ∃ i ∈ Finset.Ico 1 (k + 1), δ / (2 * (k : ℝ)) ≤ g (s (i + 1)) - g (s i) := by
  have htel : ∀ m : ℕ, ∑ i ∈ Finset.Ico 1 (m + 1), (g (s (i + 1)) - g (s i)) =
      g (s (m + 1)) - g (s 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih]
      ring
  by_contra hno
  push Not at hno
  have hne : (Finset.Ico 1 (k + 1)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_lt : ∑ i ∈ Finset.Ico 1 (k + 1), (g (s (i + 1)) - g (s i)) <
      ∑ _i ∈ Finset.Ico 1 (k + 1), δ / (2 * (k : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [htel k, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_lt
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs : (k : ℝ) * (δ / (2 * (k : ℝ))) = δ / 2 := by field_simp [hk_ne]
  linarith

private lemma sensitivityParam_le_of_interval {f : ℕ → ℝ} {d L U m : ℕ} {ξ : ℝ}
    (hf_lt : f 0 < f d) (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) (hLU : L < U) (hUd : U ≤ d)
    (hmL : m ≤ L) (hmdU : m ≤ d - U)
    (hratio : ((U : ℝ) - L) ^ 2 / ((m : ℝ) + 1) ≤ 2 * (d : ℝ) ^ (1 + ξ))
    (hgap : (f d - f 0) / (2 * (seqK ξ : ℝ)) ≤ f U - f L) :
    sensitivityParam f d ≤
      8 / (f d - f 0) ^ 2 * (Real.logb 2 (1 / ξ) + 2) ^ 2 * (d : ℝ) ^ (1 + ξ) := by
  have hk1 : 1 ≤ seqK ξ := one_le_seqK hξ
  have hk_pos : (0 : ℝ) < seqK ξ := Nat.cast_pos.mpr hk1
  have hfgap_pos : 0 < f d - f 0 := sub_pos.mpr hf_lt
  have hfLU_pos : 0 < f U - f L := lt_of_lt_of_le (by positivity) hgap
  have hm_pos : (0 : ℝ) < min ((U : ℝ) - L) (Real.sqrt ((m : ℝ) + 1)) :=
    lt_min (sub_pos.mpr (Nat.cast_lt.mpr hLU)) (Real.sqrt_pos.mpr (by positivity))
  have hm_le_β : min ((U : ℝ) - L) (Real.sqrt ((m : ℝ) + 1)) ≤ intervalBeta d L U := by
    rw [intervalBeta_def]
    refine min_le_min le_rfl (le_min (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_))
    · exact_mod_cast Nat.add_le_add_right hmL 1
    · exact_mod_cast Nat.add_le_add_right hmdU 1
  have hUL_pos : (0 : ℝ) < (U : ℝ) - L := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hquot_le : ((U : ℝ) - L) / intervalBeta d L U ≤
      ((U : ℝ) - L) / min ((U : ℝ) - L) (Real.sqrt ((m : ℝ) + 1)) :=
    div_le_div_of_nonneg_left hUL_pos.le hm_pos hm_le_β
  have hterm1 : (((U : ℝ) - L) / intervalBeta d L U) ^ 2 ≤ 2 * (d : ℝ) ^ (1 + ξ) := by
    refine (pow_le_pow_left₀ (div_nonneg hUL_pos.le (intervalBeta_pos hLU hUd).le)
      hquot_le 2).trans ?_
    by_cases hmin : (U : ℝ) - L ≤ Real.sqrt ((m : ℝ) + 1)
    · rw [min_eq_left hmin, div_self hUL_pos.ne', one_pow]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have hrpow1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 + ξ) :=
        Real.one_le_rpow hd1 (by linarith [hξ.1])
      linarith
    · push Not at hmin
      rw [min_eq_right hmin.le, div_pow, Real.sq_sqrt (by positivity)]
      exact hratio
  have hterm2 : (1 / (f U - f L)) ^ 2 ≤ 4 * (Real.logb 2 (1 / ξ) + 2) ^ 2 / (f d - f 0) ^ 2 := by
    have hinv : 1 / (f U - f L) ≤ 2 * (seqK ξ : ℝ) / (f d - f 0) := by
      rw [div_le_div_iff₀ hfLU_pos hfgap_pos]
      have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ 2 * (seqK ξ : ℝ))
      have hcancel : 2 * (seqK ξ : ℝ) * ((f d - f 0) / (2 * (seqK ξ : ℝ))) = f d - f 0 := by
        field_simp [hk_pos.ne']
      linarith
    calc (1 / (f U - f L)) ^ 2 ≤ (2 * (seqK ξ : ℝ) / (f d - f 0)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv 2
      _ = 4 * (seqK ξ : ℝ) ^ 2 / (f d - f 0) ^ 2 := by
          rw [div_pow, mul_pow]; norm_num
      _ ≤ 4 * (Real.logb 2 (1 / ξ) + 2) ^ 2 / (f d - f 0) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hk_pos.le (seqK_le_logb_add_two hξ) 2) (by norm_num)
  have hmain := sensitivityParam_le_of_lt (d := d) hLU hUd (sub_pos.mp hfLU_pos)
  have hprod : (1 / intervalBeta d L U * (((U : ℝ) - L) / (f U - f L))) ^ 2 =
      (((U : ℝ) - L) / intervalBeta d L U) ^ 2 * (1 / (f U - f L)) ^ 2 := by ring
  rw [hprod] at hmain
  calc sensitivityParam f d
      ≤ (((U : ℝ) - L) / intervalBeta d L U) ^ 2 * (1 / (f U - f L)) ^ 2 := hmain
    _ ≤ (2 * (d : ℝ) ^ (1 + ξ)) *
          (4 * (Real.logb 2 (1 / ξ) + 2) ^ 2 / (f d - f 0) ^ 2) :=
        mul_le_mul hterm1 hterm2 (sq_nonneg _) (by positivity)
    _ = 8 / (f d - f 0) ^ 2 * (Real.logb 2 (1 / ξ) + 2) ^ 2 * (d : ℝ) ^ (1 + ξ) := by ring

/-- Parametric upper bound on `H(f)` for `2 ≤ d` and `ξ ∈ (0, 1]` (Lemma `lem:sensi:para:bound`). -/
theorem sensitivityParam_le_of_mem_Ioc {f : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hf_mono : Monotone f) (hf_lt : f 0 < f d) {ξ : ℝ} (hξ : ξ ∈ Set.Ioc (0 : ℝ) 1) :
    sensitivityParam f d ≤
      8 / (f d - f 0) ^ 2 * (Real.logb 2 (1 / ξ) + 2) ^ 2 * (d : ℝ) ^ (1 + ξ) := by
  let k := seqK ξ
  let s := approxSeq d k
  have hk1 : 1 ≤ k := one_le_seqK hξ
  have hs1 : s 1 = 0 := approxSeq_one hk1
  have hsk : s (k + 1) = (d + 1) / 2 := approxSeq_succ_top (by omega)
  by_cases hcase : f 0 + (f d - f 0) / 2 ≤ f ((d + 1) / 2)
  · have hδ : (f d - f 0) / 2 ≤ f (s (k + 1)) - f (s 1) := by
      rw [hs1, hsk]; linarith
    obtain ⟨i, hi_mem, hi_gap⟩ := exists_interval_gap (s := s) (g := f) hk1 hδ
    rw [Finset.mem_Ico] at hi_mem
    have hgap_pos : 0 < f (s (i + 1)) - f (s i) := by
      have : 0 < (f d - f 0) / (2 * (k : ℝ)) := by
        have := sub_pos.mpr hf_lt; positivity
      linarith
    have hsi_lt : s i < s (i + 1) := by
      by_contra hle; push Not at hle
      have := hf_mono hle; linarith
    have hsum_le : s i + s (i + 1) ≤ d := approxSeq_sum_le hd (by omega)
    have hsq := approxSeq_sq_div_le hd hξ (i := i) (by omega)
    have hratio : ((s (i + 1) : ℝ) - s i) ^ 2 / ((s i : ℝ) + 1) ≤ 2 * (d : ℝ) ^ (1 + ξ) := by
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hsq
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr hsi_lt.le))
        (sub_le_self _ (Nat.cast_nonneg _)) 2
    exact sensitivityParam_le_of_interval hf_lt hξ hsi_lt (by omega) le_rfl
      (Nat.le_sub_of_add_le hsum_le) hratio hi_gap
  · push Not at hcase
    let fbar : ℕ → ℝ := fun x ↦ 1 - f (d - x)
    have hmid_le : d - (d + 1) / 2 ≤ d - d / 2 := by omega
    have hsub_half : d - d / 2 = (d + 1) / 2 := by omega
    have hδ : (f d - f 0) / 2 ≤ fbar (s (k + 1)) - fbar (s 1) := by
      dsimp [fbar]
      rw [hs1, hsk, Nat.sub_zero]
      have hmono_mid : f (d - (d + 1) / 2) ≤ f ((d + 1) / 2) := by
        simpa [hsub_half] using hf_mono hmid_le
      linarith
    obtain ⟨i, hi_mem, hi_gap⟩ := exists_interval_gap (s := s) (g := fbar) hk1 hδ
    rw [Finset.mem_Ico] at hi_mem
    have hi_gap' : (f d - f 0) / (2 * (k : ℝ)) ≤ f (d - s i) - f (d - s (i + 1)) := by
      dsimp [fbar] at hi_gap; linarith
    have hgap_pos : 0 < f (d - s i) - f (d - s (i + 1)) := by
      have : 0 < (f d - f 0) / (2 * (k : ℝ)) := by
        have := sub_pos.mpr hf_lt; positivity
      linarith
    have hsum_le : s i + s (i + 1) ≤ d := approxSeq_sum_le hd (by omega)
    have hsi_lt : s i < s (i + 1) := by
      by_contra hle; push Not at hle
      have : d - s i ≤ d - s (i + 1) := by omega
      have := hf_mono this; linarith
    have hLU : d - s (i + 1) < d - s i := by omega
    have hUd : d - s i ≤ d := by omega
    have hmdU : s i ≤ d - (d - s i) := by
      rw [Nat.sub_sub_self (by omega : s i ≤ d)]
    have hsq := approxSeq_sq_div_le hd hξ (i := i) (by omega)
    have hratio : (((d - s i : ℕ) : ℝ) - (d - s (i + 1) : ℕ)) ^ 2 /
        ((s i : ℝ) + 1) ≤ 2 * (d : ℝ) ^ (1 + ξ) := by
      have hdiff_eq : ((d - s i : ℕ) : ℝ) - (d - s (i + 1) : ℕ) = (s (i + 1) : ℝ) - s i := by
        have h1 : s i ≤ d := by omega
        have h2 : s (i + 1) ≤ d := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2]; ring
      rw [hdiff_eq]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hsq
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Nat.cast_le.mpr hsi_lt.le))
        (sub_le_self _ (Nat.cast_nonneg _)) 2
    exact sensitivityParam_le_of_interval hf_lt hξ hLU hUd
      (Nat.le_sub_of_add_le hsum_le) hmdU hratio hi_gap'

/-- Main lower and upper bounds on the sensitivity parameter `H(f)` for `2 ≤ d`
(Lemma `lem:sensi:para:bound`). -/
theorem sensitivityParam_bound {f : ℕ → ℝ} {d : ℕ} (hd : 2 ≤ d)
    (hf_mono : Monotone f) (hf_lt : f 0 < f d) :
    1 / (f d - f 0) ^ 2 ≤ sensitivityParam f d ∧
      sensitivityParam f d ≤
        16 / (f d - f 0) ^ 2 * (Real.logb 2 (Real.logb 2 d) + 2) ^ 2 * d := by
  refine ⟨inv_sq_gap_le_sensitivityParam (by omega) hf_mono hf_lt, ?_⟩
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) < d := by linarith
  have hlog_ge : 1 ≤ Real.logb 2 d := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2
  have hlog_pos : 0 < Real.logb 2 d := by linarith
  let ξ : ℝ := 1 / Real.logb 2 d
  have hξ : ξ ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_div_pos.mpr hlog_pos, (div_le_one hlog_pos).mpr hlog_ge⟩
  have hbound := sensitivityParam_le_of_mem_Ioc hd hf_mono hf_lt hξ
  have hinv_ξ : 1 / ξ = Real.logb 2 d := one_div_one_div _
  have hrpow_ξ : (d : ℝ) ^ (1 + ξ) = (d : ℝ) * 2 := by
    have hξ_log : ξ = Real.logb (d : ℝ) 2 := by
      dsimp [ξ]
      rw [Real.logb, Real.logb, one_div_div]
    rw [Real.rpow_add hd_pos, Real.rpow_one, hξ_log,
      Real.rpow_logb hd_pos hd1.ne' (by norm_num : (0 : ℝ) < 2)]
  rw [hinv_ξ, hrpow_ξ] at hbound
  calc sensitivityParam f d
      ≤ 8 / (f d - f 0) ^ 2 * (Real.logb 2 (Real.logb 2 d) + 2) ^ 2 * ((d : ℝ) * 2) := hbound
    _ = 16 / (f d - f 0) ^ 2 * (Real.logb 2 (Real.logb 2 d) + 2) ^ 2 * d := by ring

/-! ### Fractional-slope power-linear test functions (Example `ex:dwf`, Remark `remark:ub`) -/

/-- Tight upper bound `H(powerLinearTestFn d w) ≤ 3 * d ^ w` for `w ∈ (0, 1]` and `27 ≤ d ^ w`
(Example `ex:dwf`). -/
theorem sensitivityParam_powerLinearTestFn_le {d : ℕ} {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1)
    (hdw : 27 ≤ (d : ℝ) ^ w) :
    sensitivityParam (powerLinearTestFn d w) d ≤ 3 * (d : ℝ) ^ w := by
  let M : ℝ := (d : ℝ) ^ w
  have hd_gt_one : (1 : ℝ) < d := by
    by_contra hle; push Not at hle
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hM1 : M ≤ 1 := Real.rpow_le_one hd_nonneg hle hw.1.le
    linarith
  have hM_le_d : M ≤ d := by
    simpa [M] using Real.rpow_le_rpow_of_exponent_le hd_gt_one.le hw.2
  let L : ℕ := Nat.floor (M / 3)
  let U : ℕ := Nat.ceil (2 * M / 3)
  have hL_le : (L : ℝ) ≤ M / 3 := Nat.floor_le (by positivity)
  have hL_gt : M / 3 - 1 < (L : ℝ) := Nat.sub_one_lt_floor (M / 3)
  have hU_ge : 2 * M / 3 ≤ (U : ℝ) := Nat.le_ceil (2 * M / 3)
  have hU_lt : (U : ℝ) < 2 * M / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hU_le_M : (U : ℝ) ≤ M := by linarith
  have hU_le_d : U ≤ d := Nat.cast_le.mp (hU_le_M.trans hM_le_d)
  have hLU_real : M / 3 ≤ (U : ℝ) - L := by linarith
  have hLU : L < U := Nat.cast_lt.mp (by linarith : (L : ℝ) < U)
  have hfL : powerLinearTestFn d w L = (L : ℝ) / M :=
    powerLinearTestFn_of_le (le_trans (by linarith) hU_le_M)
  have hfU : powerLinearTestFn d w U = (U : ℝ) / M := powerLinearTestFn_of_le hU_le_M
  have hf_diff : powerLinearTestFn d w U - powerLinearTestFn d w L = ((U : ℝ) - L) / M := by
    rw [hfU, hfL]
    ring
  have hf_lt : powerLinearTestFn d w L < powerLinearTestFn d w U := by
    rw [← sub_pos, hf_diff]
    exact div_pos (by linarith) (by positivity)
  have hβ_pos : 0 < intervalBeta d L U := intervalBeta_pos hLU hU_le_d
  have hβ_sq : M / 3 ≤ (intervalBeta d L U) ^ 2 := by
    rw [intervalBeta_def]
    by_cases h1 : (U : ℝ) - L ≤ min (Real.sqrt ((L : ℝ) + 1)) (Real.sqrt ((d - U : ℕ) + 1))
    · rw [min_eq_left h1]
      nlinarith
    · push Not at h1
      rw [min_eq_right h1.le]
      by_cases h2 : Real.sqrt ((L : ℝ) + 1) ≤ Real.sqrt ((d - U : ℕ) + 1)
      · rw [min_eq_left h2, Real.sq_sqrt (by positivity)]
        linarith
      · push Not at h2
        rw [min_eq_right h2.le, Real.sq_sqrt (by positivity), Nat.cast_sub hU_le_d]
        linarith
  have hmain := sensitivityParam_le_of_lt (d := d) hLU hU_le_d hf_lt
  have hUL_ne : (U : ℝ) - L ≠ 0 := (by linarith : (0 : ℝ) < (U : ℝ) - L).ne'
  have hM_ne : M ≠ 0 := (by positivity : 0 < M).ne'
  have hβ_ne : intervalBeta d L U ≠ 0 := hβ_pos.ne'
  have hquot : 1 / intervalBeta d L U * (((U : ℝ) - L) / (powerLinearTestFn d w U -
      powerLinearTestFn d w L)) = M / intervalBeta d L U := by
    rw [hf_diff]; field_simp [hUL_ne, hM_ne, hβ_ne]
  rw [hquot] at hmain
  calc sensitivityParam (powerLinearTestFn d w) d
      ≤ (M / intervalBeta d L U) ^ 2 := hmain
    _ = M ^ 2 / (intervalBeta d L U) ^ 2 := div_pow _ _ _
    _ ≤ M ^ 2 / (M / 3) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hβ_sq
    _ = 3 * M := by field_simp [hM_ne]

/-- General polynomial bound `H(powerLinearTestFn d w) ≤ 27 * d ^ w` for all `1 ≤ d` and
`w ∈ [0, 1]` (Example `ex:dwf`). -/
theorem sensitivityParam_powerLinearTestFn_le_general {d : ℕ} {w : ℝ} (hd : 1 ≤ d)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    sensitivityParam (powerLinearTestFn d w) d ≤ 27 * (d : ℝ) ^ w := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hM_ge_one : 1 ≤ (d : ℝ) ^ w := Real.one_le_rpow hd1 hw.1
  by_cases h27 : 27 ≤ (d : ℝ) ^ w
  · have hw_pos : 0 < w := by
      by_contra hle; push Not at hle
      have hw0 : w = 0 := le_antisymm hle hw.1
      rw [hw0, Real.rpow_zero] at h27
      linarith
    exact (sensitivityParam_powerLinearTestFn_le ⟨hw_pos, hw.2⟩ h27).trans (by linarith)
  · push Not at h27
    have hf0 : powerLinearTestFn d w 0 = 0 := by
      rw [powerLinearTestFn_of_le (by simp; linarith)]; simp
    have hf1 : powerLinearTestFn d w 1 = 1 / (d : ℝ) ^ w := by
      simpa using powerLinearTestFn_of_le (x := 1) (by simpa using hM_ge_one)
    have hf_lt : powerLinearTestFn d w 0 < powerLinearTestFn d w 1 := by
      rw [hf0, hf1]; positivity
    have hmain := sensitivityParam_le_of_lt (d := d) (L := 0) (U := 1) zero_lt_one hd hf_lt
    have hβ1 : intervalBeta d 0 1 = 1 := by simp [intervalBeta_def]
    rw [hβ1, hf0, hf1] at hmain
    have hM_ne : (d : ℝ) ^ w ≠ 0 := (by positivity : (0 : ℝ) < (d : ℝ) ^ w).ne'
    have hsimp : (1 / 1 * ((((1 : ℕ) : ℝ) - (0 : ℕ)) / (1 / (d : ℝ) ^ w - 0))) ^ 2 =
        ((d : ℝ) ^ w) ^ 2 := by
      push_cast
      field_simp [hM_ne]
      ring
    exact (hmain.trans_eq hsimp).trans (by
      calc ((d : ℝ) ^ w) ^ 2 = (d : ℝ) ^ w * (d : ℝ) ^ w := sq _
        _ ≤ 27 * (d : ℝ) ^ w := mul_le_mul_of_nonneg_right h27.le (by positivity))

end Papers.arxiv_2102_10256
