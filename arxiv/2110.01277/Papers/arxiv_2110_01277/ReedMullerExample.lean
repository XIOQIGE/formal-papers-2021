module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Alizadeh, S. P. Glasby, Cheryl E.
   Praeger, "Sequences of linear codes where the rate times distance grows rapidly",
   arXiv:2110.01277 (v1), https://arxiv.org/abs/2110.01277. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2110_01277.CodeSequence

import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Reed–Muller Code Example

This module formalizes the binary Reed–Muller code analysis from Section 2 (`arXiv:2110.01277v1`),
computing the dimension and `rateTimesDist` invariant of binary Reed–Muller codes
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` for `r ≤ m`, specializing to the balanced subsequence
`RM(2 * r + 1, r)` where `rateTimesDist = 2 ^ r = √k_r = O(√n_r)` (alongside `rateTimesDist =
O(√k_r)` for `seqCode`), and establishing the asymptotic equivalence and logarithmic rewriting for
the subsequence `RM(m, m / 3 + 1)`.

## Main declarations

* `Papers.arxiv_2110_01277.finrank_reedMullerCode_zmod_two`: dimension
  `∑ j ∈ Finset.range (r + 1), m.choose j` of `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` for
  `r ≤ m`.
* `Papers.arxiv_2110_01277.rateTimesDist_reedMullerCode_zmod_two`: explicit formula
  `2 ^ (-r) * ∑ j ∈ Finset.range (r + 1), m.choose j` for `rateTimesDist` when `r ≤ m`.
* `Papers.arxiv_2110_01277.reedMuller_balanced_params`,
  `Papers.arxiv_2110_01277.rateTimesDist_reedMuller_balanced`,
  `Papers.arxiv_2110_01277.rateTimesDist_reedMuller_balanced_isBigO`, and
  `Papers.arxiv_2110_01277.rateTimesDist_seqCode_isBigO_sqrt_finrank`: parameters
  `[2 ^ (2 * r + 1), 2 ^ (2 * r), 2 ^ (r + 1)]` and `O(√k_r)` / `O(√n_r)` growth bounds.
* `Papers.arxiv_2110_01277.reedMuller_third_asymptotic`,
  `Papers.arxiv_2110_01277.reedMuller_third_rhs_eq`, and
  `Papers.arxiv_2110_01277.reedMuller_third_isBigO`: asymptotic equivalence
  `rateTimesDist (RM(m, m / 3 + 1)) ~ (3 / √(π * m)) * (3 / 2) ^ m` and its rewriting in terms of
  `n_m = 2 ^ m` and `Real.logb 2 (3 / 2)`.

## Source correspondence

* Section 2, `Example \ref{E:RM}` (`main.tex:212-222`, `arXiv:2110.01277v1`):
  - `main.tex:213`: `finrank_reedMullerCode_zmod_two`,
    `TauCeti.hammingMinDist_reedMullerCode_zmod_two`
  - `main.tex:214`: `rateTimesDist_reedMullerCode_zmod_two`
  - `main.tex:214-216`: `reedMuller_balanced_params`, `rateTimesDist_reedMuller_balanced`,
    `rateTimesDist_reedMuller_balanced_isBigO`, `rateTimesDist_seqCode_isBigO_sqrt_finrank`
  - `main.tex:218-222`: `reedMuller_third_asymptotic`, `reedMuller_third_rhs_eq`,
    `reedMuller_third_isBigO`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01277

open Asymptotics Filter TauCeti
open scoped Nat Topology

section Parameters

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private noncomputable def reedMullerPlotkinEquiv (r m : ℕ) :
    TauCeti.reedMullerCode (ZMod 2) ((r + 1 : ℕ) : ℤ) (m + 1) ≃ₗ[ZMod 2]
      (TauCeti.reedMullerCode (ZMod 2) ((r + 1 : ℕ) : ℤ) m ×
        TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) where
  toFun f :=
    ⟨⟨TauCeti.rmSplit₀ f.1,
        ((TauCeti.mem_reedMullerCode_succ_iff ((r + 1 : ℕ) : ℤ) f.1).mp f.2).1⟩,
      ⟨TauCeti.rmSplit₀ f.1 + TauCeti.rmSplit₁ f.1, by
        have hmem := ((TauCeti.mem_reedMullerCode_succ_iff ((r + 1 : ℕ) : ℤ) f.1).mp f.2).2
        simpa [Nat.cast_add, Nat.cast_one] using hmem⟩⟩
  map_add' f g := by
    ext x
    · simp [Pi.add_apply]
    · simp [Pi.add_apply]
      ring
  map_smul' c f := by
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · ext x <;> simp
    · ext x <;> simp
  invFun p :=
    ⟨fun x ↦ p.1.1 (Fin.tail x) + x 0 * p.2.1 (Fin.tail x), by
      have h0 : TauCeti.rmSplit₀ (fun x ↦ p.1.1 (Fin.tail x) + x 0 * p.2.1 (Fin.tail x)) =
          p.1.1 := by
        ext y
        simp [TauCeti.rmSplit₀_apply]
      have h01 : TauCeti.rmSplit₀ (fun x ↦ p.1.1 (Fin.tail x) + x 0 * p.2.1 (Fin.tail x)) +
          TauCeti.rmSplit₁ (fun x ↦ p.1.1 (Fin.tail x) + x 0 * p.2.1 (Fin.tail x)) = p.2.1 := by
        ext y
        simp only [Pi.add_apply, TauCeti.rmSplit₀_apply, TauCeti.rmSplit₁_apply, Fin.cons_zero,
          zero_mul, add_zero, one_mul, Fin.tail_cons]
        rw [← add_assoc, zmod_two_add_self, zero_add]
      refine (TauCeti.mem_reedMullerCode_succ_iff ((r + 1 : ℕ) : ℤ) _).mpr ⟨?_, ?_⟩
      · rw [h0]
        exact p.1.2
      · rw [h01]
        simp [Nat.cast_add, Nat.cast_one]⟩
  left_inv f := by
    ext x
    have hx := Fin.cons_self_tail x
    rcases zmod_two_eq_zero_or_one (x 0) with h0 | h1
    · conv_rhs => rw [← hx, h0]
      simp [h0, TauCeti.rmSplit₀_apply]
    · conv_rhs => rw [← hx, h1]
      simp only [h1, TauCeti.rmSplit₀_apply, TauCeti.rmSplit₁_apply, Pi.add_apply, one_mul]
      rw [← add_assoc, zmod_two_add_self, zero_add]
  right_inv p := by
    ext x
    · simp [TauCeti.rmSplit₀_apply]
    · simp only [Pi.add_apply, TauCeti.rmSplit₀_apply, TauCeti.rmSplit₁_apply, Fin.cons_zero,
        zero_mul, add_zero, one_mul, Fin.tail_cons]
      rw [← add_assoc, zmod_two_add_self, zero_add]

/-- Dimension of the binary Reed–Muller code `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` for
`r ≤ m`, equal to `∑ j ∈ Finset.range (r + 1), m.choose j`. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) (hrm : r ≤ m) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ j ∈ Finset.range (r + 1), m.choose j := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    rw [Nat.cast_zero, TauCeti.reedMullerCode_eq_top_of_le (ZMod 2) (by simp), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp
  | succ m ih =>
    by_cases htop : r = m + 1
    · subst htop
      rw [TauCeti.reedMullerCode_eq_top_of_le (ZMod 2) (by simp [ZMod.card]), finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Nat.sum_range_choose]
    · have hrm' : r ≤ m := by omega
      rcases r with _ | r'
      · rw [Nat.cast_zero, TauCeti.finrank_reedMullerCode, ZMod.card]
        have hfilt : (TauCeti.reducedExponents 2 (m + 1)).filter
            (fun i ↦ (∑ j, i j : ℤ) ≤ 0) = {0} := by
          ext i
          simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff, Finset.mem_singleton,
            funext_iff, Pi.zero_apply]
          constructor
          · rintro ⟨_, hsum⟩ j
            have hj_le : (i j : ℤ) ≤ ∑ k : Fin (m + 1), (i k : ℤ) :=
              Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
            have hj0 : (i j : ℤ) = 0 := by omega
            exact_mod_cast hj0
          · intro hi
            simp [hi]
        rw [hfilt, Finset.card_singleton, Finset.range_one, Finset.sum_singleton,
          Nat.choose_zero_right]
      · rw [LinearEquiv.finrank_eq (reedMullerPlotkinEquiv r' m), Module.finrank_prod,
          ih (r' + 1) hrm', ih r' (by omega)]
        rw [Finset.sum_range_succ' (fun j ↦ (m + 1).choose j) (r' + 1), Nat.choose_zero_right]
        simp_rw [Nat.choose_succ_succ', Finset.sum_add_distrib]
        rw [show r' + (1 + 1) = (r' + 1) + 1 by ring,
          Finset.sum_range_succ' (fun j ↦ m.choose j) (r' + 1), Nat.choose_zero_right]
        ring

/-- For `r ≤ m`, the rate-times-distance quantity `rateTimesDist` of the binary Reed–Muller code
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` equals
`(2 : ℝ) ^ (-(r : ℤ)) * ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)`. -/
theorem rateTimesDist_reedMullerCode_zmod_two (r m : ℕ) (hrm : r ≤ m) :
    ((rateTimesDist (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) : ℚ) : ℝ) =
      (2 : ℝ) ^ (-(r : ℤ)) * ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) := by
  rw [cast_rateTimesDist, finrank_reedMullerCode_zmod_two r m hrm,
    TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast
  have hpow : (2 : ℝ) ^ (m - r) / (2 : ℝ) ^ m = (2 : ℝ) ^ (-(r : ℤ)) := by
    have hm : m = (m - r) + r := (Nat.sub_add_cancel hrm).symm
    conv_lhs => rhs; rw [hm, pow_add]
    rw [div_mul_cancel_left₀ (by positivity), zpow_neg, zpow_natCast, inv_eq_one_div]
  rw [mul_div_assoc, hpow, mul_comm]

/-- Parameters `[2 ^ (2 * r + 1), 2 ^ (2 * r), 2 ^ (r + 1)]` of the balanced binary Reed–Muller
subsequence `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1)`. -/
theorem reedMuller_balanced_params (r : ℕ) :
    Fintype.card (Fin (2 * r + 1) → ZMod 2) = 2 ^ (2 * r + 1) ∧
      Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1)) =
        2 ^ (2 * r) ∧
      Set.hammingMinDist
          (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1) :
            Set ((Fin (2 * r + 1) → ZMod 2) → ZMod 2)) = 2 ^ (r + 1) := by
  have hrm : r ≤ 2 * r + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [ZMod.card]
  · rw [finrank_reedMullerCode_zmod_two r (2 * r + 1) hrm, Nat.sum_range_choose_halfway]
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
  · rw [TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm]
    congr 1
    omega

/-- For the balanced binary Reed–Muller code `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1)`,
`rateTimesDist` equals `2 ^ r = Real.sqrt (finrank)`. -/
theorem rateTimesDist_reedMuller_balanced (r : ℕ) :
    ((rateTimesDist (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1)) : ℚ) : ℝ) =
        (2 : ℝ) ^ r ∧
      (2 : ℝ) ^ r =
        Real.sqrt
          (Module.finrank (ZMod 2)
            (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1)) : ℝ) := by
  rcases reedMuller_balanced_params r with ⟨hlen, hdim, hdist⟩
  constructor
  · rw [cast_rateTimesDist, hlen, hdim, hdist]
    push_cast
    have hexp : (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hexp, mul_div_cancel_right₀ _ (by positivity)]
  · rw [hdim]
    push_cast
    rw [show (2 : ℝ) ^ (2 * r) = ((2 : ℝ) ^ r) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]

/-- For the balanced binary Reed–Muller subsequence, `rateTimesDist` is `O(√n_r)` where
`n_r = 2 ^ (2 * r + 1)` is the code length. -/
theorem rateTimesDist_reedMuller_balanced_isBigO :
    (fun r : ℕ ↦
      ((rateTimesDist (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (2 * r + 1)) : ℚ) : ℝ))
      =O[Filter.atTop]
        (fun r : ℕ ↦ Real.sqrt (Fintype.card (Fin (2 * r + 1) → ZMod 2) : ℝ)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun r ↦ ?_)
  rw [(rateTimesDist_reedMuller_balanced r).1, (reedMuller_balanced_params r).1]
  push_cast
  have hle : (2 : ℝ) ^ r ≤ Real.sqrt ((2 : ℝ) ^ (2 * r + 1)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]
    refine Real.sqrt_le_sqrt ?_
    rw [← pow_mul, mul_comm r 2]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r),
    abs_of_nonneg (Real.sqrt_nonneg _)] using hle

/-- Over any field `F`, the code sequence `seqCode F` satisfies
`rateTimesDist (seqCode F r) = O(√(dim (seqCode F r)))` as `r → ∞`. -/
theorem rateTimesDist_seqCode_isBigO_sqrt_finrank (F : Type*) [Field F] [DecidableEq F] :
    (fun r : ℕ ↦ ((rateTimesDist (seqCode F r) : ℚ) : ℝ))
      =O[Filter.atTop]
        (fun r : ℕ ↦ Real.sqrt (Module.finrank F (seqCode F r) : ℝ)) := by
  refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩)
  obtain ⟨hrate, _, hgt⟩ := rateTimesDist_seqCode_bounds F hr
  have hnonneg : 0 ≤ ((rateTimesDist (seqCode F r) : ℚ) : ℝ) := by
    rw [hrate]
    positivity
  have hle : ((rateTimesDist (seqCode F r) : ℚ) : ℝ) ≤
      Real.sqrt (Module.finrank F (seqCode F r) : ℝ) := by
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
  exact hle

end Parameters

section AsymptoticExample

private lemma thirdIndex_le (m : ℕ) (hm : 1 ≤ m) : m / 3 + 1 ≤ m := by omega

private lemma tendsto_thirdIndex_atTop :
    Tendsto (fun m : ℕ ↦ m / 3 + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b, fun _ hm ↦ by omega⟩

private lemma tendsto_thirdRem_atTop :
    Tendsto (fun m : ℕ ↦ m - (m / 3 + 1)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨3 * b + 3, fun _ hm ↦ by omega⟩

private lemma tendsto_thirdIndex_div_self :
    Tendsto (fun m : ℕ ↦ ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 (1 / 3 : ℝ)) := by
  have h_eq : (fun m : ℕ ↦ ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) =ᶠ[atTop]
      fun m : ℕ ↦ (1 / 3 : ℝ) + (1 / (m : ℝ) - (((m % 3 : ℕ) : ℝ) / (m : ℝ)) / 3) := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv_mod : (3 * (m / 3) + m % 3 : ℕ) = m := Nat.div_add_mod m 3
    have hdiv_cast : 3 * ((m / 3 : ℕ) : ℝ) + ((m % 3 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast hdiv_mod
    push_cast
    field_simp [hm_ne]
    linarith
  refine Tendsto.congr' h_eq.symm ?_
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ ↦ (((m % 3 : ℕ) : ℝ) / (m : ℝ)) / 3) atTop (𝓝 0) := by
    simpa using (tendsto_mod_div_atTop_nhds_zero_nat (by omega : 0 < 3)).div_const 3
  simpa using tendsto_const_nhds.add (h1.sub h2)

private lemma choose_pred_mul_eq (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    m.choose (j - 1) * (m - j + 1) = m.choose j * j := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hjm
  have hsub : m - (j - 1) = (m - j) + 1 := by omega
  rw [hsub, Nat.factorial_succ] at h1
  rw [← Nat.mul_factorial_pred (by omega : j ≠ 0)] at h2
  have hpos : 0 < (j - 1)! * (m - j)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.mul_right_cancel hpos ?_
  calc
    m.choose (j - 1) * (m - j + 1) * ((j - 1)! * (m - j)!)
      = m.choose (j - 1) * (j - 1)! * ((m - j + 1) * (m - j)!) := by ring
    _ = m ! := h1
    _ = m.choose j * (j * (j - 1)!) * (m - j)! := h2.symm
    _ = m.choose j * j * ((j - 1)! * (m - j)!) := by ring

private lemma choose_sub_le_pow_mul (m r k : ℕ) (hrm : r ≤ m) (hkr : k ≤ r) :
    (m.choose (r - k) : ℝ) ≤ ((r : ℝ) / ((m - r + 1 : ℕ) : ℝ)) ^ k * (m.choose r : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkr' : k ≤ r := Nat.le_of_succ_le hkr
    have hj_pos : 1 ≤ r - k := by omega
    have hj_le : r - k ≤ m := by omega
    have hstep := choose_pred_mul_eq m (r - k) hj_pos hj_le
    have hstepR :
        (m.choose (r - (k + 1)) : ℝ) * ((m - (r - k) + 1 : ℕ) : ℝ) =
          (m.choose (r - k) : ℝ) * ((r - k : ℕ) : ℝ) := by
      rw [show r - (k + 1) = (r - k) - 1 by omega]
      exact_mod_cast hstep
    have hden_pos : (0 : ℝ) < ((m - r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (m - r)
    have hden_le : ((m - r + 1 : ℕ) : ℝ) ≤ ((m - (r - k) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m - r + 1 ≤ m - (r - k) + 1 by omega)
    have hj_le_r : ((r - k : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show r - k ≤ r by omega)
    have hmul : (m.choose (r - (k + 1)) : ℝ) * ((m - r + 1 : ℕ) : ℝ) ≤
        (r : ℝ) * (m.choose (r - k) : ℝ) := by
      calc
        (m.choose (r - (k + 1)) : ℝ) * ((m - r + 1 : ℕ) : ℝ)
          ≤ (m.choose (r - (k + 1)) : ℝ) * ((m - (r - k) + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
        _ = (m.choose (r - k) : ℝ) * ((r - k : ℕ) : ℝ) := hstepR
        _ ≤ (m.choose (r - k) : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hj_le_r (Nat.cast_nonneg _)
        _ = (r : ℝ) * (m.choose (r - k) : ℝ) := mul_comm _ _
    have hdiv : (m.choose (r - (k + 1)) : ℝ) ≤
        ((r : ℝ) / ((m - r + 1 : ℕ) : ℝ)) * (m.choose (r - k) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      exact hmul
    calc
      (m.choose (r - (k + 1)) : ℝ)
        ≤ ((r : ℝ) / ((m - r + 1 : ℕ) : ℝ)) * (m.choose (r - k) : ℝ) := hdiv
      _ ≤ ((r : ℝ) / ((m - r + 1 : ℕ) : ℝ)) *
          (((r : ℝ) / ((m - r + 1 : ℕ) : ℝ)) ^ k * (m.choose r : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih hkr') (by positivity)
      _ = ((r : ℝ) / ((m - r + 1 : ℕ) : ℝ)) ^ (k + 1) * (m.choose r : ℝ) := by
          rw [pow_succ', mul_assoc]

private lemma pow_mul_choose_le_choose_sub (m r K k : ℕ) (hrm : r ≤ m) (hKr : K ≤ r)
    (hkK : k ≤ K) :
    (((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)) ^ k * (m.choose r : ℝ) ≤
      (m.choose (r - k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkK' : k ≤ K := Nat.le_of_succ_le hkK
    have hj_pos : 1 ≤ r - k := by omega
    have hj_le : r - k ≤ m := by omega
    have hstep := choose_pred_mul_eq m (r - k) hj_pos hj_le
    have hstepR :
        (m.choose (r - (k + 1)) : ℝ) * ((m - (r - k) + 1 : ℕ) : ℝ) =
          (m.choose (r - k) : ℝ) * ((r - k : ℕ) : ℝ) := by
      rw [show r - (k + 1) = (r - k) - 1 by omega]
      exact_mod_cast hstep
    have hden_pos : (0 : ℝ) < ((m - r + K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (m - r + K)
    have hden_le : ((m - (r - k) + 1 : ℕ) : ℝ) ≤ ((m - r + K + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m - (r - k) + 1 ≤ m - r + K + 1 by omega)
    have hnum_le : ((r - K : ℕ) : ℝ) ≤ ((r - k : ℕ) : ℝ) := by
      exact_mod_cast (show r - K ≤ r - k by omega)
    have hmul : ((r - K : ℕ) : ℝ) * (m.choose (r - k) : ℝ) ≤
        (m.choose (r - (k + 1)) : ℝ) * ((m - r + K + 1 : ℕ) : ℝ) := by
      calc
        ((r - K : ℕ) : ℝ) * (m.choose (r - k) : ℝ)
          ≤ ((r - k : ℕ) : ℝ) * (m.choose (r - k) : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le (Nat.cast_nonneg _)
        _ = (m.choose (r - (k + 1)) : ℝ) * ((m - (r - k) + 1 : ℕ) : ℝ) := by
            rw [mul_comm, hstepR]
        _ ≤ (m.choose (r - (k + 1)) : ℝ) * ((m - r + K + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
    have hdiv : (((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)) * (m.choose (r - k) : ℝ) ≤
        (m.choose (r - (k + 1)) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      exact hmul
    calc
      (((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)) ^ (k + 1) * (m.choose r : ℝ)
        = (((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)) *
            ((((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)) ^ k * (m.choose r : ℝ)) := by
          rw [pow_succ', mul_assoc]
      _ ≤ (((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)) * (m.choose (r - k) : ℝ) :=
          mul_le_mul_of_nonneg_left (ih hkK') (by positivity)
      _ ≤ (m.choose (r - (k + 1)) : ℝ) := hdiv

private lemma tendsto_choose_upper_ratio :
    Tendsto
      (fun m : ℕ ↦ (1 : ℝ) / (1 - ((m / 3 + 1 : ℕ) : ℝ) / ((m - (m / 3 + 1) + 1 : ℕ) : ℝ)))
      atTop (𝓝 2) := by
  have hrho : Tendsto
      (fun m : ℕ ↦ ((m / 3 + 1 : ℕ) : ℝ) / ((m - (m / 3 + 1) + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h_eq : (fun m : ℕ ↦ ((m / 3 + 1 : ℕ) : ℝ) / ((m - (m / 3 + 1) + 1 : ℕ) : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ (((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) /
          (1 - ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ)) := by
      refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
      dsimp only
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrm : m / 3 + 1 ≤ m := thirdIndex_le m hm
      push_cast [hrm]
      field_simp [hm_ne]
    refine Tendsto.congr' h_eq.symm ?_
    have hdiv := tendsto_thirdIndex_div_self
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).add hinv
    convert hdiv.div hden (by norm_num) using 2
    norm_num
  have hsub : Tendsto
      (fun m : ℕ ↦ 1 - ((m / 3 + 1 : ℕ) : ℝ) / ((m - (m / 3 + 1) + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub hrho using 2
    norm_num
  convert (tendsto_const_nhds (x := (1 : ℝ))).div hsub (by norm_num) using 2
  norm_num

private lemma tendsto_choose_lower_ratio (K : ℕ) :
    Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
        (((m / 3 + 1 - K : ℕ) : ℝ) / ((m - (m / 3 + 1) + K + 1 : ℕ) : ℝ)) ^ k)
      atTop (𝓝 (2 - (1 / 2 : ℝ) ^ K)) := by
  have hlam : Tendsto
      (fun m : ℕ ↦ ((m / 3 + 1 - K : ℕ) : ℝ) / ((m - (m / 3 + 1) + K + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h_eq : (fun m : ℕ ↦ ((m / 3 + 1 - K : ℕ) : ℝ) / ((m - (m / 3 + 1) + K + 1 : ℕ) : ℝ))
        =ᶠ[atTop]
        fun m : ℕ ↦ (((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ) - (K : ℝ) / (m : ℝ)) /
          (1 - ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ) + ((K : ℝ) + 1) / (m : ℝ)) := by
      refine eventually_atTop.mpr ⟨3 * K + 1, fun m hm ↦ ?_⟩
      dsimp only
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrm : m / 3 + 1 ≤ m := by omega
      have hKr : K ≤ m / 3 + 1 := by omega
      push_cast [hKr, hrm]
      field_simp [hm_ne]
      ring
    refine Tendsto.congr' h_eq.symm ?_
    have hdiv := tendsto_thirdIndex_div_self
    have hKdiv : Tendsto (fun m : ℕ ↦ (K : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)
    have hK1div : Tendsto (fun m : ℕ ↦ ((K : ℝ) + 1) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat ((K : ℝ) + 1)
    have hnum := hdiv.sub hKdiv
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).add hK1div
    convert hnum.div hden (by norm_num) using 2
    norm_num
  have hsum_fn : ∀ N : ℕ, Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        (((m / 3 + 1 - K : ℕ) : ℝ) / ((m - (m / 3 + 1) + K + 1 : ℕ) : ℝ)) ^ k)
      atTop (𝓝 (∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      convert ih.add (hlam.pow (N + 1)) using 1
      · ext m
        rw [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ]
  have hsum := hsum_fn K
  have hgeom : ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ K := by
    rw [geom_sum_eq (by norm_num)]
    ring
  rwa [hgeom] at hsum

private lemma tendsto_partial_choose_sum_div :
    Tendsto
      (fun m : ℕ ↦ (∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ)) /
        (m.choose (m / 3 + 1) : ℝ))
      atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε zero_lt_two) (by norm_num : (1 / 2 : ℝ) < 1)
  have hupp := (Metric.tendsto_atTop.mp tendsto_choose_upper_ratio) ε hε
  have hlow := (Metric.tendsto_atTop.mp (tendsto_choose_lower_ratio K)) (ε / 2) (by linarith)
  rcases hupp with ⟨N₁, hN₁⟩
  rcases hlow with ⟨N₂, hN₂⟩
  refine ⟨max 6 (max N₁ (max N₂ (3 * K))), fun m hm ↦ ?_⟩
  have hm6 : 6 ≤ m := le_trans (le_max_left _ _) hm
  have hmN1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmN2 : N₂ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hm3K : 3 * K ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  let r := m / 3 + 1
  have hrm : r ≤ m := by dsimp [r]; omega
  have h2r : 2 * r ≤ m := by dsimp [r]; omega
  have hKr : K ≤ r := by dsimp [r]; omega
  have hchoose_pos : (0 : ℝ) < (m.choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrm)
  have hsum_reflect :
      (∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)) =
        ∑ k ∈ Finset.range (r + 1), (m.choose (r - k) : ℝ) := by
    rw [← Finset.sum_range_reflect (fun j ↦ (m.choose j : ℝ)) (r + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
  let rho : ℝ := (r : ℝ) / ((m - r + 1 : ℕ) : ℝ)
  have hrho_nonneg : 0 ≤ rho := by positivity
  have hrho_lt_one : rho < 1 := by
    dsimp [rho]
    rw [div_lt_one (by exact_mod_cast Nat.succ_pos (m - r))]
    exact_mod_cast (show r < m - r + 1 by omega)
  have h_le_upp : (∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)) / (m.choose r : ℝ) ≤
      1 / (1 - rho) := by
    have hsum_le : (∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)) ≤
        (m.choose r : ℝ) * (1 / (1 - rho)) := by
      rw [hsum_reflect]
      calc
        ∑ k ∈ Finset.range (r + 1), (m.choose (r - k) : ℝ)
          ≤ ∑ k ∈ Finset.range (r + 1), rho ^ k * (m.choose r : ℝ) :=
            Finset.sum_le_sum fun k hk ↦
              choose_sub_le_pow_mul m r k hrm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = (∑ k ∈ Finset.range (r + 1), rho ^ k) * (m.choose r : ℝ) :=
            (Finset.sum_mul _ _ _).symm
        _ = ((1 - rho ^ (r + 1)) / (1 - rho)) * (m.choose r : ℝ) := by
            rw [geom_sum_eq hrho_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ (1 / (1 - rho)) * (m.choose r : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hchoose_pos.le
            exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hrho_nonneg _))
              (sub_pos.mpr hrho_lt_one).le
        _ = (m.choose r : ℝ) * (1 / (1 - rho)) := mul_comm _ _
    exact (div_le_iff₀ hchoose_pos).mpr (by simpa [mul_comm] using hsum_le)
  let lam : ℝ := ((r - K : ℕ) : ℝ) / ((m - r + K + 1 : ℕ) : ℝ)
  have h_ge_low : (∑ k ∈ Finset.range (K + 1), lam ^ k) ≤
      (∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ)) / (m.choose r : ℝ) := by
    have hsum_ge : (∑ k ∈ Finset.range (K + 1), lam ^ k) * (m.choose r : ℝ) ≤
        ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) := by
      calc
        (∑ k ∈ Finset.range (K + 1), lam ^ k) * (m.choose r : ℝ)
          = ∑ k ∈ Finset.range (K + 1), lam ^ k * (m.choose r : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ k ∈ Finset.range (K + 1), (m.choose (r - k) : ℝ) :=
            Finset.sum_le_sum fun k hk ↦
              pow_mul_choose_le_choose_sub m r K k hrm hKr
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ ≤ ∑ k ∈ Finset.range (r + 1), (m.choose (r - k) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hKr)) (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) := hsum_reflect.symm
    exact (le_div_iff₀ hchoose_pos).mpr hsum_ge
  have h1 := Real.dist_eq (1 / (1 - rho)) 2 ▸ hN₁ m hmN1
  have h2 := Real.dist_eq (∑ k ∈ Finset.range (K + 1), lam ^ k) (2 - (1 / 2 : ℝ) ^ K) ▸ hN₂ m hmN2
  rw [abs_lt] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma isEquivalent_partial_choose_sum :
    (fun m : ℕ ↦ ∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ)) ~[atTop]
      (fun m : ℕ ↦ 2 * (m.choose (m / 3 + 1) : ℝ)) := by
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto
    (fun m : ℕ ↦ (∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ)) /
      (2 * (m.choose (m / 3 + 1) : ℝ)))
    atTop (𝓝 1)
  have h := tendsto_partial_choose_sum_div.div_const 2
  have h_eq : (fun m : ℕ ↦ (∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ)) /
      (2 * (m.choose (m / 3 + 1) : ℝ))) =
      fun m : ℕ ↦ ((∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ)) /
        (m.choose (m / 3 + 1) : ℝ)) / 2 := by
    ext m
    ring
  rw [h_eq]
  simpa using h

private noncomputable def thirdLogErr (m : ℕ) : ℝ :=
  ((m / 3 + 1 : ℕ) : ℝ) * Real.log ((m : ℝ) / (3 * ((m / 3 + 1 : ℕ) : ℝ))) +
    ((m - (m / 3 + 1) : ℕ) : ℝ) * Real.log (2 * (m : ℝ) / (3 * ((m - (m / 3 + 1) : ℕ) : ℝ)))

private lemma tendsto_exp_thirdLogErr :
    Tendsto (fun m : ℕ ↦ Real.exp (thirdLogErr m)) atTop (𝓝 1) := by
  have h0 : Tendsto thirdLogErr atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun m : ℕ ↦ -((9 : ℝ) / (2 * (m : ℝ)))) (h := fun _ : ℕ ↦ (0 : ℝ))
      ?_ tendsto_const_nhds ?_ ?_
    · have h := ((tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)).div_const 2).neg
      simpa [div_div, mul_comm (2 : ℝ)] using h
    · refine eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
      let r := m / 3 + 1
      let s := m - r
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      have hs1 : 1 ≤ s := by dsimp [s, r]; omega
      have hrm : r ≤ m := by dsimp [r]; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hu1 : (0 : ℝ) < (m : ℝ) / (3 * (r : ℝ)) := by positivity
      have hu2 : (0 : ℝ) < 2 * (m : ℝ) / (3 * (s : ℝ)) := by positivity
      have hlog1 := Real.one_sub_inv_le_log_of_pos hu1
      have hlog2 := Real.one_sub_inv_le_log_of_pos hu2
      have hs_cast : (s : ℝ) = (m : ℝ) - (r : ℝ) := by
        dsimp [s]
        exact Nat.cast_sub hrm
      have h_alg :
          (r : ℝ) * (1 - ((m : ℝ) / (3 * (r : ℝ)))⁻¹) +
              (s : ℝ) * (1 - (2 * (m : ℝ) / (3 * (s : ℝ)))⁻¹) =
            -(((3 * (r : ℝ) - (m : ℝ)) ^ 2) / (2 * (m : ℝ))) := by
        rw [hs_cast]
        field_simp [hm_pos.ne']
        ring
      have hbound : -((9 : ℝ) / (2 * (m : ℝ))) ≤
          -(((3 * (r : ℝ) - (m : ℝ)) ^ 2) / (2 * (m : ℝ))) := by
        have hnat_lo : m < 3 * r := by dsimp [r]; omega
        have hnat_hi : 3 * r ≤ m + 3 := by dsimp [r]; omega
        have hr_lo : (m : ℝ) < 3 * (r : ℝ) := by exact_mod_cast hnat_lo
        have hr_hi : 3 * (r : ℝ) ≤ (m : ℝ) + 3 := by exact_mod_cast hnat_hi
        have hsq : (3 * (r : ℝ) - (m : ℝ)) ^ 2 ≤ 9 := by nlinarith
        have hdiv : ((3 * (r : ℝ) - (m : ℝ)) ^ 2) / (2 * (m : ℝ)) ≤ 9 / (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        linarith
      have hcomb :
          (r : ℝ) * (1 - ((m : ℝ) / (3 * (r : ℝ)))⁻¹) +
              (s : ℝ) * (1 - (2 * (m : ℝ) / (3 * (s : ℝ)))⁻¹) ≤
            thirdLogErr m := by
        refine add_le_add (mul_le_mul_of_nonneg_left hlog1 hr_pos.le)
          (mul_le_mul_of_nonneg_left hlog2 hs_pos.le)
      linarith
    · refine eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
      let r := m / 3 + 1
      let s := m - r
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      have hs1 : 1 ≤ s := by dsimp [s, r]; omega
      have hrm : r ≤ m := by dsimp [r]; omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hu1 : (0 : ℝ) < (m : ℝ) / (3 * (r : ℝ)) := by positivity
      have hu2 : (0 : ℝ) < 2 * (m : ℝ) / (3 * (s : ℝ)) := by positivity
      have hlog1 := Real.log_le_sub_one_of_pos hu1
      have hlog2 := Real.log_le_sub_one_of_pos hu2
      have hs_cast : (s : ℝ) = (m : ℝ) - (r : ℝ) := by
        dsimp [s]
        exact Nat.cast_sub hrm
      have hs_ne : (m : ℝ) - (r : ℝ) ≠ 0 := by
        rw [← hs_cast]
        exact hs_pos.ne'
      have h_alg :
          (r : ℝ) * ((m : ℝ) / (3 * (r : ℝ)) - 1) +
              (s : ℝ) * (2 * (m : ℝ) / (3 * (s : ℝ)) - 1) = 0 := by
        rw [hs_cast]
        field_simp [hr_pos.ne', hs_ne]
        ring
      have hcomb : thirdLogErr m ≤
          (r : ℝ) * ((m : ℝ) / (3 * (r : ℝ)) - 1) +
            (s : ℝ) * (2 * (m : ℝ) / (3 * (s : ℝ)) - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hlog1 hr_pos.le)
          (mul_le_mul_of_nonneg_left hlog2 hs_pos.le)
      linarith
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (thirdLogErr m)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp h0
  simpa using hexp

private lemma exp_thirdLogErr_eq {m : ℕ} (hm : 2 ≤ m) :
    Real.exp (thirdLogErr m) =
      ((m : ℝ) / (3 * ((m / 3 + 1 : ℕ) : ℝ))) ^ (m / 3 + 1) *
        (2 * (m : ℝ) / (3 * ((m - (m / 3 + 1) : ℕ) : ℝ))) ^ (m - (m / 3 + 1)) := by
  let r := m / 3 + 1
  let s := m - r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by dsimp [r]; omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by dsimp [s, r]; omega)
  rw [thirdLogErr, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by positivity), Real.exp_log (by positivity)]

private noncomputable def stirlingTerm (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n

private lemma isEquivalent_choose_stirlingTerm :
    (fun m : ℕ ↦ (m.choose (m / 3 + 1) : ℝ)) ~[atTop]
      (fun m : ℕ ↦ stirlingTerm m /
        (stirlingTerm (m / 3 + 1) * stirlingTerm (m - (m / 3 + 1)))) := by
  have hm_stirl : (fun m : ℕ ↦ (m ! : ℝ)) ~[atTop] stirlingTerm :=
    Stirling.factorial_isEquivalent_stirling
  have hr_stirl : (fun m : ℕ ↦ ((m / 3 + 1)! : ℝ)) ~[atTop]
      (fun m : ℕ ↦ stirlingTerm (m / 3 + 1)) :=
    Stirling.factorial_isEquivalent_stirling.comp_tendsto tendsto_thirdIndex_atTop
  have hs_stirl : (fun m : ℕ ↦ ((m - (m / 3 + 1))! : ℝ)) ~[atTop]
      (fun m : ℕ ↦ stirlingTerm (m - (m / 3 + 1))) :=
    Stirling.factorial_isEquivalent_stirling.comp_tendsto tendsto_thirdRem_atTop
  have hdiv := hm_stirl.div (hr_stirl.mul hs_stirl)
  have h_eq : (fun m : ℕ ↦ (m.choose (m / 3 + 1) : ℝ)) =ᶠ[atTop]
      fun m : ℕ ↦ (m ! : ℝ) / (((m / 3 + 1)! : ℝ) * ((m - (m / 3 + 1))! : ℝ)) := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hchoose := Nat.choose_mul_factorial_mul_factorial (thirdIndex_le m hm)
    have hchooseR : (m.choose (m / 3 + 1) : ℝ) *
        (((m / 3 + 1)! : ℝ) * ((m - (m / 3 + 1))! : ℝ)) = (m ! : ℝ) := by
      have h' : m.choose (m / 3 + 1) * ((m / 3 + 1)! * (m - (m / 3 + 1))!) = m ! := by
        simpa [Nat.mul_assoc] using hchoose
      exact_mod_cast h'
    exact eq_div_of_mul_eq (by positivity) hchooseR
  exact h_eq.trans_isEquivalent hdiv

private lemma tendsto_stirling_factor_div :
    Tendsto
      (fun m : ℕ ↦
        (2 * (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
          (stirlingTerm m / (stirlingTerm (m / 3 + 1) * stirlingTerm (m - (m / 3 + 1))))) /
        ((3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m))
      atTop (𝓝 1) := by
  have hsqrt_lim : Tendsto
      (fun m : ℕ ↦
        (2 / 3 : ℝ) / Real.sqrt (2 * (((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((m - (m / 3 + 1) : ℕ) : ℝ) / (m : ℝ))))
      atTop (𝓝 1) := by
    have hr_div : Tendsto (fun m : ℕ ↦ ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 (1 / 3 : ℝ)) :=
      tendsto_thirdIndex_div_self
    have hs_div : Tendsto (fun m : ℕ ↦ ((m - (m / 3 + 1) : ℕ) : ℝ) / (m : ℝ)) atTop
        (𝓝 (2 / 3 : ℝ)) := by
      have h_eq : (fun m : ℕ ↦ ((m - (m / 3 + 1) : ℕ) : ℝ) / (m : ℝ)) =ᶠ[atTop]
          fun m : ℕ ↦ 1 - ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ) := by
        refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
        dsimp only
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast [thirdIndex_le m hm]
        field_simp [hm_ne]
      have hsub : Tendsto (fun m : ℕ ↦ 1 - ((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) atTop
          (𝓝 (2 / 3 : ℝ)) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).sub hr_div using 2
        norm_num
      exact Tendsto.congr' h_eq.symm hsub
    have hprod : Tendsto
        (fun m : ℕ ↦ 2 * (((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((m - (m / 3 + 1) : ℕ) : ℝ) / (m : ℝ)))
        atTop (𝓝 (4 / 9 : ℝ)) := by
      convert ((tendsto_const_nhds (x := (2 : ℝ))).mul hr_div).mul hs_div using 2
      norm_num
    have hsqrt := (Real.continuous_sqrt.tendsto (4 / 9 : ℝ)).comp hprod
    have hsqrt_val : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
      rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_val] at hsqrt
    have hdiv := (tendsto_const_nhds (x := (2 / 3 : ℝ))).div hsqrt (by norm_num)
    rw [show (2 / 3 : ℝ) / (2 / 3) = 1 by norm_num] at hdiv
    exact hdiv
  have hprod_lim : Tendsto
      (fun m : ℕ ↦
        ((2 / 3 : ℝ) / Real.sqrt (2 * (((m / 3 + 1 : ℕ) : ℝ) / (m : ℝ)) *
          (((m - (m / 3 + 1) : ℕ) : ℝ) / (m : ℝ)))) * Real.exp (thirdLogErr m))
      atTop (𝓝 1) := by
    simpa using hsqrt_lim.mul tendsto_exp_thirdLogErr
  refine Tendsto.congr' ?_ hprod_lim
  refine eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
  dsimp only
  let r := m / 3 + 1
  let s := m - r
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by dsimp [r]; omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by dsimp [s, r]; omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrs : r + s = m := by dsimp [s, r]; omega
  rw [exp_thirdLogErr_eq hm]
  dsimp only [stirlingTerm]
  change ((2 / 3 : ℝ) / Real.sqrt (2 * ((r : ℝ) / (m : ℝ)) * ((s : ℝ) / (m : ℝ)))) *
      (((m : ℝ) / (3 * (r : ℝ))) ^ r * (2 * (m : ℝ) / (3 * (s : ℝ))) ^ s) =
    (2 * (2 : ℝ) ^ (-(r : ℤ)) *
      ((Real.sqrt (2 * (m : ℝ) * Real.pi) * ((m : ℝ) / Real.exp 1) ^ m) /
        ((Real.sqrt (2 * (r : ℝ) * Real.pi) * ((r : ℝ) / Real.exp 1) ^ r) *
          (Real.sqrt (2 * (s : ℝ) * Real.pi) * ((s : ℝ) / Real.exp 1) ^ s)))) /
      ((3 / Real.sqrt (Real.pi * (m : ℝ))) * (3 / 2 : ℝ) ^ m)
  have hsqrt_den : Real.sqrt (2 * ((r : ℝ) / (m : ℝ)) * ((s : ℝ) / (m : ℝ))) =
      Real.sqrt (2 * (r : ℝ) * (s : ℝ)) / (m : ℝ) := by
    rw [show 2 * ((r : ℝ) / (m : ℝ)) * ((s : ℝ) / (m : ℝ)) =
        (2 * (r : ℝ) * (s : ℝ)) / (m : ℝ) ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le]
  have hsqrt_m : Real.sqrt (2 * (m : ℝ) * Real.pi) * Real.sqrt (Real.pi * (m : ℝ)) =
      Real.sqrt 2 * (m : ℝ) * Real.pi := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    calc
      Real.sqrt 2 * Real.sqrt (m : ℝ) * Real.sqrt Real.pi *
          (Real.sqrt Real.pi * Real.sqrt (m : ℝ))
        = Real.sqrt 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
            (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ = Real.sqrt 2 * (m : ℝ) * Real.pi := by
          rw [Real.mul_self_sqrt hm_pos.le, Real.mul_self_sqrt hpi.le]
  have hsqrt_rs : Real.sqrt (2 * (r : ℝ) * Real.pi) * Real.sqrt (2 * (s : ℝ) * Real.pi) =
      Real.sqrt 2 * Real.pi * Real.sqrt (2 * (r : ℝ) * (s : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    calc
      Real.sqrt 2 * Real.sqrt (r : ℝ) * Real.sqrt Real.pi *
          (Real.sqrt 2 * Real.sqrt (s : ℝ) * Real.sqrt Real.pi)
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (Real.sqrt (r : ℝ) * Real.sqrt (s : ℝ)) := by ring
      _ = 2 * Real.pi * (Real.sqrt (r : ℝ) * Real.sqrt (s : ℝ)) := by
          rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hpi.le]
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.pi * (Real.sqrt (r : ℝ) * Real.sqrt (s : ℝ)) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 2 * Real.pi * (Real.sqrt 2 * Real.sqrt (r : ℝ) * Real.sqrt (s : ℝ)) := by ring
  have hexp_pow : (Real.exp 1) ^ m = (Real.exp 1) ^ r * (Real.exp 1) ^ s := by
    rw [← pow_add, hrs]
  have hm_pow : (m : ℝ) ^ m = (m : ℝ) ^ r * (m : ℝ) ^ s := by
    rw [← pow_add, hrs]
  have h3_pow : (3 : ℝ) ^ m = (3 : ℝ) ^ r * (3 : ℝ) ^ s := by
    rw [← pow_add, hrs]
  have h2_pow : (2 : ℝ) ^ m = (2 : ℝ) ^ r * (2 : ℝ) ^ s := by
    rw [← pow_add, hrs]
  rw [hsqrt_den]
  simp only [div_pow, mul_pow, zpow_neg, zpow_natCast, hexp_pow, hm_pow, h3_pow, h2_pow]
  have hsqrt_pi_m_ne : Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := by positivity
  have hsqrt_rs_ne : Real.sqrt (2 * (r : ℝ) * (s : ℝ)) ≠ 0 := by positivity
  have hsqrt_2r_ne : Real.sqrt (2 * (r : ℝ) * Real.pi) ≠ 0 := by positivity
  have hsqrt_2s_ne : Real.sqrt (2 * (s : ℝ) * Real.pi) ≠ 0 := by positivity
  have hexp1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [hm_pos.ne', hr_pos.ne', hs_pos.ne', hpi.ne', hsqrt_pi_m_ne, hsqrt_rs_ne,
    hsqrt_2r_ne, hsqrt_2s_ne, hexp1_ne]
  calc
    (m : ℝ) * Real.sqrt (2 * (r : ℝ) * Real.pi) * Real.sqrt (2 * (s : ℝ) * Real.pi)
      = (m : ℝ) * (Real.sqrt (2 * (r : ℝ) * Real.pi) * Real.sqrt (2 * (s : ℝ) * Real.pi)) := by
        ring
    _ = (m : ℝ) * (Real.sqrt 2 * Real.pi * Real.sqrt (2 * (r : ℝ) * (s : ℝ))) := by
        rw [hsqrt_rs]
    _ = (Real.sqrt 2 * (m : ℝ) * Real.pi) * Real.sqrt (2 * (r : ℝ) * (s : ℝ)) := by ring
    _ = (Real.sqrt (2 * (m : ℝ) * Real.pi) * Real.sqrt (Real.pi * (m : ℝ))) *
          Real.sqrt (2 * (r : ℝ) * (s : ℝ)) := by
        rw [hsqrt_m]
    _ = Real.sqrt (2 * (r : ℝ) * (s : ℝ)) * Real.sqrt (2 * (m : ℝ) * Real.pi) *
          Real.sqrt ((m : ℝ) * Real.pi) := by
        rw [mul_comm Real.pi (m : ℝ)]
        ring

/-- Asymptotic growth of `rateTimesDist` for the binary Reed–Muller subsequence
`TauCeti.reedMullerCode (ZMod 2) ((m / 3 + 1 : ℕ) : ℤ) m`: it is asymptotically equivalent to
`(3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m` as `m → ∞`. -/
theorem reedMuller_third_asymptotic :
    (fun m : ℕ ↦
      ((rateTimesDist (TauCeti.reedMullerCode (ZMod 2) ((m / 3 + 1 : ℕ) : ℤ) m) : ℚ) : ℝ))
      ~[Filter.atTop]
        (fun m : ℕ ↦ (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m) := by
  have h_rate_eq :
      (fun m : ℕ ↦
        ((rateTimesDist (TauCeti.reedMullerCode (ZMod 2) ((m / 3 + 1 : ℕ) : ℤ) m) : ℚ) : ℝ))
        =ᶠ[atTop]
      fun m : ℕ ↦ (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
        ∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    exact rateTimesDist_reedMullerCode_zmod_two (m / 3 + 1) m (thirdIndex_le m hm)
  have h1 :
      (fun m : ℕ ↦ (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
        ∑ j ∈ Finset.range (m / 3 + 1 + 1), (m.choose j : ℝ))
        ~[atTop]
      (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
        (m.choose (m / 3 + 1) : ℝ)) := by
    have hmul := (IsEquivalent.refl (u := fun m : ℕ ↦ (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)))).mul
      isEquivalent_partial_choose_sum
    refine hmul.congr_right (Eventually.of_forall fun m ↦ ?_)
    dsimp only [Pi.mul_apply]
    ring
  have h2 :
      (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
        (m.choose (m / 3 + 1) : ℝ))
        ~[atTop]
      (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
        (stirlingTerm m / (stirlingTerm (m / 3 + 1) * stirlingTerm (m - (m / 3 + 1))))) :=
    (IsEquivalent.refl (u := fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)))).mul
      isEquivalent_choose_stirlingTerm
  have h3 :
      (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-((m / 3 + 1 : ℕ) : ℤ)) *
        (stirlingTerm m / (stirlingTerm (m / 3 + 1) * stirlingTerm (m - (m / 3 + 1)))))
        ~[atTop]
      (fun m : ℕ ↦ (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m) :=
    isEquivalent_of_tendsto_one tendsto_stirling_factor_div
  exact h_rate_eq.trans_isEquivalent ((h1.trans h2).trans h3)

/-- Rewriting `(3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m` in terms of `n_m = 2 ^ m` and
`Real.logb 2 (3 / 2)` for `1 ≤ m`. -/
theorem reedMuller_third_rhs_eq (m : ℕ) (hm : 1 ≤ m) :
    (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m =
      (3 / Real.sqrt Real.pi) *
        (((2 ^ m : ℝ) ^ Real.logb 2 (3 / 2)) / Real.sqrt (Real.logb 2 (2 ^ m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_m_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlog : Real.logb 2 (2 ^ m : ℝ) = (m : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hrpow : (2 ^ m : ℝ) ^ Real.logb 2 (3 / 2) = (3 / 2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  rw [hlog, hrpow, Real.sqrt_mul Real.pi_pos.le]
  apply mul_right_cancel₀ (mul_ne_zero hsqrt_pi_ne hsqrt_m_ne)
  calc
    (3 / (Real.sqrt Real.pi * Real.sqrt (m : ℝ))) * (3 / 2 : ℝ) ^ m *
        (Real.sqrt Real.pi * Real.sqrt (m : ℝ))
      = 3 * (3 / 2 : ℝ) ^ m := by
        field_simp [hsqrt_pi_ne, hsqrt_m_ne]
    _ = (3 / Real.sqrt Real.pi) * ((3 / 2 : ℝ) ^ m / Real.sqrt (m : ℝ)) *
        (Real.sqrt Real.pi * Real.sqrt (m : ℝ)) := by
        field_simp [hsqrt_pi_ne, hsqrt_m_ne]

/-- Big-O growth bound for `rateTimesDist` along `RM(m, m / 3 + 1)` in terms of `n_m = 2 ^ m`
and `Real.logb 2 (3 / 2)`. -/
theorem reedMuller_third_isBigO :
    (fun m : ℕ ↦
      ((rateTimesDist (TauCeti.reedMullerCode (ZMod 2) ((m / 3 + 1 : ℕ) : ℤ) m) : ℚ) : ℝ))
      =O[Filter.atTop]
        (fun m : ℕ ↦
          ((2 ^ m : ℝ) ^ Real.logb 2 (3 / 2)) / Real.sqrt (Real.logb 2 (2 ^ m : ℝ))) := by
  have hO := reedMuller_third_asymptotic.isBigO
  have hev :
      (fun m : ℕ ↦ (3 / Real.sqrt (Real.pi * m)) * (3 / 2 : ℝ) ^ m) =ᶠ[atTop]
        fun m : ℕ ↦ (3 / Real.sqrt Real.pi) *
          (((2 ^ m : ℝ) ^ Real.logb 2 (3 / 2)) / Real.sqrt (Real.logb 2 (2 ^ m : ℝ))) :=
    eventually_atTop.mpr ⟨1, fun m hm ↦ reedMuller_third_rhs_eq m hm⟩
  have hO2 := hO.trans_eventuallyEq hev
  simpa using hO2.of_const_mul_right

end AsymptoticExample

end Papers.arxiv_2110_01277
