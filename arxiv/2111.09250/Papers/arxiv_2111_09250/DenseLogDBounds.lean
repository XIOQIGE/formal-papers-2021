module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.DenseLogDLeft
public import Papers.arxiv_2111_09250.DenseLogDVert
public import Papers.arxiv_2111_09250.MainProofs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense-Regime PSD Bound and Full Theorem 1.2 (`thm:informal-logd`, `introduction.tex:196-207`)

Assembles the unconditioned dense-regime PSD theorem (`prob_dense_renormalized_not_posSemidef_lt`),
proves the dense half (`d_deg ∈ [n^(1/2), n/2]`) of Theorem 1.2 (`logd_sos_lower_bound_dense`),
and combines it with `logd_sos_lower_bound_sparse` (`MainProofs`) to prove the full
**Theorem 1.2** (`logd_sos_lower_bound`) across the entire range `d_deg ∈ [n^{ε₁}, n/2]` with
probability at least `1 - 1 / n` over `G ~ G(n, d_deg / n)`, together with an unconditional
non-degenerate joint-hypothesis witness (`logd_hypotheses_nonvacuous`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators NNReal

/-! ### Dense-Regime PSD Assembly -/

/-- **Unconditioned dense-regime PSD theorem**: combining `augmented_ribbon_decomposition` at
`C = D_V ^ 2` (`augTruncErrorEdges = 0`), `dense_nontrivial_middle_bound`,
`dense_intersection_terms_bound`, `dense_left_well_conditioned`, `dense_truncation_verts_bound`,
and `posSemidef_of_decomp_bounds`, the renormalized moment matrix fails to be PSD with probability
strictly less than `5 * ε`. -/
theorem prob_dense_renormalized_not_posSemidef_lt {n d D_V q : ℕ} {k p ε M_m B_v W_L : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hdDV : d ≤ D_V) (hq : 1 ≤ q)
    (hDV_le_q : D_V ≤ q) (hq_log : (d : ℝ) * Real.log (n : ℝ) ≤ (q : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 < k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v) (hWL_ge1 : 1 ≤ W_L)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (hWL : (64 * ((D_V + 1 : ℕ) : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
      M_m * (d : ℝ) * (2 : ℝ) ^ (2 * D_V + 6)) ^ 2 * k ≤ W_L)
    (hdecay_mid : (16 * ((D_V + 1 : ℕ) : ℝ) *
      (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_left : (32 * ((D_V + 1 : ℕ) : ℝ) *
      (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_int : ((4 * (d : ℝ) / ε) ^ (1 / (q : ℝ))) *
      ((2 : ℝ) ^ (6 * D_V + 64) * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 12 *
        M_m ^ 2 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_vert : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
      M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hT_le : (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) +
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d) ≤
      (1 / 32 : ℝ) * W_L ^ (-(d : ℝ))) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        @ite ℝ (¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef)
          (Classical.propDecidable _) (1 : ℝ) 0) <
      5 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkn_pos : 0 < k / (n : ℝ) := div_pos hk hn_pos
  set C : ℕ := D_V ^ 2
  have hP1 := dense_nontrivial_middle_bound (C := C) hn hd hDV hq hDV_le_q hq_log hp0 hp12 hk.le
    hε hε1 hMm_ge1 hMm hsep_cancel hdecay_mid
  have hP2 := dense_intersection_terms_bound (C := C) hn hd hDV hq hDV_le_q hq_log hp0 hp12 hk.le
    hε hε1 hMm_ge1 hMm hsep_cancel hdecay_int
  have hP3 := dense_left_well_conditioned hn hd hDV hdDV hq hDV_le_q hq_log hp0 hp12 hk.le hε hε1
    hMm_ge1 hMm hWL_ge1 hsep_cancel hWL hdecay_left
  have hP4 := dense_truncation_verts_bound (C := C) hn hd hDV hdDV hp0 hp12 hnp_ge1 hk.le hε hε1
    hBv_ge1 hMm_ge1 hMm hdecay_vert
  set T_v : ℝ := (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
      (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) +
    B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
      (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d)
  have hpt : ∀ ω : NonDiagEdge n → Bool,
      (if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) ≤
        (if (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω)
          then (1 : ℝ) else 0) +
        (if (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
            ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω)
          then (1 : ℝ) else 0) +
        (if ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
            (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ)
          then (1 : ℝ) else 0) +
        (if T_v < matOpNorm (augTruncErrorVerts n d D_V C k p ω) then (1 : ℝ) else 0) := by
    intro ω
    by_cases h1 : (1 / 4 : ℝ) < matOpNorm (augDecompF0Nontrivial n d D_V C k p ω)
    · split_ifs <;> norm_num
    · by_cases h2 : (1 / 4 : ℝ) < matOpNorm (∑ j ∈ Finset.Icc 1 (2 * d),
          ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω)
      · split_ifs <;> norm_num
      · by_cases h3 : ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
            (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ)
        · split_ifs <;> norm_num
        · by_cases h4 : T_v < matOpNorm (augTruncErrorVerts n d D_V C k p ω)
          · split_ifs <;> norm_num
          · push Not at h1 h2 h3 h4
            have hPSD : (renormalizedMomentMatrix n d D_V k p ω).PosSemidef := by
              have hdec := augmented_ribbon_decomposition (d := d) (D_V := D_V) (C := C)
                hkn_pos hp0 hp1 ω
              rw [augTruncErrorEdges_eq_zero_of_large_C (Nat.le_mul_of_pos_right (D_V ^ 2) hd)
                k p ω, add_zero] at hdec
              have hsum_split :
                  (∑ j ∈ Finset.range (2 * d + 1),
                    ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) =
                  indepProjMatrix n d ω + augDecompF0Nontrivial n d D_V C k p ω +
                    ∑ j ∈ Finset.Icc 1 (2 * d),
                      ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω := by
                have hrg : Finset.range (2 * d + 1) = insert 0 (Finset.Icc 1 (2 * d)) := by
                  ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
                rw [hrg, Finset.sum_insert (by simp), pow_zero, one_smul,
                  augDecompF_zero_split hdDV]
              rw [hsum_split] at hdec
              have hFi_pi : indepProjMatrix n d ω * (∑ j ∈ Finset.Icc 1 (2 * d),
                    ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) =
                    (∑ j ∈ Finset.Icc 1 (2 * d),
                      ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) ∧
                  (∑ j ∈ Finset.Icc 1 (2 * d),
                    ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) * indepProjMatrix n d ω =
                    (∑ j ∈ Finset.Icc 1 (2 * d),
                      ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) := by
                constructor
                · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Matrix.mul_smul, (augDecompF_mul_pi n d D_V C j k p ω).1]
                · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Matrix.smul_mul, (augDecompF_mul_pi n d D_V C j k p ω).2]
              exact posSemidef_of_decomp_bounds
                (renormalizedMomentMatrix_isHermitian n d D_V k p ω) hdec
                (augLeftSumMatrix_mul_pi n d D_V k p ω).2
                (augDecompF0Nontrivial_mul_pi n d D_V C k p ω) hFi_pi
                (augTruncErrorVerts_mul_pi n d D_V C k p ω) h1 h2 h3
                (by have hnn : 0 ≤ W_L ^ (-(d : ℝ)) := by positivity
                    linarith only [h4, hT_le, hnn])
            simp only [hPSD, not_true_eq_false, ↓reduceIte]
            split_ifs <;> norm_num
  have havg := Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le hpt
  rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_add,
    Cslib.BitString.bernoulliAverage_add] at havg
  have hP3' : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ)
      then (1 : ℝ) else 0) < ε :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hP3
  have hlt : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) < 5 * ε := by
    linarith only [havg, hP1, hP2, hP3', hP4]
  exact lt_of_eq_of_lt
    (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hlt

/-! ### Dense-Regime Parameter Verification & Theorem 1.2 (`thm:informal-logd`) -/

private lemma two_pow_le_rpow_of_le_mul_log {n m : ℕ} {α : ℝ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hm : (m : ℝ) ≤ α * Real.log (n : ℝ)) : (2 : ℝ) ^ m ≤ (n : ℝ) ^ α := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (α * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hm
    _ = (n : ℝ) ^ α := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

private lemma rpow_inv_log_le_exp {n : ℕ} {x c : ℝ} (hn_gt1 : (1 : ℝ) < (n : ℝ))
    (hc : 0 ≤ c) (hq_ge : Real.log (n : ℝ) ≤ x) :
    ((n : ℝ) ^ c) ^ (1 / x) ≤ Real.exp c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hx_pos : 0 < x := lt_of_lt_of_le hlog_pos hq_ge
  have hnc_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow hn_gt1.le hc
  have hinv_le : 1 / x ≤ 1 / Real.log (n : ℝ) := one_div_le_one_div_of_le hlog_pos hq_ge
  calc ((n : ℝ) ^ c) ^ (1 / x)
      ≤ ((n : ℝ) ^ c) ^ (1 / Real.log (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hnc_ge1 hinv_le
    _ = (n : ℝ) ^ (c / Real.log (n : ℝ)) := by
        rw [← Real.rpow_mul hn_pos.le, mul_one_div]
    _ = Real.exp c := by
        rw [Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ c hlog_pos.ne']

/-- Helper: truncation-error parameter inequality in the nontrivial dense regime. -/
private lemma dense_nontrivial_trunc_le {n d D_V : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 2)
    (hn_gt1 : (1 : ℝ) < (n : ℝ)) (hn_ge4000 : (4000 : ℝ) ≤ (n : ℝ))
    (hd1 : 1 ≤ d)
    (hconst_rpow : (2 : ℝ) ^ 100 ≤ (n : ℝ) ^ (ε / 400))
    (hD1_le_rpow : ((D_V + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 400))
    (hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ (ε / 400))
    (hDV_lb : (320 / ε) * (d : ℝ) ≤ (D_V : ℝ)) :
    let B_v : ℝ := (n : ℝ) ^ (ε / 8)
    let W_L : ℝ := (n : ℝ) ^ 4
    let ε_p : ℝ := 1 / (20 * (n : ℝ) ^ 2)
    (1 / ε_p) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) +
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε_p ^ 3) *
        (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d) ≤
      (1 / 32 : ℝ) * W_L ^ (-(d : ℝ)) := by
  intro B_v W_L ε_p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_gt1]
  have hBv_neg : B_v ^ (-(D_V : ℝ)) ≤ (n : ℝ) ^ (-(40 * (d : ℝ))) := by
    dsimp only [B_v]
    rw [← Real.rpow_mul hn_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hn_gt1.le ?_
    have h1 : (ε / 8) * ((320 / ε) * (d : ℝ)) = 40 * (d : ℝ) := by field_simp [hε_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left hDV_lb (by positivity : 0 ≤ ε / 8)
    linarith only [h1, h2]
  have hbase1 : 2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4 ≤
      (n : ℝ) ^ (5 : ℝ) := by
    have hc : (2 : ℝ) ^ 30 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    calc 2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4
        ≤ (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 8) * ((n : ℝ) ^ (ε / 400)) ^ 6 *
            ((n : ℝ) ^ (ε / 400)) ^ 4 * (n : ℝ) ^ 4 := by dsimp only [B_v]; gcongr
      _ = (n : ℝ) ^ (61 * ε / 400 + 4) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast (n : ℝ) 4,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          push_cast; congr 1; ring
      _ ≤ (n : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_le_half])
  have hbase2 : 2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4 ≤
      (n : ℝ) ^ (5 : ℝ) := by
    have hc : (2 : ℝ) ^ 10 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    calc 2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
        ≤ (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 400) *
            ((n : ℝ) ^ (ε / 400)) ^ 2 * (n : ℝ) ^ 4 := by dsimp only [B_v]; gcongr
      _ = (n : ℝ) ^ (54 * ε / 400 + 4) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast (n : ℝ) 4,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          push_cast; congr 1; ring
      _ ≤ (n : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_le_half])
  have hpref1 : 1 / ε_p ≤ (n : ℝ) ^ (3 * (d : ℝ)) := by
    have h1 : 1 / ε_p = 20 * (n : ℝ) ^ 2 := by dsimp only [ε_p]; field_simp
    have h2 : 20 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith only [hn_ge4000, sq_nonneg (n : ℝ)]
    have h3 : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (3 * (d : ℝ)) := by
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hd_ge1])
    linarith only [h1, h2, h3]
  have hpref2 : 64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε_p ^ 3 ≤ (n : ℝ) ^ (7 * (d : ℝ)) := by
    have hc : (64 : ℝ) * 20 ^ 3 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (64 : ℝ) * 20 ^ 3 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    have h1 : 64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε_p ^ 3 =
        ((64 : ℝ) * 20 ^ 3) * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 * (n : ℝ) ^ 6 := by
      dsimp only [ε_p]; field_simp
    have h2 : ((64 : ℝ) * 20 ^ 3) * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 * (n : ℝ) ^ 6 ≤
        (n : ℝ) ^ (7 : ℝ) := by
      calc _ ≤ (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 4 *
            (n : ℝ) ^ 6 := by gcongr
        _ = (n : ℝ) ^ (6 * ε / 400 + 6) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_natCast (n : ℝ) 6,
              ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
            push_cast; congr 1; ring
        _ ≤ (n : ℝ) ^ (7 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_le_half])
    have h3 : (n : ℝ) ^ (7 : ℝ) ≤ (n : ℝ) ^ (7 * (d : ℝ)) := by
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hd_ge1])
    linarith only [h1, h2, h3]
  have h64_le : (64 : ℝ) ≤ (n : ℝ) ^ (14 * (d : ℝ)) := by
    have h1 : (64 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hn_ge4000]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hd_ge1]))
  have hWL_neg : W_L ^ (-(d : ℝ)) = (n : ℝ) ^ (-(4 * (d : ℝ))) := by
    dsimp only [W_L]
    rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul hn_pos.le]; push_cast; congr 1; ring
  have hterm1 : (1 / ε_p) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) ≤
      (1 / 64 : ℝ) * W_L ^ (-(d : ℝ)) := by
    calc _ ≤ (n : ℝ) ^ (3 * (d : ℝ)) * ((n : ℝ) ^ (-(40 * (d : ℝ))) *
            ((n : ℝ) ^ (5 : ℝ)) ^ d) := by gcongr
      _ = (n : ℝ) ^ (-(32 * (d : ℝ))) := by
          rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (-(18 * (d : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le
            (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
      _ = ((n : ℝ) ^ (14 * (d : ℝ)))⁻¹ * (n : ℝ) ^ (-(4 * (d : ℝ))) := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (64 : ℝ)⁻¹ * W_L ^ (-(d : ℝ)) := by
          rw [hWL_neg]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) h64_le) (by positivity)
      _ = (1 / 64 : ℝ) * W_L ^ (-(d : ℝ)) := by rw [one_div]
  have hterm2 : B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε_p ^ 3) *
        (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d) ≤
      (1 / 64 : ℝ) * W_L ^ (-(d : ℝ)) := by
    calc _ ≤ (n : ℝ) ^ (-(40 * (d : ℝ))) * (n : ℝ) ^ (7 * (d : ℝ)) *
            ((n : ℝ) ^ (5 : ℝ)) ^ (3 * d) := by gcongr
      _ = (n : ℝ) ^ (-(18 * (d : ℝ))) := by
          rw [← Real.rpow_natCast _ (3 * d), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          push_cast; congr 1; ring
      _ = ((n : ℝ) ^ (14 * (d : ℝ)))⁻¹ * (n : ℝ) ^ (-(4 * (d : ℝ))) := by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (64 : ℝ)⁻¹ * W_L ^ (-(d : ℝ)) := by
          rw [hWL_neg]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) h64_le) (by positivity)
      _ = (1 / 64 : ℝ) * W_L ^ (-(d : ℝ)) := by rw [one_div]
  linarith only [hterm1, hterm2]

private lemma dense_log_basic_bounds {n : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 2) (hlog_lo : 2000 / ε ≤ Real.log (n : ℝ)) :
    (4000 : ℝ) ≤ Real.log (n : ℝ) ∧ 0 < Real.log (n : ℝ) ∧ (1 : ℝ) < (n : ℝ) ∧
      (0 : ℝ) < (n : ℝ) ∧ (4000 : ℝ) ≤ (n : ℝ) ∧ 1 ≤ n := by
  have hlog_ge4000 : (4000 : ℝ) ≤ Real.log (n : ℝ) := by
    have : (4000 : ℝ) ≤ 2000 / ε := by rw [le_div_iff₀ hε_pos]; linarith only [hε_le_half]
    linarith only [this, hlog_lo]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge4000]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (n : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hle
    linarith only [this, hlog_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_gt1]
  have hn_ge4000 : (4000 : ℝ) ≤ (n : ℝ) := by
    have h1 := Real.add_one_le_exp (Real.log (n : ℝ))
    rw [Real.exp_log hn_pos] at h1
    linarith only [h1, hlog_ge4000]
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith only [hn_ge4000] : (1 : ℝ) ≤ (n : ℝ))
  exact ⟨hlog_ge4000, hlog_pos, hn_gt1, hn_pos, hn_ge4000, hn1⟩

/-- Helper: PSD failure probability and `2^(2 D_V)` growth bound in the nontrivial dense regime. -/
private theorem dense_nontrivial_psd_fail_lt {n D_SoS : ℕ} {ε ε₂ d_deg k : ℝ}
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 2) (hε_le_ε₂ : ε ≤ ε₂)
    (hlog_lo : 2000 / ε ≤ Real.log (n : ℝ))
    (hlog_rpow : 100 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 400))
    (hconst_rpow : (2 : ℝ) ^ 100 ≤ (n : ℝ) ^ (ε / 400))
    (hd_lo : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ d_deg)
    (hd_hi : d_deg ≤ (n : ℝ) / 2)
    (hD2 : 2 ≤ D_SoS)
    (hD_ub : (D_SoS : ℝ) ≤ (ε ^ 2 / 20000000) * Real.log d_deg)
    (hk_lo : (n : ℝ) / (8 * d_deg) < k)
    (hk_hi : k ≤ (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂)) :
    let p : ℝ := d_deg / (n : ℝ)
    let d : ℕ := (D_SoS + 1) / 2
    let D_V : ℕ := Nat.ceil ((320 / ε) * (d : ℝ)) + 2 * d
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      @ite ℝ (¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef)
        (Classical.propDecidable _) (1 : ℝ) 0) < 5 * (1 / (20 * (n : ℝ) ^ 2)) ∧
      (2 : ℝ) ^ (2 * D_V) ≤ (n : ℝ) ^ (ε / 400) := by
  classical
  intro p d D_V
  obtain ⟨hlog_ge4000, hlog_pos, hn_gt1, hn_pos, hn_ge4000, hn1⟩ :=
    dense_log_basic_bounds hε_pos hε_le_half hlog_lo
  have hd_ge1 : (1 : ℝ) ≤ d_deg := (Real.one_le_rpow hn_gt1.le (by norm_num)).trans hd_lo
  have hd_pos : 0 < d_deg := by linarith only [hd_ge1]
  have hp0 : 0 < p := div_pos hd_pos hn_pos
  have hp12 : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hn_pos]; linarith only [hd_hi]
  have hnp_eq : (n : ℝ) * p = d_deg := mul_div_cancel₀ d_deg hn_pos.ne'
  have hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p := hnp_eq.symm ▸ hd_ge1
  have hk_pos : 0 < k := lt_trans (by positivity) hk_lo
  -- Parameters:
  set q : ℕ := Nat.ceil ((d : ℝ) * Real.log (n : ℝ)) + D_V
  set M_m : ℝ := (2 : ℝ) ^ (2 * d)
  set B_v : ℝ := (n : ℝ) ^ (ε / 8)
  set W_L : ℝ := (n : ℝ) ^ 4
  set ε_p : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  have hd1 : 1 ≤ d := by omega
  have hd_le_D : d ≤ D_SoS := by omega
  have hdDV : d ≤ D_V := by omega
  have hDV1 : 1 ≤ D_V := by omega
  have hq1 : 1 ≤ q := by omega
  have hDV_le_q : D_V ≤ q := by omega
  have hq_log : (d : ℝ) * Real.log (n : ℝ) ≤ (q : ℝ) := by
    have h1 : (d : ℝ) * Real.log (n : ℝ) ≤ (Nat.ceil ((d : ℝ) * Real.log (n : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((d : ℝ) * Real.log (n : ℝ)) : ℝ) ≤ (q : ℝ) := by
      dsimp only [q]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) D_V]
    linarith only [h1, h2]
  have hlog_le_q : Real.log (n : ℝ) ≤ (q : ℝ) := by
    have hd_ge1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h1 : Real.log (n : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) :=
      le_mul_of_one_le_left hlog_pos.le hd_ge1R
    linarith only [h1, hq_log]
  have hD_le_log : (d : ℝ) ≤ (ε ^ 2 / 20000000) * Real.log (n : ℝ) := by
    have hlog_d : Real.log d_deg ≤ Real.log (n : ℝ) :=
      Real.log_le_log hd_pos (by linarith only [hd_hi, hn_pos])
    have hdR : (d : ℝ) ≤ (D_SoS : ℝ) := by exact_mod_cast hd_le_D
    have h1 : (ε ^ 2 / 20000000) * Real.log d_deg ≤ (ε ^ 2 / 20000000) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_d (by positivity)
    linarith only [hdR, hD_ub, h1]
  have hDV_lb : (320 / ε) * (d : ℝ) ≤ (D_V : ℝ) := by
    have h1 : (320 / ε) * (d : ℝ) ≤ (Nat.ceil ((320 / ε) * (d : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((320 / ε) * (d : ℝ)) : ℝ) ≤ (D_V : ℝ) := by
      dsimp only [D_V]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (2 * d)]
    linarith only [h1, h2]
  have hDV_ub : (D_V : ℝ) ≤ (ε / 40000) * Real.log (n : ℝ) := by
    have hceil : (Nat.ceil ((320 / ε) * (d : ℝ)) : ℝ) ≤ (320 / ε) * (d : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hd_ge1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hDV_d : (D_V : ℝ) ≤ (320 / ε + 3) * (d : ℝ) := by
      have : (D_V : ℝ) = (Nat.ceil ((320 / ε) * (d : ℝ)) : ℝ) + 2 * (d : ℝ) := by
        dsimp only [D_V]; push_cast; ring
      linarith only [this, hceil, hd_ge1R]
    have hcoeff : (320 / ε + 3) * (ε ^ 2 / 20000000) ≤ ε / 40000 := by
      have h1 : (320 / ε + 3) * (ε ^ 2 / 20000000) = (320 * ε + 3 * ε ^ 2) / 20000000 := by
        field_simp [hε_pos.ne']
      rw [h1, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [hε_pos, hε_le_half]
    calc (D_V : ℝ) ≤ (320 / ε + 3) * (d : ℝ) := hDV_d
      _ ≤ (320 / ε + 3) * ((ε ^ 2 / 20000000) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hD_le_log (by positivity)
      _ = ((320 / ε + 3) * (ε ^ 2 / 20000000)) * Real.log (n : ℝ) := by ring
      _ ≤ (ε / 40000) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlog_pos.le
  -- Elementary growth bounds in terms of `n ^ (ε / 400)`:
  have hlog_le_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 400) := by
    linarith only [hlog_rpow, hlog_pos]
  have hD1_le_log : ((D_V + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (ε / 40000) * Real.log (n : ℝ) + 1 ≤ Real.log (n : ℝ) := by
      nlinarith only [hε_pos, hε_le_half, hlog_ge4000]
    push_cast; linarith only [hDV_ub, h1]
  have hD1_le_rpow : ((D_V + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 400) := hD1_le_log.trans hlog_le_rpow
  have hd_le_rpow : (d : ℝ) ≤ (n : ℝ) ^ (ε / 400) := by
    have : (d : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ D_V + 1)
    exact this.trans hD1_le_rpow
  have h5q_le_rpow : 5 * (q : ℝ) ≤ (n : ℝ) ^ (ε / 200) := by
    have hq_le : (q : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
      have hceil : (Nat.ceil ((d : ℝ) * Real.log (n : ℝ)) : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hq_eq : (q : ℝ) = (Nat.ceil ((d : ℝ) * Real.log (n : ℝ)) : ℝ) + (D_V : ℝ) := by
        dsimp only [q]; push_cast; rfl
      have hd_log : (d : ℝ) ≤ Real.log (n : ℝ) := by
        have : (d : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ D_V + 1)
        exact this.trans hD1_le_log
      have hDV_log : (D_V : ℝ) ≤ Real.log (n : ℝ) := by
        have : (D_V : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : D_V ≤ D_V + 1)
        exact this.trans hD1_le_log
      nlinarith only [hq_eq, hceil, hd_log, hDV_log, hlog_ge4000]
    have hsq : (100 * Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (ε / 200) := by
      calc (100 * Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) ^ (ε / 400)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlog_rpow 2
        _ = (n : ℝ) ^ (ε / 200) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    nlinarith only [hq_le, hsq, sq_nonneg (Real.log (n : ℝ))]
  have hsep_cancel : 5 * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) := by
    rw [mul_assoc, hnp_eq]
    have hsqrt_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (2 * d_deg) := by
      rw [Real.sqrt_eq_rpow]
      calc (n : ℝ) ^ ((1 : ℝ) / 4) = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ d_deg ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hd_lo (by norm_num)
        _ ≤ (2 * d_deg) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hd_pos.le (by linarith only [hd_pos]) (by norm_num)
    have h200 : (n : ℝ) ^ (ε / 200) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_le_half])
    exact h5q_le_rpow.trans (h200.trans hsqrt_ge)
  have h2_10DV : (2 : ℝ) ^ (10 * D_V) ≤ (n : ℝ) ^ (ε / 400) := by
    refine two_pow_le_rpow_of_le_mul_log hn_pos ?_
    push_cast; nlinarith only [hDV_ub, hε_pos, hlog_pos]
  have h2_6DV : (2 : ℝ) ^ (6 * D_V) ≤ (n : ℝ) ^ (ε / 400) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 6 * D_V ≤ 10 * D_V)).trans h2_10DV
  have h2_4DV : (2 : ℝ) ^ (4 * D_V) ≤ (n : ℝ) ^ (ε / 400) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 4 * D_V ≤ 10 * D_V)).trans h2_10DV
  have h2_2DV : (2 : ℝ) ^ (2 * D_V) ≤ (n : ℝ) ^ (ε / 400) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 2 * D_V ≤ 10 * D_V)).trans h2_10DV
  have hMm_ge1 : (1 : ℝ) ≤ M_m := one_le_pow₀ (by norm_num)
  have hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m := by
    have hinv2 : (1 - p)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp only [M_m]
    rw [← Real.rpow_natCast (2 : ℝ) (2 * d)]
    push_cast
    exact Real.rpow_le_rpow (inv_nonneg.mpr (by linarith)) hinv2 (by positivity)
  have hMm_sq : M_m ^ 2 ≤ (n : ℝ) ^ (ε / 400) := by
    have h1 : M_m ^ 2 = (2 : ℝ) ^ (4 * d) := by
      dsimp only [M_m]; rw [← pow_mul]; congr 1; omega
    rw [h1]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : 4 * d ≤ 10 * D_V)).trans h2_10DV
  have hεp_pos : 0 < ε_p := by positivity
  have hεp_le1 : ε_p ≤ 1 := by
    dsimp only [ε_p]; rw [div_le_one (by positivity)]; nlinarith only [hn_gt1]
  have hBv_ge1 : (1 : ℝ) ≤ B_v := Real.one_le_rpow hn_gt1.le (by positivity)
  have hWL_ge1 : (1 : ℝ) ≤ W_L := one_le_pow₀ hn_gt1.le
  -- Bound the `q`-th root factors by `21`:
  have hroot_int : (4 * (d : ℝ) / ε_p) ^ (1 / (q : ℝ)) ≤ 21 := by
    have hbase : 4 * (d : ℝ) / ε_p ≤ (n : ℝ) ^ (3 : ℝ) := by
      have hd_le_n : 80 * (d : ℝ) ≤ (n : ℝ) := by
        have h1 : (d : ℝ) ≤ Real.log (n : ℝ) := by
          have : (d : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ D_V + 1)
          exact this.trans hD1_le_log
        have h2 : 100 * Real.log (n : ℝ) ≤ (n : ℝ) :=
          hlog_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hn_gt1.le
            (by linarith only [hε_le_half] : ε / 400 ≤ 1)).trans_eq (Real.rpow_one _))
        linarith only [h1, h2, hlog_pos]
      have heq : 4 * (d : ℝ) / ε_p = (80 * (d : ℝ)) * (n : ℝ) ^ 2 := by
        dsimp only [ε_p]; rw [one_div, div_inv_eq_mul]; ring
      rw [heq, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) ^ 2 by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      exact mul_le_mul_of_nonneg_right hd_le_n (sq_nonneg _)
    have hexp3 : Real.exp 3 ≤ 21 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      linarith only [h2, show (2.72 : ℝ) ^ 3 ≤ 21 by norm_num]
    calc (4 * (d : ℝ) / ε_p) ^ (1 / (q : ℝ))
        ≤ ((n : ℝ) ^ (3 : ℝ)) ^ (1 / (q : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ ≤ Real.exp 3 := rpow_inv_log_le_exp hn_gt1 (by norm_num) hlog_le_q
      _ ≤ 21 := hexp3
  have hroot_mid : (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ))) ≤ 21 := by
    have hbase : 2 * ((D_V + 1 : ℕ) : ℝ) / ε_p ≤ (n : ℝ) ^ (3 : ℝ) := by
      have hD_le_n : 40 * ((D_V + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h2 : 100 * Real.log (n : ℝ) ≤ (n : ℝ) :=
          hlog_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hn_gt1.le
            (by linarith only [hε_le_half] : ε / 400 ≤ 1)).trans_eq (Real.rpow_one _))
        linarith only [hD1_le_log, h2, hlog_pos]
      have heq : 2 * ((D_V + 1 : ℕ) : ℝ) / ε_p = (40 * ((D_V + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 := by
        dsimp only [ε_p]; rw [one_div, div_inv_eq_mul]; ring
      rw [heq, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) * (n : ℝ) ^ 2 by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      exact mul_le_mul_of_nonneg_right hD_le_n (sq_nonneg _)
    have hexp3 : Real.exp 3 ≤ 21 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
      linarith only [h2, show (2.72 : ℝ) ^ 3 ≤ 21 by norm_num]
    calc (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ)))
        ≤ ((n : ℝ) ^ (3 : ℝ)) ^ (1 / (2 * (q : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ ≤ Real.exp 3 := rpow_inv_log_le_exp hn_gt1 (by norm_num)
          (by linarith only [hlog_le_q, hlog_pos])
      _ ≤ 21 := hexp3
  -- Bound `k * √(2 n p) / n ≤ 2 * n ^ (-ε / 2)`:
  have hkn_decay : k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ) ≤ 2 * (n : ℝ) ^ (-(ε / 2)) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hd_pow_ge : (n : ℝ) ^ (ε / 2) ≤ d_deg ^ ε₂ := by
      calc (n : ℝ) ^ (ε / 2) = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ ε := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ d_deg ^ ε := Real.rpow_le_rpow (by positivity) hd_lo hε_pos.le
        _ ≤ d_deg ^ ε₂ := Real.rpow_le_rpow_of_exponent_le hd_ge1 hε_le_ε₂
    have hk_le : k ≤ (n : ℝ) / (Real.sqrt d_deg * (n : ℝ) ^ (ε / 2)) := by
      refine hk_hi.trans (div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_)
      rw [Real.rpow_add hd_pos, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left hd_pow_ge (Real.sqrt_nonneg _)
    have hsqrt_eq : Real.sqrt (2 * (n : ℝ) * p) = Real.sqrt 2 * Real.sqrt d_deg := by
      rw [mul_assoc, hnp_eq, Real.sqrt_mul (by norm_num)]
    rw [hsqrt_eq]
    calc k * (Real.sqrt 2 * Real.sqrt d_deg) / (n : ℝ)
        ≤ ((n : ℝ) / (Real.sqrt d_deg * (n : ℝ) ^ (ε / 2))) *
            (Real.sqrt 2 * Real.sqrt d_deg) / (n : ℝ) := by gcongr
      _ = Real.sqrt 2 * ((n : ℝ) ^ (ε / 2))⁻¹ := by
          have h1 : Real.sqrt d_deg ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          have h2 : (n : ℝ) ^ (ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [hn_pos.ne', h1, h2]
      _ ≤ 2 * ((n : ℝ) ^ (ε / 2))⁻¹ := mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
      _ = 2 * (n : ℝ) ^ (-(ε / 2)) := by rw [Real.rpow_neg hn_pos.le]
  -- Verify `hWL`, `hdecay_left`, `hdecay_mid`, `hdecay_int`, `hdecay_vert`, `hT_le`:
  have hWL_ok : (64 * ((D_V + 1 : ℕ) : ℝ) *
      (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ))) *
      M_m * (d : ℝ) * (2 : ℝ) ^ (2 * D_V + 6)) ^ 2 * k ≤ W_L := by
    have hk_le_n : k ≤ (n : ℝ) := by
      refine hk_hi.trans (div_le_self hn_pos.le ?_)
      exact Real.one_le_rpow hd_ge1 (by linarith only [hε_pos, hε_le_ε₂])
    have hMm1 : M_m ≤ (n : ℝ) ^ (ε / 400) := by
      have : M_m ≤ M_m ^ 2 := le_self_pow₀ hMm_ge1 (by norm_num)
      exact this.trans hMm_sq
    have hbase : 64 * ((D_V + 1 : ℕ) : ℝ) *
          (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ))) *
          M_m * (d : ℝ) * (2 : ℝ) ^ (2 * D_V + 6) ≤ (n : ℝ) ^ (5 * (ε / 400)) := by
      have hc : (64 : ℝ) * 21 * (2 : ℝ) ^ 6 ≤ (n : ℝ) ^ (ε / 400) :=
        (by norm_num : (64 : ℝ) * 21 * (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
      calc 64 * ((D_V + 1 : ℕ) : ℝ) *
              (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ))) *
              M_m * (d : ℝ) * (2 : ℝ) ^ (2 * D_V + 6)
          = (64 * (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ))) * (2 : ℝ) ^ 6) *
              ((D_V + 1 : ℕ) : ℝ) * M_m * (d : ℝ) * (2 : ℝ) ^ (2 * D_V) := by
            rw [pow_add]; ring
        _ ≤ ((64 : ℝ) * 21 * (2 : ℝ) ^ 6) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) := by gcongr
        _ ≤ (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) := by gcongr
        _ = (n : ℝ) ^ (5 * (ε / 400)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
              ← Real.rpow_add hn_pos]; congr 1; ring
    have hsq : ((n : ℝ) ^ (5 * (ε / 400))) ^ 2 ≤ (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast (n : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by push_cast; linarith only [hε_le_half])
    calc _ ≤ ((n : ℝ) ^ (5 * (ε / 400))) ^ 2 * (n : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hbase 2) hk_le_n hk_pos.le (by positivity)
      _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_right hsq hn_pos.le
      _ = W_L := by dsimp only [W_L]; ring
  have hdecay_left : (32 * ((D_V + 1 : ℕ) : ℝ) *
      (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hc : (32 : ℝ) ^ 2 * 21 ^ 2 * 4 * (2 : ℝ) ^ 12 * 2 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (32 : ℝ) ^ 2 * 21 ^ 2 * 4 * (2 : ℝ) ^ 12 * 2 ≤ (2 : ℝ) ^ 100).trans
        hconst_rpow
    calc _ = ((32 : ℝ) ^ 2 * ((2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ)))) ^ 2 * 4 *
              (2 : ℝ) ^ 12) *
            (((D_V + 1 : ℕ) : ℝ) ^ 2 * M_m ^ 2 * (d : ℝ) ^ 2 * (5 * (q : ℝ)) *
              (2 : ℝ) ^ (4 * D_V)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by
          rw [pow_add]; ring
      _ ≤ ((32 : ℝ) ^ 2 * 21 ^ 2 * 4 * (2 : ℝ) ^ 12) *
            (((n : ℝ) ^ (ε / 400)) ^ 2 * (n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 2 *
              (n : ℝ) ^ (ε / 200) * (n : ℝ) ^ (ε / 400)) * (2 * (n : ℝ) ^ (-(ε / 2))) := by gcongr
      _ = ((32 : ℝ) ^ 2 * 21 ^ 2 * 4 * (2 : ℝ) ^ 12 * 2) *
            (((n : ℝ) ^ (ε / 400)) ^ 2 * (n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 2 *
              (n : ℝ) ^ (ε / 200) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ (n : ℝ) ^ (ε / 400) *
            (((n : ℝ) ^ (ε / 400)) ^ 2 * (n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 2 *
              (n : ℝ) ^ (ε / 200) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (-(ε / 2))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ (-(191 * ε / 400)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_pos])
      _ = 1 := Real.rpow_zero _
  have hdecay_mid : (16 * ((D_V + 1 : ℕ) : ℝ) *
      (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have h16_32 : (16 * ((D_V + 1 : ℕ) : ℝ) *
        (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ)))) ^ 2 ≤
        (32 * ((D_V + 1 : ℕ) : ℝ) *
        (2 * ((D_V + 1 : ℕ) : ℝ) / ε_p) ^ (1 / (2 * (q : ℝ)))) ^ 2 := by gcongr; norm_num
    exact (mul_le_mul_of_nonneg_right h16_32 (by positivity)).trans hdecay_left
  have hdecay_int : ((4 * (d : ℝ) / ε_p) ^ (1 / (q : ℝ))) *
      ((2 : ℝ) ^ (6 * D_V + 64) * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 12 *
        M_m ^ 2 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hc : (21 : ℝ) * (2 : ℝ) ^ 64 * 2 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (21 : ℝ) * (2 : ℝ) ^ 64 * 2 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    calc _ = ((4 * (d : ℝ) / ε_p) ^ (1 / (q : ℝ)) * (2 : ℝ) ^ 64) *
            ((2 : ℝ) ^ (6 * D_V) * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 12 * M_m ^ 2 *
              (5 * (q : ℝ))) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by
          rw [pow_add]; ring
      _ ≤ (21 * (2 : ℝ) ^ 64) *
            ((n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 6 * ((n : ℝ) ^ (ε / 400)) ^ 12 *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 200)) * (2 * (n : ℝ) ^ (-(ε / 2))) := by gcongr
      _ = (21 * (2 : ℝ) ^ 64 * 2) *
            ((n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 6 * ((n : ℝ) ^ (ε / 400)) ^ 12 *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 200) * (n : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ (n : ℝ) ^ (ε / 400) *
            ((n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 400)) ^ 6 * ((n : ℝ) ^ (ε / 400)) ^ 12 *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 200) * (n : ℝ) ^ (-(ε / 2))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ (-(177 * ε / 400)) := by
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast _ 12, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_pos])
      _ = 1 := Real.rpow_zero _
  have hdecay_vert : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
      M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hc : (2 : ℝ) ^ 40 * 3 * 2 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (2 : ℝ) ^ 40 * 3 * 2 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    have hDV_rpow : (D_V : ℝ) ≤ (n : ℝ) ^ (ε / 400) := by
      have : (D_V : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : D_V ≤ D_V + 1)
      exact this.trans hD1_le_rpow
    calc _ = ((2 : ℝ) ^ 40 * 3) * (B_v * (2 : ℝ) ^ (4 * D_V) * (d : ℝ) ^ 3 *
              ((D_V + 1 : ℕ) : ℝ) ^ 6 * M_m ^ 2 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by
          rw [pow_add]; ring
      _ ≤ ((2 : ℝ) ^ 40 * 3) * ((n : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 400) *
              ((n : ℝ) ^ (ε / 400)) ^ 3 * ((n : ℝ) ^ (ε / 400)) ^ 6 * (n : ℝ) ^ (ε / 400) *
              (n : ℝ) ^ (ε / 400)) * (2 * (n : ℝ) ^ (-(ε / 2))) := by dsimp only [B_v]; gcongr
      _ = ((2 : ℝ) ^ 40 * 3 * 2) * ((n : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 400) *
              ((n : ℝ) ^ (ε / 400)) ^ 3 * ((n : ℝ) ^ (ε / 400)) ^ 6 * (n : ℝ) ^ (ε / 400) *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ (n : ℝ) ^ (ε / 400) * ((n : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 400) *
              ((n : ℝ) ^ (ε / 400)) ^ 3 * ((n : ℝ) ^ (ε / 400)) ^ 6 * (n : ℝ) ^ (ε / 400) *
              (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (-(ε / 2))) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (n : ℝ) ^ (-(137 * ε / 400)) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast _ 6, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_pos])
      _ = 1 := Real.rpow_zero _
  have hT_le := dense_nontrivial_trunc_le hε_pos hε_le_half hn_gt1 hn_ge4000 hd1
    hconst_rpow hD1_le_rpow hd_le_rpow hDV_lb
  exact ⟨prob_dense_renormalized_not_posSemidef_lt hn1 hd1 hDV1 hdDV hq1 hDV_le_q hq_log
    hp0 hp12 hnp_ge1 hk_pos hεp_pos hεp_le1 hBv_ge1 hWL_ge1 hMm_ge1 hMm hsep_cancel hWL_ok
    hdecay_mid hdecay_left hdecay_int hdecay_vert hT_le, h2_2DV⟩

/-- Helper: in the nontrivial dense regime (`2 ≤ D_SoS = ⌊δ * log d_deg⌋`,
`n^(1/2) ≤ d_deg ≤ n / 2`, `n / (8 * d_deg) < k ≤ n / d_deg^(1/2 + ε₂)`), the candidate moment
matrix yields a degree-`D_SoS` pseudoexpectation of objective `≥ (1 - 1 / √(log n)) * k` with
failure probability `< 1 / n`. -/
private theorem dense_nontrivial_fail_lt {n D_SoS : ℕ} {ε ε₂ d_deg k : ℝ}
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ 1 / 2) (hε_le_ε₂ : ε ≤ ε₂)
    (hlog_lo : 2000 / ε ≤ Real.log (n : ℝ))
    (hlog_rpow : 100 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 400))
    (hconst_rpow : (2 : ℝ) ^ 100 ≤ (n : ℝ) ^ (ε / 400))
    (hd_lo : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ d_deg)
    (hd_hi : d_deg ≤ (n : ℝ) / 2)
    (hD2 : 2 ≤ D_SoS)
    (hD_ub : (D_SoS : ℝ) ≤ (ε ^ 2 / 20000000) * Real.log d_deg)
    (hk_lo : (n : ℝ) / (8 * d_deg) < k)
    (hk_hi : k ≤ (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂)) :
    let p : ℝ := d_deg / (n : ℝ)
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      @ite ℝ (¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n))
        (Classical.propDecidable _) (1 : ℝ) 0) < 1 / (n : ℝ) := by
  classical
  intro p
  obtain ⟨_, hlog_pos, hn_gt1, hn_pos, hn_ge4000, hn1⟩ :=
    dense_log_basic_bounds hε_pos hε_le_half hlog_lo
  have hd_ge1 : (1 : ℝ) ≤ d_deg := (Real.one_le_rpow hn_gt1.le (by norm_num)).trans hd_lo
  have hd_pos : 0 < d_deg := by linarith only [hd_ge1]
  have hp0 : 0 < p := div_pos hd_pos hn_pos
  have hp12 : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hn_pos]; linarith only [hd_hi]
  have hp1 : p < 1 := by linarith only [hp12]
  have hk_pos : 0 < k := lt_trans (by positivity) hk_lo
  have hlog_le_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 400) := by
    linarith only [hlog_rpow, hlog_pos]
  set d : ℕ := (D_SoS + 1) / 2
  set D_V : ℕ := Nat.ceil ((320 / ε) * (d : ℝ)) + 2 * d
  set ε_p : ℝ := 1 / (20 * (n : ℝ) ^ 2)
  have hd1 : 1 ≤ d := by omega
  have hD_le_2d : D_SoS ≤ 2 * d := by omega
  have hDV1 : 1 ≤ D_V := by omega
  obtain ⟨hPSD_fail, h2_2DV⟩ := dense_nontrivial_psd_fail_lt hε_pos hε_le_half hε_le_ε₂
    hlog_lo hlog_rpow hconst_rpow hd_lo hd_hi hD2 hD_ub hk_lo hk_hi
  -- Objective concentration via `prob_candidateMomentMatrix_objective_ge_of_base`:
  set δ_obj : ℝ := 1 / Real.sqrt (Real.log (n : ℝ))
  set M_obj : ℝ := (2 : ℝ) ^ D_V
  have hδ_obj_pos : 0 < δ_obj := by positivity
  have hM_obj_pos : 0 < M_obj := by positivity
  have hM_obj_cond : ∀ m ≤ D_V, ((1 - p)⁻¹) ^ (m.choose 2) ≤ M_obj ^ m := fun m hm ↦ by
    have hinv2 : (1 - p)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hch : m.choose 2 ≤ D_V * m := by
      rw [Nat.choose_two_right]
      calc m * (m - 1) / 2 ≤ m * (m - 1) := Nat.div_le_self _ _
        _ ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
        _ ≤ D_V * m := Nat.mul_le_mul_right m hm
    calc ((1 - p)⁻¹) ^ (m.choose 2) ≤ (2 : ℝ) ^ (m.choose 2) :=
          pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv2 _
      _ ≤ (2 : ℝ) ^ (D_V * m) := pow_le_pow_right₀ (by norm_num) hch
      _ = M_obj ^ m := by dsimp only [M_obj]; rw [pow_mul]
  have hk2p_le : k ^ 2 * p ≤ (n : ℝ) ^ (1 - ε) := by
    have hsq := pow_le_pow_left₀ hk_pos.le hk_hi 2
    rw [div_pow, ← Real.rpow_natCast (d_deg ^ _) 2, ← Real.rpow_mul hd_pos.le] at hsq
    have h2eps : d_deg ^ (((1 : ℝ) / 2 + ε₂) * (2 : ℕ)) = d_deg * d_deg ^ (2 * ε₂) := by
      rw [show (((1 : ℝ) / 2 + ε₂) * (2 : ℕ)) = 1 + 2 * ε₂ by push_cast; ring,
        Real.rpow_add hd_pos, Real.rpow_one]
    have hd2_ge : (n : ℝ) ^ ε ≤ d_deg ^ (2 * ε₂) := by
      calc (n : ℝ) ^ ε = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 * ε) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ d_deg ^ (2 * ε) := Real.rpow_le_rpow (by positivity) hd_lo (by positivity)
        _ ≤ d_deg ^ (2 * ε₂) :=
            Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith only [hε_le_ε₂])
    rw [h2eps] at hsq
    calc k ^ 2 * p ≤ ((n : ℝ) ^ 2 / (d_deg * d_deg ^ (2 * ε₂))) * (d_deg / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq hp0.le
      _ = (n : ℝ) / d_deg ^ (2 * ε₂) := by
          have h1 : d_deg ^ (2 * ε₂) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
          field_simp [hn_pos.ne', hd_pos.ne', h1]
      _ ≤ (n : ℝ) / (n : ℝ) ^ ε :=
          div_le_div_of_nonneg_left hn_pos.le (Real.rpow_pos_of_pos hn_pos _) hd2_ge
      _ = (n : ℝ) ^ (1 - ε) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have hM_obj_sq : M_obj ^ 2 ≤ (n : ℝ) ^ (ε / 400) := by
    have : M_obj ^ 2 = (2 : ℝ) ^ (2 * D_V) := by dsimp only [M_obj]; rw [← pow_mul]; congr 1; ring
    rw [this]; exact h2_2DV
  have hM_obj_le : M_obj ≤ (n : ℝ) ^ (ε / 400) := by
    have : M_obj ≤ M_obj ^ 2 := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
    exact this.trans hM_obj_sq
  have hexp1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hk_small : 8 * Real.exp 1 * M_obj * k ^ 2 * p ≤ (n : ℝ) := by
    have hc : (8 : ℝ) * 3 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (8 : ℝ) * 3 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    calc 8 * Real.exp 1 * M_obj * k ^ 2 * p
        = (8 * Real.exp 1) * M_obj * (k ^ 2 * p) := by ring
      _ ≤ (8 * 3) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (1 - ε) := by gcongr
      _ ≤ (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (1 - ε) := by gcongr
      _ = (n : ℝ) ^ (1 - 398 * ε / 400) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_pos])
      _ = (n : ℝ) := Real.rpow_one _
  have hobj_fail := prob_candidateMomentMatrix_objective_ge_of_base hn1 hd1 hDV1 hk_pos hδ_obj_pos
    hp0 hp12 hM_obj_pos hM_obj_cond hk_small
  have hobj_lt : 16 * (Real.exp 1 * M_obj) ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) / δ_obj ^ 2 ≤
      1 / (2 * (n : ℝ)) := by
    have hδ_sq : δ_obj ^ 2 = 1 / Real.log (n : ℝ) := by
      dsimp only [δ_obj]; rw [div_pow, one_pow, Real.sq_sqrt hlog_pos.le]
    have hc : (16 : ℝ) * 9 * 2 ≤ (n : ℝ) ^ (ε / 400) :=
      (by norm_num : (16 : ℝ) * 9 * 2 ≤ (2 : ℝ) ^ 100).trans hconst_rpow
    have h3 : (Real.exp 1) ^ 2 ≤ 9 := by nlinarith only [hexp1, Real.exp_pos 1]
    rw [hδ_sq]
    have hrew : 16 * (Real.exp 1 * M_obj) ^ 2 * (k ^ 2 * p / (n : ℝ) ^ 2) / (1 / Real.log (n : ℝ)) =
        (16 * (Real.exp 1) ^ 2) * M_obj ^ 2 * Real.log (n : ℝ) * (k ^ 2 * p) / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne', hlog_pos.ne']
    rw [hrew, div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
    calc (16 * (Real.exp 1) ^ 2) * M_obj ^ 2 * Real.log (n : ℝ) * (k ^ 2 * p) * (2 * (n : ℝ))
        = (16 * (Real.exp 1) ^ 2 * 2) * M_obj ^ 2 * Real.log (n : ℝ) * (k ^ 2 * p) * (n : ℝ) := by
          ring
      _ ≤ (16 * 9 * 2) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (1 - ε) *
            (n : ℝ) := by gcongr
      _ ≤ (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (ε / 400) * (n : ℝ) ^ (1 - ε) *
            (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ (2 - 397 * ε / 400) := by
          have hn_rpow : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          conv_lhs => rhs; rw [hn_rpow]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε_pos])
      _ = 1 * (n : ℝ) ^ 2 := by
          rw [one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPSD_lt : 5 * ε_p ≤ 1 / (2 * (n : ℝ)) := by
    have heq : 5 * ε_p = 1 / (4 * (n : ℝ) ^ 2) := by dsimp only [ε_p]; field_simp [hn_pos.ne']; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn_ge4000, hn_pos]
  have hunion : Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            (1 - δ_obj) * k ≤ E.toLinearMap (indepSetObjective n)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if candidateMomentMatrixObjective n d D_V hd1 k p ω < (1 - δ_obj) * k
        then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases h1 : (renormalizedMomentMatrix n d D_V k p ω).PosSemidef
    · by_cases h2 : candidateMomentMatrixObjective n d D_V hd1 k p ω < (1 - δ_obj) * k
      · split_ifs <;> norm_num
      · push Not at h2
        have hcand_psd := candidateMomentMatrix_posSemidef_of_renormalized
          (div_pos hk_pos hn_pos) ω h1
        let E := pseudoExpectationOfMomentMatrix (G := edgeBoolEquiv n ω) hD_le_2d
          (candidateMomentMatrix n d D_V k p ω) hcand_psd
          (candidateMomentMatrix_isSoSSymmetric n d D_V k p ω)
          (candidateMomentMatrix_empty_eq_one n d D_V k p ω)
          (candidateMomentMatrix_feasible hp0 hp1 ω)
        have hobj_eq : E.toLinearMap (indepSetObjective n) =
            candidateMomentMatrixObjective n d D_V hd1 k p ω :=
          pseudoExpectationOfMomentMatrix_objective hD_le_2d hd1 _ _ _ _ _
        have hex : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            (1 - δ_obj) * k ≤ E.toLinearMap (indepSetObjective n) :=
          ⟨E, hobj_eq.symm ▸ h2⟩
        simp only [hex, not_true_eq_false, ↓reduceIte]
        split_ifs <;> norm_num
    · split_ifs <;> norm_num
  have hsum_half : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  have hPSD_fail' : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ if ¬ (renormalizedMomentMatrix n d D_V k p ω).PosSemidef then (1 : ℝ) else 0) <
      5 * ε_p :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
      hPSD_fail
  have hlt : Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - δ_obj) * k ≤ E.toLinearMap (indepSetObjective n)
      then (1 : ℝ) else 0) < 1 / (n : ℝ) := by
    linarith only [hunion, hPSD_fail', hobj_fail, hPSD_lt, hobj_lt, hsum_half]
  exact lt_of_eq_of_lt
    (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hlt

/-- **Dense-regime half of Theorem 1.2 (`thm:informal-logd`, `introduction.tex:196-207`)**:
for any `ε₂ > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every
`d_deg ∈ [n^(1/2), n/2]`, and every `0 ≤ k ≤ n / d_deg^(1/2 + ε₂)`, with probability at least
`1 - 1 / n` over `G ~ G(n, d_deg / n)` there exists a degree-`⌊δ * log d_deg⌋` pseudoexpectation
for `indepSetConstraints G` with objective value `≥ (1 - 1 / √(log n)) * k`. -/
theorem logd_sos_lower_bound_dense {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ d_deg k : ℝ,
        (n : ℝ) ^ ((1 : ℝ) / 2) ≤ d_deg →
        d_deg ≤ (n : ℝ) / 2 →
        0 ≤ k →
        k ≤ (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂) →
        ∃ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) = d_deg / (n : ℝ) ∧
          1 - 1 / (n : ℝ) ≤ ((erdosRenyiPMF n p hp).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G)
                  (Nat.floor (δ * Real.log d_deg)),
                (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                  E.toLinearMap (indepSetObjective n)}).toReal := by
  classical
  set ε : ℝ := min (1 / 2) ε₂
  have hε_pos : 0 < ε := lt_min (by norm_num) hε₂
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_ε₂ : ε ≤ ε₂ := min_le_right _ _
  set δ : ℝ := ε ^ 2 / 20000000
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_log_ge (2000 / ε)
  obtain ⟨N₂, hN₂⟩ := eventually_const_mul_log_le_rpow 100 (ε / 400) (by norm_num) (by positivity)
  obtain ⟨N₃, hN₃⟩ := eventually_const_le_rpow ((2 : ℝ) ^ 100) (ε / 400) (by positivity)
    (by positivity)
  refine ⟨δ, hδ_pos, max N₁ (max N₂ N₃), fun n hn d_deg k hd_lo hd_hi hk_nn hk_hi ↦ ?_⟩
  have hlog_lo : 2000 / ε ≤ Real.log (n : ℝ) := hN₁ n (le_trans (le_max_left _ _) hn)
  have hlog_rpow : 100 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 400) :=
    hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hconst_rpow : (2 : ℝ) ^ 100 ≤ (n : ℝ) ^ (ε / 400) :=
    hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  obtain ⟨_, _, hn_gt1, hn_pos, _, hn1⟩ := dense_log_basic_bounds hε_pos hε_le_half hlog_lo
  have hd_ge1 : (1 : ℝ) ≤ d_deg := (Real.one_le_rpow hn_gt1.le (by norm_num)).trans hd_lo
  have hd_pos : 0 < d_deg := by linarith only [hd_ge1]
  have hp0 : 0 < d_deg / (n : ℝ) := div_pos hd_pos hn_pos
  have hp12 : d_deg / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith only [hd_hi]
  have hp1 : d_deg / (n : ℝ) ≤ 1 := by linarith only [hp12]
  refine ⟨⟨d_deg / (n : ℝ), hp0.le⟩, hp1, rfl,
    erdosRenyiPMF_event_prob_ge_of_compl_le ⟨d_deg / (n : ℝ), hp0.le⟩ hp1 _ ?_⟩
  refine le_of_eq_of_le (b := Cslib.BitString.bernoulliAverage (d_deg / (n : ℝ))
    (fun ω : NonDiagEdge n → Bool ↦
      if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) (Nat.floor (δ * Real.log d_deg)),
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
      then (1 : ℝ) else 0))
    (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) ?_
  set D_SoS : ℕ := Nat.floor (δ * Real.log d_deg)
  have h1_sub_le : (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ k := by
    have : 0 ≤ 1 / Real.sqrt (Real.log (n : ℝ)) := by positivity
    nlinarith only [this, hk_nn]
  by_cases hD1 : D_SoS ≤ 1
  · have hzero : (fun ω : NonDiagEdge n → Bool ↦
        if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
        then (1 : ℝ) else 0) = fun _ ↦ 0 := by
      funext ω
      have hex : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n) :=
        ⟨pseudoExpectation_deg_le_one hn1 hD1 (edgeBoolEquiv n ω) k, by
          rw [pseudoExpectation_deg_le_one_objective]; exact h1_sub_le⟩
      exact ite_eq_right (not_not.mpr hex)
    rw [hzero, Cslib.BitString.bernoulliAverage_const]; positivity
  · by_cases hk_triv : k ≤ (n : ℝ) / (8 * d_deg)
    · have hnp_eq : (n : ℝ) * (d_deg / (n : ℝ)) = d_deg := mul_div_cancel₀ d_deg hn_pos.ne'
      have htriv := prob_trivial_regime_lower_bound (D_SoS := D_SoS) hn1 hp0 hp12
        (hnp_eq.symm ▸ hd_ge1) (hnp_eq.symm ▸ hk_triv)
      rw [hnp_eq] at htriv
      have hmono : Cslib.BitString.bernoulliAverage (d_deg / (n : ℝ))
            (fun ω : NonDiagEdge n → Bool ↦
              if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
                  (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
                  (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                    E.toLinearMap (indepSetObjective n)
              then (1 : ℝ) else 0) ≤
          Cslib.BitString.bernoulliAverage (d_deg / (n : ℝ))
            (fun ω : NonDiagEdge n → Bool ↦
              if ¬ ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
                  (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
                  k ≤ E.toLinearMap (indepSetObjective n)
              then (1 : ℝ) else 0) := by
        refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1 fun ω ↦ ?_
        by_cases h1 : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
            (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
            k ≤ E.toLinearMap (indepSetObjective n)
        · obtain ⟨E, hE⟩ := h1
          have hex' : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
              (indepSetConstraints (edgeBoolEquiv n ω)) D_SoS,
              (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                E.toLinearMap (indepSetObjective n) := ⟨E, h1_sub_le.trans hE⟩
          rw [ite_eq_right (not_not.mpr hex')]; split_ifs <;> norm_num
        · split_ifs <;> norm_num
      have hle_n : 1 / ((n : ℝ) * d_deg) ≤ 1 / (n : ℝ) :=
        one_div_le_one_div_of_le hn_pos (le_mul_of_one_le_right hn_pos.le hd_ge1)
      exact hmono.trans ((le_of_eq_of_le
        (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
        htriv).trans hle_n)
    · push Not at hD1 hk_triv
      have hD_ub : (D_SoS : ℝ) ≤ (ε ^ 2 / 20000000) * Real.log d_deg :=
        Nat.floor_le (mul_nonneg hδ_pos.le (Real.log_nonneg hd_ge1))
      exact (lt_of_eq_of_lt
        (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
        (dense_nontrivial_fail_lt hε_pos hε_le_half hε_le_ε₂ hlog_lo hlog_rpow hconst_rpow
          hd_lo hd_hi (by omega) hD_ub hk_triv hk_hi)).le

/-- Degree restriction of a `PseudoExpectation` to any lower degree `D₁ ≤ D₂`. -/
private def pseudoExpectationRestrict {n D₁ D₂ : ℕ} {G : SimpleGraph (Fin n)} (hD : D₁ ≤ D₂)
    (E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D₂) :
    Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D₁ where
  toLinearMap := E.toLinearMap
  map_one := E.map_one
  map_sq_nonneg := fun s hs ↦ E.map_sq_nonneg s (by omega)
  map_mul_eq_zero := fun f hf q hdeg ↦ E.map_mul_eq_zero f hf q (by omega)

/-- **Full Theorem 1.2 (`thm:informal-logd`, `introduction.tex:196-207`)**:
for any `ε₁, ε₂ > 0`, there exist `δ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, every expected
degree `d_deg ∈ [n^{ε₁}, n / 2]`, and every target `0 ≤ k ≤ n / d_deg^{1/2 + ε₂}`, with probability
at least `1 - 1 / n` over `G ~ G(n, d_deg / n)` there exists a degree-`⌊δ * log d_deg⌋`
pseudoexpectation for `indepSetConstraints G` with objective value `≥ (1 - 1 / √(log n)) * k`. -/
theorem logd_sos_lower_bound {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ d_deg k : ℝ,
        (n : ℝ) ^ ε₁ ≤ d_deg →
        d_deg ≤ (n : ℝ) / 2 →
        0 ≤ k →
        k ≤ (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂) →
        ∃ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) = d_deg / (n : ℝ) ∧
          1 - 1 / (n : ℝ) ≤ ((erdosRenyiPMF n p hp).toOuterMeasure
            {G : SimpleGraph (Fin n) |
              ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G)
                  (Nat.floor (δ * Real.log d_deg)),
                (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
                  E.toLinearMap (indepSetObjective n)}).toReal := by
  classical
  obtain ⟨δ_s, hδ_s, N_s, hsparse⟩ := logd_sos_lower_bound_sparse hε₁ hε₂
  obtain ⟨δ_d, hδ_d, N_d, hdense⟩ := logd_sos_lower_bound_dense hε₂
  set δ : ℝ := min δ_s δ_d
  have hδ_pos : 0 < δ := lt_min hδ_s hδ_d
  refine ⟨δ, hδ_pos, max (max N_s N_d) 2, fun n hn d_deg k hd_lo hd_hi hk_nn hk_hi ↦ ?_⟩
  have hn_s : N_s ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_d : N_d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hd_ge1 : (1 : ℝ) ≤ d_deg := (Real.one_le_rpow hn_gt1.le hε₁.le).trans hd_lo
  have hlogd_nn : 0 ≤ Real.log d_deg := Real.log_nonneg hd_ge1
  have hmono : ∀ (D₁ D₂ : ℕ) (hD : D₁ ≤ D₂) (p : ℝ≥0) (hp : p ≤ 1),
      ((erdosRenyiPMF n p hp).toOuterMeasure {G : SimpleGraph (Fin n) |
        ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D₂,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
            E.toLinearMap (indepSetObjective n)}).toReal ≤
      ((erdosRenyiPMF n p hp).toOuterMeasure {G : SimpleGraph (Fin n) |
        ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D₁,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤
            E.toLinearMap (indepSetObjective n)}).toReal := fun D₁ D₂ hD p hp ↦ by
    rw [erdosRenyiPMF_event_prob_eq_bernoulliAverage, erdosRenyiPMF_event_prob_eq_bernoulliAverage]
    refine Cslib.BitString.bernoulliAverage_mono p.2 hp fun ω ↦ ?_
    by_cases h : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
        (indepSetConstraints (edgeBoolEquiv n ω)) D₂,
        (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n)
    · obtain ⟨E, hE⟩ := h
      have h' : ∃ E : Cslib.Logic.PL.SOS.PseudoExpectation
          (indepSetConstraints (edgeBoolEquiv n ω)) D₁,
          (1 - 1 / Real.sqrt (Real.log (n : ℝ))) * k ≤ E.toLinearMap (indepSetObjective n) :=
        ⟨pseudoExpectationRestrict hD E, hE⟩
      rw [ite_eq_left ⟨E, hE⟩, ite_eq_left h']
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  by_cases hle : d_deg ≤ (n : ℝ) ^ ((1 : ℝ) / 2)
  · obtain ⟨p, hp, hpeq, hprob⟩ := hsparse n hn_s d_deg k hd_lo hle hk_nn hk_hi
    have hD : Nat.floor (δ * Real.log d_deg) ≤ Nat.floor (δ_s * Real.log d_deg) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogd_nn)
    exact ⟨p, hp, hpeq, hprob.trans (hmono _ _ hD p hp)⟩
  · push Not at hle
    obtain ⟨p, hp, hpeq, hprob⟩ := hdense n hn_d d_deg k hle.le hd_hi hk_nn hk_hi
    have hD : Nat.floor (δ * Real.log d_deg) ≤ Nat.floor (δ_d * Real.log d_deg) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogd_nn)
    exact ⟨p, hp, hpeq, hprob.trans (hmono _ _ hD p hp)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness for Theorem 1.2 -/

/-- Unconditional non-degenerate joint-hypothesis witness for `logd_sos_lower_bound`:
for any `ε₁ ≤ 1/2`, `ε₂ ≤ 1/4`, `δ > 0`, and `N₀ : ℕ`, there exist concrete `n ≥ N₀`,
dense degree `d_deg = n^(3/4) ∈ [n^{ε₁}, n/2]`, nontrivial SoS degree `⌊δ * log d_deg⌋ ≥ 2`, and
nontrivial target `k > n / (8 * d_deg)` satisfying all hypotheses of `logd_sos_lower_bound`. -/
theorem logd_hypotheses_nonvacuous {ε₁ ε₂ δ : ℝ} (hε₁_le : ε₁ ≤ 1 / 2)
    (hε₂_le : ε₂ ≤ 1 / 4) (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ (n : ℕ) (d_deg k : ℝ),
      N₀ ≤ n ∧
      (n : ℝ) ^ ε₁ ≤ d_deg ∧
      d_deg ≤ (n : ℝ) / 2 ∧
      2 ≤ Nat.floor (δ * Real.log d_deg) ∧
      (n : ℝ) / (8 * d_deg) < k ∧
      k ≤ (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂) := by
  obtain ⟨N₁, hN₁⟩ := eventually_log_ge (4 / δ)
  let n : ℕ := max (max N₀ N₁) 16
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn16 : 16 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  let d_deg : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4)
  let k : ℝ := (n : ℝ) / d_deg ^ ((1 : ℝ) / 2 + ε₂)
  have hd_pos : 0 < d_deg := Real.rpow_pos_of_pos hn_pos _
  refine ⟨n, d_deg, k, hn0, ?_, ?_, ?_, ?_, le_rfl⟩
  · exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith only [hε₁_le])
  · have h2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = (16 : ℝ) ^ ((1 : ℝ) / 4) := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h16R (by norm_num)
    rw [le_div_iff₀ (by norm_num)]
    calc d_deg * 2 ≤ d_deg * (n : ℝ) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h2 hd_pos.le
      _ = (n : ℝ) := by dsimp only [d_deg]; rw [← Real.rpow_add hn_pos]; norm_num
  · refine Nat.le_floor ?_
    have hlog_d : Real.log d_deg = ((3 : ℝ) / 4) * Real.log (n : ℝ) := by
      dsimp only [d_deg]; rw [Real.log_rpow hn_pos]
    have hlog_n : 4 / δ ≤ Real.log (n : ℝ) := hN₁ n hn1
    rw [hlog_d]
    have h1 : δ * ((3 : ℝ) / 4 * (4 / δ)) = 3 := by field_simp [hδ.ne']
    have h2 : δ * ((3 : ℝ) / 4 * (4 / δ)) ≤ δ * ((3 : ℝ) / 4 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_n (by norm_num)) hδ.le
    push_cast; linarith only [h1, h2]
  · refine div_lt_div_of_pos_left hn_pos (by positivity) ?_
    have hpow_le : d_deg ^ ((1 : ℝ) / 2 + ε₂) ≤ d_deg ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hn_gt1.le (by norm_num))
        (by linarith only [hε₂_le])
    have hd_split : d_deg = d_deg ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 16) := by
      dsimp only [d_deg]
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
    have h8 : (1 : ℝ) < 8 * (n : ℝ) ^ ((3 : ℝ) / 16) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 16) := Real.one_le_rpow hn_gt1.le (by norm_num)
      linarith only [hge1]
    calc d_deg ^ ((1 : ℝ) / 2 + ε₂) ≤ d_deg ^ ((3 : ℝ) / 4) := hpow_le
      _ = d_deg ^ ((3 : ℝ) / 4) * 1 := (mul_one _).symm
      _ < d_deg ^ ((3 : ℝ) / 4) * (8 * (n : ℝ) ^ ((3 : ℝ) / 16)) :=
          mul_lt_mul_of_pos_left h8 (Real.rpow_pos_of_pos hd_pos _)
      _ = 8 * (d_deg ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 16)) := by ring
      _ = 8 * d_deg := by rw [← hd_split]

end Papers.arxiv_2111_09250
