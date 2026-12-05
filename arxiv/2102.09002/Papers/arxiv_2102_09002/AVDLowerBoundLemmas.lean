module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09002.TailInequalities
import Papers.arxiv_2102_09002.ReverseChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 Technical Lemmas: Thresholds `L`, `U` and Binomial Estimates

This module formalizes the threshold definitions (`lbL`, `lbU`) and Lemmas 14–20 (including
Claim 17) from Section 5 of Caragiannis, Christodoulou, and Protopapas (`arXiv:2102.09002`,
`main.tex:822-973`).
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

public section


/-! ### Thresholds `L` and `U` (`main.tex:824`) -/

/-- Lower threshold `L` from Section 5 (`main.tex:824`): the lowest integer `c ≤ n` such that
`Pr[Bin(n, 1/2) > c] < 1 / (n √2)`. -/
noncomputable def lbL (n : ℕ) : ℕ := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} < 1 / ((n : ℝ) * Real.sqrt 2)
  exact if h : S.Nonempty then S.min' h else n

/-- Upper threshold `U` from Section 5 (`main.tex:824`): the lowest integer `c ≤ n` such that
`Pr[Bin(n, 1/2) > c] ≤ 1 / (3 e² n √6)`. -/
noncomputable def lbU (n : ℕ) : ℕ := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} ≤ 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)
  exact if h : S.Nonempty then S.min' h else n

private theorem binomial_half_gt_n_eq_zero (n : ℕ) :
    Bin(n, halfI).real {m | n < m} = 0 := by
  classical
  rw [binomial_real_setOf_eq_sum]
  have hf : (Finset.Iic n).filter (fun m : ℕ ↦ n < m) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]; omega
  rw [hf, Finset.sum_empty]

/-- `lbL n ≤ n`. -/
theorem lbL_le_n (n : ℕ) : lbL n ≤ n := by
  classical
  unfold lbL
  dsimp only
  split_ifs with h
  · exact Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact le_rfl

/-- `lbU n ≤ n`. -/
theorem lbU_le_n (n : ℕ) : lbU n ≤ n := by
  classical
  unfold lbU
  dsimp only
  split_ifs with h
  · exact Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact le_rfl

/-- Defining strict tail bound at `lbL n`: for `n ≥ 1`, `Pr[B > L] < 1 / (n √2)`. -/
theorem binomial_gt_lbL_lt {n : ℕ} (hn : 1 ≤ n) :
    Bin(n, halfI).real {m | lbL n < m} < 1 / ((n : ℝ) * Real.sqrt 2) := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} < 1 / ((n : ℝ) * Real.sqrt 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnS : n ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Iic, le_rfl, true_and, binomial_half_gt_n_eq_zero]
    positivity
  have hS : S.Nonempty := ⟨n, hnS⟩
  have hL : lbL n = S.min' hS := by
    unfold lbL; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
  rw [hL]
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

/-- Minimality of `lbL n`: if `1 ≤ lbL n`, then `1 / (n √2) ≤ Pr[B ≥ L]`. -/
theorem binomial_ge_lbL_ge {n : ℕ} (hL1 : 1 ≤ lbL n) :
    1 / ((n : ℝ) * Real.sqrt 2) ≤ Bin(n, halfI).real {m | lbL n ≤ m} := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} < 1 / ((n : ℝ) * Real.sqrt 2)
  have hnotmem : lbL n - 1 ∉ S := by
    intro hmem
    have hS : S.Nonempty := ⟨lbL n - 1, hmem⟩
    have hL : lbL n = S.min' hS := by
      unfold lbL; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
    have hle : S.min' hS ≤ lbL n - 1 := Finset.min'_le S _ hmem
    omega
  have hle_n : lbL n - 1 ≤ n := le_trans (Nat.sub_le _ 1) (lbL_le_n n)
  have hnotlt : ¬ (Bin(n, halfI).real {m | lbL n - 1 < m} < 1 / ((n : ℝ) * Real.sqrt 2)) :=
    fun hlt ↦ hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hle_n, hlt⟩)
  push Not at hnotlt
  have hset : {m : ℕ | lbL n - 1 < m} = {m : ℕ | lbL n ≤ m} := by
    ext m; simp only [Set.mem_ofPred_eq]; omega
  rwa [hset] at hnotlt

/-- Defining upper-tail bound at `lbU n`: for `n ≥ 1`, `Pr[B > U] ≤ 1 / (3 e² n √6)`. -/
theorem binomial_gt_lbU_le {n : ℕ} (hn : 1 ≤ n) :
    Bin(n, halfI).real {m | lbU n < m} ≤
      1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} ≤ 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnS : n ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Iic, le_rfl, true_and, binomial_half_gt_n_eq_zero]
    positivity
  have hS : S.Nonempty := ⟨n, hnS⟩
  have hU : lbU n = S.min' hS := by
    unfold lbU; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
  rw [hU]
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

/-- Optimality of `lbU n`: any `c ≤ n` with `Pr[B > c] ≤ 1 / (3 e² n √6)` satisfies `lbU n ≤ c`. -/
theorem lbU_le_of_gt_le {n c : ℕ} (hc : c ≤ n)
    (htail : Bin(n, halfI).real {m | c < m} ≤
      1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)) :
    lbU n ≤ c := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} ≤ 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hc, htail⟩
  have hS : S.Nonempty := ⟨c, hcS⟩
  have hU : lbU n = S.min' hS := by
    unfold lbU; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
  rw [hU]
  exact Finset.min'_le S c hcS

/-- Minimality of `lbU n`: if `1 ≤ lbU n`, then `1 / (3 e² n √6) < Pr[B ≥ U]`. -/
theorem binomial_ge_lbU_gt {n : ℕ} (hU1 : 1 ≤ lbU n) :
    1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) <
      Bin(n, halfI).real {m | lbU n ≤ m} := by
  classical
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} ≤ 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)
  have hnotmem : lbU n - 1 ∉ S := by
    intro hmem
    have hS : S.Nonempty := ⟨lbU n - 1, hmem⟩
    have hU : lbU n = S.min' hS := by
      unfold lbU; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
    have hle : S.min' hS ≤ lbU n - 1 := Finset.min'_le S _ hmem
    omega
  have hle_n : lbU n - 1 ≤ n := le_trans (Nat.sub_le _ 1) (lbU_le_n n)
  have hnotle : ¬ (Bin(n, halfI).real {m | lbU n - 1 < m} ≤
      1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6)) :=
    fun hle ↦ hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hle_n, hle⟩)
  push Not at hnotle
  have hset : {m : ℕ | lbU n - 1 < m} = {m : ℕ | lbU n ≤ m} := by
    ext m; simp only [Set.mem_ofPred_eq]; omega
  rwa [hset] at hnotle

/-- For `n ≥ 1`, `lbL n ≤ lbU n`. -/
theorem lbL_le_lbU {n : ℕ} (hn : 1 ≤ n) : lbL n ≤ lbU n := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthr_lt : 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) <
      1 / ((n : ℝ) * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt 2 ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by norm_num)
    have he2 : (1 : ℝ) < (Real.exp 1) ^ 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hstep1 : (n : ℝ) * Real.sqrt 2 ≤ (n : ℝ) * Real.sqrt 6 :=
      mul_le_mul_of_nonneg_left hsq hn_pos.le
    have hstep2 : (n : ℝ) * Real.sqrt 6 < 3 * (Real.exp 1) ^ 2 * ((n : ℝ) * Real.sqrt 6) := by
      have : 0 < (n : ℝ) * Real.sqrt 6 := mul_pos hn_pos (lt_of_lt_of_le hsq2_pos hsq)
      nlinarith
    linarith
  have hU_lt : Bin(n, halfI).real {m | lbU n < m} < 1 / ((n : ℝ) * Real.sqrt 2) :=
    lt_of_le_of_lt (binomial_gt_lbU_le hn) hthr_lt
  let S := (Finset.Iic n).filter fun c ↦
    Bin(n, halfI).real {m | c < m} < 1 / ((n : ℝ) * Real.sqrt 2)
  have hUS : lbU n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (lbU_le_n n), hU_lt⟩
  have hS : S.Nonempty := ⟨lbU n, hUS⟩
  have hL : lbL n = S.min' hS := by
    unfold lbL; dsimp only; exact dite_eq_left_of_eq_true (eq_true hS)
  rw [hL]
  exact Finset.min'_le S (lbU n) hUS

/-! ### Lemmas 14–15: Bounds on `L` and `U` (`\label{lem:lb-step1}`, `\label{lem:chernoff-U}`) -/

private theorem log_div_six_mul_le_hundredth {n : ℕ} (hn : 80 ≤ n) :
    Real.log (n : ℝ) / (6 * (n : ℝ)) ≤ 1 / 100 := by
  have hnr : (80 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog80 : Real.log 80 ≤ 9 / 2 := by
    have hpow : (80 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 9 := by
      calc (80 : ℝ) ^ 2 ≤ (2.7182 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
    have hexp9 : (80 : ℝ) ≤ Real.exp (9 / 2) := by
      have hsq : (80 : ℝ) ^ 2 ≤ (Real.exp (9 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h9 : ((2 : ℕ) : ℝ) * (9 / 2 : ℝ) = 9 := by norm_num
        rw [h9]
        simpa [← Real.exp_nat_mul] using hpow
      exact le_of_sq_le_sq hsq (Real.exp_pos _).le
    calc Real.log 80 ≤ Real.log (Real.exp (9 / 2)) := Real.log_le_log (by norm_num) hexp9
      _ = 9 / 2 := Real.log_exp _
  have hlog_n : Real.log (n : ℝ) ≤ Real.log 80 + (n : ℝ) / 80 - 1 := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 80))
    rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hsub
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **Lemma 14 (`\label{lem:lb-step1}`, `main.tex:838-846`)**:
For all `n ≥ 80`, `L ≥ n / 2 + √(n ln n / 6)`. -/
theorem lbL_ge {n : ℕ} (hn : 80 ≤ n) :
    (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) ≤ (lbL n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set δ : ℝ := Real.sqrt (Real.log (n : ℝ) / (6 * (n : ℝ)))
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ1 : δ ≤ 1 / 10 := by
    have hsq : Real.log (n : ℝ) / (6 * (n : ℝ)) ≤ (1 / 10 : ℝ) ^ 2 := by
      have := log_div_six_mul_le_hundredth hn
      linarith
    calc δ ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / 10 := Real.sqrt_sq (by norm_num)
  have hτ_eq :
      (n : ℝ) * (1 / 2 + δ) = (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
    have hnδ : (n : ℝ) * δ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
      calc (n : ℝ) * δ
          = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (Real.log (n : ℝ) / (6 * (n : ℝ))) := by
            rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * (Real.log (n : ℝ) / (6 * (n : ℝ)))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := by
            congr 1; field_simp [ne_of_gt hn_pos]
    linarith
  have hinv := inverse_chernoff (n := n) (by omega) hδ0 hδ1
  have hrhs_eq :
      (1 / Real.sqrt (2 * (n : ℝ))) * Real.exp (-3 * δ ^ 2 * (n : ℝ)) =
        1 / ((n : ℝ) * Real.sqrt 2) := by
    have hδ2 : δ ^ 2 = Real.log (n : ℝ) / (6 * (n : ℝ)) := Real.sq_sqrt (by positivity)
    have harg : -3 * δ ^ 2 * (n : ℝ) = -((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
      rw [hδ2]; field_simp [ne_of_gt hn_pos]; ring
    rw [harg, Real.exp_neg]
    have hexp_half : Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) := by
      rw [mul_comm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
    rw [hexp_half, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos),
      ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith [hsqn]
  have htail : 1 / ((n : ℝ) * Real.sqrt 2) ≤
      Bin(n, halfI).real
        {m | (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) ≤ (m : ℝ)} := by
    rw [← hrhs_eq, ← hτ_eq]
    exact hinv
  by_contra hlt
  push Not at hlt
  have hsub : {m : ℕ | (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) ≤ (m : ℝ)} ⊆
      {m : ℕ | lbL n < m} := by
    intro m hm
    simp only [Set.mem_ofPred_eq] at hm ⊢
    exact_mod_cast lt_of_lt_of_le hlt hm
  have hge : 1 / ((n : ℝ) * Real.sqrt 2) ≤ Bin(n, halfI).real {m | lbL n < m} :=
    htail.trans (measureReal_mono hsub)
  linarith [binomial_gt_lbL_lt (n := n) (by omega)]

/-- Auxiliary bound for `n ≥ 5000`: `Real.log n ≤ n / 324` (so `√(n ln n) ≤ n / 18`). -/
private theorem log_le_div_324 {n : ℕ} (hn : 5000 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) / 324 := by
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog5000 : Real.log 5000 ≤ 9 := by
    have hexp9 : (5000 : ℝ) ≤ Real.exp 9 := by
      calc (5000 : ℝ) ≤ (2.7182 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 5000 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) hexp9
      _ = 9 := Real.log_exp 9
  have hsub := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 5000))
  rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hsub
  linarith

/-- **Lemma 15 (`\label{lem:chernoff-U}`, `main.tex:848-854`)**:
For all `n ≥ 5000`, `U ≤ n / 2 + √(n ln n)`. -/
theorem lbU_le {n : ℕ} (hn : 5000 ≤ n) :
    (lbU n : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set w : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hw_sq : w ^ 2 = (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hw_le : w ≤ (n : ℝ) / 18 := by
    have hsq : w ^ 2 ≤ ((n : ℝ) / 18) ^ 2 := by
      rw [hw_sq]
      have := log_le_div_324 hn
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  set c₀ : ℕ := Nat.floor ((n : ℝ) / 2 + w)
  have hc₀_le_real : (c₀ : ℝ) ≤ (n : ℝ) / 2 + w := Nat.floor_le (by positivity)
  have hc₀_le_n : c₀ ≤ n := by
    have : (c₀ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have htail_c₀ : Bin(n, halfI).real {m | c₀ < m} ≤
      1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) := by
    have hsub : {m : ℕ | c₀ < m} ⊆ {m : ℕ | (n : ℝ) / 2 + w ≤ (m : ℝ)} := by
      intro m hm
      simp only [Set.mem_ofPred_eq] at hm ⊢
      have h1 : (n : ℝ) / 2 + w < (c₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (c₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hok := chernoff_okamoto_upper n halfI
      (by rw [coe_halfI]; linarith) (x := (n : ℝ) / 2 + w)
      (by rw [coe_halfI]; linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))])
    have hexp_eq :
        Real.exp (-(((n : ℝ) / 2 + w - (n : ℝ) * (halfI : ℝ)) ^ 2 * (n : ℝ)) /
          (2 * ((n : ℝ) * (halfI : ℝ)) * ((n : ℝ) - (n : ℝ) * (halfI : ℝ)))) =
        1 / ((n : ℝ) ^ 2) := by
      rw [coe_halfI]
      have harg : -(((n : ℝ) / 2 + w - (n : ℝ) * (1 / 2)) ^ 2 * (n : ℝ)) /
          (2 * ((n : ℝ) * (1 / 2)) * ((n : ℝ) - (n : ℝ) * (1 / 2))) =
          -(((2 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        have hdiff : (n : ℝ) / 2 + w - (n : ℝ) * (1 / 2) = w := by ring
        rw [hdiff, hw_sq]
        push_cast
        field_simp [ne_of_gt hn_pos]
        ring
      rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    rw [hexp_eq] at hok
    have hcmp : 1 / ((n : ℝ) ^ 2) ≤ 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have he2 : (Real.exp 1) ^ 2 ≤ (2.7183 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      have hsq6 : Real.sqrt 6 ≤ 5 / 2 := by
        have : Real.sqrt 6 ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq this (by norm_num)
      have hprod : 3 * (Real.exp 1) ^ 2 * Real.sqrt 6 ≤ 5000 := by
        have h1 : 3 * (Real.exp 1) ^ 2 ≤ 3 * (2.7183 : ℝ) ^ 2 := by linarith
        nlinarith [Real.sqrt_nonneg 6]
      nlinarith
    exact ((measureReal_mono hsub).trans hok).trans hcmp
  have hU_le : (lbU n : ℝ) ≤ (c₀ : ℝ) := Nat.cast_le.mpr (lbU_le_of_gt_le hc₀_le_n htail_c₀)
  linarith

/-! ### Lemma 16 & Claim 17 (`\label{lem:lb-step2}`, `\label{claim:expo}`) -/

/-- Adjacent `Bin(n, 1/2)` singleton ratio:
`Pr[B = k + 1] * (k + 1) = Pr[B = k] * (n - k)`. -/
private theorem binomial_half_step (n k : ℕ) (hk : k < n) :
    Bin(n, halfI).real {k + 1} * ((k + 1 : ℕ) : ℝ) =
      Bin(n, halfI).real {k} * ((n - k : ℕ) : ℝ) := by
  rw [binomial_half_real_singleton hk, binomial_half_real_singleton (le_of_lt hk)]
  have hch : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hnat : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
      have := Nat.choose_succ_right_eq n k; linarith
    exact_mod_cast hnat
  calc (n.choose (k + 1) : ℝ) * (2 : ℝ)⁻¹ ^ n * ((k + 1 : ℕ) : ℝ)
      = ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ n := by ring
    _ = ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ n := by rw [hch]
    _ = (n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n * ((n - k : ℕ) : ℝ) := by ring

/-- **Lemma 16 (`\label{lem:lb-step2}`, `main.tex:856-875`)**:
For `B ~ Bin(n, 1/2)` with `n ≥ 80` and every `x ≥ lbL n`,
`Pr[B = x] ≥ ((2 L - n) / n) Pr[B ≥ x]`. -/
theorem binomial_half_eq_ge_mul_ge {n x : ℕ} (hn : 80 ≤ n) (hx : lbL n ≤ x) :
    ((2 * (lbL n : ℝ) - (n : ℝ)) / (n : ℝ)) * Bin(n, halfI).real {m | x ≤ m} ≤
      Bin(n, halfI).real {x} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL_ge := lbL_ge hn
  have hL_gt_half : (n : ℝ) / 2 < (lbL n : ℝ) := by
    have : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hL_pos : (0 : ℝ) < (lbL n : ℝ) := by linarith
  by_cases hxn : n < x
  · have hzero : Bin(n, halfI).real {m | x ≤ m} = 0 := by
      classical
      rw [binomial_real_setOf_eq_sum]
      have hf : (Finset.Iic n).filter (fun m : ℕ ↦ x ≤ m) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false]; omega
      rw [hf, Finset.sum_empty]
    rw [hzero, mul_zero]
    exact measureReal_nonneg
  push Not at hxn
  set r : ℝ := ((n : ℝ) - (lbL n : ℝ)) / (lbL n : ℝ)
  have hr_nn : 0 ≤ r :=
    div_nonneg (by have : (lbL n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (lbL_le_n n); linarith) hL_pos.le
  have hr_lt1 : r < 1 := by
    rw [div_lt_one hL_pos]; linarith
  have hstep : ∀ d : ℕ, x + d ≤ n →
      Bin(n, halfI).real {x + d} ≤ r ^ d * Bin(n, halfI).real {x} := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hxd
      have hlt : x + d < n := by omega
      have hid := binomial_half_step n (x + d) hlt
      have hxd1_pos : (0 : ℝ) < ((x + d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq : Bin(n, halfI).real {x + d + 1} =
          (((n - (x + d) : ℕ) : ℝ) / ((x + d + 1 : ℕ) : ℝ)) * Bin(n, halfI).real {x + d} := by
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hxd1_pos)]
        linarith
      have hratio_le : ((n - (x + d) : ℕ) : ℝ) / ((x + d + 1 : ℕ) : ℝ) ≤ r := by
        rw [Nat.cast_sub (le_of_lt hlt)]
        simp only [r]
        rw [div_le_div_iff₀ hxd1_pos hL_pos]
        have hLx : (lbL n : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hx
        push_cast
        have hLxd : (lbL n : ℝ) ≤ (x : ℝ) + (d : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) d]
        have hLn : (lbL n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (lbL_le_n n)
        nlinarith only [hLxd, hL_pos, hn_pos, hLn]
      rw [show x + (d + 1) = x + d + 1 by omega, heq]
      calc (((n - (x + d) : ℕ) : ℝ) / ((x + d + 1 : ℕ) : ℝ)) * Bin(n, halfI).real {x + d}
          ≤ r * (r ^ d * Bin(n, halfI).real {x}) :=
            mul_le_mul hratio_le (ih (by omega)) measureReal_nonneg hr_nn
        _ = r ^ (d + 1) * Bin(n, halfI).real {x} := by rw [pow_succ']; ring
  have htail_sum : Bin(n, halfI).real {m | x ≤ m} =
      ∑ d ∈ Finset.range (n - x + 1), Bin(n, halfI).real {x + d} := by
    have hdisj : Set.PairwiseDisjoint (Finset.range (n - x + 1) : Set ℕ)
        (fun d : ℕ ↦ ({x + d} : Set ℕ)) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr (by omega)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    have hdiff : Bin(n, halfI).real {m | x ≤ m} = Bin(n, halfI).real {m | x ≤ m ∧ m ≤ n} := by
      have hsub : {m : ℕ | x ≤ m} = {m : ℕ | x ≤ m ∧ m ≤ n} ∪ {m : ℕ | n < m} := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
      have hdisj2 : Disjoint {m : ℕ | x ≤ m ∧ m ≤ n} {m : ℕ | n < m} := by
        rw [Set.disjoint_left]; intro m hm1 hm2; simp only [Set.mem_ofPred_eq] at hm1 hm2; omega
      rw [hsub, measureReal_union hdisj2 MeasurableSet.of_discrete, binomial_half_gt_n_eq_zero,
        add_zero]
    rw [hdiff]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨m - x, by omega, by omega⟩
    · rintro ⟨d, hd, rfl⟩; omega
  have hgeom : (∑ d ∈ Finset.range (n - x + 1), r ^ d) ≤
      (lbL n : ℝ) / (2 * (lbL n : ℝ) - (n : ℝ)) := by
    have hsum := geom_sum_eq (ne_of_lt hr_lt1) (n - x + 1)
    rw [hsum]
    have h1r : 1 - r = (2 * (lbL n : ℝ) - (n : ℝ)) / (lbL n : ℝ) := by
      simp only [r]; field_simp [ne_of_gt hL_pos]; ring
    have hpos : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hle1 : (r ^ (n - x + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have heq : (r ^ (n - x + 1) - 1) / (r - 1) = (1 - r ^ (n - x + 1)) / (1 - r) := by
        field_simp [ne_of_gt hpos, sub_ne_zero.mpr (ne_of_lt hr_lt1)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (n - x + 1)]) hpos.le
    refine hle1.trans_eq ?_
    rw [h1r, one_div_div]
  have hbound : Bin(n, halfI).real {m | x ≤ m} ≤
      ((n : ℝ) / (2 * (lbL n : ℝ) - (n : ℝ))) * Bin(n, halfI).real {x} := by
    have hL_le_n : (lbL n : ℝ) / (2 * (lbL n : ℝ) - (n : ℝ)) ≤
        (n : ℝ) / (2 * (lbL n : ℝ) - (n : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (lbL_le_n n)) (by linarith)
    calc Bin(n, halfI).real {m | x ≤ m}
        = ∑ d ∈ Finset.range (n - x + 1), Bin(n, halfI).real {x + d} := htail_sum
      _ ≤ ∑ d ∈ Finset.range (n - x + 1), r ^ d * Bin(n, halfI).real {x} :=
          Finset.sum_le_sum fun d hd ↦ hstep d (by have := Finset.mem_range.mp hd; omega)
      _ = (∑ d ∈ Finset.range (n - x + 1), r ^ d) * Bin(n, halfI).real {x} :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((lbL n : ℝ) / (2 * (lbL n : ℝ) - (n : ℝ))) * Bin(n, halfI).real {x} :=
          mul_le_mul_of_nonneg_right hgeom measureReal_nonneg
      _ ≤ ((n : ℝ) / (2 * (lbL n : ℝ) - (n : ℝ))) * Bin(n, halfI).real {x} :=
          mul_le_mul_of_nonneg_right hL_le_n measureReal_nonneg
  have h2Ln_pos : 0 < 2 * (lbL n : ℝ) - (n : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound
    (div_nonneg h2Ln_pos.le hn_pos.le)
  refine hmul.trans_eq ?_
  field_simp [ne_of_gt hn_pos, ne_of_gt h2Ln_pos]

/-- **Claim 17 (`\label{claim:expo}`, `main.tex:879-891`)**:
For `B ~ Bin(n, 1/2)` and integers `x ≤ y < n`,
`Pr[B = x] ≤ (y / (n - y))^(y - x) Pr[B = y]`. -/
theorem binomial_half_eq_le_pow_mul {n x y : ℕ} (hxy : x ≤ y) (hyn : y < n) :
    Bin(n, halfI).real {x} ≤
      ((y : ℝ) / ((n : ℝ) - (y : ℝ))) ^ (y - x) * Bin(n, halfI).real {y} := by
  have hny_pos : (0 : ℝ) < (n : ℝ) - (y : ℝ) := by
    have : (y : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hyn
    linarith
  set r : ℝ := (y : ℝ) / ((n : ℝ) - (y : ℝ))
  have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg y) hny_pos.le
  have hind : ∀ d : ℕ, d ≤ y →
      Bin(n, halfI).real {y - d} ≤ r ^ d * Bin(n, halfI).real {y} := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdy
      have hlt : y - (d + 1) < n := by omega
      have hsucc : y - (d + 1) + 1 = y - d := by omega
      have hid := binomial_half_step n (y - (d + 1)) hlt
      rw [hsucc] at hid
      have hden_pos : (0 : ℝ) < ((n - (y - (d + 1)) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have heq : Bin(n, halfI).real {y - (d + 1)} =
          (((y - d : ℕ) : ℝ) / ((n - (y - (d + 1)) : ℕ) : ℝ)) * Bin(n, halfI).real {y - d} := by
        rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hden_pos)]
        linarith
      have hratio_le : ((y - d : ℕ) : ℝ) / ((n - (y - (d + 1)) : ℕ) : ℝ) ≤ r := by
        simp only [r]
        rw [div_le_div_iff₀ hden_pos hny_pos]
        have h1 : ((y - d : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (Nat.sub_le y d)
        have h2 : (n : ℝ) - (y : ℝ) ≤ ((n - (y - (d + 1)) : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
          have : ((y - (d + 1) : ℕ) : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr (Nat.sub_le y _)
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (y - d), hny_pos]
      rw [heq]
      calc (((y - d : ℕ) : ℝ) / ((n - (y - (d + 1)) : ℕ) : ℝ)) * Bin(n, halfI).real {y - d}
          ≤ r * (r ^ d * Bin(n, halfI).real {y}) :=
            mul_le_mul hratio_le (ih (by omega)) measureReal_nonneg hr_nn
        _ = r ^ (d + 1) * Bin(n, halfI).real {y} := by rw [pow_succ']; ring
  have hres := hind (y - x) (Nat.sub_le y x)
  rwa [Nat.sub_sub_self hxy] at hres

/-! ### Lemmas 18–20 (`\label{lem:pdf-vs-one-minus-cdf-p-equals-half}`, `\label{lem:lb-step3}`,
`\label{lem:n-1}`) -/

/-- **Lemma 18 (`\label{lem:pdf-vs-one-minus-cdf-p-equals-half}`, `main.tex:893-941`)**:
For `B ~ Bin(n, 1/2)` with `n ≥ 5000`,
`Pr[B = U] ≤ (8 / (3 e √6)) (√(ln n) / n^(3/2))`. -/
theorem binomial_half_eq_lbU_le {n : ℕ} (hn : 5000 ≤ n) :
    Bin(n, halfI).real {lbU n} ≤
      (8 / (3 * Real.exp 1 * Real.sqrt 6)) *
        (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog8 : (8 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp8 : Real.exp 8 ≤ (n : ℝ) := by
      calc Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.7183 : ℝ) ^ 8 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 8
        _ ≤ 5000 := by norm_num
        _ ≤ (n : ℝ) := hnr
    calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 8) hexp8
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hU_le := lbU_le hn
  set s : ℝ := Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
  have hs_le : s ≤ (n : ℝ) / 18 := by
    have hsq : s ^ 2 ≤ ((n : ℝ) / 18) ^ 2 := by
      rw [hs_sq]; have := log_le_div_324 hn; nlinarith only [this, hn_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have hs_ge : (200 : ℝ) ≤ s := by
    have hsq : (200 : ℝ) ^ 2 ≤ s ^ 2 := by rw [hs_sq]; nlinarith only [hnr, hlog8]
    exact le_of_sq_le_sq hsq hs_pos.le
  set r : ℕ := Nat.ceil ((1 / 8 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))
  have hr_ge : (1 / 8 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_lt : (r : ℝ) < (1 / 8 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    exact_mod_cast this
  have hsqrt_div : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) = (n : ℝ) / s := by
    rw [Real.sqrt_div hn_pos.le]
    have hs_mul : s = Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
      Real.sqrt_mul hn_pos.le (Real.log (n : ℝ))
    rw [hs_mul]
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos), ne_of_gt (Real.sqrt_pos.mpr hlog_pos)]
    nlinarith only [hsqn]
  have hr_ub : (r : ℝ) ≤ (n : ℝ) / (8 * s) + 1 := by
    rw [hsqrt_div] at hr_lt
    have heq : (1 / 8 : ℝ) * ((n : ℝ) / s) = (n : ℝ) / (8 * s) := by ring
    linarith only [hr_lt, heq]
  have hn_div_8s : (n : ℝ) / (8 * s) ≤ (n : ℝ) / 1600 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hs_ge, hn_pos]
  have hUr_lt_n : lbU n + r < n := by
    have hsum : (lbU n : ℝ) + (r : ℝ) < (n : ℝ) := by
      linarith only [hU_le, hs_le, hr_ub, hn_div_8s, hnr]
    exact_mod_cast hsum
  have hpoint : ∀ y ∈ Finset.Icc (lbU n + 1) (lbU n + r),
      Bin(n, halfI).real {lbU n} ≤ Real.exp 1 * Bin(n, halfI).real {y} := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    have hUy : lbU n ≤ y := by omega
    have hyn : y < n := lt_of_le_of_lt hy.2 hUr_lt_n
    have hclaim := binomial_half_eq_le_pow_mul hUy hyn
    refine hclaim.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hny_pos : 0 < (n : ℝ) - (y : ℝ) := by
      have : (y : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hyn; linarith
    have hbase : (y : ℝ) / ((n : ℝ) - (y : ℝ)) ≤
        Real.exp ((2 * (y : ℝ) - (n : ℝ)) / ((n : ℝ) - (y : ℝ))) := by
      have hid : (y : ℝ) / ((n : ℝ) - (y : ℝ)) =
          (2 * (y : ℝ) - (n : ℝ)) / ((n : ℝ) - (y : ℝ)) + 1 := by
        field_simp [ne_of_gt hny_pos]; ring
      rw [hid]
      exact Real.add_one_le_exp _
    have hpow : ((y : ℝ) / ((n : ℝ) - (y : ℝ))) ^ (y - lbU n) ≤
        Real.exp (((y : ℝ) - (lbU n : ℝ)) * (2 * (y : ℝ) - (n : ℝ)) / ((n : ℝ) - (y : ℝ))) := by
      calc ((y : ℝ) / ((n : ℝ) - (y : ℝ))) ^ (y - lbU n)
          ≤ (Real.exp ((2 * (y : ℝ) - (n : ℝ)) / ((n : ℝ) - (y : ℝ)))) ^ (y - lbU n) :=
            pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg y) hny_pos.le) hbase _
        _ = Real.exp (((y - lbU n : ℕ) : ℝ) *
              ((2 * (y : ℝ) - (n : ℝ)) / ((n : ℝ) - (y : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (((y : ℝ) - (lbU n : ℝ)) * (2 * (y : ℝ) - (n : ℝ)) / ((n : ℝ) - (y : ℝ))) := by
            rw [Nat.cast_sub hUy]; ring_nf
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_one hny_pos]
    have hy_le : (y : ℝ) ≤ (lbU n : ℝ) + (r : ℝ) := by exact_mod_cast hy.2
    have hny_ge : (4 / 10 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (y : ℝ) := by
      linarith only [hy_le, hU_le, hs_le, hr_ub, hn_div_8s, hnr]
    have h2yn_ub : 2 * (y : ℝ) - (n : ℝ) ≤ 2 * s + 2 * ((n : ℝ) / (8 * s)) + 2 := by
      linarith only [hy_le, hU_le, hr_ub]
    have hyU_nn : 0 ≤ (y : ℝ) - (lbU n : ℝ) := by
      have : (lbU n : ℝ) ≤ (y : ℝ) := Nat.cast_le.mpr hUy; linarith
    have hyU_ub : (y : ℝ) - (lbU n : ℝ) ≤ (n : ℝ) / (8 * s) + 1 := by linarith only [hy_le, hr_ub]
    set u : ℝ := (n : ℝ) / (8 * s)
    have hsu : s * u = (n : ℝ) / 8 := by simp only [u]; field_simp [ne_of_gt hs_pos]
    have hu2 : u ^ 2 ≤ (n : ℝ) / (64 * 8) := by
      have hu2_eq : u ^ 2 = (n : ℝ) / (64 * Real.log (n : ℝ)) := by
        simp only [u]; rw [div_pow, mul_pow, hs_sq]
        field_simp [ne_of_gt hn_pos, ne_of_gt hlog_pos]; norm_num
      rw [hu2_eq]
      exact div_le_div_of_nonneg_left hn_pos.le (by positivity) (by nlinarith only [hlog8])
    have hu_nn : 0 ≤ u := by positivity
    by_cases h2yn : 2 * (y : ℝ) - (n : ℝ) ≤ 0
    · have : ((y : ℝ) - (lbU n : ℝ)) * (2 * (y : ℝ) - (n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hyU_nn h2yn
      linarith only [this, hny_pos]
    · push Not at h2yn
      have hprod : ((y : ℝ) - (lbU n : ℝ)) * (2 * (y : ℝ) - (n : ℝ)) ≤
          (u + 1) * (2 * s + 2 * u + 2) :=
        mul_le_mul hyU_ub h2yn_ub h2yn.le (by positivity)
      have hexp : (u + 1) * (2 * s + 2 * u + 2) = 2 * (s * u) + 2 * u ^ 2 + 2 * s + 4 * u + 2 := by
        ring
      rw [hexp] at hprod
      linarith only [hprod, hsu, hu2, hs_le, hn_div_8s, hny_ge, hnr]
  -- Sum over `y ∈ Finset.Icc (lbU n + 1) (lbU n + r)`
  have hsum_le : (r : ℝ) * Bin(n, halfI).real {lbU n} ≤
      Real.exp 1 * Bin(n, halfI).real {m | lbU n < m} := by
    have hcard : (Finset.Icc (lbU n + 1) (lbU n + r)).card = r := by rw [Nat.card_Icc]; omega
    have h1 : (r : ℝ) * Bin(n, halfI).real {lbU n} ≤
        ∑ y ∈ Finset.Icc (lbU n + 1) (lbU n + r), Real.exp 1 * Bin(n, halfI).real {y} := by
      calc (r : ℝ) * Bin(n, halfI).real {lbU n}
          = ∑ _y ∈ Finset.Icc (lbU n + 1) (lbU n + r), Bin(n, halfI).real {lbU n} := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Finset.Icc (lbU n + 1) (lbU n + r), Real.exp 1 * Bin(n, halfI).real {y} :=
            Finset.sum_le_sum hpoint
    have hsum_sing : (∑ y ∈ Finset.Icc (lbU n + 1) (lbU n + r), Bin(n, halfI).real {y}) ≤
        Bin(n, halfI).real {m | lbU n < m} := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (lbU n + 1) (lbU n + r) : Set ℕ)
          (fun y : ℕ ↦ ({y} : Set ℕ)) := fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
      rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      refine measureReal_mono fun m hm ↦ ?_
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff] at hm
      obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hm
      simp only [Set.mem_ofPred_eq]; omega
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_sing (Real.exp_pos 1).le)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hinv_r : 1 / (r : ℝ) ≤ 8 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    have hsq_inv : 1 / Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) =
        Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_div hlog_pos.le, one_div_div]
    rw [← hsq_inv]
    calc 1 / (r : ℝ) ≤ 1 / ((1 / 8 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hr_ge
      _ = 8 * (1 / Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) := by ring
  have hU_tail := binomial_gt_lbU_le (n := n) (by omega)
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
    congr 1; norm_num
  calc Bin(n, halfI).real {lbU n}
      = (1 / (r : ℝ)) * ((r : ℝ) * Bin(n, halfI).real {lbU n}) := by
        field_simp [ne_of_gt hr_pos_r]
    _ ≤ (1 / (r : ℝ)) * (Real.exp 1 * Bin(n, halfI).real {m | lbU n < m}) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (8 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) *
          (Real.exp 1 * (1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6))) :=
        mul_le_mul hinv_r (mul_le_mul_of_nonneg_left hU_tail (Real.exp_pos 1).le)
          (by positivity) (by positivity)
    _ = (8 / (3 * Real.exp 1 * Real.sqrt 6)) *
          (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
        rw [Real.sqrt_div hlog_pos.le, hrpow]
        field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hn_pos,
          ne_of_gt (Real.sqrt_pos.mpr hn_pos),
          ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]

/-- **Lemma 19 (`\label{lem:lb-step3}`, `main.tex:943-963`)**:
For all `n ≥ 5000`, `U - L ≥ (1 / 6) √(n / ln n)`. -/
theorem lbU_sub_lbL_ge {n : ℕ} (hn : 5000 ≤ n) :
    (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (lbU n : ℝ) - (lbL n : ℝ) := by
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hL_ge := lbL_ge (n := n) (by omega)
  have hU_le := lbU_le hn
  have hLU : lbL n ≤ lbU n := lbL_le_lbU (by omega)
  have hL1 : 1 ≤ lbL n := by
    have : (1 : ℝ) ≤ (lbL n : ℝ) := by linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ) / 6)]
    exact_mod_cast this
  have hU_lt_n : lbU n < n := by
    have hs_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 18 := by
      have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 18) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; have := log_le_div_324 hn; nlinarith only [this, hn_pos]
      exact le_of_sq_le_sq hsq (by positivity)
    have : (lbU n : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have h2U_pos : 0 < 2 * (lbU n : ℝ) - (n : ℝ) := by
    have h1 : (lbL n : ℝ) ≤ (lbU n : ℝ) := Nat.cast_le.mpr hLU
    have h2 : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have h2L_pos : 0 < 2 * (lbL n : ℝ) - (n : ℝ) := by
    have h2 : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hnU_pos : 0 < (n : ℝ) - (lbU n : ℝ) := by
    have : (lbU n : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hU_lt_n; linarith
  -- Lower bound `Pr[L ≤ B ≤ U] ≥ 2 / (3 n)`
  have hband_ge : 2 / (3 * (n : ℝ)) ≤ Bin(n, halfI).real {m | lbL n ≤ m ∧ m ≤ lbU n} := by
    have hsplit : {m : ℕ | lbL n ≤ m} = {m : ℕ | lbL n ≤ m ∧ m ≤ lbU n} ∪ {m : ℕ | lbU n < m} := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    have hdisj : Disjoint {m : ℕ | lbL n ≤ m ∧ m ≤ lbU n} {m : ℕ | lbU n < m} := by
      rw [Set.disjoint_left]; intro m h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; omega
    have hmeas : Bin(n, halfI).real {m | lbL n ≤ m} =
        Bin(n, halfI).real {m | lbL n ≤ m ∧ m ≤ lbU n} + Bin(n, halfI).real {m | lbU n < m} := by
      rw [hsplit, measureReal_union hdisj MeasurableSet.of_discrete]
    have hL_tail := binomial_ge_lbL_ge hL1
    have hU_tail := binomial_gt_lbU_le (n := n) (by omega)
    have hconst : 2 / (3 * (n : ℝ)) ≤
        1 / ((n : ℝ) * Real.sqrt 2) - 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) := by
      have hsq2 : Real.sqrt 2 ≤ 142 / 100 := by
        have : Real.sqrt 2 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq this (by norm_num)
      have h1 : 100 / (142 * (n : ℝ)) ≤ 1 / ((n : ℝ) * Real.sqrt 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hn_pos, hsq2]
      have he2 : (7 : ℝ) ≤ (Real.exp 1) ^ 2 := by
        have : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hsq6 : (2 : ℝ) ≤ Real.sqrt 6 := by
        have : (2 : ℝ) ^ 2 ≤ Real.sqrt 6 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq this (Real.sqrt_nonneg 6)
      have h2 : 1 / (3 * (Real.exp 1) ^ 2 * (n : ℝ) * Real.sqrt 6) ≤ 1 / (42 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h42 : (42 : ℝ) ≤ 3 * (Real.exp 1) ^ 2 * Real.sqrt 6 := by nlinarith
        nlinarith [hn_pos, h42]
      have h3 : 2 / (3 * (n : ℝ)) ≤ 100 / (142 * (n : ℝ)) - 1 / (42 * (n : ℝ)) := by
        have : 100 / (142 * (n : ℝ)) - 1 / (42 * (n : ℝ)) - 2 / (3 * (n : ℝ)) =
            (100 * 42 - 142 - 2 * 142 * 14) / (142 * 42 * (n : ℝ)) := by
          field_simp [ne_of_gt hn_pos]; ring
        have hnum : (0 : ℝ) ≤ (100 * 42 - 142 - 2 * 142 * 14) / (142 * 42 * (n : ℝ)) := by
          apply div_nonneg (by norm_num) (by positivity)
        linarith
      linarith
    linarith
  -- Upper bound `Pr[L ≤ B ≤ U]` using Claim 17 and Lemma 18
  set r : ℝ := (lbU n : ℝ) / ((n : ℝ) - (lbU n : ℝ))
  have hr_gt1 : 1 < r := by
    simp only [r]; rw [one_lt_div hnU_pos]; linarith
  have hband_le : Bin(n, halfI).real {m | lbL n ≤ m ∧ m ≤ lbU n} ≤
      Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
        ((lbU n : ℝ) - (lbL n : ℝ) + 1)) * (2 / (3 * Real.exp 1 * (n : ℝ))) := by
    have hsum_eq : Bin(n, halfI).real {m | lbL n ≤ m ∧ m ≤ lbU n} =
        ∑ x ∈ Finset.Icc (lbL n) (lbU n), Bin(n, halfI).real {x} := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (lbL n) (lbU n) : Set ℕ)
          (fun x : ℕ ↦ ({x} : Set ℕ)) := fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab
      rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext m
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun hm ↦ ⟨m, hm, rfl⟩, fun ⟨_, hx, hxm⟩ ↦ hxm ▸ hx⟩
    have hgeom : (∑ x ∈ Finset.Icc (lbL n) (lbU n), r ^ (lbU n - x)) ≤
        r ^ (lbU n - lbL n + 1) * (((n : ℝ) - (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ))) := by
      have hbij : (∑ x ∈ Finset.Icc (lbL n) (lbU n), r ^ (lbU n - x)) =
          ∑ k ∈ Finset.range (lbU n - lbL n + 1), r ^ k := by
        refine Finset.sum_nbij (fun x ↦ lbU n - x) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
        · intro x₁ hx₁ x₂ hx₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂; omega
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨lbU n - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij, geom_sum_eq (ne_of_gt hr_gt1)]
      have hr1 : r - 1 = (2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) := by
        simp only [r]; field_simp [ne_of_gt hnU_pos]; ring
      have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
      calc (r ^ (lbU n - lbL n + 1) - 1) / (r - 1)
          ≤ r ^ (lbU n - lbL n + 1) / (r - 1) := div_le_div_of_nonneg_right (by linarith) hr1_pos.le
        _ = r ^ (lbU n - lbL n + 1) * (((n : ℝ) - (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ))) := by
            rw [hr1, div_div_eq_mul_div]; ring
    have hr_pow : r ^ (lbU n - lbL n + 1) ≤
        Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
          ((lbU n : ℝ) - (lbL n : ℝ) + 1)) := by
      have hr_exp : r ≤ Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ))) := by
        have : r = (2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) + 1 := by
          simp only [r]; field_simp [ne_of_gt hnU_pos]; ring
        rw [this]; exact Real.add_one_le_exp _
      calc r ^ (lbU n - lbL n + 1)
          ≤ (Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)))) ^
              (lbU n - lbL n + 1) := pow_le_pow_left₀ (by linarith) hr_exp _
        _ = Real.exp (((lbU n - lbL n + 1 : ℕ) : ℝ) *
              ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
              ((lbU n : ℝ) - (lbL n : ℝ) + 1)) := by
            congr 1; push_cast [Nat.cast_sub hLU]; ring
    have hfrac_le : ((n : ℝ) - (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ)) ≤
        ((n : ℝ) - (lbL n : ℝ)) / (2 * (lbL n : ℝ) - (n : ℝ)) := by
      rw [div_le_div_iff₀ h2U_pos h2L_pos]
      have h1 : (lbL n : ℝ) ≤ (lbU n : ℝ) := Nat.cast_le.mpr hLU
      nlinarith only [h1, hn_pos]
    have hfac_prod :
        (((n : ℝ) - (lbL n : ℝ)) / (2 * (lbL n : ℝ) - (n : ℝ))) *
          ((8 / (3 * Real.exp 1 * Real.sqrt 6)) *
            (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ (3 / 2 : ℝ)))) ≤
        2 / (3 * Real.exp 1 * (n : ℝ)) := by
      have hnum : (n : ℝ) - (lbL n : ℝ) ≤ (n : ℝ) / 2 := by
        linarith only [hL_ge, Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ) / 6)]
      have hden : 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) ≤ 2 * (lbL n : ℝ) - (n : ℝ) := by
        linarith only [hL_ge]
      have hq1 : ((n : ℝ) - (lbL n : ℝ)) / (2 * (lbL n : ℝ) - (n : ℝ)) ≤
          ((n : ℝ) / 2) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6)) :=
        div_le_div₀ (by linarith) hnum (by positivity) hden
      have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
        congr 1; norm_num
      have hsq_eq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6) =
          Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt 6 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le]
      have hprod_eq :
          (((n : ℝ) / 2) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 6))) *
            ((8 / (3 * Real.exp 1 * Real.sqrt 6)) *
              (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ (3 / 2 : ℝ)))) =
          2 / (3 * Real.exp 1 * (n : ℝ)) := by
        rw [hsq_eq, hrpow]
        field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 1),
          ne_of_gt (Real.sqrt_pos.mpr hn_pos), ne_of_gt (Real.sqrt_pos.mpr hlog_pos),
          ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]
        rw [Real.sq_sqrt hn_pos.le]; ring
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_right hq1 (by positivity)
    have hpdf := binomial_half_eq_lbU_le hn
    calc Bin(n, halfI).real {m | lbL n ≤ m ∧ m ≤ lbU n}
        = ∑ x ∈ Finset.Icc (lbL n) (lbU n), Bin(n, halfI).real {x} := hsum_eq
      _ ≤ ∑ x ∈ Finset.Icc (lbL n) (lbU n), r ^ (lbU n - x) * Bin(n, halfI).real {lbU n} :=
          Finset.sum_le_sum fun x hx ↦
            binomial_half_eq_le_pow_mul (Finset.mem_Icc.mp hx).2 hU_lt_n
      _ = (∑ x ∈ Finset.Icc (lbL n) (lbU n), r ^ (lbU n - x)) * Bin(n, halfI).real {lbU n} :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (r ^ (lbU n - lbL n + 1) * (((n : ℝ) - (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ)))) *
            Bin(n, halfI).real {lbU n} :=
          mul_le_mul_of_nonneg_right hgeom measureReal_nonneg
      _ ≤ (Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
              ((lbU n : ℝ) - (lbL n : ℝ) + 1)) *
            (((n : ℝ) - (lbL n : ℝ)) / (2 * (lbL n : ℝ) - (n : ℝ)))) *
            ((8 / (3 * Real.exp 1 * Real.sqrt 6)) *
              (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ (3 / 2 : ℝ)))) :=
          mul_le_mul
            (mul_le_mul hr_pow hfrac_le (div_nonneg hnU_pos.le h2U_pos.le) (Real.exp_pos _).le)
            hpdf measureReal_nonneg
            (mul_nonneg (Real.exp_pos _).le
              (div_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr (lbL_le_n n)]) h2L_pos.le))
      _ = Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
              ((lbU n : ℝ) - (lbL n : ℝ) + 1)) *
            ((((n : ℝ) - (lbL n : ℝ)) / (2 * (lbL n : ℝ) - (n : ℝ))) *
              ((8 / (3 * Real.exp 1 * Real.sqrt 6)) *
                (Real.sqrt (Real.log (n : ℝ)) / ((n : ℝ) ^ (3 / 2 : ℝ))))) := by ring
      _ ≤ Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
              ((lbU n : ℝ) - (lbL n : ℝ) + 1)) * (2 / (3 * Real.exp 1 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac_prod (Real.exp_pos _).le
  have hexp_ge_e : Real.exp 1 ≤
      Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
        ((lbU n : ℝ) - (lbL n : ℝ) + 1)) := by
    have hcomb := hband_ge.trans hband_le
    have hpos_fac : 0 < 2 / (3 * Real.exp 1 * (n : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (show 0 ≤ 3 * Real.exp 1 * (n : ℝ) / 2 by positivity)
    have hlhs : 2 / (3 * (n : ℝ)) * (3 * Real.exp 1 * (n : ℝ) / 2) = Real.exp 1 := by
      field_simp [ne_of_gt hn_pos]
    have hrhs : Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
          ((lbU n : ℝ) - (lbL n : ℝ) + 1)) * (2 / (3 * Real.exp 1 * (n : ℝ))) *
          (3 * Real.exp 1 * (n : ℝ) / 2) =
        Real.exp ((2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
          ((lbU n : ℝ) - (lbL n : ℝ) + 1)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt (Real.exp_pos 1)]
    linarith only [hmul, hlhs, hrhs]
  have h1_le : (1 : ℝ) ≤ (2 * (lbU n : ℝ) - (n : ℝ)) / ((n : ℝ) - (lbU n : ℝ)) *
      ((lbU n : ℝ) - (lbL n : ℝ) + 1) := Real.exp_le_exp.mp hexp_ge_e
  have hUL1 : ((n : ℝ) - (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ)) ≤
      (lbU n : ℝ) - (lbL n : ℝ) + 1 := by
    rw [div_le_iff₀ h2U_pos]
    have hmul := mul_le_mul_of_nonneg_left h1_le hnU_pos.le
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hnU_pos)] at hmul
    linarith only [hmul]
  have hUL_ge_frac : (2 * (n : ℝ) - 3 * (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ)) ≤
      (lbU n : ℝ) - (lbL n : ℝ) := by
    have heq : ((n : ℝ) - (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ)) - 1 =
        (2 * (n : ℝ) - 3 * (lbU n : ℝ)) / (2 * (lbU n : ℝ) - (n : ℝ)) := by
      rw [sub_eq_iff_eq_add, ← div_self (ne_of_gt h2U_pos), ← add_div]
      congr 1; ring
    linarith only [hUL1, heq]
  have hs_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 18 := by
    have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 18) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; have := log_le_div_324 hn; nlinarith only [this, hn_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have hnum_ge : (n : ℝ) / 3 ≤ 2 * (n : ℝ) - 3 * (lbU n : ℝ) := by linarith only [hU_le, hs_le]
  have hden_le : 2 * (lbU n : ℝ) - (n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    linarith only [hU_le]
  have hfinal : (1 / 6 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) =
      ((n : ℝ) / 3) / (2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [Real.sqrt_div hn_pos.le, Real.sqrt_mul hn_pos.le]
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hn_pos), ne_of_gt (Real.sqrt_pos.mpr hlog_pos)]
    nlinarith only [hsqn]
  rw [hfinal]
  exact (div_le_div₀ (by linarith) hnum_ge h2U_pos hden_le).trans hUL_ge_frac

/-- **Lemma 20 (`\label{lem:n-1}`, `main.tex:965-973`)**:
For `n ≥ 5000` and every `x ≤ U` (in particular every `x ∈ [L + 1, U]`),
`Pr[Bin(n - 1, 1/2) = x] ≥ (2 / 3) Pr[Bin(n, 1/2) = x]`. -/
theorem binomial_pred_half_eq_ge {n x : ℕ} (hn : 5000 ≤ n) (hx_hi : x ≤ lbU n) :
    (2 / 3 : ℝ) * Bin(n, halfI).real {x} ≤ Bin(n - 1, halfI).real {x} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_le := lbU_le hn
  have hs_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 18 := by
    have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 18) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; have := log_le_div_324 hn; nlinarith only [this, hn_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have hx_le_59 : (x : ℝ) ≤ (5 / 9 : ℝ) * (n : ℝ) := by
    have : (x : ℝ) ≤ (lbU n : ℝ) := Nat.cast_le.mpr hx_hi
    linarith only [this, hU_le, hs_le]
  have hx_le_n1 : x ≤ n - 1 := by
    have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (x : ℝ) ≤ (n : ℝ) - 1 := by linarith only [hx_le_59, hnr]
    have hlt : x < n := by exact_mod_cast (show (x : ℝ) < (n : ℝ) by linarith)
    omega
  rw [binomial_half_real_singleton (by omega : x ≤ n), binomial_half_real_singleton hx_le_n1]
  have hch : (n.choose x : ℝ) * ((n - x : ℕ) : ℝ) = ((n - 1).choose x : ℝ) * (n : ℝ) := by
    have hnat : (n - 1 + 1).choose x * (n - 1 + 1 - x) = (n - 1).choose x * (n - 1 + 1) := by
      -- Direct factorial verification via `Nat.choose_mul_factorial_mul_factorial`
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ n)
      have hf2 := Nat.choose_mul_factorial_mul_factorial hx_le_n1
      have hfn : n.factorial = n * (n - 1).factorial := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      have hfnx : (n - x).factorial = (n - x) * (n - 1 - x).factorial := by
        have hpos : 0 < n - x := by omega
        have heq : n - x = (n - 1 - x) + 1 := by omega
        rw [heq, Nat.factorial_succ]
      have hmul : n.choose x * (n - x) * (x.factorial * (n - 1 - x).factorial) =
          (n - 1).choose x * n * (x.factorial * (n - 1 - x).factorial) := by
        calc n.choose x * (n - x) * (x.factorial * (n - 1 - x).factorial)
            = n.choose x * x.factorial * ((n - x) * (n - 1 - x).factorial) := by ring
          _ = n.choose x * x.factorial * (n - x).factorial := by rw [← hfnx]
          _ = n.factorial := hf1
          _ = n * (n - 1).factorial := hfn
          _ = n * ((n - 1).choose x * x.factorial * (n - 1 - x).factorial) := by rw [← hf2]
          _ = (n - 1).choose x * n * (x.factorial * (n - 1 - x).factorial) := by ring
      have hpos_f : 0 < x.factorial * (n - 1 - x).factorial :=
        Nat.mul_pos (Nat.factorial_pos x) (Nat.factorial_pos _)
      have heq_main : n.choose x * (n - x) = (n - 1).choose x * n :=
        Nat.eq_of_mul_eq_mul_right hpos_f hmul
      simpa [show n - 1 + 1 = n by omega] using heq_main
    have hnat' : n.choose x * (n - x) = (n - 1).choose x * n := by
      simpa [show n - 1 + 1 = n by omega] using hnat
    exact_mod_cast hnat'
  have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow]
  have heq : ((n - 1).choose x : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) =
      (2 * ((n - x : ℕ) : ℝ) / (n : ℝ)) *
        ((n.choose x : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1))) := by
    have hch' : ((n - 1).choose x : ℝ) = (n.choose x : ℝ) * ((n - x : ℕ) : ℝ) / (n : ℝ) := by
      rw [eq_div_iff (ne_of_gt hn_pos)]; linarith
    rw [hch']; ring
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ hn_pos, Nat.cast_sub (by omega)]
  linarith only [hx_le_59]

/-- Companion `Bin(n - 2, 1/2)` comparison used in the sound event `D'` (excluding `t` as well as
the two potential winners): for `n ≥ 5000` and `x ≤ U`,
`Pr[Bin(n - 2, 1/2) = x] ≥ (2 / 3) Pr[Bin(n, 1/2) = x]`. -/
theorem binomial_sub_two_half_eq_ge {n x : ℕ} (hn : 5000 ≤ n) (hx_hi : x ≤ lbU n) :
    (2 / 3 : ℝ) * Bin(n, halfI).real {x} ≤ Bin(n - 2, halfI).real {x} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr : (5000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hU_le := lbU_le hn
  have hs_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) / 18 := by
    have hsq : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ^ 2 ≤ ((n : ℝ) / 18) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; have := log_le_div_324 hn; nlinarith only [this, hn_pos]
    exact le_of_sq_le_sq hsq (by positivity)
  have hx_le_59 : (x : ℝ) ≤ (5 / 9 : ℝ) * (n : ℝ) := by
    have : (x : ℝ) ≤ (lbU n : ℝ) := Nat.cast_le.mpr hx_hi
    linarith only [this, hU_le, hs_le]
  have hx_le_n2 : x ≤ n - 2 := by
    have hlt : x + 2 ≤ n := by
      have : (x : ℝ) + 2 ≤ (n : ℝ) := by linarith only [hx_le_59, hnr]
      exact_mod_cast this
    omega
  -- Apply the single-step ratio identity twice: `n → n - 1 → n - 2`
  have hstep1 : (8 / 9 : ℝ) * Bin(n, halfI).real {x} ≤ Bin(n - 1, halfI).real {x} := by
    rw [binomial_half_real_singleton (by omega : x ≤ n),
      binomial_half_real_singleton (by omega : x ≤ n - 1)]
    have hch : (n.choose x : ℝ) * ((n - x : ℕ) : ℝ) = ((n - 1).choose x : ℝ) * (n : ℝ) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ n)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ n - 1)
      have hfn : n.factorial = n * (n - 1).factorial := by
        cases n with | zero => omega | succ m => simp [Nat.factorial_succ]
      have hfnx : (n - x).factorial = (n - x) * (n - 1 - x).factorial := by
        have heq : n - x = (n - 1 - x) + 1 := by omega
        rw [heq, Nat.factorial_succ]
      have hmul : n.choose x * (n - x) * (x.factorial * (n - 1 - x).factorial) =
          (n - 1).choose x * n * (x.factorial * (n - 1 - x).factorial) := by
        calc n.choose x * (n - x) * (x.factorial * (n - 1 - x).factorial)
            = n.choose x * x.factorial * ((n - x) * (n - 1 - x).factorial) := by ring
          _ = n.choose x * x.factorial * (n - x).factorial := by rw [← hfnx]
          _ = n.factorial := hf1
          _ = n * (n - 1).factorial := hfn
          _ = n * ((n - 1).choose x * x.factorial * (n - 1 - x).factorial) := by rw [← hf2]
          _ = (n - 1).choose x * n * (x.factorial * (n - 1 - x).factorial) := by ring
      have heq_nat : n.choose x * (n - x) = (n - 1).choose x * n :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos x) (Nat.factorial_pos _)) hmul
      exact_mod_cast heq_nat
    have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow]
    have heq : ((n - 1).choose x : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) =
        (2 * ((n - x : ℕ) : ℝ) / (n : ℝ)) *
          ((n.choose x : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 1))) := by
      have hch' : ((n - 1).choose x : ℝ) = (n.choose x : ℝ) * ((n - x : ℕ) : ℝ) / (n : ℝ) := by
        rw [eq_div_iff (ne_of_gt hn_pos)]; linarith
      rw [hch']; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hn_pos, Nat.cast_sub (by omega)]
    linarith only [hx_le_59]
  have hstep2 : (3 / 4 : ℝ) * Bin(n - 1, halfI).real {x} ≤ Bin(n - 2, halfI).real {x} := by
    have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [binomial_half_real_singleton (by omega : x ≤ n - 1),
      binomial_half_real_singleton hx_le_n2]
    have hch : ((n - 1).choose x : ℝ) * ((n - 1 - x : ℕ) : ℝ) =
        ((n - 2).choose x : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ n - 1)
      have hf2 := Nat.choose_mul_factorial_mul_factorial hx_le_n2
      have hfn : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
        have heq : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [heq, Nat.factorial_succ]
        rw [← heq]
      have hfnx : (n - 1 - x).factorial = (n - 1 - x) * (n - 2 - x).factorial := by
        have heq : n - 1 - x = (n - 2 - x) + 1 := by omega
        rw [heq, Nat.factorial_succ]
      have hmul : (n - 1).choose x * (n - 1 - x) * (x.factorial * (n - 2 - x).factorial) =
          (n - 2).choose x * (n - 1) * (x.factorial * (n - 2 - x).factorial) := by
        calc (n - 1).choose x * (n - 1 - x) * (x.factorial * (n - 2 - x).factorial)
            = (n - 1).choose x * x.factorial * ((n - 1 - x) * (n - 2 - x).factorial) := by ring
          _ = (n - 1).choose x * x.factorial * (n - 1 - x).factorial := by rw [← hfnx]
          _ = (n - 1).factorial := hf1
          _ = (n - 1) * (n - 2).factorial := hfn
          _ = (n - 1) * ((n - 2).choose x * x.factorial * (n - 2 - x).factorial) := by rw [← hf2]
          _ = (n - 2).choose x * (n - 1) * (x.factorial * (n - 2 - x).factorial) := by ring
      have heq_nat : (n - 1).choose x * (n - 1 - x) = (n - 2).choose x * (n - 1) :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos x) (Nat.factorial_pos _)) hmul
      exact_mod_cast heq_nat
    have hpow : (2 : ℝ)⁻¹ ^ (n - 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow]
    have heq : ((n - 2).choose x : ℝ) * (2 : ℝ)⁻¹ ^ (n - 2) =
        (2 * ((n - 1 - x : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          (((n - 1).choose x : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (n - 2))) := by
      have hch' : ((n - 2).choose x : ℝ) =
          ((n - 1).choose x : ℝ) * ((n - 1 - x : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
        rw [eq_div_iff (ne_of_gt hm_pos)]; linarith
      rw [hch']; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ hm_pos, Nat.cast_sub (by omega : x ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    linarith only [hx_le_59, hnr]
  linarith only [hstep1, hstep2]


end

end Papers.arxiv_2102_09002
