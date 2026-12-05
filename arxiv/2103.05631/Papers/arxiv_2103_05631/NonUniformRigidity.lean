module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.WeightedKroneckerRigidity

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Rigidity Bounds for Kronecker Products of Matrices of Unequal Sizes

This module formalizes Corollaries 5.2 and 5.3 and Theorems 5.4, 1.3, and 1.4 of Bohdan Kivva,
*"Improved upper bounds for the rigidity of Kronecker products"* (`arXiv:2103.05631`), under
standard Lean axioms, attaining the exact asymptotic exponents in `d`, `c`, and `ε` of the source
paper (in particular the headline $d^{-3/2}$ dependence in Corollary 5.3, Theorem 5.4, and
Theorem 1.3, and the $c / \log(1/c)$ dependence in Corollary 5.2 and Theorem 1.4) with no
artificial `2 ≤ d_i` assumption on the factor orders.

## Main results

* `rowColumnRigidity_piKronecker_linearGap_le`, `rigidity_piKronecker_linearGap_le`: **Corollary
  5.2** (`\label{cor:linear-gap}`) and **Theorem 1.4** (`\label{thm:main-intr}`), giving
  $\gamma = \Omega\!\left(\frac{c \varepsilon^2}{d \log d \log(e/c)
  \log^2(e/(c\varepsilon))}\right)$ whenever $c d \le d_i \le d$ and $n \ge d^{1/\gamma}$.
* `rowColumnRigidity_piKronecker_sqrtBound_le`: **Corollary 5.3** (`\label{cor:dtod2-bound}`),
  giving $\gamma = \Omega\!\left(\frac{\varepsilon^2}{d^{3/2} \log d \log^2(d/\varepsilon)}\right)$
  when $d_i \le d$ and at most one factor satisfies $2 \le d_i < \sqrt{d}$.
* `exists_bin_packing_sqrt_threshold`: greedy bin-packing partition of factor sizes $2 \le d_i \le
  d$
  into bins of product at most $d$ with at most one bin below $\sqrt{d}$.
* `rowColumnRigidity_piKronecker_noAssum_quant_le`, `rowColumnRigidity_piKronecker_noAssum_le`:
  **Theorem 5.4** (`\label{thm:row-column-main-noassum}`), giving
  $\gamma = \Omega\!\left(\frac{\varepsilon^2}{d^{3/2} \log d \log^2(d/\varepsilon)}\right)$ for
  arbitrary factor matrices of orders $d_i \le d$ whenever $n \ge d^{1/\gamma}$.
* `rigidity_piKronecker_noAssum_quant_le`, `rigidity_piKronecker_noAssum_half_le`,
  `rigidity_piKronecker_noAssum_le`: **Theorem 1.3** (`\label{thm:unequal-intr-no-assum}`), giving
  $\gamma = \Omega\!\left(\frac{\varepsilon^2}{d^{3/2} \log^3 d \log^2(e/\varepsilon)}\right)$ (and
  $\log^2(1/\varepsilon)$ for $0 < \varepsilon \le 1/2$, as well as all $\varepsilon > 0$) for
  Valiant rigidity $R_{\mathbb{F}}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le
  n^{1+\varepsilon}$ whenever $d_i \le d$ and $n \ge d^{1/\gamma}$.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Shared reduction helpers for uniform-weight (`w = 1`) corollaries -/

section CorollaryHelpers

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have h3 : (2 / 3 : ℝ) ^ 3 ≤ Real.exp (-1 / 3) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h13 3
  have hexp3 : Real.exp (-1 / 3) ^ 3 = Real.exp (-1) := by
    rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_mul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos 1]

private lemma half_lt_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 / 2 < Real.log x := by
  have h4 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [exp_one_lt_four]
  have h1 : (1 : ℝ) < 2 * Real.log 2 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) h4
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith [Real.log_le_log (by norm_num) hx]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]

private lemma all_pos_of_one_lt_prod {k : ℕ} {d_vec : Fin k → ℕ}
    (hn : 1 < ∏ i : Fin k, (d_vec i : ℝ)) : ∀ i : Fin k, 1 ≤ d_vec i := by
  intro i
  by_contra hi
  have h0 : d_vec i = 0 := by omega
  have hp0 : (∏ j : Fin k, (d_vec j : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  linarith

/-- Uniform-weight (`w = 1`) exact-ratio specialization of **Theorem 5.1**: choosing
$K = L = R := d_{k-1} \cdot \mu / \sum_j (\log d_j / \log d_{k-1}) \in [1, K_{\max}]$ converts
$L / (K^2 \log^2(e K / \varepsilon))$ into $1 / (R \log^2(e R / \varepsilon)) \ge
1 / (K_{\max} \log^2(e K_{\max} / \varepsilon))$. -/
private lemma rowColumnRigidity_piKronecker_uniformWeight_of_upper {F : Type*} [Field F]
    {c_w : ℝ} (hc_w : 0 < c_w)
    (hthm51 : ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {w : ℕ → ℝ}, Monotone w → (∀ x : ℕ, 2 ≤ x → 1 ≤ w x) →
        ∀ {k : ℕ} (hk : 1 ≤ k) {d : Fin k → ℕ},
          (∀ i : Fin k, 2 ≤ d i) → Monotone d →
          ∀ {L K : ℝ}, 0 < L → 0 < K →
            tupleMeanScore d w ≤
              K * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
                (w (d ⟨0, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)) →
            L * (∑ i : Fin k, Real.log (d i) / Real.log (d ⟨k - 1, by omega⟩)) *
                (w (d ⟨k - 1, by omega⟩) / (d ⟨k - 1, by omega⟩ : ℝ)) ≤
              tupleMeanScore d w →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F),
              let dk : ℝ := (d ⟨k - 1, by omega⟩ : ℝ)
              let n : ℝ := ∏ i : Fin k, (d i : ℝ)
              let γ : ℝ :=
                c_w * L * ε ^ 2 / (dk * Real.log dk * K ^ 2 * Real.log (Real.exp 1 * K / ε) ^ 2)
              (rowColumnRigidity (piKronecker M) ⌊2 * dk * n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε)
    {ε Kmax : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hKmax_ge1 : 1 ≤ Kmax)
    {k : ℕ} (hk : 1 ≤ k) {d' : Fin k → ℕ}
    (hd' : ∀ j : Fin k, 2 ≤ d' j) (hd'_mono : Monotone d')
    (h_upper : tupleMeanScore d' (fun _ ↦ (1 : ℝ)) ≤
      Kmax * (∑ j : Fin k, Real.log (d' j) / Real.log (d' ⟨k - 1, by omega⟩)) *
        ((1 : ℝ) / (d' ⟨k - 1, by omega⟩ : ℝ)))
    (M' : ∀ j : Fin k, Matrix (Fin (d' j)) (Fin (d' j)) F) :
    let dk : ℝ := (d' ⟨k - 1, by omega⟩ : ℝ)
    let n : ℝ := ∏ j : Fin k, (d' j : ℝ)
    let γ' : ℝ :=
      c_w * ε ^ 2 / (dk * Real.log dk * Kmax * Real.log (Real.exp 1 * Kmax / ε) ^ 2)
    (rowColumnRigidity (piKronecker M') ⌊2 * dk * n ^ (1 - γ')⌋₊ : ℝ) ≤ n ^ ε := by
  intro dk n γ'
  let ik : Fin k := ⟨k - 1, by omega⟩
  have hdk_ge2 : (2 : ℝ) ≤ dk := by dsimp only [dk]; exact_mod_cast hd' ik
  have hdk_pos : 0 < dk := by linarith
  have hlog_dk_pos : 0 < Real.log dk := by linarith [half_lt_log_of_two_le hdk_ge2]
  set S : ℝ := ∑ j : Fin k, Real.log (d' j) / Real.log dk
  have hS_pos : 0 < S := by
    have hik_term : (1 : ℝ) ≤ S := by
      have hnn : ∀ j : Fin k, 0 ≤ Real.log (d' j) / Real.log dk := fun j ↦
        div_nonneg (Real.log_nonneg (by
          have : (2 : ℝ) ≤ (d' j : ℝ) := by exact_mod_cast hd' j
          linarith)) hlog_dk_pos.le
      calc (1 : ℝ) = Real.log dk / Real.log dk := (div_self hlog_dk_pos.ne').symm
        _ ≤ S := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ ik)
    linarith
  set μ : ℝ := tupleMeanScore d' (fun _ ↦ (1 : ℝ))
  have hμ_ge : S * (1 / dk) ≤ μ := by
    dsimp only [S, μ]
    rw [tupleMeanScore_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdj_ge2 : (2 : ℝ) ≤ (d' j : ℝ) := by exact_mod_cast hd' j
    have hdj_le : (d' j : ℝ) ≤ dk := Nat.cast_le.mpr (hd'_mono (Nat.le_pred_of_lt j.isLt))
    have hlog1 : Real.log (d' j) / Real.log dk ≤ 1 :=
      (div_le_one hlog_dk_pos).mpr (Real.log_le_log (by linarith) hdj_le)
    calc Real.log (d' j) / Real.log dk * (1 / dk)
        ≤ 1 * (1 / dk) := mul_le_mul_of_nonneg_right hlog1 (by positivity)
      _ ≤ 1 / (d' j : ℝ) := by
          rw [one_mul]; exact div_le_div_of_nonneg_left zero_le_one (by linarith) hdj_le
  set R : ℝ := μ * dk / S
  have hR_eq : R * S * (1 / dk) = μ := by
    dsimp only [R]; field_simp [hS_pos.ne', hdk_pos.ne']
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]
    rw [one_le_div hS_pos]
    have h := mul_le_mul_of_nonneg_right hμ_ge hdk_pos.le
    have hcancel : S * (1 / dk) * dk = S := by field_simp [hdk_pos.ne']
    linarith
  have hR_pos : 0 < R := by linarith
  have hR_le : R ≤ Kmax := by
    dsimp only [R]
    rw [div_le_iff₀ hS_pos]
    have h := mul_le_mul_of_nonneg_right h_upper hdk_pos.le
    have hcancel : Kmax * S * (1 / dk) * dk = Kmax * S := by field_simp [hdk_pos.ne']
    linarith
  have happ := hthm51 hε0 hε1 (w := fun _ ↦ (1 : ℝ)) monotone_const (fun _ _ ↦ le_rfl)
    hk hd' hd'_mono hR_pos hR_pos hR_eq.symm.le hR_eq.le M'
  set γR : ℝ := c_w * R * ε ^ 2 / (dk * Real.log dk * R ^ 2 * Real.log (Real.exp 1 * R / ε) ^ 2)
  have hlogR_pos : 0 < Real.log (Real.exp 1 * R / ε) := by
    refine Real.log_pos ((one_lt_div hε0).mpr ?_)
    nlinarith [two_lt_exp_one]
  have hlogR_le : Real.log (Real.exp 1 * R / ε) ≤ Real.log (Real.exp 1 * Kmax / ε) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (Real.exp_pos 1).le) hε0.le)
  have hγ'_le_γR : γ' ≤ γR := by
    have hγR_simp : γR = c_w * ε ^ 2 /
        (dk * Real.log dk * R * Real.log (Real.exp 1 * R / ε) ^ 2) := by
      dsimp only [γR]
      field_simp [hR_pos.ne', hdk_pos.ne', hlog_dk_pos.ne', hlogR_pos.ne']
    rw [hγR_simp]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hsq : Real.log (Real.exp 1 * R / ε) ^ 2 ≤ Real.log (Real.exp 1 * Kmax / ε) ^ 2 :=
      pow_le_pow_left₀ hlogR_pos.le hlogR_le 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by positivity)) hsq
      (sq_nonneg _) (by positivity)
  have hn_ge1 : 1 ≤ n := by
    have hnat : 1 ≤ ∏ j, d' j :=
      Finset.one_le_prod fun j _ ↦ by have := hd' j; omega
    simpa [n, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hfl : ⌊2 * dk * n ^ (1 - γR)⌋₊ ≤ ⌊2 * dk * n ^ (1 - γ')⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity))
  exact (Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker M') hfl)).trans happ

private lemma floor_two_mul_rpow_le_floor {d : ℕ} (hd : 2 ≤ d) {dk n γ γ' : ℝ}
    (hdk_le : dk ≤ (d : ℝ)) (hn_gt1 : 1 < n) (hγ_pos : 0 < γ)
    (hn_ge : (d : ℝ) ^ (1 / γ) ≤ n) (h3γ : 3 * γ ≤ γ') :
    ⌊2 * dk * n ^ (1 - γ')⌋₊ ≤ ⌊n ^ (1 - γ)⌋₊ := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_2γ : 2 * dk ≤ n ^ (2 * γ) := by
    have hpow : (d : ℝ) ^ (2 : ℝ) ≤ n ^ (2 * γ) := by
      calc (d : ℝ) ^ (2 : ℝ) = ((d : ℝ) ^ (1 / γ)) ^ (2 * γ) := by
            rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp [hγ_pos.ne']
        _ ≤ n ^ (2 * γ) := Real.rpow_le_rpow (by positivity) hn_ge (by positivity)
    have hd2 : 2 * (d : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    linarith
  refine Nat.floor_mono ?_
  calc 2 * dk * n ^ (1 - γ')
      ≤ n ^ (2 * γ) * n ^ (1 - 3 * γ) :=
        mul_le_mul hn_2γ (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith))
          (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = n ^ (1 - γ) := by rw [← Real.rpow_add (by linarith)]; congr 1; ring

private lemma rigidity_le_rpow_one_add_of_rc {F : Type*} [Field F] {k : ℕ} {d_vec : Fin k → ℕ}
    (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F) {r : ℕ} {ε : ℝ}
    (hn_pos : 0 < ∏ i : Fin k, (d_vec i : ℝ))
    (hrc : (rowColumnRigidity (piKronecker M) r : ℝ) ≤ (∏ i : Fin k, (d_vec i : ℝ)) ^ ε) :
    (rigidity (piKronecker M) r : ℝ) ≤ (∏ i : Fin k, (d_vec i : ℝ)) ^ (1 + ε) := by
  set n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
  have hcard_eq : (Fintype.card (TupleIndex d_vec) : ℝ) = n := by
    rw [Fintype.card_pi, Nat.cast_prod]; simp [n]
  calc (rigidity (piKronecker M) r : ℝ)
      ≤ ((Fintype.card (TupleIndex d_vec) * rowColumnRigidity (piKronecker M) r : ℕ) : ℝ) :=
          Nat.cast_le.mpr (rigidity_le_card_mul_rowColumnRigidity (piKronecker M) r)
    _ = n * (rowColumnRigidity (piKronecker M) r : ℝ) := by rw [Nat.cast_mul, hcard_eq]
    _ ≤ n * n ^ ε := mul_le_mul_of_nonneg_left hrc hn_pos.le
    _ = n ^ (1 + ε) := by rw [Real.rpow_add hn_pos, Real.rpow_one]

end CorollaryHelpers

/-! ### 2. Linear factor-gap bounds (Corollary 5.2 and Theorem 1.4) -/

section LinearGap

private lemma linearGap_gamma_le_third {c_w c ε : ℝ}
    (hc_w : 0 < c_w) (hc0 : 0 < c) (hc1 : c ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {d dk : ℕ} (hd : 2 ≤ d) (hdk_ge2 : 2 ≤ dk) (hdk_le_d : dk ≤ d) :
    let γ : ℝ := (c_w / 324) * (c * ε ^ 2 /
      ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
        Real.log (Real.exp 1 / (c * ε)) ^ 2))
    let Kmax : ℝ := 3 * Real.log (Real.exp 1 / c) / c
    3 * γ ≤ c_w * ε ^ 2 /
      ((dk : ℝ) * Real.log dk * Kmax * Real.log (Real.exp 1 * Kmax / ε) ^ 2) := by
  intro γ Kmax
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_d_pos : 0 < Real.log d := by linarith [half_lt_log_of_two_le hd_ge2]
  have hdk_ge2_r : (2 : ℝ) ≤ (dk : ℝ) := by exact_mod_cast hdk_ge2
  have hdk_le_d_r : (dk : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdk_le_d
  have hlog_dk_pos : 0 < Real.log dk := by linarith [half_lt_log_of_two_le hdk_ge2_r]
  have hce1 : c * ε ≤ 1 := by nlinarith
  have hlc_ge1 : 1 ≤ Real.log (Real.exp 1 / c) :=
    (Real.le_log_iff_exp_le (div_pos (Real.exp_pos 1) hc0)).mpr
      ((le_div_iff₀ hc0).mpr (mul_le_of_le_one_right (Real.exp_pos 1).le hc1))
  have hK_ge3 : (3 : ℝ) ≤ Kmax := by dsimp only [Kmax]; rw [le_div_iff₀ hc0]; nlinarith
  have hK_pos : 0 < Kmax := by linarith
  have hKu_le : Real.exp 1 * Kmax / ε ≤ (Real.exp 1 / (c * ε)) ^ 6 := by
    have hlc_le : Real.log (Real.exp 1 / c) ≤ Real.exp 1 / c := by
      linarith [Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 1) hc0)]
    have h1e : 1 / ε ≤ Real.exp 1 / (c * ε) := by
      rw [div_le_div_iff₀ hε0 (mul_pos hc0 hε0)]; nlinarith [two_lt_exp_one]
    have hsq_le : Real.exp 1 / c ^ 2 ≤ (Real.exp 1 / (c * ε)) ^ 2 := by
      have hsq : (Real.exp 1 / (c * ε)) ^ 2 = Real.exp 1 ^ 2 / (c ^ 2 * ε ^ 2) := by ring
      rw [hsq, div_le_div_iff₀ (sq_pos_of_pos hc0) (by positivity)]
      have he1 : Real.exp 1 ≤ Real.exp 1 ^ 2 := by nlinarith [two_lt_exp_one]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      calc Real.exp 1 * (c ^ 2 * ε ^ 2) = (Real.exp 1 * ε ^ 2) * c ^ 2 := by ring
        _ ≤ (Real.exp 1 ^ 2 * 1) * c ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul he1 hε2 (sq_nonneg ε) (by positivity))
              (sq_nonneg c)
        _ = Real.exp 1 ^ 2 * c ^ 2 := by ring
    have h3e_le : 3 * Real.exp 1 ≤ (Real.exp 1 / (c * ε)) ^ 3 := by
      have hge2 : (2 : ℝ) ≤ Real.exp 1 / (c * ε) :=
        (le_div_iff₀ (mul_pos hc0 hε0)).mpr (by nlinarith [two_lt_exp_one])
      have hge_e : Real.exp 1 ≤ Real.exp 1 / (c * ε) :=
        (le_div_iff₀ (mul_pos hc0 hε0)).mpr (by nlinarith [Real.exp_pos 1])
      calc 3 * Real.exp 1 ≤ 2 ^ 2 * Real.exp 1 := by linarith [Real.exp_pos 1]
        _ ≤ (Real.exp 1 / (c * ε)) ^ 2 * (Real.exp 1 / (c * ε)) :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) hge2 2) hge_e (by positivity)
              (by positivity)
        _ = (Real.exp 1 / (c * ε)) ^ 3 := by ring
    calc Real.exp 1 * Kmax / ε
        = (3 * Real.exp 1) * (Real.log (Real.exp 1 / c) / c) * (1 / ε) := by
          dsimp only [Kmax]; ring
      _ ≤ (Real.exp 1 / (c * ε)) ^ 3 * (Real.exp 1 / c ^ 2) * (Real.exp 1 / (c * ε)) := by
          have hstep1 : Real.log (Real.exp 1 / c) / c ≤ Real.exp 1 / c ^ 2 :=
            (div_le_div_of_nonneg_right hlc_le hc0.le).trans_eq (by ring)
          exact mul_le_mul (mul_le_mul h3e_le hstep1 (by positivity) (by positivity)) h1e
            (by positivity) (by positivity)
      _ ≤ (Real.exp 1 / (c * ε)) ^ 3 * (Real.exp 1 / (c * ε)) ^ 2 * (Real.exp 1 / (c * ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            (by positivity)
      _ = (Real.exp 1 / (c * ε)) ^ 6 := by ring
  have hlog_Ku_pos : 0 < Real.log (Real.exp 1 * Kmax / ε) :=
    Real.log_pos ((one_lt_div hε0).mpr (by nlinarith [two_lt_exp_one]))
  have hlog_Ku_sq :
      Real.log (Real.exp 1 * Kmax / ε) ^ 2 ≤ 36 * Real.log (Real.exp 1 / (c * ε)) ^ 2 := by
    have hlog1 : Real.log (Real.exp 1 * Kmax / ε) ≤ 6 * Real.log (Real.exp 1 / (c * ε)) := by
      calc Real.log (Real.exp 1 * Kmax / ε) ≤ Real.log ((Real.exp 1 / (c * ε)) ^ 6) :=
            Real.log_le_log (by positivity) hKu_le
        _ = 6 * Real.log (Real.exp 1 / (c * ε)) := by rw [Real.log_pow]; norm_num
    nlinarith [hlog_Ku_pos]
  have hdk_log : (dk : ℝ) * Real.log dk ≤ (d : ℝ) * Real.log d :=
    mul_le_mul hdk_le_d_r (Real.log_le_log (by linarith) hdk_le_d_r) hlog_dk_pos.le (by linarith)
  have hden_le :
      (dk : ℝ) * Real.log dk * Kmax * Real.log (Real.exp 1 * Kmax / ε) ^ 2 ≤
        108 * ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
          Real.log (Real.exp 1 / (c * ε)) ^ 2) / c := by
    have hprod := mul_le_mul hdk_log hlog_Ku_sq (sq_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hprod hK_pos.le
    dsimp only [Kmax] at hmul ⊢
    linarith [show (dk : ℝ) * Real.log dk * (3 * Real.log (Real.exp 1 / c) / c) *
        Real.log (Real.exp 1 * (3 * Real.log (Real.exp 1 / c) / c) / ε) ^ 2 =
        (dk : ℝ) * Real.log dk *
          Real.log (Real.exp 1 * (3 * Real.log (Real.exp 1 / c) / c) / ε) ^ 2 *
          (3 * Real.log (Real.exp 1 / c) / c) by ring,
      show (d : ℝ) * Real.log d * (36 * Real.log (Real.exp 1 / (c * ε)) ^ 2) *
        (3 * Real.log (Real.exp 1 / c) / c) =
        108 * ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
          Real.log (Real.exp 1 / (c * ε)) ^ 2) / c by ring]
  have hlce_pos : 0 < Real.log (Real.exp 1 / (c * ε)) :=
    Real.log_pos ((one_lt_div (mul_pos hc0 hε0)).mpr (by nlinarith [two_lt_exp_one]))
  have h3γ : 3 * γ = c_w * ε ^ 2 /
      (108 * ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
        Real.log (Real.exp 1 / (c * ε)) ^ 2) / c) := by
    dsimp only [γ]
    field_simp [hc0.ne', (by linarith : (d : ℝ) ≠ 0), hlog_d_pos.ne',
      (by linarith : Real.log (Real.exp 1 / c) ≠ 0), hlce_pos.ne']
    ring
  rw [h3γ]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- **Corollary 5.2 (`\label{cor:linear-gap}`)**:
There is an absolute constant $c_0 > 0$ such that for all $0 < \varepsilon \le 1$, $0 < c \le 1$,
and $d \ge 2$, there exists
$$\gamma \ge c_0 \cdot \frac{c}{d \log d \cdot \log(e / c)} \cdot
  \frac{\varepsilon^2}{\log^2(e / (c \varepsilon))}$$
such that for any square matrices $M_0, \dots, M_{k-1}$ over $\mathbb{F}$ of orders
$c d \le d_i \le d$ with $n = \prod_i d_i \ge d^{1/\gamma}$,
$R_{\mathbb{F}}^{rc}(\bigotimes_i M_i, \lfloor n^{1 - \gamma} \rfloor) \le n^\varepsilon$. -/
theorem rowColumnRigidity_piKronecker_linearGap_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {ε c : ℝ}, 0 < ε → ε ≤ 1 → 0 < c → c ≤ 1 →
        ∀ {d : ℕ}, 2 ≤ d →
        ∃ γ : ℝ,
          c₀ * (c * ε ^ 2 /
            ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
              Real.log (Real.exp 1 / (c * ε)) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, c * (d : ℝ) ≤ (d_vec i : ℝ) ∧ (d_vec i : ℝ) ≤ (d : ℝ)) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c_w, hc_w, hthm51⟩ := rowColumnRigidity_piKronecker_weighted_le (F := F)
  refine ⟨c_w / 324, by positivity, ?_⟩
  intro ε c hε0 hε1 hc0 hc1 d hd
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_d_pos : 0 < Real.log d := by linarith [half_lt_log_of_two_le hd_ge2]
  have hlc_ge1 : 1 ≤ Real.log (Real.exp 1 / c) :=
    (Real.le_log_iff_exp_le (div_pos (Real.exp_pos 1) hc0)).mpr
      ((le_div_iff₀ hc0).mpr (mul_le_of_le_one_right (Real.exp_pos 1).le hc1))
  have hlce_pos : 0 < Real.log (Real.exp 1 / (c * ε)) := by
    have hce1 : c * ε ≤ 1 := by nlinarith
    exact Real.log_pos ((one_lt_div (mul_pos hc0 hε0)).mpr (by nlinarith [two_lt_exp_one]))
  set γ : ℝ := (c_w / 324) * (c * ε ^ 2 /
    ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
      Real.log (Real.exp 1 / (c * ε)) ^ 2))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨γ, le_rfl, hγ_pos, ?_⟩
  intro k d_vec hd_bounds M n hn_ge
  have hn_gt1 : 1 < n := lt_of_lt_of_le (Real.one_lt_rpow (by linarith) (by positivity)) hn_ge
  rcases hε1.eq_or_lt with rfl | hε_lt1
  · calc (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ)
        ≤ (max (Fintype.card (TupleIndex d_vec)) (Fintype.card (TupleIndex d_vec)) : ℕ) :=
            Nat.cast_le.mpr (rowColumnRigidity_le_card _ _)
      _ = n := by simp [n]
      _ = n ^ (1 : ℝ) := (Real.rpow_one n).symm
  · have hd_pos : ∀ i : Fin k, 1 ≤ d_vec i := all_pos_of_one_lt_prod hn_gt1
    obtain ⟨k₁, emb, hd₁_ge2, _, hprod₁, hrc_strip, _⟩ := exists_piKronecker_strip_ones hd_pos M
    let d₁ : Fin k₁ → ℕ := fun j ↦ d_vec (emb j)
    let M₁ : ∀ j : Fin k₁, Matrix (Fin (d₁ j)) (Fin (d₁ j)) F := fun j ↦ M (emb j)
    have hn₁_eq : (∏ j : Fin k₁, (d₁ j : ℝ)) = n := by
      dsimp only [d₁, n]
      rw [← Nat.cast_prod, hprod₁, Nat.cast_prod]
    have hk₁_pos : 1 ≤ k₁ := by
      by_contra h0
      have hk0 : k₁ = 0 := by omega
      subst hk0; simp at hn₁_eq; linarith
    let e := Tuple.sort d₁
    let d' : Fin k₁ → ℕ := d₁ ∘ e
    let M' : ∀ j : Fin k₁, Matrix (Fin (d' j)) (Fin (d' j)) F := fun j ↦ M₁ (e j)
    have hd'_mono : Monotone d' := Tuple.monotone_sort d₁
    have hd'_ge2 : ∀ j : Fin k₁, 2 ≤ d' j := fun j ↦ hd₁_ge2 (e j)
    have hd'_bounds : ∀ j : Fin k₁, c * (d : ℝ) ≤ (d' j : ℝ) ∧ (d' j : ℝ) ≤ (d : ℝ) :=
      fun j ↦ hd_bounds (emb (e j))
    have hn'_eq : (∏ j : Fin k₁, (d' j : ℝ)) = n :=
      (Equiv.prod_comp e fun j ↦ (d₁ j : ℝ)).trans hn₁_eq
    let ik : Fin k₁ := ⟨k₁ - 1, by omega⟩
    have hdk'_ge2 : (2 : ℝ) ≤ (d' ik : ℝ) := by exact_mod_cast hd'_ge2 ik
    have hdk'_le_d : (d' ik : ℝ) ≤ (d : ℝ) := (hd'_bounds ik).2
    have hlog_dk'_pos : 0 < Real.log (d' ik) := by linarith [half_lt_log_of_two_le hdk'_ge2]
    set Kmax : ℝ := 3 * Real.log (Real.exp 1 / c) / c
    have hK_ge3 : (3 : ℝ) ≤ Kmax := by dsimp only [Kmax]; rw [le_div_iff₀ hc0]; nlinarith
    have h_upper : tupleMeanScore d' (fun _ ↦ (1 : ℝ)) ≤
        Kmax * (∑ j : Fin k₁, Real.log (d' j) / Real.log (d' ik)) *
          ((1 : ℝ) / (d' ik : ℝ)) := by
      have hlog_ratio : ∀ j : Fin k₁, 1 / (3 * Real.log (Real.exp 1 / c)) ≤
          Real.log (d' j) / Real.log (d' ik) := fun j ↦ by
        rw [div_le_div_iff₀ (by positivity) hlog_dk'_pos]
        have hdj_ge2 : (2 : ℝ) ≤ (d' j : ℝ) := by exact_mod_cast hd'_ge2 j
        have hlog_dj_gt : 1 / 2 < Real.log (d' j) := half_lt_log_of_two_le hdj_ge2
        have hdk'_le_prod : (d' ik : ℝ) ≤ (Real.exp 1 / c) * (d' j : ℝ) := by
          have h1 : (d' ik : ℝ) ≤ (1 / c) * (d' j : ℝ) := by
            rw [one_div_mul_eq_div, le_div_iff₀ hc0]
            have hmul := mul_le_mul_of_nonneg_right hdk'_le_d hc0.le
            linarith [(hd'_bounds j).1]
          exact h1.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [two_lt_exp_one]) hc0.le) (by linarith))
        have hlog_dk'_le : Real.log (d' ik) ≤ Real.log (Real.exp 1 / c) + Real.log (d' j) :=
          (Real.log_le_log (by linarith) hdk'_le_prod).trans_eq
            (Real.log_mul (by positivity) (by linarith))
        nlinarith
      have hsum_log : (k₁ : ℝ) / (3 * Real.log (Real.exp 1 / c)) ≤
          ∑ j : Fin k₁, Real.log (d' j) / Real.log (d' ik) := by
        calc (k₁ : ℝ) / (3 * Real.log (Real.exp 1 / c))
            = ∑ _j : Fin k₁, 1 / (3 * Real.log (Real.exp 1 / c)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ j : Fin k₁, Real.log (d' j) / Real.log (d' ik) :=
              Finset.sum_le_sum fun j _ ↦ hlog_ratio j
      have hmean_le : tupleMeanScore d' (fun _ ↦ (1 : ℝ)) ≤ (k₁ : ℝ) / (c * (d' ik : ℝ)) := by
        rw [tupleMeanScore_eq_sum]
        calc ∑ j : Fin k₁, (1 : ℝ) / (d' j : ℝ)
            ≤ ∑ _j : Fin k₁, (1 : ℝ) / (c * (d' ik : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left zero_le_one
                (by positivity) (by nlinarith [(hd'_bounds j).1])
          _ = (k₁ : ℝ) / (c * (d' ik : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      refine hmean_le.trans ?_
      have hid : (k₁ : ℝ) / (c * (d' ik : ℝ)) =
          Kmax * ((k₁ : ℝ) / (3 * Real.log (Real.exp 1 / c))) * ((1 : ℝ) / (d' ik : ℝ)) := by
        dsimp only [Kmax]
        field_simp [hc0.ne', (by linarith : (d' ik : ℝ) ≠ 0),
          (by linarith : Real.log (Real.exp 1 / c) ≠ 0)]
      rw [hid]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_log (by linarith)) (by positivity)
    have hγ_le_third := linearGap_gamma_le_third hc_w hc0 hc1 hε0 hε1 hd
      (hd'_ge2 ik) (Nat.cast_le.mp hdk'_le_d)
    have hfl_le := floor_two_mul_rpow_le_floor hd hdk'_le_d hn_gt1 hγ_pos hn_ge hγ_le_third
    have hmain := rowColumnRigidity_piKronecker_uniformWeight_of_upper hc_w hthm51 hε0 hε_lt1
      (by linarith : 1 ≤ Kmax) hk₁_pos hd'_ge2 hd'_mono h_upper M'
    rw [hn'_eq] at hmain
    calc (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ)
        ≤ (rowColumnRigidity (piKronecker M₁) ⌊n ^ (1 - γ)⌋₊ : ℝ) :=
            Nat.cast_le.mpr (hrc_strip _)
      _ = (rowColumnRigidity (piKronecker M') ⌊n ^ (1 - γ)⌋₊ : ℝ) := by
            rw [rowColumnRigidity_piKronecker_reindex_equiv e d₁ M₁]
      _ ≤ (rowColumnRigidity (piKronecker M') _ : ℝ) :=
            Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker M') hfl_le)
      _ ≤ n ^ ε := hmain

/-- **Theorem 1.4 (`\label{thm:main-intr}`)**:
There is an absolute constant $c_0 > 0$ such that for all $0 < \varepsilon \le 1$, $0 < c \le 1$,
and $d \ge 2$, there exists
$$\gamma \ge c_0 \cdot \frac{c}{d \log d \cdot \log(e / c)} \cdot
  \frac{\varepsilon^2}{\log^2(e / (c \varepsilon))}$$
such that for any square matrices $M_0, \dots, M_{k-1}$ over $\mathbb{F}$ of orders
$c d \le d_i \le d$ with $n = \prod_i d_i \ge d^{1/\gamma}$,
$R_{\mathbb{F}}(\bigotimes_i M_i, \lfloor n^{1 - \gamma} \rfloor) \le n^{1 + \varepsilon}$. -/
theorem rigidity_piKronecker_linearGap_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {ε c : ℝ}, 0 < ε → ε ≤ 1 → 0 < c → c ≤ 1 →
        ∀ {d : ℕ}, 2 ≤ d →
        ∃ γ : ℝ,
          c₀ * (c * ε ^ 2 /
            ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / c) *
              Real.log (Real.exp 1 / (c * ε)) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, c * (d : ℝ) ≤ (d_vec i : ℝ) ∧ (d_vec i : ℝ) ≤ (d : ℝ)) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ (1 + ε) := by
  obtain ⟨c₀, hc₀, hrc⟩ := rowColumnRigidity_piKronecker_linearGap_le (F := F)
  refine ⟨c₀, hc₀, fun {ε c} hε0 hε1 hc0 hc1 {d} hd ↦ ?_⟩
  obtain ⟨γ, hγ_lb, hγ_pos, hbound⟩ := hrc hε0 hε1 hc0 hc1 hd
  refine ⟨γ, hγ_lb, hγ_pos, fun {k} {d_vec} hd_bounds M hn_ge ↦ ?_⟩
  have hn_pos : 0 < ∏ i : Fin k, (d_vec i : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) _) hn_ge
  exact rigidity_le_rpow_one_add_of_rc M hn_pos (hbound hd_bounds M hn_ge)

end LinearGap

/-! ### 3. Square-root size-threshold rigidity bound (Corollary 5.3) -/

section SqrtThreshold

private lemma log_exp_four_sqrt_le_six_log_div {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (Real.exp 1 * (4 * Real.sqrt d) / ε) ^ 2 ≤ 36 * Real.log ((d : ℝ) / ε) ^ 2 := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hde_ge2 : 2 ≤ (d : ℝ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hlog_de_gt : 1 / 2 < Real.log ((d : ℝ) / ε) := half_lt_log_of_two_le hde_ge2
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : (d : ℝ) ≤ (d : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have he_le : Real.exp 1 ≤ ((d : ℝ) / ε) ^ 2 := by
    nlinarith [exp_one_lt_four]
  have h4_le : (4 : ℝ) ≤ ((d : ℝ) / ε) ^ 2 := by nlinarith
  have hprod_le : Real.exp 1 * (4 * Real.sqrt d) / ε ≤ ((d : ℝ) / ε) ^ 5 := by
    calc Real.exp 1 * (4 * Real.sqrt d) / ε
        = Real.exp 1 * 4 * (Real.sqrt d / ε) := by ring
      _ ≤ ((d : ℝ) / ε) ^ 2 * ((d : ℝ) / ε) ^ 2 * ((d : ℝ) / ε) :=
          mul_le_mul (mul_le_mul he_le h4_le (by norm_num) (by positivity))
            (div_le_div_of_nonneg_right hsqrt_le hε0.le) (by positivity) (by positivity)
      _ = ((d : ℝ) / ε) ^ 5 := by ring
  have hlog_le : Real.log (Real.exp 1 * (4 * Real.sqrt d) / ε) ≤ 5 * Real.log ((d : ℝ) / ε) :=
    (Real.log_le_log (by positivity) hprod_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (4 * Real.sqrt d) / ε) :=
    Real.log_nonneg ((one_le_div hε0).mpr (by nlinarith [two_lt_exp_one]))
  nlinarith

/-- **Corollary 5.3 (`\label{cor:dtod2-bound}`)**:
There is an absolute constant $c_0 > 0$ such that for all $d \ge 2$ and $0 < \varepsilon < 1$,
there exists
$$\gamma \ge c_0 \cdot \frac{1}{d^{3/2} \log d} \cdot
  \frac{\varepsilon^2}{\log^2(d / \varepsilon)}$$
such that for any square matrices $M_0, \dots, M_{k-1}$ over $\mathbb{F}$ of orders $d_i \le d$
where at most one factor satisfies $2 \le d_i < \sqrt{d}$, whenever $n = \prod_i d_i \ge
d^{1/\gamma}$,
$R_{\mathbb{F}}^{rc}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^\varepsilon$. -/
theorem rowColumnRigidity_piKronecker_sqrtBound_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ,
          c₀ * (ε ^ 2 /
            ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, d_vec i ≤ d) →
            (∀ i j : Fin k,
              (d_vec i : ℝ) < Real.sqrt d → (d_vec j : ℝ) < Real.sqrt d → i = j) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c_w, hc_w, hthm51⟩ := rowColumnRigidity_piKronecker_weighted_le (F := F)
  set c₀ : ℝ := min (c_w / 432) (1 / 16)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, hc₀_pos, fun {d} hd {ε} hε0 hε1 ↦ ?_⟩
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hd32_eq : (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd_pos,
      Real.rpow_one]
  have hd32_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hlog_d_gt : 1 / 2 < Real.log d := half_lt_log_of_two_le hd_ge2
  have hlog_d_pos : 0 < Real.log d := by linarith
  have hlog_de_gt : 1 / 2 < Real.log ((d : ℝ) / ε) :=
    half_lt_log_of_two_le ((le_div_iff₀ hε0).mpr (by nlinarith))
  have hlog_de_pos : 0 < Real.log ((d : ℝ) / ε) := by linarith
  set γ : ℝ := c₀ * (ε ^ 2 / ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le_inv : γ ≤ 1 / (Real.sqrt d + 1) := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hd32_ge : Real.sqrt d + 1 ≤ (d : ℝ) ^ (3 / 2 : ℝ) := by
      rw [hd32_eq]; nlinarith
    have hden_ge : (Real.sqrt d + 1) * (1 / 8) ≤
        (d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2 := by
      have hsq : (1 / 4 : ℝ) ≤ Real.log ((d : ℝ) / ε) ^ 2 := by nlinarith
      have h1 : (Real.sqrt d + 1) * (1 / 2) ≤ (d : ℝ) ^ (3 / 2 : ℝ) * Real.log d :=
        mul_le_mul hd32_ge hlog_d_gt.le (by norm_num) hd32_pos.le
      calc (Real.sqrt d + 1) * (1 / 8) = ((Real.sqrt d + 1) * (1 / 2)) * (1 / 4) := by ring
        _ ≤ ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d) * Real.log ((d : ℝ) / ε) ^ 2 :=
            mul_le_mul h1 hsq (by norm_num) (by positivity)
    have hnum_le : c₀ * ε ^ 2 ≤ 1 / 16 := by
      have : c₀ ≤ 1 / 16 := min_le_right _ _
      nlinarith [sq_nonneg ε]
    calc γ = (c₀ * ε ^ 2) /
          ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2) := by
            dsimp only [γ]; ring
      _ ≤ (1 / 16) / ((Real.sqrt d + 1) * (1 / 8)) :=
            div_le_div₀ (by norm_num) hnum_le (by positivity) hden_ge
      _ ≤ 1 / (Real.sqrt d + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨γ, le_rfl, hγ_pos, ?_⟩
  intro k d_vec hd_bounds h_at_most_one M n hn_ge
  have hn_gt1 : 1 < n := lt_of_lt_of_le (Real.one_lt_rpow (by linarith) (by positivity)) hn_ge
  have hd_pos_i : ∀ i : Fin k, 1 ≤ d_vec i := all_pos_of_one_lt_prod hn_gt1
  obtain ⟨k₁, emb, hd₁_ge2, _, hprod₁, hrc_strip, _⟩ := exists_piKronecker_strip_ones hd_pos_i M
  let d₁ : Fin k₁ → ℕ := fun j ↦ d_vec (emb j)
  let M₁ : ∀ j : Fin k₁, Matrix (Fin (d₁ j)) (Fin (d₁ j)) F := fun j ↦ M (emb j)
  have hn₁_eq : (∏ j : Fin k₁, (d₁ j : ℝ)) = n := by
    dsimp only [d₁, n]; rw [← Nat.cast_prod, hprod₁, Nat.cast_prod]
  have hk₁_ge : Real.sqrt d + 1 ≤ (k₁ : ℝ) := by
    have hn_le_dk : n ≤ (d : ℝ) ^ k₁ := by
      rw [← hn₁_eq, ← Nat.cast_prod, ← Nat.cast_pow]
      exact Nat.cast_le.mpr ((Finset.prod_le_prod fun j _ ↦ hd_bounds (emb j)).trans_eq (by simp))
    have h1γ_le_k : 1 / γ ≤ (k₁ : ℝ) :=
      (Real.rpow_le_rpow_left_iff (by linarith)).mp
        ((hn_ge.trans hn_le_dk).trans_eq (Real.rpow_natCast (d : ℝ) k₁).symm)
    have hs_le : Real.sqrt d + 1 ≤ 1 / γ := (le_div_iff₀ hγ_pos).mpr
      ((mul_le_mul_of_nonneg_left hγ_le_inv (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity)))
    linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hk₁_ge2 : 2 ≤ k₁ := by
    have : (2 : ℝ) ≤ (k₁ : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = m + 1 := ⟨k₁ - 1, by omega⟩
  have hm_ge_sqrt : Real.sqrt d ≤ (m : ℝ) := by
    have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    linarith
  let e := Tuple.sort d₁
  let d' : Fin (m + 1) → ℕ := d₁ ∘ e
  let M' : ∀ j : Fin (m + 1), Matrix (Fin (d' j)) (Fin (d' j)) F := fun j ↦ M₁ (e j)
  have hd'_mono : Monotone d' := Tuple.monotone_sort d₁
  have hd'_ge2 : ∀ j : Fin (m + 1), 2 ≤ d' j := fun j ↦ hd₁_ge2 (e j)
  have hd'_le : ∀ j : Fin (m + 1), d' j ≤ d := fun j ↦ hd_bounds (emb (e j))
  have hn'_eq : (∏ j : Fin (m + 1), (d' j : ℝ)) = n :=
    (Equiv.prod_comp e fun j ↦ (d₁ j : ℝ)).trans hn₁_eq
  have hsqrt_tail : ∀ j : Fin (m + 1), j.val ≠ 0 → Real.sqrt d ≤ (d' j : ℝ) := by
    intro j hj0
    by_contra hlt
    push Not at hlt
    have h0_le : (d' 0 : ℝ) ≤ (d' j : ℝ) := Nat.cast_le.mpr (hd'_mono (Nat.zero_le _))
    have heq := h_at_most_one (emb (e 0)) (emb (e j)) (lt_of_le_of_lt h0_le hlt) hlt
    exact hj0 (congrArg Fin.val (e.injective (emb.injective heq))).symm
  let ik : Fin (m + 1) := ⟨m, by omega⟩
  have hdk'_ge2 : (2 : ℝ) ≤ (d' ik : ℝ) := by exact_mod_cast hd'_ge2 ik
  have hdk'_le_d : (d' ik : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd'_le ik)
  have hlog_dk'_pos : 0 < Real.log (d' ik) := by linarith [half_lt_log_of_two_le hdk'_ge2]
  set Kmax : ℝ := 4 * Real.sqrt d
  have h_upper : tupleMeanScore d' (fun _ ↦ (1 : ℝ)) ≤
      Kmax * (∑ j : Fin (m + 1), Real.log (d' j) / Real.log (d' ik)) *
        ((1 : ℝ) / (d' ik : ℝ)) := by
    have hsum_log : (m : ℝ) / 2 ≤ ∑ j : Fin (m + 1), Real.log (d' j) / Real.log (d' ik) := by
      rw [Fin.sum_univ_succ]
      have h0_nn : 0 ≤ Real.log (d' 0) / Real.log (d' ik) :=
        div_nonneg (Real.log_nonneg (by
          have : (2 : ℝ) ≤ (d' 0 : ℝ) := by exact_mod_cast hd'_ge2 0
          linarith)) hlog_dk'_pos.le
      calc (m : ℝ) / 2 = ∑ _i : Fin m, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ i : Fin m, Real.log (d' i.succ) / Real.log (d' ik) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [div_le_div_iff₀ (by norm_num) hlog_dk'_pos]
              have hdj_sq : (d' ik : ℝ) ≤ (d' i.succ : ℝ) ^ 2 :=
                hdk'_le_d.trans ((Real.sq_sqrt hd_pos.le).symm.trans_le
                  (pow_le_pow_left₀ hsqrt_pos.le (hsqrt_tail i.succ (Nat.succ_ne_zero _)) 2))
              calc 1 * Real.log (d' ik) ≤ Real.log ((d' i.succ : ℝ) ^ 2) := by
                    rw [one_mul]; exact Real.log_le_log (by linarith) hdj_sq
                _ = Real.log (d' i.succ) * 2 := by rw [Real.log_pow]; norm_num; ring
        _ ≤ _ := le_add_of_nonneg_left h0_nn
    have hmean_le : tupleMeanScore d' (fun _ ↦ (1 : ℝ)) ≤ 2 * (m : ℝ) / Real.sqrt d := by
      rw [tupleMeanScore_eq_sum, Fin.sum_univ_succ]
      have h0_le : (1 : ℝ) / (d' 0 : ℝ) ≤ 1 := div_le_self zero_le_one (by
        have : (2 : ℝ) ≤ (d' 0 : ℝ) := by exact_mod_cast hd'_ge2 0
        linarith)
      have htail_le : ∑ i : Fin m, (1 : ℝ) / (d' i.succ : ℝ) ≤ (m : ℝ) / Real.sqrt d :=
        (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left zero_le_one hsqrt_pos
          (hsqrt_tail i.succ (Nat.succ_ne_zero _))).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div])
      have h1_le : (1 : ℝ) ≤ (m : ℝ) / Real.sqrt d := (one_le_div hsqrt_pos).mpr hm_ge_sqrt
      have htwo : (m : ℝ) / Real.sqrt d + (m : ℝ) / Real.sqrt d = 2 * (m : ℝ) / Real.sqrt d := by
        ring
      linarith
    have hid : 2 * (m : ℝ) / Real.sqrt d = Kmax * ((m : ℝ) / 2) * ((1 : ℝ) / (d : ℝ)) := by
      dsimp only [Kmax]
      have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      field_simp [hsqrt_pos.ne', hd_pos.ne']
      nlinarith
    exact hmean_le.trans (hid.trans_le (mul_le_mul
      (mul_le_mul_of_nonneg_left hsum_log (by dsimp only [Kmax]; positivity))
      (div_le_div_of_nonneg_left zero_le_one (by linarith) hdk'_le_d)
      (by positivity) (by positivity)))
  set γ' : ℝ := c_w * ε ^ 2 /
    ((d' ik : ℝ) * Real.log (d' ik) * Kmax * Real.log (Real.exp 1 * Kmax / ε) ^ 2)
  have hγ_le_third : 3 * γ ≤ γ' := by
    have hlog_sq := log_exp_four_sqrt_le_six_log_div hd hε0 hε1
    have hdk_log : (d' ik : ℝ) * Real.log (d' ik) ≤ (d : ℝ) * Real.log d :=
      mul_le_mul hdk'_le_d (Real.log_le_log (by linarith) hdk'_le_d) hlog_dk'_pos.le hd_pos.le
    have hden_le :
        (d' ik : ℝ) * Real.log (d' ik) * Kmax * Real.log (Real.exp 1 * Kmax / ε) ^ 2 ≤
          144 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2) := by
      rw [hd32_eq]
      have hprod := mul_le_mul hdk_log hlog_sq (sq_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hprod (by dsimp only [Kmax]; positivity : 0 ≤ Kmax)
      dsimp only [Kmax] at hmul ⊢
      linarith [show (d' ik : ℝ) * Real.log (d' ik) * (4 * Real.sqrt d) *
          Real.log (Real.exp 1 * (4 * Real.sqrt d) / ε) ^ 2 =
          (d' ik : ℝ) * Real.log (d' ik) *
            Real.log (Real.exp 1 * (4 * Real.sqrt d) / ε) ^ 2 * (4 * Real.sqrt d) by ring,
        show (d : ℝ) * Real.log d * (36 * Real.log ((d : ℝ) / ε) ^ 2) * (4 * Real.sqrt d) =
          144 * ((d : ℝ) * Real.sqrt d * Real.log d * Real.log ((d : ℝ) / ε) ^ 2) by ring]
    have hlog_K_pos : 0 < Real.log (Real.exp 1 * Kmax / ε) :=
      Real.log_pos ((one_lt_div hε0).mpr (by dsimp only [Kmax]; nlinarith [two_lt_exp_one]))
    have hc₀_le : 3 * c₀ ≤ c_w / 144 := by
      have : c₀ ≤ c_w / 432 := min_le_left _ _
      linarith
    calc 3 * γ = (3 * c₀) *
          (ε ^ 2 / ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2)) := by
            dsimp only [γ]; ring
      _ ≤ (c_w / 144) *
          (ε ^ 2 / ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2)) :=
            mul_le_mul_of_nonneg_right hc₀_le (by positivity)
      _ = c_w * ε ^ 2 /
          (144 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2)) := by ring
      _ ≤ γ' := div_le_div_of_nonneg_left (by positivity)
          (mul_pos (mul_pos (mul_pos (by linarith) hlog_dk'_pos)
            (by dsimp only [Kmax]; positivity)) (sq_pos_of_pos hlog_K_pos)) hden_le
  have hfl_le := floor_two_mul_rpow_le_floor hd hdk'_le_d hn_gt1 hγ_pos hn_ge hγ_le_third
  have hmain := rowColumnRigidity_piKronecker_uniformWeight_of_upper hc_w hthm51 hε0 hε1
    (by dsimp only [Kmax]; linarith : 1 ≤ Kmax) (by omega) hd'_ge2 hd'_mono h_upper M'
  rw [hn'_eq] at hmain
  calc (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ)
      ≤ (rowColumnRigidity (piKronecker M₁) ⌊n ^ (1 - γ)⌋₊ : ℝ) :=
          Nat.cast_le.mpr (hrc_strip _)
    _ = (rowColumnRigidity (piKronecker M') ⌊n ^ (1 - γ)⌋₊ : ℝ) := by
          rw [rowColumnRigidity_piKronecker_reindex_equiv e d₁ M₁]
    _ ≤ (rowColumnRigidity (piKronecker M') _ : ℝ) :=
          Nat.cast_le.mpr (rowColumnRigidity_anti (piKronecker M') hfl_le)
    _ ≤ n ^ ε := hmain

end SqrtThreshold

/-! ### 4. Bin-packing reduction and general unequal-size bounds (Theorems 5.4 and 1.3) -/

section NoAssumption

/-- **Greedy bin-packing lemma (proof of Theorem 5.4)**:
Every tuple `d_vec : Fin k → ℕ` with `2 ≤ d_vec i ≤ d` admits a partition into `k'` nonempty bins
whose products satisfy `2 ≤ a_j ≤ d`, with at most one bin satisfying `a_j < √d`. -/
theorem exists_bin_packing_sqrt_threshold {d : ℕ} (hd : 2 ≤ d) :
    ∀ {k : ℕ} (d_vec : Fin k → ℕ), (∀ i : Fin k, 2 ≤ d_vec i ∧ d_vec i ≤ d) →
      ∃ (k' : ℕ) (bin : Fin k → Fin k'),
        (∀ j : Fin k', (Finset.univ.filter fun i : Fin k ↦ bin i = j).Nonempty) ∧
        (∀ j : Fin k',
          let a := ∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin i = j, d_vec i
          2 ≤ a ∧ a ≤ d) ∧
        (∀ j₁ j₂ : Fin k',
          (∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin i = j₁, (d_vec i : ℝ)) < Real.sqrt d →
          (∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin i = j₂, (d_vec i : ℝ)) < Real.sqrt d →
          j₁ = j₂) := by
  classical
  have _ := hd
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j₁ _ _ ↦ Fin.elim0 j₁⟩
  | succ k ih =>
    intro d_vec hd_bounds
    let d_tail : Fin k → ℕ := fun i ↦ d_vec i.succ
    obtain ⟨k', bin', hne', hprod', huniq'⟩ := ih d_tail fun i ↦ hd_bounds i.succ
    let x : ℕ := d_vec 0
    have hx_bounds : 2 ≤ x ∧ x ≤ d := hd_bounds 0
    let a' : Fin k' → ℕ :=
      fun j ↦ ∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin' i = j, d_tail i
    have ha'_cast : ∀ j : Fin k',
        (a' j : ℝ) = ∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin' i = j, (d_tail i : ℝ) :=
      fun j ↦ by simp [a', Nat.cast_prod]
    have hsqrt_iff : ∀ j : Fin k', (a' j : ℝ) < Real.sqrt d ↔ a' j ^ 2 < d := fun j ↦ by
      rw [Real.lt_sqrt (Nat.cast_nonneg _), ← Nat.cast_pow]; exact Nat.cast_lt
    by_cases hex : ∃ j : Fin k', a' j * x ≤ d
    · let j₀ : Fin k' :=
        if hsm : ∃ j : Fin k', a' j * x ≤ d ∧ a' j ^ 2 < d then Classical.choose hsm
        else Classical.choose hex
      have hj₀_le : a' j₀ * x ≤ d := by
        dsimp only [j₀]; split_ifs with hsm
        · exact (Classical.choose_spec hsm).1
        · exact Classical.choose_spec hex
      let bin : Fin (k + 1) → Fin k' := Fin.cons j₀ bin'
      have hfib_eq : ∀ j : Fin k',
          (Finset.univ.filter fun i : Fin (k + 1) ↦ bin i = j) =
            if j = j₀ then
              insert 0 ((Finset.univ.filter fun i : Fin k ↦ bin' i = j).image Fin.succ)
            else (Finset.univ.filter fun i : Fin k ↦ bin' i = j).image Fin.succ := fun j ↦ by
        ext i
        refine Fin.cases ?_ (fun _ ↦ ?_) i
        · split_ifs with hjj
          · subst hjj; simp [bin]
          · simp [bin, Ne.symm hjj]
        · split_ifs <;> simp [bin]
      have hprod_eq : ∀ j : Fin k',
          (∏ i ∈ Finset.univ.filter fun i : Fin (k + 1) ↦ bin i = j, d_vec i) =
            if j = j₀ then x * a' j else a' j := fun j ↦ by
        rw [hfib_eq j]; split_ifs
        · rw [Finset.prod_insert (by simp),
            Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
        · exact Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      refine ⟨k', bin, fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ h₁ h₂ ↦ ?_⟩
      · rw [hfib_eq j]; split_ifs
        · exact Finset.insert_nonempty _ _
        · exact (hne' j).image Fin.succ
      · dsimp only; rw [hprod_eq j]; split_ifs with hjj
        · have ha_ge2 : 2 ≤ a' j := (hprod' j).1
          have hx_ge2 : 2 ≤ x := hx_bounds.1
          exact ⟨by nlinarith, by rw [Nat.mul_comm]; exact hjj ▸ hj₀_le⟩
        · exact hprod' j
      · have hprod_real : ∀ j : Fin k',
            (∏ i ∈ Finset.univ.filter fun i : Fin (k + 1) ↦ bin i = j, (d_vec i : ℝ)) =
              ((∏ i ∈ Finset.univ.filter fun i : Fin (k + 1) ↦ bin i = j, d_vec i : ℕ) : ℝ) :=
          fun _ ↦ by simp [Nat.cast_prod]
        rw [hprod_real j₁, hprod_eq j₁] at h₁
        rw [hprod_real j₂, hprod_eq j₂] at h₂
        have hlt_old : ∀ j : Fin k',
            ((if j = j₀ then x * a' j else a' j : ℕ) : ℝ) < Real.sqrt d → a' j ^ 2 < d := by
          intro j hj
          rw [Real.lt_sqrt (Nat.cast_nonneg _), ← Nat.cast_pow, Nat.cast_lt] at hj
          split_ifs at hj
          · have hle : a' j ≤ x * a' j := Nat.le_mul_of_pos_left _ (by have := hx_bounds.1; omega)
            exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) hj
          · exact hj
        exact huniq' j₁ j₂
          (by rw [← ha'_cast j₁]; exact (hsqrt_iff j₁).mpr (hlt_old j₁ h₁))
          (by rw [← ha'_cast j₂]; exact (hsqrt_iff j₂).mpr (hlt_old j₂ h₂))
    · push Not at hex
      let bin : Fin (k + 1) → Fin (k' + 1) := Fin.cons 0 fun i ↦ (bin' i).succ
      have hfib_zero : (Finset.univ.filter fun i : Fin (k + 1) ↦ bin i = 0) = {0} := by
        ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [bin]
      have hfib_succ : ∀ j : Fin k',
          (Finset.univ.filter fun i : Fin (k + 1) ↦ bin i = j.succ) =
            (Finset.univ.filter fun i : Fin k ↦ bin' i = j).image Fin.succ := fun j ↦ by
        ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [bin, Fin.succ_ne_zero, eq_comm]
      refine ⟨k' + 1, bin, fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ h₁ h₂ ↦ ?_⟩
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hfib_zero]; exact Finset.singleton_nonempty 0
        · rw [hfib_succ j']; exact (hne' j').image Fin.succ
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · dsimp only; rw [hfib_zero, Finset.prod_singleton]; exact hx_bounds
        · dsimp only
          rw [hfib_succ j', Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
          exact hprod' j'
      · have hzero_imp_no_succ :
            (x : ℝ) < Real.sqrt d → ∀ j' : Fin k', ¬ (a' j' : ℝ) < Real.sqrt d := by
          intro hx_lt j' ha_lt
          rw [Real.lt_sqrt (Nat.cast_nonneg _), ← Nat.cast_pow, Nat.cast_lt] at hx_lt
          have ha2 : a' j' ^ 2 < d := (hsqrt_iff j').mp ha_lt
          have hsq : d ^ 2 < (a' j' * x) ^ 2 := Nat.pow_lt_pow_left (hex j') (by omega)
          nlinarith
        revert h₁ h₂
        refine Fin.cases ?_ (fun j₁' ↦ ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' ↦ ?_) j₂ <;>
          intro h₁ h₂
        · rfl
        · exfalso
          rw [hfib_zero, Finset.prod_singleton] at h₁
          rw [hfib_succ j₂', Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h),
            ← ha'_cast j₂'] at h₂
          exact hzero_imp_no_succ h₁ j₂' h₂
        · exfalso
          rw [hfib_succ j₁', Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h),
            ← ha'_cast j₁'] at h₁
          rw [hfib_zero, Finset.prod_singleton] at h₂
          exact hzero_imp_no_succ h₂ j₁' h₁
        · congr 1
          rw [hfib_succ j₁', Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)] at h₁
          rw [hfib_succ j₂', Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)] at h₂
          exact huniq' j₁' j₂' h₁ h₂

private lemma rowColumnRigidity_piKronecker_group_by_bin {F : Type*} [Field F]
    {k k' : ℕ} (bin : Fin k → Fin k') (d_vec : Fin k → ℕ)
    (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F) (r : ℕ) :
    ∃ (cardProd : Fin k' → ℕ)
      (A : ∀ j : Fin k', Matrix (Fin (cardProd j)) (Fin (cardProd j)) F),
      (∀ j : Fin k',
        cardProd j = ∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin i = j, d_vec i) ∧
      rowColumnRigidity (piKronecker M) r = rowColumnRigidity (piKronecker A) r := by
  classical
  let Fiber := fun j : Fin k' ↦ {i : Fin k // bin i = j}
  let FiberIdx := fun j : Fin k' ↦ ∀ i : Fiber j, Fin (d_vec i.1)
  let cardProd : Fin k' → ℕ := fun j ↦ Fintype.card (FiberIdx j)
  have hcard_eq : ∀ j : Fin k',
      cardProd j = ∏ i ∈ Finset.univ.filter fun i : Fin k ↦ bin i = j, d_vec i := fun j ↦ by
    dsimp only [cardProd, FiberIdx, Fiber]
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_subtype (Finset.univ.filter fun i : Fin k ↦ bin i = j)
      (fun _ ↦ by simp) (fun i ↦ d_vec i)).symm
  let ψ : ∀ j : Fin k', FiberIdx j ≃ Fin (cardProd j) := fun _ ↦ Fintype.equivFinOfCardEq rfl
  let A : ∀ j : Fin k', Matrix (Fin (cardProd j)) (Fin (cardProd j)) F := fun j ↦
    _root_.Matrix.reindex (ψ j) (ψ j)
      (_root_.Matrix.of fun u v : FiberIdx j ↦ ∏ i : Fiber j, M i.1 (u i) (v i))
  let Φ : TupleIndex d_vec ≃ TupleIndex cardProd :=
    { toFun := fun x j ↦ ψ j fun i ↦ x i.1
      invFun := fun x' i ↦ ((ψ (bin i)).symm (x' (bin i))) ⟨i, rfl⟩
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x' ↦ by
        ext j
        have h1 : (fun i : Fiber j ↦ ((ψ (bin i.1)).symm (x' (bin i.1))) ⟨i.1, rfl⟩) =
            (ψ j).symm (x' j) := by
          ext ⟨i, hi⟩; subst hi; rfl
        simp [h1] }
  have hmat : _root_.Matrix.reindex Φ Φ (piKronecker M) = piKronecker A := by
    ext x' y'
    simp only [_root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply, piKronecker_apply, A,
      _root_.Matrix.of_apply]
    rw [(Fintype.prod_sigma
      (fun p : Σ j : Fin k', Fiber j ↦
        M p.2.1 (((ψ p.1).symm (x' p.1)) p.2) (((ψ p.1).symm (y' p.1)) p.2))).symm]
    refine (Equiv.prod_comp (Equiv.sigmaFiberEquiv bin)
      fun i : Fin k ↦ M i (Φ.symm x' i) (Φ.symm y' i)).symm.trans
      (Finset.prod_congr rfl fun p _ ↦ ?_)
    rcases p with ⟨j, ⟨i, hi⟩⟩
    subst hi; rfl
  exact ⟨cardProd, A, hcard_eq, by rw [← hmat, rowColumnRigidity_reindex]⟩

/-- **Theorem 5.4 (`\label{thm:row-column-main-noassum}`), headline quantitative form**:
There is an absolute constant $c_0 > 0$ such that for all $d \ge 2$ and $0 < \varepsilon < 1$,
there exists
$$\gamma \ge c_0 \cdot \frac{1}{d^{3/2} \log d} \cdot
  \frac{\varepsilon^2}{\log^2(d / \varepsilon)}$$
such that for any sequence of square matrices $M_i \in \mathbb{F}^{d_i \times d_i}$ with
$d_i \le d$ and $n = \prod_i d_i \ge d^{1/\gamma}$,
$R_{\mathbb{F}}^{rc}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^\varepsilon$. -/
theorem rowColumnRigidity_piKronecker_noAssum_quant_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ,
          c₀ * (ε ^ 2 /
            ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, d_vec i ≤ d) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c₀, hc₀, hsqrt⟩ := rowColumnRigidity_piKronecker_sqrtBound_le (F := F)
  refine ⟨c₀, hc₀, fun {d} hd {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨γ, hγ_lb, hγ_pos, hbound⟩ := hsqrt hd (ε := ε) hε0 hε1
  refine ⟨γ, hγ_lb, hγ_pos, ?_⟩
  intro k d_vec hd_bounds M n hn_ge
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_gt1 : 1 < n := lt_of_lt_of_le (Real.one_lt_rpow (by linarith) (by positivity)) hn_ge
  have hd_pos_i : ∀ i : Fin k, 1 ≤ d_vec i := all_pos_of_one_lt_prod hn_gt1
  obtain ⟨k₁, emb, hd₁_ge2, _, hprod₁, hrc_strip, _⟩ := exists_piKronecker_strip_ones hd_pos_i M
  let d₁ : Fin k₁ → ℕ := fun j ↦ d_vec (emb j)
  let M₁ : ∀ j : Fin k₁, Matrix (Fin (d₁ j)) (Fin (d₁ j)) F := fun j ↦ M (emb j)
  have hn₁_eq : (∏ j : Fin k₁, (d₁ j : ℝ)) = n := by
    dsimp only [d₁, n]; rw [← Nat.cast_prod, hprod₁, Nat.cast_prod]
  obtain ⟨k', bin, _, hbin_bounds, hbin_uniq⟩ :=
    exists_bin_packing_sqrt_threshold hd d₁ (fun j ↦ ⟨hd₁_ge2 j, hd_bounds (emb j)⟩)
  obtain ⟨cardProd, A, hcard_eq, hrig_eq⟩ :=
    rowColumnRigidity_piKronecker_group_by_bin bin d₁ M₁ ⌊n ^ (1 - γ)⌋₊
  have hcard_cast : ∀ j : Fin k',
      (cardProd j : ℝ) = ∏ i ∈ Finset.univ.filter fun i : Fin k₁ ↦ bin i = j, (d₁ i : ℝ) :=
    fun j ↦ by rw [hcard_eq j, Nat.cast_prod]
  have hn'_eq : (∏ j : Fin k', (cardProd j : ℝ)) = n := by
    simp_rw [hcard_cast]
    rw [Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := bin)
      (fun _ _ ↦ Finset.mem_univ _), hn₁_eq]
  have hmain := hbound (fun j ↦ by rw [hcard_eq j]; exact (hbin_bounds j).2)
    (fun j₁ j₂ h₁ h₂ ↦ hbin_uniq j₁ j₂ (by rwa [← hcard_cast j₁]) (by rwa [← hcard_cast j₂]))
    A (by rwa [hn'_eq])
  rw [hn'_eq] at hmain
  exact (Nat.cast_le.mpr (hrc_strip _)).trans (hrig_eq ▸ hmain)

/-- **Theorem 5.4 (`\label{thm:row-column-main-noassum}`), `1 / (d^{3/2} log³ d log²(e/ε))`
corollary**: separates the `log d` and `log(e/ε)` factors in Theorem 5.4. -/
theorem rowColumnRigidity_piKronecker_noAssum_logCube_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ,
          c₀ * (ε ^ 2 /
            ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (Real.exp 1 / ε) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, d_vec i ≤ d) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c₀, hc₀, hrc⟩ := rowColumnRigidity_piKronecker_noAssum_quant_le (F := F)
  refine ⟨c₀ / 9, by positivity, fun {d} hd {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨γ, hγ_lb, hγ_pos, hbound⟩ := hrc hd hε0 hε1
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_gt : 1 / 2 < Real.log d := half_lt_log_of_two_le hd_ge2
  have hloge_gt : 1 < Real.log (Real.exp 1 / ε) :=
    (Real.lt_log_iff_exp_lt (div_pos (Real.exp_pos 1) hε0)).mpr
      ((lt_div_iff₀ hε0).mpr (mul_lt_of_lt_one_right (Real.exp_pos 1) hε1))
  have hlog_de_le : Real.log ((d : ℝ) / ε) ≤ 3 * Real.log d * Real.log (Real.exp 1 / ε) := by
    have hsplit : Real.log ((d : ℝ) / ε) = Real.log d + Real.log (1 / ε) := by
      rw [div_eq_mul_one_div, Real.log_mul (by linarith) (by positivity)]
    have h1e : Real.log (1 / ε) ≤ Real.log (Real.exp 1 / ε) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by linarith [two_lt_exp_one]) hε0.le)
    rw [hsplit]; nlinarith
  have hlog_de_pos : 0 < Real.log ((d : ℝ) / ε) :=
    Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hden : (d : ℝ) ^ (3 / 2 : ℝ) * Real.log d * Real.log ((d : ℝ) / ε) ^ 2 ≤
      9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (Real.exp 1 / ε) ^ 2) := by
    have hd32_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hsq : Real.log ((d : ℝ) / ε) ^ 2 ≤ 9 * Real.log d ^ 2 * Real.log (Real.exp 1 / ε) ^ 2 := by
      have := pow_le_pow_left₀ hlog_de_pos.le hlog_de_le 2
      linarith [show (3 * Real.log d * Real.log (Real.exp 1 / ε)) ^ 2 =
        9 * Real.log d ^ 2 * Real.log (Real.exp 1 / ε) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos hd32_pos (by linarith : 0 < Real.log d)).le
    linarith [show (d : ℝ) ^ (3 / 2 : ℝ) * Real.log d *
        (9 * Real.log d ^ 2 * Real.log (Real.exp 1 / ε) ^ 2) =
        9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (Real.exp 1 / ε) ^ 2) by ring]
  refine ⟨γ, ?_, hγ_pos, hbound⟩
  refine le_trans ?_ hγ_lb
  have hrw : (c₀ / 9) * (ε ^ 2 /
      ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (Real.exp 1 / ε) ^ 2)) =
      c₀ * (ε ^ 2 / (9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 *
        Real.log (Real.exp 1 / ε) ^ 2))) := by ring
  rw [hrw]
  refine mul_le_mul_of_nonneg_left ?_ hc₀.le
  have hd32_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden

/-- **Theorem 5.4 (`\label{thm:row-column-main-noassum}`), existential form**:
Given $d \ge 2$ and $0 < \varepsilon < 1$, there exists $\gamma > 0$ such that any
$M_i \in \mathbb{F}^{d_i \times d_i}$ ($d_i \le d$) with $n = \prod_i d_i \ge d^{1/\gamma}$
satisfy $R_{\mathbb{F}}^{rc}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^\varepsilon$. -/
theorem rowColumnRigidity_piKronecker_noAssum_le {F : Type*} [Field F]
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {k : ℕ} {d_vec : Fin k → ℕ},
        (∀ i : Fin k, d_vec i ≤ d) →
        ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
          let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
          (d : ℝ) ^ (1 / γ) ≤ n →
          (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨_, _, hquant⟩ := rowColumnRigidity_piKronecker_noAssum_quant_le (F := F)
  obtain ⟨γ, _, hγ_pos, hbound⟩ := hquant hd hε0 hε1
  exact ⟨γ, hγ_pos, hbound⟩

/-- **Theorem 1.3 (`\label{thm:unequal-intr-no-assum}`), headline quantitative form**:
There is an absolute constant $c_0 > 0$ such that for all $d \ge 2$ and $0 < \varepsilon < 1$,
there exists
$$\gamma \ge c_0 \cdot \frac{1}{d^{3/2} \log^3 d} \cdot
  \frac{\varepsilon^2}{\log^2(e / \varepsilon)}$$
(and in fact $\gamma \ge c_0 \frac{\varepsilon^2}{d^{3/2} \log d \log^2(d / \varepsilon)}$) such
that for any square matrices $M_i \in \mathbb{F}^{d_i \times d_i}$ with $d_i \le d$ and
$n = \prod_i d_i \ge d^{1/\gamma}$,
$R_{\mathbb{F}}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{1+\varepsilon}$. -/
theorem rigidity_piKronecker_noAssum_quant_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ,
          c₀ * (ε ^ 2 /
            ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (Real.exp 1 / ε) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, d_vec i ≤ d) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ (1 + ε) := by
  obtain ⟨c₀, hc₀, hrc⟩ := rowColumnRigidity_piKronecker_noAssum_logCube_le (F := F)
  refine ⟨c₀, hc₀, fun {d} hd {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨γ, hγ_lb, hγ_pos, hbound⟩ := hrc hd hε0 hε1
  refine ⟨γ, hγ_lb, hγ_pos, fun {k} {d_vec} hd_bounds M hn_ge ↦ ?_⟩
  have hn_pos : 0 < ∏ i : Fin k, (d_vec i : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < d)) _) hn_ge
  exact rigidity_le_rpow_one_add_of_rc M hn_pos (hbound hd_bounds M hn_ge)

/-- **Theorem 1.3 (`\label{thm:unequal-intr-no-assum}`, `log(1/ε)` form for `0 < ε ≤ 1 / 2`)**:
Gives the literal $\gamma \ge c_0 \frac{1}{d^{3/2} \log^3 d} \cdot
\frac{\varepsilon^2}{\log^2(1/\varepsilon)}$ lower bound. -/
theorem rigidity_piKronecker_noAssum_half_le {F : Type*} [Field F] :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ γ : ℝ,
          c₀ * (ε ^ 2 /
            ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (1 / ε) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {k : ℕ} {d_vec : Fin k → ℕ},
            (∀ i : Fin k, d_vec i ≤ d) →
            ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
              let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
              (d : ℝ) ^ (1 / γ) ≤ n →
              (rigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ (1 + ε) := by
  obtain ⟨c₀, hc₀, hq⟩ := rigidity_piKronecker_noAssum_quant_le (F := F)
  refine ⟨c₀ / 9, by positivity, fun {d} hd {ε} hε0 hεh ↦ ?_⟩
  obtain ⟨γ, hγ_lb, hγ_pos, hbound⟩ := hq hd hε0 (by linarith)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd_pos : 0 < Real.log d := by linarith [half_lt_log_of_two_le hd_ge2]
  have hd32_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hlog1e_gt : 1 / 2 < Real.log (1 / ε) :=
    half_lt_log_of_two_le ((le_div_iff₀ hε0).mpr (by linarith))
  have hloge_eq : Real.log (Real.exp 1 / ε) = 1 + Real.log (1 / ε) := by
    rw [div_eq_mul_one_div, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]
  have hsq : Real.log (Real.exp 1 / ε) ^ 2 ≤ 9 * Real.log (1 / ε) ^ 2 := by
    rw [hloge_eq]; nlinarith
  refine ⟨γ, ?_, hγ_pos, hbound⟩
  refine le_trans ?_ hγ_lb
  have hrw : (c₀ / 9) * (ε ^ 2 / ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (1 / ε) ^ 2)) =
      c₀ * (ε ^ 2 / (9 * ((d : ℝ) ^ (3 / 2 : ℝ) * Real.log d ^ 3 * Real.log (1 / ε) ^ 2))) := by
    ring
  rw [hrw]
  have hloge_pos : 0 < Real.log (Real.exp 1 / ε) := by linarith
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_)
    hc₀.le
  have hmul := mul_le_mul_of_nonneg_left hsq
    (mul_pos hd32_pos (pow_pos hlogd_pos 3)).le
  linarith

/-- **Theorem 1.3 (`\label{thm:unequal-intr-no-assum}`, all `ε > 0`)**:
For every $d \ge 2$ and every $\varepsilon > 0$ (including $\varepsilon \ge 1$), there exists
$\gamma > 0$ such that any $M_i \in \mathbb{F}^{d_i \times d_i}$ ($d_i \le d$) with
$n = \prod_i d_i \ge d^{1/\gamma}$ satisfy
$R_{\mathbb{F}}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{1+\varepsilon}$. -/
theorem rigidity_piKronecker_noAssum_le {F : Type*} [Field F]
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {k : ℕ} {d_vec : Fin k → ℕ},
        (∀ i : Fin k, d_vec i ≤ d) →
        ∀ (M : ∀ i : Fin k, Matrix (Fin (d_vec i)) (Fin (d_vec i)) F),
          let n : ℝ := ∏ i : Fin k, (d_vec i : ℝ)
          (d : ℝ) ^ (1 / γ) ≤ n →
          (rigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ (1 + ε) := by
  by_cases hε1 : ε < 1
  · obtain ⟨_, _, hq⟩ := rigidity_piKronecker_noAssum_quant_le (F := F)
    obtain ⟨γ, _, hγ_pos, hbound⟩ := hq hd hε0 hε1
    exact ⟨γ, hγ_pos, hbound⟩
  · push Not at hε1
    refine ⟨1, zero_lt_one, ?_⟩
    intro k d_vec _ M n hn_ge
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hn_ge1 : (1 : ℝ) ≤ n :=
      (by norm_num : (1 : ℝ) ≤ 2).trans (hd_ge2.trans (by simpa using hn_ge))
    have hcard : (Fintype.card (TupleIndex d_vec) : ℝ) = n := by
      rw [Fintype.card_pi, Nat.cast_prod]; simp [n]
    have hrig_sq : rigidity (piKronecker M) ⌊n ^ (1 - (1 : ℝ))⌋₊ ≤
        Fintype.card (TupleIndex d_vec) * Fintype.card (TupleIndex d_vec) :=
      (rigidity_le_card_mul_rowColumnRigidity (piKronecker M) _).trans
        (Nat.mul_le_mul_left _ ((rowColumnRigidity_le_card _ _).trans_eq (max_self _)))
    calc (rigidity (piKronecker M) ⌊n ^ (1 - (1 : ℝ))⌋₊ : ℝ)
        ≤ ((Fintype.card (TupleIndex d_vec) * Fintype.card (TupleIndex d_vec) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hrig_sq
      _ = n ^ (2 : ℝ) := by rw [Nat.cast_mul, hcard, Real.rpow_two, sq]
      _ ≤ n ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)

end NoAssumption

end Papers.arxiv_2103_05631
