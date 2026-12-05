module

/-
Source paper attribution (adapted work):
  Title: Lower bounds for integration and recovery in L_2
  Authors: Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral
  Source: arXiv:2108.11853v2, https://arxiv.org/abs/2108.11853v2
    (Journal of Complexity 72 (2022), 101662, DOI: 10.1016/j.jco.2022.101662)
  Copyright © 2022 Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: Provided without warranties of any kind; see Section 5 of CC BY 4.0.
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
  Non-endorsement: Nothing herein constitutes or implies endorsement by the original authors.
-/

public import Papers.arxiv_2108_11853.FiniteTraceLower
public import Papers.arxiv_2108_11853.FiniteTraceUpper

/-!
# Tight Asymptotics and Logarithmic Sampling Gap in Borderline Periodic Sobolev Spaces

This module combines the finite-trace integration lower bounds (`FiniteTraceLower`) with the
Dirichlet-kernel recovery upper bounds (`FiniteTraceUpper`) to establish sharp two-sided
asymptotic rates in univariate $1$-periodic Sobolev reproducing kernel Hilbert spaces $H_\gamma$
under dyadic weight regularity and logarithmic smoothness:

1. **Exact asymptotic order under dyadic weight regularity**
   (`asympEq_sq_periodicIntError_and_samplingNumber_of_doubling`): for symmetric
   $\gamma \in \ell_2(\mathbb{Z})$ non-increasing on $\mathbb{N}_0$ with $\gamma_{2n} \ge b\gamma_n$
   ($b > 0$), both $e_n(H_\gamma, \mathrm{INT})^2$ and $g_n(H_\gamma, L_2)^2$ are asymptotically
   equivalent to $\frac{1}{n} \sum_{j > n} \gamma_j^2$.
2. **Logarithmic smoothness specialization** (`asympEq_periodicSobolev_of_log_tail`): when
   $\gamma_k = k^{-1/2} (\log k)^{-\beta}$ for all sufficiently large $k$ ($\beta > 1/2$),
   $a_n(H_\gamma, L_2) \asymp n^{-1/2} (\log n)^{-\beta}$ whereas
   $e_n(H_\gamma, \mathrm{INT}) \asymp g_n(H_\gamma, L_2) \asymp n^{-1/2} (\log n)^{-\beta + 1/2}$,
   exhibiting a genuine $\sqrt{\log n}$ gap in the square-summable singular-value regime.
3. **Existential logarithmic-gap realization** (`exists_periodicSobolev_logarithmic_gap`): for
   every $\beta > 1/2$, `logSobolevSeq β hβ` realizes these asymptotic rates.

## Main declarations

* `Papers.arxiv_2108_11853.asympEq_sq_periodicIntError_and_samplingNumber_of_doubling`
* `Papers.arxiv_2108_11853.asympEq_periodicSobolev_of_log_tail`
* `Papers.arxiv_2108_11853.exists_periodicSobolev_logarithmic_gap`

## Source correspondence

* `main.tex` (arXiv:2108.11853v2):
  - Lines 945–970 and 975–987 (Theorem 4, `\label{thm:border-case}` and proof):
    `Papers.arxiv_2108_11853.asympEq_sq_periodicIntError_and_samplingNumber_of_doubling`,
    `Papers.arxiv_2108_11853.asympEq_periodicSobolev_of_log_tail`.
  - Lines 327–341 (boxed logarithmic-gap theorem in Section 1):
    `Papers.arxiv_2108_11853.exists_periodicSobolev_logarithmic_gap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_11853

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace _root_.RKHS
open scoped NNReal ENNReal InnerProductSpace Topology lp

private lemma tail_sum_shift_one_le {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k)) (n : ℕ) :
    (∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) ≤ ∑' j : ℕ, (γ (n + j : ℤ)) ^ 2 := by
  have hnn : ∀ z : ℤ, 0 ≤ γ z := nonneg_of_symm_antitone h_symm h_anti
  refine (summable_periodic_tail_sq γ (n + 1)).tsum_le_tsum (fun j ↦ ?_)
    (summable_periodic_tail_sq γ n)
  have hc1 : (n + 1 + j : ℤ) = ((n + j + 1 : ℕ) : ℤ) := by push_cast; ring
  have hc2 : (n + j : ℤ) = ((n + j : ℕ) : ℤ) := by push_cast; rfl
  rw [hc1, hc2]
  exact pow_le_pow_left₀ (hnn _) (h_anti (Nat.le_succ (n + j))) 2

private lemma head_sq_le_doubling_tail_avg {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k))
    {b : ℝ} (hb : 0 < b) (h_reg : ∀ n : ℕ, b * γ n ≤ γ (2 * n : ℤ))
    {m : ℕ} (hm : 1 ≤ m) :
    (γ ((m : ℤ) + 1)) ^ 2 ≤
      (1 / b ^ 2) * ((1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2) := by
  have hnn : ∀ z : ℤ, 0 ≤ γ z := nonneg_of_symm_antitone h_symm h_anti
  have hb_step : b * γ ((m : ℤ) + 1) ≤ γ ((2 * m : ℕ) : ℤ) := by
    have hm_le : γ ((m : ℤ) + 1) ≤ γ (m : ℤ) := by
      have hc : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hc]
      exact h_anti (Nat.le_succ m)
    exact (mul_le_mul_of_nonneg_left hm_le hb.le).trans (h_reg m)
  have hrange : (m : ℝ) * (b * γ ((m : ℤ) + 1)) ^ 2 ≤
      ∑ k ∈ Finset.range m, (γ ((m : ℤ) + 1 + k)) ^ 2 := by
    calc (m : ℝ) * (b * γ ((m : ℤ) + 1)) ^ 2
        = ∑ _k ∈ Finset.range m, (b * γ ((m : ℤ) + 1)) ^ 2 := by simp
      _ ≤ ∑ k ∈ Finset.range m, (γ ((m : ℤ) + 1 + k)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < m := Finset.mem_range.mp hk
          have hc : ((m : ℤ) + 1 + k) = ((m + 1 + k : ℕ) : ℤ) := by push_cast; ring
          rw [hc]
          refine pow_le_pow_left₀ (mul_nonneg hb.le (hnn _)) ?_ 2
          exact hb_step.trans (h_anti (by omega))
  have htsum_ge : ∑ k ∈ Finset.range m, (γ ((m : ℤ) + 1 + k)) ^ 2 ≤
      ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2 := by
    have hsum : Summable fun k : ℕ ↦ (γ ((m : ℤ) + 1 + k)) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        summable_periodic_tail_sq γ (m + 1)
    exact hsum.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb
  have hmul : (m : ℝ) * (b ^ 2 * (γ ((m : ℤ) + 1)) ^ 2) ≤
      ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2 := by
    have h1 := hrange.trans htsum_ge
    rwa [mul_pow] at h1
  calc (γ ((m : ℤ) + 1)) ^ 2
      = (1 / b ^ 2) * ((1 / (m : ℝ)) * ((m : ℝ) * (b ^ 2 * (γ ((m : ℤ) + 1)) ^ 2))) := by
        field_simp [hb2_pos.ne', hm_pos.ne']
    _ ≤ (1 / b ^ 2) * ((1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul (by positivity)) (by positivity)

private lemma half_index_tail_avg_le_of_doubling {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k))
    {b : ℝ} (hb : 0 < b) (h_reg : ∀ n : ℕ, b * γ n ≤ γ (2 * n : ℤ))
    {n : ℕ} (hn : 3 ≤ n) :
    (1 / (((n - 1) / 2 : ℕ) : ℝ)) *
        ∑' k : ℕ, (γ (((n - 1) / 2 : ℕ) + 1 + k : ℤ)) ^ 2 ≤
      (6 / b ^ 4) * ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by
  have hnn : ∀ z : ℤ, 0 ≤ γ z := nonneg_of_symm_antitone h_symm h_anti
  set m : ℕ := (n - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have htsum_m : Summable fun k : ℕ ↦ (γ ((m : ℤ) + 1 + k)) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      summable_periodic_tail_sq γ (m + 1)
  have htsum_n : Summable fun j : ℕ ↦ (γ (n + 1 + j : ℤ)) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      summable_periodic_tail_sq γ (n + 1)
  have htail_le : b ^ 4 * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2 ≤
      ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum_of_inj (fun k : ℕ ↦ 2 * k)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_) (htsum_m.mul_left (b ^ 4)) htsum_n
    have hc_m : ((m : ℤ) + 1 + k) = ((m + 1 + k : ℕ) : ℤ) := by push_cast; ring
    have hc_n : (n + 1 + ((2 * k : ℕ) : ℤ)) = ((n + 1 + 2 * k : ℕ) : ℤ) := by push_cast; ring
    have hc_2m : (2 * ((m + 1 + k : ℕ) : ℤ)) = ((2 * (m + 1 + k) : ℕ) : ℤ) := by push_cast; ring
    have hc_4m : (2 * ((2 * (m + 1 + k) : ℕ) : ℤ)) = ((4 * (m + 1 + k) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hc_m, hc_n]
    have hstep : b ^ 2 * γ ((m + 1 + k : ℕ) : ℤ) ≤ γ ((n + 1 + 2 * k : ℕ) : ℤ) := by
      calc b ^ 2 * γ ((m + 1 + k : ℕ) : ℤ)
          = b * (b * γ ((m + 1 + k : ℕ) : ℤ)) := by ring
        _ ≤ b * γ (2 * ((m + 1 + k : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left (h_reg (m + 1 + k)) hb.le
        _ = b * γ ((2 * (m + 1 + k) : ℕ) : ℤ) := by rw [hc_2m]
        _ ≤ γ (2 * ((2 * (m + 1 + k) : ℕ) : ℤ)) := h_reg (2 * (m + 1 + k))
        _ = γ ((4 * (m + 1 + k) : ℕ) : ℤ) := by rw [hc_4m]
        _ ≤ γ ((n + 1 + 2 * k : ℕ) : ℤ) := by
            have hm_le : n + 1 + 2 * k ≤ 4 * (m + 1 + k) := by dsimp only [m]; omega
            exact h_anti hm_le
    have hpow := pow_le_pow_left₀ (mul_nonneg (sq_nonneg b) (hnn _)) hstep 2
    rwa [mul_pow, ← pow_mul] at hpow
  have hn_le_6m : (n : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast (show n ≤ 6 * m by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hb4_pos : 0 < b ^ 4 := pow_pos hb 4
  have hinv_le : 1 / (m : ℝ) ≤ 6 / (n : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hn_pos]; linarith
  calc (1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2
      ≤ (6 / (n : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le (tsum_nonneg fun _ ↦ sq_nonneg _)
    _ = (6 / b ^ 4) * ((1 / (n : ℝ)) * (b ^ 4 * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2)) := by
        field_simp [hb4_pos.ne', hn_pos.ne']
    _ ≤ (6 / b ^ 4) * ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_le (by positivity))
          (by positivity)

/-- **Optimal asymptotic rates under dyadic weight regularity**: if `γ ∈ ℓ_2(ℤ)` is symmetric,
antitone on `ℕ`, and satisfies `b * γ n ≤ γ (2 * n)` (`b > 0`) for all `n : ℕ`, then
`e_n(H_γ, INT) ^ 2 ≍ (1 / n) ∑_{j > n} γ_j^2` and
`g_n(H_γ, L_2) ^ 2 ≍ (1 / n) ∑_{j > n} γ_j^2`. -/
theorem asympEq_sq_periodicIntError_and_samplingNumber_of_doubling
    {γ : lp (fun _ : ℤ ↦ ℝ) 2} (h_symm : ∀ k : ℤ, γ (-k) = γ k)
    (h_anti : Antitone (fun k : ℕ ↦ γ k))
    {b : ℝ} (hb : 0 < b) (h_reg : ∀ n : ℕ, b * γ n ≤ γ (2 * n : ℤ)) :
    asympEq (fun n ↦ (periodicIntError γ n) ^ 2)
      (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) ∧
    asympEq (fun n ↦ (periodicSamplingNumber γ n) ^ 2)
      (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by
  have hlow_int : asympLe
      (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2)
      (fun n ↦ (periodicIntError γ n) ^ 2) := by
    have hshift : asympLe
        (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2)
        (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + j : ℤ)) ^ 2) :=
      (asympLe_def _ _).mpr ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (tail_sum_shift_one_le h_symm h_anti n) (by positivity)⟩
    have hdoub : asympLe
        (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + j : ℤ)) ^ 2)
        (fun n ↦ (periodicIntError γ n) ^ 2) :=
      (asympGe_def _ _).mp <| asympGe_sq_periodicIntError_of_doubling h_anti
        (fun k _ ↦ (h_symm k).ge) hb (fun k _ ↦ h_reg k)
    exact hshift.trans hdoub
  have hint_le_samp : asympLe
      (fun n ↦ (periodicIntError γ n) ^ 2)
      (fun n ↦ (periodicSamplingNumber γ n) ^ 2) :=
    (asympLe_def _ _).mpr ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ by
      rw [one_mul]
      exact pow_le_pow_left₀ (periodicIntError_nonneg γ n)
        (periodicIntError_le_periodicSamplingNumber γ n) 2⟩
  have hupp_samp : asympLe
      (fun n ↦ (periodicSamplingNumber γ n) ^ 2)
      (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by
    have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb
    have hb4_pos : 0 < b ^ 4 := pow_pos hb 4
    let C : ℝ := 4 * max ((1 / b ^ 2) * (6 / b ^ 4)) (6 / b ^ 4)
    have hC_pos : 0 < C := by positivity
    rw [asympLe_def]
    refine ⟨C, hC_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    set m : ℕ := (n - 1) / 2
    have hm1 : 1 ≤ m := by omega
    have hhalf := half_index_tail_avg_le_of_doubling h_symm h_anti hb h_reg hn
    have hhead : (γ ((m : ℤ) + 1)) ^ 2 ≤
        ((1 / b ^ 2) * (6 / b ^ 4)) *
          ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by
      calc (γ ((m : ℤ) + 1)) ^ 2
          ≤ (1 / b ^ 2) * ((1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2) :=
            head_sq_le_doubling_tail_avg h_symm h_anti hb h_reg hm1
        _ ≤ (1 / b ^ 2) * ((6 / b ^ 4) * ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ = ((1 / b ^ 2) * (6 / b ^ 4)) *
              ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by ring
    have hmax : max ((γ ((m : ℤ) + 1)) ^ 2)
          ((1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2) ≤
        max ((1 / b ^ 2) * (6 / b ^ 4)) (6 / b ^ 4) *
          ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by
      refine max_le ?_ ?_
      · exact hhead.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact hhalf.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc (periodicSamplingNumber γ n) ^ 2
        ≤ 4 * max ((γ ((m : ℤ) + 1)) ^ 2)
            ((1 / (m : ℝ)) * ∑' k : ℕ, (γ ((m : ℤ) + 1 + k)) ^ 2) :=
          sq_periodicSamplingNumber_le_of_symm_antitone h_symm h_anti hn
      _ ≤ C * ((1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + 1 + j : ℤ)) ^ 2) := by
          dsimp only [C]; linarith
  exact ⟨(asympEq_def _ _).mpr ⟨hint_le_samp.trans hupp_samp, hlow_int⟩,
    (asympEq_def _ _).mpr ⟨hupp_samp, hlow_int.trans hint_le_samp⟩⟩

/-- **Logarithmic gap in borderline periodic Sobolev spaces**: if `γ ∈ ℓ_2(ℤ)` is symmetric,
antitone on `ℕ`, and satisfies `γ_k = k^{-1/2} (log k)^{-β}` for all `k ≥ k₀` (`k₀ ≥ 2`,
`β > 1 / 2`), then:
* `a_n(H_γ, L_2) ≍ n^{-1/2} (log n)^{-β}`,
* `e_n(H_γ, INT) ≍ n^{-1/2} (log n)^{-β + 1/2}`, and
* `g_n(H_γ, L_2) ≍ n^{-1/2} (log n)^{-β + 1/2}`. -/
theorem asympEq_periodicSobolev_of_log_tail {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ k : ℤ, γ (-k) = γ k) (h_anti : Antitone (fun k : ℕ ↦ γ k))
    {β : ℝ} (hβ : 1 / 2 < β) {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hγ_eq : ∀ k : ℕ, k₀ ≤ k → γ k = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log k) ^ (-β)) :
    asympEq (periodicApproxNumber γ)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) ∧
    asympEq (periodicIntError γ)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1 / 2)) ∧
    asympEq (periodicSamplingNumber γ)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1 / 2)) := by
  obtain ⟨b, hb, h_reg⟩ := exists_doubling_of_log_tail h_anti hβ hk₀ hγ_eq
  obtain ⟨hint_sq, hsamp_sq⟩ :=
    asympEq_sq_periodicIntError_and_samplingNumber_of_doubling h_symm h_anti hb h_reg
  have htail := asympEq_tail_sum_of_log_tail hβ hk₀ hγ_eq
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1 / 2)
  have hr_nn : ∀ᶠ n in Filter.atTop, 0 ≤ r n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    exact mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hlog_nn _)
  have hr_sq_eq : asympEq (fun n ↦ (r n) ^ 2)
      (fun n ↦ (n : ℝ) ^ (-1 : ℝ) * (Real.log n) ^ (-2 * β + 1)) := by
    rw [asympEq_def, asympLe_def, asympLe_def]
    refine ⟨⟨1, zero_lt_one, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
      dsimp only [r]
      rw [one_mul, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (-β + 1 / 2)) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_nn,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring,
        show (-β + 1 / 2) * (2 : ℕ) = -2 * β + 1 by push_cast; ring]
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
      dsimp only [r]
      rw [one_mul, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_natCast ((Real.log (n : ℝ)) ^ (-β + 1 / 2)) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_nn,
        show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring,
        show (-β + 1 / 2) * (2 : ℕ) = -2 * β + 1 by push_cast; ring]
  refine ⟨asympEq_periodicApproxNumber_of_log_tail h_symm h_anti hβ hk₀ hγ_eq, ?_, ?_⟩
  · exact (asympEq_sq_iff
      (Eventually.of_forall fun n ↦ periodicIntError_nonneg γ n) hr_nn).mp
      ((hint_sq.trans htail).trans hr_sq_eq.symm)
  · exact (asympEq_sq_iff
      (Eventually.of_forall fun n ↦ periodicSamplingNumber_nonneg γ n) hr_nn).mp
      ((hsamp_sq.trans htail).trans hr_sq_eq.symm)

/-- **Existence of square-summable periodic Sobolev spaces with a logarithmic sampling gap**: for
every `β > 1 / 2`, there exists `γ ∈ ℓ_2(ℤ)` such that
`a_n(H_γ, L_2) ≍ n^{-1/2} (log n)^{-β}` while
`e_n(H_γ, INT) ≍ g_n(H_γ, L_2) ≍ n^{-1/2} (log n)^{-β + 1/2}`. -/
theorem exists_periodicSobolev_logarithmic_gap {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ γ : lp (fun _ : ℤ ↦ ℝ) 2,
      asympEq (periodicApproxNumber γ)
        (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) ∧
      asympEq (periodicIntError γ)
        (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1 / 2)) ∧
      asympEq (periodicSamplingNumber γ)
        (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1 / 2)) :=
  ⟨logSobolevSeq β hβ,
    asympEq_periodicSobolev_of_log_tail (logSobolevSeq_neg β hβ) (antitone_logSobolevSeq β hβ)
      hβ le_rfl fun _ hk ↦ logSobolevSeq_of_two_le β hβ hk⟩

end Papers.arxiv_2108_11853
