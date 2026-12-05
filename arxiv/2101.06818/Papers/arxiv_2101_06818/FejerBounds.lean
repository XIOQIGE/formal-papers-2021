module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvind K. Saibaba,
   "Approximating monomials using Chebyshev polynomials", arXiv:2101.06818 (v1),
   https://arxiv.org/abs/2101.06818. Original paper copyright (c) 2021 Arvind K. Saibaba,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.Summability.Kernels
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic

/-!
# Log-Concavity and Fejér Cosine Test-Functional Bounds

This module collects the standalone combinatorial log-concavity bounds and Fejér-kernel cosine
test-functional identities used in the Newman--Rivlin lower bound for uniform polynomial
approximation of monomials in Arvind K. Saibaba, *"Approximating monomials using Chebyshev
polynomials"* (`arXiv:2101.06818v1`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_06818.nat_choose_sq_ge`: log-concavity of binomial coefficients.
* `Papers.arxiv_2101_06818.nat_choose_antitone`: antitonicity of binomial coefficients above
  the central index `n / 2`.
* `Papers.arxiv_2101_06818.sum_range_log_concave_le`: sharp `e`-factor upper bound for a finite
  sum of a positive log-concave sequence in terms of `max_m (m + 1) a_m`.
* `Papers.arxiv_2101_06818.fejerCosTest`, `Papers.arxiv_2101_06818.fejerCosTest_def`,
  `Papers.arxiv_2101_06818.continuous_fejerCosTest`: the cosine-modulated Fejér kernel test
  function on `AddCircle (1 : ℝ)` and its continuity.
* `Papers.arxiv_2101_06818.integral_norm_fejerCosTest_le`: `L^1`-norm bound `≤ 1` for
  `fejerCosTest`.
* `Papers.arxiv_2101_06818.integral_T_mul_fejerCosTest`: exact pairing of Chebyshev polynomials
  `T_j (cos (2π u))` against `fejerCosTest A M`.
* `Papers.arxiv_2101_06818.max_sub_eq_zero_of_le`,
  `Papers.arxiv_2101_06818.integral_poly_mul_fejerCosTest_eq_zero`: annihilation of polynomials
  of degree at most `k` by `fejerCosTest A M` whenever `k + M ≤ A`.
-/

public section

namespace Papers.arxiv_2101_06818

open Filter MeasureTheory Polynomial Set
open scoped Polynomial Real

/-! ### Log-Concavity and Binomial Coefficient Inequalities -/

/-- Binomial coefficients are log-concave: `C(n, j - 1) * C(n, j + 1) ≤ C(n, j)^2` for `1 ≤ j`. -/
theorem nat_choose_sq_ge {n j : ℕ} (hj : 1 ≤ j) :
    n.choose (j - 1) * n.choose (j + 1) ≤ (n.choose j) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel]
  by_cases hmn : m + 2 ≤ n
  · have h1 : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have h2 : (m + 2) * n.choose (m + 2) = (n - (m + 1)) * n.choose (m + 1) := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have hpos : 0 < (m + 2) * (n - m) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (m + 2) * (n - m) * (n.choose m * n.choose (m + 2))
          = ((n - m) * n.choose m) * ((m + 2) * n.choose (m + 2)) := by ring
      _ = ((m + 1) * n.choose (m + 1)) * ((n - (m + 1)) * n.choose (m + 1)) := by rw [h1, h2]
      _ = ((m + 1) * (n - (m + 1))) * (n.choose (m + 1)) ^ 2 := by ring
      _ ≤ ((m + 2) * (n - m)) * (n.choose (m + 1)) ^ 2 := by
        gcongr <;> omega
  · have hch0 : n.choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch0, Nat.mul_zero]
    exact Nat.zero_le _

/-- Binomial coefficients `n.choose j` are antitone for `j ≥ n / 2`. -/
theorem nat_choose_antitone {n j₁ j₂ : ℕ} (h1 : n / 2 ≤ j₁) (h12 : j₁ ≤ j₂) :
    n.choose j₂ ≤ n.choose j₁ := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    by_cases hmn : m + 1 ≤ n
    · have hrec : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
        rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
      have hdiv : n / 2 ≤ m := h1.trans hm
      have hm_ge : n - m ≤ m + 1 := by omega
      exact Nat.le_of_mul_le_mul_left
        (hrec.symm ▸ Nat.mul_le_mul_right _ hm_ge) (Nat.succ_pos m)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

/-- For a positive log-concave sequence supported on `Finset.range N`, the total sum is bounded by
`exp 1 * ((M + 1) * a M)` at a maximizer `M < N` of `m ↦ (m + 1) * a m`. -/
theorem sum_range_log_concave_le {N : ℕ} (hN : 0 < N) (a : ℕ → ℝ)
    (ha_pos : ∀ r < N, 0 < a r) (ha_zero : ∀ r ≥ N, a r = 0)
    (ha_lc : ∀ m, 1 ≤ m → a (m - 1) * a (m + 1) ≤ (a m) ^ 2) :
    ∃ M < N, ∑ r ∈ Finset.range N, a r ≤ Real.exp 1 * (((M : ℝ) + 1) * a M) := by
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image (Finset.range N) (fun m ↦ ((m : ℝ) + 1) * a m) hne
  have hMN : M < N := Finset.mem_range.mp hM_mem
  refine ⟨M, hMN, ?_⟩
  have haM_pos : 0 < a M := ha_pos M hMN
  have ha_all_nonneg : ∀ r, 0 ≤ a r := fun r ↦ by
    by_cases hr : r < N
    · exact (ha_pos r hr).le
    · rw [ha_zero r (not_lt.mp hr)]
  have hM_all : ∀ r : ℕ, ((r : ℝ) + 1) * a r ≤ ((M : ℝ) + 1) * a M := fun r ↦ by
    by_cases hr : r < N
    · exact hM_max r (Finset.mem_range.mpr hr)
    · rw [ha_zero r (not_lt.mp hr), mul_zero]
      positivity
  let q : ℝ := max (a (M + 1) / a M) ((M : ℝ) / ((M : ℝ) + 1))
  have hq_ge_ratio : (M : ℝ) / ((M : ℝ) + 1) ≤ q := le_max_right _ _
  have hq_nonneg : 0 ≤ q := le_trans (by positivity) hq_ge_ratio
  have hq_succ : a (M + 1) ≤ q * a M :=
    (div_le_iff₀ haM_pos).mp (le_max_left _ _)
  have hq_le_ratio : q ≤ ((M : ℝ) + 1) / ((M : ℝ) + 2) := by
    refine max_le ?_ ?_
    · rw [div_le_div_iff₀ haM_pos (by positivity)]
      have h1 := hM_all (M + 1)
      push_cast at h1
      linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hq_lt_one : q < 1 := by
    refine hq_le_ratio.trans_lt ?_
    rw [div_lt_one (by positivity)]
    linarith
  have hstep_up : ∀ j, M ≤ j → a (j + 1) ≤ q * a j := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => simpa using hq_succ
    | succ d ih =>
      by_cases hdN : M + (d + 1) + 1 < N
      · have hd_lt : M + d < N := by omega
        have ha_d : 0 < a (M + d) := ha_pos _ hd_lt
        have hlc := ha_lc (M + d + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        have hih := ih (by omega)
        have hmul : a (M + d) * a (M + d + 2) ≤ a (M + d) * (q * a (M + d + 1)) := by
          calc a (M + d) * a (M + d + 2) ≤ (a (M + d + 1)) ^ 2 := hlc
            _ = a (M + d + 1) * a (M + d + 1) := sq _
            _ ≤ (q * a (M + d)) * a (M + d + 1) :=
              mul_le_mul_of_nonneg_right hih (ha_all_nonneg _)
            _ = a (M + d) * (q * a (M + d + 1)) := by ring
        simpa only [add_assoc] using le_of_mul_le_mul_left hmul ha_d
      · rw [ha_zero (M + (d + 1) + 1) (not_lt.mp hdN)]
        exact mul_nonneg hq_nonneg (ha_all_nonneg _)
  have hq_pred : 1 ≤ M → q * a (M - 1) ≤ a M := fun hM1 ↦ by
    have ha_pred_pos : 0 < a (M - 1) := ha_pos (M - 1) (by omega)
    rw [← le_div_iff₀ ha_pred_pos]
    refine max_le ?_ ?_
    · rw [div_le_div_iff₀ haM_pos ha_pred_pos]
      have hlc := ha_lc M hM1
      calc a (M + 1) * a (M - 1) = a (M - 1) * a (M + 1) := mul_comm _ _
        _ ≤ a M ^ 2 := hlc
        _ = a M * a M := sq _
    · rw [div_le_div_iff₀ (by positivity) ha_pred_pos]
      have h1 := hM_all (M - 1)
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        rw [Nat.cast_sub hM1]; ring
      rw [hcast] at h1
      nlinarith
  have hstep_down : ∀ d, d < M → q * a (M - 1 - d) ≤ a (M - d) := by
    intro d hd
    induction d with
    | zero => simpa using hq_pred (by omega)
    | succ d ih =>
      have hd' : d < M := by omega
      have hih := ih hd'
      have h2 : M - 1 - d + 1 = M - d := by omega
      have hlc := ha_lc (M - 1 - d) (by omega)
      have hsub : M - 1 - d - 1 = M - 1 - (d + 1) := by omega
      rw [hsub, h2] at hlc
      have ha_top : 0 < a (M - d) := ha_pos (M - d) (by omega)
      have hmul : a (M - d) * (q * a (M - 1 - (d + 1))) ≤ a (M - d) * a (M - 1 - d) := by
        calc a (M - d) * (q * a (M - 1 - (d + 1)))
            = q * (a (M - 1 - (d + 1)) * a (M - d)) := by ring
          _ ≤ q * (a (M - 1 - d)) ^ 2 := mul_le_mul_of_nonneg_left hlc hq_nonneg
          _ = (q * a (M - 1 - d)) * a (M - 1 - d) := by ring
          _ ≤ a (M - d) * a (M - 1 - d) := mul_le_mul_of_nonneg_right hih (ha_all_nonneg _)
      have hres := le_of_mul_le_mul_left hmul ha_top
      rwa [show M - (d + 1) = M - 1 - d by omega]
  have hmain : ∀ r, q ^ M * a r ≤ a M * q ^ r := by
    intro r
    rcases le_or_gt M r with hMr | hrM
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMr
      have hd : a (M + d) ≤ a M * q ^ d := by
        induction d with
        | zero => simp
        | succ d ih =>
          calc a (M + (d + 1)) = a (M + d + 1) := by ring_nf
            _ ≤ q * a (M + d) := hstep_up (M + d) (by omega)
            _ ≤ q * (a M * q ^ d) := mul_le_mul_of_nonneg_left (ih (by omega)) hq_nonneg
            _ = a M * q ^ (d + 1) := by ring
      calc q ^ M * a (M + d) ≤ q ^ M * (a M * q ^ d) :=
            mul_le_mul_of_nonneg_left hd (pow_nonneg hq_nonneg M)
        _ = a M * q ^ (M + d) := by ring
    · have hdown : ∀ k, k ≤ M → q ^ k * a (M - k) ≤ a M := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep := hstep_down k (by omega)
          have hsub2 : M - (k + 1) = M - 1 - k := by omega
          rw [hsub2]
          calc q ^ (k + 1) * a (M - 1 - k)
              = q ^ k * (q * a (M - 1 - k)) := by ring
            _ ≤ q ^ k * a (M - k) :=
              mul_le_mul_of_nonneg_left hstep (pow_nonneg hq_nonneg k)
            _ ≤ a M := ih (by omega)
      have h1 := hdown (M - r) (Nat.sub_le M r)
      rw [Nat.sub_sub_self hrM.le] at h1
      calc q ^ M * a r = q ^ r * (q ^ (M - r) * a r) := by
            rw [← mul_assoc, ← pow_add, add_comm r (M - r), Nat.sub_add_cancel hrM.le]
        _ ≤ q ^ r * a M := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq_nonneg r)
        _ = a M * q ^ r := mul_comm _ _
  have hsum_le : q ^ M * (∑ r ∈ Finset.range N, a r) ≤ a M * (1 - q)⁻¹ := by
    calc q ^ M * (∑ r ∈ Finset.range N, a r)
        = ∑ r ∈ Finset.range N, q ^ M * a r := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.range N, a M * q ^ r := Finset.sum_le_sum fun r _ ↦ hmain r
      _ = a M * ∑ r ∈ Finset.range N, q ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ a M * (1 - q)⁻¹ := by
        gcongr
        have hgeom : ∑ r ∈ Finset.range N, q ^ r = (1 - q ^ N) / (1 - q) := by
          rw [geom_sum_eq hq_lt_one.ne]
          have hne_q : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne
          have hne_1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
          field_simp [hne_q, hne_1q]
          ring
        rw [hgeom, div_eq_mul_inv]
        refine mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hq_lt_one).le) ?_
        linarith [pow_nonneg hq_nonneg N]
  have hpoly_le : q ^ M * (1 - q) * (∑ r ∈ Finset.range N, a r) ≤ a M := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
    have hmul := mul_le_mul_of_nonneg_right hsum_le h1q.le
    calc q ^ M * (1 - q) * (∑ r ∈ Finset.range N, a r)
        = q ^ M * (∑ r ∈ Finset.range N, a r) * (1 - q) := by ring
      _ ≤ a M * (1 - q)⁻¹ * (1 - q) := hmul
      _ = a M := by rw [mul_assoc, inv_mul_cancel₀ h1q.ne', mul_one]
  have hf_mono :
      (((M : ℝ) + 1) / ((M : ℝ) + 2)) ^ M * (1 - ((M : ℝ) + 1) / ((M : ℝ) + 2)) ≤
        q ^ M * (1 - q) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp only [Nat.cast_zero, zero_add, pow_zero, one_mul]
      linarith
    · let f : ℝ → ℝ := fun t ↦ t ^ M * (1 - t)
      have hf_anti : AntitoneOn f (Icc ((M : ℝ) / ((M : ℝ) + 1)) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop)
          fun t ht ↦ ?_
        have ht_mem := interior_subset ht
        have hD : HasDerivAt f ((M : ℝ) * t ^ (M - 1) * (1 - t) - t ^ M) t := by
          have h1 : HasDerivAt (fun x : ℝ ↦ x ^ M) ((M : ℝ) * t ^ (M - 1)) t := by
            simpa using hasDerivAt_pow M t
          have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
            (hasDerivAt_id t).const_sub (1 : ℝ)
          convert h1.mul h2 using 1
          ring
        rw [hD.deriv]
        have ht0 : 0 ≤ t := le_trans (by positivity) ht_mem.1
        have hMp : ((M : ℝ) - ((M : ℝ) + 1) * t) ≤ 0 := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp ht_mem.1
          linarith
        have hid : (M : ℝ) * t ^ (M - 1) * (1 - t) - t ^ M =
            t ^ (M - 1) * ((M : ℝ) - ((M : ℝ) + 1) * t) := by
          have hpow : t ^ M = t ^ (M - 1) * t := by
            conv_lhs => rw [← Nat.sub_add_cancel hM_pos, pow_succ]
          rw [hpow]; ring
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0 _) hMp
      have hq_mem : q ∈ Icc ((M : ℝ) / ((M : ℝ) + 1)) 1 := ⟨hq_ge_ratio, hq_lt_one.le⟩
      have htop_mem : ((M : ℝ) + 1) / ((M : ℝ) + 2) ∈ Icc ((M : ℝ) / ((M : ℝ) + 1)) 1 := by
        refine ⟨?_, ?_⟩
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · rw [div_le_one (by positivity)]
          linarith
      exact hf_anti hq_mem htop_mem hq_le_ratio
  have hexp_inv :
      (Real.exp 1)⁻¹ ≤
        ((M : ℝ) + 1) * ((((M : ℝ) + 1) / ((M : ℝ) + 2)) ^ M *
          (1 - ((M : ℝ) + 1) / ((M : ℝ) + 2))) := by
    have hid :
        ((M : ℝ) + 1) * ((((M : ℝ) + 1) / ((M : ℝ) + 2)) ^ M *
          (1 - ((M : ℝ) + 1) / ((M : ℝ) + 2))) =
        ((1 + 1 / ((M : ℝ) + 1)) ^ (M + 1))⁻¹ := by
      have h1 : 1 - ((M : ℝ) + 1) / ((M : ℝ) + 2) = 1 / ((M : ℝ) + 2) := by
        field_simp; ring
      have h2 : 1 + 1 / ((M : ℝ) + 1) = ((M : ℝ) + 2) / ((M : ℝ) + 1) := by
        field_simp; ring
      rw [h1, h2, ← inv_pow, inv_div, div_pow, div_pow, pow_succ ((M : ℝ) + 1),
        pow_succ ((M : ℝ) + 2)]
      field_simp
    rw [hid]
    refine inv_anti₀ (by positivity) ?_
    have hadd : 1 + 1 / ((M : ℝ) + 1) ≤ Real.exp (1 / ((M : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (1 / ((M : ℝ) + 1))]
    calc (1 + 1 / ((M : ℝ) + 1)) ^ (M + 1)
        ≤ (Real.exp (1 / ((M : ℝ) + 1))) ^ (M + 1) := pow_le_pow_left₀ (by positivity) hadd _
      _ = Real.exp (((M + 1 : ℕ) : ℝ) * (1 / ((M : ℝ) + 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
        congr 1; push_cast; field_simp
  have hcomb :
      (Real.exp 1)⁻¹ * (∑ r ∈ Finset.range N, a r) ≤ ((M : ℝ) + 1) * a M := by
    calc (Real.exp 1)⁻¹ * (∑ r ∈ Finset.range N, a r)
        ≤ (((M : ℝ) + 1) * (q ^ M * (1 - q))) * (∑ r ∈ Finset.range N, a r) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun r _ ↦ ha_all_nonneg r)
          exact hexp_inv.trans (mul_le_mul_of_nonneg_left hf_mono (by positivity))
      _ = ((M : ℝ) + 1) * (q ^ M * (1 - q) * (∑ r ∈ Finset.range N, a r)) := by ring
      _ ≤ ((M : ℝ) + 1) * a M := mul_le_mul_of_nonneg_left hpoly_le (by positivity)
  rw [← inv_mul_le_iff₀ (Real.exp_pos 1)]
  exact hcomb

/-! ### Fejér Cosine Test Functional on `AddCircle 1` -/

/-- The cosine-modulated Fejér kernel test function
`u ↦ cos (2π A u) * K_M(u)` on `AddCircle (1 : ℝ)`. -/
noncomputable def fejerCosTest (A M : ℕ) (u : AddCircle (1 : ℝ)) : ℂ :=
  ((fourier (A : ℤ) u + fourier (-(A : ℤ)) u) / 2) *
    AddCircle.circleFejerKernel M u

/-- Definitional formula for `fejerCosTest`. -/
theorem fejerCosTest_def (A M : ℕ) :
    fejerCosTest A M = fun u ↦
      ((fourier (A : ℤ) u + fourier (-(A : ℤ)) u) / 2) *
        AddCircle.circleFejerKernel M u := by
  ext u
  rfl

/-- The test function `fejerCosTest A M` is continuous on `AddCircle (1 : ℝ)`. -/
theorem continuous_fejerCosTest (A M : ℕ) : Continuous (fejerCosTest A M) := by
  rw [fejerCosTest_def]
  exact (((fourier (A : ℤ)).continuous.add
      (fourier (-(A : ℤ))).continuous).div_const 2).mul
    (AddCircle.continuous_circleFejerKernel M)

private lemma fourierCoeff_circleFejerKernel_real {M : ℕ} (hM : 0 < M) (k : ℤ) :
    fourierCoeff (AddCircle.circleFejerKernel (T := (1 : ℝ)) M) k =
      ((max 0 (1 - |(k : ℝ)| / M) : ℝ) : ℂ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfun : AddCircle.circleFejerKernel (T := (1 : ℝ)) M =
      ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        fun x : AddCircle (1 : ℝ) ↦
          ((1 - |(m : ℝ)| / M : ℝ) : ℂ) * fourier m x := by
    ext x
    rw [AddCircle.circleFejerKernel_def]
    simp
  have hint : ∀ m ∈ Finset.Ioo (-(M : ℤ)) M,
      Integrable (fun x : AddCircle (1 : ℝ) ↦
        ((1 - |(m : ℝ)| / M : ℝ) : ℂ) * fourier m x) AddCircle.haarAddCircle :=
    fun m _ ↦
      (continuous_const.mul (fourier m).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [hfun, congr_fun (fourierCoeff.sum (Finset.Ioo (-(M : ℤ)) M) _ hint) k,
    Finset.sum_apply]
  simp_rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hk : k ∈ Finset.Ioo (-(M : ℤ)) M
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.mem_Ioo] at hk
    have hlt : |(k : ℝ)| ≤ M := abs_le.mpr ⟨by exact_mod_cast hk.1.le, by exact_mod_cast hk.2.le⟩
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hM_pos).mpr hlt))]
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)]]
    rw [Finset.mem_Ioo] at hk
    have hge : (M : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.mpr (by omega)
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hM_pos).mpr hge)), Complex.ofReal_zero]

private lemma circleFejerKernel_re_nonneg_real (M : ℕ) (u : AddCircle (1 : ℝ)) :
    0 ≤ (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  by_cases hsin : Real.sin (Real.pi * t / 1) = 0
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
    have ht : t = m • (1 : ℝ) := by
      rw [zsmul_eq_mul, mul_one]
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hzero : (t : AddCircle (1 : ℝ)) = 0 := by
      rw [ht, AddCircle.coe_eq_zero_iff]
      exact ⟨m, rfl⟩
    change 0 ≤ (AddCircle.circleFejerKernel M (t : AddCircle (1 : ℝ))).re
    rw [hzero, AddCircle.circleFejerKernel_zero_right]
    exact Nat.cast_nonneg M
  · change 0 ≤ (AddCircle.circleFejerKernel M (t : AddCircle (1 : ℝ))).re
    rw [AddCircle.circleFejerKernel_coe_of_sin_ne_zero hM hsin, Complex.ofReal_re]
    positivity

/-- The `L^1` norm of `fejerCosTest A M` with respect to Haar measure on `AddCircle (1 : ℝ)` is
at most `1` whenever `0 < M`. -/
theorem integral_norm_fejerCosTest_le (A : ℕ) {M : ℕ} (hM : 0 < M) :
    ∫ u : AddCircle (1 : ℝ), ‖fejerCosTest A M u‖ ∂AddCircle.haarAddCircle ≤ 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hK_cont : Continuous (AddCircle.circleFejerKernel (T := (1 : ℝ)) M) :=
    AddCircle.continuous_circleFejerKernel M
  have hK_int : Integrable (AddCircle.circleFejerKernel (T := (1 : ℝ)) M)
      AddCircle.haarAddCircle :=
    hK_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have htest_int : Integrable (fun u : AddCircle (1 : ℝ) ↦ ‖fejerCosTest A M u‖)
      AddCircle.haarAddCircle :=
    (continuous_fejerCosTest A M).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre_int : Integrable
      (fun u : AddCircle (1 : ℝ) ↦ (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re)
      AddCircle.haarAddCircle :=
    (Complex.continuous_re.comp hK_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle : ∀ u : AddCircle (1 : ℝ),
      ‖fejerCosTest A M u‖ ≤ (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re := by
    intro u
    rw [fejerCosTest, norm_mul]
    have hcos_le : ‖(fourier (A : ℤ) u + fourier (-(A : ℤ)) u) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖fourier (A : ℤ) u‖ = 1 := Circle.norm_coe _
      have h2 : ‖fourier (-(A : ℤ)) u‖ = 1 := Circle.norm_coe _
      have htri := norm_add_le (fourier (A : ℤ) u) (fourier (-(A : ℤ)) u)
      linarith
    have hK_norm : ‖AddCircle.circleFejerKernel (T := (1 : ℝ)) M u‖ =
        (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re := by
      have him : (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).im = 0 :=
        AddCircle.circleFejerKernel_im M u
      have hre : 0 ≤ (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re :=
        circleFejerKernel_re_nonneg_real M u
      have hz : ((AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re : ℂ) =
          AddCircle.circleFejerKernel (T := (1 : ℝ)) M u :=
        Complex.ext rfl him.symm
      conv_lhs => rw [← hz]
      rw [Complex.norm_real, Real.norm_of_nonneg hre]
    rw [hK_norm]
    exact mul_le_of_le_one_left (circleFejerKernel_re_nonneg_real M u) hcos_le
  have hmass : ∫ u : AddCircle (1 : ℝ), (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re
      ∂AddCircle.haarAddCircle = 1 := by
    have hcomm : ∫ u : AddCircle (1 : ℝ), (AddCircle.circleFejerKernel (T := (1 : ℝ)) M u).re
        ∂AddCircle.haarAddCircle =
        (∫ u : AddCircle (1 : ℝ), AddCircle.circleFejerKernel (T := (1 : ℝ)) M u
          ∂AddCircle.haarAddCircle).re := by
      simpa using Complex.reCLM.integral_comp_comm hK_int
    have hint1 : ∫ u : AddCircle (1 : ℝ), AddCircle.circleFejerKernel (T := (1 : ℝ)) M u
        ∂AddCircle.haarAddCircle = 1 := by
      simpa [fourierCoeff] using fourierCoeff_circleFejerKernel_real hM 0
    rw [hcomm, hint1, Complex.one_re]
  exact (MeasureTheory.integral_mono htest_int hre_int hle).trans_eq hmass

private lemma eval_T_re_fourier_one (j : ℕ) (u : AddCircle (1 : ℝ)) :
    (((Chebyshev.T ℝ j).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) =
      (fourier (j : ℤ) u + fourier (-(j : ℤ)) u) / 2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.T_one, eval_X, fourier_neg]
    rw [Complex.add_conj]
    push_cast; ring
  | more k ih1 ih2 =>
    have hT := congrArg (fun p : ℝ[X] ↦ p.eval ((fourier (1 : ℤ) u).re))
      (Chebyshev.T_add_two ℝ k)
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hT
    have hre1 : (2 * ((fourier (1 : ℤ) u).re : ℂ)) =
        fourier (1 : ℤ) u + fourier (-(1 : ℤ)) u := by
      rw [fourier_neg, Complex.add_conj]
      push_cast; rfl
    have hpow1 : fourier ((k + 2 : ℕ) : ℤ) u =
        fourier (1 : ℤ) u * fourier ((k + 1 : ℕ) : ℤ) u := by
      rw [show ((k + 2 : ℕ) : ℤ) = (1 : ℤ) + ((k + 1 : ℕ) : ℤ) by push_cast; ring, fourier_add]
    have hpow2 : fourier (-((k + 2 : ℕ) : ℤ)) u =
        fourier (-(1 : ℤ)) u * fourier (-((k + 1 : ℕ) : ℤ)) u := by
      rw [show (-((k + 2 : ℕ) : ℤ)) = -(1 : ℤ) + -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        fourier_add]
    have hpow3 : fourier (1 : ℤ) u * fourier (-((k + 1 : ℕ) : ℤ)) u =
        fourier (-(k : ℤ)) u := by
      rw [← fourier_add, show (1 : ℤ) + -((k + 1 : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring]
    have hpow4 : fourier (-(1 : ℤ)) u * fourier ((k + 1 : ℕ) : ℤ) u =
        fourier (k : ℤ) u := by
      rw [← fourier_add, show -(1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (k : ℤ) by push_cast; ring]
    have hT_c : (((Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval
        ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) =
        2 * ((fourier (1 : ℤ) u).re : ℂ) *
          (((Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval
            ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) -
          (((Chebyshev.T ℝ (k : ℤ)).eval
            ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) := by
      have hT_cast := congrArg ((↑) : ℝ → ℂ) hT
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at hT_cast
      exact hT_cast
    rw [hT_c, ih1, ih2, hre1, hpow1, hpow2]
    linear_combination (1 / 2 : ℂ) * hpow3 + (1 / 2 : ℂ) * hpow4

private lemma integral_fourier_mul_circleFejerKernel_real (m : ℤ) {M : ℕ} (hM : 0 < M) :
    ∫ u : AddCircle (1 : ℝ),
        fourier m u * AddCircle.circleFejerKernel (T := (1 : ℝ)) M u
      ∂AddCircle.haarAddCircle =
      ((max 0 (1 - |(m : ℝ)| / M) : ℝ) : ℂ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have heq :
      (∫ u : AddCircle (1 : ℝ),
          fourier m u * AddCircle.circleFejerKernel (T := (1 : ℝ)) M u
        ∂AddCircle.haarAddCircle) =
        fourierCoeff (AddCircle.circleFejerKernel (T := (1 : ℝ)) M) (-m) := by
    simp [fourierCoeff]
  rw [heq, fourierCoeff_circleFejerKernel_real hM (-m)]
  simp [Int.cast_neg, abs_neg]

/-- Exact evaluation of the Haar integral of `T_j (cos (2π u)) * fejerCosTest A M u` in terms of
triangular Fejér weights centered at `±A`. -/
theorem integral_T_mul_fejerCosTest (j A : ℕ) {M : ℕ} (hM : 0 < M) :
    ∫ u : AddCircle (1 : ℝ),
        (((Chebyshev.T ℝ j).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
          fejerCosTest A M u ∂AddCircle.haarAddCircle =
      (((max 0 (1 - |(j : ℝ) - A| / M) + max 0 (1 - |(j : ℝ) + A| / M)) / 2 : ℝ) : ℂ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hK_cont : Continuous (AddCircle.circleFejerKernel (T := (1 : ℝ)) M) :=
    AddCircle.continuous_circleFejerKernel M
  have hint_f : ∀ m : ℤ, Integrable
      (fun u : AddCircle (1 : ℝ) ↦
        fourier m u * AddCircle.circleFejerKernel (T := (1 : ℝ)) M u)
      AddCircle.haarAddCircle := fun m ↦
    ((fourier m).continuous.mul hK_cont).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hexp : ∀ u : AddCircle (1 : ℝ),
      (((Chebyshev.T ℝ j).eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
          fejerCosTest A M u =
        (1 / 4 : ℂ) *
          ((fourier ((j : ℤ) + A) u *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M u +
            fourier ((j : ℤ) - A) u *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M u) +
           (fourier (-(j : ℤ) + A) u *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M u +
            fourier (-(j : ℤ) - A) u *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M u)) := by
    intro u
    rw [eval_T_re_fourier_one, fejerCosTest]
    have h1 : fourier (j : ℤ) u * fourier (A : ℤ) u =
        fourier ((j : ℤ) + A) u := (fourier_add).symm
    have h2 : fourier (j : ℤ) u * fourier (-(A : ℤ)) u =
        fourier ((j : ℤ) - A) u := by
      rw [← fourier_add, sub_eq_add_neg]
    have h3 : fourier (-(j : ℤ)) u * fourier (A : ℤ) u =
        fourier (-(j : ℤ) + A) u := (fourier_add).symm
    have h4 : fourier (-(j : ℤ)) u * fourier (-(A : ℤ)) u =
        fourier (-(j : ℤ) - A) u := by
      rw [← fourier_add, sub_eq_add_neg]
    rw [← h1, ← h2, ← h3, ← h4]
    ring
  simp_rw [hexp, MeasureTheory.integral_const_mul]
  have hint_sum :
      ∫ a : AddCircle (1 : ℝ),
          ((fourier ((j : ℤ) + A) a *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M a +
            fourier ((j : ℤ) - A) a *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M a) +
           (fourier (-(j : ℤ) + A) a *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M a +
            fourier (-(j : ℤ) - A) a *
              AddCircle.circleFejerKernel (T := (1 : ℝ)) M a))
        ∂AddCircle.haarAddCircle =
        (∫ a : AddCircle (1 : ℝ), fourier ((j : ℤ) + A) a *
            AddCircle.circleFejerKernel (T := (1 : ℝ)) M a ∂AddCircle.haarAddCircle +
          ∫ a : AddCircle (1 : ℝ), fourier ((j : ℤ) - A) a *
            AddCircle.circleFejerKernel (T := (1 : ℝ)) M a ∂AddCircle.haarAddCircle) +
          (∫ a : AddCircle (1 : ℝ), fourier (-(j : ℤ) + A) a *
            AddCircle.circleFejerKernel (T := (1 : ℝ)) M a ∂AddCircle.haarAddCircle +
          ∫ a : AddCircle (1 : ℝ), fourier (-(j : ℤ) - A) a *
            AddCircle.circleFejerKernel (T := (1 : ℝ)) M a ∂AddCircle.haarAddCircle) := by
    have hadd1 := MeasureTheory.integral_add
      ((hint_f ((j : ℤ) + A)).add (hint_f ((j : ℤ) - A)))
      ((hint_f (-(j : ℤ) + A)).add (hint_f (-(j : ℤ) - A)))
    have hadd2 := MeasureTheory.integral_add (hint_f ((j : ℤ) + A)) (hint_f ((j : ℤ) - A))
    have hadd3 := MeasureTheory.integral_add (hint_f (-(j : ℤ) + A)) (hint_f (-(j : ℤ) - A))
    exact hadd1.trans (congrArg₂ (· + ·) hadd2 hadd3)
  rw [hint_sum,
    integral_fourier_mul_circleFejerKernel_real _ hM,
    integral_fourier_mul_circleFejerKernel_real _ hM,
    integral_fourier_mul_circleFejerKernel_real _ hM,
    integral_fourier_mul_circleFejerKernel_real _ hM]
  have ha1 : |(((j : ℤ) + A : ℤ) : ℝ)| = |(j : ℝ) + A| := by push_cast; rfl
  have ha2 : |(((j : ℤ) - A : ℤ) : ℝ)| = |(j : ℝ) - A| := by push_cast; rfl
  have ha3 : |((-(j : ℤ) + A : ℤ) : ℝ)| = |(j : ℝ) - A| := by
    push_cast; rw [← abs_neg]; congr 1; ring
  have ha4 : |((-(j : ℤ) - A : ℤ) : ℝ)| = |(j : ℝ) + A| := by
    push_cast; rw [← abs_neg]; congr 1; ring
  rw [ha1, ha2, ha3, ha4]
  push_cast; ring

/-- Both Fejér triangular weights vanish at `j ≤ k` whenever `k + M ≤ A` and `0 < M`. -/
theorem max_sub_eq_zero_of_le {j k A M : ℕ} (hM : 0 < M) (hjk : j ≤ k) (hAM : k + M ≤ A) :
    max (0 : ℝ) (1 - |(j : ℝ) - A| / M) = 0 ∧
      max (0 : ℝ) (1 - |(j : ℝ) + A| / M) = 0 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (M : ℝ) ≤ |(j : ℝ) - A| := by
    have hle : (j : ℝ) ≤ A := by exact_mod_cast hjk.trans (le_trans (Nat.le_add_right k M) hAM)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hnat : (k : ℝ) + M ≤ A := by exact_mod_cast hAM
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  have h2 : (M : ℝ) ≤ |(j : ℝ) + A| := by
    rw [abs_of_nonneg (by positivity)]
    have hnat : (k : ℝ) + M ≤ A := by exact_mod_cast hAM
    linarith
  exact ⟨max_eq_left (sub_nonpos.mpr ((one_le_div hM_pos).mpr h1)),
    max_eq_left (sub_nonpos.mpr ((one_le_div hM_pos).mpr h2))⟩

/-- Every real polynomial of degree at most `k` integrates to zero against `fejerCosTest A M` on
`AddCircle (1 : ℝ)` whenever `0 < M` and `k + M ≤ A`. -/
theorem integral_poly_mul_fejerCosTest_eq_zero {k A M : ℕ} (hM : 0 < M)
    (hAM : k + M ≤ A) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ k) :
    ∫ u : AddCircle (1 : ℝ),
        ((p.eval ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
          fejerCosTest A M u ∂AddCircle.haarAddCircle = 0 := by
  have hunit : ∀ i ≤ k, IsUnit ((Chebyshev.chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (Chebyshev.T ℝ i).leadingCoeff
    rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Sequence.span_degreeLE (Chebyshev.chebyshevTSequence ℝ) hunit,
    show Iic k = ↑(Finset.range (k + 1)) by ext i; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hp
  obtain ⟨c, rfl⟩ := hp
  have heval : ∀ u : AddCircle (1 : ℝ),
      (((∑ j ∈ Finset.range (k + 1),
          c j • Chebyshev.chebyshevTSequence ℝ j).eval
            ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
          fejerCosTest A M u =
        ∑ j ∈ Finset.range (k + 1),
          (c j : ℂ) *
            ((((Chebyshev.T ℝ j).eval
                ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
              fejerCosTest A M u) := by
    intro u
    rw [eval_finsetSum]
    simp_rw [eval_smul, smul_eq_mul]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_mul]
    change (c j : ℂ) * (((Chebyshev.T ℝ j).eval _ : ℝ) : ℂ) * _ = _
    ring
  simp_rw [heval]
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hint : ∀ j ∈ Finset.range (k + 1), Integrable
      (fun u : AddCircle (1 : ℝ) ↦
        (c j : ℂ) *
          ((((Chebyshev.T ℝ j).eval
              ((fourier (1 : ℤ) u).re) : ℝ) : ℂ) *
            fejerCosTest A M u))
      AddCircle.haarAddCircle := fun j _ ↦
    ((continuous_const.mul ((Complex.continuous_ofReal.comp
      ((Chebyshev.T ℝ j).continuous.comp
        (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous))).mul
      (continuous_fejerCosTest A M)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_T_mul_fejerCosTest j A hM]
  obtain ⟨hm1, hm2⟩ := max_sub_eq_zero_of_le hM (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hAM
  simp [hm1, hm2]

end Papers.arxiv_2101_06818
