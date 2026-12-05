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

public import Papers.arxiv_2108_11853.PeriodicSobolev

/-!
# Finite-Trace Integration and Sampling Lower Bounds in Periodic Sobolev Spaces

This module formalizes the finite-trace lower bounds on uniform numerical integration error
$e_n(H_\gamma, \mathrm{INT})$ and $L_2$-sampling numbers $g_n(H_\gamma, L_2)$ for the univariate
$1$-periodic Sobolev reproducing kernel Hilbert spaces $H_\gamma$
(`Papers.arxiv_2108_11853.PeriodicSobolev γ`) with $\gamma \in \ell_2(\mathbb{Z})$:

1. **Automatic non-negativity of antitone $\ell_2$ sequences**
   (`Papers.arxiv_2108_11853.nonneg_of_lp_antitone`,
   `Papers.arxiv_2108_11853.nonneg_int_of_antitone_le_neg`): any antitone sequence in
   $\ell_2(\mathbb{N}; \mathbb{R})$ is nonnegative, and any
   $\gamma \in \ell_2(\mathbb{Z}; \mathbb{R})$ that is antitone on $\mathbb{N}$ with
   $\gamma_{-k} \ge \gamma_k$ for $k \ge 1$ is nonnegative everywhere on $\mathbb{Z}$.
2. **Autocorrelation weights and Schur-product integration lower bound**
   (`Papers.arxiv_2108_11853.autocorrSeq`,
   `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_autocorr`,
   `Papers.arxiv_2108_11853.sq_periodicIntError_autocorrSeq_ge`): for nonnegative nonzero
   $\mu \in \ell_1(\mathbb{Z})$ and $\gamma_\ell^2 = \sum_{j \in \mathbb{Z}} \mu_j \mu_{j + \ell}$,
   Vybíral's Schur-product bound gives
   $e_n(H_\gamma, \mathrm{INT})^2 \ge \gamma_0^2 (1 - n \gamma_0^2 / \|\gamma\|_2^2)$.
3. **Tail sample budget and general monotone-weight lower bounds**
   (`Papers.arxiv_2108_11853.tailSampleBudget`,
   `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_tail`,
   `Papers.arxiv_2108_11853.sq_periodicIntError_tailSampleBudget_ge`,
   `Papers.arxiv_2108_11853.exists_counterexample_lemma_main_factor_two`): approximating general
   monotone weights by shifted tail autocorrelations yields the unrounded lower bound and the sharp
   sample-budget bound
   $e_{n(r)}(H_\gamma, \mathrm{INT})^2 \ge \frac{1}{4(n(r) + 1)} \sum_{j \ge r} \gamma_j^2$,
   accompanied by an infinite-dimensional counterexample refuting the constant
   $\frac{1}{2(n(r) + 1)}$.
4. **General $\ell_2$ singular-value lower bounds for sampling numbers**
   (`Papers.arxiv_2108_11853.frequently_sq_periodicSamplingNumber_interleaveSeq_ge`,
   `Papers.arxiv_2108_11853.exists_periodicSobolev_frequently_sq_samplingNumber_ge`): for every
   antitone $a \in \ell_2(\mathbb{N})$, interleaving produces $\gamma \in \ell_2(\mathbb{Z})$ with
   $a_n(H_\gamma, L_2) = a_n$ for all $n$ and
   $g_n(H_\gamma, L_2)^2 \ge \frac{1}{8n} \sum_{k \ge n} a_k(H_\gamma, L_2)^2$ for infinitely many
   $n \ge 1$.
5. **Eventual lower bounds under dyadic regularity**
   (`Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_of_doubling`,
   `Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_interleaveSeq`): under
   $\gamma_{2k} \ge b \gamma_k$ ($b > 0$),
   $e_n(H_\gamma, \mathrm{INT})^2 \succcurlyeq \frac{1}{n} \sum_{j \ge n} \gamma_j^2$ holds for all
   sufficiently large $n$.

## Main declarations

* `Papers.arxiv_2108_11853.nonneg_of_lp_antitone`,
  `Papers.arxiv_2108_11853.nonneg_int_of_antitone_le_neg`
* `Papers.arxiv_2108_11853.summable_autocorr_mul`, `Papers.arxiv_2108_11853.hasSum_autocorr_tsum`,
  `Papers.arxiv_2108_11853.autocorrSeq`, `Papers.arxiv_2108_11853.sq_autocorrSeq_apply`,
  `Papers.arxiv_2108_11853.norm_sq_autocorrSeq`, `Papers.arxiv_2108_11853.norm_sq_pos_of_autocorr`,
  `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_autocorr`,
  `Papers.arxiv_2108_11853.sq_periodicIntError_autocorrSeq_ge`
* `Papers.arxiv_2108_11853.summable_periodic_tail_sq`,
  `Papers.arxiv_2108_11853.summable_periodic_tail_pow_four`,
  `Papers.arxiv_2108_11853.tail_pow_four_pos_of_tail_sq_pos`,
  `Papers.arxiv_2108_11853.tailSampleBudget`,
  `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_tail`,
  `Papers.arxiv_2108_11853.sq_periodicIntError_tailSampleBudget_ge`,
  `Papers.arxiv_2108_11853.exists_counterexample_lemma_main_factor_two`
* `Papers.arxiv_2108_11853.frequently_sq_periodicSamplingNumber_interleaveSeq_ge`,
  `Papers.arxiv_2108_11853.exists_periodicSobolev_frequently_sq_samplingNumber_ge`
* `Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_of_doubling`,
  `Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_interleaveSeq`

## Source correspondence

* `main.tex` (arXiv:2108.11853v2):
  - Lines 289–305 and 503–567 (Theorem 1, `\label{lem:sigma_new}` and `\label{eq:musquare}`):
    `Papers.arxiv_2108_11853.autocorrSeq`,
    `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_autocorr`,
    `Papers.arxiv_2108_11853.sq_periodicIntError_autocorrSeq_ge`.
  - Lines 610–675 (Lemma 1, `\label{lem:main}` and `\label{eq:nr}`):
    `Papers.arxiv_2108_11853.tailSampleBudget`,
    `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_tail`,
    `Papers.arxiv_2108_11853.sq_periodicIntError_tailSampleBudget_ge`,
    `Papers.arxiv_2108_11853.exists_counterexample_lemma_main_factor_two`.
  - Lines 366–375 and 679–741 (Theorem 2, `\label{thm:upperboundisoptimal}`):
    `Papers.arxiv_2108_11853.frequently_sq_periodicSamplingNumber_interleaveSeq_ge`,
    `Papers.arxiv_2108_11853.exists_periodicSobolev_frequently_sq_samplingNumber_ge`.
  - Lines 749–767 (Theorem 3, `\label{thm:upperboundisoptimalplus}`):
    `Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_interleaveSeq`.
  - Lines 771–824 (Lemma 2, `\label{prop}`):
    `Papers.arxiv_2108_11853.asympGe_sq_periodicIntError_of_doubling`.

## Formalization notes

* In Lemma 1 (`\label{lem:main}`, `main.tex` lines 622 and 661 of arXiv:2108.11853v2), from
  $n(r) = \lfloor \|\tilde\gamma\|_2^2 / (2 \tilde\gamma_0^2) \rfloor < n(r) + 1$ one obtains
  $\tilde\gamma_0^2 > \|\tilde\gamma\|_2^2 / (2(n(r) + 1))$, so dividing $\tilde\gamma_0^2$ by $2$
  in line 661 yields $\tilde\gamma_0^2 / 2 > \|\tilde\gamma\|_2^2 / (4(n(r) + 1))$ with denominator
  $4(n(r) + 1)$ rather than $2(n(r) + 1)$.
  `Papers.arxiv_2108_11853.sq_periodicIntError_tailSampleBudget_ge` proves the repaired bound with
  constant $\frac{1}{4(n(r) + 1)}$, and
  `Papers.arxiv_2108_11853.exists_counterexample_lemma_main_factor_two` exhibits a strictly
  positive, even, antitone weight sequence $\gamma \in \ell_2(\mathbb{Z})$ on an
  infinite-dimensional space $H_\gamma$ for which $n(0) = 2$ and
  $e_2(H_\gamma, \mathrm{INT})^2 < \frac{1}{2(n(0) + 1)} \sum_{j \ge 0} \gamma_j^2$. Using the
  unrounded intermediate inequality `Papers.arxiv_2108_11853.sq_periodicIntError_ge_of_tail`
  (`main.tex` lines 650–674), Theorem 2 (`\label{thm:upperboundisoptimal}`) continues to hold with
  its stated constant $\frac{1}{8n}$, formalized in
  `Papers.arxiv_2108_11853.frequently_sq_periodicSamplingNumber_interleaveSeq_ge`.
-/

public section

namespace Papers.arxiv_2108_11853

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace _root_.RKHS
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix ENNReal NNReal Topology lp

/-! ### 1. Automatic non-negativity of antitone `ℓ²` sequences -/

/-- Every antitone sequence in `ℓ²(ℕ; ℝ)` is nonnegative at every index. -/
theorem nonneg_of_lp_antitone {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha_anti : Antitone a) (n : ℕ) :
    0 ≤ a n := by
  have hsum : Summable fun m : ℕ ↦ |a m| ^ 2 := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
    exact h.congr fun _ ↦ by simp [ENNReal.toReal_ofNat]
  have htend : Tendsto (fun m : ℕ ↦ |a m|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (show Tendsto (fun m : ℕ ↦ (a m) ^ 2) atTop (𝓝 0) by
        simpa only [sq_abs] using hsum.tendsto_atTop_zero).sqrt
  by_contra! hneg
  have hev : ∀ᶠ m : ℕ in atTop, -a n ≤ |a m| := by
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (neg_le_neg (ha_anti hm)).trans (neg_le_abs _)
  linarith [ge_of_tendsto htend hev]

/-- Any `γ ∈ ℓ²(ℤ; ℝ)` that is antitone on `ℕ` and satisfies `γ k ≤ γ (-k)` for all `k ≥ 1` is
nonnegative everywhere on `ℤ`. -/
theorem nonneg_int_of_antitone_le_neg {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ_anti : Antitone (fun k : ℕ ↦ γ k))
    (hγ_neg : ∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ))) (j : ℤ) :
    0 ≤ γ j := by
  let a : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun k ↦ γ (k : ℤ), (memℓp_gen_iff (by norm_num)).mpr <|
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
        (lp.memℓp γ)).comp_injective Nat.cast_injective⟩
  have hnat (k : ℕ) : 0 ≤ γ (k : ℤ) := nonneg_of_lp_antitone (a := a) hγ_anti k
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · exact hnat k
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hnat 0
    · exact (hnat k).trans (hγ_neg k hk)

/-! ### 2. Autocorrelation weights and Schur-product integration lower bound -/

private lemma summable_norm_lp_one (μ : lp (fun _ : ℤ ↦ ℝ) 1) :
    Summable fun k : ℤ ↦ ‖μ k‖ := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp μ)
  exact h.congr fun k ↦ by simp

private lemma summable_lp_one (μ : lp (fun _ : ℤ ↦ ℝ) 1) : Summable fun k : ℤ ↦ μ k :=
  .of_norm (summable_norm_lp_one μ)

private def autocorrShearEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.2 + p.1)
  invFun q := (q.2 - q.1, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- For any `μ ∈ ℓ¹(ℤ; ℝ)` and shift `ℓ : ℤ`, `j ↦ μ j * μ (j + ℓ)` is summable over `ℤ`. -/
theorem summable_autocorr_mul (μ : lp (fun _ : ℤ ↦ ℝ) 1) (ℓ : ℤ) :
    Summable fun j : ℤ ↦ μ j * μ (j + ℓ) := by
  have hμ := summable_norm_lp_one μ
  have hprod : Summable fun q : ℤ × ℤ ↦ μ q.1 * μ q.2 := summable_mul_of_summable_norm hμ hμ
  have hshear : Summable fun p : ℤ × ℤ ↦ μ p.2 * μ (p.2 + p.1) :=
    autocorrShearEquiv.summable_iff.mpr hprod
  exact hshear.prod_factor ℓ

/-- Summing the autocorrelation series `∑' j : ℤ, μ j * μ (j + ℓ)` over `ℓ : ℤ` yields
`(∑' k : ℤ, μ k) ^ 2`. -/
theorem hasSum_autocorr_tsum (μ : lp (fun _ : ℤ ↦ ℝ) 1) :
    HasSum (fun ℓ : ℤ ↦ ∑' j : ℤ, μ j * μ (j + ℓ)) ((∑' k : ℤ, μ k) ^ 2) := by
  have hμ_norm := summable_norm_lp_one μ
  have hμ := summable_lp_one μ
  have hprod_sum : Summable fun q : ℤ × ℤ ↦ μ q.1 * μ q.2 :=
    summable_mul_of_summable_norm hμ_norm hμ_norm
  have hprod : HasSum (fun q : ℤ × ℤ ↦ μ q.1 * μ q.2) ((∑' k : ℤ, μ k) ^ 2) := by
    rw [sq]
    exact hμ.hasSum.mul hμ.hasSum hprod_sum
  have hshear : HasSum (fun p : ℤ × ℤ ↦ μ p.2 * μ (p.2 + p.1)) ((∑' k : ℤ, μ k) ^ 2) :=
    autocorrShearEquiv.hasSum_iff.mpr hprod
  exact hshear.prod_fiberwise fun ℓ ↦ (summable_autocorr_mul μ ℓ).hasSum

/-- Autocorrelation `ℓ²(ℤ)` weight sequence `ℓ ↦ √(∑' j : ℤ, μ j * μ (j + ℓ))` associated with a
nonnegative sequence `μ ∈ ℓ¹(ℤ; ℝ)`. -/
noncomputable def autocorrSeq (μ : lp (fun _ : ℤ ↦ ℝ) 1) (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) :
    lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun ℓ ↦ Real.sqrt (∑' j : ℤ, μ j * μ (j + ℓ)),
    (memℓp_gen_iff (by norm_num)).mpr <|
      (hasSum_autocorr_tsum μ).summable.congr fun ℓ ↦ by
        have hnn : 0 ≤ ∑' j : ℤ, μ j * μ (j + ℓ) :=
          tsum_nonneg fun j ↦ mul_nonneg (hμ_nn j) (hμ_nn (j + ℓ))
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hnn]⟩

/-- Unfolding equation for `RKHS.autocorrSeq`. -/
theorem autocorrSeq_def (μ : lp (fun _ : ℤ ↦ ℝ) 1) (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) (ℓ : ℤ) :
    autocorrSeq μ hμ_nn ℓ = Real.sqrt (∑' j : ℤ, μ j * μ (j + ℓ)) := by rfl

@[simp, grind =]
theorem autocorrSeq_apply (μ : lp (fun _ : ℤ ↦ ℝ) 1) (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) (ℓ : ℤ) :
    autocorrSeq μ hμ_nn ℓ = Real.sqrt (∑' j : ℤ, μ j * μ (j + ℓ)) := by rfl

/-- Every entry of `autocorrSeq μ hμ_nn` is nonnegative. -/
theorem autocorrSeq_nonneg (μ : lp (fun _ : ℤ ↦ ℝ) 1) (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) (ℓ : ℤ) :
    0 ≤ autocorrSeq μ hμ_nn ℓ :=
  Real.sqrt_nonneg _

/-- Squared entries of `autocorrSeq μ hμ_nn` recover the autocorrelation sums
`∑' j : ℤ, μ j * μ (j + ℓ)`. -/
theorem sq_autocorrSeq_apply (μ : lp (fun _ : ℤ ↦ ℝ) 1) (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) (ℓ : ℤ) :
    (autocorrSeq μ hμ_nn ℓ) ^ 2 = ∑' j : ℤ, μ j * μ (j + ℓ) :=
  Real.sq_sqrt (tsum_nonneg fun j ↦ mul_nonneg (hμ_nn j) (hμ_nn (j + ℓ)))

/-- The squared `ℓ²`-norm of `autocorrSeq μ hμ_nn` equals `(∑' k : ℤ, μ k) ^ 2`. -/
theorem norm_sq_autocorrSeq (μ : lp (fun _ : ℤ ↦ ℝ) 1) (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) :
    ‖autocorrSeq μ hμ_nn‖ ^ 2 = (∑' k : ℤ, μ k) ^ 2 := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (autocorrSeq μ hμ_nn)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    sq_autocorrSeq_apply] at h1
  exact h1.unique (hasSum_autocorr_tsum μ)

private lemma norm_sq_eq_tsum_sq_of_autocorr {μ : lp (fun _ : ℤ ↦ ℝ) 1}
    {γ : lp (fun _ : ℤ ↦ ℝ) 2} (hγ : ∀ ℓ : ℤ, (γ ℓ) ^ 2 = ∑' j : ℤ, μ j * μ (j + ℓ)) :
    ‖γ‖ ^ 2 = (∑' k : ℤ, μ k) ^ 2 := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) γ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hγ] at h1
  exact h1.unique (hasSum_autocorr_tsum μ)

/-- For any nonnegative nonzero `μ ∈ ℓ¹(ℤ; ℝ)` and `γ ∈ ℓ²(ℤ; ℝ)` satisfying
`(γ ℓ) ^ 2 = ∑' j : ℤ, μ j * μ (j + ℓ)`, both `(γ 0) ^ 2` and `‖γ‖ ^ 2` are strictly positive. -/
theorem norm_sq_pos_of_autocorr {μ : lp (fun _ : ℤ ↦ ℝ) 1} (hμ_nn : ∀ j : ℤ, 0 ≤ μ j)
    (hμ_ne : μ ≠ 0) {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ : ∀ ℓ : ℤ, (γ ℓ) ^ 2 = ∑' j : ℤ, μ j * μ (j + ℓ)) :
    0 < (γ 0) ^ 2 ∧ 0 < ‖γ‖ ^ 2 := by
  have hex : ∃ j₀ : ℤ, μ j₀ ≠ 0 := by
    by_contra! hzero
    exact hμ_ne (lp.ext (funext hzero))
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_pos : 0 < μ j₀ := lt_of_le_of_ne (hμ_nn j₀) hj₀.symm
  have hγ0_pos : 0 < (γ 0) ^ 2 := by
    rw [hγ 0]
    refine (summable_autocorr_mul μ 0).tsum_pos (fun j ↦ mul_nonneg (hμ_nn j) (hμ_nn (j + 0))) j₀ ?_
    simpa only [add_zero] using mul_pos hj₀_pos hj₀_pos
  have hnorm_pos : 0 < ‖γ‖ ^ 2 := by
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) γ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h1
    exact lt_of_lt_of_le hγ0_pos (h1.summable.le_tsum 0 (fun j _ ↦ sq_nonneg (γ j)) |>.trans_eq
      h1.tsum_eq)
  exact ⟨hγ0_pos, hnorm_pos⟩

private lemma periodicExp_add_freq (a b : ℤ) (z : ℝ) :
    periodicExp (a + b) z = periodicExp a z * periodicExp b z := by
  rw [periodicExp_eq_exp, periodicExp_eq_exp, periodicExp_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

private def kernelShearEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2 + p.1, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Lower bound on squared uniform integration error in `PeriodicSobolev γ` when `(γ ℓ) ^ 2` is the
autocorrelation of a nonnegative nonzero sequence `μ ∈ ℓ¹(ℤ; ℝ)`:
`e_n(H_γ, INT) ^ 2 ≥ (γ 0) ^ 2 * (1 - n * (γ 0) ^ 2 / ‖γ‖ ^ 2)` for every `n : ℕ`. -/
theorem sq_periodicIntError_ge_of_autocorr {μ : lp (fun _ : ℤ ↦ ℝ) 1}
    (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) (hμ_ne : μ ≠ 0) {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ : ∀ ℓ : ℤ, (γ ℓ) ^ 2 = ∑' j : ℤ, μ j * μ (j + ℓ)) (n : ℕ) :
    (γ 0) ^ 2 * (1 - (n : ℝ) * (γ 0) ^ 2 / ‖γ‖ ^ 2) ≤ (periodicIntError γ n) ^ 2 := by
  obtain ⟨hγ0_pos, hγ_norm_pos⟩ := norm_sq_pos_of_autocorr hμ_nn hμ_ne hγ
  have hnorm_eq : ‖γ‖ ^ 2 = (∑' k : ℤ, μ k) ^ 2 := norm_sq_eq_tsum_sq_of_autocorr hγ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sq_periodicIntError_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hγ0_four_pos : 0 < (γ 0) ^ 4 := by
      rw [show (γ 0) ^ 4 = ((γ 0) ^ 2) ^ 2 by ring]; exact pow_pos hγ0_pos 2
    let α : ℝ := ‖γ‖ ^ 2 / ((n : ℝ) * (γ 0) ^ 4)
    have hα : 0 < α := div_pos hγ_norm_pos (mul_pos hn_pos hγ0_four_pos)
    have htarget : (γ 0) ^ 2 * (1 - (n : ℝ) * (γ 0) ^ 2 / ‖γ‖ ^ 2) =
        ‖intRepresenter ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp‖ ^ 2 -
          α⁻¹ := by
      rw [norm_sq_intRepresenter_periodicOneLp, show α⁻¹ = (n : ℝ) * (γ 0) ^ 4 / ‖γ‖ ^ 2 from
        inv_div _ _]; ring
    rw [htarget, periodicIntError_def]
    refine (sq_intQuadError_ge_iff_posSemidef ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
      periodicOneLp n hα).mpr fun x ↦ ?_
    let M : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℂ := fun u v ↦
      ∑' k : ℤ, (μ k : ℂ) * periodicExp k (u.1 - v.1)
    have hM_sum (u v : Set.Icc (0 : ℝ) 1) :
        Summable fun k : ℤ ↦ ‖(μ k : ℂ) * periodicExp k (u.1 - v.1)‖ := by
      simpa only [norm_mul, Complex.norm_real, norm_periodicExp, mul_one] using
        summable_norm_lp_one μ
    have hM_diag (u : Set.Icc (0 : ℝ) 1) : M u u = ((∑' k : ℤ, μ k : ℝ) : ℂ) := by
      simp only [M, sub_self, periodicExp_zero_right, mul_one, Complex.ofReal_tsum]
    have hM_star (u v : Set.Icc (0 : ℝ) 1) :
        star (M u v) = ∑' j : ℤ, (μ j : ℂ) * periodicExp (-j) (u.1 - v.1) :=
      (hM_sum u v).of_norm.hasSum.star.tsum_eq.symm.trans <| tsum_congr fun j ↦ by
        rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
          ← periodicExp_neg_left, mul_comm]
    have hM_conj_symm (u v : Set.Icc (0 : ℝ) 1) : star (M v u) = M u v :=
      (hM_sum v u).of_norm.hasSum.star.tsum_eq.symm.trans <| tsum_congr fun k ↦ by
        rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
          periodicExp_sub k v.1 u.1, star_mul, star_star, ← periodicExp_sub k u.1 v.1, mul_comm]
    have hM_mod_sq (u v : Set.Icc (0 : ℝ) 1) :
        M u v * star (M u v) = kernel (PeriodicSobolev γ) u v 1 := by
      let f₁ : ℤ → ℂ := fun k ↦ (μ k : ℂ) * periodicExp k (u.1 - v.1)
      let f₂ : ℤ → ℂ := fun j ↦ (μ j : ℂ) * periodicExp (-j) (u.1 - v.1)
      have hf₁ : Summable fun k : ℤ ↦ ‖f₁ k‖ := hM_sum u v
      have hf₂ : Summable fun j : ℤ ↦ ‖f₂ j‖ := by
        simpa only [f₂, norm_mul, Complex.norm_real, norm_periodicExp, mul_one] using
          summable_norm_lp_one μ
      have hshear_sum : Summable fun p : ℤ × ℤ ↦ f₁ (p.2 + p.1) * f₂ p.2 :=
        kernelShearEquiv.summable_iff.mpr (summable_mul_of_summable_norm hf₁ hf₂)
      have hterm (ℓ j : ℤ) :
          f₁ (j + ℓ) * f₂ j = ((μ j * μ (j + ℓ) : ℝ) : ℂ) * periodicExp ℓ (u.1 - v.1) := by
        have hexp : periodicExp (j + ℓ) (u.1 - v.1) * periodicExp (-j) (u.1 - v.1) =
            periodicExp ℓ (u.1 - v.1) := by rw [← periodicExp_add_freq]; congr 1; omega
        calc (μ (j + ℓ) : ℂ) * periodicExp (j + ℓ) (u.1 - v.1) *
              ((μ j : ℂ) * periodicExp (-j) (u.1 - v.1))
            = (μ j : ℂ) * (μ (j + ℓ) : ℂ) *
                (periodicExp (j + ℓ) (u.1 - v.1) * periodicExp (-j) (u.1 - v.1)) := by ring
          _ = ((μ j * μ (j + ℓ) : ℝ) : ℂ) * periodicExp ℓ (u.1 - v.1) := by
                rw [hexp, Complex.ofReal_mul]
      rw [show M u v = ∑' k : ℤ, f₁ k from rfl, hM_star u v,
        show (∑' j : ℤ, (μ j : ℂ) * periodicExp (-j) (u.1 - v.1)) = ∑' j : ℤ, f₂ j from rfl,
        tsum_mul_tsum_of_summable_norm hf₁ hf₂, ← kernelShearEquiv.tsum_eq]
      change (∑' p : ℤ × ℤ, f₁ (p.2 + p.1) * f₂ p.2) = _
      rw [hshear_sum.tsum_prod]
      simp_rw [hterm, tsum_mul_right, ← Complex.ofReal_tsum, ← hγ, Complex.ofReal_pow,
        kernel_periodicSobolev_apply]
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j m : Fin n ↦ M (x j) (x m)
    have hA_herm : A.IsHermitian := by ext j m; simp [A, hM_conj_symm]
    have hA_psd : A.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA_herm fun c ↦ ?_
      have hquad_sum : HasSum
          (fun k : ℤ ↦ ∑ j : Fin n, ∑ m : Fin n,
            star (c j) * ((μ k : ℂ) * periodicExp k ((x j).1 - (x m).1)) * c m)
          (star c ⬝ᵥ (A *ᵥ c)) := by
        rw [dotProduct]; refine hasSum_sum fun j _ ↦ ?_
        rw [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine hasSum_sum fun m _ ↦ ?_
        rw [show A j m = M (x j) (x m) from rfl]
        simpa only [mul_assoc] using
          (((hM_sum (x j) (x m)).of_norm.hasSum.mul_left (star (c j))).mul_right (c m))
      let z : ℤ → ℂ := fun k ↦ ∑ m : Fin n, c m * star (periodicExp k (x m).1)
      have hk_eq (k : ℤ) :
          (∑ j : Fin n, ∑ m : Fin n,
            star (c j) * ((μ k : ℂ) * periodicExp k ((x j).1 - (x m).1)) * c m) =
            ((μ k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        have hz_star : star (z k) = ∑ j : Fin n, star (c j) * periodicExp k (x j).1 := by
          change star (∑ m : Fin n, c m * star (periodicExp k (x m).1)) = _
          rw [star_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul, star_star, mul_comm]
        rw [← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_mul, RCLike.ofReal_pow,
          ← RCLike.conj_mul, ← RCLike.star_def, hz_star, RCLike.ofReal_eq_complex_ofReal]
        change _ = (μ k : ℂ) * ((∑ j : Fin n, star (c j) * periodicExp k (x j).1) *
          ∑ m : Fin n, c m * star (periodicExp k (x m).1))
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [periodicExp_sub]; ring
      simp_rw [hk_eq] at hquad_sum
      have hre_sum : HasSum (fun k : ℤ ↦ μ k * ‖z k‖ ^ 2) (star c ⬝ᵥ (A *ᵥ c)).re := by
        simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
          Complex.reCLM.hasSum hquad_sum
      have him_sum : HasSum (fun _ : ℤ ↦ (0 : ℝ)) (star c ⬝ᵥ (A *ᵥ c)).im := by
        simpa only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] using
          Complex.imCLM.hasSum hquad_sum
      exact Complex.nonneg_iff.mpr
        ⟨hre_sum.nonneg fun k ↦ mul_nonneg (hμ_nn k) (sq_nonneg _),
          (him_sum.unique hasSum_zero).symm⟩
    have hvyb := posSemidef_vybiral_hadamard_conj hA_psd
    have hmat_eq : (Matrix.of fun j m : Fin n ↦
          A j m * star (A j m) - (Fintype.card (Fin n) : ℂ)⁻¹ * A j j * A m m) =
        Matrix.of fun j m : Fin n ↦
          kernel (PeriodicSobolev γ) (x j) (x m) 1 -
            (α : ℂ) *
              intRepresenter ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp (x j) *
              starRingEnd ℂ (intRepresenter ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
                periodicOneLp (x m)) := by
      ext j m
      simp only [A, Matrix.of_apply, hM_mod_sq, hM_diag, Fintype.card_fin,
        intRepresenter_periodicOneLp_apply, map_pow, Complex.conj_ofReal]
      congr 1
      have hreal : ((n : ℝ)⁻¹ * (∑' k : ℤ, μ k) * (∑' k : ℤ, μ k)) =
          (‖γ‖ ^ 2 / ((n : ℝ) * (γ 0) ^ 4)) * (γ 0) ^ 2 * (γ 0) ^ 2 := by
        have hγ0_r_ne : γ 0 ≠ 0 := fun h0 ↦ by rw [h0] at hγ0_pos; norm_num at hγ0_pos
        rw [mul_assoc (n : ℝ)⁻¹, ← sq (∑' k : ℤ, μ k), ← hnorm_eq]; field_simp
      simpa only [α, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_pow] using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    rwa [hmat_eq] at hvyb

/-- Direct specialization of `sq_periodicIntError_ge_of_autocorr` to `autocorrSeq μ hμ_nn`. -/
theorem sq_periodicIntError_autocorrSeq_ge {μ : lp (fun _ : ℤ ↦ ℝ) 1}
    (hμ_nn : ∀ j : ℤ, 0 ≤ μ j) (hμ_ne : μ ≠ 0) (n : ℕ) :
    (autocorrSeq μ hμ_nn 0) ^ 2 *
        (1 - (n : ℝ) * (autocorrSeq μ hμ_nn 0) ^ 2 / ‖autocorrSeq μ hμ_nn‖ ^ 2) ≤
      (periodicIntError (autocorrSeq μ hμ_nn) n) ^ 2 :=
  sq_periodicIntError_ge_of_autocorr hμ_nn hμ_ne (sq_autocorrSeq_apply μ hμ_nn) n

/-! ### 3. Tail sample budget, general monotone lower bounds, and sharpness counterexample -/

/-- For every `γ ∈ ℓ²(ℤ; ℝ)` and `r : ℕ`, the shifted squared tail `j ↦ (γ (r + j)) ^ 2` is
summable. -/
theorem summable_periodic_tail_sq (γ : lp (fun _ : ℤ ↦ ℝ) 2) (r : ℕ) :
    Summable fun j : ℕ ↦ (γ (r + j : ℤ)) ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp γ)
  have hinj : Function.Injective (fun j : ℕ ↦ (r + j : ℤ)) := fun _ _ h' ↦ by
    dsimp only at h'; omega
  exact (h.comp_injective hinj).congr fun j ↦ by simp [ENNReal.toReal_ofNat]

/-- For every `γ ∈ ℓ²(ℤ; ℝ)` and `r : ℕ`, the fourth-power tail `j ↦ (γ (r + j)) ^ 4` is
summable. -/
theorem summable_periodic_tail_pow_four (γ : lp (fun _ : ℤ ↦ ℝ) 2) (r : ℕ) :
    Summable fun j : ℕ ↦ (γ (r + j : ℤ)) ^ 4 := by
  refine ((summable_periodic_tail_sq γ r).mul_left (‖γ‖ ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun j ↦ ?_
  have hle : |γ (r + j : ℤ)| ≤ ‖γ‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) γ (r + j : ℤ)
  have hsq : (γ (r + j : ℤ)) ^ 2 ≤ ‖γ‖ ^ 2 :=
    (sq_abs (γ (r + j : ℤ))) ▸ pow_le_pow_left₀ (abs_nonneg _) hle 2
  calc (γ (r + j : ℤ)) ^ 4 = (γ (r + j : ℤ)) ^ 2 * (γ (r + j : ℤ)) ^ 2 := by ring
    _ ≤ ‖γ‖ ^ 2 * (γ (r + j : ℤ)) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Whenever the squared tail `∑' j : ℕ, (γ (r + j)) ^ 2` is strictly positive, the fourth-power
tail `∑' j : ℕ, (γ (r + j)) ^ 4` is also strictly positive. -/
theorem tail_pow_four_pos_of_tail_sq_pos {γ : lp (fun _ : ℤ ↦ ℝ) 2} {r : ℕ}
    (hS₂ : 0 < ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2) :
    0 < ∑' j : ℕ, (γ (r + j : ℤ)) ^ 4 := by
  have hex : ∃ j₀ : ℕ, γ (r + j₀ : ℤ) ≠ 0 := by by_contra! hzero; simp [hzero] at hS₂
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < (γ (r + j₀ : ℤ)) ^ 4 := by
    rw [show (γ (r + j₀ : ℤ)) ^ 4 = ((γ (r + j₀ : ℤ)) ^ 2) ^ 2 by ring]
    exact pow_pos (sq_pos_of_ne_zero hj₀) 2
  exact (summable_periodic_tail_pow_four γ r).tsum_pos (fun _ ↦ by positivity) j₀ hpos

/-- Tail sample budget `n(r) = ⌊(∑' j : ℕ, (γ (r + j)) ^ 2) ^ 2 / (2 * ∑' j : ℕ, (γ (r + j)) ^ 4)⌋`
associated with `γ ∈ ℓ²(ℤ; ℝ)` at cutoff `r : ℕ`. -/
noncomputable def tailSampleBudget (γ : lp (fun _ : ℤ ↦ ℝ) 2) (r : ℕ) : ℕ :=
  Nat.floor (((∑' j : ℕ, (γ (r + j : ℤ)) ^ 2) ^ 2) / (2 * ∑' j : ℕ, (γ (r + j : ℤ)) ^ 4))

/-- Unfolding equation for `RKHS.tailSampleBudget`. -/
theorem tailSampleBudget_def (γ : lp (fun _ : ℤ ↦ ℝ) 2) (r : ℕ) :
    tailSampleBudget γ r =
      Nat.floor (((∑' j : ℕ, (γ (r + j : ℤ)) ^ 2) ^ 2) /
        (2 * ∑' j : ℕ, (γ (r + j : ℤ)) ^ 4)) := by rfl

/-- Unrounded lower bound on `(periodicIntError γ n) ^ 2` obtained by approximating a sequence
`γ ∈ ℓ²(ℤ; ℝ)` (antitone on `ℕ` with `γ k ≤ γ (-k)` for `k ≥ 1`) via the normalized tail starting
at `r : ℕ`. -/
theorem sq_periodicIntError_ge_of_tail {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ_anti : Antitone (fun k : ℕ ↦ γ k))
    (hγ_neg : ∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ))) (r n : ℕ)
    (hS₂ : 0 < ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2) :
    ((∑' j : ℕ, (γ (r + j : ℤ)) ^ 4) / (∑' j : ℕ, (γ (r + j : ℤ)) ^ 2)) *
        (1 - (n : ℝ) * (∑' j : ℕ, (γ (r + j : ℤ)) ^ 4) /
          (∑' j : ℕ, (γ (r + j : ℤ)) ^ 2) ^ 2) ≤
      (periodicIntError γ n) ^ 2 := by
  have hγ_nn : ∀ z : ℤ, 0 ≤ γ z := nonneg_int_of_antitone_le_neg hγ_anti hγ_neg
  set S₂ : ℝ := ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2
  set S₄ : ℝ := ∑' j : ℕ, (γ (r + j : ℤ)) ^ 4
  have hsqrt_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂
  let ι : ℕ → ℤ := fun j ↦ (r + j : ℤ)
  have hι : Function.Injective ι := fun _ _ h ↦ by dsimp only [ι] at h; omega
  have hι_out {k : ℤ} (hk : k ∉ Set.range ι) : ¬ (r : ℤ) ≤ k := fun hrk ↦
    hk ⟨(k - r).toNat, by dsimp only [ι]; omega⟩
  let μ_fun : ℤ → ℝ := fun k ↦ if (r : ℤ) ≤ k then (γ k) ^ 2 / Real.sqrt S₂ else 0
  have hμ_fun_nn (k : ℤ) : 0 ≤ μ_fun k := by
    dsimp only [μ_fun]; split_ifs; exacts [div_nonneg (sq_nonneg _) hsqrt_pos.le, le_rfl]
  have hμ_hasSum : HasSum μ_fun (Real.sqrt S₂) := by
    rw [← hι.hasSum_iff fun k hk ↦ by simp [μ_fun, hι_out hk]]
    have hcomp : μ_fun ∘ ι = fun j : ℕ ↦ (γ (r + j : ℤ)) ^ 2 / Real.sqrt S₂ := by
      ext j; have hrj : (r : ℤ) ≤ r + j := by omega
      simp [Function.comp_apply, μ_fun, ι, hrj]
    rw [hcomp]
    have hh := (summable_periodic_tail_sq γ r).hasSum.div_const (Real.sqrt S₂)
    rwa [show S₂ / Real.sqrt S₂ = Real.sqrt S₂ from Real.div_sqrt] at hh
  let μ : lp (fun _ : ℤ ↦ ℝ) 1 :=
    ⟨μ_fun, (memℓp_gen_iff (by norm_num)).mpr <| hμ_hasSum.summable.congr fun k ↦ by
      rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (hμ_fun_nn k)]⟩
  have hμ_apply (k : ℤ) : μ k = μ_fun k := rfl
  have hμ_nn (k : ℤ) : 0 ≤ μ k := hμ_fun_nn k
  have hμ_tsum : ∑' k : ℤ, μ k = Real.sqrt S₂ := hμ_hasSum.tsum_eq
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have hts : ∑' k : ℤ, μ k = 0 := by simp [h0]
    linarith [hμ_tsum, hsqrt_pos]
  have hμ_sq_hasSum : HasSum (fun k : ℤ ↦ (μ k) ^ 2) (S₄ / S₂) := by
    rw [← hι.hasSum_iff fun k hk ↦ by simp [hμ_apply, μ_fun, hι_out hk]]
    have hcomp : (fun k : ℤ ↦ (μ k) ^ 2) ∘ ι = fun j : ℕ ↦ (γ (r + j : ℤ)) ^ 4 / S₂ := by
      ext j; have hrj : (r : ℤ) ≤ r + j := by omega
      simp only [Function.comp_apply, hμ_apply, μ_fun, ι, hrj, ↓reduceIte, div_pow,
        Real.sq_sqrt hS₂.le]; ring
    rw [hcomp]
    exact (summable_periodic_tail_pow_four γ r).hasSum.div_const S₂
  have hautocorr_nat (m : ℕ) : (autocorrSeq μ hμ_nn (m : ℤ)) ^ 2 ≤ (γ (m : ℤ)) ^ 2 := by
    rw [sq_autocorrSeq_apply]
    have hpt (k : ℤ) : μ k * μ (k + m) ≤ μ k * ((γ (m : ℤ)) ^ 2 / Real.sqrt S₂) := by
      by_cases hrk : (r : ℤ) ≤ k
      · refine mul_le_mul_of_nonneg_left ?_ (hμ_nn k)
        have hrkm : (r : ℤ) ≤ k + m := by omega
        have hk_eq : k + m = ((k.toNat + m : ℕ) : ℤ) := by omega
        have hsq : (γ (k + m)) ^ 2 ≤ (γ (m : ℤ)) ^ 2 :=
          pow_le_pow_left₀ (hγ_nn (k + m)) (hk_eq ▸ hγ_anti (Nat.le_add_left m k.toNat)) 2
        rw [hμ_apply, show μ_fun (k + m) = (γ (k + m)) ^ 2 / Real.sqrt S₂ by simp [μ_fun, hrkm]]
        exact div_le_div_of_nonneg_right hsq hsqrt_pos.le
      · have h0 : μ k = 0 := by simp [hμ_apply, μ_fun, hrk]
        simp [h0]
    calc (∑' k : ℤ, μ k * μ (k + m))
        ≤ ∑' k : ℤ, μ k * ((γ (m : ℤ)) ^ 2 / Real.sqrt S₂) :=
          (summable_autocorr_mul μ m).tsum_le_tsum hpt ((summable_lp_one μ).mul_right _)
      _ = (∑' k : ℤ, μ k) * ((γ (m : ℤ)) ^ 2 / Real.sqrt S₂) := tsum_mul_right
      _ = (γ (m : ℤ)) ^ 2 := by rw [hμ_tsum, mul_div_cancel₀ _ hsqrt_pos.ne']
  have hautocorr_symm (ℓ : ℤ) :
      (autocorrSeq μ hμ_nn (-ℓ)) ^ 2 = (autocorrSeq μ hμ_nn ℓ) ^ 2 := by
    rw [sq_autocorrSeq_apply, sq_autocorrSeq_apply, ← (Equiv.addRight ℓ).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    change μ (j + ℓ) * μ ((j + ℓ) + -ℓ) = μ j * μ (j + ℓ)
    rw [add_neg_cancel_right, mul_comm]
  have hautocorr_le (ℓ : ℤ) : (autocorrSeq μ hμ_nn ℓ) ^ 2 ≤ (γ ℓ) ^ 2 := by
    rcases Int.eq_nat_or_neg ℓ with ⟨m, rfl | rfl⟩
    · exact hautocorr_nat m
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hautocorr_nat 0
      · rw [hautocorr_symm]
        exact (hautocorr_nat m).trans (pow_le_pow_left₀ (hγ_nn m) (hγ_neg m hm) 2)
  have hmono : (periodicIntError (autocorrSeq μ hμ_nn) n) ^ 2 ≤ (periodicIntError γ n) ^ 2 :=
    pow_le_pow_left₀ (periodicIntError_nonneg _ n) (periodicIntError_mono_of_sq_le hautocorr_le n) 2
  have hbase := sq_periodicIntError_autocorrSeq_ge hμ_nn hμ_ne n
  have h0_eq : (autocorrSeq μ hμ_nn 0) ^ 2 = S₄ / S₂ := by
    rw [sq_autocorrSeq_apply]; simpa only [add_zero, sq] using hμ_sq_hasSum.tsum_eq
  have hnorm_eq : ‖autocorrSeq μ hμ_nn‖ ^ 2 = S₂ := by
    rw [norm_sq_autocorrSeq, hμ_tsum, Real.sq_sqrt hS₂.le]
  rw [h0_eq, hnorm_eq] at hbase
  have halg : (S₄ / S₂) * (1 - (n : ℝ) * S₄ / S₂ ^ 2) =
      (S₄ / S₂) * (1 - (n : ℝ) * (S₄ / S₂) / S₂) := by ring
  exact (halg.trans_le hbase).trans hmono

/-- At the sample budget `n(r) = tailSampleBudget γ r`, any `γ ∈ ℓ²(ℤ; ℝ)` that is antitone on `ℕ`
and satisfies `γ k ≤ γ (-k)` for all `k ≥ 1` obeys
`e_{n(r)}(H_γ, INT) ^ 2 ≥ (1 / (4 * (n(r) + 1))) * ∑' j : ℕ, (γ (r + j)) ^ 2`. -/
theorem sq_periodicIntError_tailSampleBudget_ge {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ_anti : Antitone (fun k : ℕ ↦ γ k))
    (hγ_neg : ∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ))) (r : ℕ) :
    (1 / (4 * ((tailSampleBudget γ r : ℝ) + 1))) * (∑' j : ℕ, (γ (r + j : ℤ)) ^ 2) ≤
      (periodicIntError γ (tailSampleBudget γ r)) ^ 2 := by
  set S₂ : ℝ := ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS₂_nn with h0 | hS₂_pos
  · rw [← h0, mul_zero]; exact sq_nonneg _
  · set S₄ : ℝ := ∑' j : ℕ, (γ (r + j : ℤ)) ^ 4
    have hS₄_pos : 0 < S₄ := tail_pow_four_pos_of_tail_sq_pos hS₂_pos
    set m : ℕ := tailSampleBudget γ r
    have hm_le : (m : ℝ) ≤ S₂ ^ 2 / (2 * S₄) :=
      Nat.floor_le (div_nonneg (sq_nonneg S₂) (by positivity))
    have hm_lt : S₂ ^ 2 / (2 * S₄) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfrac_le : (m : ℝ) * S₄ / S₂ ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hS₂_pos)]
      have h1 : (m : ℝ) * (2 * S₄) ≤ S₂ ^ 2 := (le_div_iff₀ (by positivity)).mp hm_le
      linarith
    have hstep1 : S₄ / (2 * S₂) ≤ (S₄ / S₂) * (1 - (m : ℝ) * S₄ / S₂ ^ 2) := by
      calc S₄ / (2 * S₂) = (S₄ / S₂) * (1 / 2) := by ring
        _ ≤ (S₄ / S₂) * (1 - (m : ℝ) * S₄ / S₂ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hS₄_pos.le hS₂_pos.le)
    have hstep2 : (1 / (4 * ((m : ℝ) + 1))) * S₂ ≤ S₄ / (2 * S₂) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : S₂ ^ 2 < ((m : ℝ) + 1) * (2 * S₄) := (div_lt_iff₀ (by positivity)).mp hm_lt
      nlinarith
    exact (hstep2.trans hstep1).trans
      (sq_periodicIntError_ge_of_tail hγ_anti hγ_neg r m hS₂_pos)

private noncomputable def counterexampleWeightFun (j : ℤ) : ℝ :=
  if j.natAbs ≤ 4 then 1 else (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (j.natAbs - 5)

private lemma counterexampleWeightFun_eq_one {j : ℤ} (hj : j.natAbs ≤ 4) :
    counterexampleWeightFun j = 1 := by
  simp [counterexampleWeightFun, hj]

private lemma counterexampleWeightFun_pos (j : ℤ) : 0 < counterexampleWeightFun j := by
  dsimp only [counterexampleWeightFun]
  split_ifs <;> positivity

private lemma counterexampleWeightFun_neg (j : ℤ) :
    counterexampleWeightFun (-j) = counterexampleWeightFun j := by
  simp [counterexampleWeightFun]

private lemma counterexampleWeightFun_antitone :
    Antitone fun k : ℕ ↦ counterexampleWeightFun (k : ℤ) := by
  intro a b hab
  simp only [counterexampleWeightFun, Int.natAbs_natCast]
  split_ifs with hb ha
  · exact le_rfl
  · omega
  · have hpow : (1 / 2 : ℝ) ^ (b - 5) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private lemma hasSum_counterexampleWeightFun_nat_sq :
    HasSum (fun j : ℕ ↦ (counterexampleWeightFun (j : ℤ)) ^ 2) (5 + 1 / 7500) := by
  rw [← hasSum_nat_add_iff' 5]
  have htail : (fun k : ℕ ↦ (counterexampleWeightFun ((k + 5 : ℕ) : ℤ)) ^ 2) =
      fun k : ℕ ↦ (1 / 10000 : ℝ) * (1 / 4 : ℝ) ^ k := by
    ext k
    have hk : ¬ k + 5 ≤ 4 := by omega
    have hsub : k + 5 - 5 = k := by omega
    simp only [counterexampleWeightFun, Int.natAbs_natCast, hk, ↓reduceIte, hsub, mul_pow,
      ← pow_mul, mul_comm k 2]
    rw [pow_mul]
    norm_num
  rw [htail]
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 10000 : ℝ)
  have hr : (∑ i ∈ Finset.range 5, (counterexampleWeightFun (i : ℤ)) ^ 2) = 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    repeat rw [counterexampleWeightFun_eq_one (by decide)]
    norm_num
  have heq : (1 / 10000 : ℝ) * (1 - 1 / 4)⁻¹ =
      5 + 1 / 7500 - ∑ i ∈ Finset.range 5, (counterexampleWeightFun (i : ℤ)) ^ 2 := by
    rw [hr]; norm_num
  rwa [heq] at hgeom

private lemma hasSum_counterexampleWeightFun_nat_pow_four :
    HasSum (fun j : ℕ ↦ (counterexampleWeightFun (j : ℤ)) ^ 4) (5 + 1 / 93750000) := by
  rw [← hasSum_nat_add_iff' 5]
  have htail : (fun k : ℕ ↦ (counterexampleWeightFun ((k + 5 : ℕ) : ℤ)) ^ 4) =
      fun k : ℕ ↦ (1 / 100000000 : ℝ) * (1 / 16 : ℝ) ^ k := by
    ext k
    have hk : ¬ k + 5 ≤ 4 := by omega
    have hsub : k + 5 - 5 = k := by omega
    simp only [counterexampleWeightFun, Int.natAbs_natCast, hk, ↓reduceIte, hsub, mul_pow,
      ← pow_mul, mul_comm k 4]
    rw [pow_mul]; norm_num
  rw [htail]
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)).mul_left (1 / 100000000 : ℝ)
  have hr : (∑ i ∈ Finset.range 5, (counterexampleWeightFun (i : ℤ)) ^ 4) = 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    repeat rw [counterexampleWeightFun_eq_one (by decide)]
    norm_num
  have heq : (1 / 100000000 : ℝ) * (1 - 1 / 16)⁻¹ =
      5 + 1 / 93750000 - ∑ i ∈ Finset.range 5, (counterexampleWeightFun (i : ℤ)) ^ 4 := by
    rw [hr]; norm_num
  rwa [heq] at hgeom

private lemma hasSum_counterexampleWeightFun_int_sq :
    HasSum (fun z : ℤ ↦ (counterexampleWeightFun z) ^ 2) (9 + 2 / 7500) := by
  let g : ℤ → ℝ := fun z ↦ (counterexampleWeightFun z) ^ 2
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [counterexampleWeightFun_eq_one (by decide)]; norm_num
  have hpos : HasSum (fun n : ℕ ↦ g n) (5 + 1 / 7500) := hasSum_counterexampleWeightFun_nat_sq
  have hshift : HasSum (fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ)) (4 + 1 / 7500) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ g n) 1).mpr hpos
    rw [Finset.sum_range_one, Nat.cast_zero, hg0] at h1
    have heq : (5 + 1 / 7500 : ℝ) - 1 = 4 + 1 / 7500 := by norm_num
    rwa [heq] at h1
  have hneg1 : HasSum (fun n : ℕ ↦ g (-(n + 1 : ℤ))) (4 + 1 / 7500) := by
    refine hshift.congr_fun fun n ↦ ?_
    dsimp only [g]
    have hc : (-(n + 1 : ℤ)) = -(((n + 1 : ℕ) : ℤ)) := by push_cast; rfl
    rw [hc, counterexampleWeightFun_neg]
  have hboth : HasSum g ((5 + 1 / 7500) + (4 + 1 / 7500)) :=
    HasSum.of_nat_of_neg_add_one hpos hneg1
  have htot : (5 + 1 / 7500 : ℝ) + (4 + 1 / 7500) = 9 + 2 / 7500 := by norm_num
  rwa [htot] at hboth

private noncomputable def counterexampleGamma : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨counterexampleWeightFun, (memℓp_gen_iff (by norm_num)).mpr <|
    hasSum_counterexampleWeightFun_int_sq.summable.congr fun z ↦ by simp [ENNReal.toReal_ofNat]⟩

private lemma counterexampleGamma_apply (j : ℤ) :
    counterexampleGamma j = counterexampleWeightFun j := rfl

private lemma counterexampleGamma_eq_one {j : ℤ} (hj : j.natAbs ≤ 4) :
    counterexampleGamma j = 1 :=
  (counterexampleGamma_apply j).trans (counterexampleWeightFun_eq_one hj)

private lemma injective_toLpCLM_periodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Function.Injective (toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume) := by
  intro f g hfg
  ext x
  rw [coe_periodicSobolev_apply, coe_periodicSobolev_apply]
  refine tsum_congr fun j ↦ ?_
  rw [← inner_iccFourierBasis_toLpCLM f j, ← inner_iccFourierBasis_toLpCLM g j, hfg]

private lemma periodicExp_one_half : periodicExp 1 (1 / 2 : ℝ) = -1 := by
  rw [periodicExp_eq_exp]
  have hexp : (2 : ℂ) * Real.pi * Complex.I * (1 : ℤ) * ((1 / 2 : ℝ) : ℂ) =
      Real.pi * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I]

private lemma periodicExp_three_half : periodicExp 3 (1 / 2 : ℝ) = -1 := by
  rw [show (3 : ℤ) = 1 + 1 + 1 by omega, periodicExp_add_freq, periodicExp_add_freq,
    periodicExp_one_half]
  norm_num

/-- Infinite-dimensional counterexample showing that the factor `1 / (4 * (n(r) + 1))` in
`sq_periodicIntError_tailSampleBudget_ge` cannot be strengthened to `1 / (2 * (n(r) + 1))`: there
exists a strictly positive, even sequence `γ ∈ ℓ²(ℤ; ℝ)` that is antitone on `ℕ` (with
`PeriodicSobolev γ` infinite-dimensional and compactly and injectively embedded into
`L_2([0, 1]; ℂ)`) such that `tailSampleBudget γ 0 = 2` and
`(periodicIntError γ (tailSampleBudget γ 0)) ^ 2 <
  (1 / (2 * ((tailSampleBudget γ 0 : ℝ) + 1))) * ∑' j : ℕ, (γ (0 + j : ℤ)) ^ 2`. -/
theorem exists_counterexample_lemma_main_factor_two :
    ∃ γ : lp (fun _ : ℤ ↦ ℝ) 2,
      (∀ j : ℤ, 0 < γ j) ∧
      (∀ j : ℤ, γ (-j) = γ j) ∧
      Antitone (fun k : ℕ ↦ γ k) ∧
      (∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ))) ∧
      ¬ FiniteDimensional ℂ (PeriodicSobolev γ) ∧
      IsCompactOperator (toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume) ∧
      Function.Injective (toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume) ∧
      tailSampleBudget γ 0 = 2 ∧
      (periodicIntError γ (tailSampleBudget γ 0)) ^ 2 <
        (1 / (2 * ((tailSampleBudget γ 0 : ℝ) + 1))) * ∑' j : ℕ, (γ (0 + j : ℤ)) ^ 2 := by
  have hγ_pos (j : ℤ) : 0 < counterexampleGamma j := counterexampleWeightFun_pos j
  have hγ_even (j : ℤ) : counterexampleGamma (-j) = counterexampleGamma j :=
    counterexampleWeightFun_neg j
  have hγ_anti : Antitone (fun k : ℕ ↦ counterexampleGamma k) := counterexampleWeightFun_antitone
  have hinf : ¬ FiniteDimensional ℂ (PeriodicSobolev counterexampleGamma) := by
    intro _hfin
    have _ : Infinite {j : ℤ // counterexampleGamma j ≠ 0} :=
      Infinite.of_injective
        (fun n : ℕ ↦ (⟨(n : ℤ), (hγ_pos n).ne'⟩ : {j : ℤ // counterexampleGamma j ≠ 0}))
        fun a b h ↦ Int.ofNat.inj (Subtype.mk.inj h)
    have _ : Finite {j : ℤ // counterexampleGamma j ≠ 0} :=
      LinearIndependent.finite
        (periodicSobolevBasis counterexampleGamma).orthonormal.linearIndependent
    exact not_finite {j : ℤ // counterexampleGamma j ≠ 0}
  have hS₂_eq : (∑' j : ℕ, (counterexampleGamma ((0 : ℕ) + j : ℤ)) ^ 2) = 5 + 1 / 7500 := by
    simpa only [Nat.cast_zero, zero_add, counterexampleGamma_apply] using
      hasSum_counterexampleWeightFun_nat_sq.tsum_eq
  have hS₄_eq : (∑' j : ℕ, (counterexampleGamma ((0 : ℕ) + j : ℤ)) ^ 4) = 5 + 1 / 93750000 := by
    simpa only [Nat.cast_zero, zero_add, counterexampleGamma_apply] using
      hasSum_counterexampleWeightFun_nat_pow_four.tsum_eq
  have hbudget : tailSampleBudget counterexampleGamma 0 = 2 := by
    rw [tailSampleBudget_def, hS₂_eq, hS₄_eq]
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨counterexampleGamma, hγ_pos, hγ_even, hγ_anti, fun k _ ↦ (hγ_even k).ge, hinf,
    isCompactOperator_toLpCLM_periodicSobolev counterexampleGamma,
    injective_toLpCLM_periodicSobolev counterexampleGamma, hbudget, ?_⟩
  rw [hbudget, show (∑' j : ℕ, (counterexampleGamma (0 + j : ℤ)) ^ 2) = 5 + 1 / 7500 by
    simpa only [Nat.cast_zero] using hS₂_eq]
  let x : Fin 2 → Set.Icc (0 : ℝ) 1 := ![⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
  let w : Fin 2 → ℂ := ![1 / 10, 1 / 10]
  let Q : PeriodicSobolev counterexampleGamma →L[ℂ] ℂ :=
    quadRuleCLM ℂ (PeriodicSobolev counterexampleGamma) x w
  let L : PeriodicSobolev counterexampleGamma →L[ℂ] ℂ :=
    periodicIntFunctional counterexampleGamma - Q
  let v : PeriodicSobolev counterexampleGamma :=
    (InnerProductSpace.toDual ℂ (PeriodicSobolev counterexampleGamma)).symm L
  have hL_norm_sq : HasSum
      (fun j : {j : ℤ // counterexampleGamma j ≠ 0} ↦
        ‖L (periodicSobolevBasis counterexampleGamma j)‖ ^ 2)
      (‖L‖ ^ 2) := by
    have hv_norm : ‖v‖ = ‖L‖ :=
      (InnerProductSpace.toDual ℂ (PeriodicSobolev counterexampleGamma)).symm.norm_map L
    have hrepr_norm : ‖(periodicSobolevBasis counterexampleGamma).repr v‖ = ‖v‖ :=
      (periodicSobolevBasis counterexampleGamma).repr.norm_map v
    have hlp := lp.hasSum_norm (p := 2) (by norm_num)
      ((periodicSobolevBasis counterexampleGamma).repr v)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hrepr_norm, hv_norm] at hlp
    have hfun : (fun j : {j : ℤ // counterexampleGamma j ≠ 0} ↦
          ‖(periodicSobolevBasis counterexampleGamma).repr v j‖ ^ 2) =
        fun j ↦ ‖L (periodicSobolevBasis counterexampleGamma j)‖ ^ 2 := by
      ext j
      rw [HilbertBasis.repr_apply_apply, norm_inner_symm, InnerProductSpace.toDual_symm_apply]
    rwa [hfun] at hlp
  let eSub : {j : ℤ // counterexampleGamma j ≠ 0} ≃ ℤ :=
    Equiv.subtypeUnivEquiv fun j ↦ (hγ_pos j).ne'
  have hL_int : HasSum
      (fun j : ℤ ↦ ‖L (periodicSobolevBasis counterexampleGamma ⟨j, (hγ_pos j).ne'⟩)‖ ^ 2)
      (‖L‖ ^ 2) :=
    (eSub.symm.hasSum_iff).mpr hL_norm_sq
  have hb0 : intRepresenter ℂ (PeriodicSobolev counterexampleGamma) (Set.Icc (0 : ℝ) 1) volume
      periodicOneLp = periodicSobolevBasis counterexampleGamma ⟨0, (hγ_pos 0).ne'⟩ := by
    ext u
    simp [counterexampleGamma_eq_one (by decide : (0 : ℤ).natAbs ≤ 4)]
  have hInt_basis (j : ℤ) :
      periodicIntFunctional counterexampleGamma
          (periodicSobolevBasis counterexampleGamma ⟨j, (hγ_pos j).ne'⟩) =
        if j = 0 then 1 else 0 := by
    rw [periodicIntFunctional_def, ← inner_intRepresenter, hb0]
    by_cases hj : j = 0
    · subst hj
      simp [(periodicSobolevBasis counterexampleGamma).orthonormal.1]
    · rw [(periodicSobolevBasis counterexampleGamma).orthonormal.2
        (fun h ↦ hj (Subtype.mk.inj h).symm)]
      simp [hj]
  have hQ_basis (j : ℤ) :
      Q (periodicSobolevBasis counterexampleGamma ⟨j, (hγ_pos j).ne'⟩) =
        (1 / 10 : ℂ) * (counterexampleGamma j : ℂ) * (1 + periodicExp j (1 / 2)) := by
    change quadRuleCLM ℂ (PeriodicSobolev counterexampleGamma) x w
      (periodicSobolevBasis counterexampleGamma ⟨j, (hγ_pos j).ne'⟩) = _
    rw [quadRuleCLM_apply, Fin.sum_univ_two]
    simp only [x, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      periodicSobolevBasis_apply_apply, periodicExp_zero_right]
    ring
  let corr : ℤ → ℝ := fun j ↦
    if j = 0 then (15 / 25 : ℝ)
    else if j = 1 ∨ j = -1 ∨ j = 3 ∨ j = -3 then -(1 / 25 : ℝ)
    else 0
  let ub : ℤ → ℝ := fun j ↦ (1 / 25 : ℝ) * (counterexampleGamma j) ^ 2 + corr j
  have hterm_le_ub (j : ℤ) :
      ‖L (periodicSobolevBasis counterexampleGamma ⟨j, (hγ_pos j).ne'⟩)‖ ^ 2 ≤ ub j := by
    have hval : L (periodicSobolevBasis counterexampleGamma ⟨j, (hγ_pos j).ne'⟩) =
        (if j = 0 then (1 : ℂ) else 0) -
          (1 / 10 : ℂ) * (counterexampleGamma j : ℂ) * (1 + periodicExp j (1 / 2)) := by
      rw [sub_apply, hInt_basis, hQ_basis]
    rw [hval]
    change _ ≤ (1 / 25 : ℝ) * (counterexampleGamma j) ^ 2 + corr j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [corr, ↓reduceIte, counterexampleGamma_eq_one (by decide : (0 : ℤ).natAbs ≤ 4),
        Complex.ofReal_one, periodicExp_zero_left]
      norm_num
    · simp only [corr, hj0, ↓reduceIte, zero_sub, norm_neg]
      by_cases hodd : j = 1 ∨ j = -1 ∨ j = 3 ∨ j = -3
      · simp only [hodd, ↓reduceIte]
        have hexp_neg : periodicExp j (1 / 2) = -1 := by
          rcases hodd with rfl | rfl | rfl | rfl
          · exact periodicExp_one_half
          · rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, periodicExp_neg_left, periodicExp_one_half,
              star_neg, star_one]
          · exact periodicExp_three_half
          · rw [show (-3 : ℤ) = -(3 : ℤ) from rfl, periodicExp_neg_left, periodicExp_three_half,
              star_neg, star_one]
        have hγ1 : counterexampleGamma j = 1 := by
          rcases hodd with rfl | rfl | rfl | rfl <;> exact counterexampleGamma_eq_one (by decide)
        rw [hexp_neg, hγ1]
        norm_num
      · simp only [hodd, ↓reduceIte, add_zero]
        have htri : ‖(1 : ℂ) + periodicExp j (1 / 2)‖ ≤ 2 :=
          (norm_add_le _ _).trans (by simp; norm_num)
        have hnorm_le :
            ‖(1 / 10 : ℂ) * (counterexampleGamma j : ℂ) * (1 + periodicExp j (1 / 2))‖ ≤
              (1 / 5 : ℝ) * counterexampleGamma j := by
          rw [norm_mul, norm_mul, show ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) by norm_num,
            Complex.norm_of_nonneg (hγ_pos j).le]
          nlinarith [hγ_pos j]
        calc ‖(1 / 10 : ℂ) * (counterexampleGamma j : ℂ) * (1 + periodicExp j (1 / 2))‖ ^ 2
            ≤ ((1 / 5 : ℝ) * counterexampleGamma j) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ = (1 / 25 : ℝ) * (counterexampleGamma j) ^ 2 := by ring
  have hcorr_sum : HasSum corr (11 / 25) := by
    let S : Finset ℤ := {0, 1, -1, 3, -3}
    have hsupp : ∀ j ∉ S, corr j = 0 := by
      intro j hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨h0, h1, hm1, h3, hm3⟩
      simp [corr, h0, h1, hm1, h3, hm3]
    have hfin : (∑ j ∈ S, corr j) = 11 / 25 := by
      have hS : S = insert 0 (insert 1 (insert (-1) (insert 3 {-3}))) := rfl
      rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [corr]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero hsupp
  have hub_sum : HasSum ub ((1 / 25) * (9 + 2 / 7500) + 11 / 25) := by
    have hγ_sq_sum : HasSum (fun j : ℤ ↦ (counterexampleGamma j) ^ 2) (9 + 2 / 7500) := by
      simpa only [counterexampleGamma_apply] using hasSum_counterexampleWeightFun_int_sq
    exact (hγ_sq_sum.mul_left (1 / 25)).add hcorr_sum
  have hL_le : ‖L‖ ^ 2 ≤ (1 / 25) * (9 + 2 / 7500) + 11 / 25 :=
    hasSum_le hterm_le_ub hL_int hub_sum
  have hquad_le : (periodicIntError counterexampleGamma 2) ^ 2 ≤ ‖L‖ ^ 2 := by
    have h1 : periodicIntError counterexampleGamma 2 ≤
        worstCaseQuadError (periodicIntFunctional counterexampleGamma) Q := by
      rw [periodicIntError_def, intQuadError_def, ← periodicIntFunctional_def]
      exact quadError_le_worstCaseQuadError (periodicIntFunctional counterexampleGamma) x w
    rw [worstCaseQuadError_def] at h1
    exact pow_le_pow_left₀ (periodicIntError_nonneg counterexampleGamma 2) h1 2
  have hnum : (1 / 25 : ℝ) * (9 + 2 / 7500) + 11 / 25 <
      (1 / (2 * ((2 : ℕ) + 1 : ℝ))) * (5 + 1 / 7500) := by norm_num
  exact (hquad_le.trans hL_le).trans_lt hnum

/-! ### 4. General `ℓ²` singular-value lower bounds for sampling numbers -/

private lemma summable_lp_two_nat_sq (a : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    Summable fun k : ℕ ↦ (a (n + k)) ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have hinj : Function.Injective (fun k : ℕ ↦ n + k) := fun _ _ h' ↦ by dsimp only at h'; omega
  exact (h.comp_injective hinj).congr fun k ↦ by simp [ENNReal.toReal_ofNat]

private lemma interleaveSeq_antitone_nat {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha_anti : Antitone a) :
    Antitone (fun k : ℕ ↦ interleaveSeq a k) := by
  intro i j hij
  dsimp only
  rw [interleaveSeq_natCast, interleaveSeq_natCast]
  exact ha_anti (by omega)

private lemma interleaveSeq_le_neg {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha_anti : Antitone a)
    (k : ℕ) (hk : 1 ≤ k) :
    interleaveSeq a k ≤ interleaveSeq a (-(k : ℤ)) := by
  have hneg_eq : (-(k : ℤ)) = -(((k - 1 : ℕ) + 1 : ℤ)) := by omega
  rw [interleaveSeq_natCast, hneg_eq, interleaveSeq_neg_succ]
  exact ha_anti (by omega)

private lemma tsum_interleave_tail_le_two_mul {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha_anti : Antitone a)
    (r : ℕ) :
    (∑' k : ℕ, (a (2 * r + k)) ^ 2) ≤ 2 * ∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 2 := by
  have ha_nn := nonneg_of_lp_antitone ha_anti
  let f : ℕ → ℝ := fun k ↦ (a (2 * r + k)) ^ 2
  have hf : Summable f := summable_lp_two_nat_sq a (2 * r)
  have he : Summable fun j : ℕ ↦ f (2 * j) := hf.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun j : ℕ ↦ f (2 * j + 1) := hf.comp_injective fun _ _ h ↦ by omega
  have hsplit : (∑' k : ℕ, f k) = (∑' j : ℕ, f (2 * j)) + ∑' j : ℕ, f (2 * j + 1) :=
    (tsum_even_add_odd he ho).symm
  have heven_eq : (fun j : ℕ ↦ f (2 * j)) = fun j : ℕ ↦ (interleaveSeq a (r + j : ℤ)) ^ 2 := by
    ext j
    have hcast : (r + j : ℤ) = ((r + j : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, interleaveSeq_natCast]
    dsimp only [f]
    rw [show 2 * r + 2 * j = 2 * (r + j) by omega]
  have hodd_le : (∑' j : ℕ, f (2 * j + 1)) ≤ ∑' j : ℕ, f (2 * j) :=
    ho.tsum_le_tsum (fun j ↦ pow_le_pow_left₀ (ha_nn _) (ha_anti (by omega)) 2) he
  change (∑' k : ℕ, f k) ≤ _
  rw [hsplit, ← heven_eq]
  linarith

private lemma tail_pow_four_le_head_sq_mul_tail_sq {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ_anti : Antitone (fun k : ℕ ↦ γ k))
    (hγ_neg : ∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ))) (r : ℕ) :
    (∑' j : ℕ, (γ (r + j : ℤ)) ^ 4) ≤ (γ (r : ℤ)) ^ 2 * ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2 := by
  have hγ_nn := nonneg_int_of_antitone_le_neg hγ_anti hγ_neg
  calc (∑' j : ℕ, (γ (r + j : ℤ)) ^ 4)
      ≤ ∑' j : ℕ, (γ (r : ℤ)) ^ 2 * (γ (r + j : ℤ)) ^ 2 := by
        refine (summable_periodic_tail_pow_four γ r).tsum_le_tsum (fun j ↦ ?_)
          ((summable_periodic_tail_sq γ r).mul_left _)
        have hcast : (r + j : ℤ) = ((r + j : ℕ) : ℤ) := by push_cast; rfl
        have hsq : (γ (r + j : ℤ)) ^ 2 ≤ (γ (r : ℤ)) ^ 2 :=
          pow_le_pow_left₀ (hγ_nn _) (hcast ▸ hγ_anti (Nat.le_add_right r j)) 2
        calc (γ (r + j : ℤ)) ^ 4 = (γ (r + j : ℤ)) ^ 2 * (γ (r + j : ℤ)) ^ 2 := by ring
          _ ≤ (γ (r : ℤ)) ^ 2 * (γ (r + j : ℤ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (γ (r : ℤ)) ^ 2 * ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2 := tsum_mul_left

private lemma sq_periodicSamplingNumber_interleaveSeq_ge_of_gt {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha_anti : Antitone a) {r : ℕ} (hr2 : 2 ≤ r) (ha_pos : 0 < a (2 * r))
    (hXr : 8 * (r : ℝ) < ((∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 2) ^ 2) /
      ∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 4) :
    4 * r ≤ tailSampleBudget (interleaveSeq a) r ∧
      (1 / (8 * (tailSampleBudget (interleaveSeq a) r : ℝ))) *
          (∑' k : ℕ, (a (tailSampleBudget (interleaveSeq a) r + k)) ^ 2) ≤
        (periodicSamplingNumber (interleaveSeq a) (tailSampleBudget (interleaveSeq a) r)) ^ 2 := by
  have hγ_anti := interleaveSeq_antitone_nat ha_anti
  have hγ_neg := interleaveSeq_le_neg ha_anti
  let S₂ : ℝ := ∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 2
  let S₄ : ℝ := ∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 4
  let X : ℝ := S₂ ^ 2 / S₄
  have hS₂_pos : 0 < S₂ := by
    refine (summable_periodic_tail_sq (interleaveSeq a) r).tsum_pos (fun _ ↦ sq_nonneg _) 0 ?_
    simpa only [Nat.cast_zero, add_zero, interleaveSeq_natCast] using sq_pos_of_pos ha_pos
  have hS₄_pos : 0 < S₄ := tail_pow_four_pos_of_tail_sq_pos hS₂_pos
  have hS₄_le : S₄ ≤ (a (2 * r)) ^ 2 * S₂ := by
    simpa only [interleaveSeq_natCast] using tail_pow_four_le_head_sq_mul_tail_sq hγ_anti hγ_neg r
  have hX_pos : 0 < X := div_pos (sq_pos_of_pos hS₂_pos) hS₄_pos
  set m : ℕ := tailSampleBudget (interleaveSeq a) r with hm_def
  have hm_eq : m = Nat.floor (X / 2) := by
    rw [hm_def, tailSampleBudget_def]
    congr 1
    dsimp only [X, S₂, S₄]
    ring
  have h4r_le_m : 4 * r ≤ m := by
    rw [hm_eq]
    exact Nat.le_floor (by push_cast; change 4 * (r : ℝ) ≤ X / 2; linarith [hXr])
  refine ⟨h4r_le_m, ?_⟩
  have hm8 : 8 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_le_half : (m : ℝ) ≤ X / 2 := hm_eq ▸ Nat.floor_le (by positivity)
  have hhalf_lt : X / 2 < (m : ℝ) + 1 := hm_eq ▸ Nat.lt_floor_add_one _
  let δ : ℝ := X / 2 - (m : ℝ)
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
  have hX_eq : X = 2 * ((m : ℝ) + δ) := by dsimp only [δ]; ring
  have hint_ge := sq_periodicIntError_ge_of_tail hγ_anti hγ_neg r m hS₂_pos
  have h8m_int : 2 * S₂ * (1 - 1 / (m : ℝ) ^ 2) ≤
      8 * (m : ℝ) * (periodicIntError (interleaveSeq a) m) ^ 2 := by
    have hmd_pos : 0 < (m : ℝ) + δ := by linarith
    have halg : 8 * (m : ℝ) * ((S₄ / S₂) * (1 - (m : ℝ) * S₄ / S₂ ^ 2)) =
        2 * S₂ * (1 - δ ^ 2 / ((m : ℝ) + δ) ^ 2) := by
      have hS₂_ne : S₂ ≠ 0 := hS₂_pos.ne'
      have hS₄_ne : S₄ ≠ 0 := hS₄_pos.ne'
      have hS₄_expr : S₄ = S₂ ^ 2 / X := by dsimp only [X]; field_simp
      rw [hS₄_expr, hX_eq]
      field_simp
      ring
    have hδ_frac : δ ^ 2 / ((m : ℝ) + δ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      have hm_md : (m : ℝ) ^ 2 ≤ ((m : ℝ) + δ) ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_right hδ2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hm_pos) hm_md)
    calc 2 * S₂ * (1 - 1 / (m : ℝ) ^ 2)
        ≤ 2 * S₂ * (1 - δ ^ 2 / ((m : ℝ) + δ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8 * (m : ℝ) * ((S₄ / S₂) * (1 - (m : ℝ) * S₄ / S₂ ^ 2)) := halg.symm
      _ ≤ 8 * (m : ℝ) * (periodicIntError (interleaveSeq a) m) ^ 2 :=
          mul_le_mul_of_nonneg_left hint_ge (by positivity)
  have ha_head_ge : 2 * S₂ / (m : ℝ) ^ 2 ≤ (a (2 * r)) ^ 2 := by
    by_contra! hlt
    have hS₄_lt : S₄ < 2 * S₂ ^ 2 / (m : ℝ) ^ 2 :=
      hS₄_le.trans_lt ((mul_lt_mul_of_pos_right hlt hS₂_pos).trans_eq (by ring))
    have h1 : S₄ * (m : ℝ) ^ 2 < 2 * S₂ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hm_pos)).mp hS₄_lt
    have h2 : (m : ℝ) ^ 2 < 2 * X := by
      dsimp only [X]
      rw [mul_div_assoc', lt_div_iff₀ hS₄_pos]
      linarith
    have hm8_r : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    nlinarith [hX_eq, hδ_lt, hm8_r]
  let d : ℕ := m - 2 * r
  have hd_pos : 1 ≤ d := by omega
  have hsplit_sum := (summable_lp_two_nat_sq a (2 * r)).sum_add_tsum_nat_add d
  have htail_shift : (∑' i : ℕ, (a (2 * r + (i + d))) ^ 2) = ∑' k : ℕ, (a (m + k)) ^ 2 :=
    tsum_congr fun i ↦ by rw [show 2 * r + (i + d) = m + i by omega]
  have hrange_ge : (a (2 * r)) ^ 2 ≤ ∑ i ∈ Finset.range d, (a (2 * r + i)) ^ 2 := by
    simpa only [add_zero] using Finset.single_le_sum (f := fun i ↦ (a (2 * r + i)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hd_pos)
  have hsum_le : (∑' k : ℕ, (a (m + k)) ^ 2) ≤ 2 * S₂ * (1 - 1 / (m : ℝ) ^ 2) := by
    have hcomb : 2 * S₂ / (m : ℝ) ^ 2 + ∑' k : ℕ, (a (m + k)) ^ 2 ≤ 2 * S₂ :=
      (add_le_add (ha_head_ge.trans hrange_ge) htail_shift.ge).trans
        (hsplit_sum.trans_le (tsum_interleave_tail_le_two_mul ha_anti r))
    have halg2 : 2 * S₂ - 2 * S₂ / (m : ℝ) ^ 2 = 2 * S₂ * (1 - 1 / (m : ℝ) ^ 2) := by ring
    linarith
  have htot : (∑' k : ℕ, (a (m + k)) ^ 2) ≤
      8 * (m : ℝ) * (periodicSamplingNumber (interleaveSeq a) m) ^ 2 :=
    (hsum_le.trans h8m_int).trans <| mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (periodicIntError_nonneg _ m)
        (periodicIntError_le_periodicSamplingNumber _ m) 2) (by positivity)
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- For every antitone sequence `a ∈ ℓ²(ℕ; ℝ)`, the interleaved weight sequence
`interleaveSeq a ∈ ℓ²(ℤ; ℝ)` satisfies `a_n(H_γ, L_2) = a_n` for all `n : ℕ` and
`g_n(H_γ, L_2) ^ 2 ≥ (1 / (8 * n)) * ∑' k : ℕ, a_{n + k}(H_γ, L_2) ^ 2` for infinitely many
`n ≥ 1`. -/
theorem frequently_sq_periodicSamplingNumber_interleaveSeq_ge {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha_anti : Antitone a) :
    (∀ n : ℕ, periodicApproxNumber (interleaveSeq a) n = a n) ∧
      ∃ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧
          (1 / (8 * (n : ℝ))) *
            (∑' k : ℕ, (periodicApproxNumber (interleaveSeq a) (n + k)) ^ 2) ≤
            (periodicSamplingNumber (interleaveSeq a) n) ^ 2 := by
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := nonneg_of_lp_antitone ha_anti
  have happrox : ∀ n : ℕ, periodicApproxNumber (interleaveSeq a) n = a n :=
    periodicApproxNumber_interleaveSeq ha_nn ha_anti
  refine ⟨happrox, ?_⟩
  simp_rw [happrox]
  by_cases hzero : ∃ r₀ : ℕ, a (2 * r₀) = 0
  · obtain ⟨r₀, hr₀⟩ := hzero
    refine Filter.Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop (max 1 (2 * r₀))] with n hn
    refine ⟨(le_max_left 1 (2 * r₀)).trans hn, ?_⟩
    have hvanish (k : ℕ) : a (n + k) = 0 :=
      le_antisymm
        (hr₀ ▸ ha_anti ((le_max_right 1 (2 * r₀)).trans (hn.trans (Nat.le_add_right n k))))
        (ha_nn _)
    simp [hvanish, sq_nonneg]
  · push Not at hzero
    have ha_even_pos (r : ℕ) : 0 < a (2 * r) := lt_of_le_of_ne (ha_nn (2 * r)) (hzero r).symm
    let S₂ : ℕ → ℝ := fun r ↦ ∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 2
    let S₄ : ℕ → ℝ := fun r ↦ ∑' j : ℕ, (interleaveSeq a (r + j : ℤ)) ^ 4
    let X : ℕ → ℝ := fun r ↦ (S₂ r) ^ 2 / S₄ r
    by_cases hfreq : ∃ᶠ r : ℕ in Filter.atTop, X r ≤ 8 * (r : ℝ)
    · rw [Filter.frequently_atTop] at hfreq ⊢
      intro N
      obtain ⟨r, hrN, hrX⟩ := hfreq (max 1 N)
      have hr1 : 1 ≤ r := (le_max_left 1 N).trans hrN
      have hrN' : N ≤ 2 * r := by have := (le_max_right 1 N).trans hrN; omega
      refine ⟨2 * r, hrN', by omega, ?_⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have ha_sq_pos : 0 < (a (2 * r)) ^ 2 := sq_pos_of_pos (ha_even_pos r)
      have hS₂_pos : 0 < S₂ r := by
        refine (summable_periodic_tail_sq (interleaveSeq a) r).tsum_pos (fun _ ↦ sq_nonneg _) 0 ?_
        simpa only [Nat.cast_zero, add_zero, interleaveSeq_natCast] using ha_sq_pos
      have hS₄_pos : 0 < S₄ r := tail_pow_four_pos_of_tail_sq_pos hS₂_pos
      have hS₄_le : S₄ r ≤ (a (2 * r)) ^ 2 * S₂ r := by
        simpa only [interleaveSeq_natCast] using
          tail_pow_four_le_head_sq_mul_tail_sq (interleaveSeq_antitone_nat ha_anti)
            (interleaveSeq_le_neg ha_anti) r
      have hratio : S₂ r / (a (2 * r)) ^ 2 ≤ X r := by
        have h1 : (S₂ r) ^ 2 / ((a (2 * r)) ^ 2 * S₂ r) ≤ (S₂ r) ^ 2 / S₄ r :=
          div_le_div_of_nonneg_left (sq_nonneg _) hS₄_pos hS₄_le
        have h2 : S₂ r / (a (2 * r)) ^ 2 = (S₂ r) ^ 2 / ((a (2 * r)) ^ 2 * S₂ r) := by
          have hne : S₂ r ≠ 0 := hS₂_pos.ne'
          field_simp
        exact h2.trans_le h1
      have ha_ge : S₂ r / (8 * (r : ℝ)) ≤ (a (2 * r)) ^ 2 := by
        have h1 : S₂ r ≤ 8 * (r : ℝ) * (a (2 * r)) ^ 2 :=
          (div_le_iff₀ ha_sq_pos).mp (hratio.trans hrX)
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hpair := tsum_interleave_tail_le_two_mul ha_anti r
      have hstep : (1 / (8 * ((2 * r : ℕ) : ℝ))) * (∑' k : ℕ, (a (2 * r + k)) ^ 2) ≤
          S₂ r / (8 * (r : ℝ)) := by
        push_cast
        have hpos16 : (0 : ℝ) < 16 * (r : ℝ) := by positivity
        calc (1 / (8 * (2 * (r : ℝ)))) * (∑' k : ℕ, (a (2 * r + k)) ^ 2)
            = (1 / (16 * (r : ℝ))) * (∑' k : ℕ, (a (2 * r + k)) ^ 2) := by ring
          _ ≤ (1 / (16 * (r : ℝ))) * (2 * S₂ r) :=
              mul_le_mul_of_nonneg_left hpair (by positivity)
          _ = S₂ r / (8 * (r : ℝ)) := by field_simp; ring
      have hgs : (a (2 * r)) ^ 2 ≤ (periodicSamplingNumber (interleaveSeq a) (2 * r)) ^ 2 := by
        rw [← happrox (2 * r)]
        exact pow_le_pow_left₀ (periodicApproxNumber_nonneg _ _)
          (periodicApproxNumber_le_periodicSamplingNumber _ _) 2
      exact (hstep.trans ha_ge).trans hgs
    · rw [Filter.not_frequently] at hfreq
      push Not at hfreq
      obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hfreq
      rw [Filter.frequently_atTop]
      intro N
      let r : ℕ := max 2 (max R₀ N)
      have hr2 : 2 ≤ r := le_max_left _ _
      have hrR₀ : R₀ ≤ r := (le_max_left R₀ N).trans (le_max_right _ _)
      have hrN : N ≤ r := (le_max_right R₀ N).trans (le_max_right _ _)
      obtain ⟨h4r, hbound⟩ := sq_periodicSamplingNumber_interleaveSeq_ge_of_gt ha_anti hr2
        (ha_even_pos r) (hR₀ r hrR₀)
      exact ⟨tailSampleBudget (interleaveSeq a) r, by omega, by omega, hbound⟩

/-- Existential formulation of `frequently_sq_periodicSamplingNumber_interleaveSeq_ge`: for every
antitone sequence `a ∈ ℓ²(ℕ; ℝ)`, there exists `γ ∈ ℓ²(ℤ; ℝ)` such that `a_n(H_γ, L_2) = a_n` for
all `n : ℕ` and `g_n(H_γ, L_2) ^ 2 ≥ (1 / (8 * n)) * ∑' k : ℕ, a_{n + k}(H_γ, L_2) ^ 2` for
infinitely many `n ≥ 1`. -/
theorem exists_periodicSobolev_frequently_sq_samplingNumber_ge {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha_anti : Antitone a) :
    ∃ γ : lp (fun _ : ℤ ↦ ℝ) 2,
      (∀ n : ℕ, periodicApproxNumber γ n = a n) ∧
        ∃ᶠ n : ℕ in Filter.atTop,
          1 ≤ n ∧
            (1 / (8 * (n : ℝ))) * (∑' k : ℕ, (periodicApproxNumber γ (n + k)) ^ 2) ≤
              (periodicSamplingNumber γ n) ^ 2 :=
  ⟨interleaveSeq a, frequently_sq_periodicSamplingNumber_interleaveSeq_ge ha_anti⟩

/-! ### 5. Eventual lower bounds under dyadic regularity -/

private lemma tailSampleBudget_lower_and_double_of_doubling {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ_anti : Antitone (fun k : ℕ ↦ γ k))
    (hγ_neg : ∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ)))
    (hγ_pos : ∀ k : ℕ, 1 ≤ k → 0 < γ (k : ℤ))
    {b : ℝ} (hb : 0 < b) (hb_reg : ∀ k : ℕ, 1 ≤ k → b * γ k ≤ γ (2 * (k : ℤ)))
    {r : ℕ} (hr : max 1 (Nat.ceil (4 / b ^ 2)) ≤ r) :
    (1 ≤ tailSampleBudget γ r ∧ b ^ 2 * (r : ℝ) / 4 ≤ (tailSampleBudget γ r : ℝ)) ∧
      (tailSampleBudget γ (2 * r) : ℝ) ≤ (2 / b ^ 4) * (tailSampleBudget γ r : ℝ) := by
  have hγ_nn : ∀ z : ℤ, 0 ≤ γ z := nonneg_int_of_antitone_le_neg hγ_anti hγ_neg
  let r₀ : ℕ := max 1 (Nat.ceil (4 / b ^ 2))
  have hr1 : 1 ≤ r := (le_max_left 1 _).trans hr
  have hr₀_bound : 4 ≤ b ^ 2 * (r₀ : ℝ) := by
    have hceil : 4 / b ^ 2 ≤ (Nat.ceil (4 / b ^ 2) : ℝ) := Nat.le_ceil _
    have hr₀_ceil : (Nat.ceil (4 / b ^ 2) : ℝ) ≤ r₀ :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (4 / b ^ 2)))
    have h1 : 4 ≤ (r₀ : ℝ) * b ^ 2 := (div_le_iff₀ (sq_pos_of_pos hb)).mp (hceil.trans hr₀_ceil)
    linarith
  let S₂ : ℕ → ℝ := fun u ↦ ∑' j : ℕ, (γ (u + j : ℤ)) ^ 2
  let S₄ : ℕ → ℝ := fun u ↦ ∑' j : ℕ, (γ (u + j : ℤ)) ^ 4
  have hS₂_pos : 0 < S₂ r := by
    refine (summable_periodic_tail_sq γ r).tsum_pos (fun _ ↦ sq_nonneg _) 0 ?_
    simpa only [Nat.cast_zero, add_zero] using sq_pos_of_pos (hγ_pos r hr1)
  have hS₄_pos : 0 < S₄ r := tail_pow_four_pos_of_tail_sq_pos hS₂_pos
  have hbudget_ge_aux : b ^ 2 * (r : ℝ) / 2 - 1 < (tailSampleBudget γ r : ℝ) := by
    have hsplit := (summable_periodic_tail_sq γ r).sum_add_tsum_nat_add r
    have hsum_nn : 0 ≤ ∑' i : ℕ, (γ (r + (i + r : ℕ) : ℤ)) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    have hrange_ge : (r : ℝ) * (γ (2 * (r : ℤ))) ^ 2 ≤
        ∑ j ∈ Finset.range r, (γ (r + j : ℤ)) ^ 2 := by
      have hpt (j : ℕ) (hj : j ∈ Finset.range r) :
          (γ (2 * (r : ℤ))) ^ 2 ≤ (γ (r + j : ℤ)) ^ 2 := by
        have hj_lt : j < r := Finset.mem_range.mp hj
        have hc1 : (2 * (r : ℤ)) = ((2 * r : ℕ) : ℤ) := by push_cast; rfl
        have hc2 : (r + j : ℤ) = ((r + j : ℕ) : ℤ) := by push_cast; rfl
        rw [hc1, hc2]
        exact pow_le_pow_left₀ (hγ_nn _) (hγ_anti (by omega)) 2
      calc (r : ℝ) * (γ (2 * (r : ℤ))) ^ 2
          = ∑ _j ∈ Finset.range r, (γ (2 * (r : ℤ))) ^ 2 := by simp
        _ ≤ ∑ j ∈ Finset.range r, (γ (r + j : ℤ)) ^ 2 := Finset.sum_le_sum hpt
    have hS₂_ge : (r : ℝ) * (b ^ 2 * (γ (r : ℤ)) ^ 2) ≤ S₂ r := by
      have hb_sq : b ^ 2 * (γ (r : ℤ)) ^ 2 ≤ (γ (2 * (r : ℤ))) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hb.le (hγ_nn r)) (hb_reg r hr1) 2
      have hS₂_sum : (∑ j ∈ Finset.range r, (γ (r + j : ℤ)) ^ 2) ≤ S₂ r := by
        dsimp only [S₂]; linarith [hsplit, hsum_nn]
      exact ((mul_le_mul_of_nonneg_left hb_sq (Nat.cast_nonneg r)).trans hrange_ge).trans hS₂_sum
    have hS₄_le := tail_pow_four_le_head_sq_mul_tail_sq hγ_anti hγ_neg r
    have hγr_sq_pos : 0 < (γ (r : ℤ)) ^ 2 := sq_pos_of_pos (hγ_pos r hr1)
    have hquot_ge : b ^ 2 * (r : ℝ) / 2 ≤ (S₂ r) ^ 2 / (2 * S₄ r) := by
      have h2 : (S₂ r) ^ 2 / (2 * ((γ (r : ℤ)) ^ 2 * S₂ r)) ≤ (S₂ r) ^ 2 / (2 * S₄ r) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos zero_lt_two hS₄_pos)
          (mul_le_mul_of_nonneg_left hS₄_le zero_le_two)
      have h3 : S₂ r / (2 * (γ (r : ℤ)) ^ 2) = (S₂ r) ^ 2 / (2 * ((γ (r : ℤ)) ^ 2 * S₂ r)) := by
        have hne : S₂ r ≠ 0 := hS₂_pos.ne'; field_simp
      have h0 : b ^ 2 * (r : ℝ) / 2 ≤ S₂ r / (2 * (γ (r : ℤ)) ^ 2) := by
        rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
      exact h0.trans (h3.trans_le h2)
    have hlt : (S₂ r) ^ 2 / (2 * S₄ r) < (tailSampleBudget γ r : ℝ) + 1 := by
      rw [tailSampleBudget_def]; exact Nat.lt_floor_add_one _
    linarith
  have hbr : 4 ≤ b ^ 2 * (r : ℝ) :=
    hr₀_bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (sq_nonneg b))
  have hge4 : b ^ 2 * (r : ℝ) / 4 < (tailSampleBudget γ r : ℝ) := by linarith
  have h1 : (1 : ℝ) < (tailSampleBudget γ r : ℝ) := by linarith
  have hm1 : 1 ≤ tailSampleBudget γ r := by exact_mod_cast h1.le
  refine ⟨⟨hm1, hge4.le⟩, ?_⟩
  have hS₄_2r_pos : 0 < S₄ (2 * r) := by
    refine tail_pow_four_pos_of_tail_sq_pos ?_
    refine (summable_periodic_tail_sq γ (2 * r)).tsum_pos (fun _ ↦ sq_nonneg _) 0 ?_
    simpa only [Nat.cast_zero, add_zero] using sq_pos_of_pos (hγ_pos (2 * r) (by omega))
  have hS₂_mono : S₂ (2 * r) ≤ S₂ r := by
    have hsplit := (summable_periodic_tail_sq γ r).sum_add_tsum_nat_add r
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r, (γ (r + j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hshift : (∑' i : ℕ, (γ (r + (i + r : ℕ) : ℤ)) ^ 2) = S₂ (2 * r) :=
      tsum_congr fun i ↦ by
        have hc : (r + (i + r : ℕ) : ℤ) = ((2 * r : ℕ) + i : ℤ) := by push_cast; ring
        rw [hc]
    dsimp only [S₂]
    linarith
  have hS₄_double : b ^ 4 * S₄ r ≤ S₄ (2 * r) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum_of_inj (fun j : ℕ ↦ 2 * j)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun _ _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_periodic_tail_pow_four γ r).mul_left (b ^ 4))
      (summable_periodic_tail_pow_four γ (2 * r))
    have hc1 : (r + j : ℤ) = ((r + j : ℕ) : ℤ) := by push_cast; rfl
    have hc2 : ((2 * r : ℕ) + ((2 * j : ℕ) : ℤ)) = 2 * (((r + j : ℕ) : ℤ)) := by push_cast; ring
    rw [hc1, hc2]
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hb.le (hγ_nn _))
      (hb_reg (r + j) (by omega)) 4
  have hfloor_le : (tailSampleBudget γ (2 * r) : ℝ) ≤ (S₂ (2 * r)) ^ 2 / (2 * S₄ (2 * r)) :=
    Nat.floor_le (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hS₄_2r_pos.le))
  have hlt_m : (S₂ r) ^ 2 / (2 * S₄ r) ≤ 2 * (tailSampleBudget γ r : ℝ) := by
    have hlt : (S₂ r) ^ 2 / (2 * S₄ r) < (tailSampleBudget γ r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1_r : (1 : ℝ) ≤ tailSampleBudget γ r := Nat.one_le_cast.mpr hm1
    linarith
  have hb4_pos : 0 < b ^ 4 := pow_pos hb 4
  calc (tailSampleBudget γ (2 * r) : ℝ)
      ≤ (S₂ (2 * r)) ^ 2 / (2 * S₄ (2 * r)) := hfloor_le
    _ ≤ (S₂ r) ^ 2 / (2 * S₄ (2 * r)) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ sq_nonneg _) hS₂_mono 2)
          (mul_nonneg zero_le_two hS₄_2r_pos.le)
    _ ≤ (S₂ r) ^ 2 / (2 * (b ^ 4 * S₄ r)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos zero_lt_two (mul_pos hb4_pos hS₄_pos))
          (mul_le_mul_of_nonneg_left hS₄_double zero_le_two)
    _ = (1 / b ^ 4) * ((S₂ r) ^ 2 / (2 * S₄ r)) := by ring
    _ ≤ (1 / b ^ 4) * (2 * (tailSampleBudget γ r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlt_m (by positivity)
    _ = (2 / b ^ 4) * (tailSampleBudget γ r : ℝ) := by ring

/-- Under the dyadic regularity condition `b * γ k ≤ γ (2 * k)` (`b > 0`, `k ≥ 1`), any
`γ ∈ ℓ²(ℤ; ℝ)` that is antitone on `ℕ` with `γ k ≤ γ (-k)` for `k ≥ 1` satisfies
`e_n(H_γ, INT) ^ 2 ≽ (1 / n) * ∑' j : ℕ, (γ (n + j)) ^ 2`. -/
theorem asympGe_sq_periodicIntError_of_doubling {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ_anti : Antitone (fun k : ℕ ↦ γ k))
    (hγ_neg : ∀ k : ℕ, 1 ≤ k → γ k ≤ γ (-(k : ℤ)))
    {b : ℝ} (hb : 0 < b) (hb_reg : ∀ k : ℕ, 1 ≤ k → b * γ k ≤ γ (2 * (k : ℤ))) :
    asympGe (fun n ↦ (periodicIntError γ n) ^ 2)
      (fun n ↦ (1 / (n : ℝ)) * ∑' j : ℕ, (γ (n + j : ℤ)) ^ 2) := by
  classical
  have hγ_nn : ∀ z : ℤ, 0 ≤ γ z := nonneg_int_of_antitone_le_neg hγ_anti hγ_neg
  rw [asympGe_def, asympLe_def]
  by_cases hzero : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ γ (k₀ : ℤ) = 0
  · obtain ⟨k₀, _hk₀, hγk₀⟩ := hzero
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop k₀] with n hn
    have hvanish (j : ℕ) : γ (n + j : ℤ) = 0 := by
      have hcast : (n + j : ℤ) = ((n + j : ℕ) : ℤ) := by push_cast; rfl
      exact le_antisymm (hγk₀ ▸ hcast ▸ hγ_anti (hn.trans (Nat.le_add_right n j))) (hγ_nn _)
    simp [hvanish, sq_nonneg]
  · push Not at hzero
    have hγ_pos (k : ℕ) (hk : 1 ≤ k) : 0 < γ (k : ℤ) :=
      lt_of_le_of_ne (hγ_nn k) (hzero k hk).symm
    let r₀ : ℕ := max 1 (Nat.ceil (4 / b ^ 2))
    have hr₀_bound : 4 ≤ b ^ 2 * (r₀ : ℝ) := by
      have hceil : 4 / b ^ 2 ≤ (Nat.ceil (4 / b ^ 2) : ℝ) := Nat.le_ceil _
      have hr₀_ceil : (Nat.ceil (4 / b ^ 2) : ℝ) ≤ r₀ :=
        Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (4 / b ^ 2)))
      have h1 : 4 ≤ (r₀ : ℝ) * b ^ 2 := (div_le_iff₀ (sq_pos_of_pos hb)).mp (hceil.trans hr₀_ceil)
      linarith
    let D : ℕ := max 1 (Nat.ceil (2 / b ^ 4))
    have hD1 : 1 ≤ D := le_max_left _ _
    have hD_ge : 2 / b ^ 4 ≤ (D : ℝ) :=
      (Nat.le_ceil (2 / b ^ 4)).trans (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (2 / b ^ 4))))
    let t : ℕ := Nat.ceil (4 * (D : ℝ) / b ^ 2)
    have ht_pow : 4 * (D : ℝ) / b ^ 2 ≤ ((2 ^ t : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr Nat.lt_two_pow_self.le)
    have hiter_reg : ∀ (s j : ℕ), 1 ≤ j → b ^ s * γ (j : ℤ) ≤ γ ((2 ^ s * j : ℕ) : ℤ) := by
      intro s
      induction s with
      | zero => intro j _; simp
      | succ s ih =>
        intro j hj
        have hsj : 1 ≤ 2 ^ s * j := Nat.mul_pos (Nat.two_pow_pos s) hj
        have hc : (2 * ((2 ^ s * j : ℕ) : ℤ)) = ((2 ^ (s + 1) * j : ℕ) : ℤ) := by push_cast; ring
        calc b ^ (s + 1) * γ (j : ℤ)
            = b * (b ^ s * γ (j : ℤ)) := by ring
          _ ≤ b * γ ((2 ^ s * j : ℕ) : ℤ) := mul_le_mul_of_nonneg_left (ih j hj) hb.le
          _ ≤ γ (2 * ((2 ^ s * j : ℕ) : ℤ)) := hb_reg (2 ^ s * j) hsj
          _ = γ ((2 ^ (s + 1) * j : ℕ) : ℤ) := by rw [hc]
    let N₀ : ℕ := max 1 (tailSampleBudget γ r₀)
    have hC_pos : 0 < 8 * (D : ℝ) / b ^ (2 * t) := by positivity
    refine ⟨8 * (D : ℝ) / b ^ (2 * t), hC_pos, ?_⟩
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn_r₀ : tailSampleBudget γ r₀ ≤ n := (le_max_right 1 _).trans hn
    have hex_k : ∃ k : ℕ, n ≤ tailSampleBudget γ (2 ^ k * r₀) := by
      refine ⟨n, ?_⟩
      have hk_r₀ : r₀ ≤ 2 ^ n * r₀ := Nat.le_mul_of_pos_left r₀ (Nat.two_pow_pos n)
      obtain ⟨⟨_, hlow⟩, _⟩ :=
        tailSampleBudget_lower_and_double_of_doubling hγ_anti hγ_neg hγ_pos hb hb_reg hk_r₀
      have hpow_ge : (n : ℝ) ≤ b ^ 2 * ((2 ^ n * r₀ : ℕ) : ℝ) / 4 := by
        have h2n : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr Nat.lt_two_pow_self.le
        have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        push_cast at h2n ⊢
        nlinarith [hr₀_bound]
      exact_mod_cast hpow_ge.trans hlow
    let k : ℕ := Nat.find hex_k
    let r : ℕ := 2 ^ k * r₀
    have hr_ge_r₀ : r₀ ≤ r := Nat.le_mul_of_pos_left r₀ (Nat.two_pow_pos k)
    have hn_le_mr : n ≤ tailSampleBudget γ r := Nat.find_spec hex_k
    have hmr_le_Dn : (tailSampleBudget γ r : ℝ) ≤ (D : ℝ) * (n : ℝ) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · have hr_eq : r = r₀ := by simp [r, hk0]
        rw [hr_eq]
        have h1 : (tailSampleBudget γ r₀ : ℝ) ≤ n := Nat.cast_le.mpr hn_r₀
        have hD1_r : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD1
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      · let m_prev : ℕ := k - 1
        have hk_succ : k = m_prev + 1 := by omega
        have hprev_lt : tailSampleBudget γ (2 ^ m_prev * r₀) < n :=
          not_le.mp (Nat.find_min hex_k (by omega))
        have hprev_le : (tailSampleBudget γ (2 ^ m_prev * r₀) : ℝ) ≤ n :=
          Nat.cast_le.mpr hprev_lt.le
        have hr_double : r = 2 * (2 ^ m_prev * r₀) := by
          dsimp only [r]; rw [hk_succ, pow_succ']; ring
        have hprev_r₀ : r₀ ≤ 2 ^ m_prev * r₀ :=
          Nat.le_mul_of_pos_left r₀ (Nat.two_pow_pos m_prev)
        obtain ⟨_, hdbl⟩ :=
          tailSampleBudget_lower_and_double_of_doubling hγ_anti hγ_neg hγ_pos hb hb_reg hprev_r₀
        rw [hr_double]
        exact hdbl.trans (mul_le_mul hD_ge hprev_le (Nat.cast_nonneg _) (by positivity))
    obtain ⟨⟨_, hlow_r⟩, _⟩ :=
      tailSampleBudget_lower_and_double_of_doubling hγ_anti hγ_neg hγ_pos hb hb_reg hr_ge_r₀
    have hr_le_pow : r ≤ 2 ^ t * n := by
      have hr_real : (r : ℝ) ≤ (4 * (D : ℝ) / b ^ 2) * (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hb)]
        linarith
      have hr_real2 : (r : ℝ) ≤ ((2 ^ t * n : ℕ) : ℝ) := by
        push_cast
        exact hr_real.trans (mul_le_mul_of_nonneg_right (by simpa using ht_pow) (Nat.cast_nonneg n))
      exact Nat.cast_le.mp hr_real2
    let φ : ℕ → ℕ := fun i ↦ 2 ^ t * (n + i) - r
    have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
      dsimp only [φ] at h
      have h1 : r ≤ 2 ^ t * (n + i₁) :=
        hr_le_pow.trans (Nat.mul_le_mul_left (2 ^ t) (Nat.le_add_right n i₁))
      have h2 : r ≤ 2 ^ t * (n + i₂) :=
        hr_le_pow.trans (Nat.mul_le_mul_left (2 ^ t) (Nat.le_add_right n i₂))
      have heq : 2 ^ t * (n + i₁) = 2 ^ t * (n + i₂) := by omega
      have hni := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) heq
      omega
    have htail_ge :
        b ^ (2 * t) * (∑' i : ℕ, (γ (n + i : ℤ)) ^ 2) ≤ ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum_of_inj φ hφ_inj (fun _ _ ↦ sq_nonneg _) (fun i ↦ ?_)
        ((summable_periodic_tail_sq γ n).mul_left (b ^ (2 * t)))
        (summable_periodic_tail_sq γ r)
      have hr_le_i : r ≤ 2 ^ t * (n + i) :=
        hr_le_pow.trans (Nat.mul_le_mul_left (2 ^ t) (Nat.le_add_right n i))
      have hrφ : (r + φ i : ℤ) = ((2 ^ t * (n + i) : ℕ) : ℤ) := by dsimp only [φ]; omega
      have hc_ni : (n + i : ℤ) = ((n + i : ℕ) : ℤ) := by push_cast; rfl
      rw [hrφ, hc_ni]
      have hsq := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hb.le t) (hγ_nn _))
        (hiter_reg t (n + i) (by omega)) 2
      simpa only [mul_pow, ← pow_mul, mul_comm t 2] using hsq
    have herr_mono : (periodicIntError γ (tailSampleBudget γ r)) ^ 2 ≤ (periodicIntError γ n) ^ 2 :=
      pow_le_pow_left₀ (periodicIntError_nonneg γ _) (antitone_periodicIntError γ hn_le_mr) 2
    have h4m_le : 4 * ((tailSampleBudget γ r : ℝ) + 1) ≤ 8 * (D : ℝ) * (n : ℝ) := by
      have hD1_r : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD1
      have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
      nlinarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD1
    have hlow_err :
        (b ^ (2 * t) / (8 * (D : ℝ))) * ((1 / (n : ℝ)) * ∑' i : ℕ, (γ (n + i : ℤ)) ^ 2) ≤
          (periodicIntError γ n) ^ 2 := by
      calc (b ^ (2 * t) / (8 * (D : ℝ))) * ((1 / (n : ℝ)) * ∑' i : ℕ, (γ (n + i : ℤ)) ^ 2)
          = (1 / (8 * (D : ℝ) * (n : ℝ))) *
              (b ^ (2 * t) * ∑' i : ℕ, (γ (n + i : ℤ)) ^ 2) := by ring
        _ ≤ (1 / (8 * (D : ℝ) * (n : ℝ))) * ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2 :=
            mul_le_mul_of_nonneg_left htail_ge (by positivity)
        _ ≤ (1 / (4 * ((tailSampleBudget γ r : ℝ) + 1))) * ∑' j : ℕ, (γ (r + j : ℤ)) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left zero_le_one (by positivity) h4m_le)
              (tsum_nonneg fun _ ↦ sq_nonneg _)
        _ ≤ (periodicIntError γ (tailSampleBudget γ r)) ^ 2 :=
            sq_periodicIntError_tailSampleBudget_ge hγ_anti hγ_neg r
        _ ≤ (periodicIntError γ n) ^ 2 := herr_mono
    have hb2t_pos : 0 < b ^ (2 * t) := pow_pos hb (2 * t)
    calc (1 / (n : ℝ)) * (∑' j : ℕ, (γ (n + j : ℤ)) ^ 2)
        = (8 * (D : ℝ) / b ^ (2 * t)) *
            ((b ^ (2 * t) / (8 * (D : ℝ))) * ((1 / (n : ℝ)) * ∑' i : ℕ, (γ (n + i : ℤ)) ^ 2)) := by
          field_simp
      _ ≤ (8 * (D : ℝ) / b ^ (2 * t)) * (periodicIntError γ n) ^ 2 :=
          mul_le_mul_of_nonneg_left hlow_err hC_pos.le

/-- For every antitone sequence `a ∈ ℓ²(ℕ; ℝ)` satisfying `b * a n ≤ a (2 * n)` (`b > 0`), the
interleaved sequence `γ = interleaveSeq a` satisfies `a_n(H_γ, L_2) = a_n`,
`e_n(H_γ, INT) ^ 2 ≤ g_n(H_γ, L_2) ^ 2`, and
`e_n(H_γ, INT) ^ 2 ≽ (1 / n) * ∑' k : ℕ, a_{n + k}(H_γ, L_2) ^ 2`. -/
theorem asympGe_sq_periodicIntError_interleaveSeq {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha_anti : Antitone a) {b : ℝ} (hb : 0 < b) (ha_reg : ∀ n : ℕ, b * a n ≤ a (2 * n)) :
    (∀ n : ℕ, periodicApproxNumber (interleaveSeq a) n = a n) ∧
      (∀ n : ℕ, (periodicIntError (interleaveSeq a) n) ^ 2 ≤
        (periodicSamplingNumber (interleaveSeq a) n) ^ 2) ∧
      asympGe (fun n ↦ (periodicIntError (interleaveSeq a) n) ^ 2)
        (fun n ↦ (1 / (n : ℝ)) *
          ∑' k : ℕ, (periodicApproxNumber (interleaveSeq a) (n + k)) ^ 2) := by
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := nonneg_of_lp_antitone ha_anti
  have happrox : ∀ n : ℕ, periodicApproxNumber (interleaveSeq a) n = a n :=
    periodicApproxNumber_interleaveSeq ha_nn ha_anti
  refine ⟨happrox, fun n ↦ pow_le_pow_left₀ (periodicIntError_nonneg _ n)
    (periodicIntError_le_periodicSamplingNumber _ n) 2, ?_⟩
  simp_rw [happrox]
  have hγ_reg (k : ℕ) (_hk : 1 ≤ k) :
      b * interleaveSeq a k ≤ interleaveSeq a (2 * (k : ℤ)) := by
    have hc : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; rfl
    rw [interleaveSeq_natCast, hc, interleaveSeq_natCast]
    exact ha_reg (2 * k)
  have hbase := asympGe_sq_periodicIntError_of_doubling (interleaveSeq_antitone_nat ha_anti)
    (interleaveSeq_le_neg ha_anti) hb hγ_reg
  refine hbase.trans ?_
  rw [asympGe_def, asympLe_def]
  refine ⟨1 / b ^ 2, by positivity, Eventually.of_forall fun n ↦ ?_⟩
  have htail_le : (∑' k : ℕ, (a (n + k)) ^ 2) ≤
      (1 / b ^ 2) * ∑' j : ℕ, (interleaveSeq a (n + j : ℤ)) ^ 2 := by
    rw [← tsum_mul_left]
    refine (summable_lp_two_nat_sq a n).tsum_le_tsum (fun k ↦ ?_)
      ((summable_periodic_tail_sq (interleaveSeq a) n).mul_left (1 / b ^ 2))
    have hc : (n + k : ℤ) = ((n + k : ℕ) : ℤ) := by push_cast; rfl
    rw [hc, interleaveSeq_natCast]
    have hsq := pow_le_pow_left₀ (mul_nonneg hb.le (ha_nn (n + k))) (ha_reg (n + k)) 2
    rw [mul_pow] at hsq
    have hdiv : (a (n + k)) ^ 2 ≤ (a (2 * (n + k))) ^ 2 / b ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by linarith)
    simpa only [one_div_mul_eq_div] using hdiv
  calc (1 / (n : ℝ)) * (∑' k : ℕ, (a (n + k)) ^ 2)
      ≤ (1 / (n : ℝ)) * ((1 / b ^ 2) * ∑' j : ℕ, (interleaveSeq a (n + j : ℤ)) ^ 2) :=
        mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = (1 / b ^ 2) * ((1 / (n : ℝ)) * ∑' j : ℕ, (interleaveSeq a (n + j : ℤ)) ^ 2) := by ring

end Papers.arxiv_2108_11853
