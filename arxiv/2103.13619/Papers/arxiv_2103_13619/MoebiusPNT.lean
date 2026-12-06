module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroFree
import Papers.arxiv_2103_13619.TotientFareyCounting
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Cesàro Möbius Perron Representation and Vinogradov Reciprocal Zeta Bound

This module develops the analytic number theory infrastructure for the Prime Number Theorem
for the Möbius function $\mu$ via the Cesàro-smoothed summatory function
`Papers.arxiv_2103_13619.moebiusCesaro` and the holomorphic continuation
`Papers.arxiv_2103_13619.invZeta` of $1 / \zeta(s)$ across $s = 1$:

1. **Cesàro Möbius sum and holomorphic continuation of $1/\zeta$**:
   `Papers.arxiv_2103_13619.moebiusCesaro`, `Papers.arxiv_2103_13619.invZeta`,
   `Papers.arxiv_2103_13619.invZeta_eq_inv_riemannZeta`,
   `Papers.arxiv_2103_13619.riemannZeta₁_ne_zero_of_riemannZeta_ne_zero`,
   `Papers.arxiv_2103_13619.differentiableAt_invZeta`, and the Dirichlet series bound
   `Papers.arxiv_2103_13619.norm_invZeta_le_of_one_lt_re` on $\mathrm{Re}(s) > 1$.
2. **Vinogradov zero-free region and reciprocal bound**:
   Borel–Carathéodory on zero-free disks combined with Euler–Maclaurin strip estimates to prove
   `Papers.arxiv_2103_13619.exists_vinogradov_invZeta_log_bound`.
3. **Cesàro Perron integral representation and tail/growth estimates**:
   `Papers.arxiv_2103_13619.moebiusCesaro_eq_vertical_integral` on $\mathrm{Re}(s) = \sigma > 1$,
   together with `Papers.arxiv_2103_13619.one_add_sq_le_norm_mul_add_one`,
   `Papers.arxiv_2103_13619.norm_integral_le_Icc_add_tails`, and
   `Papers.arxiv_2103_13619.eventually_one_add_pow_le_exp_rpow`.

## Main declarations

- `Papers.arxiv_2103_13619.moebiusCesaro`,
  `Papers.arxiv_2103_13619.moebiusCesaro_def`
- `Papers.arxiv_2103_13619.invZeta`,
  `Papers.arxiv_2103_13619.invZeta_def`,
  `Papers.arxiv_2103_13619.invZeta_eq_inv_riemannZeta`,
  `Papers.arxiv_2103_13619.riemannZeta₁_ne_zero_of_riemannZeta_ne_zero`,
  `Papers.arxiv_2103_13619.differentiableAt_invZeta`,
  `Papers.arxiv_2103_13619.norm_invZeta_le_of_one_lt_re`
- `Papers.arxiv_2103_13619.one_add_sq_le_norm_mul_add_one`,
  `Papers.arxiv_2103_13619.exists_vinogradov_invZeta_log_bound`
- `Papers.arxiv_2103_13619.moebiusCesaro_eq_vertical_integral`,
  `Papers.arxiv_2103_13619.norm_integral_le_Icc_add_tails`,
  `Papers.arxiv_2103_13619.eventually_one_add_pow_le_exp_rpow`

## Source correspondence

- `BalancedWords4.tex`, Section 3 (`BalancedWords4.tex:463-475`, analytic
  preliminaries supporting the Prime Number Theorem for $\sum_{k \le x} \mu(k)$ and
  Niederreiter's uniform estimate Eq. (11) / Eq. (12) in the companion module).

## Formalization Notes

None.
-/

public section

open scoped ArithmeticFunction.Moebius Topology

namespace Papers.arxiv_2103_13619

section AnalyticMoebius

open Complex Real Filter Finset MeasureTheory Metric Set

/-- The Cesàro-smoothed Möbius sum $M_1(x) = \sum_{1 \le k \le \lfloor x \rfloor} (x - k) \mu(k)$
(PNT helper for Section 3, `BalancedWords4.tex:463-475`; distinct from the totient Cesàro sum
of Lemma 6 at `BalancedWords4.tex:309-315`). -/
@[expose, nolint defsWithUnderscore] noncomputable def moebiusCesaro (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - (k : ℝ)) * (μ k : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.moebiusCesaro`. -/
lemma moebiusCesaro_def (x : ℝ) :
    moebiusCesaro x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - (k : ℝ)) * (μ k : ℝ) := rfl

/-- Holomorphic extension of `s ↦ (riemannZeta s)⁻¹` across `s = 1`, defined as
`(s - 1) / riemannZeta₁ s`. -/
@[expose, nolint defsWithUnderscore] noncomputable def invZeta (s : ℂ) : ℂ :=
  (s - 1) / riemannZeta₁ s

/-- Definitional unfolding of `Papers.arxiv_2103_13619.invZeta`. -/
lemma invZeta_def (s : ℂ) : invZeta s = (s - 1) / riemannZeta₁ s := rfl

/-- Away from `s = 1`, `Papers.arxiv_2103_13619.invZeta s` equals `(riemannZeta s)⁻¹`. -/
theorem invZeta_eq_inv_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    invZeta s = (riemannZeta s)⁻¹ := by
  rw [invZeta, riemannZeta_eq_inv_sub_mul hs, mul_inv, inv_inv, div_eq_mul_inv]

/-- `riemannZeta₁ s` is nonzero whenever `s = 1` or `riemannZeta s ≠ 0`. -/
theorem riemannZeta₁_ne_zero_of_riemannZeta_ne_zero {s : ℂ}
    (hs : s = 1 ∨ riemannZeta s ≠ 0) : riemannZeta₁ s ≠ 0 := by
  rcases hs with rfl | hne
  · rw [riemannZeta₁_one]; exact one_ne_zero
  · intro h0
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, riemannZeta₁_one] at h0; exact one_ne_zero h0
    have := riemannZeta_eq_inv_sub_mul hs1
    rw [h0, mul_zero] at this
    exact hne this

/-- `Papers.arxiv_2103_13619.invZeta` is complex-differentiable wherever
`riemannZeta₁ s ≠ 0`. -/
theorem differentiableAt_invZeta {s : ℂ} (hζ : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ invZeta s :=
  (differentiableAt_id.sub (differentiableAt_const 1)).div
    (differentiable_riemannZeta₁ s) hζ

/-- On the half-plane `1 < s.re`, `‖invZeta s‖ ≤ 1 + 1 / (s.re - 1)` via the Dirichlet series
for `μ`. -/
theorem norm_invZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖invZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  rw [invZeta_eq_inv_riemannZeta hs1]
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
  have hinv : (riemannZeta s)⁻¹ = LSeries (fun n : ℕ ↦ (μ n : ℂ)) s :=
    (eq_inv_of_mul_eq_one_right (by simpa [ArithmeticFunction.intCoe_apply] using hmul)).symm
  rw [hinv, LSeries]
  have hsumm : LSeriesSummable (fun n : ℕ ↦ (μ n : ℂ)) s := by
    simpa [ArithmeticFunction.intCoe_apply] using
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hsumm_re : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ s.re := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr hs
  have hterm : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ ↦ (μ k : ℂ)) s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ s.re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_intCast, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      have hμ : |(μ n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      exact div_le_div_of_nonneg_right hμ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hre_ne : (s.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hre_eq : ∑' n : ℕ, ((1 : ℝ) / (n : ℝ) ^ s.re) = (riemannZeta (s.re : ℂ)).re := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.re_tsum]
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Complex.zero_cpow hre_ne, Real.zero_rpow (by linarith : s.re ≠ 0)]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    · have h1 := (LSeriesSummable_one_iff (s := (s.re : ℂ))).mpr (by simpa using hs)
      refine h1.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, Complex.zero_cpow hre_ne]
      · simp [LSeries.term_of_ne_zero hn]
  calc ‖∑' n : ℕ, LSeries.term (fun k : ℕ ↦ (μ k : ℂ)) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ ↦ (μ k : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s.re := hsumm.norm.tsum_le_tsum hterm hsumm_re
    _ = (riemannZeta (s.re : ℂ)).re := hre_eq
    _ ≤ ‖riemannZeta (s.re : ℂ)‖ := Complex.re_le_norm _
    _ ≤ 1 + 1 / (s.re - 1) := by
        simpa using
          RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (s.re : ℂ)) (by simpa using hs)

/-- Elementary lower bound `1 + t ^ 2 ≤ ‖σ + t * I‖ * ‖σ + t * I + 1‖` for `1 ≤ σ`. -/
theorem one_add_sq_le_norm_mul_add_one {σ : ℝ} (hσ : 1 ≤ σ) (t : ℝ) :
    1 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
  have h1 : 1 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith
  have h2 : 1 + t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_re, add_im, mul_im, zero_add, one_im]
    nlinarith
  have hsq : (1 + t ^ 2) ^ 2 ≤ (‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Borel–Carathéodory reciprocal bound on a zero-free disk: if `f` is holomorphic and nonvanishing
on `ball s₀ R`, `‖f w‖ ≤ M * ‖f s₀‖` on `ball s₀ R` with `2 ≤ M`, then for `‖s - s₀‖ ≤ (3 / 4) * R`,
`‖(f s)⁻¹‖ ≤ M ^ 6 * ‖(f s₀)⁻¹‖`. -/
private lemma norm_inv_le_of_zeroFree_ball {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 2 ≤ M)
    (hf_diff : DifferentiableOn ℂ f (ball s₀ R))
    (hf_ne : ∀ w ∈ ball s₀ R, f w ≠ 0)
    (hf_bd : ∀ w ∈ ball s₀ R, ‖f w‖ ≤ M * ‖f s₀‖)
    {s : ℂ} (hs : ‖s - s₀‖ ≤ (3 / 4 : ℝ) * R) :
    ‖(f s)⁻¹‖ ≤ M ^ 6 * ‖(f s₀)⁻¹‖ := by
  have hs₀_ne : f s₀ ≠ 0 := hf_ne s₀ (mem_ball_self hR)
  have hsc : IsSimplyConnected (ball s₀ R) := by
    have : ContractibleSpace (ball s₀ R) := Metric.contractibleSpace_ball hR
    exact SimplyConnectedSpace.ofContractible _
  have h0_not : (0 : ℂ) ∉ f '' ball s₀ R := by
    rintro ⟨w, hw, hw0⟩; exact hf_ne w hw hw0
  obtain ⟨L, hL_diff, hL_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hf_diff h0_not
  let h : ℂ → ℂ := fun z ↦ L (s₀ + z) - L s₀
  have hh_diff : DifferentiableOn ℂ h (ball 0 R) := by
    intro z hz
    have hmem : s₀ + z ∈ ball s₀ R := by simpa [mem_ball, dist_eq_norm] using hz
    exact ((hL_diff (s₀ + z) hmem).comp z
      ((differentiableAt_const s₀).add differentiableAt_id).differentiableWithinAt
      (fun w hw ↦ by simpa [mem_ball, dist_eq_norm] using hw)).sub_const _
  have hh_zero : h 0 = 0 := by simp [h]
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hh_re : Set.MapsTo h (ball 0 R) {z : ℂ | z.re ≤ Real.log M} := by
    intro z hz
    have hmem : s₀ + z ∈ ball s₀ R := by simpa [mem_ball, dist_eq_norm] using hz
    have hexp : Complex.exp (h z) = f (s₀ + z) / f s₀ := by
      simp only [h, Complex.exp_sub]
      rw [show Complex.exp (L (s₀ + z)) = f (s₀ + z) from hL_eq hmem,
        show Complex.exp (L s₀) = f s₀ from hL_eq (mem_ball_self hR)]
    have hnorm : Real.exp (h z).re ≤ M := by
      rw [← Complex.norm_exp, hexp, norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hs₀_ne)).mpr (hf_bd (s₀ + z) hmem)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr hnorm
  have hz_ball : s - s₀ ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory_zero hlogM_pos hh_diff hh_re hR hz_ball hh_zero
  have hnorm_le : ‖h (s - s₀)‖ ≤ 6 * Real.log M := by
    have hden : R / 4 ≤ R - ‖s - s₀‖ := by linarith
    have hnum : 2 * Real.log M * ‖s - s₀‖ ≤ 2 * Real.log M * ((3 / 4 : ℝ) * R) := by gcongr
    calc ‖h (s - s₀)‖ ≤ 2 * Real.log M * ‖s - s₀‖ / (R - ‖s - s₀‖) := hbc
      _ ≤ 2 * Real.log M * ((3 / 4 : ℝ) * R) / (R / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 6 * Real.log M := by field_simp [hR.ne']; ring
  have hre_ge : -(6 * Real.log M) ≤ (h (s - s₀)).re := by
    have habs := (Complex.abs_re_le_norm (h (s - s₀))).trans hnorm_le
    linarith [(abs_le.mp habs).1]
  have hmem_s : s ∈ ball s₀ R := by rw [mem_ball, dist_eq_norm]; linarith
  have hexp_s : Complex.exp (-h (s - s₀)) = f s₀ / f s := by
    rw [Complex.exp_neg]
    have hexp : Complex.exp (h (s - s₀)) = f s / f s₀ := by
      simp only [h, add_sub_cancel, Complex.exp_sub]
      rw [show Complex.exp (L s) = f s from hL_eq hmem_s,
        show Complex.exp (L s₀) = f s₀ from hL_eq (mem_ball_self hR)]
    rw [hexp, inv_div]
  have hdiv_norm : ‖f s₀‖ / ‖f s‖ ≤ M ^ 6 := by
    have hexp6 : Real.exp (6 * Real.log M) = M ^ 6 := by
      rw [show (6 : ℝ) * Real.log M = ((6 : ℕ) : ℝ) * Real.log M by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [← hexp6, ← norm_div, ← hexp_s, Complex.norm_exp, neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfs₀_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hs₀_ne
  rw [norm_inv, norm_inv]
  calc ‖f s‖⁻¹ = (‖f s₀‖ / ‖f s‖) * ‖f s₀‖⁻¹ := by field_simp [hfs₀_pos.ne']
    _ ≤ M ^ 6 * ‖f s₀‖⁻¹ := by gcongr

/-- Combined Vinogradov zero-free region and **logarithmic-power** reciprocal bound for
`invZeta s = (s - 1) / ζ₁(s)`: there exist `c > 0`, `c ≤ 1/4`, `0 < α < 1`, and `C > 0` such that
for all `T ≥ 1`, with `δ = c / (log (T + 8)) ^ α`:
1. `riemannZeta₁ s ≠ 0` on `1 - δ ≤ Re s`, `|Im s| ≤ T`, and
2. `‖invZeta s‖ ≤ C * (Real.log (T + 8)) ^ 13` on `1 - δ ≤ Re s ≤ 2`, `|Im s| ≤ T`. -/
theorem exists_vinogradov_invZeta_log_bound :
    ∃ c α C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ T : ℝ, 1 ≤ T →
        let δ : ℝ := c / (Real.log (T + 8)) ^ α
        (∀ s : ℂ, 1 - δ ≤ s.re → |s.im| ≤ T → riemannZeta₁ s ≠ 0) ∧
        (∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
          ‖invZeta s‖ ≤ C * (Real.log (T + 8)) ^ 13) := by
  obtain ⟨c₀, α₀, hc₀, hα₀0, hα₀1, hzf₀⟩ := RiemannZeta.exists_vinogradov_zero_free_region
  obtain ⟨T₀, hT₀, C_ζ, hC_ζ, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_log_vinogradov_strip
  set α : ℝ := max α₀ (4 / 5)
  have hα0 : 0 < α := lt_of_lt_of_le hα₀0 (le_max_left _ _)
  have hα1 : α < 1 := max_lt hα₀1 (by norm_num)
  have hα_ge : (4 / 5 : ℝ) ≤ α := le_max_right _ _
  have hα_ge0 : α₀ ≤ α := le_max_left _ _
  set T_comp : ℝ := max T₀ 16 + 2
  have hlog9 : 1 ≤ Real.log (9 : ℝ) := by
    have he := Real.exp_one_lt_d9
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith)
  have hlog9_pos : 0 < Real.log (9 : ℝ) := lt_of_lt_of_le zero_lt_one hlog9
  have hlog_comp_pos : 0 < Real.log (T_comp + 3) :=
    Real.log_pos (by dsimp only [T_comp]; linarith [le_max_right T₀ 16])
  -- Choose `c > 0` small enough for both the zero-free region and the compact box
  -- `[σ_comp, 2] × [-T_comp, T_comp]`.
  set c : ℝ := min (min (c₀ / 16) (1 / 16))
    ((c₀ / 2) / (Real.log (T_comp + 3)) ^ α₀ * (Real.log (9 : ℝ)) ^ α)
  have hc : 0 < c := by positivity
  have hc_le16 : c ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le : c ≤ 1 / 4 := hc_le16.trans (by norm_num)
  have hc_le_c0 : 16 * c ≤ c₀ := by
    have : c ≤ c₀ / 16 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  -- Compact box bound for `|s.im| ≤ T_comp`.
  set σ_comp : ℝ := 1 - c / (Real.log (9 : ℝ)) ^ α
  have hcomp_zf : ∀ s : ℂ, σ_comp ≤ s.re → |s.im| ≤ T_comp → riemannZeta₁ s ≠ 0 := by
    intro s hs_re hs_im
    apply riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
    by_cases hs1 : s = 1
    · exact Or.inl hs1
    · right
      apply hzf₀ s
      have hlog_le : Real.log (|s.im| + 3) ≤ Real.log (T_comp + 3) :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
      have hpow_le : (Real.log (|s.im| + 3)) ^ α₀ ≤ (Real.log (T_comp + 3)) ^ α₀ :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith [abs_nonneg s.im])) hlog_le hα₀0.le
      have hc_box : c / (Real.log (9 : ℝ)) ^ α ≤ (c₀ / 2) / (Real.log (T_comp + 3)) ^ α₀ := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hlog9_pos α)]
        exact min_le_right _ _
      have hdiv : (c₀ / 2) / (Real.log (T_comp + 3)) ^ α₀ ≤
          c₀ / (Real.log (|s.im| + 3)) ^ α₀ := by
        calc (c₀ / 2) / (Real.log (T_comp + 3)) ^ α₀
            ≤ c₀ / (Real.log (T_comp + 3)) ^ α₀ :=
              div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hlog_comp_pos.le α₀)
          _ ≤ c₀ / (Real.log (|s.im| + 3)) ^ α₀ :=
              div_le_div_of_nonneg_left hc₀.le
                (Real.rpow_pos_of_pos (Real.log_pos (by linarith [abs_nonneg s.im])) α₀) hpow_le
      dsimp only [σ_comp] at hs_re
      linarith
  have hcomp_set : IsCompact (Set.Icc σ_comp 2 ×ℂ Set.Icc (-T_comp) T_comp) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcomp_cont : ContinuousOn invZeta (Set.Icc σ_comp 2 ×ℂ Set.Icc (-T_comp) T_comp) := by
    intro s hs
    exact (differentiableAt_invZeta
      (hcomp_zf s hs.1.1 (abs_le.mpr hs.2))).continuousAt.continuousWithinAt
  obtain ⟨M_comp, hM_comp⟩ := hcomp_set.exists_bound_of_continuousOn hcomp_cont
  set K_big : ℝ := (2 * max 1 C_ζ * (2 + 1 / c)) ^ 6 * (2 + 1 / c)
  set K : ℝ := max (max (max 1 M_comp) (2 + 1 / c)) K_big
  refine ⟨c, α, K, hc, hc_le, hα0, hα1, by positivity, fun T hT ↦ ?_⟩
  set L : ℝ := Real.log (T + 8)
  have hL_ge9 : Real.log (9 : ℝ) ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL1 : 1 ≤ L := hlog9.trans hL_ge9
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  set δ : ℝ := c / L ^ α
  have hδ_pos : 0 < δ := div_pos hc (Real.rpow_pos_of_pos hL_pos α)
  have hδ_le16 : δ ≤ 1 / 16 := by
    calc δ = c / L ^ α := rfl
      _ ≤ c / 1 := div_le_div_of_nonneg_left hc.le zero_lt_one (Real.one_le_rpow hL1 hα0.le)
      _ = c := div_one c
      _ ≤ 1 / 16 := hc_le16
  have hδ_le_comp : δ ≤ c / (Real.log (9 : ℝ)) ^ α :=
    div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hlog9_pos α)
      (Real.rpow_le_rpow hlog9_pos.le hL_ge9 hα0.le)
  have hzf_all : ∀ w : ℂ, 1 - 16 * δ ≤ w.re → |w.im| ≤ T + 2 → riemannZeta₁ w ≠ 0 := by
    intro w hw_re hw_im
    apply riemannZeta₁_ne_zero_of_riemannZeta_ne_zero
    by_cases hw1 : w = 1
    · exact Or.inl hw1
    · right
      apply hzf₀ w
      have hlog_w : Real.log (|w.im| + 3) ≤ L :=
        Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)
      have hlog_w1 : 1 ≤ Real.log (|w.im| + 3) :=
        ((Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr
          (by linarith [Real.exp_one_lt_d9])).trans
          (Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im]))
      have hpow_le : (Real.log (|w.im| + 3)) ^ α₀ ≤ L ^ α := by
        calc (Real.log (|w.im| + 3)) ^ α₀
            ≤ L ^ α₀ := Real.rpow_le_rpow (by linarith) hlog_w hα₀0.le
          _ ≤ L ^ α := Real.rpow_le_rpow_of_exponent_le hL1 hα_ge0
      have hdiv : 16 * δ ≤ c₀ / (Real.log (|w.im| + 3)) ^ α₀ := by
        calc 16 * δ = (16 * c) / L ^ α := by dsimp only [δ]; ring
          _ ≤ c₀ / L ^ α := div_le_div_of_nonneg_right hc_le_c0 (Real.rpow_nonneg hL_pos.le α)
          _ ≤ c₀ / (Real.log (|w.im| + 3)) ^ α₀ :=
              div_le_div_of_nonneg_left hc₀.le (by positivity) hpow_le
      linarith
  refine ⟨fun s hs_re hs_im ↦ hzf_all s (by linarith) (by linarith), fun s hs_lo hs_hi hs_im ↦ ?_⟩
  have hL13_ge1 : 1 ≤ L ^ 13 := one_le_pow₀ hL1
  -- Case 1: `|s.im| ≤ T_comp`: use the compact box bound `M_comp`.
  by_cases hsmall : |s.im| ≤ T_comp
  · have hmem : s ∈ Set.Icc σ_comp 2 ×ℂ Set.Icc (-T_comp) T_comp :=
      ⟨⟨by dsimp only [σ_comp]; linarith, hs_hi⟩, abs_le.mp hsmall⟩
    calc ‖invZeta s‖ ≤ M_comp := hM_comp s hmem
      _ ≤ K * 1 := by
          rw [mul_one]
          exact ((le_max_right 1 M_comp).trans (le_max_left _ _)).trans (le_max_left _ _)
      _ ≤ K * L ^ 13 := by gcongr
  -- Case 2: `s.re ≥ 1 + δ`: use the Dirichlet series bound `1 + 1 / δ`.
  · push Not at hsmall
    by_cases hright : 1 + δ ≤ s.re
    · have hinv := norm_invZeta_le_of_one_lt_re (s := s) (by linarith)
      have hdiv : 1 / (s.re - 1) ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos (by linarith)
      have hLα : L ^ α ≤ L :=
        (Real.rpow_le_rpow_of_exponent_le hL1 hα1.le).trans_eq (Real.rpow_one L)
      have hL_le13 : L ≤ L ^ 13 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 13 := pow_le_pow_right₀ hL1 (by norm_num)
      have hK_ge : 2 + 1 / c ≤ K := (le_max_right _ _).trans (le_max_left _ _)
      calc ‖invZeta s‖ ≤ 1 + 1 / (s.re - 1) := hinv
        _ ≤ 1 + 1 / δ := by linarith
        _ = 1 + (1 / c) * L ^ α := by dsimp only [δ]; field_simp [hc.ne']
        _ ≤ 2 * L + (1 / c) * L := by
            have : (1 / c) * L ^ α ≤ (1 / c) * L := by gcongr
            linarith
        _ = (2 + 1 / c) * L := by ring
        _ ≤ K * L ^ 13 := by gcongr
    -- Case 3: `1 - δ ≤ s.re < 1 + δ` and `|s.im| > T_comp ≥ max T₀ 16 + 2`:
    -- Apply `norm_inv_le_of_zeroFree_ball` to `riemannZeta` on `ball (1 + 2*δ + i * s.im) (4*δ)`!
    · push Not at hright
      set s₀ : ℂ := ((1 + 2 * δ : ℝ) : ℂ) + (s.im : ℂ) * I
      set R : ℝ := 4 * δ
      have hR_pos : 0 < R := by positivity
      have hs₀_re : s₀.re = 1 + 2 * δ := by simp [s₀]
      have hs₀_im : s₀.im = s.im := by simp [s₀]
      have hs_dist : ‖s - s₀‖ ≤ (3 / 4 : ℝ) * R := by
        have hsub : s - s₀ = ((s.re - (1 + 2 * δ) : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [s₀]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        dsimp only [R]; linarith
      have hball_im : ∀ w ∈ ball s₀ R, T₀ ≤ |w.im| ∧ |w.im| ≤ T + 2 := by
        intro w hw
        have hdist : ‖w - s₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
        have him := (Complex.abs_im_le_norm (w - s₀)).trans hdist.le
        rw [Complex.sub_im, hs₀_im] at him
        have hR1 : R ≤ 1 := by dsimp only [R]; linarith
        have htri := abs_sub_abs_le_abs_sub w.im s.im
        have htri' := abs_sub_abs_le_abs_sub s.im w.im
        rw [abs_sub_comm] at htri'
        constructor
        · have : T₀ + 2 ≤ T_comp := by dsimp only [T_comp]; linarith [le_max_left T₀ 16]
          linarith
        · linarith
      have hball_re : ∀ w ∈ ball s₀ R, 1 - 2 * δ ≤ w.re ∧ w.re ≤ 2 := by
        intro w hw
        have hdist : ‖w - s₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
        have hre := (Complex.abs_re_le_norm (w - s₀)).trans hdist.le
        rw [Complex.sub_re, hs₀_re] at hre
        dsimp only [R] at hre
        constructor <;> linarith [(abs_le.mp hre).1, (abs_le.mp hre).2]
      have hball_ne1 : ∀ w ∈ ball s₀ R, w ≠ 1 := fun w hw h ↦ by
        have hT := (hball_im w hw).1
        rw [h, one_im, abs_zero] at hT
        linarith
      have hball_diff : DifferentiableOn ℂ riemannZeta (ball s₀ R) := fun w hw ↦
        (differentiableAt_riemannZeta (hball_ne1 w hw)).differentiableWithinAt
      have hball_ne : ∀ w ∈ ball s₀ R, riemannZeta w ≠ 0 := fun w hw h0 ↦ by
        have h1 := hzf_all w (by linarith [(hball_re w hw).1]) (hball_im w hw).2
        have hne1 := hball_ne1 w hw
        have heq := riemannZeta_eq_inv_sub_mul hne1
        rw [h0] at heq
        have : riemannZeta₁ w = 0 := by
          have := congrArg ((w - 1) * ·) heq
          rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne1), one_mul] at this
          exact this.symm
        exact h1 this
      have hs₀_inv : ‖(riemannZeta s₀)⁻¹‖ ≤ (2 + 1 / c) * L := by
        have hne1 : s₀ ≠ 1 := hball_ne1 s₀ (mem_ball_self hR_pos)
        have h := norm_invZeta_le_of_one_lt_re (s := s₀) (by rw [hs₀_re]; linarith)
        rw [invZeta_eq_inv_riemannZeta hne1, hs₀_re] at h
        have hsub : 1 + 2 * δ - 1 = 2 * δ := by ring
        rw [hsub] at h
        have hLα : L ^ α ≤ L :=
          (Real.rpow_le_rpow_of_exponent_le hL1 hα1.le).trans_eq (Real.rpow_one L)
        calc ‖(riemannZeta s₀)⁻¹‖ ≤ 1 + 1 / (2 * δ) := h
          _ ≤ 1 + 1 / δ := by gcongr; linarith
          _ = 1 + (1 / c) * L ^ α := by dsimp only [δ]; field_simp [hc.ne']
          _ ≤ 2 * L + (1 / c) * L := by
              have : (1 / c) * L ^ α ≤ (1 / c) * L := by gcongr
              linarith
          _ = (2 + 1 / c) * L := by ring
      set M : ℝ := 2 * max 1 C_ζ * (2 + 1 / c) * L ^ 2
      have hM_ge2 : 2 ≤ M := by
        have h1 : 1 ≤ max 1 C_ζ := le_max_left _ _
        have h2 : 2 ≤ 2 + 1 / c := by linarith [div_pos one_pos hc]
        have h3 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        dsimp only [M]
        calc (2 : ℝ) = 2 * 1 * 2 * 1 / 2 := by norm_num
          _ ≤ 2 * 1 * 2 * 1 := by norm_num
          _ ≤ 2 * max 1 C_ζ * (2 + 1 / c) * L ^ 2 := by gcongr
      have hball_bd : ∀ w ∈ ball s₀ R, ‖riemannZeta w‖ ≤ M * ‖riemannZeta s₀‖ := by
        intro w hw
        have hw_im := hball_im w hw
        have hw_re := hball_re w hw
        have hlogw_le : Real.log |w.im| ≤ L :=
          Real.log_le_log (by linarith) (by linarith)
        have hlogw_pos : 0 < Real.log |w.im| := Real.log_pos (by linarith)
        have hlogw_ge1 : 1 ≤ Real.log |w.im| :=
          ((Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr
            (by linarith [Real.exp_one_lt_d9])).trans
            (Real.log_le_log (by norm_num) (by linarith))
        have h2δ_le : 2 * δ ≤ (Real.log |w.im|) ^ (-(4 / 5 : ℝ)) := by
          rw [Real.rpow_neg hlogw_pos.le, ← one_div]
          have hpow : (Real.log |w.im|) ^ (4 / 5 : ℝ) ≤ L ^ α := by
            calc (Real.log |w.im|) ^ (4 / 5 : ℝ)
                ≤ L ^ (4 / 5 : ℝ) := Real.rpow_le_rpow hlogw_pos.le hlogw_le (by norm_num)
              _ ≤ L ^ α := Real.rpow_le_rpow_of_exponent_le hL1 hα_ge
          calc 2 * δ = (2 * c) / L ^ α := by dsimp only [δ]; ring
            _ ≤ 1 / L ^ α := div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le α)
            _ ≤ 1 / (Real.log |w.im|) ^ (4 / 5 : ℝ) :=
                one_div_le_one_div_of_le (by positivity) hpow
        have hζw : ‖riemannZeta w‖ ≤ C_ζ * Real.log |w.im| :=
          hstrip w hw_im.1 (by linarith [hw_re.1]) hw_re.2
        have hζw_L : ‖riemannZeta w‖ ≤ max 1 C_ζ * L :=
          hζw.trans (mul_le_mul (le_max_right 1 C_ζ) hlogw_le hlogw_pos.le (by positivity))
        have hpos_s₀ : 0 < ‖riemannZeta s₀‖ := norm_pos_iff.mpr (hball_ne s₀ (mem_ball_self hR_pos))
        rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
        calc ‖riemannZeta w‖ * ‖(riemannZeta s₀)⁻¹‖
            ≤ (max 1 C_ζ * L) * ((2 + 1 / c) * L) :=
              mul_le_mul hζw_L hs₀_inv (norm_nonneg _) (by positivity)
          _ ≤ 2 * max 1 C_ζ * (2 + 1 / c) * L ^ 2 := by
              have hnn : 0 ≤ max 1 C_ζ * (2 + 1 / c) * L ^ 2 := by positivity
              nlinarith
      have hbc := norm_inv_le_of_zeroFree_ball hR_pos hM_ge2 hball_diff hball_ne hball_bd hs_dist
      have hs_ne1 : s ≠ 1 := hball_ne1 s (by rw [mem_ball, dist_eq_norm]; linarith)
      rw [invZeta_eq_inv_riemannZeta hs_ne1]
      calc ‖(riemannZeta s)⁻¹‖ ≤ M ^ 6 * ‖(riemannZeta s₀)⁻¹‖ := hbc
        _ ≤ M ^ 6 * ((2 + 1 / c) * L) := by gcongr
        _ = K_big * L ^ 13 := by dsimp only [M, K_big]; ring
        _ ≤ K * L ^ 13 := by gcongr; exact le_max_right _ _

/-- Integrability of `t ↦ y^(σ + t * I) / ((σ + t * I) * (σ + t * I + 1))` on `ℝ` for `σ ≥ 1`. -/
private lemma integrable_cesaro_kernel {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) :
    Integrable (fun t : ℝ ↦
      (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) := by
  have hcont : Continuous (fun t : ℝ ↦
      (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) := by
    have hpow : Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
      have : (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp ((Real.log y : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) := by
        funext t
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
      rw [this]; fun_prop
    refine hpow.div (by fun_prop) fun t ↦ mul_ne_zero ?_ ?_
    · intro h; have := congrArg Complex.re h; simp at this; linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  refine (integrable_inv_one_add_sq.const_mul (y ^ σ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
  rw [hre, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (one_add_sq_le_norm_mul_add_one hσ t))
    (Real.rpow_nonneg hy.le σ)

/-- Exact Cesàro Perron kernel evaluation on `Re s = σ > 1`:
`∫ t : ℝ, y^(σ + t*I) / ((σ + t*I) * (σ + t*I + 1)) = 2π * max 0 (1 - y⁻¹)` for `y > 0`. -/
private lemma integral_cesaro_kernel {σ y : ℝ} (hσ : 1 < σ) (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) =
      (2 * Real.pi : ℂ) * ((max (0 : ℝ) (1 - y⁻¹) : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun s ↦ (y : ℂ) ^ s / (s * (s + 1))
  have hfeq : ∀ s : ℂ, f s = Complex.exp ((Real.log y : ℂ) * s) / (s * (s + 1)) := fun s ↦ by
    simp only [f, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
  have hdiff_ne : ∀ s : ℂ, s ≠ 0 → s ≠ -1 → DifferentiableAt ℂ f s := fun s hs0 hs1 ↦ by
    have hfun : f = fun w : ℂ ↦ Complex.exp ((Real.log y : ℂ) * w) / (w * (w + 1)) := funext hfeq
    rw [hfun]
    exact (((differentiableAt_const _).mul differentiableAt_id).cexp).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (mul_ne_zero hs0 (by intro h; apply hs1; linear_combination h))
  have hright_lim : Tendsto (fun T : ℝ ↦ ∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (∫ v : ℝ, f ((σ : ℂ) + (v : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (integrable_cesaro_kernel hσ.le hy)
      tendsto_neg_atTop_atBot tendsto_id
  have hnorm_v : ∀ (x v : ℝ), v ≠ 0 → ‖f ((x : ℂ) + (v : ℂ) * I)‖ ≤ y ^ x / v ^ 2 := fun x v hv ↦ by
    simp only [f, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hre : ((x : ℂ) + (v : ℂ) * I).re = x := by simp
    rw [hre]
    have hv1 : |v| ≤ ‖(x : ℂ) + (v : ℂ) * I‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * I)
    have hv2 : |v| ≤ ‖(x : ℂ) + (v : ℂ) * I + 1‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * I + 1)
    have hsq : v ^ 2 ≤ ‖(x : ℂ) + (v : ℂ) * I‖ * ‖(x : ℂ) + (v : ℂ) * I + 1‖ := by
      rw [← sq_abs, sq]; exact mul_le_mul hv1 hv2 (abs_nonneg v) (norm_nonneg _)
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le x) (sq_pos_of_ne_zero hv) hsq
  rcases le_or_gt 1 y with hy1 | hy1
  · have hrect_right : ∀ T : ℝ, 2 ≤ T →
        (∫ x in (-(1 / 2) : ℝ)..σ, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-(1 / 2) : ℝ)..σ, f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((-(1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I := by
      intro T hT
      set z₀ : ℂ := (((-(1 / 2 : ℝ)) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
      set w₀ : ℂ := (σ : ℂ) + (T : ℂ) * I
      have hz₀_re : z₀.re = -(1 / 2 : ℝ) := by simp [z₀]
      have hz₀_im : z₀.im = -T := by simp [z₀]
      have hw₀_re : w₀.re = σ := by simp [w₀]
      have hw₀_im : w₀.im = T := by simp [w₀]
      have hpole := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole (f := f)
        (z := z₀) (w := w₀) (p := 0) (r := 1) (L := (Real.log y : ℂ) - 1)
        (by
          rw [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im, Set.mem_Ioo, Set.mem_Ioo,
            zero_re, zero_im]
          exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
        (fun u hu hu0 ↦ hdiff_ne u hu0 fun h ↦ by
          have hre := hu.1
          rw [hz₀_re, hw₀_re, Set.uIcc_of_le (by linarith)] at hre
          rw [h] at hre; norm_num at hre)
        (by
          have hderiv0 : HasDerivAt (fun u : ℂ ↦ Complex.exp ((Real.log y : ℂ) * u) - (u + 1))
              ((Real.log y : ℂ) - 1) 0 := by
            have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp ((Real.log y : ℂ) * u))
                (Real.log y : ℂ) 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.log y : ℂ)).cexp
            exact h1.sub ((hasDerivAt_id (0 : ℂ)).add_const 1)
          have hslope : Tendsto (fun u : ℂ ↦
              (Complex.exp ((Real.log y : ℂ) * u) - (u + 1)) / u) (𝓝[≠] 0)
              (𝓝 ((Real.log y : ℂ) - 1)) := by
            refine (hasDerivAt_iff_tendsto_slope.mp hderiv0).congr fun u ↦ ?_
            simp [slope_def_field]
          have hdiv1 : Tendsto (fun u : ℂ ↦
              ((Complex.exp ((Real.log y : ℂ) * u) - (u + 1)) / u) / (u + 1)) (𝓝[≠] 0)
              (𝓝 (((Real.log y : ℂ) - 1) / ((0 : ℂ) + 1))) :=
            hslope.div
              ((continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
              (by norm_num)
          rw [zero_add, div_one] at hdiv1
          refine hdiv1.congr' ?_
          have hne_neg1 : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ -1 :=
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1))
          filter_upwards [self_mem_nhdsWithin, hne_neg1] with u hu0 hu1
          have hu0' : u ≠ 0 := by simpa using hu0
          rw [hfeq u, sub_zero]
          have hu1' : u + 1 ≠ 0 := fun h ↦ hu1 (by linear_combination h)
          field_simp [hu0', hu1'])
      rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hpole
      simpa using hpole
    have hrect_left : ∀ T : ℝ, 2 ≤ T →
        (∫ x in (-T)..(-(1 / 2 : ℝ)), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..(-(1 / 2 : ℝ)), f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f ((-(1 / 2 : ℝ) : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((-T : ℂ) + (v : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * (-(y⁻¹ : ℂ)) := by
      intro T hT
      set z₀ : ℂ := ((-T : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I
      set w₀ : ℂ := (((-(1 / 2 : ℝ)) : ℝ) : ℂ) + (T : ℂ) * I
      have hz₀_re : z₀.re = -T := by simp [z₀]
      have hz₀_im : z₀.im = -T := by simp [z₀]
      have hw₀_re : w₀.re = -(1 / 2 : ℝ) := by simp [w₀]
      have hw₀_im : w₀.im = T := by simp [w₀]
      have hpole := ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole (f := f)
        (z := z₀) (w := w₀) (p := -1) (r := -(y⁻¹ : ℂ))
        (L := -(((Real.log y : ℂ) + 1) * (y⁻¹ : ℂ)))
        (by
          rw [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im, Set.mem_Ioo, Set.mem_Ioo,
            neg_re, one_re, neg_im, one_im, neg_zero]
          exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by linarith⟩⟩)
        (fun u hu hu1 ↦ hdiff_ne u (fun h ↦ by
          have hre := hu.1
          rw [hz₀_re, hw₀_re, Set.uIcc_of_le (by linarith)] at hre
          rw [h] at hre; norm_num at hre) hu1)
        (by
          have hexp_neg : Complex.exp ((Real.log y : ℂ) * (-1 : ℂ)) = (y⁻¹ : ℂ) := by
            rw [mul_neg_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
              Real.exp_log hy, Complex.ofReal_inv]
          have hderiv1 : HasDerivAt
              (fun u : ℂ ↦ Complex.exp ((Real.log y : ℂ) * u) + (y⁻¹ : ℂ) * u)
              ((Real.log y : ℂ) * (y⁻¹ : ℂ) + (y⁻¹ : ℂ)) (-1) := by
            have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp ((Real.log y : ℂ) * u))
                (Complex.exp ((Real.log y : ℂ) * (-1)) * (Real.log y : ℂ)) (-1) := by
              simpa using ((hasDerivAt_id (-1 : ℂ)).const_mul (Real.log y : ℂ)).cexp
            rw [hexp_neg, mul_comm] at h1
            have h2 : HasDerivAt (fun u : ℂ ↦ (y⁻¹ : ℂ) * u) (y⁻¹ : ℂ) (-1) := by
              simpa using (hasDerivAt_id (-1 : ℂ)).const_mul (y⁻¹ : ℂ)
            exact h1.add h2
          have hval1 : Complex.exp ((Real.log y : ℂ) * (-1)) + (y⁻¹ : ℂ) * (-1) = 0 := by
            rw [hexp_neg]; ring
          have hslope : Tendsto (fun u : ℂ ↦
              (Complex.exp ((Real.log y : ℂ) * u) + (y⁻¹ : ℂ) * u) / (u + 1)) (𝓝[≠] (-1))
              (𝓝 ((Real.log y : ℂ) * (y⁻¹ : ℂ) + (y⁻¹ : ℂ))) := by
            refine (hasDerivAt_iff_tendsto_slope.mp hderiv1).congr fun u ↦ ?_
            rw [slope_def_field, hval1, sub_zero, sub_neg_eq_add]
          have hlim_eq : ((Real.log y : ℂ) * (y⁻¹ : ℂ) + (y⁻¹ : ℂ)) / (-1 : ℂ) =
              -(((Real.log y : ℂ) + 1) * (y⁻¹ : ℂ)) := by ring
          have hdiv : Tendsto (fun u : ℂ ↦
              ((Complex.exp ((Real.log y : ℂ) * u) + (y⁻¹ : ℂ) * u) / (u + 1)) / u)
              (𝓝[≠] (-1)) (𝓝 (-(((Real.log y : ℂ) + 1) * (y⁻¹ : ℂ)))) := by
            simpa [Pi.div_def, id_eq, hlim_eq] using hslope.div
              (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
              (by norm_num : (-1 : ℂ) ≠ 0)
          refine hdiv.congr' ?_
          have hne0 : ∀ᶠ u : ℂ in 𝓝[≠] (-1), u ≠ 0 :=
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
          filter_upwards [self_mem_nhdsWithin, hne0] with u hu1 hu0
          have hu1_ne : u ≠ -1 := by simpa using hu1
          rw [hfeq u]
          have hu1' : u + 1 ≠ 0 := fun h ↦ hu1_ne (by linear_combination h)
          have hsub : u - (-1 : ℂ) = u + 1 := by ring
          rw [hsub]
          field_simp [hu0, hu1']
          ring)
      rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hpole
      simpa using hpole
    have hrect_sum : ∀ T : ℝ, 2 ≤ T →
        (∫ x in (-T)..σ, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..σ, f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((-T : ℂ) + (v : ℂ) * I)) =
        2 * (Real.pi : ℂ) * I * ((1 - y⁻¹ : ℝ) : ℂ) := by
      intro T hT
      have hint_h : ∀ (s : ℝ), s ≠ 0 → ∀ a b : ℝ,
          IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I)) volume a b := fun s hs a b ↦
        (Continuous.continuousOn (by
          have hfun : (fun x : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I)) = fun x : ℝ ↦
              Complex.exp ((Real.log y : ℂ) * ((x : ℂ) + (s : ℂ) * I)) /
                (((x : ℂ) + (s : ℂ) * I) * ((x : ℂ) + (s : ℂ) * I + 1)) := by
            funext x; exact hfeq _
          rw [hfun]
          refine (by fun_prop : Continuous fun x : ℝ ↦
            Complex.exp ((Real.log y : ℂ) * ((x : ℂ) + (s : ℂ) * I))).div (by fun_prop)
            fun x ↦ mul_ne_zero ?_ ?_
          · intro h; exact hs (by simpa using congrArg Complex.im h)
          · intro h; exact hs (by simpa using congrArg Complex.im h))).intervalIntegrable
      have hbot := intervalIntegral.integral_add_adjacent_intervals
        (hint_h (-T) (by linarith) (-T) (-(1 / 2))) (hint_h (-T) (by linarith) (-(1 / 2)) σ)
      have htop := intervalIntegral.integral_add_adjacent_intervals
        (hint_h T (by linarith) (-T) (-(1 / 2))) (hint_h T (by linarith) (-(1 / 2)) σ)
      have hadd := congrArg₂ (· + ·) (hrect_left T hT) (hrect_right T hT)
      simp only [Complex.ofReal_neg] at hbot
      rw [← hbot, ← htop]
      push_cast
      linear_combination hadd
    have hhoriz : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        Tendsto (fun T : ℝ ↦ ∫ x in (-T)..σ, f ((x : ℂ) + ((s * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
      intro s hs
      have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ y ^ σ * (T + σ) / T ^ 2) ?_ ?_
      · filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
        have hsT : s * T ≠ 0 := by rcases hs with rfl | rfl <;> linarith
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ σ / T ^ 2)
          fun x hx ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le (by linarith)] at hx
          refine (hnorm_v x (s * T) hsT).trans ?_
          rw [mul_pow, hsq, one_mul]
          exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy1 hx.2)
            (by positivity)
        · rw [show |σ - (-T)| = T + σ by rw [abs_of_nonneg (by linarith)]; ring]
          ring_nf; rfl
      · have h1 : Tendsto (fun T : ℝ ↦ y ^ σ * (T⁻¹ + σ * (T ^ 2)⁻¹)) atTop (𝓝 0) := by
          have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
          simpa [sq, mul_inv] using ((hi.add ((hi.mul hi).const_mul σ)).const_mul (y ^ σ))
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hT0 : T ≠ 0 := by linarith
        field_simp [hT0]
    have hbot0 : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..σ, f ((x : ℂ) + (-T : ℂ) * I)) atTop (𝓝 0) := by
      simpa using hhoriz (-1) (Or.inr rfl)
    have htop0 : Tendsto (fun T : ℝ ↦ ∫ x in (-T)..σ, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
      simpa using hhoriz 1 (Or.inl rfl)
    have hleft0 : Tendsto (fun T : ℝ ↦ ∫ v in (-T)..T, f ((-T : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ 8 * T⁻¹) ?_
        (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 8)
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with T hT
      have hT0 : 0 < T := by linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / (T - 1) ^ 2)
        fun v _ ↦ ?_).trans ?_
      · simp only [f, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
        have hre : ((-T : ℂ) + (v : ℂ) * I).re = -T := by simp
        rw [hre]
        have hyT : y ^ (-T) ≤ 1 := by
          calc y ^ (-T) ≤ y ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
            _ = 1 := Real.rpow_zero y
        have h1 : T - 1 ≤ ‖(-T : ℂ) + (v : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((-T : ℂ) + (v : ℂ) * I)
          simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, abs_neg] at this
          rw [abs_of_nonneg (by linarith)] at this; linarith
        have h2 : T - 1 ≤ ‖(-T : ℂ) + (v : ℂ) * I + 1‖ := by
          have := Complex.abs_re_le_norm ((-T : ℂ) + (v : ℂ) * I + 1)
          simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_self, add_zero, one_re] at this
          rw [show -T + 1 = -(T - 1) by ring, abs_neg, abs_of_nonneg (by linarith)] at this
          exact this
        have hden : (T - 1) ^ 2 ≤ ‖(-T : ℂ) + (v : ℂ) * I‖ * ‖(-T : ℂ) + (v : ℂ) * I + 1‖ := by
          rw [sq]; exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
        exact div_le_div₀ zero_le_one hyT (sq_pos_of_pos (by linarith)) hden
      · rw [show |T - (-T)| = 2 * T by rw [abs_of_nonneg (by linarith)]; ring]
        have hT1 : T / 2 ≤ T - 1 := by linarith
        calc 1 / (T - 1) ^ 2 * (2 * T) = 2 * T / (T - 1) ^ 2 := by ring
          _ ≤ 2 * T / (T / 2) ^ 2 := by gcongr
          _ = 8 * T⁻¹ := by field_simp [hT0.ne']; ring
    have hlim_lhs : Tendsto (fun T : ℝ ↦
        (∫ x in (-T)..σ, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..σ, f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((-T : ℂ) + (v : ℂ) * I))) atTop
        (𝓝 (I * ∫ v : ℝ, f ((σ : ℂ) + (v : ℂ) * I))) := by
      simpa using ((hbot0.sub htop0).add (hright_lim.const_mul I)).sub (hleft0.const_mul I)
    have hlim_rhs : Tendsto (fun T : ℝ ↦
        (∫ x in (-T)..σ, f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in (-T)..σ, f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((-T : ℂ) + (v : ℂ) * I))) atTop
        (𝓝 (2 * (Real.pi : ℂ) * I * ((1 - y⁻¹ : ℝ) : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
      exact (hrect_sum T hT).symm
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    have hcancel : ∫ v : ℝ, f ((σ : ℂ) + (v : ℂ) * I) =
        (2 * Real.pi : ℂ) * ((1 - y⁻¹ : ℝ) : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [heq]; ring
    have hnn : 0 ≤ 1 - y⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hy1)
    rw [max_eq_right hnn]
    exact hcancel
  · have hrect_zero : ∀ T : ℝ, 1 ≤ T →
        (∫ x in σ..(σ + T), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in σ..(σ + T), f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f (((σ + T : ℝ) : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I)) = 0 := by
      intro T hT
      set z₀ : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
      set w₀ : ℂ := ((σ + T : ℝ) : ℂ) + (T : ℂ) * I
      have hz₀_re : z₀.re = σ := by simp [z₀]
      have hz₀_im : z₀.im = -T := by simp [z₀]
      have hw₀_re : w₀.re = σ + T := by simp [w₀]
      have hw₀_im : w₀.im = T := by simp [w₀]
      have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀
        (fun u hu ↦ (hdiff_ne u
          (fun h ↦ by
            have hre := hu.1
            rw [hz₀_re, hw₀_re, Set.uIcc_of_le (by linarith)] at hre
            rw [h] at hre; simp at hre; linarith)
          (fun h ↦ by
            have hre := hu.1
            rw [hz₀_re, hw₀_re, Set.uIcc_of_le (by linarith)] at hre
            rw [h] at hre; simp at hre; linarith)).differentiableWithinAt)
      rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hz
      simpa [smul_eq_mul] using hz
    have hhoriz : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        Tendsto (fun T : ℝ ↦ ∫ x in σ..(σ + T), f ((x : ℂ) + ((s * T : ℝ) : ℂ) * I))
          atTop (𝓝 0) := by
      intro s hs
      have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ y ^ σ * T⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (y ^ σ))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hsT : s * T ≠ 0 := by rcases hs with rfl | rfl <;> linarith
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ σ / T ^ 2)
        fun x hx ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hx
        refine (hnorm_v x (s * T) hsT).trans ?_
        rw [mul_pow, hsq, one_mul]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hx.1.le) (by positivity)
      · rw [show |(σ + T) - σ| = T by rw [abs_of_nonneg (by linarith)]; ring]
        have hT0 : T ≠ 0 := by linarith
        field_simp [hT0]; rfl
    have hbot0 : Tendsto (fun T : ℝ ↦ ∫ x in σ..(σ + T), f ((x : ℂ) + (-T : ℂ) * I))
        atTop (𝓝 0) := by simpa using hhoriz (-1) (Or.inr rfl)
    have htop0 : Tendsto (fun T : ℝ ↦ ∫ x in σ..(σ + T), f ((x : ℂ) + (T : ℂ) * I))
        atTop (𝓝 0) := by simpa using hhoriz 1 (Or.inl rfl)
    have hright0 : Tendsto
        (fun T : ℝ ↦ ∫ v in (-T)..T, f (((σ + T : ℝ) : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun T : ℝ ↦ 2 * T⁻¹) ?_
        (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / T ^ 2)
        fun v _ ↦ ?_).trans ?_
      · simp only [f, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
        have hre : (((σ + T : ℝ) : ℂ) + (v : ℂ) * I).re = σ + T := by simp
        rw [hre]
        have hyT : y ^ (σ + T) ≤ 1 := by
          calc y ^ (σ + T) ≤ y ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hy hy1.le (by linarith)
            _ = 1 := Real.rpow_zero y
        have h1 : T ≤ ‖((σ + T : ℝ) : ℂ) + (v : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((σ + T : ℝ) : ℂ) + (v : ℂ) * I)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at this
          rw [abs_of_nonneg (by linarith)] at this; linarith
        have h2 : T ≤ ‖((σ + T : ℝ) : ℂ) + (v : ℂ) * I + 1‖ := by
          have := Complex.abs_re_le_norm (((σ + T : ℝ) : ℂ) + (v : ℂ) * I + 1)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, one_re] at this
          rw [abs_of_nonneg (by linarith)] at this; linarith
        have hden : T ^ 2 ≤ ‖((σ + T : ℝ) : ℂ) + (v : ℂ) * I‖ *
            ‖((σ + T : ℝ) : ℂ) + (v : ℂ) * I + 1‖ := by
          rw [sq]; exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
        exact div_le_div₀ zero_le_one hyT (sq_pos_of_pos (by linarith)) hden
      · rw [show |T - (-T)| = 2 * T by rw [abs_of_nonneg (by linarith)]; ring]
        have hT0 : T ≠ 0 := by linarith
        field_simp [hT0]; rfl
    have hlim_lhs : Tendsto (fun T : ℝ ↦
        (∫ x in σ..(σ + T), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in σ..(σ + T), f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f (((σ + T : ℝ) : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I))) atTop
        (𝓝 (-(I * ∫ v : ℝ, f ((σ : ℂ) + (v : ℂ) * I)))) := by
      simpa using ((hbot0.sub htop0).add (hright0.const_mul I)).sub (hright_lim.const_mul I)
    have hlim_rhs : Tendsto (fun T : ℝ ↦
        (∫ x in σ..(σ + T), f ((x : ℂ) + (-T : ℂ) * I)) -
        (∫ x in σ..(σ + T), f ((x : ℂ) + (T : ℂ) * I)) +
        I * (∫ v in (-T)..T, f (((σ + T : ℝ) : ℂ) + (v : ℂ) * I)) -
        I * (∫ v in (-T)..T, f ((σ : ℂ) + (v : ℂ) * I))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact (hrect_zero T hT).symm
    have heq := tendsto_nhds_unique hlim_lhs hlim_rhs
    simp only [neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or] at heq
    have hnp : 1 - y⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hy).mpr hy1.le)
    rw [max_eq_left hnp, Complex.ofReal_zero, mul_zero]
    exact heq

/-- Vertical-line Perron representation on `Re s = σ > 1` for `moebiusCesaro x`. -/
theorem moebiusCesaro_eq_vertical_integral {σ x : ℝ} (hσ : 1 < σ) (hx : 1 ≤ x) :
    (moebiusCesaro x : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) * invZeta ((σ : ℂ) + (t : ℂ) * I) /
          (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) := by
  have hx0 : 0 < x := by linarith
  let F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (μ n : ℂ) * (x : ℂ) *
      (((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))
  have hnorm_le : ∀ (n : ℕ) (t : ℝ),
      ‖F n t‖ ≤ (if n = 0 then 0 else x ^ (σ + 1) / (n : ℝ) ^ σ) * (1 + t ^ 2)⁻¹ := by
    intro n t
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [F, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg hx0.le,
        Complex.norm_cpow_eq_rpow_re_of_pos hxn_pos]
      have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
      rw [hre, Real.div_rpow hx0.le hn_pos.le, div_eq_mul_inv]
      have hμ : |(μ n : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      have hinv : (‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖)⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (one_add_sq_le_norm_mul_add_one hσ.le t)
      have hnum : |(μ n : ℝ)| * x * (x ^ σ / (n : ℝ) ^ σ) ≤ x ^ (σ + 1) / (n : ℝ) ^ σ := by
        calc |(μ n : ℝ)| * x * (x ^ σ / (n : ℝ) ^ σ)
            ≤ 1 * x * (x ^ σ / (n : ℝ) ^ σ) := by gcongr
          _ = (x ^ σ * x) / (n : ℝ) ^ σ := by ring
          _ = x ^ (σ + 1) / (n : ℝ) ^ σ := by rw [Real.rpow_add_one hx0.ne']
      exact mul_le_mul hnum hinv (by positivity) (by positivity)
  have hint_F : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hEq : F n = fun t : ℝ ↦ ((μ n : ℂ) * (x : ℂ)) *
          ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) /
            (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) := by
        funext t; simp only [F, hn, ↓reduceIte]; ring
      rw [hEq]
      exact (integrable_cesaro_kernel hσ.le hxn_pos).const_mul _
  have hsumm_int : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ σ := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr hσ
    have hdom : Summable fun n : ℕ ↦
        (if n = 0 then (0 : ℝ) else x ^ (σ + 1) / (n : ℝ) ^ σ) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ := by
      refine ((hp.mul_left (x ^ (σ + 1))).mul_right
        (∫ t : ℝ, (1 + t ^ 2)⁻¹)).congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
      · simp [hn, div_eq_mul_inv]
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hdom
    calc ∫ t : ℝ, ‖F n t‖
        ≤ ∫ t : ℝ, (if n = 0 then (0 : ℝ) else x ^ (σ + 1) / (n : ℝ) ^ σ) * (1 + t ^ 2)⁻¹ :=
          integral_mono (hint_F n).norm (integrable_inv_one_add_sq.const_mul _) (hnorm_le n)
      _ = (if n = 0 then (0 : ℝ) else x ^ (σ + 1) / (n : ℝ) ^ σ) * ∫ t : ℝ, (1 + t ^ 2)⁻¹ :=
          integral_const_mul _ _
  have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hint_F hsumm_int
  have hterm_int : ∀ n : ℕ, ∫ t : ℝ, F n t =
      (2 * Real.pi : ℂ) *
        (if n ∈ Finset.Icc 1 ⌊x⌋₊ then ((x - (n : ℝ)) * (μ n : ℝ) : ℂ) else 0) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_posR
      have hEq : F n = fun t : ℝ ↦ ((μ n : ℂ) * (x : ℂ)) *
          ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) /
            (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1))) := by
        funext t; simp only [F, hn, ↓reduceIte]; ring
      rw [hEq, integral_const_mul, integral_cesaro_kernel hσ hxn_pos]
      by_cases hmem : n ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
        have hnx : (n : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem).2).trans (Nat.floor_le hx0.le)
        have h1 : 0 ≤ 1 - (x / (n : ℝ))⁻¹ := by
          rw [inv_div]; exact sub_nonneg.mpr ((div_le_one hx0).mpr hnx)
        rw [max_eq_right h1, inv_div]
        push_cast
        field_simp [hx0.ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
        have hgt : x < (n : ℝ) := by
          have : ⌊x⌋₊ < n := by
            simp only [Finset.mem_Icc, not_and, not_le] at hmem; exact hmem hn_pos
          exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast this)
        have h0 : 1 - (x / (n : ℝ))⁻¹ ≤ 0 := by
          rw [inv_div]; exact sub_nonpos.mpr ((one_le_div hx0).mpr hgt.le)
        rw [max_eq_left h0]
        simp
  have hlhs : ∑' n : ℕ, ∫ t : ℝ, F n t = (2 * Real.pi : ℂ) * (moebiusCesaro x : ℂ) := by
    simp_rw [hterm_int]
    rw [tsum_mul_left, tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ by simp [hn])]
    rw [moebiusCesaro, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  have hrhs : ∀ t : ℝ, ∑' n : ℕ, F n t =
      (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) * invZeta ((σ : ℂ) + (t : ℂ) * I) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) := by
    intro t
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s, hσ]
    have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    have hL : LSeries (fun n : ℕ ↦ (μ n : ℂ)) s = invZeta s := by
      have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs_re
      rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs_re] at hmul
      have hinv : LSeries (fun n : ℕ ↦ (μ n : ℂ)) s = (riemannZeta s)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [ArithmeticFunction.intCoe_apply] using hmul)
      rw [hinv, invZeta_eq_inv_riemannZeta hs_ne1]
    have hF_eq : ∀ n : ℕ, F n t =
        ((x : ℂ) ^ (s + 1) / (s * (s + 1))) * LSeries.term (fun k : ℕ ↦ (μ k : ℂ)) s n := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [F, LSeries.term]
      · simp only [F, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hdiv_pow : ((x / (n : ℝ) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
          rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx0.le hn_pos.le s,
            Complex.ofReal_natCast]
        have hx_add : (x : ℂ) ^ (s + 1) = (x : ℂ) ^ s * (x : ℂ) := by
          rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'), Complex.cpow_one]
        rw [hdiv_pow, hx_add]
        ring
    simp_rw [hF_eq]
    rw [tsum_mul_left, ← LSeries, hL]
    ring
  have hcomb : (2 * Real.pi : ℂ) * (moebiusCesaro x : ℂ) =
      ∫ t : ℝ, (x : ℂ) ^ (((σ : ℂ) + (t : ℂ) * I) + 1) * invZeta ((σ : ℂ) + (t : ℂ) * I) /
        (((σ : ℂ) + (t : ℂ) * I) * ((σ : ℂ) + (t : ℂ) * I + 1)) := by
    rw [← hlhs, hfub]
    exact integral_congr_ae (Eventually.of_forall hrhs)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ * z) hcomb
  simpa [mul_assoc, inv_mul_cancel_left₀ h2pi] using hmul

/-- Splitting a real-line Bochner integral into `[-T, T]` plus the tails `|t| > T`. -/
theorem norm_integral_le_Icc_add_tails {h : ℝ → ℂ} (hh : Integrable h) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖∫ t : ℝ, h t‖ ≤ ‖∫ t in (-T)..T, h t‖ + (∫ t in Ioi T, ‖h t‖) + ∫ t in Iic (-T), ‖h t‖ := by
  have huniv : (Set.univ : Set ℝ) = (Iic (-T) ∪ Ioc (-T) T) ∪ Ioi T := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, true_iff]
    by_cases h1 : t ≤ -T
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ T
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  have hd1 : Disjoint (Iic (-T)) (Ioc (-T) T) := Set.disjoint_left.mpr fun t h1 h2 ↦
    not_lt_of_ge h1 h2.1
  have hd2 : Disjoint (Iic (-T) ∪ Ioc (-T) T) (Ioi T) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    rcases h1 with h1 | h1
    · linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2]
    · linarith [h1.2, Set.mem_Ioi.mp h2]
  have hsplit : ∫ t : ℝ, h t =
      (∫ t in Iic (-T), h t) + (∫ t in Ioc (-T) T, h t) + ∫ t in Ioi T, h t := by
    rw [← setIntegral_univ, huniv,
      setIntegral_union hd2 measurableSet_Ioi
        (hh.integrableOn.mono_set (subset_univ _)) hh.integrableOn,
      setIntegral_union hd1 measurableSet_Ioc hh.integrableOn hh.integrableOn]
  rw [hsplit, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  calc ‖(∫ t in Iic (-T), h t) + (∫ t in (-T)..T, h t) + ∫ t in Ioi T, h t‖
      ≤ ‖(∫ t in Iic (-T), h t) + (∫ t in (-T)..T, h t)‖ + ‖∫ t in Ioi T, h t‖ := norm_add_le _ _
    _ ≤ (‖∫ t in Iic (-T), h t‖ + ‖∫ t in (-T)..T, h t‖) + ‖∫ t in Ioi T, h t‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((∫ t in Iic (-T), ‖h t‖) + ‖∫ t in (-T)..T, h t‖) + ∫ t in Ioi T, ‖h t‖ := by
        gcongr
        · exact norm_integral_le_integral_norm _
        · exact norm_integral_le_integral_norm _
    _ = ‖∫ t in (-T)..T, h t‖ + (∫ t in Ioi T, ‖h t‖) + ∫ t in Iic (-T), ‖h t‖ := by ring

/-- Elementary exponential domination: for any `a > 0`, `θ > 0`, and `N : ℕ`, eventually
`(1 + u) ^ N ≤ Real.exp (a * u ^ θ)`. -/
theorem eventually_one_add_pow_le_exp_rpow {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (N : ℕ) :
    ∀ᶠ u : ℝ in atTop, (1 + u) ^ N ≤ Real.exp (a * u ^ θ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) / θ)
  have hrem : 0 < (k : ℝ) * θ - (N : ℝ) := by
    have := (div_lt_iff₀ hθ).mp hk; linarith
  have hpow := tendsto_rpow_atTop hrem
  have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ N * (Nat.factorial k : ℝ) / a ^ k := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hpow.eventually_ge_atTop ((2 : ℝ) ^ N * (Nat.factorial k : ℝ) / a ^ k)] with u hu1 hu_big
  have hu_pos : 0 < u := by linarith
  have h1u : (1 + u) ^ N ≤ (2 : ℝ) ^ N * u ^ N := by
    rw [← mul_pow]; gcongr; linarith
  have hpow_k : (a * u ^ θ) ^ k = a ^ k * (u ^ (N : ℝ) * u ^ ((k : ℝ) * θ - (N : ℝ))) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ θ) k, ← Real.rpow_mul hu_pos.le,
      ← Real.rpow_add hu_pos]
    congr 2; ring
  have hle_term : (2 : ℝ) ^ N * u ^ N ≤ (a * u ^ θ) ^ k / (Nat.factorial k : ℝ) := by
    rw [hpow_k, Real.rpow_natCast, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hu_big (by positivity : 0 ≤ a ^ k * u ^ N)
    have hcan : a ^ k * u ^ N * ((2 : ℝ) ^ N * (Nat.factorial k : ℝ) / a ^ k) =
        (2 : ℝ) ^ N * u ^ N * (Nat.factorial k : ℝ) := by
      field_simp [pow_ne_zero k ha.ne']
    linarith
  exact h1u.trans (hle_term.trans (Real.pow_div_factorial_le_exp _ (by positivity) k))

end AnalyticMoebius

end Papers.arxiv_2103_13619
