module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Grassberger, "On Generalized
   Sch\"urmann Entropy Estimators", arXiv:2111.11175 (v1), https://arxiv.org/abs/2111.11175.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11175.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Digamma Identities, Exponential Integral Bounds, and Grassberger's Sequence

Formalization of the digamma recursion, the exponential integral $E_1$ representation and upper
bound, Grassberger's exact binomial digamma expectation identity, its Poisson limit, and the
recursion and Poisson expectation of Grassberger's sequence $G_n$ from Peter Grassberger,
*On Generalized Schürmann Entropy Estimators* (`arXiv:2111.11175v1`).

## Main declarations

* `digamma_one_eq_neg_gamma`, `digamma_succ_nat`, `digamma_nat_eq_harmonic`,
  `digamma_nat_bounds`: digamma values at positive integers (Eq. (21)).
* `expIntegralE1_eq_integral_Ioi_one`, `expIntegralE1_lt_exp_neg_div`,
  `not_expIntegralE1_lt_exp_neg_at_small`: integral representation and sharp upper bound for
  $E_1$ (Eq. (11) and line 251 erratum).
* `boxExpectation_mul_digamma`: exact binomial expectation $\mathbb{E}_{N,p}[n\psi(n)]$
  (Eq. (12)).
* `tendsto_boxExpectation_mul_digamma`, `poissonExpectation_mul_digamma`: Poisson limit and
  exact Poisson expectation of $n\psi(n)$ (Eq. (13)).
* `grassbergerSeq_one`, `grassbergerSeq_two`, `not_grassbergerSeq_two_eq_neg_gamma_sub_log_two`,
  `grassbergerSeq_two_mul_add_one`, `grassbergerSeq_two_mul_add_two`,
  `poissonExpectation_mul_grassbergerSeq`, `poissonBias_grassbergerG_neg`: Grassberger sequence
  recursion and Poisson expectation (Eqs. (14)–(16)).

## Source correspondence

* Equations (11)–(16) and (21) in `schuermann.tex`
  (`arXiv:2111.11175v1`).

## Formalization Notes

* Line 251 of `schuermann.tex` writes $0 < E_1(bz) < \exp(-bz)$ without the $1/(bz)$ factor;
  `expIntegralE1_lt_exp_neg_div` proves $0 < E_1(bz) < \exp(-bz)/(bz)$ and
  `not_expIntegralE1_lt_exp_neg_at_small` refutes $E_1(bz) < \exp(-bz)$ at $b = 1, z = 1/100$.
* Line 212 of `schuermann.tex` writes $G_1 = G_2 = -\gamma - \ln 2$; directly from Eq. (15),
  `grassbergerSeq_two` shows $G_2 = 2 - \gamma - \ln 2$, while $G_{2n+1} = G_{2n}$ and
  $G_{2n+2} = G_{2n} + 2/(2n+1)$ hold for all $n \ge 1$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2111_11175

/-! ### Digamma at positive integers (Eq. (21)) -/

/-- Value of the real digamma function at $1$: $\psi(1) = -\gamma$ (Eq. (21)). -/
theorem digamma_one_eq_neg_gamma : Real.digamma 1 = -Real.eulerMascheroniConstant :=
  Real.digamma_one

/-- Integer recurrence $\psi(n + 1) = \psi(n) + 1/n$ for $n \ge 1$ (Eq. (21)). -/
theorem digamma_succ_nat (n : ℕ) (hn : 1 ≤ n) :
    Real.digamma ((n + 1 : ℕ) : ℝ) = Real.digamma (n : ℝ) + ((n : ℝ))⁻¹ := by
  have hne : ∀ m : ℕ, (n : ℝ) ≠ -(m : ℝ) := fun m ↦ by
    have := Nat.cast_pos (α := ℝ) |>.mpr hn; have := Nat.cast_nonneg (α := ℝ) m; linarith
  rw [Nat.cast_add, Nat.cast_one, Real.digamma_apply_add_one hne, one_div]

/-- Harmonic sum formula $\psi(n) = -\gamma + \sum_{k=1}^{n-1} 1/k$ for $n \ge 1$. -/
theorem digamma_nat_eq_harmonic (n : ℕ) (hn : 1 ≤ n) :
    Real.digamma (n : ℝ) = -Real.eulerMascheroniConstant + ∑ k ∈ Finset.Ico 1 n, ((k : ℝ))⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => simp [digamma_one_eq_neg_gamma]
  | succ k hk ih => rw [digamma_succ_nat k hk, ih, Finset.sum_Ico_succ_top hk, add_assoc]

/-- Two-sided bounds $-\gamma \le \psi(n) \le \ln n$ for all integers $n \ge 1$. -/
theorem digamma_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    -Real.eulerMascheroniConstant ≤ Real.digamma (n : ℝ) ∧
      Real.digamma (n : ℝ) ≤ Real.log (n : ℝ) := by
  refine ⟨?_, (Real.digamma_le_log_le (Nat.cast_pos.mpr hn)).1⟩
  rw [digamma_nat_eq_harmonic n hn]
  linarith [Finset.sum_nonneg (f := fun k : ℕ ↦ ((k : ℝ))⁻¹) (s := Finset.Ico 1 n)
    fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k)]

/-! ### Exponential integral $E_1$ representation and sharp bound (Eq. (11), line 251) -/

/-- Scaled integral representation $E_1(x) = \int_1^\infty \frac{e^{-xt}}{t}\,dt$ for $x > 0$
(Eq. (11)). -/
theorem expIntegralE1_eq_integral_Ioi_one {x : ℝ} (hx : 0 < x) :
    Real.expIntegralE1 x = ∫ t in Ioi (1 : ℝ), Real.exp (-x * t) / t := by
  rw [Real.expIntegralE1_apply]
  have hcomp :=
    MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) / u) (1 : ℝ) hx
  rw [mul_one] at hcomp
  have hcongr : (∫ t in Ioi (1 : ℝ), Real.exp (-x * t) / t) =
      x * ∫ t in Ioi (1 : ℝ), Real.exp (-(x * t)) / (x * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [show -x * t = -(x * t) by ring]; field_simp [hx.ne', (lt_trans zero_lt_one ht).ne']
  rw [hcongr, hcomp, smul_eq_mul, mul_inv_cancel_left₀ hx.ne']

/-- Strict positivity and sharp exponential upper bound $0 < E_1(bz) < e^{-bz}/(bz)$ for all
$b > 0$ and $z > 0$ (repaired form of line 251 of `schuermann.tex`). -/
theorem expIntegralE1_lt_exp_neg_div {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    0 < Real.expIntegralE1 (b * z) ∧
      Real.expIntegralE1 (b * z) < Real.exp (-b * z) / (b * z) := by
  have hx : 0 < b * z := mul_pos hb hz
  refine ⟨Real.expIntegralE1_pos hx, ?_⟩
  rw [show -b * z = -(b * z) by ring, Real.expIntegralE1_apply]
  set x : ℝ := b * z
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi x) := by
    simpa [neg_one_mul] using integrableOn_exp_neg_Ioi x
  have hint_top : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / x) (Ioi x) := hint_exp.div_const x
  have hint_diff := hint_top.sub (Real.integrableOn_exp_neg_div_Ioi hx)
  have hsub : Ioo (x + 1) (x + 2) ⊆ Ioi x := fun _ ht ↦ lt_trans (by linarith) ht.1
  have hle_set : (∫ t in Ioo (x + 1) (x + 2), Real.exp (-t) / x - Real.exp (-t) / t) ≤
      ∫ t in Ioi x, Real.exp (-t) / x - Real.exp (-t) / t :=
    setIntegral_mono_set hint_diff (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      sub_nonneg.mpr (div_le_div_of_nonneg_left (Real.exp_nonneg _) hx (Set.mem_Ioi.mp ht).le))
      (Eventually.of_forall hsub)
  set c : ℝ := Real.exp (-(x + 2)) * (x⁻¹ - (x + 1)⁻¹)
  have hc_pos : 0 < c := mul_pos (Real.exp_pos _) (sub_pos.mpr (inv_strictAnti₀ hx (by linarith)))
  have hconst_le : (∫ _ in Ioo (x + 1) (x + 2), c) ≤
      ∫ t in Ioo (x + 1) (x + 2), Real.exp (-t) / x - Real.exp (-t) / t := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hint_diff.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_
    have h1 := Real.exp_le_exp.mpr (by linarith [ht.2] : -(x + 2) ≤ -t)
    have h2 := sub_le_sub_left (inv_anti₀ (by linarith) ht.1.le) x⁻¹
    have h3 : 0 ≤ x⁻¹ - (x + 1)⁻¹ := sub_nonneg.mpr (inv_anti₀ hx (by linarith))
    calc c ≤ Real.exp (-t) * (x⁻¹ - t⁻¹) := mul_le_mul h1 h2 h3 (Real.exp_nonneg _)
      _ = Real.exp (-t) / x - Real.exp (-t) / t := by ring
  have hconst_val : (∫ _ in Ioo (x + 1) (x + 2), c) = c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    simp only [smul_eq_mul, add_sub_add_left_eq_sub]; ring
  have htop_val : (∫ t in Ioi x, Real.exp (-t) / x) = Real.exp (-x) / x := by
    rw [integral_div]
    simpa using congrArg (· / x) (integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x)
  rw [integral_sub hint_top (Real.integrableOn_exp_neg_div_Ioi hx), htop_val] at hle_set
  linarith

/-- Disproof of the unguarded inequality $E_1(bz) < \exp(-bz)$ on line 251 of `schuermann.tex`
at $b = 1, z = 1/100$. -/
theorem not_expIntegralE1_lt_exp_neg_at_small :
    ¬ (Real.expIntegralE1 ((1 : ℝ) * (1 / 100)) < Real.exp (-(1 : ℝ) * (1 / 100))) := by
  intro hlt
  have hx : (0 : ℝ) < 1 / 100 := by norm_num
  have hsub : Ioc (1 / 100 : ℝ) 1 ⊆ Ioi (1 / 100 : ℝ) := fun _ ht ↦ ht.1
  have hle_set : (∫ t in Ioc (1 / 100 : ℝ) 1, Real.exp (-t) / t) ≤
      ∫ t in Ioi (1 / 100 : ℝ), Real.exp (-t) / t :=
    setIntegral_mono_set (Real.integrableOn_exp_neg_div_Ioi hx)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        div_nonneg (Real.exp_nonneg _) (hx.trans ht).le) (Eventually.of_forall hsub)
  have hint_inv_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-1) * t⁻¹) (Ioc (1 / 100 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by norm_num)]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦
      ne_of_gt (lt_of_lt_of_le (by norm_num) ht.1))
  have hlow : (∫ t in Ioc (1 / 100 : ℝ) 1, Real.exp (-1) * t⁻¹) ≤
      ∫ t in Ioc (1 / 100 : ℝ) 1, Real.exp (-t) / t :=
    setIntegral_mono_on hint_inv_int ((Real.integrableOn_exp_neg_div_Ioi hx).mono_set hsub)
      measurableSet_Ioc fun t ht ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2]))
          (inv_nonneg.mpr (hx.trans ht.1).le)
  have hint_inv : (∫ t in Ioc (1 / 100 : ℝ) 1, Real.exp (-1) * t⁻¹) =
      Real.exp (-1) * Real.log 100 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  have hexp_neg1 : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_three]
  have hlog100 : (3 : ℝ) < Real.log 100 := by
    have h64 : Real.log ((2 : ℝ) ^ 6) ≤ Real.log 100 := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h64; norm_num at h64; linarith
  have hrhs : Real.exp (-(1 : ℝ) * (1 / 100)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hlhs : (1 : ℝ) < Real.expIntegralE1 ((1 : ℝ) * (1 / 100)) := by
    rw [one_mul, Real.expIntegralE1_apply]; nlinarith
  linarith

/-! ### Grassberger's exact binomial digamma identity (Eq. (12)) -/

private def harmPartial (m : ℕ) : ℝ := ∑ k ∈ Finset.Ico 1 (m + 1), ((k : ℝ))⁻¹

private lemma binom_add_pow_one (M : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (M + 1), (M.choose i : ℝ) * p ^ i * (1 - p) ^ (M - i)) = 1 := by
  have h := add_pow p (1 - p) M; simp only [add_sub_cancel, one_pow] at h
  simpa [mul_assoc, mul_comm, mul_left_comm] using h.symm

private lemma binom_harmonic_sum (M : ℕ) (p : ℝ) :
    (∑ m ∈ Finset.range (M + 1), harmPartial m * (M.choose m : ℝ) * p ^ m * (1 - p) ^ (M - m)) =
      ∑ k ∈ Finset.Ico 1 (M + 1), (1 - (1 - p) ^ k) / (k : ℝ) := by
  induction M with
  | zero => simp [harmPartial]
  | succ M ih =>
    rw [Finset.sum_range_succ', show harmPartial 0 = 0 by simp [harmPartial], zero_mul, zero_mul,
      zero_mul, add_zero]
    have hsplit : (∑ j ∈ Finset.range (M + 1), harmPartial (j + 1) * ((M + 1).choose (j + 1) : ℝ) *
        p ^ (j + 1) * (1 - p) ^ (M + 1 - (j + 1))) =
        p * (∑ j ∈ Finset.range (M + 1),
          harmPartial j * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) +
        ((M + 1 : ℕ) : ℝ)⁻¹ * (∑ j ∈ Finset.range (M + 1),
          ((M + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M + 1 - (j + 1))) +
        ∑ j ∈ Finset.range (M + 1),
          harmPartial (j + 1) * (M.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M - j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : ((M + 1).choose (j + 1) : ℝ) = (M.choose j : ℝ) + (M.choose (j + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ M j
      have ha : ((j + 1 : ℕ) : ℝ)⁻¹ * (M.choose j : ℝ) =
          ((M + 1 : ℕ) : ℝ)⁻¹ * ((M + 1).choose (j + 1) : ℝ) := by
        have hr : ((M + 1 : ℕ) : ℝ) * (M.choose j : ℝ) =
            ((M + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq M j
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j),
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)]; linarith
      have hs : harmPartial (j + 1) = harmPartial j + ((j + 1 : ℕ) : ℝ)⁻¹ := by
        simp [harmPartial, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le j))]
      simp only [Nat.succ_sub_succ_eq_sub, hs, pow_succ]
      have h1 : (harmPartial j + ((j + 1 : ℕ) : ℝ)⁻¹) *
          ((M.choose j : ℝ) + (M.choose (j + 1) : ℝ)) * (p ^ j * p) * (1 - p) ^ (M - j) =
          p * (harmPartial j * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) +
          (((j + 1 : ℕ) : ℝ)⁻¹ * (M.choose j : ℝ)) * (p ^ j * p) * (1 - p) ^ (M - j) +
          (harmPartial j + ((j + 1 : ℕ) : ℝ)⁻¹) * (M.choose (j + 1) : ℝ) *
            (p ^ j * p) * (1 - p) ^ (M - j) := by ring
      rw [hc, h1, ha, ← hc]; ring
    have hterm2 : (∑ j ∈ Finset.range (M + 1),
        ((M + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M + 1 - (j + 1))) =
        1 - (1 - p) ^ (M + 1) := by
      have hb := binom_add_pow_one (M + 1) p
      rw [Finset.sum_range_succ'] at hb
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hb
      linarith
    have hterm3 : (∑ j ∈ Finset.range (M + 1),
        harmPartial (j + 1) * (M.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M - j)) =
        (1 - p) * ∑ k ∈ Finset.Ico 1 (M + 1), (1 - (1 - p) ^ k) / (k : ℝ) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, zero_mul,
        add_zero]
      have hre : (∑ j ∈ Finset.range M,
          harmPartial (j + 1) * (M.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (M - j)) =
          ∑ i ∈ Finset.range (M + 1),
            (1 - p) * (harmPartial i * (M.choose i : ℝ) * p ^ i * (1 - p) ^ (M - i)) := by
        rw [Finset.sum_range_succ', show harmPartial 0 = 0 by simp [harmPartial]]
        simp only [zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show M - j = (M - (j + 1)) + 1 by have := Finset.mem_range.mp hj; omega, pow_succ]
        ring
      rw [hre, ← Finset.mul_sum, ih]
    rw [hsplit, ih, hterm2, hterm3, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le M)),
      show (1 - p) ^ M.succ = (1 - p) ^ M * (1 - p) from pow_succ _ _,
      show ((M.succ : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) from rfl]
    ring

private lemma integral_pow_div_one_sub (M : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∫ x in (0 : ℝ)..(1 - p), x ^ M / (1 - x)) =
      -Real.log p - ∑ k ∈ Finset.Ico 1 (M + 1), (1 - p) ^ k / (k : ℝ) := by
  let F : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - ∑ k ∈ Finset.Ico 1 (M + 1), x ^ k / (k : ℝ)
  have ha : (0 : ℝ) ≤ 1 - p := by linarith
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (1 - p), HasDerivAt F (x ^ M / (1 - x)) x := fun x hx ↦ by
    rw [uIcc_of_le ha] at hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hlog := ((Real.hasDerivAt_log h1x.ne').comp x
      ((hasDerivAt_id x).const_sub 1)).neg.congr_deriv (by rw [mul_neg_one, neg_neg])
    have hsum : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.Ico 1 (M + 1), y ^ k / (k : ℝ))
        (∑ k ∈ Finset.Ico 1 (M + 1), x ^ (k - 1)) x :=
      HasDerivAt.fun_sum fun k hk ↦ ((hasDerivAt_pow k x).div_const (k : ℝ)).congr_deriv (by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)])
    refine (hlog.sub hsum).congr_deriv ?_
    have hre : (∑ k ∈ Finset.Ico 1 (M + 1), x ^ (k - 1)) = ∑ j ∈ Finset.range M, x ^ j :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by
          rw [Finset.mem_range] at hj; omega⟩, by omega⟩) (fun _ _ ↦ rfl)
    have hgeom : (1 - x) * ∑ k ∈ Finset.Ico 1 (M + 1), x ^ (k - 1) = 1 - x ^ M := by
      rw [hre]; linarith [mul_geom_sum x M]
    field_simp [h1x.ne']; linarith
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ M / (1 - x)) volume 0 (1 - p) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ha]
    exact (continuousOn_pow M).div (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ by linarith [hx.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by
    simp only [F, sub_zero, Real.log_one, neg_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega), zero_div]
  simp only [F, sub_sub_cancel] at hF0 ⊢; linarith

/-- Grassberger's exact binomial digamma expectation identity:
$\mathbb{E}_{N,p}[n\psi(n)] = pN\ln(pN) + pN(\psi(N) - \ln N) +
pN\int_0^{1-p} \frac{x^{N-1}}{1-x}\,dx$
for all $N \ge 1$ and $0 \le p \le 1$ (Eq. (12)). -/
theorem boxExpectation_mul_digamma {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    boxExpectation N p (fun n ↦ (n : ℝ) * Real.digamma (n : ℝ)) =
      (p * N) * Real.log (p * N) + (p * N) * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
        (p * N) * ∫ x in (0 : ℝ)..(1 - p), x ^ (N - 1) / (1 - x) := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · rw [boxExpectation_def, Finset.sum_eq_zero fun n hn ↦ by
      rw [zero_pow (by have := (Finset.mem_Icc.mp hn).1; omega)]; ring]; ring
  rcases eq_or_lt_of_le hp₁ with rfl | hp_lt1
  · rw [boxExpectation_def, Finset.sum_eq_single N]
    · simp only [Nat.sub_self, pow_zero, one_pow, Nat.choose_self, Nat.cast_one, mul_one,
        sub_self, intervalIntegral.integral_same, mul_zero, add_zero, one_mul]; ring
    · intro n hn _; simp [zero_pow (by have := (Finset.mem_Icc.mp hn).2; omega : N - n ≠ 0)]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩))
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [Nat.succ_sub_one, boxExpectation_def]
  have hre : (∑ n ∈ Finset.Icc 1 (M + 1), ((n : ℝ) * Real.digamma (n : ℝ)) *
      ((M + 1).choose n : ℝ) * p ^ n * (1 - p) ^ (M + 1 - n)) =
      (p * ((M + 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.range (M + 1),
        Real.digamma ((m + 1 : ℕ) : ℝ) * (M.choose m : ℝ) * p ^ m * (1 - p) ^ (M - m) := by
    rw [Finset.mul_sum, Finset.sum_bij (s := Finset.Icc 1 (M + 1)) (t := Finset.range (M + 1))
      (g := fun m ↦ (((m + 1 : ℕ) : ℝ) * Real.digamma ((m + 1 : ℕ) : ℝ)) *
        ((M + 1).choose (m + 1) : ℝ) * p ^ (m + 1) * (1 - p) ^ (M - m))
      (fun n _ ↦ n - 1)
      (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
      (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by
        rw [Finset.mem_range] at hm; omega⟩, by omega⟩)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [show n - 1 + 1 = n by omega,
        show M + 1 - n = M - (n - 1) by omega])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have habs : ((M + 1 : ℕ) : ℝ) * (M.choose m : ℝ) =
        ((M + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq M m
    rw [pow_succ, show (((m + 1 : ℕ) : ℝ) * Real.digamma ((m + 1 : ℕ) : ℝ)) *
        ((M + 1).choose (m + 1) : ℝ) * (p ^ m * p) * (1 - p) ^ (M - m) = p *
          (((M + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) * Real.digamma ((m + 1 : ℕ) : ℝ) *
          p ^ m * (1 - p) ^ (M - m) by ring, ← habs]
    ring
  have hsum_split : (∑ m ∈ Finset.range (M + 1),
      Real.digamma ((m + 1 : ℕ) : ℝ) * (M.choose m : ℝ) * p ^ m * (1 - p) ^ (M - m)) =
      (-Real.eulerMascheroniConstant) *
        (∑ m ∈ Finset.range (M + 1), (M.choose m : ℝ) * p ^ m * (1 - p) ^ (M - m)) +
      ∑ m ∈ Finset.range (M + 1), harmPartial m * (M.choose m : ℝ) * p ^ m * (1 - p) ^ (M - m) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [digamma_nat_eq_harmonic (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
    change (-Real.eulerMascheroniConstant + harmPartial m) *
        (M.choose m : ℝ) * p ^ m * (1 - p) ^ (M - m) = _; ring
  have hdiff_sum : (∑ k ∈ Finset.Ico 1 (M + 1), (1 - (1 - p) ^ k) / (k : ℝ)) =
      (∑ k ∈ Finset.Ico 1 (M + 1), ((k : ℝ))⁻¹) -
        ∑ k ∈ Finset.Ico 1 (M + 1), (1 - p) ^ k / (k : ℝ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hre, hsum_split, binom_add_pow_one M p, mul_one, binom_harmonic_sum M p, hdiff_sum,
    integral_pow_div_one_sub M hp_pos hp_lt1,
    digamma_nat_eq_harmonic (M + 1) (Nat.succ_le_succ (Nat.zero_le M)),
    Real.log_mul hp_pos.ne' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))]
  ring

/-! ### Poisson limit and exact Poisson digamma expectation (Eq. (13)) -/

private lemma tendsto_integral_binom_tail {z : ℝ} (hz : 0 < z) :
    Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..(1 - z / (N : ℝ)), x ^ (N - 1) / (1 - x))
      atTop (𝓝 (Real.expIntegralE1 z)) := by
  have hpt : ∀ t : ℝ, z < t → Tendsto (fun N : ℕ ↦ (Ioc z (N : ℝ)).indicator
      (fun u : ℝ ↦ (1 - u / (N : ℝ)) ^ (N - 1) / u) t) atTop (𝓝 (Real.exp (-t) / t)) := by
    intro t ht
    have hfac : Tendsto (fun N : ℕ ↦ (1 + (-t) / (N : ℝ))⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have h0 := (tendsto_const_nhds (x := -t)).div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ (by norm_num)
    have hpow_sub : Tendsto (fun N : ℕ ↦ (1 - t / (N : ℝ)) ^ (N - 1)) atTop
        (𝓝 (Real.exp (-t))) := by
      refine (by simpa using (Real.tendsto_one_add_div_pow_exp (-t)).mul hfac :
        Tendsto (fun N : ℕ ↦ (1 + (-t) / (N : ℝ)) ^ N * (1 + (-t) / (N : ℝ))⁻¹)
          atTop (𝓝 (Real.exp (-t)))).congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil t + 1)] with N hN
      have hNt : t < (N : ℝ) :=
        (Nat.le_ceil t).trans_lt (by exact_mod_cast (by omega : Nat.ceil t < N))
      have hN1 : 1 ≤ N := by omega
      have hne : 1 - t / (N : ℝ) ≠ 0 :=
        sub_ne_zero.mpr ((div_lt_one (Nat.cast_pos.mpr hN1)).mpr hNt).ne'
      rw [show 1 + (-t) / (N : ℝ) = 1 - t / (N : ℝ) by ring,
        show (1 - t / (N : ℝ)) ^ N = (1 - t / (N : ℝ)) ^ (N - 1) * (1 - t / (N : ℝ)) by
          rw [← pow_succ, Nat.sub_add_cancel hN1], mul_assoc, mul_inv_cancel₀ hne, mul_one]
    refine (hpow_sub.div_const t).congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil t + 1)] with N hN
    rw [indicator_of_mem (⟨ht, (Nat.le_ceil t).trans
      (by exact_mod_cast (by omega : Nat.ceil t ≤ N))⟩ : t ∈ Ioc z (N : ℝ))]
  have hlim_int : Tendsto (fun N : ℕ ↦
      ∫ t in Ioi z, (Ioc z (N : ℝ)).indicator (fun u : ℝ ↦ (1 - u / (N : ℝ)) ^ (N - 1) / u) t)
      atTop (𝓝 (∫ t in Ioi z, Real.exp (-t) / t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp 1 * (Real.exp (-t) / t))
      (fun N ↦ (by fun_prop : Measurable fun u : ℝ ↦
        (1 - u / (N : ℝ)) ^ (N - 1) / u).indicator measurableSet_Ioc |>.aestronglyMeasurable)
      ((Real.integrableOn_exp_neg_div_Ioi hz).const_mul (Real.exp 1)) (fun N ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : z < t) ↦ ?_
    by_cases hmem : t ∈ Ioc z (N : ℝ)
    · rw [indicator_of_mem hmem]
      have hNpos : (0 : ℝ) < (N : ℝ) := hz.trans_le (ht.le.trans hmem.2)
      have h0 : 0 ≤ 1 - t / (N : ℝ) := sub_nonneg.mpr ((div_le_one hNpos).mpr hmem.2)
      have hN1 : 1 ≤ N := by
        by_contra h0N; have hNz : N = 0 := by omega
        rw [hNz, Nat.cast_zero] at hNpos; linarith
      have hp : (1 - t / (N : ℝ)) ^ (N - 1) ≤ Real.exp (-(t * ((N - 1 : ℕ) : ℝ) / (N : ℝ))) := by
        have h1 : 1 - t / (N : ℝ) ≤ Real.exp (-t / (N : ℝ)) := by
          simpa [neg_div] using Real.one_sub_le_exp_neg (t / (N : ℝ))
        have hpw := pow_le_pow_left₀ h0 h1 (N - 1)
        rw [← Real.exp_nat_mul] at hpw; exact hpw.trans_eq (congrArg Real.exp (by ring))
      have hb : Real.exp (-(t * ((N - 1 : ℕ) : ℝ) / (N : ℝ))) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        rw [show -(t * ((N - 1 : ℕ) : ℝ) / (N : ℝ)) = -t + t / (N : ℝ) by
          rw [Nat.cast_sub hN1, Nat.cast_one]; field_simp [hNpos.ne']; ring]
        linarith [(div_le_one hNpos).mpr hmem.2]
      have htpos : 0 < t := hz.trans ht
      rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg h0 _) htpos.le)]
      calc (1 - t / (N : ℝ)) ^ (N - 1) / t
        _ ≤ (Real.exp 1 * Real.exp (-t)) / t := div_le_div_of_nonneg_right (hp.trans hb) htpos.le
        _ = Real.exp 1 * (Real.exp (-t) / t) := by ring
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (Real.exp_nonneg _) (hz.trans ht).le)
  rw [← Real.expIntegralE1_apply] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil z + 1)] with N hN
  have hNz : z ≤ (N : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (by omega : Nat.ceil z ≤ N))
  have hNne : (N : ℝ) ≠ 0 := (hz.trans_le hNz).ne'
  have hsub := intervalIntegral.mul_integral_comp_sub_mul
    (f := fun x : ℝ ↦ x ^ (N - 1) / (1 - x)) (a := z) (b := (N : ℝ)) (c := ((N : ℝ))⁻¹) (d := 1)
  rw [show (1 : ℝ) - ((N : ℝ))⁻¹ * (N : ℝ) = 0 by rw [inv_mul_cancel₀ hNne, sub_self],
    show (1 : ℝ) - ((N : ℝ))⁻¹ * z = 1 - z / (N : ℝ) by rw [inv_mul_eq_div]] at hsub
  have heq : (∫ x in (0 : ℝ)..(1 - z / (N : ℝ)), x ^ (N - 1) / (1 - x)) =
      ∫ t in z..(N : ℝ), (1 - t / (N : ℝ)) ^ (N - 1) / t := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show 1 - (1 - ((N : ℝ))⁻¹ * t) = t / (N : ℝ) by rw [inv_mul_eq_div]; ring,
      show 1 - ((N : ℝ))⁻¹ * t = 1 - t / (N : ℝ) by rw [inv_mul_eq_div]]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · field_simp [hNne, ht0]
  rw [heq, intervalIntegral.integral_of_le hNz,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

/-- Poisson limit of the binomial expectation $\mathbb{E}_{N, z/N}[n\psi(n)] \to z\ln z + z E_1(z)$
as $N \to \infty$ for fixed $z > 0$ (Eq. (13)). -/
theorem tendsto_boxExpectation_mul_digamma {z : ℝ} (hz : 0 < z) :
    Tendsto
      (fun N : ℕ ↦ boxExpectation N (z / (N : ℝ)) (fun n ↦ (n : ℝ) * Real.digamma (n : ℝ)))
      atTop (𝓝 (z * Real.log z + z * Real.expIntegralE1 z)) := by
  have hdig : Tendsto (fun N : ℕ ↦ Real.digamma (N : ℝ) - Real.log (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _)
      (fun N ↦ Real.abs_digamma_sub_log_le (Nat.cast_pos.mpr (Nat.succ_pos N)))
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))))
  have hcomb : Tendsto (fun N : ℕ ↦ z * Real.log z + z * (Real.digamma (N : ℝ) - Real.log (N : ℝ)) +
      z * ∫ x in (0 : ℝ)..(1 - z / (N : ℝ)), x ^ (N - 1) / (1 - x))
      atTop (𝓝 (z * Real.log z + z * Real.expIntegralE1 z)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hdig)).add
      (tendsto_const_nhds.mul (tendsto_integral_binom_tail hz))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil z + 1)] with N hN
  have hN1 : 1 ≤ N := by omega
  have hNz : z ≤ (N : ℝ) := (Nat.le_ceil z).trans (by exact_mod_cast (by omega : Nat.ceil z ≤ N))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rw [boxExpectation_mul_digamma hN1 (div_nonneg hz.le hNpos.le) ((div_le_one hNpos).mpr hNz),
    div_mul_cancel₀ _ hNpos.ne']

private lemma integral_Ioo_one_exp_neg_mul_div {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    (∫ x in (0 : ℝ)..a, Real.exp (-x * z) / (x + 1)) =
      Real.exp z * (Real.expIntegralE1 z - Real.expIntegralE1 ((1 + a) * z)) := by
  rw [expIntegralE1_eq_integral_Ioi_one hz,
    expIntegralE1_eq_integral_Ioi_one (mul_pos (by linarith) hz)]
  have hint_full : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * u) / u) (Ioi (1 : ℝ)) := by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) / u) (1 : ℝ) hz).mpr
      (by simpa [mul_one] using Real.integrableOn_exp_neg_div_Ioi hz)
    refine IntegrableOn.congr_fun (hcomp.mul_const z) (fun u hu ↦ ?_) measurableSet_Ioi
    change Real.exp (-(z * u)) / (z * u) * z = Real.exp (-z * u) / u
    rw [show -(z * u) = -z * u by ring]; field_simp [hz.ne', (lt_trans zero_lt_one hu).ne']
  have hshift : (∫ t in Ioi (1 : ℝ), Real.exp (-((1 + a) * z) * t) / t) =
      ∫ u in Ioi (1 + a), Real.exp (-z * u) / u := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-z * u) / u) (1 : ℝ) (by linarith : 0 < 1 + a)
    rw [mul_one] at hcomp
    have hcongr : (∫ t in Ioi (1 : ℝ), Real.exp (-((1 + a) * z) * t) / t) =
        (1 + a) * ∫ t in Ioi (1 : ℝ), Real.exp (-z * ((1 + a) * t)) / ((1 + a) * t) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [show -((1 + a) * z) * t = -z * ((1 + a) * t) by ring]
      field_simp [(by linarith : 1 + a ≠ 0), (lt_trans zero_lt_one ht).ne']
    rw [hcongr, hcomp, smul_eq_mul, mul_inv_cancel_left₀ (by linarith)]
  have hsplit : (∫ u in Ioi (1 : ℝ), Real.exp (-z * u) / u) =
      (∫ u in Ioc (1 : ℝ) (1 + a), Real.exp (-z * u) / u) +
        ∫ u in Ioi (1 + a), Real.exp (-z * u) / u := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (1 : ℝ) ≤ 1 + a),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self)
        (hint_full.mono_set (Ioi_subset_Ioi (by linarith)))]
  have hsub_eq : (∫ x in (0 : ℝ)..a, Real.exp (-x * z) / (x + 1)) =
      Real.exp z * ∫ u in Ioc (1 : ℝ) (1 + a), Real.exp (-z * u) / u := by
    rw [← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ 1 + a)]
    have hcomp := intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ Real.exp (-z * u) / u)
      (a := (0 : ℝ)) (b := a) (1 : ℝ)
    rw [zero_add, add_comm a 1] at hcomp; rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_div_assoc', ← Real.exp_add, show z + -z * (x + 1) = -x * z by ring]
  rw [hshift, hsplit] at *; linarith

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    have hadd := intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [show (∑ j ∈ s, f j) = fun x ↦ ∑ j ∈ s, f j x from by ext x; simp] at hadd
    rw [← hadd]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change f i x + ∑ j ∈ s, f j x = ∑ j ∈ insert i s, f j x; rw [Finset.sum_insert hi]

private lemma harmPartial_succ_cauchy_term (m : ℕ) (z : ℝ) :
    (∑ k ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ k * z ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) *
        (z ^ (m - k) / (((m - k).factorial : ℕ) : ℝ))) =
      harmPartial (m + 1) * (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) := by
  have halt : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      harmPartial (m + 1) := by
    have hs1 : (∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) * x ^ k := by
      rw [← intervalIntegral_finset_sum (Finset.range (m + 1))
        (fun k x ↦ (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) * x ^ k)
        (fun k _ ↦ (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
    have hs2 : harmPartial (m + 1) =
        ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range (m + 1), (1 - x) ^ j := by
      rw [← intervalIntegral_finset_sum (Finset.range (m + 1)) (fun j x ↦ (1 - x) ^ j)
        (fun j _ ↦ ((continuous_const.sub continuous_id).pow j).intervalIntegrable 0 1)]
      have ht : ∀ j : ℕ, (∫ x in (0 : ℝ)..1, (1 - x) ^ j) = ((j + 1 : ℕ) : ℝ)⁻¹ := fun j ↦ by
        have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ j) 1 (a := 0) (b := 1)
        simp only [sub_zero, sub_self] at hsub; rw [hsub, integral_pow]; norm_num
      simp_rw [ht, harmPartial]
      exact (Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
          (by rw [Finset.mem_Ico] at hk; omega), by rw [Finset.mem_Ico] at hk; omega⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hs1, hs2]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · subst hx0; simp [Finset.sum_range_succ']
    · have hb := add_pow (-x) 1 (m + 1)
      simp only [one_pow, mul_one] at hb; rw [Finset.sum_range_succ'] at hb
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at hb
      have hmx : x * (∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℕ) : ℝ) * x ^ k) =
          1 - (1 - x) ^ (m + 1) := by
        have heq : 1 - (1 - x) ^ (m + 1) =
            -(∑ k ∈ Finset.range (m + 1), (-x) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ)) := by
          rw [show -x + 1 = 1 - x by ring] at hb; linarith
        rw [heq, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (-x) ^ (k + 1) = -((-1 : ℝ) ^ k * x * x ^ k) by
          rw [neg_eq_neg_one_mul, mul_pow, pow_succ, pow_succ]; ring]; ring
      exact mul_left_cancel₀ hx0 (hmx.trans (by linarith [mul_geom_sum (1 - x) (m + 1)]))
  have hm1 : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfs : (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) *
      ((k + 1).factorial : ℝ) * (((m - k).factorial : ℕ) : ℝ))) =
      harmPartial (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
    rw [eq_div_iff hm1, Finset.sum_mul, ← halt]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkm)
    rw [show m + 1 - (k + 1) = m - k by omega] at hch
    have hcr : (((m + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1).factorial : ℝ) *
        ((m - k).factorial : ℝ) = ((m + 1).factorial : ℝ) := by exact_mod_cast hch
    rw [← hcr]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))]
  calc (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * z ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) *
          (z ^ (m - k) / (((m - k).factorial : ℕ) : ℝ)))
    _ = z ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k /
          (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) * (((m - k).factorial : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show z ^ (m + 1) = z ^ (k + 1) * z ^ (m - k) by rw [← pow_add]; congr 1; omega]; ring
    _ = harmPartial (m + 1) * (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) := by rw [hfs]; ring

private lemma poisson_harmPartial_norm_summable (z : ℝ) :
    Summable (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n * z ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖) :=
  ((Real.hasSum_expIntegralSeries (-z)).summable.neg.congr fun n ↦ by
    rw [show (-z) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * z ^ (n + 1) by
      rw [neg_eq_neg_one_mul, mul_pow], pow_succ]; ring).abs.congr fun _ ↦ Real.norm_eq_abs _

private lemma summable_poisson_harmPartial_succ (z : ℝ) :
    Summable (fun m : ℕ ↦
      harmPartial (m + 1) * (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) :=
  ((hasSum_sum_range_mul_of_summable_norm (poisson_harmPartial_norm_summable z)
    ((Real.summable_pow_div_factorial z).abs.congr fun _ ↦ Real.norm_eq_abs _)).summable.congr
      fun m ↦ harmPartial_succ_cauchy_term m z).mul_right (Real.exp (-z))

private lemma summable_poisson_mul_count (z : ℝ) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) := by
  refine (((Real.summable_pow_div_factorial z).mul_left z).mul_right (Real.exp (-z))).congr
    fun n ↦ ?_
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]

private lemma poisson_mul_digamma_term_eq (z : ℝ) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) * Real.digamma ((n + 1 : ℕ) : ℝ)) *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) =
      (-Real.eulerMascheroniConstant) *
          (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) +
        (if n = 0 then 0 else
          z * (harmPartial n * (z ^ n / ((n.factorial : ℕ) : ℝ)) * Real.exp (-z))) := by
  rw [digamma_nat_eq_harmonic (n + 1) (Nat.succ_le_succ (Nat.zero_le n))]
  change (((n + 1 : ℕ) : ℝ) * (-Real.eulerMascheroniConstant + harmPartial n)) *
      (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) = _
  rcases n with _ | m
  · simp [harmPartial]; ring
  · have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [hfac, pow_succ']; field_simp [Nat.cast_ne_zero.mpr (by omega : m + 2 ≠ 0)]

private lemma summable_poisson_mul_digamma (z : ℝ) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) * Real.digamma ((n + 1 : ℕ) : ℝ)) *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) := by
  have hs_shift : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        z * (harmPartial n * (z ^ n / ((n.factorial : ℕ) : ℝ)) * Real.exp (-z))) := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_poisson_harmPartial_succ z).mul_left z).congr fun m ↦ by simp
  rw [show (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * Real.digamma ((n + 1 : ℕ) : ℝ)) *
      (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) = _ from
    funext (poisson_mul_digamma_term_eq z)]
  exact ((summable_poisson_mul_count z).mul_left (-Real.eulerMascheroniConstant)).add hs_shift

/-- Exact Poisson expectation $\mathbb{E}_{\mathrm{Poisson}(z)}[n\psi(n)] = z\ln z + z E_1(z)$
for all $z > 0$ (Eq. (13)). -/
theorem poissonExpectation_mul_digamma {z : ℝ} (hz : 0 < z) :
    poissonExpectation z (fun n ↦ (n : ℝ) * Real.digamma (n : ℝ)) =
      z * Real.log z + z * Real.expIntegralE1 z := by
  rw [poissonExpectation_def]
  have hs_n := summable_poisson_mul_count z
  have hexp_pos : (∑' k : ℕ, z ^ k / ((k.factorial : ℕ) : ℝ)) = Real.exp z := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum_n : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
      (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) = z := by
    have hterm :
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) *
          Real.exp (-z)) =
          fun n : ℕ ↦ z * (z ^ n / ((n.factorial : ℕ) : ℝ)) * Real.exp (-z) := funext fun n ↦ by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    rw [hterm, ((Real.summable_pow_div_factorial z).mul_left z).tsum_mul_right,
      (Real.summable_pow_div_factorial z).tsum_mul_left z, hexp_pos, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  have hs_shift : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        z * (harmPartial n * (z ^ n / ((n.factorial : ℕ) : ℝ)) * Real.exp (-z))) := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_poisson_harmPartial_succ z).mul_left z).congr fun m ↦ by simp
  have hsum_harm : (∑' m : ℕ, harmPartial (m + 1) *
      (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) =
        Real.log z + Real.expIntegralE1 z + Real.eulerMascheroniConstant := by
    have hs1 := poisson_harmPartial_norm_summable z
    have hs2 : Summable (fun k : ℕ ↦ ‖z ^ k / ((k.factorial : ℕ) : ℝ)‖) :=
      (Real.summable_pow_div_factorial z).abs.congr fun k ↦ Real.norm_eq_abs _
    have hsumm : Summable (fun m : ℕ ↦
        harmPartial (m + 1) * (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ))) :=
      (hasSum_sum_range_mul_of_summable_norm hs1 hs2).summable.congr
        fun m ↦ harmPartial_succ_cauchy_term m z
    have hprod : (∑' n : ℕ, (-1 : ℝ) ^ n * z ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) * Real.exp z =
          ∑' m : ℕ, harmPartial (m + 1) * (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) := by
      rw [← hexp_pos, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
      exact tsum_congr fun m ↦ harmPartial_succ_cauchy_term m z
    rw [hsumm.tsum_mul_right, ← hprod, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
    linarith [Real.expIntegralE1_eq_tsum hz]
  have hsum_shift : (∑' n : ℕ, if n = 0 then (0 : ℝ) else
      z * (harmPartial n * (z ^ n / ((n.factorial : ℕ) : ℝ)) * Real.exp (-z))) =
      z * (Real.log z + Real.expIntegralE1 z + Real.eulerMascheroniConstant) := by
    rw [hs_shift.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add]
    rw [show (fun m : ℕ ↦ if m + 1 = 0 then (0 : ℝ) else
        z * (harmPartial (m + 1) * (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) *
          Real.exp (-z))) = fun m : ℕ ↦ z * (harmPartial (m + 1) *
            (z ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) from
      funext fun m ↦ by simp, (summable_poisson_harmPartial_succ z).tsum_mul_left z, hsum_harm]
  rw [tsum_congr (poisson_mul_digamma_term_eq z),
    (hs_n.mul_left (-Real.eulerMascheroniConstant)).tsum_add hs_shift,
    hs_n.tsum_mul_left (-Real.eulerMascheroniConstant), hsum_n, hsum_shift]
  ring

/-! ### Grassberger's sequence $G_n$ and Poisson expectation (Eqs. (14)–(16)) -/

private lemma intervalIntegrable_pow_div_add_one (j : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ j / (x + 1)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by norm_num)]
  exact (continuousOn_pow j).div (continuousOn_id.add continuousOn_const)
    fun x hx ↦ by linarith [hx.1]

private lemma integral_zero_one_inv_add_one :
    (∫ x in (0 : ℝ)..1, (1 : ℝ) / (x + 1)) = Real.log 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Real.log (y + 1)) ((1 : ℝ) / (x + 1)) x := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx
    exact ((Real.hasDerivAt_log (by linarith [hx.1] : x + 1 ≠ 0)).comp x
      ((hasDerivAt_id x).add_const 1)).congr_deriv (by rw [mul_one, ← one_div])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by simpa using intervalIntegrable_pow_div_add_one 0)]
  norm_num

/-- First term of Grassberger's sequence: $G_1 = -\gamma - \ln 2$. -/
theorem grassbergerSeq_one : grassbergerSeq 1 = -Real.eulerMascheroniConstant - Real.log 2 := by
  rw [grassbergerSeq_succ 0]
  simp only [Nat.zero_add, Nat.cast_one, digamma_one_eq_neg_gamma, pow_one, pow_zero,
    integral_zero_one_inv_add_one]
  ring

/-- Second term of Grassberger's sequence: $G_2 = 2 - \gamma - \ln 2$ (correcting the missing
$+2$ on line 212 of `schuermann.tex`). -/
theorem grassbergerSeq_two :
    grassbergerSeq 2 = 2 - Real.eulerMascheroniConstant - Real.log 2 := by
  rw [grassbergerSeq_succ 1]
  have hdig2 : Real.digamma ((1 + 1 : ℕ) : ℝ) = -Real.eulerMascheroniConstant + 1 := by
    simpa [digamma_one_eq_neg_gamma] using digamma_succ_nat 1 le_rfl
  have hint : (∫ x in (0 : ℝ)..1, x ^ 1 / (x + 1)) = 1 - Real.log 2 := by
    have hsplit : ∀ x ∈ uIcc (0 : ℝ) 1, x ^ 1 / (x + 1) = 1 - (1 : ℝ) / (x + 1) := fun x hx ↦ by
      rw [uIcc_of_le (by norm_num)] at hx; field_simp [(by linarith [hx.1] : x + 1 ≠ 0)]; ring
    rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_sub
      intervalIntegrable_const (by simpa using intervalIntegrable_pow_div_add_one 0),
      intervalIntegral.integral_const, smul_eq_mul, integral_zero_one_inv_add_one]
    ring
  rw [hdig2, hint]; ring

/-- Counterexample showing $G_2 \ne -\gamma - \ln 2$ (line 212 of `schuermann.tex`). -/
theorem not_grassbergerSeq_two_eq_neg_gamma_sub_log_two :
    grassbergerSeq 2 ≠ -Real.eulerMascheroniConstant - Real.log 2 := by
  rw [grassbergerSeq_two]; intro h; linarith

private lemma grassbergerSeq_step (m : ℕ) (hm : 1 ≤ m) :
    grassbergerSeq (m + 1) = grassbergerSeq m + (1 + (-1 : ℝ) ^ (m + 1)) * ((m : ℝ))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [grassbergerSeq_succ (k + 1), grassbergerSeq_succ k,
    digamma_succ_nat (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
  have hsum_int :
      (∫ x in (0 : ℝ)..1, x ^ (k + 1) / (x + 1)) +
        (∫ x in (0 : ℝ)..1, x ^ k / (x + 1)) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_pow_div_add_one (k + 1))
      (intervalIntegrable_pow_div_add_one k)]
    have hcongr : ∀ x ∈ uIcc (0 : ℝ) 1, x ^ (k + 1) / (x + 1) + x ^ k / (x + 1) = x ^ k :=
      fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        field_simp [(by linarith [hx.1] : x + 1 ≠ 0)]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_pow]; norm_num
  set I₁ := ∫ x in (0 : ℝ)..1, x ^ (k + 1) / (x + 1)
  set I₀ := ∫ x in (0 : ℝ)..1, x ^ k / (x + 1)
  change Real.digamma ((k + 1 : ℕ) : ℝ) + (((k + 1 : ℕ) : ℝ))⁻¹ + (-1 : ℝ) ^ (k + 1 + 1) * I₁ =
      Real.digamma ((k + 1 : ℕ) : ℝ) + (-1 : ℝ) ^ (k + 1) * I₀ +
        (1 + (-1 : ℝ) ^ (k + 1 + 1)) * (((k + 1 : ℕ) : ℝ))⁻¹
  rw [show I₁ = (((k + 1 : ℕ) : ℝ))⁻¹ - I₀ by linarith [hsum_int],
    show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ (k + 1 + 1)) by rw [pow_succ']; ring]
  ring

/-- Odd-index recurrence $G_{2n+1} = G_{2n}$ for $n \ge 1$. -/
theorem grassbergerSeq_two_mul_add_one (n : ℕ) (hn : 1 ≤ n) :
    grassbergerSeq (2 * n + 1) = grassbergerSeq (2 * n) := by
  rw [grassbergerSeq_step (2 * n) (by omega), show (-1 : ℝ) ^ (2 * n + 1) = -1 by
    rw [pow_add, pow_mul]; norm_num]; ring

/-- Even-index recurrence $G_{2n+2} = G_{2n} + \frac{2}{2n+1}$ for $n \ge 1$. -/
theorem grassbergerSeq_two_mul_add_two (n : ℕ) (hn : 1 ≤ n) :
    grassbergerSeq (2 * n + 2) = grassbergerSeq (2 * n) + 2 / ((2 * n + 1 : ℕ) : ℝ) := by
  rw [grassbergerSeq_step (2 * n + 1) (by omega), show (-1 : ℝ) ^ (2 * n + 2) = 1 by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num,
    grassbergerSeq_two_mul_add_one n hn, div_eq_mul_inv]; ring

/-- Exact Poisson expectation $\mathbb{E}_{\mathrm{Poisson}(z)}[n G_n] = z\ln z + z E_1(2z)$
for all $z > 0$ (Eq. (14)). -/
theorem poissonExpectation_mul_grassbergerSeq {z : ℝ} (hz : 0 < z) :
    poissonExpectation z (fun n ↦ (n : ℝ) * grassbergerSeq n) =
      z * Real.log z + z * Real.expIntegralE1 (2 * z) := by
  have hterm_eq : ∀ n : ℕ, (-1 : ℝ) ^ (n + 1) * (∫ x in (0 : ℝ)..1, x ^ n / (x + 1)) *
      (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) =
      (-z * Real.exp (-z)) *
        ∫ x in Ioc (0 : ℝ) 1, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hpull : (∫ x in (0 : ℝ)..1, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) =
        ((-z) ^ n / ((n.factorial : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ n / (x + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow]; ring
    rw [hpull, Nat.factorial_succ, Nat.cast_mul, pow_succ', pow_succ', neg_eq_neg_one_mul, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]; ring
  have hintegrable : ∀ n : ℕ, IntegrableOn
      (fun x : ℝ ↦ ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) (Ioc (0 : ℝ) 1) := fun n ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by norm_num)]
    exact ((((continuous_const.mul continuous_id).pow n).div_const _).continuousOn).div
      (continuousOn_id.add continuousOn_const) fun x hx ↦ by linarith [hx.1]
  have hnorm_le : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) 1,
      ‖((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)‖) ≤ z ^ n / ((n.factorial : ℕ) : ℝ) :=
    fun n ↦ by
      have hnorm : (∫ x in Ioc (0 : ℝ) 1, ‖((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)‖) ≤
          ∫ _ in Ioc (0 : ℝ) 1, z ^ n / ((n.factorial : ℕ) : ℝ) := by
        refine setIntegral_mono_on (hintegrable n).norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_mul, abs_neg,
          abs_of_pos hz, abs_of_pos hx.1, abs_of_pos (by linarith [hx.1] : 0 < x + 1),
          abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
        have hnum : z ^ n * x ^ n ≤ z ^ n :=
          mul_le_of_le_one_right (pow_nonneg hz.le _) (pow_le_one₀ hx.1.le hx.2)
        exact (div_le_self (div_nonneg (mul_nonneg (pow_nonneg hz.le _) (pow_nonneg hx.1.le _))
          (Nat.cast_nonneg _)) (by linarith [hx.1])).trans
          (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _))
      exact hnorm.trans_eq (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)]; simp)
  have hsumm_int : Summable (fun n : ℕ ↦
      ∫ x in Ioc (0 : ℝ) 1, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial z)
      fun n ↦ (norm_integral_le_integral_norm _).trans (hnorm_le n)
  have hs_rem : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * (∫ x in (0 : ℝ)..1, x ^ n / (x + 1)) *
      (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z))) :=
    (hsumm_int.mul_left (-z * Real.exp (-z))).congr fun n ↦ (hterm_eq n).symm
  have hsum_int :
      (∑' n : ℕ, ∫ x in Ioc (0 : ℝ) 1, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) =
        ∫ x in Ioc (0 : ℝ) 1, ∑' n : ℕ, ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1) :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hintegrable
      ((Real.summable_pow_div_factorial z).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le)
  have hI_val : (∫ x in Ioc (0 : ℝ) 1, ∑' n : ℕ,
      ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) =
      Real.exp z * (Real.expIntegralE1 z - Real.expIntegralE1 (2 * z)) := by
    have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, (∑' n : ℕ,
        ((-z * x) ^ n / ((n.factorial : ℕ) : ℝ)) / (x + 1)) = Real.exp (-x * z) / (x + 1) :=
      fun x _ ↦ by
        rw [tsum_div_const]
        have h0 : (∑' n : ℕ, (-x * z) ^ n / ((n.factorial : ℕ) : ℝ)) = Real.exp (-x * z) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        simpa [mul_comm] using congrArg (· / (x + 1)) h0
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hpt,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa [one_add_one_eq_two] using
      integral_Ioo_one_exp_neg_mul_div (a := (1 : ℝ)) (z := z) (by norm_num) hz
  have h_res : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (∫ x in (0 : ℝ)..1, x ^ n / (x + 1)) *
      (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z))) =
      -z * (Real.expIntegralE1 z - Real.expIntegralE1 (2 * z)) := by
    rw [tsum_congr hterm_eq, hsumm_int.tsum_mul_left (-z * Real.exp (-z)), hsum_int, hI_val]
    have he1 : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (-z * (Real.expIntegralE1 z - Real.expIntegralE1 (2 * z))) * he1
  have h_dig := poissonExpectation_mul_digamma hz
  rw [poissonExpectation_def] at h_dig ⊢
  have hsplit_fun :
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) * grassbergerSeq (n + 1)) *
        (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z)) =
        fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) * Real.digamma ((n + 1 : ℕ) : ℝ)) *
              (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) * Real.exp (-z) +
            (-1 : ℝ) ^ (n + 1) * (∫ x in (0 : ℝ)..1, x ^ n / (x + 1)) *
              (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ)) *
                Real.exp (-z)) := funext fun n ↦ by rw [grassbergerSeq_succ n]; ring
  rw [hsplit_fun, (summable_poisson_mul_digamma z).tsum_add hs_rem, h_res, h_dig]
  ring

/-- Strict negativity of the Poisson asymptotic bias of Grassberger's estimator $\hat{H}_G$ for
every $z > 0$ (line 221 of `schuermann.tex`). -/
theorem poissonBias_grassbergerG_neg {z : ℝ} (hz : 0 < z) :
    z * Real.log z - poissonExpectation z (fun n ↦ (n : ℝ) * grassbergerSeq n) < 0 := by
  rw [poissonExpectation_mul_grassbergerSeq hz]
  linarith [mul_pos hz (Real.expIntegralE1_pos (by linarith : 0 < 2 * z))]

end Papers.arxiv_2111_11175
