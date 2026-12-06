module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2110_10796.Counting
public import Papers.arxiv_2110_10796.SawtoothMeanSquare

import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2110_10796.ArithmeticBounds
import Papers.arxiv_2110_10796.CircleArithmeticTails
import Papers.arxiv_2110_10796.HilbertVaaler
import Papers.arxiv_2110_10796.VoronoiExpansion

/-!
# Almost Periodicity of the Normalized Cygan–Korányi Error Term (Proposition 2)

Proves Section 3.2 of `arXiv:2110.10796v1`: the dyadic $L^2$ mean-square bound for the Voronoi
remainder exponential sum $W_{M, X^2}(x)$ (``–``) via the
Montgomery–Vaughan Hilbert inequality and second-moment tail estimates for $r_2$, the pointwise
split (``), the quantitative dyadic $L^1$ upper-limit bound (``),
and Proposition 2 (``) on almost-periodic approximation of
$\widehat{\mathcal{E}}_1(x)$ by $\sum_{m \le M} \upphi_{1,m}(\sqrt{m}\,x)$.

## Main declarations

* `Papers.arxiv_2110_10796.voronoiRemainderCoeff`,
  `Papers.arxiv_2110_10796.voronoiRemainderCoeff_def`,
  `Papers.arxiv_2110_10796.sqfreeCore_gt_iff_exists_sq_mul`: the remainder coefficient
  $\mathbf{a}(m)$ supported on $m = \ell k^2$ with square-free core $\ell > M$.
* `Papers.arxiv_2110_10796.voronoiRemainderExpSum`,
  `Papers.arxiv_2110_10796.voronoiRemainderExpSum_def`: the Voronoi remainder exponential sum
  $W_{M, X^2}(x)$ (``).
* `Papers.arxiv_2110_10796.exists_dyadicAvg_voronoiRemainderExpSum_sq_le`: dyadic mean-square
  estimate for $W_{M, X^2}(x)$ (``).
* `Papers.arxiv_2110_10796.exists_abs_normalizedCyganError_sub_almostPeriodic_le`: pointwise
  almost-periodic approximation bound on $[X, 2X]$ (``).
* `Papers.arxiv_2110_10796.isBoundedUnder_dyadicAvg_sub_almostPeriodic`,
  `Papers.arxiv_2110_10796.isCoboundedUnder_dyadicAvg_sub_almostPeriodic`: explicit
  boundedness and coboundedness guards for the `Filter.limsup` in `Filter.atTop`.
* `Papers.arxiv_2110_10796.exists_limsup_dyadicAvg_sub_almostPeriodic_le`: quantitative
  `limsup` estimate (``).
* `Papers.arxiv_2110_10796.tendsto_limsup_dyadicAvg_sub_almostPeriodic`: **Proposition 2**
  (``), convergence of the $L^1$ approximation error to $0$ as $M \to \infty$.

## Source correspondence

Formalizes Section 3 (`Proposition 2`, ``, lines 761–778) and Section 3.2
(``–``, lines 928–1021) of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory PaperLib Set
open scoped Topology

namespace Papers.arxiv_2110_10796

/-! ### 1. Voronoi Remainder Coefficients and Exponential Sum (``) -/

/-- Arithmetic coefficient $\mathbf{a}(m)$ appearing in the remainder exponential sum
$W_{M, X^2}(x)$: equal to $r_2(m) / m$ when $1 \le m$ and $M < m.\mathrm{sqfreeCore}$, and $0$
otherwise. -/
noncomputable def voronoiRemainderCoeff (M m : ℕ) : ℝ :=
  if 1 ≤ m ∧ M < Nat.sqfreeCore m then (sumTwoSquares m : ℝ) / (m : ℝ) else 0

/-- Definitional unfolding of `voronoiRemainderCoeff`. -/
theorem voronoiRemainderCoeff_def (M m : ℕ) :
    voronoiRemainderCoeff M m =
      if 1 ≤ m ∧ M < Nat.sqfreeCore m then (sumTwoSquares m : ℝ) / (m : ℝ) else 0 := by rfl

/-- Equivalence between `1 ≤ m ∧ M < Nat.sqfreeCore m` and the condition $m = \ell k^2$ with
$\ell > M$ square-free and $k \ge 1$. -/
theorem sqfreeCore_gt_iff_exists_sq_mul {M m : ℕ} :
    (1 ≤ m ∧ M < Nat.sqfreeCore m) ↔
      ∃ ℓ k : ℕ, Squarefree ℓ ∧ M < ℓ ∧ 1 ≤ k ∧ m = ℓ * k ^ 2 := by
  constructor
  · rintro ⟨hm, hM⟩
    obtain ⟨hk, hsq, hmul⟩ := (Nat.sq_mul_squarefree_iff hm).mpr ⟨rfl, rfl⟩
    exact ⟨Nat.sqfreeCore m, Nat.sqfreeRoot m, hsq, hM, hk, by rw [mul_comm]; exact hmul.symm⟩
  · rintro ⟨ℓ, k, hℓ, hM, hk, rfl⟩
    have hm : 0 < ℓ * k ^ 2 := Nat.mul_pos (Nat.pos_of_ne_zero hℓ.ne_zero) (pow_pos hk 2)
    have hcore : ℓ = Nat.sqfreeCore (ℓ * k ^ 2) :=
      ((Nat.sq_mul_squarefree_iff hm).mp ⟨hk, hℓ, mul_comm _ _⟩).1
    exact ⟨hm, hcore ▸ hM⟩

/-- The Voronoi remainder exponential sum:
$$W_{M, X^2}(x) = \sum_{1 \le m \le X^2} \mathbf{a}(m) \exp(2\pi i \sqrt{m}\,x).$$ -/
noncomputable def voronoiRemainderExpSum (M : ℕ) (X x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
    (voronoiRemainderCoeff M m : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x)

/-- Definitional unfolding of `voronoiRemainderExpSum`. -/
theorem voronoiRemainderExpSum_def (M : ℕ) (X x : ℝ) :
    voronoiRemainderExpSum M X x =
      ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        (voronoiRemainderCoeff M m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x) := by rfl

private lemma voronoiRemainderCoeff_nonneg (M m : ℕ) : 0 ≤ voronoiRemainderCoeff M m := by
  rw [voronoiRemainderCoeff_def]
  split_ifs <;> positivity

private lemma voronoiRemainderCoeff_sq_le_ite {M k : ℕ} :
    voronoiRemainderCoeff M (k + 1) ^ 2 ≤
      if M < k + 1 then (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 := by
  rw [voronoiRemainderCoeff_def]
  split_ifs with h1 h2
  · rw [div_pow]
  · exact absurd (lt_of_lt_of_le h1.2 (Nat.sqfreeCore_le h1.1)) h2
  · rw [zero_pow two_ne_zero]; positivity
  · simp

private lemma voronoiRemainderCoeff_sq_mul_sqrt_le_ite {M k : ℕ} :
    voronoiRemainderCoeff M (k + 1) ^ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
      if M < k + 1 then
        (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
      else 0 := by
  rw [voronoiRemainderCoeff_def]
  split_ifs with h1 h2
  · have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hm_pos _).ne',
        ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hm_pos]
      norm_num
    rw [hpow, div_div_eq_mul_div, div_pow]
    ring_nf
    exact le_rfl
  · exact absurd (lt_of_lt_of_le h1.2 (Nat.sqfreeCore_le h1.1)) h2
  · rw [zero_pow two_ne_zero, zero_mul]; positivity
  · simp

private lemma continuous_voronoiRemainderExpSum (M : ℕ) (X : ℝ) :
    Continuous (voronoiRemainderExpSum M X) := by
  rw [show voronoiRemainderExpSum M X = fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      (voronoiRemainderCoeff M m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x) from
      funext (voronoiRemainderExpSum_def M X)]
  refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact continuous_const.mul Complex.continuous_ofReal

private lemma voronoiRemainderExpSum_re (M : ℕ) (X x : ℝ) :
    (voronoiRemainderExpSum M X x).re =
      ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
        voronoiRemainderCoeff M m * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x) := by
  rw [voronoiRemainderExpSum_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt (m : ℝ) : ℂ) * (x : ℂ) =
      ((2 * Real.pi * Real.sqrt (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-! ### 2. Mean-Square Estimate for $W_{M, X^2}$ (``–``) -/

private lemma exp_sqrt_mul_conj_exp_sqrt (m n : ℕ) (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (n : ℝ) * x)) =
      Complex.exp ((2 * Real.pi * Complex.I *
        ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma integral_exp_two_pi_I_sqrt_sub {m n : ℕ} (hmn : m ≠ n) (X : ℝ) :
    ∫ x in X..(2 * X),
        Complex.exp ((2 * Real.pi * Complex.I *
          ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) =
      (2 * Real.pi * Complex.I)⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * (2 * X)) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (n : ℝ) * (2 * X))) -
        Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * X) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (n : ℝ) * X))) /
        ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ)) := by
  let d : ℂ := (Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ)
  let c : ℂ := 2 * Real.pi * Complex.I * d
  have hd_real : Real.sqrt (m : ℝ) - Real.sqrt (n : ℝ) ≠ 0 := by
    intro h
    have hsq := congrArg (· ^ 2) (sub_eq_zero.mp h)
    rw [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact hmn (Nat.cast_injective hsq)
  have hd : d ≠ 0 := by
    dsimp [d]
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hd_real
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) Complex.I_ne_zero) hd
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hderiv : ∀ x ∈ Set.uIcc X (2 * X),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
    have hcx : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul c)
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (c * Complex.exp (c * (x : ℂ))) x := by
      have hs := (Complex.hasDerivAt_exp (c * (x : ℂ))).scomp x hcx
      simpa only [Function.comp_def, smul_eq_mul] using hs
    have hdiv := hexp.div_const c
    rwa [mul_div_cancel_left₀ _ hc] at hdiv
  rw [show ∫ x in X..(2 * X), Complex.exp (c * (x : ℂ)) =
      Complex.exp (c * ((2 * X : ℝ) : ℂ)) / c - Complex.exp (c * (X : ℂ)) / c from
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable X (2 * X))]
  have he2 := (exp_sqrt_mul_conj_exp_sqrt m n (2 * X)).symm
  have he1 := (exp_sqrt_mul_conj_exp_sqrt m n X).symm
  change Complex.exp (c * ((2 * X : ℝ) : ℂ)) / c - Complex.exp (c * (X : ℂ)) / c = _
  dsimp only [c, d] at he2 he1 ⊢
  rw [he2, he1]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hd]

private noncomputable def expSqrtOffDiag (a : ℕ → ℝ) (N : ℕ) (γ : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
      ((a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * γ)) *
        starRingEnd ℂ ((a n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (n : ℝ) * γ)) /
        ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ)))

private lemma integral_norm_expSqrtSum_sq_eq (a : ℕ → ℝ) (N : ℕ) (X : ℝ) :
    ((∫ x in X..(2 * X),
      ‖∑ m ∈ Finset.Icc 1 N,
        (a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      (X : ℂ) * (∑ m ∈ Finset.Icc 1 N, ((a m ^ 2 : ℝ) : ℂ)) +
        expSqrtOffDiag a N (2 * X) - expSqrtOffDiag a N X := by
  let s : Finset ℕ := Finset.Icc 1 N
  let F : ℝ → ℂ := fun x ↦ ∑ m ∈ s,
    (a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x)
  have hF_cont : Continuous F :=
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hint_real : IntervalIntegrable (fun x : ℝ ↦ ‖F x‖ ^ 2) volume X (2 * X) :=
    (hF_cont.norm.pow 2).intervalIntegrable X (2 * X)
  have hofReal : ((∫ x in X..(2 * X), ‖F x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in X..(2 * X), ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.intervalIntegral_comp_comm hint_real]
    simp [Complex.ofRealCLM_apply]
  have hpt : ∀ x : ℝ, ((‖F x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, (((a m ^ 2 : ℝ) : ℂ) + ∑ n ∈ s.erase m,
        ((a m : ℂ) * (a n : ℂ)) * Complex.exp ((2 * Real.pi * Complex.I *
          ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ))) := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    dsimp only [F]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.add_sum_erase s _ hm]
    congr 1
    · rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, exp_sqrt_mul_conj_exp_sqrt]
      simp [sq]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, exp_sqrt_mul_conj_exp_sqrt]
  have hterm_cont : ∀ m n : ℕ, Continuous fun x : ℝ ↦
      ((a m : ℂ) * (a n : ℂ)) * Complex.exp ((2 * Real.pi * Complex.I *
        ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) := fun _ _ ↦
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      Complex.continuous_ofReal))
  have houter_int : ∀ m ∈ s, IntervalIntegrable (fun x : ℝ ↦
      ((a m ^ 2 : ℝ) : ℂ) + ∑ n ∈ s.erase m, ((a m : ℂ) * (a n : ℂ)) *
        Complex.exp ((2 * Real.pi * Complex.I *
          ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)))
      volume X (2 * X) := fun m _ ↦
    intervalIntegrable_const.add
      ((continuous_finsetSum (s.erase m) fun n _ ↦ hterm_cont m n).intervalIntegrable X (2 * X))
  change ((∫ x in X..(2 * X), ‖F x‖ ^ 2 : ℝ) : ℂ) = _
  rw [hofReal, intervalIntegral.integral_congr fun x _ ↦ hpt x,
    intervalIntegral.integral_finsetSum houter_int]
  have hsplit : ∑ m ∈ s, ∫ x in X..(2 * X), (((a m ^ 2 : ℝ) : ℂ) +
      ∑ n ∈ s.erase m, ((a m : ℂ) * (a n : ℂ)) * Complex.exp ((2 * Real.pi * Complex.I *
        ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ))) =
      (X : ℂ) * (∑ m ∈ s, ((a m ^ 2 : ℝ) : ℂ)) +
        ∑ m ∈ s, ∑ n ∈ s.erase m, ((a m : ℂ) * (a n : ℂ)) *
          ∫ x in X..(2 * X), Complex.exp ((2 * Real.pi * Complex.I *
            ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) := by
    have hdiag_off : ∀ m ∈ s,
        (∫ x in X..(2 * X), (((a m ^ 2 : ℝ) : ℂ) +
          ∑ n ∈ s.erase m, ((a m : ℂ) * (a n : ℂ)) * Complex.exp ((2 * Real.pi * Complex.I *
            ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)))) =
          (X : ℂ) * ((a m ^ 2 : ℝ) : ℂ) +
            ∑ n ∈ s.erase m, ((a m : ℂ) * (a n : ℂ)) *
              ∫ x in X..(2 * X), Complex.exp ((2 * Real.pi * Complex.I *
                ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) := fun m _ ↦ by
      rw [intervalIntegral.integral_add intervalIntegrable_const
            ((continuous_finsetSum (s.erase m) fun n _ ↦
              hterm_cont m n).intervalIntegrable X (2 * X)),
        intervalIntegral.integral_const,
        intervalIntegral.integral_finsetSum fun n _ ↦
          (hterm_cont m n).intervalIntegrable X (2 * X),
        real_smul]
      congr 1
      · push_cast; ring
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl hdiag_off, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit]
  have hoff_eq :
      ∑ m ∈ s, ∑ n ∈ s.erase m, ((a m : ℂ) * (a n : ℂ)) *
        ∫ x in X..(2 * X), Complex.exp ((2 * Real.pi * Complex.I *
          ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) =
      expSqrtOffDiag a N (2 * X) - expSqrtOffDiag a N X := by
    dsimp only [expSqrtOffDiag, s]
    have hsub_term : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ (Finset.Icc 1 N).erase m,
        ((a m : ℂ) * (a n : ℂ)) *
          ∫ x in X..(2 * X), Complex.exp ((2 * Real.pi * Complex.I *
            ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) * (x : ℂ)) =
        (2 * Real.pi * Complex.I)⁻¹ *
          (((a m : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * ((2 * X : ℝ) : ℂ))) *
            starRingEnd ℂ ((a n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (n : ℝ) * ((2 * X : ℝ) : ℂ))) /
            ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) -
        (2 * Real.pi * Complex.I)⁻¹ *
          (((a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * X)) *
            starRingEnd ℂ ((a n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (n : ℝ) * X)) /
            ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) := fun m _ n hn ↦ by
      rw [integral_exp_two_pi_I_sqrt_sub (Finset.ne_of_mem_erase hn).symm X,
        map_mul, Complex.conj_ofReal, map_mul, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hsub_term m hm n hn
  rw [hoff_eq, add_sub_assoc]

private lemma norm_expSqrtOffDiag_le (a : ℕ → ℝ) (N : ℕ) (γ : ℝ) :
    ‖expSqrtOffDiag a N γ‖ ≤ (9 / 4 : ℝ) * ∑ m ∈ Finset.Icc 1 N, a m ^ 2 * Real.sqrt (m : ℝ) := by
  dsimp only [expSqrtOffDiag]
  let α : ℕ → ℂ := fun m ↦
    (a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * γ)
  have hnorm_sq : ∀ m : ℕ, ‖α m‖ ^ 2 = a m ^ 2 := fun m ↦ by
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Real.sqrt (m : ℝ) : ℂ) * (γ : ℂ) =
        ((2 * Real.pi * Real.sqrt (m : ℝ) * γ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [α]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, Complex.norm_exp_ofReal_mul_I,
      mul_one, sq_abs]
  have hhilb := norm_offDiag_sqrt_hilbert_le N α α
  have hS_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, a m ^ 2 * Real.sqrt (m : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hhilb' : ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).erase m,
      α m * starRingEnd ℂ (α n) / ((Real.sqrt (m : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))‖ ≤
      (9 * Real.pi / 2) * ∑ m ∈ Finset.Icc 1 N, a m ^ 2 * Real.sqrt (m : ℝ) := by
    refine hhilb.trans_eq ?_
    simp_rw [hnorm_sq, ← Real.sqrt_eq_rpow]
    rw [mul_assoc, Real.mul_self_sqrt hS_nn]
  have hpref : ‖(2 * Real.pi * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [norm_mul, hpref]
  refine (mul_le_mul_of_nonneg_left hhilb' (by positivity)).trans_eq ?_
  field_simp [Real.pi_ne_zero]
  ring

private lemma quarter_nine_add (u v : ℝ) :
    (u + (9 / 4 : ℝ) * v) + (9 / 4 : ℝ) * v = u + (9 / 2 : ℝ) * v := by ring

/-- Mean-square bound on $[X, 2X]$ via Hilbert's inequality for any real-coefficient exponential
sum with frequencies $\sqrt{m}$ ($1 \le m \le N$). -/
theorem integral_norm_expSqrtSum_sq_le (a : ℕ → ℝ) (N : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∫ x in X..(2 * X),
        ‖∑ m ∈ Finset.Icc 1 N,
          (a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x)‖ ^ 2 ≤
      X * (∑ m ∈ Finset.Icc 1 N, a m ^ 2) +
        (9 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 N, a m ^ 2 * Real.sqrt (m : ℝ) := by
  have hint_nn : 0 ≤ ∫ x in X..(2 * X),
      ‖∑ m ∈ Finset.Icc 1 N,
        (a m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * Real.sqrt (m : ℝ) * x)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  rw [← Real.norm_of_nonneg hint_nn, ← Complex.norm_real, integral_norm_expSqrtSum_sq_eq a N X]
  have hD : ‖(X : ℂ) * (∑ m ∈ Finset.Icc 1 N, ((a m ^ 2 : ℝ) : ℂ))‖ =
      X * ∑ m ∈ Finset.Icc 1 N, a m ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hX (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add hD.le (norm_expSqrtOffDiag_le a N (2 * X)))
    (norm_expSqrtOffDiag_le a N X)).trans_eq ?_
  exact quarter_nine_add _ _

private lemma sum_voronoiRemainderCoeff_sq_le {C : ℝ}
    (hbd : ∀ M : ℕ, 1 ≤ M →
      ∑' m : ℕ, (if M < m + 1 then
        (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
        C * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))))
    (hsum : Summable fun m : ℕ ↦ (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2)
    {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, voronoiRemainderCoeff M m ^ 2 ≤
      C * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))) := by
  have hshift : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 K, voronoiRemainderCoeff M m ^ 2 =
        ∑ k ∈ Finset.range K, voronoiRemainderCoeff M (k + 1) ^ 2 := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), Finset.sum_range_succ, ih]
  have htail_sum : Summable fun m : ℕ ↦ if M < m + 1 then
      (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 else 0 :=
    hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]
  calc ∑ m ∈ Finset.Icc 1 N, voronoiRemainderCoeff M m ^ 2
      = ∑ k ∈ Finset.range N, voronoiRemainderCoeff M (k + 1) ^ 2 := hshift N
    _ ≤ ∑ k ∈ Finset.range N, (if M < k + 1 then
          (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) :=
        Finset.sum_le_sum fun _ _ ↦ voronoiRemainderCoeff_sq_le_ite
    _ ≤ ∑' k : ℕ, (if M < k + 1 then
          (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) :=
        htail_sum.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
    _ ≤ C * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))) := hbd M hM

private lemma sum_voronoiRemainderCoeff_sq_mul_sqrt_le {C : ℝ}
    (hbd : ∀ M : ℕ, 1 ≤ M →
      ∑' m : ℕ, (if M < m + 1 then
        (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) else 0) ≤
        C * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (M : ℝ))))
    (hsum : Summable fun m : ℕ ↦
      (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ) ≤
      C * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (M : ℝ))) := by
  have hshift : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 K, voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ) =
        ∑ k ∈ Finset.range K, voronoiRemainderCoeff M (k + 1) ^ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
    fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), Finset.sum_range_succ, ih]
  have htail_sum : Summable fun m : ℕ ↦ if M < m + 1 then
      (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) else 0 :=
    hsum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]
  calc ∑ m ∈ Finset.Icc 1 N, voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ)
      = ∑ k ∈ Finset.range N,
          voronoiRemainderCoeff M (k + 1) ^ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := hshift N
    _ ≤ ∑ k ∈ Finset.range N, (if M < k + 1 then
          (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) else 0) :=
        Finset.sum_le_sum fun _ _ ↦ voronoiRemainderCoeff_sq_mul_sqrt_le_ite
    _ ≤ ∑' k : ℕ, (if M < k + 1 then
          (sumTwoSquares (k + 1) : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) else 0) :=
        htail_sum.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
    _ ≤ C * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (M : ℝ))) := hbd M hM

/-- Dyadic mean-square bound for the Voronoi remainder exponential sum:
there exists an absolute constant $C > 0$ such that for all integers $M \ge 1$ and all
$X \ge 2$ with $X > M^{1/2}$,
$$\frac{1}{X} \int_X^{2X} \|W_{M, X^2}(x)\|^2\,dx \le C M^{-1} \log(2M).$$ -/
theorem exists_dyadicAvg_voronoiRemainderExpSum_sq_le :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M → ∀ X : ℝ, (M : ℝ) ^ (1 / 2 : ℝ) < X → 2 ≤ X →
      (1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ^ 2 ≤
        C * (M : ℝ)⁻¹ * Real.log (2 * (M : ℝ)) := by
  obtain ⟨C₂, hC₂, hsum₂, hbd₂⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  obtain ⟨C₃, hC₃, hsum₃, hbd₃⟩ := exists_tsum_tail_sumTwoSquares_sq_div_three_halves
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let A : ℝ := 1 + (Real.log 2)⁻¹
  refine ⟨(C₂ + (9 / 2 : ℝ) * C₃) * A, by positivity, fun M hM X hMX _ ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hX_pos : 0 < X := lt_trans (Real.rpow_pos_of_pos hM_pos _) hMX
  have hW_int : ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ^ 2 ≤
      X * (∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, voronoiRemainderCoeff M m ^ 2) +
        (9 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
          voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ) := by
    simpa [voronoiRemainderExpSum_def] using
      integral_norm_expSqrtSum_sq_le (voronoiRemainderCoeff M) ⌊X ^ 2⌋₊ hX_pos.le
  have hXinv_le : X⁻¹ ≤ (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hM_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos _) hMX.le
  have hM_mul : (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ)) = (M : ℝ)⁻¹ := by
    rw [← Real.rpow_add hM_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hS3_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
      voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have h1log : 1 + Real.log (2 * (M : ℝ)) ≤ A * Real.log (2 * (M : ℝ)) := by
    have hlog2M : Real.log 2 ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_le_log zero_lt_two (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM])
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (2 * (M : ℝ)) := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]
      exact hlog2M
    dsimp [A]; linarith
  calc (1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ^ 2
      ≤ (1 / X) * (X * (∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, voronoiRemainderCoeff M m ^ 2) +
          (9 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
            voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_int (by positivity)
    _ = ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, voronoiRemainderCoeff M m ^ 2 +
          (9 / 2 : ℝ) * X⁻¹ * ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
            voronoiRemainderCoeff M m ^ 2 * Real.sqrt (m : ℝ) := by
        field_simp [hX_pos.ne']
    _ ≤ C₂ * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))) +
          (9 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C₃ * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (M : ℝ)))) :=
        add_le_add (sum_voronoiRemainderCoeff_sq_le hbd₂ hsum₂ hM ⌊X ^ 2⌋₊)
          (mul_le_mul (mul_le_mul_of_nonneg_left hXinv_le (by positivity))
            (sum_voronoiRemainderCoeff_sq_mul_sqrt_le hbd₃ hsum₃ hM ⌊X ^ 2⌋₊)
            hS3_nn (by positivity))
    _ = (C₂ + (9 / 2 : ℝ) * C₃) * (M : ℝ)⁻¹ * (1 + Real.log (2 * (M : ℝ))) := by
        rw [show (9 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
            (C₃ * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log (2 * (M : ℝ)))) =
            ((9 / 2 : ℝ) * C₃) * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(1 / 2 : ℝ))) *
              (1 + Real.log (2 * (M : ℝ))) by ring, hM_mul]
        ring
    _ ≤ (C₂ + (9 / 2 : ℝ) * C₃) * (M : ℝ)⁻¹ * (A * Real.log (2 * (M : ℝ))) := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
        gcongr
    _ = (C₂ + (9 / 2 : ℝ) * C₃) * A * (M : ℝ)⁻¹ * Real.log (2 * (M : ℝ)) := by ring

/-! ### 3. Pointwise Split (``), `limsup` (``), and Proposition 2 -/

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have h1 : δ * Real.log x ≤ x ^ δ := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
    rw [Real.log_rpow hx] at h
    linarith
  calc Real.log x = δ⁻¹ * (δ * Real.log x) := by rw [inv_mul_cancel_left₀ hδ.ne']
    _ ≤ δ⁻¹ * x ^ δ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

private lemma voronoiCosSum_split_gt (M : ℕ) (X x : ℝ) :
    ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ ¬ Nat.sqfreeCore n ≤ M),
        (sumTwoSquares n : ℝ) / (n : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (n : ℝ) * x) =
      (voronoiRemainderExpSum M X x).re := by
  rw [voronoiRemainderExpSum_re, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [voronoiRemainderCoeff_def]
  by_cases hgt : M < Nat.sqfreeCore n
  · have hnot : ¬ Nat.sqfreeCore n ≤ M := not_le.mpr hgt
    simp [hn1, hgt, hnot]
  · have hle : Nat.sqfreeCore n ≤ M := not_lt.mp hgt
    simp [hgt, hle]

private lemma mem_range_floor_div_sqrt_iff {X : ℝ} (hX : 0 ≤ X) {m k : ℕ} (hm : 1 ≤ m) :
    k ∈ Finset.range ⌊X / Real.sqrt (m : ℝ)⌋₊ ↔ m * (k + 1) ^ 2 ≤ ⌊X ^ 2⌋₊ := by
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmp
  rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff (div_nonneg hX hsq.le),
    le_div_iff₀ hsq, ← sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) hsq.le) hX,
    mul_pow, Real.sq_sqrt hmp.le, mul_comm, ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.le_floor_iff (sq_nonneg X)]

private lemma voronoiCosSum_fiber_eq {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) (x : ℝ) :
    -(Real.sqrt 2 / Real.pi) *
        ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n = m),
          (sumTwoSquares n : ℝ) / (n : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (n : ℝ) * x) =
      -(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) *
        ∑ k ∈ Finset.range ⌊X / Real.sqrt (m : ℝ)⌋₊,
          (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
            Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (Real.sqrt (m : ℝ) * x)) := by
  by_cases hm_sq : Squarefree m
  · rw [ArithmeticFunction.moebiusSq_apply_of_squarefree hm_sq, (Nat.cast_one (R := ℝ)),
      mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (M := ℝ) (fun n ↦ Nat.sqfreeRoot n - 1) (fun k ↦ m * (k + 1) ^ 2)
      (fun n hn ↦ ?_) (fun k hk ↦ ?_) (fun n hn ↦ ?_) (fun k _ ↦ ?_) (fun n hn ↦ ?_)
    · obtain ⟨hn_Icc, hcore⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn_Icc
      have hb : 1 ≤ Nat.sqfreeRoot n := Nat.sqfreeRoot_pos hn1
      rw [mem_range_floor_div_sqrt_iff hX hm, Nat.sub_add_cancel hb, ← hcore,
        mul_comm, Nat.sqfreeRoot_sq_mul_sqfreeCore]
      exact hnX
    · have hkX := (mem_range_floor_div_sqrt_iff hX hm).mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hm (pow_pos (Nat.succ_pos k) 2), hkX⟩, ?_⟩
      rw [mul_comm, Nat.sqfreeCore_sq_mul_of_squarefree hm_sq (Nat.succ_pos k)]
    · obtain ⟨hn_Icc, hcore⟩ := Finset.mem_filter.mp hn
      have hb : 1 ≤ Nat.sqfreeRoot n := Nat.sqfreeRoot_pos (Finset.mem_Icc.mp hn_Icc).1
      rw [Nat.sub_add_cancel hb, ← hcore, mul_comm, Nat.sqfreeRoot_sq_mul_sqfreeCore]
    · rw [mul_comm, Nat.sqfreeRoot_sq_mul_of_squarefree (k + 1) hm_sq, Nat.add_sub_cancel]
    · obtain ⟨hn_Icc, hcore⟩ := Finset.mem_filter.mp hn
      have hb : 1 ≤ Nat.sqfreeRoot n := Nat.sqfreeRoot_pos (Finset.mem_Icc.mp hn_Icc).1
      have hn_eq : m * Nat.sqfreeRoot n ^ 2 = n := by
        rw [← hcore, mul_comm, Nat.sqfreeRoot_sq_mul_sqfreeCore]
      have hn_cast : (n : ℝ) = (m : ℝ) * (Nat.sqfreeRoot n : ℝ) ^ 2 := by
        exact_mod_cast hn_eq.symm
      have hcos_eq : 2 * Real.pi * Real.sqrt (n : ℝ) * x =
          2 * Real.pi * (Nat.sqfreeRoot n : ℝ) * (Real.sqrt (m : ℝ) * x) := by
        rw [Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore, hcore]
        ring
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr_ne : (Nat.sqfreeRoot n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.sub_add_cancel hb, hcos_eq, hn_eq, hn_cast]
      field_simp [hm_ne, hr_ne]
  · rw [ArithmeticFunction.moebiusSq_apply_of_not_squarefree hm_sq, Nat.cast_zero, zero_div,
      mul_zero, zero_mul]
    suffices h0 : ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n = m),
        (sumTwoSquares n : ℝ) / (n : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (n : ℝ) * x) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    exact absurd ((Finset.mem_filter.mp hn).2 ▸ Nat.squarefree_sqfreeCore n) hm_sq

private lemma abs_almostPeriodicComponent_sub_partial_le {C_tail : ℝ}
    (htail : ∀ (m : ℕ) (y : ℝ), 1 ≤ m → 1 ≤ y →
      ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
        C_tail * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3)
    {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hy1 : 1 ≤ X / Real.sqrt (m : ℝ)) (x : ℝ) :
    |almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) -
        (-(Real.sqrt 2 / Real.pi) * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) *
          ∑ k ∈ Finset.range ⌊X / Real.sqrt (m : ℝ)⌋₊,
            (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
              Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (Real.sqrt (m : ℝ) * x)))| ≤
      (Real.sqrt 2 / Real.pi) * C_tail *
        ((sumTwoSquares m : ℝ) / (m : ℝ)) * Real.sqrt (m : ℝ) * X⁻¹ *
        (Real.log (2 * (X / Real.sqrt (m : ℝ)))) ^ 3 := by
  let y : ℝ := X / Real.sqrt (m : ℝ)
  let t : ℝ := Real.sqrt (m : ℝ) * x
  let g : ℕ → ℝ := fun k ↦
    (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t)
  have hmaj := summable_sumTwoSquares_mul_sq_div_sq hm
  have hg_bd : ∀ k : ℕ, ‖g k‖ ≤ (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    fun k ↦ by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hg_sum : Summable g := hmaj.of_norm_bounded hg_bd
  let g₁ : ℕ → ℝ := fun k ↦ if k ∈ Finset.range ⌊y⌋₊ then g k else 0
  let g₂ : ℕ → ℝ := fun k ↦ if k ∈ Finset.range ⌊y⌋₊ then 0 else g k
  have hg₁_sum : Summable g₁ := hmaj.of_norm_bounded fun k ↦ by
    dsimp only [g₁]
    split_ifs with hk
    · exact hg_bd k
    · rw [norm_zero]; positivity
  have hg₂_sum : Summable g₂ := hmaj.of_norm_bounded fun k ↦ by
    dsimp only [g₂]
    split_ifs with hk
    · rw [norm_zero]; positivity
    · exact hg_bd k
  have hsplit_tsum : (∑' k : ℕ, g k) - ∑ k ∈ Finset.range ⌊y⌋₊, g k = ∑' k : ℕ, g₂ k := by
    have hadd : g = fun k ↦ g₁ k + g₂ k := funext fun k ↦ by
      dsimp only [g₁, g₂]; split_ifs <;> simp
    have hsum₁ : ∑' k : ℕ, g₁ k = ∑ k ∈ Finset.range ⌊y⌋₊, g k := by
      rw [tsum_eq_sum (s := Finset.range ⌊y⌋₊) fun k hk ↦ by simp only [g₁, hk, ↓reduceIte]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp only [g₁, hk, ↓reduceIte]
    conv_lhs => enter [1]; rw [hadd]
    rw [hg₁_sum.tsum_add hg₂_sum, hsum₁, add_sub_cancel_left]
  have hmaj₂ : Summable fun k : ℕ ↦
      if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 :=
    hmaj.of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs]
      split_ifs with hyk
      · exact (abs_of_nonneg (by positivity)).le
      · rw [abs_zero]; positivity
  have hg₂_le : ∀ k : ℕ, ‖g₂ k‖ ≤
      if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0 := fun k ↦ by
    have hiff : k ∉ Finset.range ⌊y⌋₊ ↔ y < ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.mem_range, not_lt, ← Nat.lt_succ_iff, Nat.floor_lt (by linarith : 0 ≤ y)]
    dsimp only [g₂]
    by_cases hk : k ∈ Finset.range ⌊y⌋₊
    · have hnot : ¬ y < ((k + 1 : ℕ) : ℝ) := fun h ↦ hiff.mpr h hk
      simp only [hk, hnot, ↓reduceIte, norm_zero, le_refl]
    · have hyk : y < ((k + 1 : ℕ) : ℝ) := hiff.mp hk
      simp only [hk, hyk, ↓reduceIte]
      exact hg_bd k
  have htsum_bd : |∑' k : ℕ, g₂ k| ≤
      C_tail * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3 := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hg₂_sum.norm).trans
      ((hg₂_sum.norm.tsum_le_tsum hg₂_le hmaj₂).trans (htail m y hm hy1))
  have hmoeb_le : (ArithmeticFunction.moebiusSq m : ℝ) ≤ 1 := by
    by_cases hsq : Squarefree m
    · simp [ArithmeticFunction.moebiusSq_apply_of_squarefree hsq]
    · simp [ArithmeticFunction.moebiusSq_apply_of_not_squarefree hsq]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hX_pos : 0 < X := by
    have : 0 < X / Real.sqrt (m : ℝ) := lt_of_lt_of_le zero_lt_one hy1
    exact (div_pos_iff_of_pos_right hsq_pos).mp this
  rw [almostPeriodicComponent_def, ← mul_sub, hsplit_tsum, abs_mul, abs_mul, abs_neg,
    abs_of_pos (div_pos (Real.sqrt_pos.mpr zero_lt_two) Real.pi_pos),
    abs_of_nonneg (by positivity)]
  have hstep1 : ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) ≤ 1 / (m : ℝ) :=
    div_le_div_of_nonneg_right hmoeb_le hm_pos.le
  have hnn_rhs : 0 ≤ C_tail * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3 :=
    (abs_nonneg _).trans htsum_bd
  calc Real.sqrt 2 / Real.pi * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ)) * |∑' k : ℕ, g₂ k|
      ≤ Real.sqrt 2 / Real.pi * (1 / (m : ℝ)) *
          (C_tail * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity)) htsum_bd
          (abs_nonneg _) (by positivity)
    _ = (Real.sqrt 2 / Real.pi) * C_tail *
          ((sumTwoSquares m : ℝ) / (m : ℝ)) * Real.sqrt (m : ℝ) * X⁻¹ *
          (Real.log (2 * (X / Real.sqrt (m : ℝ)))) ^ 3 := by
        dsimp only [y]
        field_simp [Real.pi_ne_zero, hm_pos.ne', hsq_pos.ne', hX_pos.ne']

private lemma exists_voronoiCosSum_almostPeriodic_diff_le :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ {X : ℝ}, (M : ℝ) ^ (1 / 2 : ℝ) < X → 2 ≤ X → ∀ x : ℝ,
      |(∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)) -
          (-(Real.sqrt 2 / Real.pi) *
            ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
              (sumTwoSquares n : ℝ) / (n : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (n : ℝ) * x))| ≤
        (Real.sqrt 2 / Real.pi) * ‖voronoiRemainderExpSum M X x‖ +
          C * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 4 := by
  obtain ⟨C_t, hC_t, htail_full⟩ := exists_tsum_tail_sumTwoSquares_mul_sq_div_sq
  obtain ⟨C_l, hC_l, hlog_sum⟩ := exists_sum_sumTwoSquares_div_le_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₀ : ℝ := 2 + (Real.log 2)⁻¹
  refine ⟨8 * (Real.sqrt 2 / Real.pi) * C_t * C_l * B₀, by positivity,
    fun {M} hM {X} hMX hX2 x ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htail : ∀ (m : ℕ) (y : ℝ), 1 ≤ m → 1 ≤ y →
      ∑' k : ℕ, (if y < ((k + 1 : ℕ) : ℝ) then
        (sumTwoSquares (m * (k + 1) ^ 2) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 else 0) ≤
        C_t * (sumTwoSquares m : ℝ) * y⁻¹ * (Real.log (2 * y)) ^ 3 :=
    fun m y hm hy ↦ (htail_full m y hm hy).2
  let term : ℕ → ℝ := fun n ↦
    (sumTwoSquares n : ℝ) / (n : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (n : ℝ) * x)
  have hsplit_all : ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, term n =
      (∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n ≤ M), term n) +
        (voronoiRemainderExpSum M X x).re := by
    rw [← voronoiCosSum_split_gt M X x]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊X ^ 2⌋₊)
      (fun n ↦ Nat.sqfreeCore n ≤ M) term).symm
  have hfiber : -(Real.sqrt 2 / Real.pi) *
        ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n ≤ M), term n =
      ∑ m ∈ Finset.Icc 1 M, -(Real.sqrt 2 / Real.pi) *
        ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n = m), term n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.sqfreeCore) (t := Finset.Icc 1 M)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨Nat.sqfreeCore_pos n, (Finset.mem_filter.mp hn).2⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 2
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hn, _⟩, heq⟩ ↦ ⟨hn, heq⟩,
      fun ⟨hn, heq⟩ ↦ ⟨⟨hn, heq ▸ (Finset.mem_Icc.mp hm).2⟩, heq⟩⟩
  have hdiff_eq :
      (∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)) -
          (-(Real.sqrt 2 / Real.pi) * ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, term n) =
        (∑ m ∈ Finset.Icc 1 M, (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) -
          (-(Real.sqrt 2 / Real.pi) *
            ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n = m), term n))) +
          (Real.sqrt 2 / Real.pi) * (voronoiRemainderExpSum M X x).re := by
    rw [hsplit_all, mul_add, hfiber, Finset.sum_sub_distrib]
    ring
  have hm_term_bd : ∀ m ∈ Finset.Icc 1 M,
      |almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) -
          (-(Real.sqrt 2 / Real.pi) *
            ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n = m), term n)| ≤
        8 * (Real.sqrt 2 / Real.pi) * C_t * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 3 *
          ((sumTwoSquares m : ℝ) / (m : ℝ)) := fun m hm ↦ by
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hmM)
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hm1)
    have hy1 : 1 ≤ X / Real.sqrt (m : ℝ) := by
      rw [one_le_div (by positivity)]
      exact hsqrt_le.trans hMX.le
    have hlog_y : (Real.log (2 * (X / Real.sqrt (m : ℝ)))) ^ 3 ≤ 8 * (Real.log X) ^ 3 := by
      have h2y_le : 2 * (X / Real.sqrt (m : ℝ)) ≤ X ^ 2 := by
        have hdiv : X / Real.sqrt (m : ℝ) ≤ X := div_le_self hX_pos.le hsqrt_ge1
        nlinarith
      have hlog_le : Real.log (2 * (X / Real.sqrt (m : ℝ))) ≤ 2 * Real.log X :=
        (Real.log_le_log (by positivity) h2y_le).trans_eq
          (by rw [Real.log_pow, Nat.cast_ofNat])
      exact (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 3).trans_eq (by ring)
    rw [voronoiCosSum_fiber_eq hm1 hX_pos.le x]
    calc |almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) - _|
        ≤ (Real.sqrt 2 / Real.pi) * C_t * ((sumTwoSquares m : ℝ) / (m : ℝ)) *
            Real.sqrt (m : ℝ) * X⁻¹ * (Real.log (2 * (X / Real.sqrt (m : ℝ)))) ^ 3 :=
          abs_almostPeriodicComponent_sub_partial_le htail hm1 hy1 x
      _ ≤ (Real.sqrt 2 / Real.pi) * C_t * ((sumTwoSquares m : ℝ) / (m : ℝ)) *
            (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (8 * (Real.log X) ^ 3) := by
          have : 0 ≤ Real.log (2 * (X / Real.sqrt (m : ℝ))) := Real.log_nonneg (by linarith)
          gcongr
      _ = 8 * (Real.sqrt 2 / Real.pi) * C_t * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 3 *
            ((sumTwoSquares m : ℝ) / (m : ℝ)) := by ring
  have h1logM : 1 + Real.log (M : ℝ) ≤ B₀ * Real.log X := by
    have hMX2 : (M : ℝ) ≤ X ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hMX.le 2
      rwa [← Real.sqrt_eq_rpow, Real.sq_sqrt hM_pos.le] at hsq
    have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log X :=
      (Real.log_le_log hM_pos hMX2).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log X := by
      rw [← div_eq_inv_mul, one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) hX2
    dsimp only [B₀]
    linarith
  have hsum_bd :
      |∑ m ∈ Finset.Icc 1 M, (almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) -
          (-(Real.sqrt 2 / Real.pi) *
            ∑ n ∈ (Finset.Icc 1 ⌊X ^ 2⌋₊).filter (fun n ↦ Nat.sqfreeCore n = m), term n))| ≤
        8 * (Real.sqrt 2 / Real.pi) * C_t * C_l * B₀ *
          (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 4 := by
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    calc |∑ m ∈ Finset.Icc 1 M, _|
        ≤ ∑ m ∈ Finset.Icc 1 M, |almostPeriodicComponent m (Real.sqrt (m : ℝ) * x) - _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M,
            8 * (Real.sqrt 2 / Real.pi) * C_t * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 3 *
              ((sumTwoSquares m : ℝ) / (m : ℝ)) := Finset.sum_le_sum hm_term_bd
      _ = 8 * (Real.sqrt 2 / Real.pi) * C_t * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 3 *
            ∑ m ∈ Finset.Icc 1 M, (sumTwoSquares m : ℝ) / (m : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * (Real.sqrt 2 / Real.pi) * C_t * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 3 *
            (C_l * (1 + Real.log (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (hlog_sum M hM) (by positivity)
      _ ≤ 8 * (Real.sqrt 2 / Real.pi) * C_t * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 3 *
            (C_l * (B₀ * Real.log X)) := by
          have : 0 ≤ 1 + Real.log (M : ℝ) :=
            add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM))
          gcongr
      _ = 8 * (Real.sqrt 2 / Real.pi) * C_t * C_l * B₀ *
            (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 4 := by ring
  have hrem_bd : |(Real.sqrt 2 / Real.pi) * (voronoiRemainderExpSum M X x).re| ≤
      (Real.sqrt 2 / Real.pi) * ‖voronoiRemainderExpSum M X x‖ := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  change |(∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)) -
      (-(Real.sqrt 2 / Real.pi) * ∑ n ∈ Finset.Icc 1 ⌊X ^ 2⌋₊, term n)| ≤ _
  rw [hdiff_eq]
  exact ((abs_add_le _ _).trans (add_le_add hsum_bd hrem_bd)).trans_eq (add_comm _ _)

/-- Pointwise almost-periodic approximation bound on $[X, 2X]$: for every $\varepsilon > 0$,
there exists $C > 0$ such that for all integers $M \ge 1$, all $X \ge 2$ with $X > M^{1/2}$, and
all $x \in [X, 2X]$,
$$\Big|\widehat{\mathcal{E}}_1(x) - \sum_{1 \le m \le M} \upphi_{1,m}(\sqrt{m}\,x)\Big|
  \le C \Big(\|W_{M, X^2}(x)\| + x^{-2}|T(x^2)| + M^{1/2} X^{-1+\varepsilon}\Big).$$ -/
theorem exists_abs_normalizedCyganError_sub_almostPeriodic_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ {X x : ℝ}, (M : ℝ) ^ (1 / 2 : ℝ) < X → 2 ≤ X →
      X ≤ x → x ≤ 2 * X →
      |normalizedCyganError x -
          ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)| ≤
        C * (‖voronoiRemainderExpSum M X x‖ + x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| +
          (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε)) := by
  obtain ⟨C_v, hC_v, hvor⟩ := exists_normalizedCyganError_voronoi_expansion hε
  obtain ⟨C_a, hC_a, hap⟩ := exists_voronoiCosSum_almostPeriodic_diff_le
  let K_ε : ℝ := C_v + C_a * (4 / ε) ^ 4
  let C : ℝ := max (max (Real.sqrt 2 / Real.pi) 2) K_ε
  have hC_pos : 0 < C := lt_of_lt_of_le two_pos (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun {M} hM {X x} hMX hX2 hXx hxX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le hX_pos hXx
  let S : ℝ := ∑ m ∈ Finset.Icc 1 ⌊X ^ 2⌋₊,
    (sumTwoSquares m : ℝ) / (m : ℝ) * Real.cos (2 * Real.pi * Real.sqrt (m : ℝ) * x)
  let A : ℝ := ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)
  have hsplit : normalizedCyganError x - A =
      (normalizedCyganError x -
        (-(Real.sqrt 2 / Real.pi) * S - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))) -
      (A - (-(Real.sqrt 2 / Real.pi) * S)) -
      2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2) := by ring
  have hv := hvor (by linarith : 1 ≤ X) hXx hxX
  have ha := hap hM hMX hX2 x
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hlog4 : X⁻¹ * (Real.log X) ^ 4 ≤ (4 / ε) ^ 4 * X ^ (-1 + ε) := by
    have hlog1 : Real.log X ≤ (ε / 4)⁻¹ * X ^ (ε / 4) := log_le_inv_mul_rpow hX_pos (by positivity)
    have hpow4 : (Real.log X) ^ 4 ≤ (4 / ε) ^ 4 * X ^ ε := by
      calc (Real.log X) ^ 4
          ≤ ((ε / 4)⁻¹ * X ^ (ε / 4)) ^ 4 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 4
        _ = (4 / ε) ^ 4 * (X ^ (ε / 4)) ^ (4 : ℝ) := by
            rw [mul_pow, show (ε / 4)⁻¹ = 4 / ε by field_simp [hε.ne'], Real.rpow_ofNat]
        _ = (4 / ε) ^ 4 * X ^ ε := by
            rw [← Real.rpow_mul hX_pos.le, show (ε / 4) * 4 = ε by ring]
    have hXinv : X⁻¹ * X ^ ε = X ^ (-1 + ε) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hX_pos]
    calc X⁻¹ * (Real.log X) ^ 4
        ≤ X⁻¹ * ((4 / ε) ^ 4 * X ^ ε) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ = (4 / ε) ^ 4 * (X⁻¹ * X ^ ε) := by ring
      _ = (4 / ε) ^ 4 * X ^ (-1 + ε) := by rw [hXinv]
  have hv_le : C_v * X ^ (-1 + ε) ≤ C_v * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε) := by
    have : 0 ≤ X ^ (-1 + ε) := Real.rpow_nonneg hX_pos.le _
    calc C_v * X ^ (-1 + ε) = C_v * 1 * X ^ (-1 + ε) := by ring
      _ ≤ C_v * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε) := by gcongr
  have htail_le : C_a * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 4 ≤
      C_a * (4 / ε) ^ 4 * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε) := by
    calc C_a * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 4
        = C_a * (M : ℝ) ^ (1 / 2 : ℝ) * (X⁻¹ * (Real.log X) ^ 4) := by ring
      _ ≤ C_a * (M : ℝ) ^ (1 / 2 : ℝ) * ((4 / ε) ^ 4 * X ^ (-1 + ε)) :=
          mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = C_a * (4 / ε) ^ 4 * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε) := by ring
  have hsaw_abs : |2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| =
      2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  have hC1 : Real.sqrt 2 / Real.pi ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : (2 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : K_ε ≤ C := le_max_right _ _
  change |normalizedCyganError x - A| ≤ _
  rw [hsplit]
  calc |_ - _ - _|
      ≤ |_ - _| + |2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2)| := abs_sub _ _
    _ ≤ (|normalizedCyganError x -
          (-(Real.sqrt 2 / Real.pi) * S - 2 * x ^ (-2 : ℝ) * sawtoothCircleSum (x ^ 2))| +
          |A - (-(Real.sqrt 2 / Real.pi) * S)|) +
          2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) := by
        rw [hsaw_abs]; exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (C_v * X ^ (-1 + ε) +
          ((Real.sqrt 2 / Real.pi) * ‖voronoiRemainderExpSum M X x‖ +
            C_a * (M : ℝ) ^ (1 / 2 : ℝ) * X⁻¹ * (Real.log X) ^ 4)) +
          2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) :=
        add_le_add (add_le_add hv ha) le_rfl
    _ ≤ (Real.sqrt 2 / Real.pi) * ‖voronoiRemainderExpSum M X x‖ +
          2 * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) +
          K_ε * ((M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε)) := by
        dsimp only [K_ε]; linarith [hv_le, htail_le]
    _ ≤ C * ‖voronoiRemainderExpSum M X x‖ +
          C * (x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) +
          C * ((M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε)) := by
        have hnn1 : 0 ≤ ‖voronoiRemainderExpSum M X x‖ := norm_nonneg _
        have hnn2 : 0 ≤ x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| := by positivity
        have hnn3 : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε) := by positivity
        gcongr
    _ = C * (‖voronoiRemainderExpSum M X x‖ + x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| +
          (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + ε)) := by ring

/-- Interval integrability on $[X, 2X]$ ($X \ge 2$) of the weighted sawtooth sum
$x^{-2} |T(x^2)|$. -/
theorem intervalIntegrable_inv_sq_mul_abs_sawtoothCircleSum {X : ℝ} (hX : 2 ≤ X) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)
      volume X (2 * X) := by
  obtain ⟨C_s, _, hsaw_bd⟩ := abs_inv_sq_mul_sawtoothCircleSum_le
  have hX_pos : 0 < X := by linarith
  let g : ℝ → ℝ := fun x ↦
    ∑ m ∈ Finset.Icc 0 ⌊4 * X ^ 2⌋₊,
      if (m : ℝ) ≤ x ^ 2 then
        (sumTwoSquares m : ℝ) * sawtoothPsi (Real.sqrt ((x ^ 2) ^ 2 - (m : ℝ) ^ 2))
      else 0
  have hmeas_psi : Measurable sawtoothPsi := by
    rw [show sawtoothPsi = fun t : ℝ ↦ t - (⌊t⌋ : ℝ) - 1 / 2 from funext sawtoothPsi_def]
    exact (measurable_id.sub (measurable_from_top.comp (Int.measurable_floor (R := ℝ)))).sub
      measurable_const
  have hmeas_g : Measurable g :=
    Finset.measurable_sum _ fun _ _ ↦ Measurable.ite
      (measurableSet_le measurable_const (measurable_id.pow_const 2))
      (measurable_const.mul (hmeas_psi.comp (Real.continuous_sqrt.measurable.comp
        (((measurable_id.pow_const 2).pow_const 2).sub measurable_const))))
      measurable_const
  have hrpow_cont : ContinuousOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioc X (2 * X)) :=
    fun y hy ↦ (continuousAt_id.rpow_const (Or.inl (lt_trans hX_pos hy.1).ne')).continuousWithinAt
  have hmeas_T : AEStronglyMeasurable (fun x : ℝ ↦ sawtoothCircleSum (x ^ 2))
      (volume.restrict (Set.Ioc X (2 * X))) := by
    refine hmeas_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    dsimp only [g]
    rw [sawtoothCircleSum_def]
    have hx2_le : x ^ 2 ≤ 4 * X ^ 2 := by nlinarith [hx.1, hx.2]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and]
    exact ⟨fun ⟨_, hm⟩ ↦ (Nat.le_floor_iff (sq_nonneg x)).mpr hm,
      fun hm ↦ ⟨hm.trans (Nat.floor_mono hx2_le), (Nat.le_floor_iff (sq_nonneg x)).mp hm⟩⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C_s)).mono'
    ((hrpow_cont.aestronglyMeasurable measurableSet_Ioc).mul hmeas_T.norm)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hx_pos : 0 < x := lt_trans hX_pos hx.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), abs_abs]
  simpa [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)] using hsaw_bd x hx1

private lemma dyadicAvg_norm_voronoiRemainderExpSum_le {C_W : ℝ} (hC_W : 0 < C_W)
    (hW : ∀ M : ℕ, 1 ≤ M → ∀ X : ℝ, (M : ℝ) ^ (1 / 2 : ℝ) < X → 2 ≤ X →
      (1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ^ 2 ≤
        C_W * (M : ℝ)⁻¹ * Real.log (2 * (M : ℝ)))
    {M : ℕ} (hM : 1 ≤ M) {X : ℝ} (hMX : (M : ℝ) ^ (1 / 2 : ℝ) < X) (hX2 : 2 ≤ X) :
    (1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ≤
      Real.sqrt C_W * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log (2 * (M : ℝ)) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      (Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]))
  let B : ℝ := C_W * (M : ℝ)⁻¹ * Real.log (2 * (M : ℝ))
  have hB_pos : 0 < B := by positivity
  let t : ℝ := Real.sqrt B
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hB_pos
  have hint_norm : IntervalIntegrable (fun x : ℝ ↦ ‖voronoiRemainderExpSum M X x‖)
      volume X (2 * X) :=
    (continuous_voronoiRemainderExpSum M X).norm.intervalIntegrable X (2 * X)
  have hint_sq : IntervalIntegrable (fun x : ℝ ↦ ‖voronoiRemainderExpSum M X x‖ ^ 2)
      volume X (2 * X) :=
    ((continuous_voronoiRemainderExpSum M X).norm.pow 2).intervalIntegrable X (2 * X)
  have hamgm : ∀ x ∈ Set.Icc X (2 * X),
      ‖voronoiRemainderExpSum M X x‖ ≤
        t / 2 + (2 * t)⁻¹ * ‖voronoiRemainderExpSum M X x‖ ^ 2 := fun x _ ↦ by
    have h1 : 2 * t * ‖voronoiRemainderExpSum M X x‖ ≤
        t ^ 2 + ‖voronoiRemainderExpSum M X x‖ ^ 2 := by
      nlinarith [sq_nonneg (t - ‖voronoiRemainderExpSum M X x‖)]
    refine ((le_div_iff₀' (by positivity : 0 < 2 * t)).mpr h1).trans_eq ?_
    field_simp [ht_pos.ne']
  have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_norm
    (intervalIntegrable_const.add (hint_sq.const_mul _)) hamgm
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_sq.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
  have hstep : (1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ≤
      t / 2 + (2 * t)⁻¹ * ((1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
    field_simp [hX_pos.ne']; ring
  have ht_eq : t =
      Real.sqrt C_W * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) := by
    dsimp only [t, B]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_W.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, Real.sqrt_eq_rpow (M : ℝ), ← Real.rpow_neg hM_pos.le]
  calc (1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖
      ≤ t / 2 + (2 * t)⁻¹ * B := by
        have := mul_le_mul_of_nonneg_left (hW M hM X hMX hX2) (by positivity : 0 ≤ (2 * t)⁻¹)
        linarith
    _ = t := by
        have hsq : t ^ 2 = B := Real.sq_sqrt hB_pos.le
        field_simp [ht_pos.ne']
        nlinarith [hsq]
    _ = Real.sqrt C_W * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) := ht_eq

private lemma exists_dyadicAvg_sub_almostPeriodic_le :
    ∃ K > 0, ∃ D > 0, ∀ {M : ℕ}, 1 ≤ M → ∀ {X : ℝ}, (M : ℝ) ^ (1 / 2 : ℝ) < X → 2 ≤ X →
      (1 / X) * ∫ x in X..(2 * X),
          |normalizedCyganError x -
            ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)| ≤
        K * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) +
          D * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C_pt, hC_pt, hpt⟩ := exists_abs_normalizedCyganError_sub_almostPeriodic_le
    (ε := 1 / 2) (by norm_num)
  obtain ⟨C_W, hC_W, hW⟩ := exists_dyadicAvg_voronoiRemainderExpSum_sq_le
  obtain ⟨C_T, hC_T, hT⟩ := exists_dyadicAvg_inv_sq_abs_sawtoothCircleSum_le
  refine ⟨C_pt * Real.sqrt C_W, by positivity, C_pt * (64 * C_T + 1), by positivity,
    fun {M} hM {X} hMX hX2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hint_E : IntervalIntegrable normalizedCyganError volume X (2 * X) := by
    simpa using intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) 1
  have hint_A : IntervalIntegrable
      (fun x : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x))
      volume X (2 * X) :=
    (continuous_finsetSum _ fun m _ ↦
      (continuous_almostPeriodicComponent m).comp
        (continuous_const.mul continuous_id)).intervalIntegrable X (2 * X)
  have hint_lhs : IntervalIntegrable
      (fun x : ℝ ↦ |normalizedCyganError x -
        ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|)
      volume X (2 * X) := by
    simpa only [Real.norm_eq_abs] using (hint_E.sub hint_A).norm
  have hint_W : IntervalIntegrable (fun x : ℝ ↦ ‖voronoiRemainderExpSum M X x‖)
      volume X (2 * X) :=
    (continuous_voronoiRemainderExpSum M X).norm.intervalIntegrable X (2 * X)
  have hint_S : IntervalIntegrable (fun x : ℝ ↦ x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|)
      volume X (2 * X) := intervalIntegrable_inv_sq_mul_abs_sawtoothCircleSum hX2
  have hint_rhs : IntervalIntegrable
      (fun x : ℝ ↦ C_pt * (‖voronoiRemainderExpSum M X x‖ +
        x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| +
        (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-1 + (1 / 2 : ℝ)))) volume X (2 * X) :=
    ((hint_W.add hint_S).add intervalIntegrable_const).const_mul C_pt
  have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_lhs hint_rhs
    fun x hx ↦ hpt hM hMX hX2 hx.1 hx.2
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_W.add hint_S) intervalIntegrable_const,
    intervalIntegral.integral_add hint_W hint_S,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have havg : (1 / X) * ∫ x in X..(2 * X),
      |normalizedCyganError x -
        ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)| ≤
      C_pt * (((1 / X) * ∫ x in X..(2 * X), ‖voronoiRemainderExpSum M X x‖) +
        ((1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|) +
        (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
    rw [show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num]
    field_simp [hX_pos.ne']; ring
  have hW_bd := dyadicAvg_norm_voronoiRemainderExpSum_le hC_W hW hM hMX hX2
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
  have hT_bd : (1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)| ≤
      64 * C_T * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) := by
    have hlog1 : Real.log X ≤ (1 / 4 : ℝ)⁻¹ * X ^ (1 / 4 : ℝ) :=
      log_le_inv_mul_rpow hX_pos (by norm_num)
    have hlog2 : (Real.log X) ^ 2 ≤ 64 * X ^ (1 / 2 : ℝ) := by
      have hsq : (Real.log X) ^ 2 ≤ 16 * X ^ (1 / 2 : ℝ) := by
        calc (Real.log X) ^ 2 ≤ ((1 / 4 : ℝ)⁻¹ * X ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 2
          _ = 16 * (X ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by
              rw [mul_pow, Real.rpow_two]; norm_num
          _ = 16 * X ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hX_pos.le]; norm_num
      linarith [Real.rpow_nonneg hX_pos.le (1 / 2 : ℝ)]
    have hX_comb : X ^ (-1 : ℝ) * X ^ (1 / 2 : ℝ) = X ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc (1 / X) * ∫ x in X..(2 * X), x ^ (-2 : ℝ) * |sawtoothCircleSum (x ^ 2)|
        ≤ C_T * X ^ (-1 : ℝ) * (Real.log X) ^ 2 := hT X hX2
      _ ≤ C_T * X ^ (-1 : ℝ) * (64 * X ^ (1 / 2 : ℝ)) := by gcongr
      _ = 64 * C_T * 1 * (X ^ (-1 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 64 * C_T * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) := by
          rw [hX_comb]; gcongr
  calc (1 / X) * ∫ x in X..(2 * X),
        |normalizedCyganError x -
          ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|
      ≤ C_pt * ((Real.sqrt C_W * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ)) +
        (64 * C_T * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ))) +
        (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ))) :=
        havg.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hW_bd hT_bd) le_rfl)
          hC_pt.le)
    _ = C_pt * Real.sqrt C_W * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) +
        C_pt * (64 * C_T + 1) * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) := by ring

/-- Explicit coboundedness guard for the `Filter.limsup` along `Filter.atTop` of the dyadic $L^1$
almost-periodic approximation error. -/
theorem isCoboundedUnder_dyadicAvg_sub_almostPeriodic (M : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X),
      |normalizedCyganError x -
        ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|) := by
  refine isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)

/-- Explicit boundedness guard for the `Filter.limsup` along `Filter.atTop` of the dyadic $L^1$
almost-periodic approximation error. -/
theorem isBoundedUnder_dyadicAvg_sub_almostPeriodic (M : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X),
      |normalizedCyganError x -
        ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|) := by
  obtain ⟨K, _, D, hD, hbd⟩ := exists_dyadicAvg_sub_almostPeriodic_le
  rcases eq_or_ne M 0 with rfl | hM0
  · obtain ⟨a, _, hap_bd⟩ := exists_abs_almostPeriodicComponent_le
    let B₁ : ℝ := K * (1 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (1 : ℝ))) ^ (1 / 2 : ℝ) +
      D * (1 : ℝ) ^ (1 / 2 : ℝ) + a * (ArithmeticFunction.moebiusSq 1 : ℝ) * (sumTwoSquares 1 : ℝ)
    refine ⟨B₁, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX2
    have hX_pos : 0 < X := by linarith
    have hMX1 : ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) < X := by norm_num; linarith
    have hint_E : IntervalIntegrable normalizedCyganError volume X (2 * X) := by
      simpa using intervalIntegrable_pow_normalizedCyganError hX_pos (by linarith) 1
    have hint_1 : IntervalIntegrable
        (fun x : ℝ ↦ almostPeriodicComponent 1 (Real.sqrt (1 : ℝ) * x)) volume X (2 * X) :=
      ((continuous_almostPeriodicComponent 1).comp
        (continuous_const.mul continuous_id)).intervalIntegrable X (2 * X)
    have hint_diff : IntervalIntegrable
        (fun x : ℝ ↦ |normalizedCyganError x -
          ∑ m ∈ Finset.Icc 1 1, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|)
        volume X (2 * X) := by
      simpa [Real.norm_eq_abs] using (hint_E.sub hint_1).norm
    have hmono := intervalIntegral.integral_mono_on (by linarith : X ≤ 2 * X) hint_E.norm
      (hint_diff.add intervalIntegrable_const) fun x _ ↦ by
        have htri : |normalizedCyganError x| ≤
            |normalizedCyganError x - almostPeriodicComponent 1 (Real.sqrt (1 : ℝ) * x)| +
              |almostPeriodicComponent 1 (Real.sqrt (1 : ℝ) * x)| := by
          simpa using abs_add_le
            (normalizedCyganError x - almostPeriodicComponent 1 (Real.sqrt (1 : ℝ) * x))
            (almostPeriodicComponent 1 (Real.sqrt (1 : ℝ) * x))
        have hc1 := hap_bd 1 (Real.sqrt (1 : ℝ) * x) le_rfl
        rw [Nat.cast_one, div_one] at hc1
        simpa using htri.trans (add_le_add le_rfl hc1)
    rw [intervalIntegral.integral_add hint_diff intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hX_half_le : X ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h1 := hbd (M := 1) le_rfl hMX1 hX2
    have h0 : (1 / X) * ∫ x in X..(2 * X),
        |normalizedCyganError x -
          ∑ m ∈ Finset.Icc 1 0, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)| ≤
        ((1 / X) * ∫ x in X..(2 * X),
          |normalizedCyganError x -
            ∑ m ∈ Finset.Icc 1 1, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|) +
          a * (ArithmeticFunction.moebiusSq 1 : ℝ) * (sumTwoSquares 1 : ℝ) := by
      have hmoeb1 : (ArithmeticFunction.moebiusSq 1 : ℝ) = 1 := by
        rw [ArithmeticFunction.moebiusSq_apply_of_squarefree squarefree_one, Nat.cast_one]
      rw [hmoeb1, mul_one]
      simpa only [Real.norm_eq_abs, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
        sub_zero] using
        (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / X)).trans_eq
          (by field_simp [hX_pos.ne']; ring)
    refine h0.trans ?_
    dsimp only [B₁]
    nlinarith [h1, hX_half_le, hD]
  · have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
    let B : ℝ := K * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) +
      D * (M : ℝ) ^ (1 / 2 : ℝ)
    refine ⟨B, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 ((M : ℝ) ^ (1 / 2 : ℝ) + 1))] with X hX
    have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
    have hMX : (M : ℝ) ^ (1 / 2 : ℝ) < X := by linarith [(le_max_right 2 _).trans hX]
    have hX_half_le : X ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h1 := hbd hM hMX hX2
    have h2 : D * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) ≤ D * (M : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_of_le_one_right (by positivity) hX_half_le
    dsimp only [B]
    linarith

/-- Quantitative upper-limit estimate for the dyadic $L^1$ almost-periodic approximation error:
there exists an absolute constant $C > 0$ such that for all integers $M \ge 1$,
$$\limsup_{X \to \infty} \frac{1}{X} \int_X^{2X}
  \Big|\widehat{\mathcal{E}}_1(x) - \sum_{1 \le m \le M} \upphi_{1,m}(\sqrt{m}\,x)\Big|\,dx
  \le C\, M^{-1/2} (\log(2M))^{1/2}.$$ -/
theorem exists_limsup_dyadicAvg_sub_almostPeriodic_le :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      limsup (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X),
        |normalizedCyganError x -
          ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|) atTop ≤
        C * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, D, hD, hbd⟩ := exists_dyadicAvg_sub_almostPeriodic_le
  refine ⟨K, hK, fun M hM ↦ ?_⟩
  let B : ℝ := K * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have htend : Tendsto (fun X : ℝ ↦ D * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (D * (M : ℝ) ^ (1 / 2 : ℝ))
  have hev_η : ∀ᶠ X : ℝ in atTop, D * (M : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(1 / 2 : ℝ)) < η :=
    (tendsto_order.mp htend).2 η hη
  refine limsup_le_of_le (isCoboundedUnder_dyadicAvg_sub_almostPeriodic M) ?_
  filter_upwards [eventually_ge_atTop (max 2 ((M : ℝ) ^ (1 / 2 : ℝ) + 1)), hev_η] with X hX hXη
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hMX : (M : ℝ) ^ (1 / 2 : ℝ) < X := by linarith [(le_max_right 2 _).trans hX]
  linarith [hbd hM hMX hX2]

/-- Convergence to zero of the upper limit of the dyadic $L^1$ almost-periodic approximation error
as $M \to \infty$:
$$\lim_{M \to \infty} \limsup_{X \to \infty} \frac{1}{X} \int_X^{2X}
  \Big|\widehat{\mathcal{E}}_1(x) - \sum_{1 \le m \le M} \upphi_{1,m}(\sqrt{m}\,x)\Big|\,dx = 0.$$
-/
theorem tendsto_limsup_dyadicAvg_sub_almostPeriodic :
    Tendsto (fun M : ℕ ↦ limsup (fun X : ℝ ↦ (1 / X) * ∫ x in X..(2 * X),
      |normalizedCyganError x -
        ∑ m ∈ Finset.Icc 1 M, almostPeriodicComponent m (Real.sqrt (m : ℝ) * x)|) atTop)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hlim_bd⟩ := exists_limsup_dyadicAvg_sub_almostPeriodic_le
  have hmaj_tendsto : Tendsto
      (fun M : ℕ ↦ C * (4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using
      hcomp.const_mul (C * (4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ))
  refine squeeze_zero' ?_ ?_ hmaj_tendsto
  · refine Eventually.of_forall fun M ↦ ?_
    refine le_limsup_of_frequently_le ?_ (isBoundedUnder_dyadicAvg_sub_almostPeriodic M)
    rw [frequently_atTop]
    exact fun R ↦ ⟨max R 1, le_max_left _ _, mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [le_max_right R 1]) fun _ _ ↦ abs_nonneg _)⟩
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlog_bd : Real.log (2 * (M : ℝ)) ≤ 4 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 := log_le_inv_mul_rpow (by positivity : 0 < 2 * (M : ℝ))
        (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 := Real.rpow_le_rpow_of_exponent_le (x := 2 * (M : ℝ))
        (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
      simpa [show ((1 / 4 : ℝ))⁻¹ = (4 : ℝ) by norm_num] using
        h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hsqrt_log : (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) ≤
        (4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) :=
        Real.log_nonneg (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM])
      calc (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ)
          ≤ (4 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hlog_nn hlog_bd (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * ((2 * (M : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (2 * (M : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow zero_le_two hM_pos.le, mul_assoc]
    have hM_comb : (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    calc limsup _ atTop
        ≤ C * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) := hlim_bd M hM
      _ ≤ C * (M : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) := by
          have : 0 ≤ (Real.log (2 * (M : ℝ))) ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg
              (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM])) _
          gcongr
      _ = C * (4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
            ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = C * (4 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [hM_comb]

end Papers.arxiv_2110_10796
