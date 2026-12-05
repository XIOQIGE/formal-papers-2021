module

public import Mathlib.NumberTheory.ZetaValues
public import Papers.arxiv_2110_11643.MainLemma

import PaperLib.Analysis.SpecialFunctions.LogGammaBernoulli
import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Fractional Moments for Bernoulli Polynomials

This module formalizes Section 4 of Óscar Ciaurri, *Fractional moments* (`arXiv:2110.11643`),
evaluating the $\log\Gamma(x + 1)$ integrals against the Bernoulli polynomials $B_n(x)$ in terms
of the Espinosa–Moll sequence $a_n$ and shifted sequence $b_n$, and deriving closed-form
evaluations for the Bernoulli fractional moments
$$J_k^n = \int_0^1 x^k B_n\bigl(\{1/x\}\bigr)\,dx$$
across all three regimes $k \ge n$, $k = n - 1$, and $0 \le k \le n - 2$ ($n \ge 1$).

## Main declarations

- `Papers.«arxiv-2110.11643».iteratedDeriv_bernoulliFun`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_bernoulliFun_eq_zero_of_lt`,
  `Papers.«arxiv-2110.11643».bernoulliFun_eq_sum_pow`: iterated derivatives and monomial
  expansion of the Bernoulli polynomials $B_n(x)$.
- `Papers.«arxiv-2110.11643».bernoulliLogGammaSeq`,
  `Papers.«arxiv-2110.11643».bernoulliLogGammaSeq_def`,
  `Papers.«arxiv-2110.11643».bernoulliLogGammaSeq_zero`,
  `Papers.«arxiv-2110.11643».bernoulliLogGammaSeq_one`,
  `Papers.«arxiv-2110.11643».bernoulliLogGammaSeq_even`,
  `Papers.«arxiv-2110.11643».bernoulliLogGammaSeq_odd`,
  `Papers.«arxiv-2110.11643».integral_bernoulliFun_mul_log_Gamma`: the Espinosa–Moll sequence
  $a_n = \int_0^1 B_n(x)\log\Gamma(x)\,dx$.
- `Papers.«arxiv-2110.11643».bernoulliLogGammaShiftSeq`,
  `Papers.«arxiv-2110.11643».bernoulliLogGammaShiftSeq_def`,
  `Papers.«arxiv-2110.11643».integral_bernoulliFun_mul_log_Gamma_add_one`: the sequence $b_n$ and
  the integral identity $\int_0^1 B_n(x)\log\Gamma(x + 1)\,dx = b_n$.
- `Papers.«arxiv-2110.11643».bernoulliFractionalMoment`,
  `Papers.«arxiv-2110.11643».bernoulliFractionalMoment_def`,
  `Papers.«arxiv-2110.11643».bernoulliFractionalMoment_ge`,
  `Papers.«arxiv-2110.11643».bernoulliFractionalMoment_pred`,
  `Papers.«arxiv-2110.11643».bernoulliFractionalMoment_le`: closed-form evaluations of $J_k^n$ for
  $k \ge n$, $k = n - 1$, and $0 \le k \le n - 2$ ($n \ge 1$).

## Source correspondence

- `main.tex`, Section 4 (lines 238–324):
  - `\eqref{eq:ber-der}` (line 247): `iteratedDeriv_bernoulliFun`,
    `iteratedDeriv_bernoulliFun_eq_zero_of_lt`.
  - `\eqref{eq:ber-log}` and `\eqref{eq:seq-an}` (lines 251–262): `bernoulliLogGammaSeq`,
    `bernoulliLogGammaSeq_def`, `bernoulliLogGammaSeq_zero`, `bernoulliLogGammaSeq_one`,
    `bernoulliLogGammaSeq_even`, `bernoulliLogGammaSeq_odd`,
    `integral_bernoulliFun_mul_log_Gamma`.
  - Line 269 and `\label{Lem:Berno-Log}` (lines 272–278): `bernoulliLogGammaShiftSeq`,
    `bernoulliLogGammaShiftSeq_def`, `integral_bernoulliFun_mul_log_Gamma_add_one`.
  - `\eqref{eq:ber.ber}` (line 287): `bernoulliFun_eq_sum_pow`.
  - Line 299 ($J_k^n$): `bernoulliFractionalMoment`, `bernoulliFractionalMoment_def`.
  - Theorem on lines 303–319: `bernoulliFractionalMoment_ge`, `bernoulliFractionalMoment_pred`,
    `bernoulliFractionalMoment_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2110_11643

/-! ### Derivatives and monomial expansion of Bernoulli polynomials -/

/-- Iterated derivative of the Bernoulli polynomial $B_n(x)$ for $k \le n$:
$B_n^{(k)}(x) = \frac{n!}{(n - k)!} B_{n - k}(x)$. -/
theorem iteratedDeriv_bernoulliFun {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    iteratedDeriv k (bernoulliFun n) x =
      (n.factorial : ℝ) / ((n - k).factorial : ℝ) * bernoulliFun (n - k) x := by
  induction k generalizing x with
  | zero =>
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hfac]
  | succ k ih =>
    have hfn : iteratedDeriv k (bernoulliFun n) =
        fun y : ℝ ↦ (n.factorial : ℝ) / ((n - k).factorial : ℝ) * bernoulliFun (n - k) y :=
      funext (ih (by omega))
    rw [iteratedDeriv_succ, hfn,
      deriv_const_mul _ (hasDerivAt_bernoulliFun (n - k) x).differentiableAt,
      deriv_bernoulliFun, show n - k - 1 = n - (k + 1) by omega]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_ne : ((n - (k + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hfac, hnk_ne]

/-- Higher iterated derivatives of $B_n(x)$ vanish identically when $n < k$. -/
theorem iteratedDeriv_bernoulliFun_eq_zero_of_lt {n k : ℕ} (hk : n < k) (x : ℝ) :
    iteratedDeriv k (bernoulliFun n) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction r generalizing x with
  | zero =>
    have hfn : iteratedDeriv n (bernoulliFun n) =
        fun y : ℝ ↦ (n.factorial : ℝ) / (0 : ℕ).factorial * bernoulliFun 0 y :=
      funext fun y ↦ by simpa [Nat.sub_self] using iteratedDeriv_bernoulliFun le_rfl y
    rw [iteratedDeriv_succ, hfn]
    simp
  | succ r ih =>
    have hfn : iteratedDeriv (n + r + 1) (bernoulliFun n) = fun _ : ℝ ↦ 0 :=
      funext fun y ↦ ih y (by omega)
    rw [show n + (r + 1) + 1 = (n + r + 1) + 1 by omega, iteratedDeriv_succ, hfn]
    simp

/-- Monomial expansion of the Bernoulli polynomial:
$B_m(x) = \sum_{k=0}^m \binom{m}{k} B_{m - k} x^k$. -/
theorem bernoulliFun_eq_sum_pow (m : ℕ) (x : ℝ) :
    bernoulliFun m x =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (bernoulli (m - k) : ℝ) * x ^ k := by
  rw [bernoulliFun, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_natCast, eq_ratCast]
  ring

/-! ### Espinosa–Moll sequences $a_n$, $b_n$, and $\log\Gamma(x + 1)$ Bernoulli integrals -/

/-- The Espinosa–Moll sequence $a_n = \int_0^1 B_n(x)\log\Gamma(x)\,dx$:
$a_n = -\mathrm{Re}\,\zeta'(-n)$ for even $n$ and
$a_n = \frac{B_{n+1}}{n+1}\bigl(\frac{\mathrm{Re}\,\zeta'(n+1)}{\mathrm{Re}\,\zeta(n+1)} -
\log(2\pi) - \gamma\bigr)$ for odd $n$. -/
noncomputable def bernoulliLogGammaSeq (n : ℕ) : ℝ :=
  if Even n then
    -(deriv riemannZeta (-(n : ℂ))).re
  else
    (bernoulli (n + 1) : ℝ) / ((n : ℝ) + 1) *
      ((deriv riemannZeta ((n : ℂ) + 1)).re / (riemannZeta ((n : ℂ) + 1)).re -
        Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)

/-- Definitional unfolding of `bernoulliLogGammaSeq`. -/
theorem bernoulliLogGammaSeq_def (n : ℕ) :
    bernoulliLogGammaSeq n =
      if Even n then
        -(deriv riemannZeta (-(n : ℂ))).re
      else
        (bernoulli (n + 1) : ℝ) / ((n : ℝ) + 1) *
          ((deriv riemannZeta ((n : ℂ) + 1)).re / (riemannZeta ((n : ℂ) + 1)).re -
            Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) := rfl

/-- At $n = 0$, $a_0 = -\mathrm{Re}\,\zeta'(0)$. -/
@[simp, grind =]
theorem bernoulliLogGammaSeq_zero :
    bernoulliLogGammaSeq 0 = -(deriv riemannZeta 0).re := by
  simp [bernoulliLogGammaSeq_def]

/-- At $n = 1$, $a_1 = \frac{B_2}{2}\bigl(\frac{\mathrm{Re}\,\zeta'(2)}{\mathrm{Re}\,\zeta(2)} -
\log(2\pi) - \gamma\bigr)$. -/
theorem bernoulliLogGammaSeq_one :
    bernoulliLogGammaSeq 1 =
      (bernoulli 2 : ℝ) / 2 *
        ((deriv riemannZeta 2).re / (riemannZeta 2).re -
          Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) := by
  rw [bernoulliLogGammaSeq_def, ite_eq_right (by decide : ¬Even 1)]
  norm_num

/-- At even indices $2k$, $a_{2k} = -\mathrm{Re}\,\zeta'(-2k)$. -/
theorem bernoulliLogGammaSeq_even (k : ℕ) :
    bernoulliLogGammaSeq (2 * k) = -(deriv riemannZeta (-((2 * k : ℕ) : ℂ))).re := by
  rw [bernoulliLogGammaSeq_def, ite_eq_left (even_two_mul k)]

/-- At odd indices $2k + 1$,
$a_{2k+1} = \frac{B_{2k+2}}{2k+2}\bigl(
\frac{\mathrm{Re}\,\zeta'(2k+2)}{\mathrm{Re}\,\zeta(2k+2)} - \log(2\pi) - \gamma\bigr)$. -/
theorem bernoulliLogGammaSeq_odd (k : ℕ) :
    bernoulliLogGammaSeq (2 * k + 1) =
      (bernoulli (2 * k + 2) : ℝ) / ((2 * k + 1 : ℝ) + 1) *
        ((deriv riemannZeta (2 * (k : ℂ) + 2)).re / (riemannZeta (2 * (k : ℂ) + 2)).re -
          Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) := by
  rw [bernoulliLogGammaSeq_def, ite_eq_right (Nat.not_even_two_mul_add_one k)]
  have hc : ((2 * k + 1 : ℕ) : ℂ) + 1 = 2 * (k : ℂ) + 2 := by push_cast; ring
  have hr : ((2 * k + 1 : ℕ) : ℝ) + 1 = (2 * (k : ℝ) + 1) + 1 := by push_cast; ring
  have hn : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  rw [hc, hr, hn]

/-- Espinosa–Moll evaluation
$\int_0^1 B_n(x)\log\Gamma(x)\,dx = a_n$ for every $n \in \mathbb{N}$. -/
theorem integral_bernoulliFun_mul_log_Gamma (n : ℕ) :
    ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log (Real.Gamma x) = bernoulliLogGammaSeq n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, bernoulliLogGammaSeq_even]
    rcases eq_or_ne k 0 with rfl | hk
    · simpa using Real.integral_bernoulliFun_mul_log_Gamma_zero
    · exact Real.integral_bernoulliFun_mul_log_Gamma_even (Nat.one_le_iff_ne_zero.mpr hk)
  · rw [bernoulliLogGammaSeq_odd]
    rcases eq_or_ne k 0 with rfl | hk
    · convert Real.integral_bernoulliFun_mul_log_Gamma_one using 2 <;> norm_num
    · have h := Real.integral_bernoulliFun_mul_log_Gamma_odd (Nat.one_le_iff_ne_zero.mpr hk)
      rw [h, show 2 * (k : ℝ) + 1 + 1 = 2 * (k : ℝ) + 2 by ring]

/-- The shifted Bernoulli log-Gamma sequence
$b_n = a_n - \frac{1}{n + 1}\sum_{k=1}^{n+1} \binom{n + 1}{k}\frac{B_{n + 1 - k}}{k}$. -/
noncomputable def bernoulliLogGammaShiftSeq (n : ℕ) : ℝ :=
  bernoulliLogGammaSeq n -
    (1 / ((n : ℝ) + 1)) *
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * ((bernoulli (n + 1 - k) : ℝ) / (k : ℝ))

/-- Definitional unfolding of `bernoulliLogGammaShiftSeq`. -/
theorem bernoulliLogGammaShiftSeq_def (n : ℕ) :
    bernoulliLogGammaShiftSeq n =
      bernoulliLogGammaSeq n -
        (1 / ((n : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            ((n + 1).choose k : ℝ) * ((bernoulli (n + 1 - k) : ℝ) / (k : ℝ)) := rfl

private lemma integral_bernoulliFun_mul_log (n : ℕ) :
    (∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log x) =
      -(1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * ((bernoulli (n + 1 - k) : ℝ) / (k : ℝ)) := by
  have hpoly : ∀ x : ℝ, x ≠ 0 →
      (bernoulliFun (n + 1) x - (bernoulli (n + 1) : ℝ)) / x =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1) := by
    intro x hx
    rw [bernoulliFun_eq_sum_pow (n + 1) x, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
      one_mul, add_sub_cancel_right, Finset.sum_div]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hx]
  have hcont_q : Continuous fun x : ℝ ↦
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1) := by
    fun_prop
  have hq_int : (∫ x in (0 : ℝ)..1,
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * ((bernoulli (n + 1 - k) : ℝ) / (k : ℝ)) := by
    rw [intervalIntegral.integral_finsetSum
      (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (by omega : k - 1 + 1 ≠ 0), sub_zero,
      show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by
        have : k - 1 + 1 = k := by omega
        exact_mod_cast this]
    ring
  let g : ℝ → ℝ := fun x ↦ (bernoulliFun (n + 1) x - (bernoulli (n + 1) : ℝ)) / ((n : ℝ) + 1)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (bernoulliFun n x) x := fun x ↦ by
    have hd := ((hasDerivAt_bernoulliFun (n + 1) x).sub_const
      (bernoulli (n + 1) : ℝ)).div_const ((n : ℝ) + 1)
    refine hd.congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [bernoulliFun_eval_zero, sub_self, zero_div]
  have hf_ii : IntervalIntegrable (fun x : ℝ ↦ bernoulliFun n x * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul
      (continuous_bernoulliFun n).continuousOn
  have hlim0 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1, bernoulliFun n x * Real.log x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log x)) := by
    have hP0 : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..a, bernoulliFun n x * Real.log x)
        (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval' hf_ii left_mem_uIcc
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩
    have hsub := tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log x).sub
      ((hP0 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
    simp only [intervalIntegral.integral_same, sub_zero, Function.comp_apply] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hε1.le))
      (hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
    linarith
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∫ x in ε..1, bernoulliFun n x * Real.log x) =
        -(g ε * Real.log ε) -
          (1 / ((n : ℝ) + 1)) * ∫ x in ε..1,
            ∑ k ∈ Finset.Icc 1 (n + 1),
              ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1) := by
    intro ε ⟨hε0, hε1⟩
    let Q : ℝ → ℝ := fun x ↦
      (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1)
    have hderiv : ∀ x ∈ uIcc ε 1,
        HasDerivAt (fun t ↦ g t * Real.log t) (bernoulliFun n x * Real.log x + Q x) x := by
      intro x hx
      rw [uIcc_of_le hε1.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hε0 hx.1
      refine ((hg_deriv x).mul (Real.hasDerivAt_log hx0.ne')).congr_deriv ?_
      dsimp [Q, g]
      rw [← hpoly x hx0.ne']
      field_simp [hx0.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
    have hq_ii : IntervalIntegrable Q volume ε 1 :=
      (continuous_const.mul hcont_q).intervalIntegrable ε 1
    have hf_sub_ii : IntervalIntegrable (fun x ↦ bernoulliFun n x * Real.log x) volume ε 1 :=
      hf_ii.mono_set (by
        rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_sub_ii.add hq_ii)
    rw [intervalIntegral.integral_add hf_sub_ii hq_ii, Real.log_one, mul_zero, zero_sub] at hftc
    dsimp [Q] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    linarith
  have hg_lim : Tendsto (fun ε : ℝ ↦ -(g ε * Real.log ε)) (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto (fun ε : ℝ ↦ g ε / ε) (𝓝[>] 0) (𝓝 (bernoulliFun n 0)) := by
      have hsl := (hg_deriv 0).tendsto_slope_zero_right
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp [hg0, div_eq_inv_mul]
    have hulog : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_one, mul_comm] using _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hprod := (hq.neg).mul hulog
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  have hq_lim : Tendsto (fun ε : ℝ ↦
      -(g ε * Real.log ε) - (1 / ((n : ℝ) + 1)) * ∫ x in ε..1,
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1))
      (𝓝[>] 0) (𝓝 (-(1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * ((bernoulli (n + 1 - k) : ℝ) / (k : ℝ)))) := by
    have hP0 : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..a,
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1)) (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval'
          (hcont_q.intervalIntegrable 0 1) left_mem_uIcc
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ ⟨h.1.le, h.2.le⟩⟩
    have hsub := tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1,
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1)).sub
      ((hP0 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
    simp only [intervalIntegral.integral_same, sub_zero, Function.comp_apply, hq_int] at hsub
    have hsub' : Tendsto (fun ε : ℝ ↦ ∫ x in ε..1,
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * (bernoulli (n + 1 - k) : ℝ) * x ^ (k - 1))
        (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * ((bernoulli (n + 1 - k) : ℝ) / (k : ℝ)))) := by
      refine hsub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_q.intervalIntegrable (μ := volume) 0 1).mono_set (by
          rw [uIcc_of_le hε0.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hε1.le))
        ((hcont_q.intervalIntegrable (μ := volume) 0 1).mono_set (by
          rw [uIcc_of_le hε1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl))
      linarith
    simpa [neg_mul] using hg_lim.sub (hsub'.const_mul (1 / ((n : ℝ) + 1)))
  exact tendsto_nhds_unique hlim0
    (hq_lim.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ (hibp ε hε).symm))

/-- Evaluation of $\int_0^1 B_n(x)\log\Gamma(x + 1)\,dx = b_n$ for every $n \in \mathbb{N}$. -/
theorem integral_bernoulliFun_mul_log_Gamma_add_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log (Real.Gamma (x + 1)) =
      bernoulliLogGammaShiftSeq n := by
  have hii1 : IntervalIntegrable
      (fun x : ℝ ↦ bernoulliFun n x * Real.log (Real.Gamma x)) volume 0 1 :=
    Real.intervalIntegrable_log_Gamma.continuousOn_mul (continuous_bernoulliFun n).continuousOn
  have hii2 : IntervalIntegrable
      (fun x : ℝ ↦ bernoulliFun n x * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul
      (continuous_bernoulliFun n).continuousOn
  have hsplit : (∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log (Real.Gamma (x + 1))) =
      (∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log (Real.Gamma x)) +
        ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.log x := by
    rw [← intervalIntegral.integral_add hii1 hii2,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x ⟨hx0, _⟩ ↦ ?_
    rw [Real.Gamma_add_one hx0.ne',
      Real.log_mul hx0.ne' (Real.Gamma_pos_of_pos hx0).ne', mul_add, add_comm]
  rw [hsplit, integral_bernoulliFun_mul_log_Gamma n, integral_bernoulliFun_mul_log n,
    bernoulliLogGammaShiftSeq_def]
  ring

/-! ### Bernoulli fractional moments $J_k^n$ -/

/-- The Bernoulli fractional moment $J_k^n = \int_0^1 x^k B_n(\{1/x\})\,dx$. -/
noncomputable def bernoulliFractionalMoment (k n : ℕ) : ℝ :=
  fractionalMoment k (bernoulliFun n)

/-- Definitional unfolding of `bernoulliFractionalMoment`. -/
theorem bernoulliFractionalMoment_def (k n : ℕ) :
    bernoulliFractionalMoment k n = fractionalMoment k (bernoulliFun n) := rfl

private lemma bernoulliFun_boundary_term {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (α : ℝ) :
    iteratedDeriv j (bernoulliFun n) 0 * α - iteratedDeriv j (bernoulliFun n) 1 * (α - 1) =
      if j = n - 1 then
        (n.factorial : ℝ) * (1 / 2 - α)
      else
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (bernoulli (n - j) : ℝ) := by
  rw [iteratedDeriv_bernoulliFun hj 0, iteratedDeriv_bernoulliFun hj 1]
  split_ifs with hjn
  · have hsub : n - j = 1 := by omega
    rw [hsub]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, bernoulliFun_one, zero_sub]
    norm_num [bernoulli_one]; ring
  · have hne : n - j ≠ 1 := by omega
    rw [bernoulliFun_endpoints_eq_of_ne_one hne, bernoulliFun_eval_zero]
    ring

private lemma even_of_bernoulli_ne_zero {m : ℕ} (hm : m ≠ 1) (hb : bernoulli m ≠ 0) : Even m := by
  rcases Nat.even_or_odd m with h | h
  · exact h
  · obtain ⟨k, rfl⟩ := h
    exact absurd (bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)) hb

private lemma choose_ratio_ge {k n j : ℕ} (hk : n ≤ k) :
    ((k + 1).factorial : ℝ)⁻¹ *
      (((k - n + 2 * j).factorial : ℝ) * ((n.factorial : ℝ) / ((2 * j).factorial : ℝ))) =
      1 / (((k : ℝ) + 1) * (k.choose n : ℝ)) * ((k - n + 2 * j).choose (2 * j) : ℝ) := by
  have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hc1 :
      (k.choose n : ℝ) * (n.factorial : ℝ) * ((k - n).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hc2 : ((k - n + 2 * j).choose (2 * j) : ℝ) * ((2 * j).factorial : ℝ) *
      ((k - n).factorial : ℝ) = ((k - n + 2 * j).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j ≤ k - n + 2 * j)
    rw [show k - n + 2 * j - 2 * j = k - n by omega] at h
    exact_mod_cast h
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hknf_ne : ((k - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2jf_ne : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkc_ne : (k.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [hk1_fac, ← hc1, ← hc2]
  field_simp [hk1_ne, hnf_ne, hknf_ne, h2jf_ne, hkc_ne]

/-- Closed form for $J_k^n$ when $n \ge 1$ and $k \ge n$:
$$J_k^n = \frac{1}{(k + 1)\binom{k}{n}}\left(\sum_{j=0}^{\lfloor n/2 \rfloor}
  \binom{k - n + 2j}{2j} B_{2j} + (k - n + 1)\left(\frac{1}{2} - \mathrm{Re}\,\zeta(k - n + 2)
  \right)\right).$$ -/
theorem bernoulliFractionalMoment_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    bernoulliFractionalMoment k n =
      1 / (((k : ℝ) + 1) * (k.choose n : ℝ)) *
        ((∑ j ∈ Finset.range (n / 2 + 1),
          ((k - n + 2 * j).choose (2 * j) : ℝ) * (bernoulli (2 * j) : ℝ)) +
          ((k - n : ℝ) + 1) * (1 / 2 - (riemannZeta ((k - n : ℂ) + 2)).re)) := by
  rw [bernoulliFractionalMoment_def,
    fractionalMoment_eq_of_contDiff k ((contDiff_bernoulliFun n).of_le le_top)]
  have hint_zero : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (k + 2) (bernoulliFun n) x * Real.log (Real.Gamma (x + 1))) = 0 := by
    have h0 : ∀ x : ℝ,
        iteratedDeriv (k + 2) (bernoulliFun n) x * Real.log (Real.Gamma (x + 1)) = 0 :=
      fun x ↦ by rw [iteratedDeriv_bernoulliFun_eq_zero_of_lt (by omega : n < k + 2), zero_mul]
    simp_rw [h0]
    exact intervalIntegral.integral_zero
  rw [hint_zero, add_zero]
  have htrunc : (∑ j ∈ Finset.range (k + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (bernoulliFun n) 0 * alphaSeq (k - j) -
          iteratedDeriv j (bernoulliFun n) 1 * (alphaSeq (k - j) - 1))) =
      ∑ j ∈ Finset.range (n + 1),
        ((k - j).factorial : ℝ) *
          (iteratedDeriv j (bernoulliFun n) 0 * alphaSeq (k - j) -
            iteratedDeriv j (bernoulliFun n) 1 * (alphaSeq (k - j) - 1)) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ k + 1)) fun j _ hj_not ↦ ?_
    rw [Finset.mem_range] at hj_not
    rw [iteratedDeriv_bernoulliFun_eq_zero_of_lt (by omega : n < j),
      iteratedDeriv_bernoulliFun_eq_zero_of_lt (by omega : n < j)]
    ring
  rw [htrunc]
  have hsplit_pred : (∑ j ∈ Finset.range (n + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (bernoulliFun n) 0 * alphaSeq (k - j) -
          iteratedDeriv j (bernoulliFun n) 1 * (alphaSeq (k - j) - 1))) =
      (((k - (n - 1)).factorial : ℝ) * (n.factorial : ℝ) *
          (1 / 2 - (riemannZeta ((k - n : ℂ) + 2)).re)) +
        ∑ j ∈ (Finset.range (n + 1)).erase (n - 1),
          ((k - j).factorial : ℝ) *
            ((n.factorial : ℝ) / ((n - j).factorial : ℝ) * (bernoulli (n - j) : ℝ)) := by
    have hmem : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    · rw [bernoulliFun_boundary_term hn (by omega : n - 1 ≤ n), ite_eq_left rfl]
      have hα : alphaSeq (k - (n - 1)) = (riemannZeta ((k - n : ℂ) + 2)).re := by
        have hsub : k - (n - 1) = (k - n) + 1 := by omega
        rw [hsub, alphaSeq_succ]
        congr 2
        have hkn : (((k - n : ℕ) : ℂ)) = (k : ℂ) - (n : ℂ) := Nat.cast_sub hk
        rw [hkn]
      rw [hα]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ n - 1 := (Finset.mem_erase.mp hj).1
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      rw [bernoulliFun_boundary_term hn hj_le, ite_eq_right hj_ne]
  have heven_sum : (∑ j ∈ (Finset.range (n + 1)).erase (n - 1),
      ((k - j).factorial : ℝ) *
        ((n.factorial : ℝ) / ((n - j).factorial : ℝ) * (bernoulli (n - j) : ℝ))) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ((k - n + 2 * r).factorial : ℝ) *
          ((n.factorial : ℝ) / ((2 * r).factorial : ℝ) * (bernoulli (2 * r) : ℝ)) := by
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ (n - j) / 2) ?_ ?_ ?_ ?_
    · intro j hj _
      rw [Finset.mem_erase, Finset.mem_range] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ hne₁ j₂ hj₂ hne₂ heq
      rw [Finset.mem_erase, Finset.mem_range] at hj₁ hj₂
      have hb₁ : bernoulli (n - j₁) ≠ 0 := fun h ↦ by simp [h] at hne₁
      have hb₂ : bernoulli (n - j₂) ≠ 0 := fun h ↦ by simp [h] at hne₂
      obtain ⟨t₁, ht₁⟩ := even_of_bernoulli_ne_zero (by omega) hb₁
      obtain ⟨t₂, ht₂⟩ := even_of_bernoulli_ne_zero (by omega) hb₂
      omega
    · intro r hr hne
      rw [Finset.mem_range] at hr
      refine ⟨n - 2 * r, ?_, ?_, by omega⟩
      · rw [Finset.mem_erase, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · have hsub1 : n - (n - 2 * r) = 2 * r := by omega
        have hsub2 : k - (n - 2 * r) = k - n + 2 * r := by omega
        rw [hsub1, hsub2]
        exact hne
    · intro j hj hne
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hb : bernoulli (n - j) ≠ 0 := fun h ↦ by simp [h] at hne
      obtain ⟨t, ht⟩ := even_of_bernoulli_ne_zero (by omega) hb
      have hidx : k - n + 2 * ((n - j) / 2) = k - j := by omega
      have hdiv : 2 * ((n - j) / 2) = n - j := by omega
      rw [hidx, hdiv]
  rw [hsplit_pred, heven_sum, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc ((k + 1).factorial : ℝ)⁻¹ *
          (((k - n + 2 * r).factorial : ℝ) *
            ((n.factorial : ℝ) / ((2 * r).factorial : ℝ) * (bernoulli (2 * r) : ℝ)))
        = (((k + 1).factorial : ℝ)⁻¹ *
            (((k - n + 2 * r).factorial : ℝ) * ((n.factorial : ℝ) / ((2 * r).factorial : ℝ)))) *
            (bernoulli (2 * r) : ℝ) := by ring
      _ = 1 / (((k : ℝ) + 1) * (k.choose n : ℝ)) *
            (((k - n + 2 * r).choose (2 * r) : ℝ) * (bernoulli (2 * r) : ℝ)) := by
          rw [choose_ratio_ge hk]; ring
  · have hpred_fac : ((k - (n - 1)).factorial : ℝ) =
        ((k - n : ℝ) + 1) * ((k - n).factorial : ℝ) := by
      have hsub : k - (n - 1) = (k - n) + 1 := by omega
      have hkn : (((k - n : ℕ) : ℝ)) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hk
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hkn]
    have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hc1 :
        (k.choose n : ℝ) * (n.factorial : ℝ) * ((k - n).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hknf_ne : ((k - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkc_ne : (k.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    rw [hpred_fac, hk1_fac, ← hc1]
    field_simp [hk1_ne, hnf_ne, hknf_ne, hkc_ne]

/-- Closed form for $J_{n-1}^n$ when $n \ge 1$:
$$J_{n-1}^n = \sum_{j=1}^{\lfloor n/2 \rfloor} \frac{B_{2j}}{2j} + \frac{1}{2} - \gamma.$$ -/
theorem bernoulliFractionalMoment_pred {n : ℕ} (hn : 1 ≤ n) :
    bernoulliFractionalMoment (n - 1) n =
      (∑ j ∈ Finset.Icc 1 (n / 2), (bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) +
        1 / 2 - Real.eulerMascheroniConstant := by
  rw [bernoulliFractionalMoment_def,
    fractionalMoment_eq_of_contDiff (n - 1) ((contDiff_bernoulliFun n).of_le le_top)]
  have hint_zero : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (n - 1 + 2) (bernoulliFun n) x * Real.log (Real.Gamma (x + 1))) = 0 := by
    have h0 : ∀ x : ℝ,
        iteratedDeriv (n - 1 + 2) (bernoulliFun n) x * Real.log (Real.Gamma (x + 1)) = 0 :=
      fun x ↦ by
        rw [iteratedDeriv_bernoulliFun_eq_zero_of_lt (by omega : n < n - 1 + 2), zero_mul]
    simp_rw [h0]
    exact intervalIntegral.integral_zero
  have hrng : n - 1 + 1 = n := by omega
  rw [hint_zero, add_zero, hrng]
  have hsplit_pred : (∑ j ∈ Finset.range n,
      ((n - 1 - j).factorial : ℝ) *
        (iteratedDeriv j (bernoulliFun n) 0 * alphaSeq (n - 1 - j) -
          iteratedDeriv j (bernoulliFun n) 1 * (alphaSeq (n - 1 - j) - 1))) =
      ((n.factorial : ℝ) * (1 / 2 - Real.eulerMascheroniConstant)) +
        ∑ j ∈ (Finset.range n).erase (n - 1),
          ((n - 1 - j).factorial : ℝ) *
            ((n.factorial : ℝ) / ((n - j).factorial : ℝ) * (bernoulli (n - j) : ℝ)) := by
    have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    · rw [bernoulliFun_boundary_term hn (by omega : n - 1 ≤ n), ite_eq_left rfl,
        show n - 1 - (n - 1) = 0 by omega, alphaSeq_zero]
      simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ n - 1 := (Finset.mem_erase.mp hj).1
      have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      rw [bernoulliFun_boundary_term hn (by omega : j ≤ n), ite_eq_right hj_ne]
  have hsum_even : (∑ j ∈ (Finset.range n).erase (n - 1),
      ((n - 1 - j).factorial : ℝ) *
        ((n.factorial : ℝ) / ((n - j).factorial : ℝ) * (bernoulli (n - j) : ℝ))) =
      ∑ r ∈ Finset.Icc 1 (n / 2),
        ((2 * r - 1).factorial : ℝ) *
          ((n.factorial : ℝ) / ((2 * r).factorial : ℝ) * (bernoulli (2 * r) : ℝ)) := by
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ (n - j) / 2) ?_ ?_ ?_ ?_
    · intro j hj _
      rw [Finset.mem_erase, Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ hne₁ j₂ hj₂ hne₂ heq
      rw [Finset.mem_erase, Finset.mem_range] at hj₁ hj₂
      have hb₁ : bernoulli (n - j₁) ≠ 0 := fun h ↦ by simp [h] at hne₁
      have hb₂ : bernoulli (n - j₂) ≠ 0 := fun h ↦ by simp [h] at hne₂
      obtain ⟨t₁, ht₁⟩ := even_of_bernoulli_ne_zero (by omega) hb₁
      obtain ⟨t₂, ht₂⟩ := even_of_bernoulli_ne_zero (by omega) hb₂
      omega
    · intro r hr hne
      rw [Finset.mem_Icc] at hr
      refine ⟨n - 2 * r, ?_, ?_, by omega⟩
      · rw [Finset.mem_erase, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · have hsub1 : n - (n - 2 * r) = 2 * r := by omega
        have hsub2 : n - 1 - (n - 2 * r) = 2 * r - 1 := by omega
        rw [hsub1, hsub2]
        exact hne
    · intro j hj hne
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hb : bernoulli (n - j) ≠ 0 := fun h ↦ by simp [h] at hne
      obtain ⟨t, ht⟩ := even_of_bernoulli_ne_zero (by omega) hb
      have hidx : 2 * ((n - j) / 2) - 1 = n - 1 - j := by omega
      have hdiv : 2 * ((n - j) / 2) = n - j := by omega
      rw [hidx, hdiv]
  rw [hsplit_pred, hsum_even, mul_add, Finset.mul_sum]
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum_simp : (∑ r ∈ Finset.Icc 1 (n / 2),
      (n.factorial : ℝ)⁻¹ *
        (((2 * r - 1).factorial : ℝ) *
          ((n.factorial : ℝ) / ((2 * r).factorial : ℝ) * (bernoulli (2 * r) : ℝ)))) =
      ∑ r ∈ Finset.Icc 1 (n / 2), (bernoulli (2 * r) : ℝ) / (2 * (r : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    have h2rf_ne : ((2 * r - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : ((2 * r).factorial : ℝ) = 2 * (r : ℝ) * ((2 * r - 1).factorial : ℝ) := by
      conv_lhs => rw [h2r, Nat.factorial_succ]
      rw [Nat.cast_mul, show ((2 * r - 1 + 1 : ℕ) : ℝ) = 2 * (r : ℝ) by exact_mod_cast h2r.symm]
    rw [hfac]
    field_simp [hnf_ne, h2rf_ne, hr_ne]
  rw [hsum_simp, inv_mul_cancel_left₀ hnf_ne]
  ring

/-- Closed form for $J_k^n$ when $0 \le k \le n - 2$ ($n \ge 1$):
$$J_k^n = \frac{1}{k + 1}\binom{n}{k}\left(
  \sum_{j=\lfloor(n - k + 1)/2\rfloor}^{\lfloor n/2 \rfloor}
  \frac{B_{2j}}{\binom{2j}{k - n + 2j}} + (n - k)(n - k - 1) b_{n - k - 2}\right).$$ -/
theorem bernoulliFractionalMoment_le {n k : ℕ} (hk : k + 2 ≤ n) :
    bernoulliFractionalMoment k n =
      1 / ((k : ℝ) + 1) * (n.choose k : ℝ) *
        ((∑ j ∈ Finset.Icc ((n - k + 1) / 2) (n / 2),
          (bernoulli (2 * j) : ℝ) / (((2 * j).choose (k - (n - 2 * j))) : ℝ)) +
          ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) *
            bernoulliLogGammaShiftSeq (n - k - 2)) := by
  rw [bernoulliFractionalMoment_def,
    fractionalMoment_eq_of_contDiff k ((contDiff_bernoulliFun n).of_le le_top)]
  have hsum_even : (∑ j ∈ Finset.range (k + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (bernoulliFun n) 0 * alphaSeq (k - j) -
          iteratedDeriv j (bernoulliFun n) 1 * (alphaSeq (k - j) - 1))) =
      ∑ r ∈ Finset.Icc ((n - k + 1) / 2) (n / 2),
        ((k - (n - 2 * r)).factorial : ℝ) *
          ((n.factorial : ℝ) / ((2 * r).factorial : ℝ) * (bernoulli (2 * r) : ℝ)) := by
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ (n - j) / 2) ?_ ?_ ?_ ?_
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [bernoulliFun_boundary_term (by omega) (by omega), ite_eq_right (by omega)] at hne
      have hb : bernoulli (n - j) ≠ 0 := fun h ↦ by simp [h] at hne
      obtain ⟨t, ht⟩ := even_of_bernoulli_ne_zero (by omega) hb
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ hne₁ j₂ hj₂ hne₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      rw [bernoulliFun_boundary_term (by omega) (by omega), ite_eq_right (by omega)] at hne₁
      rw [bernoulliFun_boundary_term (by omega) (by omega), ite_eq_right (by omega)] at hne₂
      have hb₁ : bernoulli (n - j₁) ≠ 0 := fun h ↦ by simp [h] at hne₁
      have hb₂ : bernoulli (n - j₂) ≠ 0 := fun h ↦ by simp [h] at hne₂
      obtain ⟨t₁, ht₁⟩ := even_of_bernoulli_ne_zero (by omega) hb₁
      obtain ⟨t₂, ht₂⟩ := even_of_bernoulli_ne_zero (by omega) hb₂
      omega
    · intro r hr hne
      rw [Finset.mem_Icc] at hr
      refine ⟨n - 2 * r, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      rw [bernoulliFun_boundary_term (by omega) (by omega), ite_eq_right (by omega),
        show n - (n - 2 * r) = 2 * r by omega]
      exact hne
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [bernoulliFun_boundary_term (by omega) (by omega), ite_eq_right (by omega)] at hne ⊢
      have hb : bernoulli (n - j) ≠ 0 := fun h ↦ by simp [h] at hne
      obtain ⟨t, ht⟩ := even_of_bernoulli_ne_zero (by omega) hb
      have hidx : n - 2 * ((n - j) / 2) = j := by omega
      have hdiv : 2 * ((n - j) / 2) = n - j := by omega
      rw [hidx, hdiv]
  have hint : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (k + 2) (bernoulliFun n) x * Real.log (Real.Gamma (x + 1))) =
      (n.factorial : ℝ) / ((n - k - 2).factorial : ℝ) *
        bernoulliLogGammaShiftSeq (n - k - 2) := by
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv (k + 2) (bernoulliFun n) x =
          (n.factorial : ℝ) / ((n - k - 2).factorial : ℝ) * bernoulliFun (n - k - 2) x := by
      intro x
      rw [iteratedDeriv_bernoulliFun hk x, show n - (k + 2) = n - k - 2 by omega]
    simp_rw [hderiv_eq, mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_bernoulliFun_mul_log_Gamma_add_one]
  rw [hsum_even, hint, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
  have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hnc :
      (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnkf_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnk2f_ne : ((n - k - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnc_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hle : k - (n - 2 * r) ≤ 2 * r := by omega
    have hc2 : (((2 * r).choose (k - (n - 2 * r)) : ℝ)) *
        (((k - (n - 2 * r)).factorial : ℝ)) * (((n - k).factorial : ℝ)) =
        ((2 * r).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hle
      have hsub2 : 2 * r - (k - (n - 2 * r)) = n - k := by omega
      rw [hsub2] at h
      exact_mod_cast h
    have hkrf_ne : ((k - (n - 2 * r)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2rc_ne : (((2 * r).choose (k - (n - 2 * r)) : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    rw [hk1_fac, ← hnc, ← hc2]
    field_simp [hk1_ne, hkf_ne, hnkf_ne, hkrf_ne, hnc_ne, h2rc_ne]
  · have hnk_fac : ((n - k).factorial : ℝ) =
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * ((n - k - 2).factorial : ℝ) := by
      have h1 : n - k = (n - k - 2 + 1) + 1 := by omega
      have hnk_cast : (((n - k : ℕ) : ℝ)) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have hnk1_cast : (((n - k - 2 + 1 : ℕ) : ℝ)) = (n : ℝ) - (k : ℝ) - 1 := by
        have : n - k - 2 + 1 = n - k - 1 := by omega
        rw [this, Nat.cast_sub (by omega), hnk_cast]; push_cast; ring
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
        ← h1, hnk_cast, hnk1_cast]
      ring
    rw [hk1_fac, ← hnc, hnk_fac]
    field_simp [hk1_ne, hkf_ne, hnk2f_ne, hnc_ne]

end Papers.arxiv_2110_11643
