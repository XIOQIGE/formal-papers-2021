module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved Markov chains", arXiv:2102.05597, https://arxiv.org/abs/2102.05597. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05597.Setup

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.MarkovChain.RelaxationTime
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Logarithmic Gradient Estimate and Diameter Bound

Formalization of Section 2.3 (`\label{lm:lip}` and `\label{lm:diam}`) of Justin Salez, *Cutoff
for non-negatively curved Markov chains* (`arXiv:2102.05597v2`): the Poisson median lower-tail
inequality, the Poisson–Jensen adjoint ratio bound, adjoint sparsity and heat-kernel lower bounds,
the logarithmic gradient estimate for the continuous-time heat kernel, and the diameter bound in
terms of mixing and relaxation times.

## Main declarations

* `half_le_poisson_tail_of_le`: Poisson median upper-tail bound
  $\mathbb{P}(\mathrm{Pois}(\lambda) \ge d) \ge \frac{1}{2}$ for $d \le \lambda$.
* `adjointMatrix_mulVec_div_le`: Poisson–Jensen adjoint ratio bound
  $\sum_y P^\star(x, y) \frac{f(y)}{f(x)} \le e - 1 + \frac{1}{t}\log\frac{1}{P_t(o, x)}$.
* `inv_adjointMatrix_le_sparsity_sq`: adjoint sparsity bound
  $P^\star(x, y)^{-1} \le \Delta^2$ on edges of the support graph.
* `heatKernel_ge_of_diam_div_four_le`: heat-kernel lower bound
  $P_t(x, y) \ge \bigl(2 (4\Delta)^{\mathrm{diam}(X)}\bigr)^{-1}$ for $t \ge \mathrm{diam}(X) / 4$.
* `lipNorm_log_heatKernel_div_le`: logarithmic gradient estimate
  $\|\log(P_t(o, \cdot) / \pi(\cdot))\|_{\mathrm{lip}} \le 3(1 + \log \Delta)$ for
  $t \ge \mathrm{diam}(X) / 4$.
* `half_one_add_lt_sum_heatKernel_supportDist_le`: Chebyshev/Poisson concentration bound
  $P_t(o, A) > (1 + \varepsilon) / 2$ for the ball
  $A = \{x : \mathrm{dist}(o, x) \le t + \sqrt{2t / (1 - \varepsilon)}\}$.
* `supportDiam_le_two_mul_ctmcMixingTime_add_sqrt`: diameter bound
  $\mathrm{diam}(X) \le 2 t_{\mathrm{mix}}(\varepsilon) + \sqrt{8 t_{\mathrm{mix}}(\varepsilon) /
  (1 - \varepsilon)} + \sqrt{8 t_{\mathrm{rel}} / (1 - \varepsilon)}$.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`), Section 2.3:
* `\label{lm:lip}` (and `\label{key}`):
  `half_le_poisson_tail_of_le`, `adjointMatrix_mulVec_div_le`,
  `inv_adjointMatrix_le_sparsity_sq`, `heatKernel_ge_of_diam_div_four_le`,
  `lipNorm_log_heatKernel_div_le`.
* `\label{lm:diam}` (and `\label{pip}`):
  `half_one_add_lt_sum_heatKernel_supportDist_le`,
  `supportDiam_le_two_mul_ctmcMixingTime_add_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix NNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory TauCeti


/-! ### 1. Elementary Poisson identities and median upper-tail bound -/


private lemma hasSum_poisson_weights (a : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-a) * (a ^ k / (k.factorial : ℝ))) 1 := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun k ↦ by simp only [smul_eq_mul]; ring

private lemma poisson_weight_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ha k) (Nat.cast_nonneg _))

private lemma hasSum_poisson_first_moment (a : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (Real.exp (-a) * (a ^ k / (k.factorial : ℝ)))) a := by
  have h0 : HasSum (fun k : ℕ ↦ a * (Real.exp (-a) * (a ^ k / (k.factorial : ℝ)))) a := by
    simpa only [mul_one] using (hasSum_poisson_weights a).mul_left a
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine h0.congr_fun fun k ↦ ?_
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma hasSum_poisson_falling_second_moment (a : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) *
      (Real.exp (-a) * (a ^ k / (k.factorial : ℝ)))) (a ^ 2) := by
  have h0 : HasSum (fun k : ℕ ↦ a ^ 2 * (Real.exp (-a) * (a ^ k / (k.factorial : ℝ)))) (a ^ 2) := by
    simpa only [mul_one] using (hasSum_poisson_weights a).mul_left (a ^ 2)
  rw [← hasSum_nat_add_iff' 2]
  have hsum2 : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) *
      (Real.exp (-a) * (a ^ i / (i.factorial : ℝ))) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [hsum2, sub_zero]
  refine h0.congr_fun fun k ↦ ?_
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_mul, pow_succ, pow_succ]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hk2 : (((k + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp
  ring

private lemma hasSum_poisson_second_central_moment (a : ℝ) :
    HasSum (fun k : ℕ ↦
      Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) * ((k : ℝ) - a) ^ 2) a := by
  have h2 := hasSum_poisson_falling_second_moment a
  have h1 := hasSum_poisson_first_moment a
  have h0 := hasSum_poisson_weights a
  have hcomb : HasSum (fun k : ℕ ↦
      (k : ℝ) * ((k : ℝ) - 1) * (Real.exp (-a) * (a ^ k / (k.factorial : ℝ))) +
      (1 - 2 * a) * ((k : ℝ) * (Real.exp (-a) * (a ^ k / (k.factorial : ℝ)))) +
      a ^ 2 * (Real.exp (-a) * (a ^ k / (k.factorial : ℝ))))
      (a ^ 2 + (1 - 2 * a) * a + a ^ 2 * 1) :=
    (h2.add (h1.mul_left (1 - 2 * a))).add (h0.mul_left (a ^ 2))
  rw [show a ^ 2 + (1 - 2 * a) * a + a ^ 2 * 1 = a by ring] at hcomb
  exact hcomb.congr_fun fun k ↦ by ring

private lemma poisson_lower_sum_le_half_nat (m : ℕ) :
    let n : ℕ := m + 1
    ∑ k ∈ Finset.range n, Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) ≤ 1 / 2 := by
  intro n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hpair : ∀ j : ℕ, j < n →
      (n : ℝ) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) ≤
        (n : ℝ) ^ (n + j) / ((n + j).factorial : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hsub : n - 1 - 0 = m := by omega
      rw [hsub, Nat.add_zero]
      have heq : (n : ℝ) ^ n / (n.factorial : ℝ) = (n : ℝ) ^ m / (m.factorial : ℝ) := by
        dsimp only [n]
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp
      exact le_of_eq heq.symm
    | succ j ih =>
      intro hj
      have hj' : j < n := Nat.lt_of_succ_lt hj
      have hih := ih hj'
      set r : ℕ := n - 1 - (j + 1)
      have hr1 : n - 1 - j = r + 1 := by omega
      have ha_step : (n : ℝ) ^ r / (r.factorial : ℝ) =
          (((r + 1 : ℕ) : ℝ) / (n : ℝ)) *
            ((n : ℝ) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ)) := by
        rw [hr1, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        field_simp [hn_pos.ne']
      have hb_step : (n : ℝ) ^ (n + (j + 1)) / ((n + (j + 1)).factorial : ℝ) =
          ((n : ℝ) / ((n + j + 1 : ℕ) : ℝ)) *
            ((n : ℝ) ^ (n + j) / ((n + j).factorial : ℝ)) := by
        rw [show n + (j + 1) = (n + j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hf : ((n + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnj : ((n + j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp
      have hratio : ((r + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (n : ℝ) / ((n + j + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hn_pos (Nat.cast_pos.mpr (Nat.succ_pos _))]
        have hcast : ((r + 1 : ℕ) : ℝ) = (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          have : r + 1 + (j + 1) = n := by omega
          have hthis : ((r + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
          linarith
        have hcast2 : ((n + j + 1 : ℕ) : ℝ) = (n : ℝ) + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, hcast2]
        nlinarith [sq_nonneg ((j + 1 : ℕ) : ℝ)]
      rw [ha_step, hb_step]
      exact mul_le_mul hratio hih (div_nonneg (pow_nonneg hn_pos.le _) (Nat.cast_nonneg _))
        (div_nonneg hn_pos.le (Nat.cast_nonneg _))
  have hsum_le : ∑ k ∈ Finset.range n,
        Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) ≤
      ∑ j ∈ Finset.range n,
        Real.exp (-(n : ℝ)) * ((n : ℝ) ^ (n + j) / ((n + j).factorial : ℝ)) := by
    rw [← Finset.sum_range_reflect (fun k ↦
      Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) n]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact mul_le_mul_of_nonneg_left (hpair j (Finset.mem_range.mp hj)) (Real.exp_pos _).le
  have hupper_le : (∑ k ∈ Finset.range n,
        Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) +
      (∑ j ∈ Finset.range n,
        Real.exp (-(n : ℝ)) * ((n : ℝ) ^ (n + j) / ((n + j).factorial : ℝ))) ≤ 1 := by
    have hcat : (∑ k ∈ Finset.range n,
          Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) +
        (∑ j ∈ Finset.range n,
          Real.exp (-(n : ℝ)) * ((n : ℝ) ^ (n + j) / ((n + j).factorial : ℝ))) =
        ∑ k ∈ Finset.range (n + n),
          Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) :=
      (Finset.sum_range_add _ n n).symm
    rw [hcat]
    exact sum_le_hasSum (Finset.range (n + n))
      (fun k _ ↦ poisson_weight_nonneg hn_pos.le k) (hasSum_poisson_weights (n : ℝ))
  linarith

/-- **Poisson median upper-tail bound**: for every $d \in \mathbb{N}$ and real $\lambda \ge d$,
the Poisson upper tail $\mathbb{P}(\mathrm{Pois}(\lambda) \ge d)$ is at least $\frac{1}{2}$. -/
theorem half_le_poisson_tail_of_le {d : ℕ} {a : ℝ} (hda : (d : ℝ) ≤ a) :
    (1 / 2 : ℝ) ≤ ∑' k : ℕ, if d ≤ k then Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) else 0 := by
  have ha : 0 ≤ a := (Nat.cast_nonneg d).trans hda
  have hsum_all := hasSum_poisson_weights a
  have hsplit : (∑' k : ℕ, if d ≤ k then Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) else 0) =
      1 - ∑ k ∈ Finset.range d, Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) := by
    have hfin : HasSum (fun k : ℕ ↦
        if k < d then Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) else 0)
        (∑ k ∈ Finset.range d, Real.exp (-a) * (a ^ k / (k.factorial : ℝ))) := by
      have h0 : HasSum (fun k : ℕ ↦
          if k < d then Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) else 0)
          (∑ k ∈ Finset.range d,
            if k < d then Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) else 0) :=
        hasSum_sum_of_ne_finset_zero (s := Finset.range d)
          (fun k hk ↦ by rw [Finset.mem_range] at hk; exact ite_eq_right hk)
      rwa [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)] at h0
    have hdiff := hsum_all.sub hfin
    refine (hdiff.congr_fun fun k ↦ ?_).tsum_eq
    by_cases hk : d ≤ k
    · rw [ite_eq_left hk, ite_eq_right (not_lt.mpr hk), sub_zero]
    · rw [ite_eq_right hk, ite_eq_left (not_le.mp hk), sub_self]
  rw [hsplit]
  suffices hle : ∑ k ∈ Finset.range d, Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) ≤ 1 / 2 by
    linarith
  cases d with
  | zero => norm_num
  | succ m =>
    let r : ℝ≥0 := ⟨a, ha⟩
    let rd : ℝ≥0 := ⟨((m + 1 : ℕ) : ℝ), Nat.cast_nonneg _⟩
    have hcongr (x : ℝ≥0) :
        ∑ k ∈ Finset.range (m + 1), Real.exp (-(x : ℝ)) * ((x : ℝ) ^ k / (k.factorial : ℝ)) =
          ∑ k ∈ Finset.range (m + 1), Po(x).real {k} :=
      Finset.sum_congr rfl fun k _ ↦ by rw [poissonMeasure_real_singleton]; ring
    have hmono : ∑ k ∈ Finset.range (m + 1), Real.exp (-a) * (a ^ k / (k.factorial : ℝ)) ≤
        ∑ k ∈ Finset.range (m + 1),
          Real.exp (-((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) := by
      change ∑ k ∈ Finset.range (m + 1),
          Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k / (k.factorial : ℝ)) ≤
        ∑ k ∈ Finset.range (m + 1),
          Real.exp (-(rd : ℝ)) * ((rd : ℝ) ^ k / (k.factorial : ℝ))
      rw [hcongr r, hcongr rd, TauCeti.Probability.sum_range_poissonMeasure_real_singleton,
        TauCeti.Probability.sum_range_poissonMeasure_real_singleton]
      have hreg := regularizedGamma_monotone ((m : ℝ) + 1) (show (rd : ℝ) ≤ (r : ℝ) from hda)
      linarith
    exact hmono.trans (poisson_lower_sum_le_half_nat m)


/-! ### 2. Logarithmic gradient estimate (`lm:lip`) -/


section LogGradientEstimate
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_pow_eq_pow_succ (P : Matrix X X ℝ) (k : ℕ) (o x : X) :
    ∑ y : X, (P ^ k) o y * P y x = (P ^ (k + 1)) o x := by
  rw [pow_succ, Matrix.mul_apply]

/-- **Poisson–Jensen adjoint ratio bound** (`lm:lip`): for an irreducible stochastic matrix $P$,
stationary distribution $\pi$, $o \in X$, and $t > 0$, letting $f(x) = P_t(o, x) / \pi(x)$,
$\sum_y P^\star(x, y) \frac{f(y)}{f(x)} \le e - 1 + \frac{1}{t} \log \frac{1}{P_t(o, x)}$. -/
theorem adjointMatrix_mulVec_div_le {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (o : X) {t : ℝ} (ht : 0 < t) (x : X) :
    let f : X → ℝ := fun z ↦ (heatKernel P) t o z / π z
    ∑ y : X, (adjointMatrix P) π x y * (f y / f x) ≤
      Real.exp 1 - 1 + (1 / t) * Real.log (1 / (heatKernel P) t o x) := by
  intro f
  have hπ_pos : ∀ z : X, 0 < π z := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have hPt_pos : 0 < (heatKernel P) t o x := heatKernel_pos_of_isIrreducible hP hIrr ht o x
  have hfx_pos : 0 < f x := div_pos hPt_pos (hπ_pos x)
  let q : ℕ → ℝ := fun k ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ))
  have hq_nn : ∀ k : ℕ, 0 ≤ q k := fun k ↦
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht.le k) (Nat.cast_nonneg _))
  have hPpow_nn : ∀ k : ℕ, ∀ a b : X, 0 ≤ (P ^ k) a b := fun k a b ↦ (hP.pow k).nonneg a b
  have hPpow_le_one : ∀ k : ℕ, ∀ a b : X, (P ^ k) a b ≤ 1 := fun k a b ↦
    (Finset.single_le_sum (fun z _ ↦ hPpow_nn k a z) (Finset.mem_univ b)).trans_eq
      ((hP.pow k).row_sum a)
  have hsum_Pt : HasSum (fun k : ℕ ↦ q k * (P ^ k) o x) ((heatKernel P) t o x) :=
    hasSum_heatKernel_poisson P t o x
  have hsum_y : ∀ y : X, HasSum (fun k : ℕ ↦ t * (q k * (P ^ k) o y * P y x))
      (t * ((heatKernel P) t o y * P y x)) := fun y ↦
    (((hasSum_heatKernel_poisson P t o y).mul_right (P y x)).mul_left t)
  have hsum_tot : HasSum (fun k : ℕ ↦ ∑ y : X, t * (q k * (P ^ k) o y * P y x))
      (∑ y : X, t * ((heatKernel P) t o y * P y x)) :=
    hasSum_sum fun y _ ↦ hsum_y y
  have hlhs_eq : ∑ y : X, t * ((heatKernel P) t o y * P y x) =
      t * (π x * ∑ y : X, (adjointMatrix P) π x y * f y) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [adjointMatrix_apply, f]
    field_simp [(hπ_pos x).ne', (hπ_pos y).ne']
  have hsum_k : HasSum (fun k : ℕ ↦ (k : ℝ) * (q k * (P ^ k) o x))
      (t * (π x * ∑ y : X, (adjointMatrix P) π x y * f y)) := by
    rw [← hlhs_eq, ← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine hsum_tot.congr_fun fun k ↦ ?_
    have hq_step : t * q k = ((k + 1 : ℕ) : ℝ) * q (k + 1) := by
      dsimp only [q]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    calc ((k + 1 : ℕ) : ℝ) * (q (k + 1) * (P ^ (k + 1)) o x)
        = (t * q k) * ∑ y : X, (P ^ k) o y * P y x := by
          rw [hq_step, sum_pow_eq_pow_succ]; ring
      _ = ∑ y : X, t * (q k * (P ^ k) o y * P y x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  set S : ℝ := ∑ y : X, (adjointMatrix P) π x y * (f y / f x)
  set v : ℝ := t * S
  let w : ℕ → ℝ := fun k ↦ q k * (P ^ k) o x / (heatKernel P) t o x
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦
    div_nonneg (mul_nonneg (hq_nn k) (hPpow_nn k o x)) hPt_pos.le
  have hsum_w : HasSum w 1 := by
    simpa [w, div_self hPt_pos.ne'] using hsum_Pt.div_const ((heatKernel P) t o x)
  have hsum_kw : HasSum (fun k : ℕ ↦ (k : ℝ) * w k) v := by
    have hdiv := hsum_k.div_const ((heatKernel P) t o x)
    have hv_eq : t * (π x * ∑ y : X, (adjointMatrix P) π x y * f y) / (heatKernel P) t o x = v := by
      dsimp only [v, S]
      have hPx : (heatKernel P) t o x = π x * f x := by
        dsimp only [f]; field_simp [(hπ_pos x).ne']
      rw [hPx, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      field_simp [(hπ_pos x).ne', hfx_pos.ne']
    rw [hv_eq] at hdiv
    exact hdiv.congr_fun fun k ↦ by dsimp only [w]; ring
  have hsum_exp_dom : HasSum (fun k : ℕ ↦ Real.exp k * q k) (Real.exp (t * (Real.exp 1 - 1))) := by
    have hbase := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * Real.exp 1)).mul_left
      (Real.exp (-t))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
      show -t + t * Real.exp 1 = t * (Real.exp 1 - 1) by ring] at hbase
    refine hbase.congr_fun fun k ↦ ?_
    dsimp only [q]
    simp only [smul_eq_mul, mul_pow, ← Real.exp_nat_mul, mul_one]
    ring
  have hterm_le_dom : ∀ k : ℕ, w k * Real.exp k ≤ Real.exp k * q k / (heatKernel P) t o x := by
    intro k
    dsimp only [w]
    calc q k * (P ^ k) o x / (heatKernel P) t o x * Real.exp k
        = Real.exp k * q k * (P ^ k) o x / (heatKernel P) t o x := by ring
      _ ≤ Real.exp k * q k * 1 / (heatKernel P) t o x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hPpow_le_one k o x)
              (mul_nonneg (Real.exp_pos _).le (hq_nn k)))
            hPt_pos.le
      _ = Real.exp k * q k / (heatKernel P) t o x := by rw [mul_one]
  have hsumm_exp_w : Summable (fun k : ℕ ↦ w k * Real.exp k) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (Real.exp_pos _).le) hterm_le_dom
      (hsum_exp_dom.div_const ((heatKernel P) t o x)).summable
  have hsum_tangent : HasSum (fun k : ℕ ↦ Real.exp v * (w k + ((k : ℝ) * w k - v * w k)))
      (Real.exp v) := by
    have h := (hsum_w.add (hsum_kw.sub (hsum_w.mul_left v))).mul_left (Real.exp v)
    simpa [mul_one, sub_self, add_zero] using h
  have hjensen : Real.exp v ≤ ∑' k : ℕ, w k * Real.exp k := by
    rw [← hsum_tangent.tsum_eq]
    refine hsum_tangent.summable.tsum_le_tsum (fun k ↦ ?_) hsumm_exp_w
    have hexp_ge : Real.exp v * (1 + ((k : ℝ) - v)) ≤ Real.exp k := by
      have h1 := Real.add_one_le_exp ((k : ℝ) - v)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
      rw [← Real.exp_add, add_sub_cancel] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (hw_nn k)
    linarith
  have hupper : ∑' k : ℕ, w k * Real.exp k ≤
      Real.exp (t * (Real.exp 1 - 1)) / (heatKernel P) t o x := by
    rw [← (hsum_exp_dom.div_const ((heatKernel P) t o x)).tsum_eq]
    exact hsumm_exp_w.tsum_le_tsum hterm_le_dom
      (hsum_exp_dom.div_const ((heatKernel P) t o x)).summable
  have hcomb : Real.exp v ≤ Real.exp (t * (Real.exp 1 - 1)) / (heatKernel P) t o x :=
    hjensen.trans hupper
  have hlog := Real.log_le_log (Real.exp_pos v) hcomb
  rw [Real.log_exp, Real.log_div (Real.exp_pos _).ne' hPt_pos.ne', Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog ht.le
  have hS_eq : v / t = S := mul_div_cancel_left₀ S ht.ne'
  rw [hS_eq] at hdiv
  calc S ≤ (t * (Real.exp 1 - 1) - Real.log ((heatKernel P) t o x)) / t := hdiv
    _ = Real.exp 1 - 1 + t⁻¹ * -Real.log ((heatKernel P) t o x) := by
        field_simp [ht.ne']; ring
    _ = Real.exp 1 - 1 + (1 / t) * Real.log (1 / (heatKernel P) t o x) := by
        rw [one_div, one_div, Real.log_inv]

end LogGradientEstimate

section AdjointSparsity
variable {X : Type*} [Fintype X]

/-- **Adjoint sparsity bound** (`Delta1`): for an irreducible stochastic matrix $P$ with symmetric
support and stationary distribution $\pi$, $P^\star(x, y)^{-1} \le \Delta^2$ on every edge
$x \sim y$ of the support graph. -/
theorem inv_adjointMatrix_le_sparsity_sq {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure P π) {x y : X} (hadj : ((supportGraph P) hSymm).Adj x y) :
    ((adjointMatrix P) π x y)⁻¹ ≤ ((sparsity P) hSymm) ^ 2 := by
  have hπ_pos : ∀ z : X, 0 < π z := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have hPstar : IsStochasticMatrix ((adjointMatrix P) π) :=
    isStochasticMatrix_adjointMatrix hP hstat hπ_pos
  have hPstar_pos : 0 < (adjointMatrix P) π x y := by
    rw [adjointMatrix_apply]
    exact div_pos (mul_pos (hπ_pos y) (hSymm.symm hadj.2)) (hπ_pos x)
  have hPstar_le1 : (adjointMatrix P) π y x ≤ 1 :=
    (Finset.single_le_sum (fun z _ ↦ hPstar.nonneg y z) (Finset.mem_univ x)).trans_eq
      (hPstar.row_sum y)
  have hprod : P x y * P y x ≤ (adjointMatrix P) π x y := by
    rw [← adjointMatrix_mul_symm P hπ_pos x y]
    exact mul_le_of_le_one_right hPstar_pos.le hPstar_le1
  have hinv_le : ((adjointMatrix P) π x y)⁻¹ ≤ (P x y)⁻¹ * (P y x)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hadj.2 (hSymm.symm hadj.2)) hprod
  have h1 : (P x y)⁻¹ ≤ (sparsity P) hSymm := inv_le_sparsity_of_adj hadj
  have h2 : (P y x)⁻¹ ≤ (sparsity P) hSymm := inv_le_sparsity_of_adj hadj.symm
  rw [sq]
  exact hinv_le.trans (mul_le_mul h1 h2 (inv_nonneg.mpr (hSymm.symm hadj.2).le)
    (sparsity_nonneg P hSymm))

end AdjointSparsity

section HeatKernelLowerAndLip
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma pow_idle_ge_of_walk {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hΔ : 1 ≤ (sparsity P) hSymm) :
    let Phat : Matrix X X ℝ := (3 / 4 : ℝ) • 1 + (1 / 4 : ℝ) • P
    ∀ {x y : X} (w : ((supportGraph P) hSymm).Walk x y),
      ((4 * (sparsity P) hSymm)⁻¹) ^ w.length ≤ (Phat ^ w.length) x y := by
  intro Phat x y w
  have hΔ_pos : 0 < (sparsity P) hSymm := zero_lt_one.trans_le hΔ
  have hPhat_nn : ∀ a b : X, 0 ≤ Phat a b := fun a b ↦ by
    dsimp only [Phat]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hab : a = b
    · rw [ite_eq_left hab]; linarith [hP.nonneg a b]
    · rw [ite_eq_right hab]; linarith [hP.nonneg a b]
  have hPhat_pow_nn : ∀ n : ℕ, ∀ a b : X, 0 ≤ (Phat ^ n) a b := fun n ↦ by
    induction n with
    | zero => intro a b; by_cases hab : a = b <;> simp [hab]
    | succ k ih =>
      intro a b; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih a z) (hPhat_nn z b)
  induction w with
  | nil => simp
  | @cons u v z huv r ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', pow_succ', Matrix.mul_apply]
    have hstep : (4 * (sparsity P) hSymm)⁻¹ ≤ Phat u v := by
      dsimp only [Phat]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        ite_eq_right huv.ne, mul_zero, zero_add]
      have hinv : ((sparsity P) hSymm)⁻¹ ≤ P u v := inv_sparsity_le_of_adj huv
      calc (4 * (sparsity P) hSymm)⁻¹ = (1 / 4 : ℝ) * ((sparsity P) hSymm)⁻¹ := by
            rw [mul_inv, one_div]
        _ ≤ (1 / 4 : ℝ) * P u v := mul_le_mul_of_nonneg_left hinv (by norm_num)
    calc (4 * (sparsity P) hSymm)⁻¹ * (4 * (sparsity P) hSymm)⁻¹ ^ r.length
        ≤ Phat u v * (Phat ^ r.length) v z :=
          mul_le_mul hstep ih (pow_nonneg (inv_nonneg.mpr (by positivity)) _) (hPhat_nn u v)
      _ ≤ ∑ a : X, Phat u a * (Phat ^ r.length) a z :=
          Finset.single_le_sum (fun a _ ↦ mul_nonneg (hPhat_nn u a) (hPhat_pow_nn r.length a z))
            (Finset.mem_univ v)

/-- **Heat-kernel lower bound** (`Delta2`): for an irreducible stochastic matrix $P$ with
symmetric support on at least $2$ states and $t \ge \mathrm{diam}(X) / 4$, every entry satisfies
$P_t(x, y) \ge \bigl(2 (4\Delta)^{\mathrm{diam}(X)}\bigr)^{-1}$. -/
theorem heatKernel_ge_of_diam_div_four_le {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hcard : 2 ≤ Fintype.card X)
    {t : ℝ} (ht : ((supportDiam P) hSymm : ℝ) / 4 ≤ t) (x y : X) :
    (2 * (4 * (sparsity P) hSymm) ^ ((supportDiam P) hSymm))⁻¹ ≤ (heatKernel P) t x y := by
  have hNonempty : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hΔ : 1 ≤ (sparsity P) hSymm := one_le_sparsity hSymm hP hIrr hcard
  have hΔ_pos : 0 < (sparsity P) hSymm := zero_lt_one.trans_le hΔ
  set D : ℕ := (supportDiam P) hSymm
  let Phat : Matrix X X ℝ := (3 / 4 : ℝ) • 1 + (1 / 4 : ℝ) • P
  have hPhat : IsStochasticMatrix Phat := by
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · dsimp only [Phat]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hab : a = b
      · rw [ite_eq_left hab]; linarith [hP.nonneg a b]
      · rw [ite_eq_right hab]; linarith [hP.nonneg a b]
    · dsimp only [Phat]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        hP.row_sum a]
      norm_num
  have hgen : t • (P - 1) = (4 * t) • (Phat - 1) := by
    ext a b
    dsimp only [Phat]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hker : (heatKernel P) t = (heatKernel Phat) (4 * t) := by
    rw [heatKernel_def, heatKernel_def, hgen]
  have hpow_D : ∀ u v : X, ((4 * (sparsity P) hSymm)⁻¹) ^ D ≤ (Phat ^ D) u v := fun u v ↦ by
    obtain ⟨w, hw⟩ :=
      (supportGraph_connected_of_isIrreducible hSymm hIrr).exists_walk_length_eq_dist u v
    have hlen_le : w.length ≤ D := hw.le.trans (supportDist_le_supportDiam P hSymm u v)
    have hsplit : D = w.length + (D - w.length) := (Nat.add_sub_of_le hlen_le).symm
    have hdiag_v : ∀ m : ℕ, ((4 * (sparsity P) hSymm)⁻¹) ^ m ≤ (Phat ^ m) v v := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.mul_apply]
        have hdv : (4 * (sparsity P) hSymm)⁻¹ ≤ Phat v v := by
          dsimp only [Phat]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
          have hle : (4 * (sparsity P) hSymm)⁻¹ ≤ 1 / 4 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
          linarith [hP.nonneg v v]
        calc ((4 * (sparsity P) hSymm)⁻¹) ^ k * (4 * (sparsity P) hSymm)⁻¹
            ≤ (Phat ^ k) v v * Phat v v :=
              mul_le_mul ih hdv (inv_nonneg.mpr (by positivity)) ((hPhat.pow k).nonneg v v)
          _ ≤ ∑ z : X, (Phat ^ k) v z * Phat z v :=
              Finset.single_le_sum (fun z _ ↦ mul_nonneg ((hPhat.pow k).nonneg v z)
                (hPhat.nonneg z v)) (Finset.mem_univ v)
    rw [hsplit, pow_add, pow_add, Matrix.mul_apply]
    calc ((4 * (sparsity P) hSymm)⁻¹) ^ w.length * ((4 * (sparsity P) hSymm)⁻¹) ^ (D - w.length)
        ≤ (Phat ^ w.length) u v * (Phat ^ (D - w.length)) v v :=
          mul_le_mul (pow_idle_ge_of_walk hSymm hP hΔ w) (hdiag_v (D - w.length))
            (pow_nonneg (inv_nonneg.mpr (by positivity)) _) ((hPhat.pow w.length).nonneg u v)
      _ ≤ ∑ z : X, (Phat ^ w.length) u z * (Phat ^ (D - w.length)) z v :=
          Finset.single_le_sum (fun z _ ↦ mul_nonneg ((hPhat.pow w.length).nonneg u z)
            ((hPhat.pow (D - w.length)).nonneg z v)) (Finset.mem_univ v)
  have hpow_ge : ∀ k : ℕ, D ≤ k → ((4 * (sparsity P) hSymm)⁻¹) ^ D ≤ (Phat ^ k) x y := fun k hk ↦ by
    have hk_eq : k = (k - D) + D := (Nat.sub_add_cancel hk).symm
    rw [hk_eq, pow_add, Matrix.mul_apply]
    calc ((4 * (sparsity P) hSymm)⁻¹) ^ D
        = (∑ z : X, (Phat ^ (k - D)) x z) * ((4 * (sparsity P) hSymm)⁻¹) ^ D := by
          rw [(hPhat.pow (k - D)).row_sum x, one_mul]
      _ = ∑ z : X, (Phat ^ (k - D)) x z * ((4 * (sparsity P) hSymm)⁻¹) ^ D := Finset.sum_mul ..
      _ ≤ ∑ z : X, (Phat ^ (k - D)) x z * (Phat ^ D) z y :=
          Finset.sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (hpow_D z y) ((hPhat.pow (k - D)).nonneg x z)
  have h4t : (D : ℝ) ≤ 4 * t := by linarith
  have h4t_nn : 0 ≤ 4 * t := (Nat.cast_nonneg D).trans h4t
  let q : ℕ → ℝ := fun k ↦ Real.exp (-(4 * t)) * ((4 * t) ^ k / (k.factorial : ℝ))
  have hq_nn : ∀ k : ℕ, 0 ≤ q k := fun k ↦
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg h4t_nn k) (Nat.cast_nonneg _))
  have hsum_Phat := hasSum_heatKernel_poisson Phat (4 * t) x y
  have hsum_tail_summ : Summable (fun k : ℕ ↦ if D ≤ k then q k else 0) :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hq_nn k; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact hq_nn k])
      (hasSum_poisson_weights (4 * t)).summable
  have htail_le :
      (∑' k : ℕ, if D ≤ k then q k else 0) * ((4 * (sparsity P) hSymm)⁻¹) ^ D ≤
        (heatKernel Phat) (4 * t) x y := by
    rw [← tsum_mul_right, ← hsum_Phat.tsum_eq]
    refine (hsum_tail_summ.mul_right _).tsum_le_tsum (fun k ↦ ?_) hsum_Phat.summable
    by_cases hk : D ≤ k
    · rw [ite_eq_left hk]; exact mul_le_mul_of_nonneg_left (hpow_ge k hk) (hq_nn k)
    · rw [ite_eq_right hk, zero_mul]; exact mul_nonneg (hq_nn k) ((hPhat.pow k).nonneg x y)
  have hhalf := half_le_poisson_tail_of_le h4t
  rw [hker]
  calc (2 * (4 * (sparsity P) hSymm) ^ D)⁻¹
      = (1 / 2 : ℝ) * ((4 * (sparsity P) hSymm)⁻¹) ^ D := by rw [mul_inv, one_div, inv_pow]
    _ ≤ (∑' k : ℕ, if D ≤ k then q k else 0) * ((4 * (sparsity P) hSymm)⁻¹) ^ D :=
        mul_le_mul_of_nonneg_right hhalf (pow_nonneg (inv_nonneg.mpr (by positivity)) _)
    _ ≤ (heatKernel Phat) (4 * t) x y := htail_le

private lemma log_const_bound {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    Real.log (Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log Δ) ≤ 3 + Real.log Δ := by
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ
  have he_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3_gt : (19 : ℝ) < Real.exp 3 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h2 : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    linarith [show (19 : ℝ) < (2.71 : ℝ) ^ 3 by norm_num]
  have hlogΔ : Real.log Δ ≤ Δ - 1 := Real.log_le_sub_one_of_pos hΔ_pos
  have harg_pos : 0 < Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log Δ := by
    have : 0 ≤ Real.log Δ := Real.log_nonneg hΔ
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  have harg_le : Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log Δ ≤ Real.exp 3 * Δ := by
    have hlin : Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log Δ ≤ 10.12 + 4 * (Δ - 1) := by
      linarith
    have h2 : 10.12 + 4 * (Δ - 1) ≤ 19 * Δ := by linarith
    have h3 : 19 * Δ ≤ Real.exp 3 * Δ := mul_le_mul_of_nonneg_right he3_gt.le hΔ_pos.le
    linarith
  calc Real.log (Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log Δ)
      ≤ Real.log (Real.exp 3 * Δ) := Real.log_le_log harg_pos harg_le
    _ = 3 + Real.log Δ := by
        rw [Real.log_mul (Real.exp_pos 3).ne' hΔ_pos.ne', Real.log_exp]

/-- **Logarithmic gradient estimate** (`lm:lip`): for an irreducible stochastic matrix $P$ with
symmetric support on at least $2$ states, stationary distribution $\pi$, initial state $o \in X$,
and $t \ge \mathrm{diam}(X) / 4$,
$\|\log(P_t(o, \cdot) / \pi(\cdot))\|_{\mathrm{lip}} \le 3 (1 + \log \Delta)$. -/
theorem lipNorm_log_heatKernel_div_le {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hcard : 2 ≤ Fintype.card X)
    {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π) (o : X) {t : ℝ}
    (ht : ((supportDiam P) hSymm : ℝ) / 4 ≤ t) :
    (lipNorm P) hSymm (fun x ↦ Real.log ((heatKernel P) t o x / π x)) ≤
      3 * (1 + Real.log ((sparsity P) hSymm)) := by
  have hΔ : 1 ≤ (sparsity P) hSymm := one_le_sparsity hSymm hP hIrr hcard
  have hΔ_pos : 0 < (sparsity P) hSymm := zero_lt_one.trans_le hΔ
  have hD : 1 ≤ (supportDiam P) hSymm := one_le_supportDiam hSymm hIrr hcard
  have hD_pos : (0 : ℝ) < ((supportDiam P) hSymm : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hπ_pos : ∀ z : X, 0 < π z := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  let f : X → ℝ := fun z ↦ (heatKernel P) t o z / π z
  have hf_pos : ∀ z : X, 0 < f z := fun z ↦
    div_pos (heatKernel_pos_of_isIrreducible hP hIrr ht_pos o z) (hπ_pos z)
  have hPstar_nn : ∀ a b : X, 0 ≤ (adjointMatrix P) π a b :=
    (isStochasticMatrix_adjointMatrix hP hstat hπ_pos).nonneg
  have hbound : ∀ x y : X, ((supportGraph P) hSymm).Adj x y →
      Real.log (f y) - Real.log (f x) ≤ 3 * (1 + Real.log ((sparsity P) hSymm)) := by
    intro x y hadj
    have hPstar_pos : 0 < (adjointMatrix P) π x y := by
      rw [adjointMatrix_apply]
      exact div_pos (mul_pos (hπ_pos y) (hSymm.symm hadj.2)) (hπ_pos x)
    have hsingle : (adjointMatrix P) π x y * (f y / f x) ≤
        ∑ z : X, (adjointMatrix P) π x z * (f z / f x) :=
      Finset.single_le_sum (fun z _ ↦ mul_nonneg (hPstar_nn x z) (div_pos (hf_pos z) (hf_pos x)).le)
        (Finset.mem_univ y)
    have hjensen := adjointMatrix_mulVec_div_le hP hIrr hπ hstat o ht_pos x
    have hPt_ge := heatKernel_ge_of_diam_div_four_le hSymm hP hIrr hcard ht o x
    have hPt_pos : 0 < (heatKernel P) t o x := heatKernel_pos_of_isIrreducible hP hIrr ht_pos o x
    have hinv_le : 1 / (heatKernel P) t o x ≤ 2
        * (4 * (sparsity P) hSymm) ^ ((supportDiam P) hSymm) := by
      rw [one_div]
      simpa [inv_inv] using inv_anti₀ (inv_pos.mpr (by positivity)) hPt_ge
    have hlog_inv : Real.log (1 / (heatKernel P) t o x) ≤
        Real.log 2 +
          ((supportDiam P) hSymm : ℝ) * (2 * Real.log 2 + Real.log ((sparsity P) hSymm)) := by
      calc Real.log (1 / (heatKernel P) t o x)
          ≤ Real.log (2 * (4 * (sparsity P) hSymm) ^ ((supportDiam P) hSymm)) :=
            Real.log_le_log (one_div_pos.mpr hPt_pos) hinv_le
        _ = Real.log 2 + ((supportDiam P) hSymm : ℝ) * Real.log (4 * (sparsity P) hSymm) := by
            rw [Real.log_mul two_ne_zero (pow_pos (by positivity) _).ne', Real.log_pow]
        _ = Real.log 2 +
              ((supportDiam P) hSymm : ℝ) * (2 * Real.log 2 + Real.log ((sparsity P) hSymm)) := by
            rw [Real.log_mul (by norm_num) hΔ_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.log_pow]; norm_num
    have hinv_t : 1 / t ≤ 4 / ((supportDiam P) hSymm : ℝ) := by
      rw [div_le_div_iff₀ ht_pos hD_pos]; linarith
    have hlog_nn : 0 ≤ Real.log (1 / (heatKernel P) t o x) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hPt_pos]
      have hstoch := isStochasticMatrix_heatKernel hP ht_pos.le
      exact (Finset.single_le_sum (fun z _ ↦ hstoch.nonneg o z)
        (Finset.mem_univ x)).trans_eq (hstoch.row_sum o)
    have hterm_le : (1 / t) * Real.log (1 / (heatKernel P) t o x) ≤
        12 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm) := by
      have h1 : (1 / t) * Real.log (1 / (heatKernel P) t o x) ≤
          (4 / ((supportDiam P) hSymm : ℝ)) *
            (Real.log 2 +
              ((supportDiam P) hSymm : ℝ) * (2 * Real.log 2 + Real.log ((sparsity P) hSymm))) :=
        mul_le_mul hinv_t hlog_inv hlog_nn (by positivity)
      have hD_ge1 : (1 : ℝ) ≤ ((supportDiam P) hSymm : ℝ) := Nat.one_le_cast.mpr hD
      have h4div : 4 / ((supportDiam P) hSymm : ℝ) ≤ 4 := by
        rw [div_le_iff₀ hD_pos]; linarith
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h2 : (4 / ((supportDiam P) hSymm : ℝ)) *
          (Real.log 2 +
            ((supportDiam P) hSymm : ℝ) * (2 * Real.log 2 + Real.log ((sparsity P) hSymm))) =
          (4 / ((supportDiam P) hSymm : ℝ)) * Real.log 2 +
            8 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm) := by
        field_simp [hD_pos.ne']; ring
      have h3 : (4 / ((supportDiam P) hSymm : ℝ)) * Real.log 2 ≤ 4 * Real.log 2 :=
        mul_le_mul_of_nonneg_right h4div hlog2_nn
      linarith
    have hM_nn : 0 ≤ Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm) := by
      have : 0 ≤ Real.log ((sparsity P) hSymm) := Real.log_nonneg hΔ
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hratio : f y / f x ≤ ((sparsity P) hSymm) ^ 2 *
        (Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm)) := by
      have h1 : f y / f x ≤ ((adjointMatrix P) π x y)⁻¹ *
          (Real.exp 1 - 1 + (1 / t) * Real.log (1 / (heatKernel P) t o x)) := by
        rw [inv_mul_eq_div, le_div_iff₀' hPstar_pos]
        exact hsingle.trans hjensen
      have h2 := inv_adjointMatrix_le_sparsity_sq hSymm hP hIrr hπ hstat hadj
      exact h1.trans (mul_le_mul h2 (by linarith)
        (add_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
          (mul_nonneg (one_div_nonneg.mpr ht_pos.le) hlog_nn)) (sq_nonneg _))
    have hM_pos : 0 < Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm) := by
      have : 0 ≤ Real.log ((sparsity P) hSymm) := Real.log_nonneg hΔ
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log (f y) - Real.log (f x)
        = Real.log (f y / f x) := (Real.log_div (hf_pos y).ne' (hf_pos x).ne').symm
      _ ≤ Real.log (((sparsity P) hSymm) ^ 2 *
            (Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm))) :=
          Real.log_le_log (div_pos (hf_pos y) (hf_pos x)) hratio
      _ = 2 * Real.log ((sparsity P) hSymm) +
            Real.log (Real.exp 1 - 1 + 12 * Real.log 2 + 4 * Real.log ((sparsity P) hSymm)) := by
          rw [Real.log_mul (pow_pos hΔ_pos 2).ne' hM_pos.ne', Real.log_pow]; norm_num
      _ ≤ 2 * Real.log ((sparsity P) hSymm) + (3 + Real.log ((sparsity P) hSymm)) := by
          linarith [log_const_bound hΔ]
      _ = 3 * (1 + Real.log ((sparsity P) hSymm)) := by ring
  have hRHS_nn : 0 ≤ 3 * (1 + Real.log ((sparsity P) hSymm)) := by
    have : 0 ≤ Real.log ((sparsity P) hSymm) := Real.log_nonneg hΔ
    linarith
  rw [lipNorm_le_iff P hSymm _ hRHS_nn]
  intro x y hadj
  rw [abs_le]
  exact ⟨by linarith [hbound x y hadj], by linarith [hbound y x hadj.symm]⟩

end HeatKernelLowerAndLip

/-! ### 3. Diameter bound (`lm:diam`) -/

section DiameterBound
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Poisson/Chebyshev heat-kernel ball concentration** (`lm:diam`): for $t \ge 0$ and
$\varepsilon < 1$, the time-$t$ heat kernel from $o$ assigns strictly more than
$(1 + \varepsilon) / 2$ mass to the graph ball
$\{x \in X : \mathrm{dist}(o, x) \le t + \sqrt{2 t / (1 - \varepsilon)}\}$. -/
theorem half_one_add_lt_sum_heatKernel_supportDist_le {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P))
    (hP : IsStochasticMatrix P) (o : X) {t ε : ℝ} (ht : 0 ≤ t) (hε1 : ε < 1) :
    (1 + ε) / 2 < ∑ x ∈ Finset.univ.filter (fun x : X ↦
      ((supportDist P) hSymm o x : ℝ) ≤ t + Real.sqrt (2 * t / (1 - ε))), (heatKernel P) t o x := by
  let R : ℝ := t + Real.sqrt (2 * t / (1 - ε))
  let A : Finset X := Finset.univ.filter fun x : X ↦ ((supportDist P) hSymm o x : ℝ) ≤ R
  change (1 + ε) / 2 < ∑ x ∈ A, (heatKernel P) t o x
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hoA : o ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ o, by
      simp [R, supportDist_self]⟩
    have hsum1 : ∑ x ∈ A, (heatKernel P) 0 o x = 1 := by
      rw [heatKernel_zero]
      simp [Matrix.one_apply, hoA]
    linarith
  · have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hrad_pos : 0 < 2 * t / (1 - ε) := div_pos (by linarith) h1ε
    have hsum_compl : (∑ x ∈ A, (heatKernel P) t o x) + (∑ x ∈ Aᶜ, (heatKernel P) t o x) = 1 := by
      rw [Finset.sum_add_sum_compl, (isStochasticMatrix_heatKernel hP ht_pos.le).row_sum o]
    suffices hcompl : ∑ x ∈ Aᶜ, (heatKernel P) t o x < (1 - ε) / 2 by linarith
    let q : ℕ → ℝ := fun k ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ))
    have hq_nn : ∀ k : ℕ, 0 ≤ q k := fun k ↦
      mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht_pos.le k) (Nat.cast_nonneg _))
    have hsum_Ac : HasSum (fun k : ℕ ↦ ∑ x ∈ Aᶜ, q k * (P ^ k) o x)
        (∑ x ∈ Aᶜ, (heatKernel P) t o x) :=
      hasSum_sum fun x _ ↦ hasSum_heatKernel_poisson P t o x
    have htail_summ : Summable (fun k : ℕ ↦ if R < (k : ℝ) then q k else 0) :=
      Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hq_nn k; exact le_rfl])
        (fun k ↦ by split_ifs <;> [exact le_rfl; exact hq_nn k])
        (hasSum_poisson_weights t).summable
    have hdom : ∑ x ∈ Aᶜ, (heatKernel P) t o x ≤ ∑' k : ℕ, if R < (k : ℝ) then q k else 0 := by
      rw [← hsum_Ac.tsum_eq]
      refine hsum_Ac.summable.tsum_le_tsum (fun k ↦ ?_) htail_summ
      by_cases hk : R < (k : ℝ)
      · rw [ite_eq_left hk, ← Finset.mul_sum]
        calc q k * ∑ x ∈ Aᶜ, (P ^ k) o x
            ≤ q k * ∑ x : X, (P ^ k) o x := mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun x ↦ (hP.pow k).nonneg o x) (hq_nn k)
          _ = q k := by rw [(hP.pow k).row_sum o, mul_one]
      · rw [ite_eq_right hk]
        refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ ?_)
        have hxR : R < ((supportDist P) hSymm o x : ℝ) := by
          have := (Finset.mem_compl.mp hx)
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          exact this
        have hzero : (P ^ k) o x = 0 := by
          rcases ((hP.pow k).nonneg o x).eq_or_lt with h0 | hpos
          · exact h0.symm
          · exfalso
            have hd : ((supportDist P) hSymm o x : ℝ) ≤ (k : ℝ) :=
              Nat.cast_le.mpr (supportDist_le_of_pow_pos hSymm hP hpos)
            linarith
        rw [hzero, mul_zero]
    have hvar := hasSum_poisson_second_central_moment t
    have h0_not : ¬ R < (0 : ℝ) := by
      dsimp only [R]; linarith [Real.sqrt_nonneg (2 * t / (1 - ε))]
    let g : ℕ → ℝ := fun k ↦
      if k = 0 then Real.exp (-t) * t ^ 2
      else if R < (k : ℝ) then (2 * t / (1 - ε)) * q k else 0
    have hg_le : ∀ k : ℕ, g k ≤ q k * ((k : ℝ) - t) ^ 2 := fun k ↦ by
      dsimp only [g]
      by_cases hk0 : k = 0
      · subst hk0; simp [q]
      · rw [ite_eq_right hk0]
        by_cases hkR : R < (k : ℝ)
        · rw [ite_eq_left hkR]
          have hsq : 2 * t / (1 - ε) ≤ ((k : ℝ) - t) ^ 2 := by
            have hdiff : Real.sqrt (2 * t / (1 - ε)) < (k : ℝ) - t := by
              dsimp only [R] at hkR; linarith
            calc 2 * t / (1 - ε) = (Real.sqrt (2 * t / (1 - ε))) ^ 2 :=
                  (Real.sq_sqrt hrad_pos.le).symm
              _ ≤ ((k : ℝ) - t) ^ 2 :=
                  pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff.le 2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsq (hq_nn k)
        · rw [ite_eq_right hkR]; exact mul_nonneg (hq_nn k) (sq_nonneg _)
    have hsum_g : HasSum g
        (Real.exp (-t) * t ^ 2 + (2 * t / (1 - ε)) *
          ∑' k : ℕ, if R < (k : ℝ) then q k else 0) := by
      have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then Real.exp (-t) * t ^ 2 else 0)
          (Real.exp (-t) * t ^ 2) := hasSum_ite_eq 0 (Real.exp (-t) * t ^ 2)
      have htail_has := (htail_summ.hasSum).mul_left (2 * t / (1 - ε))
      refine (hsingle.add htail_has).congr_fun fun k ↦ ?_
      dsimp only [g]
      by_cases hk0 : k = 0
      · subst hk0; simp only [ite_true, Nat.cast_zero, ite_eq_right h0_not, mul_zero, add_zero]
      · rw [ite_eq_right hk0, ite_eq_right hk0, zero_add]
        by_cases hkR : R < (k : ℝ) <;> simp [hkR]
    have hcheb : Real.exp (-t) * t ^ 2 + (2 * t / (1 - ε)) *
        (∑' k : ℕ, if R < (k : ℝ) then q k else 0) ≤ t := by
      rw [← hsum_g.tsum_eq, ← hvar.tsum_eq]
      exact hsum_g.summable.tsum_le_tsum hg_le hvar.summable
    have hpos0 : 0 < Real.exp (-t) * t ^ 2 := mul_pos (Real.exp_pos _) (sq_pos_of_pos ht_pos)
    have hstrict : (2 * t / (1 - ε)) * (∑' k : ℕ, if R < (k : ℝ) then q k else 0) < t := by
      linarith
    have htail_lt : (∑' k : ℕ, if R < (k : ℝ) then q k else 0) < (1 - ε) / 2 := by
      rw [← mul_lt_mul_iff_right₀ hrad_pos]
      calc (2 * t / (1 - ε)) * (∑' k : ℕ, if R < (k : ℝ) then q k else 0)
          < t := hstrict
        _ = (2 * t / (1 - ε)) * ((1 - ε) / 2) := by field_simp [h1ε.ne']
    exact hdom.trans_lt htail_lt

/-- **Diameter bound** (`lm:diam`): for an irreducible stochastic matrix $P$ with symmetric support
on a nonempty finite state space, stationary distribution $\pi$, and $\varepsilon \in (0, 1)$,
$\mathrm{diam}(X) \le 2 t_{\mathrm{mix}}(\varepsilon) +
\sqrt{8 t_{\mathrm{mix}}(\varepsilon) / (1 - \varepsilon)} +
\sqrt{8 t_{\mathrm{rel}} / (1 - \varepsilon)}$. -/
theorem supportDiam_le_two_mul_ctmcMixingTime_add_sqrt [Nonempty X] {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((supportDiam P) hSymm : ℝ) ≤
      2 * (P - 1).ctmcMixingTime π ε +
        Real.sqrt (8 * (P - 1).ctmcMixingTime π ε / (1 - ε)) +
        Real.sqrt (8 * (relaxTime P) π / (1 - ε)) := by
  set t : ℝ := (P - 1).ctmcMixingTime π ε
  have ht : 0 ≤ t := ctmcMixingTime_nonneg (P - 1) π ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have htrel_pos : 0 < (relaxTime P) π := relaxTime_pos_of_isIrreducible hP hIrr hπ hstat
  have hmean_bound : ∀ o : X,
      ∑ y : X, π y * ((supportDist P) hSymm o y : ℝ) ≤
        t + Real.sqrt (2 * t / (1 - ε)) + Real.sqrt (2 * (relaxTime P) π / (1 - ε)) := by
    intro o
    let f : X → ℝ := fun x ↦ ((supportDist P) hSymm o x : ℝ)
    set m : ℝ := ∑ y : X, π y * f y
    let A : Finset X := Finset.univ.filter fun x : X ↦
      f x ≤ t + Real.sqrt (2 * t / (1 - ε))
    let B : Finset X := Finset.univ.filter fun x : X ↦
      |f x - m| ≤ Real.sqrt (2 * (relaxTime P) π / (1 - ε))
    have hPtA : (1 + ε) / 2 < ∑ x ∈ A, (heatKernel P) t o x :=
      half_one_add_lt_sum_heatKernel_supportDist_le hSymm hP o ht hε1
    have htv_le : tvDistVec ((heatKernel P) t o) π ≤ ε := by
      have hrow : (heatKernel P) t o = Pi.single o (1 : ℝ) ᵥ* NormedSpace.exp (t • (P - 1)) := by
        ext y; simp [heatKernel_def, vecMul, dotProduct, Pi.single_apply]
      rw [hrow]
      exact (tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π t
        (isProbDist_pi_single o)).trans
        (ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible hP hIrr hπ hstat hε0)
    have hdiff : ∑ x ∈ A, (heatKernel P) t o x - ∑ x ∈ A, π x ≤ ε := by
      have hsum_eq : ∑ x : X, (heatKernel P) t o x = ∑ x : X, π x := by
        rw [(isStochasticMatrix_heatKernel hP ht).row_sum o, hπ.sum_eq_one]
      have habs := abs_sum_sub_le_tvDistVec hsum_eq A
      rw [Finset.sum_sub_distrib] at habs
      exact (le_abs_self _).trans (habs.trans htv_le)
    have hπA : (1 - ε) / 2 < ∑ x ∈ A, π x := by linarith
    have hdir : (dirichletForm P) π f ≤ 1 := by
      rw [dirichletForm_def]
      have hlip_sq : ((lipNorm P) hSymm f) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (lipNorm_nonneg P hSymm f)
          (lipNorm_supportDist_le_one P hSymm o) 2
      calc ∑ x : X, π x * (carreDuChamp P) f f x
          ≤ ∑ x : X, π x * 1 := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left
              ((carreDuChamp_self_le_lipNorm_sq hSymm hP f x).trans hlip_sq) (hπ.nonneg x)
        _ = 1 := by simp [hπ.sum_eq_one]
    have hvar_le : expectedVar π f ≤ (relaxTime P) π :=
      (expectedVar_le_relaxTime_mul_dirichletForm hP hπ hstat
        (spectralGap_pos_of_isIrreducible hP hIrr hπ hstat) f).trans
        (by nlinarith)
    have hrad_rel : 0 < 2 * (relaxTime P) π / (1 - ε) := div_pos (by linarith) h1ε
    have hπBc : ∑ x ∈ Bᶜ, π x ≤ (1 - ε) / 2 := by
      have hcheb : (2 * (relaxTime P) π / (1 - ε)) * ∑ x ∈ Bᶜ, π x ≤ expectedVar π f := by
        rw [expectedVar_def, Finset.mul_sum]
        calc ∑ x ∈ Bᶜ, (2 * (relaxTime P) π / (1 - ε)) * π x
            ≤ ∑ x ∈ Bᶜ, π x * (f x - m) ^ 2 := Finset.sum_le_sum fun x hx ↦ by
              have hx_gt : Real.sqrt (2 * (relaxTime P) π / (1 - ε)) < |f x - m| := by
                have := Finset.mem_compl.mp hx
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
                exact this
              have hsq : 2 * (relaxTime P) π / (1 - ε) ≤ (f x - m) ^ 2 := by
                rw [← sq_abs]
                calc 2 * (relaxTime P) π / (1 - ε)
                    = (Real.sqrt (2 * (relaxTime P) π / (1 - ε))) ^ 2 :=
                      (Real.sq_sqrt hrad_rel.le).symm
                  _ ≤ |f x - m| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx_gt.le 2
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hsq (hπ.nonneg x)
          _ ≤ ∑ x : X, π x * (f x - m) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hπ.nonneg x) (sq_nonneg _)
      rw [← mul_le_mul_iff_right₀ hrad_rel]
      calc (2 * (relaxTime P) π / (1 - ε)) * ∑ x ∈ Bᶜ, π x
          ≤ (relaxTime P) π := hcheb.trans hvar_le
        _ = (2 * (relaxTime P) π / (1 - ε)) * ((1 - ε) / 2) := by field_simp [h1ε.ne']
    have hπB : (1 + ε) / 2 ≤ ∑ x ∈ B, π x := by
      have hsum_B : ∑ x ∈ B, π x + ∑ x ∈ Bᶜ, π x = 1 := by
        rw [Finset.sum_add_sum_compl, hπ.sum_eq_one]
      linarith
    have hinter_ne : (A ∩ B).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hE
      have hsum_le : ∑ x ∈ A, π x + ∑ x ∈ B, π x ≤ 1 := by
        rw [← Finset.sum_union hdisj, ← hπ.sum_eq_one]
        exact Finset.sum_le_univ_sum_of_nonneg hπ.nonneg
      linarith
    obtain ⟨x, hx⟩ := hinter_ne
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    have hfx_le : f x ≤ t + Real.sqrt (2 * t / (1 - ε)) := (Finset.mem_filter.mp hxA).2
    have hfx_m : |f x - m| ≤ Real.sqrt (2 * (relaxTime P) π / (1 - ε))
        := (Finset.mem_filter.mp hxB).2
    linarith [(abs_le.mp hfx_m).1]
  obtain ⟨o, o', hoo'⟩ := exists_supportDist_eq_supportDiam P hSymm
  have htri : ((supportDist P) hSymm o o' : ℝ) ≤
      (∑ y : X, π y * ((supportDist P) hSymm o y : ℝ)) +
        (∑ y : X, π y * ((supportDist P) hSymm o' y : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    calc ((supportDist P) hSymm o o' : ℝ)
        = (∑ y : X, π y) * ((supportDist P) hSymm o o' : ℝ) := by rw [hπ.sum_eq_one, one_mul]
      _ = ∑ y : X, π y * ((supportDist P) hSymm o o' : ℝ) := Finset.sum_mul ..
      _ ≤ ∑ y : X, (π y * ((supportDist P) hSymm o y : ℝ) +
            π y * ((supportDist P) hSymm o' y : ℝ)) := Finset.sum_le_sum fun y _ ↦ by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hπ.nonneg y)
          have hnat := supportDist_triangle_of_isIrreducible hSymm hIrr o y o'
          rw [supportDist_comm P hSymm y o'] at hnat
          exact_mod_cast hnat
  have hsqrt_scale : ∀ c : ℝ, 2 * Real.sqrt (2 * c / (1 - ε)) = Real.sqrt (8 * c / (1 - ε)) :=
    fun c ↦ by
      rw [show 8 * c / (1 - ε) = 2 ^ 2 * (2 * c / (1 - ε)) by ring,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  have hsqrt_t := hsqrt_scale t
  have hsqrt_rel := hsqrt_scale ((relaxTime P) π)
  rw [← hoo']
  linarith [hmean_bound o, hmean_bound o']

end DiameterBound


end Papers.arxiv_2102_05597
