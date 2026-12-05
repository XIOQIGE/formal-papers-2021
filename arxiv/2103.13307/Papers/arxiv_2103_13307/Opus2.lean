module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_13307.TreeSeries

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Kolberg's Opus 2 Quatuor at $y = 0$ and the Complex Tree Inverse $f_1^\vee$

This module formalizes under standard Lean axioms the Opus 2 exponential power series ($y = 0$),
its analyticity on $B(0, e^{-1})$, the differential relation `(1k)`, boundary convergence at
$x = e^{-1}$ for $k > 0$, and the complex and real Lambert-$W$ tree inverse laws for $f_1^\vee$
from Labib Haddad, *"Des critères de transcendance inspirés par un texte de Kolberg daté de 1962"*
(`arXiv:2103.13307v1`, `Pour y = 0`, lines 547–566, and `Remarque 2`, lines 680–684).

## Main declarations

* `kolbergOpus2Complex`, `kolbergOpus2`, `kolbergOpus2F`: Opus 2 series
  $K_k^\vee(x) = \sum_{n=1}^\infty n^{n-k} x^n / n!$ over $\mathbb{C}$ and $\mathbb{R}$ and
  associated functions $F_k^\vee(t) = K_k^\vee(t e^{-t})$.
* `opus2CoeffC`, `opus2CoeffR`, `summable_opus2CoeffC`, `summable_abs_opus2CoeffR`,
  `kolbergOpus2Complex_eq_tsum_nat`, `kolbergOpus2_eq_tsum_nat`: indexed Taylor-coefficient API.
* `summable_norm_kolbergOpus2Term_complex`, `summable_kolbergOpus2Term_complex`,
  `summable_kolbergOpus2Term`, `summable_kolbergOpus2_exp_neg_one`: absolute summability on
  $|x| < e^{-1}$ and boundary summability at $x = e^{-1}$ for $k > 0$.
* `analyticOnNhd_kolbergOpus2Complex`, `mul_deriv_kolbergOpus2Complex_succ`,
  `mul_deriv_kolbergOpus2_succ`: analyticity on $B(0, e^{-1})$ and `(1k)`.
* `kolbergOpus2Complex_one_comp`, `norm_kolbergOpus2Complex_one_lt_one`,
  `kolbergOpus2Complex_one_mul_exp_neg`, `kolbergOpus2Complex_one_ne_zero`,
  `abs_kolbergOpus2_one_lt_one`, `kolbergOpus2_one_mul_exp_neg`, `kolbergOpus2_one_comp`,
  `kolbergOpus2_one_ne_zero`: complex and real tree inverse laws for $f_1^\vee$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `Pour y = 0` (lines 547–566): `kolbergOpus2Complex`, `kolbergOpus2`, `kolbergOpus2F`,
    `analyticOnNhd_kolbergOpus2Complex`, `mul_deriv_kolbergOpus2Complex_succ`,
    `mul_deriv_kolbergOpus2_succ`, `kolbergOpus2Complex_one_comp`,
    `norm_kolbergOpus2Complex_one_lt_one`, `kolbergOpus2Complex_one_mul_exp_neg`,
    `kolbergOpus2_one_comp`, `kolbergOpus2_one_mul_exp_neg`.
  - `Remarque 2` (lines 680–684, convergence): `summable_kolbergOpus2_exp_neg_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology

section Opus2

/-- Complex Opus 2 series $K_k^\vee(x) = H_k^\vee(x) = \sum_{n=1}^\infty n^{n-k} x^n / n!$
for $k \in \mathbb{Z}$ and $x \in \mathbb{C}$. -/
noncomputable def kolbergOpus2Complex (k : ℤ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) / ((n + 1).factorial : ℂ)

/-- Explicit series definition of `kolbergOpus2Complex`. -/
theorem kolbergOpus2Complex_def (k : ℤ) (x : ℂ) :
    kolbergOpus2Complex k x =
      ∑' n : ℕ, ((n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) /
        ((n + 1).factorial : ℂ) := by
  rfl

/-- Real Opus 2 series $K_k^\vee(x) = H_k^\vee(x) = \sum_{n=1}^\infty n^{n-k} x^n / n!$
for $k \in \mathbb{Z}$ and $x \in \mathbb{R}$. -/
noncomputable def kolbergOpus2 (k : ℤ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) / ((n + 1).factorial : ℝ)

/-- Explicit series definition of `kolbergOpus2`. -/
theorem kolbergOpus2_def (k : ℤ) (x : ℝ) :
    kolbergOpus2 k x =
      ∑' n : ℕ, ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) /
        ((n + 1).factorial : ℝ) := by
  rfl

/-- Associated Opus 2 function $F_k^\vee(t) = G_k^\vee(t) = K_k^\vee(t e^{-t})$ on $\mathbb{R}$. -/
noncomputable def kolbergOpus2F (k : ℤ) (t : ℝ) : ℝ :=
  kolbergOpus2 k (t * Real.exp (-t))

/-- Explicit definition of `kolbergOpus2F`. -/
theorem kolbergOpus2F_def (k : ℤ) (t : ℝ) :
    kolbergOpus2F k t = kolbergOpus2 k (t * Real.exp (-t)) := by
  rfl

/-- Absolute summability of the Opus 2 series at radius $0 \le r < e^{-1}$. -/
theorem summable_norm_kolbergOpus2Term_complex (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - k))‖ * r ^ (n + 1) /
      ((n + 1).factorial : ℝ)) := by
  refine (summable_zpow_mul_pow_div_factorial k hr0 hr).congr fun n ↦ ?_
  have hn : ‖(n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - k)‖ =
      (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k) := by
    rw [norm_zpow, show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    push_cast
    rfl
  rw [hn]

/-- Summability of the complex Opus 2 series for $\|x\| < e^{-1}$. -/
theorem summable_kolbergOpus2Term_complex (k : ℤ) {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) /
      ((n + 1).factorial : ℂ)) := by
  refine Summable.of_norm ?_
  refine (summable_norm_kolbergOpus2Term_complex k (norm_nonneg x) hx).congr fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]

/-- Summability of the real Opus 2 series for $|x| < e^{-1}$. -/
theorem summable_kolbergOpus2Term (k : ℤ) {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) /
      ((n + 1).factorial : ℝ)) := by
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  rw [← Complex.summable_ofReal]
  refine (summable_kolbergOpus2Term_complex k hxC).congr fun n ↦ ?_
  push_cast
  rfl

/-- Restriction of `kolbergOpus2Complex` to $\mathbb{R}$ agrees with `kolbergOpus2`. -/
theorem kolbergOpus2Complex_ofReal (k : ℤ) (x : ℝ) :
    kolbergOpus2Complex k (x : ℂ) = (kolbergOpus2 k x : ℂ) := by
  rw [kolbergOpus2Complex_def, kolbergOpus2_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- Vanishing of `kolbergOpus2Complex` at $x = 0$. -/
@[simp]
theorem kolbergOpus2Complex_zero (k : ℤ) : kolbergOpus2Complex k 0 = 0 := by
  simp [kolbergOpus2Complex_def]

/-- Vanishing of `kolbergOpus2` at $x = 0$. -/
@[simp]
theorem kolbergOpus2_zero (k : ℤ) : kolbergOpus2 k 0 = 0 := by
  simp [kolbergOpus2_def]

/-- Complex Taylor coefficient $u_{k,n} = n^{n-k}$ ($u_{k,0} = 0$) of the Opus 2 series. -/
noncomputable def opus2CoeffC (k : ℤ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k)

/-- Unapplied definitional unfolding of `opus2CoeffC`. -/
theorem opus2CoeffC_def :
    opus2CoeffC = fun (k : ℤ) (n : ℕ) ↦ if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k) := by
  rfl

/-- Applied evaluation lemma for `opus2CoeffC`. -/
@[simp]
theorem opus2CoeffC_apply (k : ℤ) (n : ℕ) :
    opus2CoeffC k n = if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k) := by
  rfl

/-- Real Taylor coefficient $u_{k,n} = n^{n-k}$ ($u_{k,0} = 0$) of the Opus 2 series. -/
noncomputable def opus2CoeffR (k : ℤ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ ((n : ℤ) - k)

/-- Unapplied definitional unfolding of `opus2CoeffR`. -/
theorem opus2CoeffR_def :
    opus2CoeffR = fun (k : ℤ) (n : ℕ) ↦ if n = 0 then 0 else (n : ℝ) ^ ((n : ℤ) - k) := by
  rfl

/-- Applied evaluation lemma for `opus2CoeffR`. -/
@[simp]
theorem opus2CoeffR_apply (k : ℤ) (n : ℕ) :
    opus2CoeffR k n = if n = 0 then 0 else (n : ℝ) ^ ((n : ℤ) - k) := by
  rfl

/-- Coercion compatibility between `opus2CoeffR` and `opus2CoeffC`. -/
theorem opus2CoeffR_ofReal (k : ℤ) (n : ℕ) : (opus2CoeffR k n : ℂ) = opus2CoeffC k n := by
  cases n <;> simp

/-- Majorant summability of `opus2CoeffC` for $0 \le r < e^{-1}$. -/
theorem summable_opus2CoeffC (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ‖opus2CoeffC k n‖ * r ^ n / (n.factorial : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  refine (summable_norm_kolbergOpus2Term_complex k hr0 hr).congr fun n ↦ ?_
  simp

/-- Majorant summability of `opus2CoeffR` for $0 \le r < e^{-1}$. -/
theorem summable_abs_opus2CoeffR (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ |opus2CoeffR k n| * r ^ n / (n.factorial : ℝ)) := by
  refine (summable_opus2CoeffC k hr0 hr).congr fun n ↦ ?_
  rw [← opus2CoeffR_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-- Expansion of `kolbergOpus2Complex k x` as an indexed exponential series over `ℕ`. -/
theorem kolbergOpus2Complex_eq_tsum_nat (k : ℤ) {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    kolbergOpus2Complex k x =
      ∑' n : ℕ, opus2CoeffC k n * x ^ n / (n.factorial : ℂ) := by
  have hsum : Summable (fun n : ℕ ↦ opus2CoeffC k n * x ^ n / (n.factorial : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_kolbergOpus2Term_complex k hx).congr fun n ↦ ?_
    simp
  rw [hsum.tsum_eq_zero_add]
  simp only [opus2CoeffC_apply, ↓reduceIte, zero_mul, zero_div, zero_add]
  rw [kolbergOpus2Complex_def]
  refine tsum_congr fun n ↦ ?_
  simp

/-- Expansion of `kolbergOpus2 k x` as an indexed exponential series over `ℕ`. -/
theorem kolbergOpus2_eq_tsum_nat (k : ℤ) {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    kolbergOpus2 k x =
      ∑' n : ℕ, opus2CoeffR k n * x ^ n / (n.factorial : ℝ) := by
  have hsum : Summable (fun n : ℕ ↦ opus2CoeffR k n * x ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_kolbergOpus2Term k hx).congr fun n ↦ ?_
    simp
  rw [hsum.tsum_eq_zero_add]
  simp only [opus2CoeffR_apply, ↓reduceIte, zero_mul, zero_div, zero_add]
  rw [kolbergOpus2_def]
  refine tsum_congr fun n ↦ ?_
  simp

/-- Analyticity of `kolbergOpus2Complex k` on the open disk `Metric.ball 0 (Real.exp 1)⁻¹`. -/
theorem analyticOnNhd_kolbergOpus2Complex (k : ℤ) :
    AnalyticOnNhd ℂ (kolbergOpus2Complex k) (Metric.ball 0 (Real.exp 1)⁻¹) := by
  have han := analyticOnNhd_expSeries_complex (inv_pos.mpr (Real.exp_pos 1))
    (fun r hr0 hr ↦ summable_opus2CoeffC k hr0 hr)
  refine AnalyticOnNhd.congr Metric.isOpen_ball han fun x hx ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact (kolbergOpus2Complex_eq_tsum_nat k hx).symm

/-- Complex differential relation `(1k)` for Opus 2:
$x (K_{k+1}^\vee)'(x) = K_k^\vee(x)$ for $\|x\| < e^{-1}$. -/
theorem mul_deriv_kolbergOpus2Complex_succ (k : ℤ) {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    x * deriv (kolbergOpus2Complex (k + 1)) x = kolbergOpus2Complex k x := by
  have hmd := (mul_deriv_expSeries_complex
    (fun r hr0 hr ↦ summable_opus2CoeffC (k + 1) hr0 hr) hx).2
  have hev : kolbergOpus2Complex (k + 1) =ᶠ[𝓝 x]
      fun w : ℂ ↦ ∑' n : ℕ, opus2CoeffC (k + 1) n * w ^ n / (n.factorial : ℂ) := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := (Real.exp 1)⁻¹)).mem_nhds
      (by simpa [Metric.mem_ball, dist_zero_right] using hx)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact kolbergOpus2Complex_eq_tsum_nat (k + 1) hw
  rw [hev.deriv_eq, hmd, kolbergOpus2Complex_eq_tsum_nat k hx]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [opus2CoeffC_apply, Nat.succ_ne_zero, ↓reduceIte]
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hexp : ((m + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (((m + 1 : ℕ) : ℤ) - (k + 1)) =
        ((m + 1 : ℕ) : ℂ) ^ (((m + 1 : ℕ) : ℤ) - k) := by
      rw [← zpow_one_add₀ hm0]
      congr 1
      omega
    rw [hexp]

/-- Real differential relation `(1k)` for Opus 2:
$x (K_{k+1}^\vee)'(x) = K_k^\vee(x)$ for $|x| < e^{-1}$. -/
theorem mul_deriv_kolbergOpus2_succ (k : ℤ) {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    x * deriv (kolbergOpus2 (k + 1)) x = kolbergOpus2 k x := by
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hfC : DifferentiableAt ℂ (kolbergOpus2Complex (k + 1)) (x : ℂ) :=
    (analyticOnNhd_kolbergOpus2Complex (k + 1) (x : ℂ)
      (by simpa [Metric.mem_ball, dist_zero_right] using hxC)).differentiableAt
  obtain ⟨hdR, hcast⟩ := real_hasDerivAt_of_complex hfC (kolbergOpus2Complex_ofReal (k + 1))
  rw [← hdR.deriv] at hcast
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hcast, mul_deriv_kolbergOpus2Complex_succ k hxC,
    kolbergOpus2Complex_ofReal]

/-- **Complex tree-inverse composition law**: for $\|t\| < 1$ and $\|t e^{-t}\| < e^{-1}$,
$f_1^\vee(t e^{-t}) = t$. -/
theorem kolbergOpus2Complex_one_comp {t : ℂ} (ht1 : ‖t‖ < 1)
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergOpus2Complex 1 (t * Complex.exp (-t)) = t := by
  let lhs : ℂ → ℂ := fun z ↦ kolbergOpus2Complex 1 (z * Complex.exp (-z))
  have hlhs_an : AnalyticOnNhd ℂ lhs treeDomain := by
    intro z hz
    exact (analyticOnNhd_kolbergOpus2Complex 1 _
      (by simpa [Metric.mem_ball, dist_zero_right] using (mem_treeDomain_iff.mp hz).2)).comp
      (analyticAt_id.mul analyticAt_id.neg.cexp')
  have hev : lhs =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨hze, htree⟩ := norm_mul_exp_neg_lt_of_norm_lt_one_tenth hz
    have hzx : ‖z * Complex.exp (-z)‖ < (Real.exp 1)⁻¹ := (mem_treeDomain_iff.mp htree).2
    have hu_eq : opus2CoeffC 1 = fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (n : ℂ) ^ (n - 1) := by
      ext n
      cases n with
      | zero => simp
      | succ m =>
        simp only [opus2CoeffC_apply, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]
    have hfw := (Complex.hasSum_assocForwardCoeff_of_summable_mul_exp
      (summable_opus2CoeffC 1 (by positivity) hze)).2
    rw [← kolbergOpus2Complex_eq_tsum_nat 1 hzx] at hfw
    have hsingle : (fun k : ℕ ↦
        PowerSeries.assocForwardCoeff (opus2CoeffC 1) k * z ^ k / (k.factorial : ℂ)) =
        Pi.single 1 z := by
      ext k
      rw [hu_eq, PowerSeries.assocForwardCoeff_ite_pow_sub_one]
      by_cases hk : k = 1
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hsingle] at hfw
    have h1 : HasSum (Pi.single (1 : ℕ) z) z := by
      simpa using hasSum_single (f := Pi.single (1 : ℕ) z) 1 fun k hk ↦ by
        simp [Pi.single_eq_of_ne hk]
    dsimp [lhs, id]
    exact hfw.unique h1
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id isPreconnected_treeDomain
    zero_mem_treeDomain hev (mem_treeDomain_iff.mpr ⟨ht1, htx⟩)

private lemma summable_and_le_one_kolbergOpus2_one_exp_neg_one :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ n) * Real.exp (-(n + 1 : ℝ)) /
        ((n + 1).factorial : ℝ)) ∧
      (∑' n : ℕ, ((n + 1 : ℝ) ^ n) * Real.exp (-(n + 1 : ℝ)) /
        ((n + 1).factorial : ℝ)) ≤ 1 := by
  let f : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ) ^ n) * Real.exp (-(n + 1 : ℝ)) / ((n + 1).factorial : ℝ)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by dsimp [f]; positivity
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ 1 := by
    intro N
    let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range N,
      ((n + 1 : ℝ) ^ n) * (t * Real.exp (-t)) ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hS_cont : Continuous S := by fun_prop
    have hS1 : S 1 = ∑ n ∈ Finset.range N, f n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [f]
      rw [one_mul, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have hS_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, S t ≤ 1 := by
      intro t ht
      have htx : t * Real.exp (-t) < (Real.exp 1)⁻¹ :=
        Real.mul_exp_neg_lt_exp_neg_one ht.1.le ht.2
      have hcomp : kolbergOpus2 1 (t * Real.exp (-t)) = t := by
        apply Complex.ofReal_injective
        rw [← kolbergOpus2Complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp,
          Complex.ofReal_neg]
        refine kolbergOpus2Complex_one_comp ?_ ?_
        · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
        · rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos ht.1 (Real.exp_pos _))]
          exact htx
      have hsum := summable_kolbergOpus2Term 1 (x := t * Real.exp (-t))
        (by rw [abs_of_pos (mul_pos ht.1 (Real.exp_pos _))]; exact htx)
      have hle_tsum : S t ≤ kolbergOpus2 1 (t * Real.exp (-t)) := by
        rw [kolbergOpus2_def]
        refine (hsum.sum_le_tsum (Finset.range N) fun n _ ↦ ?_).trans_eq' ?_
        · have hpos : 0 ≤ t * Real.exp (-t) := mul_nonneg ht.1.le (Real.exp_pos _).le
          positivity
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, zpow_natCast]
      linarith [ht.2]
    have hlim : Tendsto S (𝓝[<] (1 : ℝ)) (𝓝 (S 1)) :=
      hS_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] (1 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
      exact le_rfl
    have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), S t ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
        self_mem_nhdsWithin] with t h0 h1
      exact hS_le t ⟨h0, h1⟩
    rw [← hS1]
    exact le_of_tendsto hlim hev
  exact ⟨summable_of_sum_range_le hf_nn hpart, Real.tsum_le_of_sum_range_le hf_nn hpart⟩

/-- **Remark 2 (convergence part)**: for every integer $k > 0$, the boundary series
$\sum_{n=1}^\infty n^{n-k} e^{-n} / n!$ converges. -/
theorem summable_kolbergOpus2_exp_neg_one {k : ℤ} (hk : 0 < k) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * Real.exp (-(n + 1 : ℝ)) /
      ((n + 1).factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    summable_and_le_one_kolbergOpus2_one_exp_neg_one.1
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow : (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k) ≤ (n + 1 : ℝ) ^ n := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hn1 (by omega)
  gcongr

/-- **Strict unit-disk bound for $f_1^\vee$**: for every $x \in \mathbb{C}$ with
$\|x\| < e^{-1}$, $\|f_1^\vee(x)\| < 1$. -/
theorem norm_kolbergOpus2Complex_one_lt_one {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    ‖kolbergOpus2Complex 1 x‖ < 1 := by
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖((n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - 1)) * x ^ (n + 1) / ((n + 1).factorial : ℂ)‖) :=
    (summable_kolbergOpus2Term_complex 1 hx).norm
  have hle_sum : ‖kolbergOpus2Complex 1 x‖ ≤
      ∑' n : ℕ, ((n + 1 : ℝ) ^ n) * ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    refine (norm_tsum_le_tsum_norm hsum_norm).trans_eq ?_
    refine tsum_congr fun n ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_zpow, Complex.norm_natCast,
      show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast,
      show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, zpow_natCast]
    push_cast
    rfl
  have hlt : (∑' n : ℕ, ((n + 1 : ℝ) ^ n) * ‖x‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) <
      ∑' n : ℕ, ((n + 1 : ℝ) ^ n) * Real.exp (-(n + 1 : ℝ)) / ((n + 1).factorial : ℝ) := by
    refine Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun n ↦ by positivity) (fun n ↦ ?_) ?_
      summable_and_le_one_kolbergOpus2_one_exp_neg_one.1
    · have hpow : ‖x‖ ^ (n + 1) ≤ Real.exp (-(n + 1 : ℝ)) := by
        calc ‖x‖ ^ (n + 1) ≤ ((Real.exp 1)⁻¹) ^ (n + 1) :=
                pow_le_pow_left₀ (norm_nonneg x) hx.le (n + 1)
          _ = (Real.exp (-1)) ^ (n + 1) := by rw [Real.exp_neg]
          _ = Real.exp (-(n + 1 : ℝ)) := by
                rw [← Real.exp_nat_mul]
                congr 1
                push_cast
                ring
      gcongr
    · simpa [Real.exp_neg] using hx
  exact hle_sum.trans_lt (hlt.trans_le summable_and_le_one_kolbergOpus2_one_exp_neg_one.2)

/-- **Complex right-inverse law for $f_1^\vee$**: for every $x \in \mathbb{C}$ with
$\|x\| < e^{-1}$, $f_1^\vee(x) e^{-f_1^\vee(x)} = x$. -/
theorem kolbergOpus2Complex_one_mul_exp_neg {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    kolbergOpus2Complex 1 x * Complex.exp (-kolbergOpus2Complex 1 x) = x := by
  let B : Set ℂ := Metric.ball 0 (Real.exp 1)⁻¹
  let f : ℂ → ℂ := fun z ↦ kolbergOpus2Complex 1 z * Complex.exp (-kolbergOpus2Complex 1 z)
  have hf_an : AnalyticOnNhd ℂ f B := fun z hz ↦
    (analyticOnNhd_kolbergOpus2Complex 1 z hz).mul
      (analyticOnNhd_kolbergOpus2Complex 1 z hz).neg.cexp'
  let seq : ℕ → ℂ := fun n ↦
    ((((n + 2 : ℕ) : ℝ)⁻¹ * Real.exp (-((n + 2 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)
  have hlim : Tendsto seq atTop (𝓝 0) := by
    have ht_inv : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
    have hreal : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ * Real.exp (-((n + 2 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (0 * Real.exp (-0))) :=
      ht_inv.mul (Real.continuous_exp.continuousAt.tendsto.comp ht_inv.neg)
    rw [zero_mul] at hreal
    have hC := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at hC
    exact hC.congr (fun n ↦ by simp [seq])
  have hne : ∀ n : ℕ, seq n ≠ 0 := by
    intro n
    simp only [seq, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
    push Not
    exact ⟨by omega, (Real.exp_pos _).ne'⟩
  have heq : ∀ n : ℕ, f (seq n) = id (seq n) := by
    intro n
    set t : ℝ := ((n + 2 : ℕ) : ℝ)⁻¹
    have ht0 : 0 < t := inv_pos.mpr (by positivity)
    have ht1 : t < 1 := by
      have h2 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 2 by omega)
      exact inv_lt_one_of_one_lt₀ h2
    have hseq : seq n = (t : ℂ) * Complex.exp (-(t : ℂ)) := by
      simp [seq, t, Complex.ofReal_exp]
    have hcomp : kolbergOpus2Complex 1 (seq n) = (t : ℂ) := by
      rw [hseq]
      refine kolbergOpus2Complex_one_comp ?_ ?_
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht1
      · rw [← hseq]
        simp only [seq, t, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos ht0 (Real.exp_pos _))]
        exact Real.mul_exp_neg_lt_exp_neg_one ht0.le ht1
    dsimp [f]
    rw [hcomp, ← hseq]
  have hfreq := frequently_eq_of_tendsto_ne hlim hne heq
  exact hf_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_id
    (convex_ball (0 : ℂ) (Real.exp 1)⁻¹).isPreconnected
    (Metric.mem_ball_self (inv_pos.mpr (Real.exp_pos 1))) hfreq
    (by simpa [B, Metric.mem_ball, dist_zero_right] using hx)

/-- Non-vanishing of $f_1^\vee(x)$ for $x \ne 0$ with $\|x\| < e^{-1}$. -/
theorem kolbergOpus2Complex_one_ne_zero {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    kolbergOpus2Complex 1 x ≠ 0 := by
  intro h0
  have := kolbergOpus2Complex_one_mul_exp_neg hx
  rw [h0, zero_mul] at this
  exact hx0 this.symm

/-- Real strict unit-interval bound $|f_1^\vee(x)| < 1$ for $|x| < e^{-1}$. -/
theorem abs_kolbergOpus2_one_lt_one {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    |kolbergOpus2 1 x| < 1 := by
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  simpa [kolbergOpus2Complex_ofReal, Complex.norm_real, Real.norm_eq_abs] using
    norm_kolbergOpus2Complex_one_lt_one hxC

/-- Real right-inverse law $f_1^\vee(x) e^{-f_1^\vee(x)} = x$ for $|x| < e^{-1}$. -/
theorem kolbergOpus2_one_mul_exp_neg {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    kolbergOpus2 1 x * Real.exp (-kolbergOpus2 1 x) = x := by
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_exp, ← kolbergOpus2Complex_ofReal] using
    kolbergOpus2Complex_one_mul_exp_neg hxC

/-- Real left-inverse law $f_1^\vee(t e^{-t}) = t$ for $|t| < 1$ and $|t e^{-t}| < e^{-1}$. -/
theorem kolbergOpus2_one_comp {t : ℝ} (ht1 : |t| < 1)
    (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    kolbergOpus2 1 (t * Real.exp (-t)) = t := by
  apply Complex.ofReal_injective
  rw [← kolbergOpus2Complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  refine kolbergOpus2Complex_one_comp
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht1) ?_
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact htx

/-- Real non-vanishing of $f_1^\vee(x)$ for $x \ne 0$ with $|x| < e^{-1}$. -/
theorem kolbergOpus2_one_ne_zero {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < (Real.exp 1)⁻¹) :
    kolbergOpus2 1 x ≠ 0 := by
  intro h0
  have := kolbergOpus2_one_mul_exp_neg hx
  rw [h0, zero_mul] at this
  exact hx0 this.symm

end Opus2

end Papers.arxiv_2103_13307
