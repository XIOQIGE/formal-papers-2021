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

public import Papers.arxiv_2103_13307.Quatuor

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Serial Quatuors, Smooth Non-Serial Witnesses, and Boundary Counterexamples

This module continues `Papers.arxiv_2103_13307.Quatuor` and formalizes the theory of *serial
quatuors* (`Une classe très particulière de quatuors`) and boundary sharpness witnesses from Labib
Haddad, *"Des critères de transcendance inspirés par un texte de Kolberg daté de 1962"*
(`arXiv:2103.13307v1`, lines 345–475):

1. **Serial quatuors and associated-series reciprocity**: `Real.IsSerialQuatuorWith` and
   `Real.IsSerialQuatuor`, right-hand Taylor-coefficient extraction
   $u_{k,n} = H_k^{(n)}(0^+)$ and $v_{k,n} = G_k^{(n)}(0^+)$, the associated-series reciprocity
   $v_k = \mathrm{assocForwardCoeff}(u_k)$ and $u_k = \mathrm{assocInverseCoeff}(v_k)$, and the
   coefficient recurrence $(n + y) u_{k+1,n} = u_{k,n}$ from `(3k)`.
2. **Smooth flat non-serial quatuor witness**: `Real.flatQuatuorH` and `Real.flatQuatuorG` at
   $y = 0$, proving $C^\infty$ smoothness on $\mathbb{R}$, vanishing of all iterated derivatives at
   $0$, positivity $H_0(x) = e^{-1/x} > 0$ on $(0, \infty)$, and non-seriality on every right
   neighborhood of $0$ (`Real.not_isSerialQuatuor_flatQuatuor`, illustrating Haddad's remark on
   lines 459–463).
3. **Boundary counterexamples at $x = 0$**: non-integrability of Kolberg's `(8k)` integrand at
   $y = -1/2$ (`Real.not_intervalIntegrable_kolbergF1_neg_half`), failure of $C^2$ regularity at
   $0$ even for $y = 0 \ge 0$ (`Real.isQuatuorOn_powThreeHalvesQuatuor`,
   `Real.not_contDiffOn_two_powThreeHalvesQuatuorH_zero`), and a first-order differentiable
   logarithmic quatuor at $y = -2$ (`Real.isQuatuorOn_logQuatuor`) whose member $H_2$ fails to be
   $C^2$ at $0$ (`Real.not_contDiffOn_two_logQuatuorH_two`).

## Main declarations

* `Real.IsSerialQuatuorWith`, `Real.IsSerialQuatuor`: serial quatuors with explicit exponential
  Taylor coefficient families and at germ level.
* `Real.IsSerialQuatuorWith.coeff_H_eq_iteratedDerivWithin`,
  `Real.IsSerialQuatuorWith.coeff_G_eq_iteratedDerivWithin`: right-hand Taylor coefficient
  formulas at $0^+$.
* `Real.IsSerialQuatuorWith.coeff_G_eq_assocForwardCoeff`,
  `Real.IsSerialQuatuorWith.coeff_H_eq_assocInverseCoeff`,
  `Real.IsSerialQuatuorWith.add_mul_coeff_H_succ`: associated-series reciprocity and `(3k)`
  coefficient recurrence.
* `Real.flatQuatuorH`, `Real.flatQuatuorG`, `Real.contDiff_flatQuatuorH`,
  `Real.iteratedDeriv_flatQuatuorH_zero`, `Real.isQuatuorOn_flatQuatuor`,
  `Real.not_isSerialQuatuor_flatQuatuor`: smooth flat non-serial quatuor witness at $y = 0$.
* `Real.not_intervalIntegrable_kolbergF1_neg_half`, `Real.logQuatuorH`, `Real.logQuatuorK`,
  `Real.logQuatuorG`, `Real.logQuatuorF`, `Real.isQuatuorOn_logQuatuor`,
  `Real.not_contDiffOn_two_logQuatuorH_two`, `Real.powThreeHalvesQuatuorH`,
  `Real.powThreeHalvesQuatuorK`, `Real.powThreeHalvesQuatuorG`, `Real.powThreeHalvesQuatuorF`,
  `Real.isQuatuorOn_powThreeHalvesQuatuor`,
  `Real.not_contDiffOn_two_powThreeHalvesQuatuorH_zero`: boundary counterexamples at $x = 0$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `Une classe très particulière de quatuors` (lines 443–472):
    `Real.IsSerialQuatuorWith`, `Real.IsSerialQuatuor`,
    `Real.IsSerialQuatuorWith.coeff_H_eq_iteratedDerivWithin`,
    `Real.IsSerialQuatuorWith.coeff_G_eq_iteratedDerivWithin`,
    `Real.IsSerialQuatuorWith.coeff_G_eq_assocForwardCoeff`,
    `Real.IsSerialQuatuorWith.coeff_H_eq_assocInverseCoeff`,
    `Real.IsSerialQuatuorWith.add_mul_coeff_H_succ`, `Real.flatQuatuorH`,
    `Real.isQuatuorOn_flatQuatuor`, `Real.not_isSerialQuatuor_flatQuatuor`.

## Formalization notes

* **Improper integral formulas `(2k)`, `(4k)`, `(6k)`, `(8k)` at $x = 0$ when $y < 0$**
  (`main.tex`, lines 345, 353, 362, 372, 392): for $y < 0$ with
  $H_k(0) \ne 0$, the integrand $z^{y-1} H_k(z, y)$ has a non-integrable singularity at $z = 0$, as
  recorded for Kolberg's $F_1$ at $y = -1/2$ in `Real.not_intervalIntegrable_kolbergF1_neg_half`.
* **Higher differentiability at the boundary $x = 0$ for general $y \in \mathbb{R}$**
  (`main.tex`, line 389): first-order differentiability of every
  $H_k$ on $[0, \varepsilon)$ does not imply $C^\infty$ regularity at $0$ even when $y \ge 0$; at
  $y = 0$, `Real.powThreeHalvesQuatuorH k x = (3/2)^{-k} x^{3/2}` satisfies `IsQuatuorOn` on
  $[0, e^{-1})$ (`Real.isQuatuorOn_powThreeHalvesQuatuor`) yet is not $C^2$ at $0$
  (`Real.not_contDiffOn_two_powThreeHalvesQuatuorH_zero`). (Non-differentiability of $K_1$ at
  $y = 1/2$ is proved in `KolbergQuatuor`.)
* **Failure of $K_0$-uniqueness when $y < 0$**
  (`main.tex`, lines 391–395): at $y = -2$, the family
  `Real.logQuatuorH` ($H_k(x) = 0$ for $k \le 0$ and $H_k(x) = x^2 (\log x)^{k-1} / (k - 1)!$ for
  $k \ge 1$, $x > 0$) is first-order differentiable on $[0, e^{-1})$
  (`Real.isQuatuorOn_logQuatuor`), satisfies $K_0 = 0$ and $K_1 = 1$ on $(0, e^{-1})$, and fails to
  be $C^2$ on $[0, e^{-1})$ at $k = 2$ (`Real.not_contDiffOn_two_logQuatuorH_two`).
-/

public section

namespace Papers.arxiv_2103_13307

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Real

/-! ### 1. Serial quatuors and non-serial smooth witness -/

section SerialQuatuors

private lemma mul_exp_neg_mem_Ico {ε η t : ℝ}
    (hmap : ∀ {z : ℝ}, z ∈ Set.Ico 0 η → z * Real.exp (-z) < ε) (ht : t ∈ Set.Ico 0 η) :
    t * Real.exp (-t) ∈ Set.Ico 0 ε :=
  ⟨mul_nonneg ht.1 (Real.exp_pos (-t)).le, hmap ht⟩

private lemma iteratedDerivWithin_Ico_eq_iteratedDeriv_on_Ioo {ε : ℝ} {f : ℝ → ℝ} (n : ℕ) :
    Set.EqOn (iteratedDerivWithin n f (Set.Ico 0 ε)) (iteratedDeriv n f) (Set.Ioo 0 ε) := by
  induction n with
  | zero => intro _ _; simp
  | succ m ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hx_nhds : Set.Ico 0 ε ∈ 𝓝 x :=
      Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Ico_self
    rw [derivWithin_of_mem_nhds hx_nhds]
    have hev : iteratedDerivWithin m f (Set.Ico 0 ε) =ᶠ[𝓝 x] iteratedDeriv m f :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ ih hz)
    exact hev.deriv_eq

/-- A *serial quatuor* with exponential Taylor coefficient families $u, v : \mathbb{Z} \to
\mathbb{N} \to \mathbb{R}$ on $[0, \varepsilon)$ and $[0, \eta)$ is a quatuor satisfying
$H_k(x) = \sum_{n=0}^{\infty} u_{k,n} x^n / n!$ on $[0, \varepsilon)$ and
$G_k(t) = \sum_{n=0}^{\infty} v_{k,n} t^n / n!$ on $[0, \eta)$. -/
def IsSerialQuatuorWith (y ε η : ℝ) (F G H K : ℤ → ℝ → ℝ) (u v : ℤ → ℕ → ℝ) : Prop :=
  IsQuatuorOn y ε η F G H K ∧
    (∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε,
      HasSum (fun n : ℕ ↦ u k n * x ^ n / (n.factorial : ℝ)) (H k x)) ∧
    (∀ k : ℤ, ∀ t ∈ Set.Ico 0 η,
      HasSum (fun n : ℕ ↦ v k n * t ^ n / (n.factorial : ℝ)) (G k t))

/-- Explicit unfolding of `Real.IsSerialQuatuorWith`. -/
theorem IsSerialQuatuorWith_def (y ε η : ℝ) (F G H K : ℤ → ℝ → ℝ) (u v : ℤ → ℕ → ℝ) :
    IsSerialQuatuorWith y ε η F G H K u v ↔
      IsQuatuorOn y ε η F G H K ∧
        (∀ k : ℤ, ∀ x ∈ Set.Ico 0 ε,
          HasSum (fun n : ℕ ↦ u k n * x ^ n / (n.factorial : ℝ)) (H k x)) ∧
        (∀ k : ℤ, ∀ t ∈ Set.Ico 0 η,
          HasSum (fun n : ℕ ↦ v k n * t ^ n / (n.factorial : ℝ)) (G k t)) :=
  Iff.rfl

/-- Existential predicate asserting that $(F, G, H, K)$ is a serial quatuor of parameter $y$ on
some right neighborhoods $[0, \varepsilon)$ and $[0, \eta)$. -/
def IsSerialQuatuor (y : ℝ) (F G H K : ℤ → ℝ → ℝ) : Prop :=
  ∃ (ε η : ℝ) (u v : ℤ → ℕ → ℝ), IsSerialQuatuorWith y ε η F G H K u v

/-- Explicit unfolding of `Real.IsSerialQuatuor`. -/
theorem IsSerialQuatuor_def (y : ℝ) (F G H K : ℤ → ℝ → ℝ) :
    IsSerialQuatuor y F G H K ↔
      ∃ (ε η : ℝ) (u v : ℤ → ℕ → ℝ), IsSerialQuatuorWith y ε η F G H K u v :=
  Iff.rfl

/-- Existential characterization of `Real.IsSerialQuatuor`. -/
@[simp, grind =]
theorem isSerialQuatuor_iff {y : ℝ} {F G H K : ℤ → ℝ → ℝ} :
    IsSerialQuatuor y F G H K ↔
      ∃ (ε η : ℝ) (u v : ℤ → ℕ → ℝ), IsSerialQuatuorWith y ε η F G H K u v :=
  Iff.rfl

private lemma iteratedDerivWithin_Ico_eq_iteratedDeriv_of_analyticOnNhd
    {r : ℝ} {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Metric.ball 0 r)) (n : ℕ) :
    Set.EqOn (iteratedDerivWithin n g (Set.Ico 0 r)) (iteratedDeriv n g) (Set.Ico 0 r) := by
  induction n with
  | zero => intro _ _; simp
  | succ m ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_congr ih (ih hx)]
    have hx_ball : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    have hdiff : DifferentiableAt ℝ (iteratedDeriv m g) x := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hg x hx_ball).iterated_deriv m).differentiableAt
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 r x hx)

private lemma analyticExtension_of_hasSum_Ico {R : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Set.Ico 0 R, HasSum (fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ)) (f x)) :
    Summable (fun n : ℕ ↦ |a n| * (R / 4) ^ n / (n.factorial : ℝ)) ∧
      ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Metric.ball 0 (R / 4)) ∧
        Set.EqOn f g (Set.Ico 0 (R / 4)) ∧
        ∀ n : ℕ, a n = iteratedDeriv n g 0 ∧
          iteratedDerivWithin n f (Set.Ico 0 R) 0 = a n := by
  have hr₀_pos : 0 < R / 2 := by linarith
  have hr₁_pos : 0 < R / 4 := by linarith
  have hsum_r0 : Summable (fun n : ℕ ↦ a n * (R / 2) ^ n / (n.factorial : ℝ)) :=
    (hf (R / 2) ⟨hr₀_pos.le, by linarith⟩).summable
  have ht0 := hsum_r0.tendsto_atTop_zero
  have hev1 : ∀ᶠ n : ℕ in atTop, ‖a n * (R / 2) ^ n / (n.factorial : ℝ)‖ ≤ 1 := by
    have hball : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 one_pos
    filter_upwards [ht0 hball] with n hn
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  have hsum_abs : ∀ r : ℝ, 0 ≤ r → r ≤ R / 4 →
      Summable (fun n : ℕ ↦ |a n| * r ^ n / (n.factorial : ℝ)) := by
    intro r hr0 hr_le
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hev1] with n hn
    have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _)
      (pow_nonneg hr0 n)) hfac_pos.le)]
    have hnorm_r0 : ‖a n * (R / 2) ^ n / (n.factorial : ℝ)‖ =
        |a n| * (R / 2) ^ n / (n.factorial : ℝ) := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hr₀_pos, abs_of_pos hfac_pos]
    rw [hnorm_r0] at hn
    have hratio : r ≤ (1 / 2 : ℝ) * (R / 2) := by linarith
    have hpow_le : r ^ n ≤ ((1 / 2 : ℝ) * (R / 2)) ^ n := pow_le_pow_left₀ hr0 hratio n
    calc
      |a n| * r ^ n / (n.factorial : ℝ)
          ≤ |a n| * ((1 / 2 : ℝ) * (R / 2)) ^ n / (n.factorial : ℝ) := by
            gcongr
      _ = (|a n| * (R / 2) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by
            rw [mul_pow]
            ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hn (pow_nonneg (by norm_num) n)
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  refine ⟨hsum_abs (R / 4) hr₁_pos.le le_rfl, ?_⟩
  let c : ℕ → ℝ := fun n ↦ a n / (n.factorial : ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r₁_nn : NNReal := ⟨R / 4, hr₁_pos.le⟩
  have hrad : (r₁_nn : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ_lt : (ρ : ℝ) < R / 4 := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hρ)
    refine p.le_radius_of_summable ?_
    refine (hsum_abs (ρ : ℝ) ρ.coe_nonneg hρ_lt.le).congr fun n ↦ ?_
    have hfac_nonneg : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
    simp only [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div, Real.norm_eq_abs,
      abs_of_nonneg hfac_nonneg]
    ring
  have hr₁_enn : (0 : ENNReal) < (r₁_nn : ENNReal) := ENNReal.coe_pos.mpr hr₁_pos
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 (r₁_nn : ENNReal) :=
    (p.hasFPowerSeriesOnBall (hr₁_enn.trans_le hrad)).mono hr₁_enn hrad
  have hsub_ball : Metric.ball (0 : ℝ) (R / 4) ⊆ Metric.eball (0 : ℝ) p.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    have hznn : ‖z‖₊ < r₁_nn := by exact_mod_cast hz
    exact (ENNReal.coe_lt_coe.mpr hznn).trans_le hrad
  have hg_an : AnalyticOnNhd ℝ p.sum (Metric.ball 0 (R / 4)) := p.analyticOnNhd.mono hsub_ball
  have heq_fg : Set.EqOn f p.sum (Set.Ico 0 (R / 4)) := by
    intro x hx
    have hsum_x := (hf x ⟨hx.1, hx.2.trans (by linarith)⟩).tsum_eq
    change f x = FormalMultilinearSeries.ofScalarsSum c x
    rw [FormalMultilinearSeries.ofScalars_sum_eq, ← hsum_x]
    refine tsum_congr fun n ↦ ?_
    simp only [c, smul_eq_mul]
    ring
  refine ⟨p.sum, hg_an, heq_fg, fun n ↦ ?_⟩
  have hp_at : HasFPowerSeriesAt p.sum p 0 := hp_ball.hasFPowerSeriesAt
  have hp_tay : HasFPowerSeriesAt p.sum
      (FormalMultilinearSeries.ofScalars ℝ
        (fun m ↦ iteratedDeriv m p.sum 0 / (m.factorial : ℝ))) 0 :=
    (hg_an 0 (Metric.mem_ball_self hr₁_pos)).hasFPowerSeriesAt
  have hp_eq := hp_at.eq_formalMultilinearSeries hp_tay
  have han_eq : a n = iteratedDeriv n p.sum 0 := by
    have hn1 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff n) hp_eq
    simp only [p, c, FormalMultilinearSeries.coeff_ofScalars] at hn1
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact (div_left_inj₀ hfac_ne).mp hn1
  refine ⟨han_eq, ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (R / 4) := ⟨le_rfl, hr₁_pos⟩
  have hiter_restrict :
      iteratedDerivWithin n f (Set.Ico 0 R) 0 =
        iteratedDerivWithin n f (Set.Ico 0 (R / 4)) 0 := by
    have hset : ∀ x ∈ Set.Ico 0 (R / 4), Set.Ico 0 R =ᶠ[𝓝 x] Set.Ico 0 (R / 4) := by
      intro x hx
      filter_upwards [Iio_mem_nhds hx.2] with z hz
      exact ⟨fun hz' ↦ ⟨hz'.1, hz⟩, fun hz' ↦ ⟨hz'.1, hz'.2.trans (by linarith)⟩⟩
    have hrec : ∀ m : ℕ, Set.EqOn (iteratedDerivWithin m f (Set.Ico 0 R))
        (iteratedDerivWithin m f (Set.Ico 0 (R / 4))) (Set.Ico 0 (R / 4)) := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ k ih =>
        intro x hx
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr_set (hset x hx)]
        exact derivWithin_congr ih (ih hx)
    exact hrec n h0_mem
  rw [hiter_restrict, iteratedDerivWithin_congr heq_fg h0_mem,
    iteratedDerivWithin_Ico_eq_iteratedDeriv_of_analyticOnNhd hg_an n h0_mem, ← han_eq]

namespace IsSerialQuatuorWith

variable {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ} {u v : ℤ → ℕ → ℝ}

/-- Underlying `Real.IsQuatuorOn` structure of a serial quatuor. -/
theorem isQuatuorOn (h : IsSerialQuatuorWith y ε η F G H K u v) :
    IsQuatuorOn y ε η F G H K :=
  h.1

/-- Forgetful implication from `Real.IsSerialQuatuorWith` to `Real.IsSerialQuatuor`. -/
theorem isSerialQuatuor (h : IsSerialQuatuorWith y ε η F G H K u v) :
    IsSerialQuatuor y F G H K :=
  ⟨ε, η, u, v, h⟩

/-- Taylor-coefficient identification $u_{k,n} = H_k^{(n)}(0^+)$ on $[0, \varepsilon)$. -/
theorem coeff_H_eq_iteratedDerivWithin (h : IsSerialQuatuorWith y ε η F G H K u v)
    (k : ℤ) (n : ℕ) :
    u k n = iteratedDerivWithin n (H k) (Set.Ico 0 ε) 0 := by
  obtain ⟨_, _, _, _, hcoef⟩ := analyticExtension_of_hasSum_Ico h.1.eps_pos (h.2.1 k)
  exact (hcoef n).2.symm

/-- Taylor-coefficient identification $v_{k,n} = G_k^{(n)}(0^+)$ on $[0, \eta)$. -/
theorem coeff_G_eq_iteratedDerivWithin (h : IsSerialQuatuorWith y ε η F G H K u v)
    (k : ℤ) (n : ℕ) :
    v k n = iteratedDerivWithin n (G k) (Set.Ico 0 η) 0 := by
  obtain ⟨_, _, _, _, hcoef⟩ := analyticExtension_of_hasSum_Ico h.1.eta_pos (h.2.2 k)
  exact (hcoef n).2.symm

/-- **Associated-series forward relation** (boxed equation in `Une classe très particulière de
quatuors`): for every $k \in \mathbb{Z}$, $v_k = \mathrm{assocForwardCoeff}(u_k)$. -/
theorem coeff_G_eq_assocForwardCoeff (h : IsSerialQuatuorWith y ε η F G H K u v) (k : ℤ) :
    v k = PowerSeries.assocForwardCoeff (u k) := by
  obtain ⟨hsum_u, _⟩ := analyticExtension_of_hasSum_Ico h.1.eps_pos (h.2.1 k)
  have hr₁_pos : 0 < ε / 4 := by linarith [h.1.eps_pos]
  have hcont : ContinuousAt (fun t : ℝ ↦ |t| * Real.exp |t|) 0 := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, |t| * Real.exp |t| < ε / 4 := by
    have h0 : |(0 : ℝ)| * Real.exp |(0 : ℝ)| < ε / 4 := by simpa using hr₁_pos
    exact hcont.eventually (gt_mem_nhds h0)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min δ₀ η
  have hδ_pos : 0 < δ := lt_min hδ₀_pos h.1.eta_pos
  have hhas_v : ∀ t ∈ Set.Ico 0 δ,
      HasSum (fun n : ℕ ↦ v k n * t ^ n / (n.factorial : ℝ)) (G k t) :=
    fun t ht ↦ h.2.2 k t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hhas_fw : ∀ t ∈ Set.Ico 0 δ,
      HasSum (fun n : ℕ ↦ PowerSeries.assocForwardCoeff (u k) n * t ^ n / (n.factorial : ℝ))
        (G k t) := by
    intro t ht
    have ht_lt_δ₀ : |t| < δ₀ := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    have hbound : |t| * Real.exp |t| < ε / 4 :=
      hδ₀ (by simpa [Real.dist_eq] using ht_lt_δ₀)
    have hsum_t : Summable (fun n : ℕ ↦
        |u k n| * (|t| * Real.exp |t|) ^ n / (n.factorial : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_u
      have hfac_nonneg : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) (Real.exp_pos |t|).le) hbound.le n)
          (abs_nonneg _))
        hfac_nonneg
    obtain ⟨_, hfw⟩ := Real.hasSum_assocForwardCoeff_of_summable_mul_exp hsum_t
    have ht_eta : t ∈ Set.Ico 0 η := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have hH_tsum : (∑' m : ℕ, u k m * (t * Real.exp (-t)) ^ m / (m.factorial : ℝ)) = G k t := by
      rw [(h.2.1 k (t * Real.exp (-t))
        (mul_exp_neg_mem_Ico h.1.mul_exp_neg_lt ht_eta)).tsum_eq,
        ← h.1.G_eq_H_comp k ht_eta]
    rwa [hH_tsum] at hfw
  obtain ⟨_, _, _, _, hv_id⟩ := analyticExtension_of_hasSum_Ico hδ_pos hhas_v
  obtain ⟨_, _, _, _, hfw_id⟩ := analyticExtension_of_hasSum_Ico hδ_pos hhas_fw
  ext n
  rw [← (hv_id n).2, (hfw_id n).2]

/-- **Associated-series inverse relation** (boxed equation in `Une classe très particulière de
quatuors`): for every $k \in \mathbb{Z}$, $u_k = \mathrm{assocInverseCoeff}(v_k)$. -/
theorem coeff_H_eq_assocInverseCoeff (h : IsSerialQuatuorWith y ε η F G H K u v) (k : ℤ) :
    u k = PowerSeries.assocInverseCoeff (v k) := by
  rw [h.coeff_G_eq_assocForwardCoeff k, PowerSeries.assocInverseCoeff_assocForwardCoeff]

/-- **Coefficient recurrence from `(3k)`**: for every $k \in \mathbb{Z}$ and $n \in \mathbb{N}$,
$(n + y) u_{k+1,n} = u_{k,n}$. -/
theorem add_mul_coeff_H_succ (h : IsSerialQuatuorWith y ε η F G H K u v) (k : ℤ) (n : ℕ) :
    ((n : ℝ) + y) * u (k + 1) n = u k n := by
  obtain ⟨_, g, hg_an, heq_g, hg_coef⟩ :=
    analyticExtension_of_hasSum_Ico h.1.eps_pos (h.2.1 (k + 1))
  have hr₁_pos : 0 < ε / 4 := by linarith [h.1.eps_pos]
  let L : ℝ → ℝ := fun x ↦ x * deriv g x + y * g x
  have hL_an : AnalyticOnNhd ℝ L (Metric.ball 0 (ε / 4)) := by
    intro x hx
    exact (analyticAt_id.mul (hg_an x hx).deriv).add (analyticAt_const.mul (hg_an x hx))
  have heq_Hk_L : Set.EqOn (H k) L (Set.Ico 0 (ε / 4)) := by
    intro x hx
    have hx_eps : x ∈ Set.Ico 0 ε := ⟨hx.1, hx.2.trans (by linarith)⟩
    rw [← h.1.mul_derivWithin_H_add k hx_eps]
    have hset : Set.Ico 0 ε =ᶠ[𝓝 x] Set.Ico 0 (ε / 4) := by
      filter_upwards [Iio_mem_nhds hx.2] with z hz
      exact ⟨fun hz' ↦ ⟨hz'.1, hz⟩, fun hz' ↦ ⟨hz'.1, hz'.2.trans (by linarith)⟩⟩
    have hx_ball : x ∈ Metric.ball (0 : ℝ) (ε / 4) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    have hdg : derivWithin g (Set.Ico 0 (ε / 4)) x = deriv g x :=
      (hg_an x hx_ball).differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico 0 (ε / 4) x hx)
    rw [derivWithin_congr_set hset, derivWithin_congr heq_g (heq_g hx), hdg, heq_g hx]
  have hhas_Hk : ∀ x ∈ Set.Ico 0 (ε / 4),
      HasSum (fun m : ℕ ↦ u k m * x ^ m / (m.factorial : ℝ)) (H k x) :=
    fun x hx ↦ h.2.1 k x ⟨hx.1, hx.2.trans (by linarith)⟩
  obtain ⟨_, _, _, _, hu_id⟩ := analyticExtension_of_hasSum_Ico hr₁_pos hhas_Hk
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (ε / 4) := ⟨le_rfl, hr₁_pos⟩
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (ε / 4) := Metric.mem_ball_self hr₁_pos
  have hu_eq_L : u k n = iteratedDeriv n L 0 := by
    rw [← (hu_id n).2, iteratedDerivWithin_congr heq_Hk_L h0_mem,
      iteratedDerivWithin_Ico_eq_iteratedDeriv_of_analyticOnNhd hL_an n h0_mem]
  rw [hu_eq_L]
  have hg_cd : ContDiffAt ℝ n g 0 := (hg_an 0 h0_ball).contDiffAt
  have hdg_cd : ContDiffAt ℝ n (deriv g) 0 := (hg_an 0 h0_ball).deriv.contDiffAt
  have hadd : iteratedDeriv n L 0 =
      iteratedDeriv n (fun x : ℝ ↦ x * deriv g x) 0 +
        iteratedDeriv n (fun x : ℝ ↦ y * g x) 0 :=
    iteratedDeriv_fun_add (contDiff_id.contDiffAt.mul hdg_cd)
      (contDiff_const.contDiffAt.mul hg_cd)
  have hmul_id : iteratedDeriv n (fun x : ℝ ↦ x * deriv g x) 0 =
      (n : ℝ) * iteratedDeriv n g 0 := by
    have hid_cd : ContDiffAt ℝ n (fun x : ℝ ↦ x) 0 := contDiff_id.contDiffAt
    rw [iteratedDeriv_fun_mul hid_cd hdg_cd]
    cases n with
    | zero => simp
    | succ m =>
      have hterm : ∀ i ∈ Finset.range (m + 2),
          ((m + 1).choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ x) 0 *
            iteratedDeriv (m + 1 - i) (deriv g) 0 =
          if i = 1 then ((m + 1 : ℕ) : ℝ) * iteratedDeriv (m + 1) g 0 else 0 := by
        intro i _
        have hx1 : (fun x : ℝ ↦ x) = fun x : ℝ ↦ x ^ 1 := by ext x; simp
        rw [hx1, iteratedDeriv_fun_pow_zero]
        split_ifs with hi1
        · subst hi1
          simp [← iteratedDeriv_succ']
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (by omega))]
  rw [hadd, hmul_id, iteratedDeriv_const_mul_field, ← (hg_coef n).1]
  ring

end IsSerialQuatuorWith

/-! #### Smooth flat non-serial quatuor witness -/

private noncomputable def flatDiffOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x

private noncomputable def flatDivX (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, deriv f (u * x)

private noncomputable def flatIntOp (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..x, flatDivX f w

private lemma contDiff_and_zero_flatDiffOp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x ≤ 0, f x = 0) :
    ContDiff ℝ ∞ (flatDiffOp f) ∧ ∀ x ≤ 0, flatDiffOp f x = 0 := by
  refine ⟨contDiff_id.mul (contDiff_infty_iff_deriv.mp hf).2, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_neg
  · simp [flatDiffOp]
  · have hev : f =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx_neg) (fun z hz ↦ hf0 z hz.le)
    simp [flatDiffOp, hev.deriv_eq]

private lemma contDiff_and_zero_flatIntOp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x ≤ 0, f x = 0) :
    ContDiff ℝ ∞ (flatIntOp f) ∧ (∀ x ≤ 0, flatIntOp f x = 0) ∧
      ∀ x : ℝ, x * deriv (flatIntOp f) x = f x := by
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hdf0 : ∀ y ≤ 0, deriv f y = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy_neg
    · have hne : (𝓝[Set.Iio (0 : ℝ)] (0 : ℝ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
        exact le_rfl
      have h1 : Tendsto (deriv f) (𝓝[Set.Iio 0] 0) (𝓝 (deriv f 0)) :=
        hdf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (deriv f) (𝓝[Set.Iio 0] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hev : f =ᶠ[𝓝 z] fun _ : ℝ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hz) (fun w hw ↦ hf0 w hw.le)
        rw [hev.deriv_eq, deriv_const]
      exact tendsto_nhds_unique h1 h2
    · have hev : f =ᶠ[𝓝 y] fun _ : ℝ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hy_neg) (fun w hw ↦ hf0 w hw.le)
      rw [hev.deriv_eq, deriv_const]
  have hg_cd : ContDiff ℝ ∞ (flatDivX f) := by
    change ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ u in (0 : ℝ)..1, deriv f (u * x))
    exact (hdf.comp (contDiff_snd.mul contDiff_fst)).parametric_intervalIntegral
  have hderiv_int : ∀ x : ℝ, HasDerivAt (flatIntOp f) (flatDivX f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg_cd.continuous.intervalIntegrable 0 x)
      (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
      hg_cd.continuous.continuousAt
  have hderiv_eq_div : deriv (flatIntOp f) = flatDivX f :=
    funext fun x ↦ (hderiv_int x).deriv
  have hint_cd : ContDiff ℝ ∞ (flatIntOp f) := by
    rw [contDiff_infty_iff_deriv, hderiv_eq_div]
    exact ⟨fun x ↦ (hderiv_int x).differentiableAt, hg_cd⟩
  have hg0 : ∀ z ≤ 0, flatDivX f z = 0 := by
    intro z hz
    dsimp only [flatDivX]
    have hcongr : ∫ u in (0 : ℝ)..1, deriv f (u * z) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact hdf0 (u * z) (mul_nonpos_of_nonneg_of_nonpos hu.1 hz)
    rw [hcongr, intervalIntegral.integral_zero]
  have hint0 : ∀ x ≤ 0, flatIntOp f x = 0 := by
    intro x hx
    dsimp only [flatIntOp]
    have hcongr : ∫ w in (0 : ℝ)..x, flatDivX f w = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_ge hx] at hw
      exact hg0 w hw.2
    rw [hcongr, intervalIntegral.integral_zero]
  refine ⟨hint_cd, hint0, fun x ↦ ?_⟩
  rw [(hderiv_int x).deriv]
  dsimp only [flatDivX]
  rw [mul_comm, ← intervalIntegral.integral_mul_const]
  have hf_diff : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf).1
  have hinner : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ f (u * x)) (deriv f (u * x) * x) u := by
    intro u
    have hu : HasDerivAt (fun w : ℝ ↦ w * x) x u := by
      simpa using (hasDerivAt_id u).mul_const x
    exact (hf_diff (u * x)).hasDerivAt.comp u hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ f (u * x))
    (f' := fun u : ℝ ↦ deriv f (u * x) * x)
    (fun u _ ↦ hinner u)
    (((hdf.continuous.comp (continuous_id.mul continuous_const)).mul
      continuous_const).intervalIntegrable 0 1)
  rw [hftc, one_mul, zero_mul, hf0 0 le_rfl, sub_zero]

/-- Smooth flat sequence $H_k$ at $y = 0$ generated by $H_0(x) = e^{-1/x}$ ($x > 0$) and $0$
($x \le 0$): for $n \ge 0$, $H_n$ applies the smooth integral primitive
$x \mapsto \int_0^x (f(w)/w) \, dw$ $n$ times, and $H_{-(n+1)}$ applies $x \mapsto x f'(x)$ $n + 1$
times. -/
noncomputable def flatQuatuorH : ℤ → ℝ → ℝ
  | Int.ofNat n => flatIntOp^[n] expNegInvGlue
  | Int.negSucc n => flatDiffOp^[n + 1] expNegInvGlue

private lemma flatQuatuorH_ofNat (n : ℕ) :
    flatQuatuorH (Int.ofNat n) = flatIntOp^[n] expNegInvGlue :=
  rfl

private lemma flatQuatuorH_negSucc (n : ℕ) :
    flatQuatuorH (Int.negSucc n) = flatDiffOp^[n + 1] expNegInvGlue :=
  rfl

/-- Explicit generator formula `flatQuatuorH 0 x = exp (-1 / x)` for `x > 0` and `0` for `x ≤ 0`. -/
theorem flatQuatuorH_zero_apply (x : ℝ) :
    flatQuatuorH 0 x = if x ≤ 0 then 0 else Real.exp (-x⁻¹) := by
  rfl

/-- Associated sequence $G_k(t) = H_k(t e^{-t})$ for `Real.flatQuatuorH`. -/
noncomputable def flatQuatuorG (k : ℤ) (t : ℝ) : ℝ :=
  flatQuatuorH k (t * Real.exp (-t))

/-- Explicit definition of `Real.flatQuatuorG`. -/
theorem flatQuatuorG_def (k : ℤ) (t : ℝ) :
    flatQuatuorG k t = flatQuatuorH k (t * Real.exp (-t)) := by
  rfl

private lemma contDiff_and_zero_flatQuatuorH :
    ∀ k : ℤ, ContDiff ℝ ∞ (flatQuatuorH k) ∧ ∀ x ≤ 0, flatQuatuorH k x = 0 := by
  have hpos : ∀ n : ℕ, ContDiff ℝ ∞ (flatIntOp^[n] expNegInvGlue) ∧
      ∀ x ≤ 0, flatIntOp^[n] expNegInvGlue x = 0 := by
    intro n
    induction n with
    | zero => exact ⟨expNegInvGlue.contDiff, fun _ hx ↦ expNegInvGlue.zero_of_nonpos hx⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hcd, h0, _⟩ := contDiff_and_zero_flatIntOp ih.1 ih.2
      exact ⟨hcd, h0⟩
  have hneg : ∀ n : ℕ, ContDiff ℝ ∞ (flatDiffOp^[n] expNegInvGlue) ∧
      ∀ x ≤ 0, flatDiffOp^[n] expNegInvGlue x = 0 := by
    intro n
    induction n with
    | zero => exact ⟨expNegInvGlue.contDiff, fun _ hx ↦ expNegInvGlue.zero_of_nonpos hx⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_and_zero_flatDiffOp ih.1 ih.2
  intro k
  cases k with
  | ofNat n => exact hpos n
  | negSucc n => exact hneg (n + 1)

/-- Every `Real.flatQuatuorH k` is $C^\infty$ on $\mathbb{R}$ and vanishes on $(-\infty, 0]$. -/
theorem contDiff_flatQuatuorH (k : ℤ) :
    ContDiff ℝ ∞ (flatQuatuorH k) ∧ ∀ x ≤ 0, flatQuatuorH k x = 0 :=
  contDiff_and_zero_flatQuatuorH k

/-- Every iterated derivative of `Real.flatQuatuorH k` at $0$ vanishes (all Taylor series at $0$
are identically zero). -/
theorem iteratedDeriv_flatQuatuorH_zero (k : ℤ) (n : ℕ) :
    iteratedDeriv n (flatQuatuorH k) 0 = 0 := by
  obtain ⟨hcd, h0⟩ := contDiff_and_zero_flatQuatuorH k
  have hne : (𝓝[Set.Iio (0 : ℝ)] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
    exact le_rfl
  have h1 : Tendsto (iteratedDeriv n (flatQuatuorH k)) (𝓝[Set.Iio 0] 0)
      (𝓝 (iteratedDeriv n (flatQuatuorH k) 0)) :=
    (hcd.continuous_iteratedDeriv n (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (iteratedDeriv n (flatQuatuorH k)) (𝓝[Set.Iio 0] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hev : flatQuatuorH k =ᶠ[𝓝 z] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) (fun w hw ↦ h0 w hw.le)
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero]
  exact tendsto_nhds_unique h1 h2

/-- The smooth flat family `(flatQuatuorG, flatQuatuorG, flatQuatuorH, flatQuatuorH)` forms a
genuine quatuor at $y = 0$ on $[0, 1)$ and $[0, 1 / 2)$, with strictly positive generator
$H_0(x) = e^{-1/x} > 0$ on $(0, 1)$. -/
theorem isQuatuorOn_flatQuatuor :
    IsQuatuorOn 0 1 (1 / 2) flatQuatuorG flatQuatuorG flatQuatuorH flatQuatuorH ∧
      ∀ x > 0, 0 < flatQuatuorH 0 x := by
  have hmap : ∀ t ∈ Set.Ico 0 (1 / 2 : ℝ), t * Real.exp (-t) < 1 := by
    intro t ht
    have hlt := Real.mul_exp_neg_lt_exp_neg_one ht.1 (ht.2.trans (by norm_num))
    exact hlt.trans_le (inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one))
  have hrec : ∀ (k : ℤ) (x : ℝ), x * deriv (flatQuatuorH (k + 1)) x = flatQuatuorH k x := by
    intro k x
    cases k with
    | ofNat n =>
      have hk1 : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
      rw [hk1, flatQuatuorH_ofNat, flatQuatuorH_ofNat, Function.iterate_succ_apply']
      obtain ⟨hcd, h0⟩ := contDiff_and_zero_flatQuatuorH (Int.ofNat n)
      exact (contDiff_and_zero_flatIntOp hcd h0).2.2 x
    | negSucc n =>
      cases n with
      | zero =>
        change x * deriv (flatQuatuorH 0) x = flatQuatuorH (Int.negSucc 0) x
        rfl
      | succ m =>
        have hk1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
        rw [hk1, flatQuatuorH_negSucc, flatQuatuorH_negSucc,
          Function.iterate_succ_apply' flatDiffOp (m + 1) expNegInvGlue]
        rfl
  refine ⟨IsQuatuorOn.of_derivWithin_H zero_lt_one (by norm_num) (by norm_num) hmap
    (fun k ↦ (contDiff_infty_iff_deriv.mp (contDiff_and_zero_flatQuatuorH k).1).1.differentiableOn)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ flatQuatuorG_def _ _)
    (fun _ _ _ ↦ flatQuatuorG_def _ _)
    (fun _ _ _ _ ↦ flatQuatuorG_def _ _)
    (fun k x hx ↦ ?_), fun x hx ↦ expNegInvGlue.pos_of_pos hx⟩
  have hdiff : DifferentiableAt ℝ (flatQuatuorH (k + 1)) x :=
    (contDiff_infty_iff_deriv.mp (contDiff_and_zero_flatQuatuorH (k + 1)).1).1 x
  rw [hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 1 x hx), zero_mul,
    add_zero]
  exact hrec k x

/-- **Smooth non-serial quatuor**: `(flatQuatuorG, flatQuatuorG, flatQuatuorH, flatQuatuorH)` is a
smooth quatuor at $y = 0$, yet is not a serial quatuor on any right neighborhood of $0$
(illustrating Haddad's remark on lines 459–463 that a smooth quatuor need not equal the sum of its
Taylor series at $0$). -/
theorem not_isSerialQuatuor_flatQuatuor :
    IsQuatuor 0 flatQuatuorG flatQuatuorG flatQuatuorH flatQuatuorH ∧
      ¬ IsSerialQuatuor 0 flatQuatuorG flatQuatuorG flatQuatuorH flatQuatuorH := by
  refine ⟨isQuatuorOn_flatQuatuor.1.isQuatuor, ?_⟩
  rintro ⟨ε, η, u, v, hser⟩
  have hε : 0 < ε := hser.1.eps_pos
  have hu0 : ∀ n : ℕ, u 0 n = 0 := by
    intro n
    rw [hser.coeff_H_eq_iteratedDerivWithin 0 n]
    have hcd := (contDiff_and_zero_flatQuatuorH 0).1
    have heq_on : Set.EqOn (iteratedDerivWithin n (flatQuatuorH 0) (Set.Ico 0 ε))
        (iteratedDeriv n (flatQuatuorH 0)) (Set.Ico 0 ε) := by
      have hrec : ∀ m : ℕ, Set.EqOn (iteratedDerivWithin m (flatQuatuorH 0) (Set.Ico 0 ε))
          (iteratedDeriv m (flatQuatuorH 0)) (Set.Ico 0 ε) := by
        intro m
        induction m with
        | zero => intro _ _; simp
        | succ k ih =>
          intro x hx
          rw [iteratedDerivWithin_succ, iteratedDeriv_succ, derivWithin_congr ih (ih hx)]
          have hlt_top : ((k : ℕ∞) : WithTop ℕ∞) < ∞ :=
            WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
          exact (hcd.differentiable_iteratedDeriv k hlt_top x).hasDerivAt.hasDerivWithinAt
            |>.derivWithin (uniqueDiffOn_Ico 0 ε x hx)
      exact hrec n
    rw [heq_on ⟨le_rfl, hε⟩, iteratedDeriv_flatQuatuorH_zero 0 n]
  have hx_mem : ε / 2 ∈ Set.Ico 0 ε := ⟨by linarith, by linarith⟩
  have hsum := hser.2.1 0 (ε / 2) hx_mem
  have hsum0 : HasSum (fun n : ℕ ↦ u 0 n * (ε / 2) ^ n / (n.factorial : ℝ)) 0 := by
    simp [hu0]
  have hval0 : flatQuatuorH 0 (ε / 2) = 0 := hsum.unique hsum0
  exact (isQuatuorOn_flatQuatuor.2 (ε / 2) (by linarith)).ne' hval0

end SerialQuatuors

/-! ### 2. Boundary counterexamples for $y < 0$ at $x = 0$ -/

section Counterexamples

/-- **Divergence of `(8k)` at $y = -1/2$**: for Kolberg's prototype $F_1(z, -1/2) =
z^{-1/2} / (-1/2) = -2 z^{-1/2}$, the `(8k)` integrand $z \mapsto \frac{1 - z}{z} F_1(z, -1/2)$ is
not interval-integrable on $0..t$ for any $t > 0$. -/
theorem not_intervalIntegrable_kolbergF1_neg_half {t : ℝ} (ht : 0 < t) :
    ¬ IntervalIntegrable
      (fun z : ℝ ↦ ((1 - z) / z) * (z ^ (-1 / 2 : ℝ) / (-1 / 2 : ℝ))) volume 0 t := by
  intro hint
  let δ : ℝ := min t (1 / 2)
  have hδ_pos : 0 < δ := lt_min ht (by norm_num)
  have hδ_le_t : δ ≤ t := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hsub_uicc : Set.uIcc 0 δ ⊆ Set.uIcc 0 t := by
    rw [Set.uIcc_of_le hδ_pos.le, Set.uIcc_of_le ht.le]
    exact Set.Icc_subset_Icc_right hδ_le_t
  have hint_δ : IntervalIntegrable
      (fun z : ℝ ↦ ((1 - z) / z) * (z ^ (-1 / 2 : ℝ) / (-1 / 2 : ℝ))) volume 0 δ :=
    hint.mono_set hsub_uicc
  have hint_ioo : IntegrableOn
      (fun z : ℝ ↦ ((1 - z) / z) * (z ^ (-1 / 2 : ℝ) / (-1 / 2 : ℝ))) (Set.Ioo 0 δ) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le).mp hint_δ
  have hrpow_int : IntegrableOn (fun z : ℝ ↦ z ^ (-3 / 2 : ℝ)) (Set.Ioo 0 δ) volume := by
    refine hint_ioo.neg.mono'
      ((continuousOn_id.rpow_const
        (fun z (hz : z ∈ Set.Ioo 0 δ) ↦ Or.inl hz.1.ne')).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hz_pos : 0 < z := hz.1
    have h1z : 1 / 2 ≤ 1 - z := by linarith [hz.2]
    have hpow : z ^ (-1 / 2 : ℝ) / z = z ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_sub_one hz_pos.ne']
      ring_nf
    have hrewrite : -(((1 - z) / z) * (z ^ (-1 / 2 : ℝ) / (-1 / 2 : ℝ))) =
        2 * (1 - z) * (z ^ (-1 / 2 : ℝ) / z) := by
      ring
    change ‖z ^ (-3 / 2 : ℝ)‖ ≤ -(((1 - z) / z) * (z ^ (-1 / 2 : ℝ) / (-1 / 2 : ℝ)))
    rw [hrewrite, hpow, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
    nlinarith [Real.rpow_pos_of_pos hz_pos (-3 / 2 : ℝ)]
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos (s := (-3 / 2 : ℝ))).mp hrpow_int
  linarith

private noncomputable def mulPowLog (m : ℕ) (x : ℝ) : ℝ :=
  x * (Real.log x) ^ m

private noncomputable def sqMulPowLogDivFac (k : ℤ) (x : ℝ) : ℝ :=
  x ^ 2 * (Real.log x) ^ (k - 1).toNat / ((k - 1).toNat.factorial : ℝ)

/-- Logarithmic $H$-sequence at $y = -2$ vanishing for $k \le 0$ and equal to
$x^2 (\log x)^{k-1} / (k - 1)!$ for $k \ge 1$ and $x > 0$. -/
noncomputable def logQuatuorH (k : ℤ) (x : ℝ) : ℝ :=
  if k ≤ 0 ∨ x ≤ 0 then 0 else sqMulPowLogDivFac k x

private lemma logQuatuorH_raw (k : ℤ) (x : ℝ) :
    logQuatuorH k x = if k ≤ 0 ∨ x ≤ 0 then 0 else sqMulPowLogDivFac k x :=
  rfl

/-- Evaluation of `Real.logQuatuorH k x = 0` when $k \le 0$ or $x \le 0$. -/
theorem logQuatuorH_of_nonpos {k : ℤ} {x : ℝ} (h : k ≤ 0 ∨ x ≤ 0) :
    logQuatuorH k x = 0 :=
  ite_eq_left h

/-- Logarithmic $K$-sequence $K_k(x) = x^{-2} H_k(x)$ at $y = -2$. -/
noncomputable def logQuatuorK (k : ℤ) (x : ℝ) : ℝ :=
  x ^ (-2 : ℝ) * logQuatuorH k x

/-- Explicit unfolding of `Real.logQuatuorK`. -/
theorem logQuatuorK_def (k : ℤ) (x : ℝ) :
    logQuatuorK k x = x ^ (-2 : ℝ) * logQuatuorH k x := by
  rfl

/-- Associated $G$-sequence $G_k(t) = H_k(t e^{-t})$ for `Real.logQuatuorH`. -/
noncomputable def logQuatuorG (k : ℤ) (t : ℝ) : ℝ :=
  logQuatuorH k (t * Real.exp (-t))

/-- Explicit unfolding of `Real.logQuatuorG`. -/
theorem logQuatuorG_def (k : ℤ) (t : ℝ) :
    logQuatuorG k t = logQuatuorH k (t * Real.exp (-t)) := by
  rfl

/-- Associated $F$-sequence $F_k(t) = K_k(t e^{-t})$ for `Real.logQuatuorK`. -/
noncomputable def logQuatuorF (k : ℤ) (t : ℝ) : ℝ :=
  logQuatuorK k (t * Real.exp (-t))

/-- Explicit unfolding of `Real.logQuatuorF`. -/
theorem logQuatuorF_def (k : ℤ) (t : ℝ) :
    logQuatuorF k t = logQuatuorK k (t * Real.exp (-t)) := by
  rfl

private lemma tendsto_rpow_mul_pow_log_zero (m : ℕ) :
    Tendsto (mulPowLog m) (𝓝[>] 0) (𝓝 0) := by
  let ψ : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ m * (u ^ m * Real.exp (-u))
  have hψ : Tendsto ψ atTop (𝓝 0) := by
    simpa [ψ] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul ((-1 : ℝ) ^ m)
  have hneg_log : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine (hψ.comp hneg_log).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  dsimp only [ψ, mulPowLog, Function.comp_apply]
  rw [neg_neg, Real.exp_log hx]
  calc
    (-1 : ℝ) ^ m * ((-Real.log x) ^ m * x) =
        x * ((-1 : ℝ) * (-Real.log x)) ^ m := by rw [mul_pow]; ring
    _ = x * (Real.log x) ^ m := by ring_nf

private lemma hasDerivWithinAt_logQuatuorH_zero (k : ℤ) :
    HasDerivWithinAt (logQuatuorH k) 0 (Set.Ico 0 (Real.exp (-1))) 0 := by
  have h0 : logQuatuorH k 0 = 0 := logQuatuorH_of_nonpos (Or.inr le_rfl)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  by_cases hk : k ≤ 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field, h0, logQuatuorH_of_nonpos (Or.inl hk)]
  · push Not at hk
    let m : ℕ := (k - 1).toNat
    have ht0 : Tendsto (fun x : ℝ ↦ mulPowLog m x / (m.factorial : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_mul_pow_log_zero m).div_const (m.factorial : ℝ)
    have hsub : Set.Ico 0 (Real.exp (-1)) \ {0} ⊆ Set.Ioi 0 := fun x hx ↦
      lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    refine (ht0.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    have hnot : ¬ (k ≤ 0 ∨ x ≤ 0) := by
      push Not
      exact ⟨hk, hx_pos⟩
    rw [slope_def_field, h0, sub_zero, sub_zero, logQuatuorH_raw, ite_eq_right hnot]
    dsimp only [sqMulPowLogDivFac, m, mulPowLog]
    rw [sq]
    field_simp [hx_pos.ne']

private lemma hasDerivAt_logQuatuorH_pos (k : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logQuatuorH (k + 1))
      ((logQuatuorH k x + 2 * logQuatuorH (k + 1) x) / x) x := by
  by_cases hk : k < 0
  · have hk1 : k + 1 ≤ 0 := by omega
    have hk0 : k ≤ 0 := by omega
    have hev : logQuatuorH (k + 1) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx)
        (fun _ _ ↦ logQuatuorH_of_nonpos (Or.inl hk1))
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have hval : (logQuatuorH k x + 2 * logQuatuorH (k + 1) x) / x = 0 := by
      simp [logQuatuorH_of_nonpos (Or.inl hk0), logQuatuorH_of_nonpos (Or.inl hk1)]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev
  · push Not at hk
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    cases m with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_add]
      have hev : logQuatuorH 1 =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        have hnot : ¬ ((1 : ℤ) ≤ 0 ∨ z ≤ 0) := by push Not; exact ⟨zero_lt_one, hz⟩
        rw [logQuatuorH_raw, ite_eq_right hnot]
        simp [sqMulPowLogDivFac]
      have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hnot_x : ¬ ((1 : ℤ) ≤ 0 ∨ x ≤ 0) := by push Not; exact ⟨zero_lt_one, hx⟩
      have hval : (logQuatuorH 0 x + 2 * logQuatuorH 1 x) / x = 2 * x := by
        rw [logQuatuorH_raw 0 x, ite_eq_left (Or.inl le_rfl),
          logQuatuorH_raw 1 x, ite_eq_right hnot_x]
        simp only [sqMulPowLogDivFac, zero_add, sub_self, Int.toNat_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        rw [sq]
        field_simp [hx.ne']
      rw [hval]
      exact hd.congr_of_eventuallyEq hev
    | succ n =>
      have hk1_gt : 0 < ((n + 1 : ℕ) : ℤ) + 1 := by omega
      have hk_gt : 0 < ((n + 1 : ℕ) : ℤ) := by omega
      have htn1 : (((n + 1 : ℕ) : ℤ) + 1 - 1).toNat = n + 1 := by omega
      have htn0 : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
      have hev : logQuatuorH (((n + 1 : ℕ) : ℤ) + 1) =ᶠ[𝓝 x]
          fun z : ℝ ↦ (z ^ 2 * (Real.log z) ^ (n + 1)) / ((n + 1).factorial : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        have hnot : ¬ (((n + 1 : ℕ) : ℤ) + 1 ≤ 0 ∨ z ≤ 0) := by
          push Not; exact ⟨hk1_gt, hz⟩
        rw [logQuatuorH_raw, ite_eq_right hnot]
        dsimp only [sqMulPowLogDivFac]
        rw [htn1]
      have hd_sq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      have hd_log : HasDerivAt (fun z : ℝ ↦ (Real.log z) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (Real.log x) ^ n * x⁻¹) x := by
        convert (Real.hasDerivAt_log hx.ne').pow (n + 1) using 1
        push_cast
        ring
      have hd_prod : HasDerivAt
          (fun z : ℝ ↦ (z ^ 2 * (Real.log z) ^ (n + 1)) / ((n + 1).factorial : ℝ))
          ((2 * x * (Real.log x) ^ (n + 1) +
              x ^ 2 * (((n + 1 : ℕ) : ℝ) * (Real.log x) ^ n * x⁻¹)) /
              ((n + 1).factorial : ℝ)) x :=
        (hd_sq.mul hd_log).div_const ((n + 1).factorial : ℝ)
      have hnot1 : ¬ (((n + 1 : ℕ) : ℤ) + 1 ≤ 0 ∨ x ≤ 0) := by
        push Not; exact ⟨hk1_gt, hx⟩
      have hnot0 : ¬ (((n + 1 : ℕ) : ℤ) ≤ 0 ∨ x ≤ 0) := by
        push Not; exact ⟨hk_gt, hx⟩
      have hval :
          (2 * x * (Real.log x) ^ (n + 1) +
              x ^ 2 * (((n + 1 : ℕ) : ℝ) * (Real.log x) ^ n * x⁻¹)) /
              ((n + 1).factorial : ℝ) =
            (logQuatuorH ((n + 1 : ℕ) : ℤ) x +
              2 * logQuatuorH (((n + 1 : ℕ) : ℤ) + 1) x) / x := by
        rw [logQuatuorH_raw ((n + 1 : ℕ) : ℤ) x, ite_eq_right hnot0,
          logQuatuorH_raw (((n + 1 : ℕ) : ℤ) + 1) x, ite_eq_right hnot1]
        dsimp only [sqMulPowLogDivFac]
        rw [htn1, htn0, Nat.factorial_succ, Nat.cast_mul]
        have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hx.ne', hn1_ne, hfac_ne]
        ring
      rw [← hval]
      exact hd_prod.congr_of_eventuallyEq hev

/-- **First-order differentiable logarithmic quatuor at $y = -2$**:
`(logQuatuorF, logQuatuorG, logQuatuorH, logQuatuorK)` satisfies `IsQuatuorOn (-2) (exp (-1))
(1 / 2)`, with $K_0(x) = 0$ and $K_1(x) = 1$ across $(0, e^{-1})$ (showing that without $y \ge 0$
or $C^\infty$ regularity at $x = 0$, a quatuor is not uniquely determined by $K_0$). -/
theorem isQuatuorOn_logQuatuor :
    IsQuatuorOn (-2) (Real.exp (-1)) (1 / 2)
      logQuatuorF logQuatuorG logQuatuorH logQuatuorK ∧
      (∀ x ∈ Set.Ioo 0 (Real.exp (-1)), logQuatuorK 0 x = 0) ∧
      (∀ x ∈ Set.Ioo 0 (Real.exp (-1)), logQuatuorK 1 x = 1) := by
  have hε : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmap : ∀ t ∈ Set.Ico 0 (1 / 2 : ℝ), t * Real.exp (-t) < Real.exp (-1) := by
    intro t ht
    rw [Real.exp_neg 1]
    exact Real.mul_exp_neg_lt_exp_neg_one ht.1 (ht.2.trans (by norm_num))
  have hH_diff : ∀ k : ℤ, DifferentiableOn ℝ (logQuatuorH k) (Set.Ico 0 (Real.exp (-1))) := by
    intro k x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (hasDerivWithinAt_logQuatuorH_zero k).differentiableWithinAt
    · have hd := hasDerivAt_logQuatuorH_pos (k - 1) hx_pos
      rw [sub_add_cancel] at hd
      exact hd.differentiableAt.differentiableWithinAt
  have hQ : IsQuatuorOn (-2) (Real.exp (-1)) (1 / 2)
      logQuatuorF logQuatuorG logQuatuorH logQuatuorK := by
    refine IsQuatuorOn.of_derivWithin_H hε (by norm_num) (by norm_num) hmap hH_diff
      (fun _ _ _ ↦ logQuatuorK_def _ _)
      (fun hy ↦ absurd hy (by norm_num))
      (fun _ _ _ ↦ logQuatuorG_def _ _)
      (fun _ _ _ ↦ logQuatuorF_def _ _)
      (fun hy ↦ absurd hy (by norm_num)) ?_
    intro k x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp [logQuatuorH_of_nonpos (Or.inr le_rfl)]
    · have hx_nhds : Set.Ico 0 (Real.exp (-1)) ∈ 𝓝 x :=
        Filter.mem_of_superset (Ioo_mem_nhds hx_pos hx.2) Set.Ioo_subset_Ico_self
      rw [derivWithin_of_mem_nhds hx_nhds, (hasDerivAt_logQuatuorH_pos k hx_pos).deriv]
      field_simp [hx_pos.ne']
      ring
  refine ⟨hQ, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [logQuatuorK_def, logQuatuorH_of_nonpos (Or.inl le_rfl), mul_zero]
  · have hnot : ¬ ((1 : ℤ) ≤ 0 ∨ x ≤ 0) := by push Not; exact ⟨zero_lt_one, hx.1⟩
    rw [logQuatuorK_def, logQuatuorH_raw, ite_eq_right hnot]
    simp only [sqMulPowLogDivFac, sub_self, Int.toNat_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one]
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]
    norm_num

/-- **Failure of $C^2$ regularity at $x = 0$**: although every `logQuatuorH k` is first-order
differentiable on $[0, e^{-1})$, `logQuatuorH 2` ($x^2 \log x$ for $x > 0$) is not $C^2$ on
$[0, e^{-1})$. -/
theorem not_contDiffOn_two_logQuatuorH_two :
    ¬ ContDiffOn ℝ 2 (logQuatuorH 2) (Set.Ico 0 (Real.exp (-1))) := by
  intro hcd
  have hε : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hcont : ContinuousOn
      (iteratedDerivWithin 2 (logQuatuorH 2) (Set.Ico 0 (Real.exp (-1))))
      (Set.Ico 0 (Real.exp (-1))) :=
    hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ico 0 (Real.exp (-1)))
  have htend : Tendsto
      (iteratedDerivWithin 2 (logQuatuorH 2) (Set.Ico 0 (Real.exp (-1))))
      (𝓝[Set.Ioo 0 (Real.exp (-1))] 0)
      (𝓝 (iteratedDerivWithin 2 (logQuatuorH 2) (Set.Ico 0 (Real.exp (-1))) 0)) :=
    (hcont 0 ⟨le_rfl, hε⟩).mono Set.Ioo_subset_Ico_self
  have hd2 : ∀ x ∈ Set.Ioo 0 (Real.exp (-1)),
      iteratedDerivWithin 2 (logQuatuorH 2) (Set.Ico 0 (Real.exp (-1))) x =
        2 * Real.log x + 3 := by
    intro x hx
    rw [iteratedDerivWithin_Ico_eq_iteratedDeriv_on_Ioo 2 hx]
    have hev : logQuatuorH 2 =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ 2 * Real.log z := by
      filter_upwards [Ioi_mem_nhds hx.1] with z hz
      have hnot : ¬ ((2 : ℤ) ≤ 0 ∨ z ≤ 0) := by push Not; exact ⟨by norm_num, hz⟩
      have htn : ((2 : ℤ) - 1).toNat = 1 := by decide
      rw [logQuatuorH_raw, ite_eq_right hnot]
      dsimp only [sqMulPowLogDivFac]
      rw [htn]
      simp
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    have hd1 : ∀ z > 0, deriv (fun w : ℝ ↦ w ^ 2 * Real.log w) z = 2 * z * Real.log z + z := by
      intro z hz
      have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have hlg : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz.ne'
      have hmul := (hsq.mul hlg).deriv
      change deriv ((fun w : ℝ ↦ w ^ 2) * Real.log) z = _
      rw [hmul]
      field_simp [hz.ne']
    have hev1 : deriv (fun w : ℝ ↦ w ^ 2 * Real.log w) =ᶠ[𝓝 x]
        fun z : ℝ ↦ 2 * z * Real.log z + z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx.1) (fun z hz ↦ hd1 z hz)
    have hd_next : HasDerivAt (fun z : ℝ ↦ 2 * z * Real.log z + z)
        ((2 * Real.log x + 2 * x * x⁻¹) + 1) x := by
      have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hid : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
      exact (hlin.mul (Real.hasDerivAt_log hx.1.ne')).add hid
    rw [hev1.deriv_eq, hd_next.deriv]
    field_simp [hx.1.ne']
    ring
  have htend_log : Tendsto (fun x : ℝ ↦ 2 * Real.log x + 3)
      (𝓝[Set.Ioo 0 (Real.exp (-1))] 0)
      (𝓝 (iteratedDerivWithin 2 (logQuatuorH 2) (Set.Ico 0 (Real.exp (-1))) 0)) := by
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hd2 x hx
  have hnhds : 𝓝[Set.Ioo 0 (Real.exp (-1))] (0 : ℝ) = 𝓝[>] 0 := by
    apply le_antisymm
    · exact nhdsWithin_mono 0 (fun x hx ↦ hx.1)
    · rw [nhdsWithin_le_iff]
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin] with x hx1 hx2
      exact ⟨hx2, hx1⟩
  rw [hnhds] at htend_log
  have hbot : Tendsto (fun x : ℝ ↦ 2 * Real.log x + 3) (𝓝[>] 0) atBot :=
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by norm_num : (0 : ℝ) < 2)).atBot_add
      tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atBot hbot _ htend_log

/-- Fractional-power counterexample $H_k(x) = (3/2)^{-k} x^{3/2}$ ($x \ge 0$) at $y = 0$. -/
noncomputable def powThreeHalvesQuatuorH (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (3 / 2 : ℝ) ^ (-k) * x ^ (3 / 2 : ℝ) else 0

/-- $K$-sequence for `powThreeHalvesQuatuor` at $y = 0$: $K_k = H_k$. -/
noncomputable def powThreeHalvesQuatuorK (k : ℤ) (x : ℝ) : ℝ :=
  powThreeHalvesQuatuorH k x

/-- $G$-sequence for `powThreeHalvesQuatuor`: $G_k(t) = H_k(t e^{-t})$. -/
noncomputable def powThreeHalvesQuatuorG (k : ℤ) (t : ℝ) : ℝ :=
  powThreeHalvesQuatuorH k (t * Real.exp (-t))

/-- $F$-sequence for `powThreeHalvesQuatuor`: $F_k(t) = K_k(t e^{-t})$. -/
noncomputable def powThreeHalvesQuatuorF (k : ℤ) (t : ℝ) : ℝ :=
  powThreeHalvesQuatuorK k (t * Real.exp (-t))

private lemma powThreeHalvesQuatuorH_nonneg (k : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    powThreeHalvesQuatuorH k x = (3 / 2 : ℝ) ^ (-k) * x ^ (3 / 2 : ℝ) :=
  ite_eq_left hx

private lemma hasDerivWithinAt_powThreeHalvesQuatuorH (k : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (powThreeHalvesQuatuorH k)
      ((3 / 2 : ℝ) ^ (-k) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)))
      (Set.Ico 0 (Real.exp (-1))) x := by
  have hr : HasDerivAt (fun z : ℝ ↦ (3 / 2 : ℝ) ^ (-k) * z ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) ^ (-k) * ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))).const_mul _
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hr
  exact hr.hasDerivWithinAt.congr (fun z hz ↦ powThreeHalvesQuatuorH_nonneg k hz.1)
    (powThreeHalvesQuatuorH_nonneg k hx)

/-- **First-order differentiable $y = 0 \ge 0$ quatuor**:
`(powThreeHalvesQuatuorF, powThreeHalvesQuatuorG, powThreeHalvesQuatuorH,
powThreeHalvesQuatuorK)` satisfies `IsQuatuorOn 0 (exp (-1)) (1 / 2)`. -/
theorem isQuatuorOn_powThreeHalvesQuatuor :
    IsQuatuorOn 0 (Real.exp (-1)) (1 / 2)
      powThreeHalvesQuatuorF powThreeHalvesQuatuorG
      powThreeHalvesQuatuorH powThreeHalvesQuatuorK := by
  have hε : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmap : ∀ t ∈ Set.Ico 0 (1 / 2 : ℝ), t * Real.exp (-t) < Real.exp (-1) := by
    intro t ht
    rw [Real.exp_neg 1]
    exact Real.mul_exp_neg_lt_exp_neg_one ht.1 (ht.2.trans (by norm_num))
  refine IsQuatuorOn.of_derivWithin_H hε (by norm_num) (by norm_num) hmap
    (fun k x hx ↦ (hasDerivWithinAt_powThreeHalvesQuatuorH k hx.1).differentiableWithinAt)
    (fun k x _ ↦ by rw [powThreeHalvesQuatuorK, Real.rpow_zero, one_mul])
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ?_
  intro k x hx
  rw [(hasDerivWithinAt_powThreeHalvesQuatuorH (k + 1) hx.1).derivWithin
    ((uniqueDiffOn_Ico 0 (Real.exp (-1))) x hx)]
  rw [powThreeHalvesQuatuorH_nonneg (k + 1) hx.1, powThreeHalvesQuatuorH_nonneg k hx.1,
    zero_mul, add_zero]
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp
  · have hxpow : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; norm_num
    have hpow : (3 / 2 : ℝ) ^ (-(k + 1)) * (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ (-k) := by
      rw [show -(k + 1) = -k + -1 by ring, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    calc x * ((3 / 2 : ℝ) ^ (-(k + 1)) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)))
        = ((3 / 2 : ℝ) ^ (-(k + 1)) * (3 / 2 : ℝ)) * (x * x ^ (1 / 2 : ℝ)) := by ring
      _ = (3 / 2 : ℝ) ^ (-k) * x ^ (3 / 2 : ℝ) := by rw [hpow, hxpow]

/-- **Failure of $C^2$ regularity at $x = 0$ for $y = 0$**: although every
`powThreeHalvesQuatuorH k` is differentiable on $[0, e^{-1})$, `powThreeHalvesQuatuorH 0`
($x^{3/2}$ for $x \ge 0$) is not $C^2$ on $[0, e^{-1})$. -/
theorem not_contDiffOn_two_powThreeHalvesQuatuorH_zero :
    ¬ ContDiffOn ℝ 2 (powThreeHalvesQuatuorH 0) (Set.Ico 0 (Real.exp (-1))) := by
  intro hcd
  have hε : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hcont : ContinuousOn
      (iteratedDerivWithin 2 (powThreeHalvesQuatuorH 0) (Set.Ico 0 (Real.exp (-1))))
      (Set.Ico 0 (Real.exp (-1))) :=
    hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ico 0 (Real.exp (-1)))
  have htend : Tendsto
      (iteratedDerivWithin 2 (powThreeHalvesQuatuorH 0) (Set.Ico 0 (Real.exp (-1))))
      (𝓝[Set.Ioo 0 (Real.exp (-1))] 0)
      (𝓝 (iteratedDerivWithin 2 (powThreeHalvesQuatuorH 0)
        (Set.Ico 0 (Real.exp (-1))) 0)) :=
    (hcont 0 ⟨le_rfl, hε⟩).mono Set.Ioo_subset_Ico_self
  have hd2 : ∀ x ∈ Set.Ioo 0 (Real.exp (-1)),
      iteratedDerivWithin 2 (powThreeHalvesQuatuorH 0) (Set.Ico 0 (Real.exp (-1))) x =
        (3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    rw [iteratedDerivWithin_Ico_eq_iteratedDeriv_on_Ioo 2 hx]
    have hev : powThreeHalvesQuatuorH 0 =ᶠ[𝓝 x] fun z : ℝ ↦ z ^ (3 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx.1] with z hz
      simp [powThreeHalvesQuatuorH_nonneg 0 hz.le]
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    have hd1 : ∀ᶠ z : ℝ in 𝓝 x,
        deriv (fun w : ℝ ↦ w ^ (3 / 2 : ℝ)) z = (3 / 2 : ℝ) * z ^ (1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx.1] with z hz
      convert (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).deriv using 2
      norm_num
    rw [Filter.EventuallyEq.deriv_eq hd1]
    have hd_next : HasDerivAt (fun z : ℝ ↦ (3 / 2 : ℝ) * z ^ (1 / 2 : ℝ))
        ((3 / 2 : ℝ) * ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul _
    rw [hd_next.deriv]
    norm_num
    ring
  have hnhds : 𝓝[Set.Ioo 0 (Real.exp (-1))] (0 : ℝ) = 𝓝[>] 0 := by
    apply le_antisymm
    · exact nhdsWithin_mono 0 (fun x hx ↦ hx.1)
    · rw [nhdsWithin_le_iff]
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin] with x hx1 hx2
      exact ⟨hx2, hx1⟩
  rw [hnhds] at htend
  have htend' : Tendsto (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (iteratedDerivWithin 2 (powThreeHalvesQuatuorH 0)
        (Set.Ico 0 (Real.exp (-1))) 0)) := by
    refine htend.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hε), self_mem_nhdsWithin] with x hx1 hx2
    exact hd2 x ⟨hx2, hx1⟩
  have hrpow_top : Tendsto (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ (x⁻¹) ^ (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
      (_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun x : ℝ ↦ (3 / 4 : ℝ) * (x⁻¹) ^ (1 / 2 : ℝ)) (𝓝[>] 0) atTop :=
      h1.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  exact not_tendsto_nhds_of_tendsto_atTop hrpow_top _ htend'

end Counterexamples

end Real

end Papers.arxiv_2103_13307
