module

/- Source paper attribution (adapted work):
Title: $L^p$ maximal estimates for quadratic Weyl sums
Authors: Roger Baker
Source: arXiv:2103.05555 (v1), https://arxiv.org/abs/2103.05555
Copyright: Copyright (c) 2021 Roger Baker
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.GaussSum.LinearQuadratic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for $L^p$ Maximal Estimates of Quadratic Weyl Sums (`arXiv:2103.05555v1`)

This module introduces the primary analytic and arithmetic objects from Roger Baker,
*$L^p$ maximal estimates for quadratic Weyl sums* (`arXiv:2103.05555v1`), building directly on
`CircleMethod.stdExp` and `GaussSum.linQuadGaussSum`:

- `Papers.arxiv_2103_05555.quadWeylSum`: the quadratic Weyl sum $S(x, t) = \sum_{n=1}^N e(n x +
  n^2 t)$.
- `Papers.arxiv_2103_05555.quadWeylMax`: the maximal value $\max_{0 \le t \le 1} |S(x, t)|$ on
  $[0, 1]$,
  together with attainment, Lipschitz continuity, and nonnegativity.
- `Papers.arxiv_2103_05555.maxPhaseTime`: the least $t(x) \in [0, 1]$ attaining $|S(x, t(x))| =
  \max_{0 \le t \le 1} |S(x, t)|$.
- `Papers.arxiv_2103_05555.quadWeylMaxMoment`: the $L^p$-maximal moment $M_p(N) =
  \int_0^1 \max_{0 \le t \le 1} |S(x, t)|^p \, dx$.
- `Papers.arxiv_2103_05555.quadModSum`: the complete quadratic modular sum $S(q, a_1, a_2) =
  \sum_{y=1}^q e((y a_1 + y^2 a_2)/q)$, bridged to `GaussSum.linQuadGaussSum`.
- `Papers.arxiv_2103_05555.quadOscIntegral`: the quadratic oscillatory integral $I(\beta_1,
  \beta_2) =
  \int_0^N e(\beta_1 \gamma + \beta_2 \gamma^2) \, d\gamma$.
- `Papers.arxiv_2103_05555.upperExponent` and `Papers.arxiv_2103_05555.logExponent`: the sharp
  growth exponents $a(p)$
  and $b(p)$ in the main theorem.

## Main declarations

- `Papers.arxiv_2103_05555.quadWeylSum`, `Papers.arxiv_2103_05555.quadWeylMax`,
  `Papers.arxiv_2103_05555.maxPhaseTime`,
  `Papers.arxiv_2103_05555.quadWeylMaxMoment`, `Papers.arxiv_2103_05555.quadModSum`,
  `Papers.arxiv_2103_05555.quadOscIntegral`, `Papers.arxiv_2103_05555.upperExponent`,
  `Papers.arxiv_2103_05555.logExponent`.

## Source correspondence

- `main.tex` (`arXiv:2103.05555v1`):
  - Abstract & Section 1 (`M_p(N)`): `Papers.arxiv_2103_05555.quadWeylMaxMoment`.
  - Unnumbered Theorem (Eq. (1.2)) exponents (`a(p)`, `b(p)`):
    `Papers.arxiv_2103_05555.upperExponent`, `Papers.arxiv_2103_05555.logExponent`.
  - Section 1 (`S(x, t)`, `t(x)`, `S(q, a)`, `I(\beta)`): `Papers.arxiv_2103_05555.quadWeylSum`,
    `Papers.arxiv_2103_05555.quadWeylMax`, `Papers.arxiv_2103_05555.maxPhaseTime`,
    `Papers.arxiv_2103_05555.quadModSum`,
    `Papers.arxiv_2103_05555.quadOscIntegral`.

## Formalization Notes

None in the definitions themselves (on line 148, the displayed formula for $|S(x, t(x))|$ omits the
variable $t$ in $n^2$; the intended expression is $n x + n^2 t$).
-/

public section

namespace Papers.arxiv_2103_05555

/-! ### Quadratic Weyl sums and maximal function -/

/-- The quadratic Weyl sum $S(x, t) = \sum_{n=1}^N e(n x + n^2 t)$ of length $N$. -/
noncomputable def quadWeylSum (N : ℕ) (x t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t)

/-- Definitional formula for `Papers.arxiv_2103_05555.quadWeylSum`. -/
theorem quadWeylSum_def (N : ℕ) (x t : ℝ) :
    quadWeylSum N x t =
      ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t) :=
  by rfl

/-- At $N = 0$, the quadratic Weyl sum `Papers.arxiv_2103_05555.quadWeylSum 0 x t` vanishes. -/
@[simp, grind =]
theorem quadWeylSum_zero_left (x t : ℝ) : quadWeylSum 0 x t = 0 := by
  simp [quadWeylSum_def]

/-- At $(x, t) = (0, 0)$, the quadratic Weyl sum `Papers.arxiv_2103_05555.quadWeylSum N 0 0`
equals $N$. -/
@[simp, grind =]
theorem quadWeylSum_zero_right (N : ℕ) : quadWeylSum N 0 0 = N := by
  simp [quadWeylSum_def]

/-- Trivial triangle-inequality bound $|S(x, t)| \le N$. -/
theorem norm_quadWeylSum_le (N : ℕ) (x t : ℝ) : ‖quadWeylSum N x t‖ ≤ N := by
  rw [quadWeylSum_def]
  exact (norm_sum_le _ _).trans (by simp)

/-- Periodicity of `Papers.arxiv_2103_05555.quadWeylSum` in the linear variable $x$ with period
$1$. -/
theorem quadWeylSum_periodic_left (N : ℕ) (t : ℝ) :
    Function.Periodic (fun x ↦ quadWeylSum N x t) 1 := fun x ↦ by
  simp only [quadWeylSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (x + 1) + (n : ℝ) ^ 2 * t =
      ((n : ℝ) * x + (n : ℝ) ^ 2 * t) + (n : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Periodicity of `Papers.arxiv_2103_05555.quadWeylSum` in the quadratic variable $t$ with period
$1$. -/
theorem quadWeylSum_periodic_right (N : ℕ) (x : ℝ) :
    Function.Periodic (fun t ↦ quadWeylSum N x t) 1 := fun t ↦ by
  simp only [quadWeylSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * x + (n : ℝ) ^ 2 * (t + 1) =
      ((n : ℝ) * x + (n : ℝ) ^ 2 * t) + ((n ^ 2 : ℕ) : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Joint continuity of $(x, t) \mapsto S(x, t)$ on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem continuous_quadWeylSum (N : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ quadWeylSum N p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ quadWeylSum N p.1 p.2) = fun p ↦
      ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * p.1 + (n : ℝ) ^ 2 * p.2) from
    funext fun p ↦ quadWeylSum_def N p.1 p.2]
  fun_prop

/-- Continuity of $x \mapsto S(x, t)$ for fixed $t \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_quadWeylSum_left (N : ℕ) (t : ℝ) :
    Continuous (fun x ↦ quadWeylSum N x t) :=
  (continuous_quadWeylSum N).comp (continuous_id.prodMk continuous_const)

/-- Continuity of $t \mapsto S(x, t)$ for fixed $x \in \mathbb{R}$. -/
@[fun_prop]
theorem continuous_quadWeylSum_right (N : ℕ) (x : ℝ) :
    Continuous (fun t ↦ quadWeylSum N x t) :=
  (continuous_quadWeylSum N).comp (continuous_const.prodMk continuous_id)

/-- Lipschitz bound in the $x$-variable: $|S(x, t) - S(x', t)| \le 2 \pi N^2 |x - x'|$. -/
theorem norm_quadWeylSum_sub_le (N : ℕ) (x x' t : ℝ) :
    ‖quadWeylSum N x t - quadWeylSum N x' t‖ ≤ 2 * Real.pi * (N : ℝ) ^ 2 * |x - x'| := by
  rw [quadWeylSum_def, quadWeylSum_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 N,
        ‖CircleMethod.stdExp ((n : ℝ) * x + (n : ℝ) ^ 2 * t) -
          CircleMethod.stdExp ((n : ℝ) * x' + (n : ℝ) ^ 2 * t)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, 2 * Real.pi * |(n : ℝ) * (x - x')| := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hdiff : (n : ℝ) * (x - x') =
            ((n : ℝ) * x + (n : ℝ) ^ 2 * t) - ((n : ℝ) * x' + (n : ℝ) ^ 2 * t) := by ring
        rw [hdiff]
        exact CircleMethod.norm_stdExp_sub_stdExp_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, 2 * Real.pi * ((N : ℝ) * |x - x'|) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
        have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
        gcongr
    _ = 2 * Real.pi * (N : ℝ) ^ 2 * |x - x'| := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- Maximal quadratic Weyl sum $\max_{0 \le t \le 1} |S(x, t)|$ over $t \in [0, 1]$. -/
noncomputable def quadWeylMax (N : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `Papers.arxiv_2103_05555.quadWeylMax`. -/
theorem quadWeylMax_def (N : ℕ) (x : ℝ) :
    quadWeylMax N x = sSup ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.Icc (0 : ℝ) 1) :=
  by rfl

/-- At $N = 0$, the maximal quadratic Weyl sum vanishes identically. -/
@[simp, grind =]
theorem quadWeylMax_zero (x : ℝ) : quadWeylMax 0 x = 0 := by
  have himg : (fun t : ℝ ↦ ‖quadWeylSum 0 x t‖) '' Set.Icc (0 : ℝ) 1 = {0} := by
    ext y
    simp
  rw [quadWeylMax_def, himg, csSup_singleton]

private lemma quadWeylMax_bddAbove (N : ℕ) (x : ℝ) :
    BddAbove ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.Icc (0 : ℝ) 1) :=
  ⟨N, fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_quadWeylSum_le N x t⟩

private lemma quadWeylMax_image_nonempty (N : ℕ) (x : ℝ) :
    ((fun t : ℝ ↦ ‖quadWeylSum N x t‖) '' Set.Icc (0 : ℝ) 1).Nonempty :=
  ⟨‖quadWeylSum N x 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- Upper bound `quadWeylMax N x ≤ N` from the triangle inequality. -/
theorem quadWeylMax_le (N : ℕ) (x : ℝ) : quadWeylMax N x ≤ N :=
  csSup_le (quadWeylMax_image_nonempty N x) fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_quadWeylSum_le N x t

/-- Pointwise dominance: `‖S(x, t)‖ ≤ quadWeylMax N x` for all `t ∈ [0, 1]`. -/
theorem norm_quadWeylSum_le_quadWeylMax {N : ℕ} {x t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖quadWeylSum N x t‖ ≤ quadWeylMax N x :=
  le_csSup (quadWeylMax_bddAbove N x) ⟨t, ht, rfl⟩

/-- Nonnegativity of `Papers.arxiv_2103_05555.quadWeylMax`. -/
theorem quadWeylMax_nonneg (N : ℕ) (x : ℝ) : 0 ≤ quadWeylMax N x :=
  (norm_nonneg _).trans (norm_quadWeylSum_le_quadWeylMax ⟨le_rfl, zero_le_one⟩)

/-- At $x = 0$, the maximal quadratic Weyl sum equals $N$. -/
@[simp, grind =]
theorem quadWeylMax_zero_point (N : ℕ) : quadWeylMax N 0 = N := by
  refine le_antisymm (quadWeylMax_le N 0) ?_
  calc (N : ℝ) = ‖(N : ℂ)‖ := by simp
    _ = ‖quadWeylSum N 0 0‖ := by rw [quadWeylSum_zero_right]
    _ ≤ quadWeylMax N 0 := norm_quadWeylSum_le_quadWeylMax ⟨le_rfl, zero_le_one⟩

/-- Attainment of the supremum: there exists $t \in [0, 1]$ with $|S(x, t)| =
\max_{0 \le s \le 1} |S(x, s)|$. -/
theorem exists_mem_Icc_norm_quadWeylSum_eq (N : ℕ) (x : ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖quadWeylSum N x t‖ = quadWeylMax N x := by
  obtain ⟨t, ht, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    ((continuous_quadWeylSum_right N x).norm.continuousOn)
  refine ⟨t, ht, le_antisymm (norm_quadWeylSum_le_quadWeylMax ht) ?_⟩
  exact csSup_le (quadWeylMax_image_nonempty N x) fun _ ⟨s, hs, hys⟩ ↦ hys ▸ ht_max hs

/-- Continuity of $x \mapsto \max_{0 \le t \le 1} |S(x, t)|$ (via Lipschitz continuity). -/
@[fun_prop]
theorem continuous_quadWeylMax (N : ℕ) : Continuous (quadWeylMax N) := by
  let K : ℝ := 2 * Real.pi * (N : ℝ) ^ 2
  have hK : 0 ≤ K := by positivity
  have hstep : ∀ x x' : ℝ, quadWeylMax N x - quadWeylMax N x' ≤ K * |x - x'| := by
    intro x x'
    have hsup : quadWeylMax N x ≤ quadWeylMax N x' + K * |x - x'| := by
      refine csSup_le (quadWeylMax_image_nonempty N x) fun _ ⟨t, ht, hyt⟩ ↦ ?_
      rw [← hyt]
      have htri : ‖quadWeylSum N x t‖ ≤
          ‖quadWeylSum N x' t‖ + ‖quadWeylSum N x t - quadWeylSum N x' t‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (quadWeylSum N x' t) (quadWeylSum N x t - quadWeylSum N x' t)
      have h1 := norm_quadWeylSum_le_quadWeylMax (N := N) (x := x') ht
      have h2 := norm_quadWeylSum_sub_le N x x' t
      linarith
    linarith
  have hLip : LipschitzWith ⟨K, hK⟩ (quadWeylMax N) := by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    rw [Real.dist_eq]
    change |quadWeylMax N x - quadWeylMax N x'| ≤ K * |x - x'|
    refine abs_le.mpr ⟨?_, hstep x x'⟩
    have hrev := hstep x' x
    rw [abs_sub_comm] at hrev
    linarith
  exact hLip.continuous

/-- The least $t \in [0, 1]$ attaining $|S(x, t)| = \max_{0 \le s \le 1} |S(x, s)|$. -/
noncomputable def maxPhaseTime (N : ℕ) (x : ℝ) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) 1 | ‖quadWeylSum N x t‖ = quadWeylMax N x}

/-- Definitional formula for `Papers.arxiv_2103_05555.maxPhaseTime`. -/
theorem maxPhaseTime_def (N : ℕ) (x : ℝ) :
    maxPhaseTime N x =
      sInf {t ∈ Set.Icc (0 : ℝ) 1 | ‖quadWeylSum N x t‖ = quadWeylMax N x} :=
  by rfl

private lemma maxPhaseTime_set_props (N : ℕ) (x : ℝ) :
    IsClosed {t ∈ Set.Icc (0 : ℝ) 1 | ‖quadWeylSum N x t‖ = quadWeylMax N x} ∧
      {t ∈ Set.Icc (0 : ℝ) 1 | ‖quadWeylSum N x t‖ = quadWeylMax N x}.Nonempty ∧
      BddBelow {t ∈ Set.Icc (0 : ℝ) 1 | ‖quadWeylSum N x t‖ = quadWeylMax N x} := by
  refine ⟨?_, exists_mem_Icc_norm_quadWeylSum_eq N x, ⟨0, fun t ht ↦ ht.1.1⟩⟩
  exact isClosed_Icc.inter (isClosed_eq (continuous_quadWeylSum_right N x).norm continuous_const)

/-- `Papers.arxiv_2103_05555.maxPhaseTime N x` lies in $[0, 1]$. -/
theorem maxPhaseTime_mem_Icc (N : ℕ) (x : ℝ) : maxPhaseTime N x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hc, hne, hbd⟩ := maxPhaseTime_set_props N x
  exact (hc.csInf_mem hne hbd).1

/-- `Papers.arxiv_2103_05555.maxPhaseTime N x` attains the maximal value $\max_{0 \le t \le 1}
|S(x, t)|$. -/
theorem norm_quadWeylSum_maxPhaseTime (N : ℕ) (x : ℝ) :
    ‖quadWeylSum N x (maxPhaseTime N x)‖ = quadWeylMax N x := by
  obtain ⟨hc, hne, hbd⟩ := maxPhaseTime_set_props N x
  exact (hc.csInf_mem hne hbd).2

/-- Minimality of `Papers.arxiv_2103_05555.maxPhaseTime N x` among maximizers in $[0, 1]$. -/
theorem maxPhaseTime_le_of_eq {N : ℕ} {x t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (heq : ‖quadWeylSum N x t‖ = quadWeylMax N x) : maxPhaseTime N x ≤ t :=
  csInf_le (maxPhaseTime_set_props N x).2.2 ⟨ht, heq⟩

/-! ### Maximal $L^p$ moment, modular sum, oscillatory integral, and exponents -/

/-- The $L^p$ maximal moment $M_p(N) = \int_0^1 \max_{0 \le t \le 1} |S(x, t)|^p \, dx$. -/
noncomputable def quadWeylMaxMoment (p : ℝ) (N : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, quadWeylMax N x ^ p

/-- Definitional formula for `Papers.arxiv_2103_05555.quadWeylMaxMoment`. -/
theorem quadWeylMaxMoment_def (p : ℝ) (N : ℕ) :
    quadWeylMaxMoment p N = ∫ x in (0 : ℝ)..1, quadWeylMax N x ^ p :=
  by rfl

/-- At $N = 0$ and $p > 0$, `Papers.arxiv_2103_05555.quadWeylMaxMoment p 0` vanishes. -/
@[simp, grind =]
theorem quadWeylMaxMoment_zero_right {p : ℝ} (hp : 0 < p) : quadWeylMaxMoment p 0 = 0 := by
  simp [quadWeylMaxMoment_def, Real.zero_rpow hp.ne']

/-- Continuity of $x \mapsto \max_{0 \le t \le 1} |S(x, t)|^p$ for $0 \le p$. -/
@[fun_prop]
theorem continuous_quadWeylMax_rpow {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    Continuous (fun x ↦ quadWeylMax N x ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [Real.rpow_zero]
    exact continuous_const
  · exact (continuous_quadWeylMax N).rpow continuous_const fun _ ↦ Or.inr hp_pos

/-- Interval integrability of $x \mapsto \max_{0 \le t \le 1} |S(x, t)|^p$ for $0 \le p$. -/
theorem intervalIntegrable_quadWeylMax_rpow {p : ℝ} (hp : 0 ≤ p) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ quadWeylMax N x ^ p) MeasureTheory.volume a b :=
  (continuous_quadWeylMax_rpow hp N).intervalIntegrable a b

/-- Nonnegativity of `Papers.arxiv_2103_05555.quadWeylMaxMoment`. -/
theorem quadWeylMaxMoment_nonneg (p : ℝ) (N : ℕ) : 0 ≤ quadWeylMaxMoment p N := by
  rw [quadWeylMaxMoment_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
    Real.rpow_nonneg (quadWeylMax_nonneg N x) p

/-- Trivial upper bound $M_p(N) \le N^p$ for $0 \le p$. -/
theorem quadWeylMaxMoment_le {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    quadWeylMaxMoment p N ≤ (N : ℝ) ^ p := by
  rw [quadWeylMaxMoment_def]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, quadWeylMax N x ^ p ≤ (N : ℝ) ^ p := fun x _ ↦
    Real.rpow_le_rpow (quadWeylMax_nonneg N x) (quadWeylMax_le N x) hp
  have hint := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_quadWeylMax_rpow hp N 0 1) intervalIntegrable_const hpt
  simpa using hint

/-- Complete quadratic modular sum $S(q, a_1, a_2) = \sum_{y=1}^q e((y a_1 + y^2 a_2)/q)$. -/
noncomputable def quadModSum (q : ℕ) (a₁ a₂ : ℤ) : ℂ :=
  ∑ y ∈ Finset.Icc 1 q,
    CircleMethod.stdExp (((y : ℝ) * (a₁ : ℝ) + (y : ℝ) ^ 2 * (a₂ : ℝ)) / q)

/-- Definitional formula for `Papers.arxiv_2103_05555.quadModSum`. -/
theorem quadModSum_def (q : ℕ) (a₁ a₂ : ℤ) :
    quadModSum q a₁ a₂ =
      ∑ y ∈ Finset.Icc 1 q,
        CircleMethod.stdExp (((y : ℝ) * (a₁ : ℝ) + (y : ℝ) ^ 2 * (a₂ : ℝ)) / q) :=
  by rfl

/-- At modulus $q = 0$, `Papers.arxiv_2103_05555.quadModSum 0 a₁ a₂` vanishes. -/
@[simp, grind =]
theorem quadModSum_zero (a₁ a₂ : ℤ) : quadModSum 0 a₁ a₂ = 0 := by
  simp [quadModSum_def]

/-- At modulus $q = 1$, `Papers.arxiv_2103_05555.quadModSum 1 a₁ a₂` equals $1$. -/
@[simp, grind =]
theorem quadModSum_one (a₁ a₂ : ℤ) : quadModSum 1 a₁ a₂ = 1 := by
  simp only [quadModSum_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul,
    one_pow, div_one]
  exact_mod_cast CircleMethod.stdExp_intCast (a₁ + a₂)

/-- Trivial triangle-inequality bound $|S(q, a_1, a_2)| \le q$. -/
theorem norm_quadModSum_le_nat (q : ℕ) (a₁ a₂ : ℤ) : ‖quadModSum q a₁ a₂‖ ≤ q := by
  rw [quadModSum_def]
  exact (norm_sum_le _ _).trans (by simp)

/-- Bridge between `Papers.arxiv_2103_05555.quadModSum q a₁ a₂` and `GaussSum.linQuadGaussSum a₂
a₁ q`. -/
theorem quadModSum_eq_linQuadGaussSum (q : ℕ) (a₁ a₂ : ℤ) :
    quadModSum q a₁ a₂ = GaussSum.linQuadGaussSum a₂ a₁ q := by
  rw [quadModSum_def, GaussSum.linQuadGaussSum_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [CircleMethod.stdExp_def]
  congr 1
  push_cast
  ring

/-- Quadratic oscillatory integral $I(\beta_1, \beta_2) =
\int_0^N e(\beta_1 \gamma + \beta_2 \gamma^2) \, d\gamma$. -/
noncomputable def quadOscIntegral (N : ℕ) (β₁ β₂ : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..N, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2)

/-- Definitional formula for `Papers.arxiv_2103_05555.quadOscIntegral`. -/
theorem quadOscIntegral_def (N : ℕ) (β₁ β₂ : ℝ) :
    quadOscIntegral N β₁ β₂ = ∫ γ in (0 : ℝ)..N, CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2) :=
  by rfl

/-- At $N = 0$, `Papers.arxiv_2103_05555.quadOscIntegral 0 β₁ β₂` vanishes. -/
@[simp, grind =]
theorem quadOscIntegral_zero_left (β₁ β₂ : ℝ) : quadOscIntegral 0 β₁ β₂ = 0 := by
  simp [quadOscIntegral_def]

/-- At $(\beta_1, \beta_2) = (0, 0)$, `Papers.arxiv_2103_05555.quadOscIntegral N 0 0` equals $N$.
-/
@[simp, grind =]
theorem quadOscIntegral_zero_right (N : ℕ) : quadOscIntegral N 0 0 = N := by
  simp [quadOscIntegral_def]

/-- Trivial triangle-inequality bound $|I(\beta_1, \beta_2)| \le N$. -/
theorem norm_quadOscIntegral_le_nat (N : ℕ) (β₁ β₂ : ℝ) :
    ‖quadOscIntegral N β₁ β₂‖ ≤ N := by
  rw [quadOscIntegral_def]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (N : ℝ))
    (C := 1) (f := fun γ ↦ CircleMethod.stdExp (β₁ * γ + β₂ * γ ^ 2))
    fun γ _ ↦ (CircleMethod.norm_stdExp _).le
  simpa [abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))] using h

/-- Polynomial growth exponent $a(p) = 3p/4$ ($1 \le p \le 4$) and $p - 1$ ($p > 4$). -/
noncomputable def upperExponent (p : ℝ) : ℝ :=
  if p ≤ 4 then 3 * p / 4 else p - 1

/-- Definitional formula for `Papers.arxiv_2103_05555.upperExponent`. -/
theorem upperExponent_def (p : ℝ) :
    upperExponent p = if p ≤ 4 then 3 * p / 4 else p - 1 :=
  by rfl

/-- Evaluation of `Papers.arxiv_2103_05555.upperExponent` for $p \le 4$. -/
@[simp, grind =]
theorem upperExponent_of_le {p : ℝ} (hp : p ≤ 4) : upperExponent p = 3 * p / 4 := by
  simp [upperExponent_def, hp]

/-- Evaluation of `Papers.arxiv_2103_05555.upperExponent` for $p > 4$. -/
@[simp, grind =]
theorem upperExponent_of_gt {p : ℝ} (hp : 4 < p) : upperExponent p = p - 1 := by
  simp [upperExponent_def, not_le.mpr hp]

/-- Lower bound `3 * p / 4 ≤ upperExponent p` for all $p \in \mathbb{R}$. -/
theorem three_mul_div_four_le_upperExponent (p : ℝ) : 3 * p / 4 ≤ upperExponent p := by
  rw [upperExponent_def]
  split_ifs with hp
  · exact le_rfl
  · linarith

/-- Nonnegativity of `Papers.arxiv_2103_05555.upperExponent p` for $p \ge 1$. -/
theorem upperExponent_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ upperExponent p := by
  linarith [three_mul_div_four_le_upperExponent p]

/-- Logarithmic exponent $b(p) = 1$ for $p = 4$ and $0$ otherwise. -/
noncomputable def logExponent (p : ℝ) : ℕ :=
  if p = 4 then 1 else 0

/-- Definitional formula for `Papers.arxiv_2103_05555.logExponent`. -/
theorem logExponent_def (p : ℝ) : logExponent p = if p = 4 then 1 else 0 :=
  by rfl

/-- At $p = 4$, `Papers.arxiv_2103_05555.logExponent 4 = 1`. -/
@[simp, grind =]
theorem logExponent_four : logExponent 4 = 1 := by
  simp [logExponent_def]

/-- For $p \ne 4$, `Papers.arxiv_2103_05555.logExponent p = 0`. -/
@[simp, grind =]
theorem logExponent_of_ne {p : ℝ} (hp : p ≠ 4) : logExponent p = 0 := by
  simp [logExponent_def, hp]

end Papers.arxiv_2103_05555
