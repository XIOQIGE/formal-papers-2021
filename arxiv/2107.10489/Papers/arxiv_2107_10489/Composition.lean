module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, "On a discrete
   composition of the fractional integral and Caputo derivative", arXiv:2107.10489,
   https://arxiv.org/abs/2107.10489, DOI: https://doi.org/10.1016/j.cnsns.2021.106234. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10489.KernelAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Discrete Composition Theorem and Numerical Test Verifications

Proves the discrete composition theorem $J^\alpha \delta^\alpha y_n = y_n - y_0 + r_n$ with the
quantitative weighted remainder estimate
$$|r_n| \le C h^\beta \int_0^t (t - s)^{-\beta} |y'(s)|\,ds, \quad
\beta = \min(\alpha, 1 - \alpha),$$
for Łukasz Płociniczak's *On a discrete composition of the fractional integral and Caputo
derivative* (`arXiv:2107.10489`; *Commun. Nonlinear Sci. Numer. Simul.* **108** (2022), 106234),
together with formal verifications on the paper's benchmark functions (`main.tex:225-245`).

## Main declarations

* `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionConst`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionConst_pos`: explicit positive
  constant $C(\alpha) = \mathrm{kernelAsymConst}(\alpha) / (\Gamma(1+\alpha)\Gamma(2-\alpha))$.
* `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder_of_eq_integral`:
  generalized discrete composition remainder bound for arbitrary piecewise-absolutely-continuous
  observables satisfying $y(b) - y(a) = \int_a^b g(s)\,ds$.
* `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder_of_contDiffOn`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_tendsto`: discrete composition
  remainder estimates (Eq. (10) and Eq. (11)) under interior $C^1(0, T)$ regularity with
  $y \in C([0, T))$ and $y' \in L^1([0, t])$, plus $C^1([0, t])$ specialization and $n \to \infty$
  convergence.
* `Papers.arxiv_2107_10489.DiscreteFractional.fIntError_three_quarters_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_fIntError_three_quarters`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_cube_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_sin_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_abs_sub_half_le`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_sqrt_le`: quantitative
  bounds and convergence for `fIntError` at $\alpha = 3 / 4$ and `discreteCompositionResidue` at
  $t = 1, \alpha = 1 / 2$ on $s^3$, $\sin s$, $|s - 1 / 2|$, and $\sqrt{s}$.

## Source correspondence

* `main.tex` (`arXiv:2107.10489`):
  * Eq. (10), Eq. (11) (lines 92–104):
    `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_remainder_of_contDiffOn`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discrete_composition_tendsto`.
  * Eq. (32) (lines 225–230):
    `Papers.arxiv_2107_10489.DiscreteFractional.fIntError_three_quarters_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.tendsto_fIntError_three_quarters`.
  * Eq. (33) (lines 239–245):
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_cube_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_sin_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_abs_sub_half_le`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue_sqrt_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2107_10489.DiscreteFractional

/-! ### 1. Explicit Constant and Piecewise-Integral Composition Bound -/

/-- Explicit positive constant
$C(\alpha) := \frac{\mathrm{kernelAsymConst}(\alpha)}{\Gamma(1+\alpha)\Gamma(2-\alpha)}$
for the discrete composition remainder estimate (Eq. (11)). -/
noncomputable def discreteCompositionConst (α : ℝ) : ℝ :=
  kernelAsymConst α / (Real.Gamma (1 + α) * Real.Gamma (2 - α))

/-- Definitional unfolding of `DiscreteFractional.discreteCompositionConst`. -/
lemma discreteCompositionConst_def (α : ℝ) :
    discreteCompositionConst α =
      kernelAsymConst α / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) := rfl

/-- Positivity of `discreteCompositionConst α` for $\alpha \in (0, 1)$. -/
theorem discreteCompositionConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < discreteCompositionConst α := by
  rw [discreteCompositionConst_def]
  exact div_pos (kernelAsymConst_pos α)
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- **General discrete composition remainder bound** for any function
$y : \mathbb{R} \to \mathbb{R}$ satisfying $y(b) - y(a) = \int_a^b g(s)\,ds$ on subintervals of
$[0, t]$, with $g \in L^1([0, t])$ and $(t - s)^{-\beta} |g(s)| \in L^1([0, t])$, where
$\beta = \min(\alpha, 1 - \alpha)$. Covers smooth, piecewise-$C^1$, and singular-$L^1$-derivative
profiles simultaneously. -/
theorem discrete_composition_remainder_of_eq_integral {α t : ℝ} {y g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → y b - y a = ∫ s in a..b, g s)
    (hg : IntervalIntegrable g volume 0 t)
    (hg_wt : IntervalIntegrable (fun s ↦ (t - s) ^ (-min α (1 - α)) * |g s|) volume 0 t) :
    let h := t / (n : ℝ)
    let β := min α (1 - α)
    discreteCompositionResidue α h y n ≤
      discreteCompositionConst α * h ^ β * ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |g s| := by
  intro h β
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh_pos : 0 < h := div_pos ht0 hn_pos
  have hβ_pos : 0 < β := lt_min hα0 (sub_pos.mpr hα1)
  have hgrid_bd : ∀ j ≤ n, 0 ≤ gridPoint h j ∧ gridPoint h j ≤ t := fun j hj ↦ by
    rw [gridPoint_def]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, ?_⟩
    have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
    calc
      (j : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh_pos.le
      _ = t := mul_div_cancel₀ t hn_pos.ne'
  have hgrid_mono : ∀ j : ℕ, gridPoint h j ≤ gridPoint h (j + 1) := fun j ↦ by
    simp only [gridPoint_def, Nat.cast_add, Nat.cast_one]
    linarith [hh_pos]
  have hg_sub : ∀ j ∈ Finset.range n,
      IntervalIntegrable g volume (gridPoint h j) (gridPoint h (j + 1)) := fun j hj ↦ by
    have hjn : j < n := Finset.mem_range.mp hj
    have h0 := (hgrid_bd j hjn.le).1
    have h1 := (hgrid_bd (j + 1) hjn).2
    refine hg.mono_set ?_
    rw [uIcc_of_le (hgrid_mono j), uIcc_of_le ht0.le]
    exact Icc_subset_Icc h0 h1
  have hg_wt_sub : ∀ j ∈ Finset.range n,
      IntervalIntegrable (fun s ↦ (t - s) ^ (-β) * |g s|) volume
        (gridPoint h j) (gridPoint h (j + 1)) := fun j hj ↦ by
    have hjn : j < n := Finset.mem_range.mp hj
    have h0 := (hgrid_bd j hjn.le).1
    have h1 := (hgrid_bd (j + 1) hjn).2
    refine hg_wt.mono_set ?_
    rw [uIcc_of_le (hgrid_mono j), uIcc_of_le ht0.le]
    exact Icc_subset_Icc h0 h1
  have hterm : ∀ j ∈ Finset.range n,
      |(kernelConvSum α (n - j) / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1) *
          (y (gridPoint h (j + 1)) - y (gridPoint h j))| ≤
        discreteCompositionConst α * h ^ β *
          ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s| := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hnj : 1 ≤ n - j := by omega
    have hker := abs_kernelConvSum_div_gamma_sub_one_le hα0 hα1 hnj
    rw [← discreteCompositionConst_def] at hker
    have hle_j := hgrid_mono j
    have h0 := (hgrid_bd j hjn.le).1
    have h1 := (hgrid_bd (j + 1) hjn).2
    have hdiff_eq := hftc (gridPoint h j) (gridPoint h (j + 1)) h0 hle_j h1
    have hdiff_abs : |y (gridPoint h (j + 1)) - y (gridPoint h j)| ≤
        ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), |g s| := by
      rw [hdiff_eq]
      exact abs_integral_le_integral_abs hle_j
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast hnj
    have hsub_t : t - gridPoint h j = ((n - j : ℕ) : ℝ) * h := by
      rw [gridPoint_def, Nat.cast_sub hjn.le]
      have hnt : (n : ℝ) * h = t := mul_div_cancel₀ t hn_pos.ne'
      linarith [show ((n : ℝ) - j) * h = (n : ℝ) * h - j * h by ring]
    have hpow_int : ((n - j : ℕ) : ℝ) ^ (-β) *
          (∫ s in (gridPoint h j)..(gridPoint h (j + 1)), |g s|) ≤
        h ^ β * ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s| := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hle_j, intervalIntegral.integral_of_le hle_j,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle_j).mp
          ((hg_sub j hj).abs.const_mul _))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle_j).mp
          ((hg_wt_sub j hj).const_mul _))
        measurableSet_Ioo fun s hs ↦ ?_
      have hts_pos : 0 < t - s := sub_pos.mpr (lt_of_lt_of_le hs.2 h1)
      have hts_le : t - s ≤ ((n - j : ℕ) : ℝ) * h := by rw [← hsub_t]; linarith [hs.1]
      have hpow_le : (((n - j : ℕ) : ℝ) * h) ^ (-β) ≤ (t - s) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hts_pos hts_le (by linarith)
      have hmul_pow : ((n - j : ℕ) : ℝ) ^ (-β) = h ^ β * (((n - j : ℕ) : ℝ) * h) ^ (-β) := by
        rw [Real.mul_rpow hnj_pos.le hh_pos.le, Real.rpow_neg hh_pos.le,
          ← mul_assoc, mul_comm (h ^ β), mul_assoc, mul_inv_cancel₀
            (Real.rpow_pos_of_pos hh_pos _).ne', mul_one]
      have hle_pt : ((n - j : ℕ) : ℝ) ^ (-β) ≤ h ^ β * (t - s) ^ (-β) := by
        rw [hmul_pow]
        exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hh_pos.le _)
      calc
        ((n - j : ℕ) : ℝ) ^ (-β) * |g s|
          ≤ (h ^ β * (t - s) ^ (-β)) * |g s| := mul_le_mul_of_nonneg_right hle_pt (abs_nonneg _)
        _ = h ^ β * ((t - s) ^ (-β) * |g s|) := by ring
    have hc_pos := discreteCompositionConst_pos hα0 hα1
    rw [abs_mul]
    calc
      |kernelConvSum α (n - j) / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1| *
          |y (gridPoint h (j + 1)) - y (gridPoint h j)|
        ≤ (discreteCompositionConst α * ((n - j : ℕ) : ℝ) ^ (-β)) *
            ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), |g s| :=
          mul_le_mul hker hdiff_abs (abs_nonneg _) (by positivity)
      _ = discreteCompositionConst α * (((n - j : ℕ) : ℝ) ^ (-β) *
            ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), |g s|) := by ring
      _ ≤ discreteCompositionConst α *
            (h ^ β * ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s|) :=
          mul_le_mul_of_nonneg_left hpow_int hc_pos.le
      _ = discreteCompositionConst α * h ^ β *
            ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s| := by ring
  have hsum_int : (∑ j ∈ Finset.range n,
        ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s|) =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |g s| := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := gridPoint h)
      (f := fun s ↦ (t - s) ^ (-β) * |g s|) (μ := volume) fun j hj ↦
        hg_wt_sub j (Finset.mem_range.mpr hj)
    have h0 : gridPoint h 0 = 0 := gridPoint_zero h
    have hn_eq : gridPoint h n = t := by rw [gridPoint_def]; exact mul_div_cancel₀ t hn_pos.ne'
    rw [h0, hn_eq] at hsum
    exact hsum
  have hres_eq : discreteCompositionResidue α h y n =
      |discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n -
        (y (gridPoint h n) - y (gridPoint h 0))| := by
    rw [discreteCompositionResidue_def]
    congr 1; ring
  rw [hres_eq, discreteFracIntegral_discreteCaputoDeriv_sub_eq hh_pos]
  calc
    |∑ j ∈ Finset.range n,
        (kernelConvSum α (n - j) / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1) *
          (y (gridPoint h (j + 1)) - y (gridPoint h j))|
      ≤ ∑ j ∈ Finset.range n,
          |(kernelConvSum α (n - j) / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1) *
            (y (gridPoint h (j + 1)) - y (gridPoint h j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n,
          discreteCompositionConst α * h ^ β *
            ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s| :=
        Finset.sum_le_sum hterm
    _ = discreteCompositionConst α * h ^ β *
          ∑ j ∈ Finset.range n,
            ∫ s in (gridPoint h j)..(gridPoint h (j + 1)), (t - s) ^ (-β) * |g s| := by
        rw [← Finset.mul_sum]
    _ = discreteCompositionConst α * h ^ β * ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |g s| := by
        rw [hsum_int]

/-! ### 2. Main Discrete Composition Theorem (Eq. (10), Eq. (11)) -/

private lemma intervalIntegrable_sub_rpow_mul_abs_deriv {α t T : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (htT : t < T)
    (hy_diff : ContDiffOn ℝ 1 y (Ioo 0 T))
    (hy_int : IntervalIntegrable (deriv y) volume 0 t) :
    IntervalIntegrable (fun s ↦ (t - s) ^ (-min α (1 - α)) * |deriv y s|) volume 0 t := by
  let β : ℝ := min α (1 - α)
  have hβ_pos : 0 < β := lt_min hα0 (sub_pos.mpr hα1)
  have hβ_le : β ≤ 1 / 2 := by
    rcases le_total α (1 - α) with h | h
    · simp only [β, min_eq_left h]; linarith
    · simp only [β, min_eq_right h]; linarith
  have hc_left : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-β)) (uIcc (0 : ℝ) (t / 2)) := by
    rw [uIcc_of_le (by linarith)]
    exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.2])
  have hi_left : IntervalIntegrable (fun s ↦ (t - s) ^ (-β) * |deriv y s|) volume 0 (t / 2) := by
    have hsub : IntervalIntegrable (fun s ↦ |deriv y s|) volume 0 (t / 2) :=
      hy_int.abs.mono_set (by
        rw [uIcc_of_le (by linarith), uIcc_of_le ht0.le]
        exact Icc_subset_Icc_right (by linarith))
    exact hsub.continuousOn_mul hc_left
  have hi_right : IntervalIntegrable (fun s ↦ (t - s) ^ (-β) * |deriv y s|)
      volume (t / 2) t := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume 0 (t - t / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-β)) volume (t / 2) t := by
      have hs := (h0.comp_sub_left t).symm
      simpa only [sub_zero, sub_sub_cancel] using hs
    have hc_dy_within : ContinuousOn (derivWithin y (Ioo (0 : ℝ) T)) (Ioo (0 : ℝ) T) :=
      hy_diff.continuousOn_derivWithin (isOpen_Ioo (a := (0 : ℝ)) (b := T)).uniqueDiffOn le_rfl
    have hc_dy' : ContinuousOn (deriv y) (Icc (t / 2) t) := by
      have hsub : Icc (t / 2) t ⊆ Ioo 0 T := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hc_dy_within.mono hsub).congr fun s hs ↦
        (derivWithin_of_isOpen (isOpen_Ioo (a := (0 : ℝ)) (b := T)) (hsub hs)).symm
    have hc_dy : ContinuousOn (fun s ↦ |deriv y s|) (uIcc (t / 2) t) := by
      rw [uIcc_of_le (by linarith)]
      exact hc_dy'.abs
    exact hpow.mul_continuousOn hc_dy
  exact hi_left.trans hi_right

/-- **Quantitative discrete composition theorem (Eq. (10), Eq. (11))**:
for $\alpha \in (0, 1)$, $0 < t < T$, $y \in C([0, T)) \cap C^1(0, T)$ with
$y' \in L^1([0, t])$, and every $n \ge 1$ with step $h = t / n$, writing
$r_n := J^\alpha \delta^\alpha y_n - (y_n - y_0)$ gives
$$J^\alpha \delta^\alpha y_n = y_n - y_0 + r_n \quad\text{and}\quad
|r_n| \le \mathrm{discreteCompositionConst}(\alpha)\, h^\beta
\int_0^t (t - s)^{-\beta} |y'(s)|\,ds$$
with $\beta = \min(\alpha, 1 - \alpha)$. -/
theorem discrete_composition_remainder_le {α t T : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (htT : t < T)
    (hy_cont : ContinuousOn y (Ico 0 T)) (hy_diff : ContDiffOn ℝ 1 y (Ioo 0 T))
    (hy_int : IntervalIntegrable (deriv y) volume 0 t) {n : ℕ} (hn : 1 ≤ n) :
    let h := t / (n : ℝ)
    let β := min α (1 - α)
    let r := discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n -
      (y (gridPoint h n) - y (gridPoint h 0))
    discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n =
        y (gridPoint h n) - y (gridPoint h 0) + r ∧
      |r| ≤ discreteCompositionConst α * h ^ β *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |deriv y s| := by
  intro h β r
  refine ⟨by dsimp only [r]; ring, ?_⟩
  have hftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → y b - y a = ∫ s in a..b, deriv y s := by
    intro a b ha hab hbt
    have hcont : ContinuousOn y (Icc a b) :=
      hy_cont.mono (fun s hs ↦ ⟨ha.trans hs.1, (hs.2.trans hbt).trans_lt htT⟩)
    have hderiv : ∀ s ∈ Ioo a b, HasDerivAt y (deriv y s) s := fun s hs ↦
      ((hy_diff.differentiableOn one_ne_zero) s
        ⟨ha.trans_lt hs.1, (hs.2.trans_le hbt).trans htT⟩).differentiableAt
        ((isOpen_Ioo (a := (0 : ℝ)) (b := T)).mem_nhds
          ⟨ha.trans_lt hs.1, (hs.2.trans_le hbt).trans htT⟩) |>.hasDerivAt
    have hint : IntervalIntegrable (deriv y) volume a b :=
      hy_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le ht0.le]; exact Icc_subset_Icc ha hbt)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint).symm
  have hg_wt := intervalIntegrable_sub_rpow_mul_abs_deriv hα0 hα1 ht0 htT hy_diff hy_int
  have hbd := discrete_composition_remainder_of_eq_integral hα0 hα1 ht0 hn hftc hy_int hg_wt
  simpa only [discreteCompositionResidue_def, show ∀ x a b : ℝ, x - a + b = x - (a - b) by
    intros; ring] using hbd

/-- **Existential discrete composition remainder theorem (Eq. (10), Eq. (11))**: for $\alpha \in
(0, 1)$, $0 < t < T$, and
$y \in C([0, T)) \cap C^1(0, T)$ with $y' \in L^1([0, t])$, there exists a positive constant
$C > 0$ depending only on $\alpha$ such that for all $n \ge 1$ with $h = t / n$ and
$\beta = \min(\alpha, 1 - \alpha)$, writing $r_n := J^\alpha \delta^\alpha y_n - (y_n - y_0)$
gives $J^\alpha \delta^\alpha y_n = y_n - y_0 + r_n$ and
$|r_n| \le C h^\beta \int_0^t (t - s)^{-\beta} |y'(s)|\,ds$. -/
theorem discrete_composition_remainder {α t T : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (htT : t < T)
    (hy_cont : ContinuousOn y (Ico 0 T)) (hy_diff : ContDiffOn ℝ 1 y (Ioo 0 T))
    (hy_int : IntervalIntegrable (deriv y) volume 0 t) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      let h := t / (n : ℝ)
      let β := min α (1 - α)
      let r := discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n -
        (y (gridPoint h n) - y (gridPoint h 0))
      discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n =
          y (gridPoint h n) - y (gridPoint h 0) + r ∧
        |r| ≤ C * h ^ β * ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |deriv y s| :=
  ⟨discreteCompositionConst α, discreteCompositionConst_pos hα0 hα1, fun _ hn ↦
    discrete_composition_remainder_le hα0 hα1 ht0 htT hy_cont hy_diff hy_int hn⟩

/-- **Smooth specialization of the discrete composition theorem**: for $y \in C^1([0, t])$, the
discrete composition residue is bounded explicitly by
$\mathrm{discreteCompositionConst}(\alpha)\, h^\beta \int_0^t (t - s)^{-\beta} |y'(s)|\,ds$
for every $n \ge 1$. -/
theorem discrete_composition_remainder_of_contDiffOn {α t : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (hy : ContDiffOn ℝ 1 y (Icc 0 t))
    {n : ℕ} (hn : 1 ≤ n) :
    let h := t / (n : ℝ)
    let β := min α (1 - α)
    discreteCompositionResidue α h y n ≤
      discreteCompositionConst α * h ^ β * ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |deriv y s| := by
  intro h β
  have hβ_pos : 0 < β := lt_min hα0 (sub_pos.mpr hα1)
  have hβ_le : β ≤ 1 / 2 := by
    rcases le_total α (1 - α) with hlt | hlt
    · simp only [β, min_eq_left hlt]; linarith
    · simp only [β, min_eq_right hlt]; linarith
  have hc_within : ContinuousOn (derivWithin y (Icc 0 t)) (Icc 0 t) :=
    hy.continuousOn_derivWithin (uniqueDiffOn_Icc ht0) le_rfl
  have heq_within : ∀ s ∈ Ioo 0 t, deriv y s = derivWithin y (Icc 0 t) s := fun s hs ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
  have hftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      y b - y a = ∫ s in a..b, derivWithin y (Icc 0 t) s := by
    intro a b ha hab hbt
    have hsub := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hy.mono (Icc_subset_Icc ha hbt)) hab
    rw [← hsub, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    exact heq_within s ⟨ha.trans_lt hs.1, hs.2.trans_le hbt⟩
  have hg_int : IntervalIntegrable (derivWithin y (Icc 0 t)) volume 0 t :=
    hc_within.intervalIntegrable_of_Icc ht0.le
  have hg_wt : IntervalIntegrable
      (fun s ↦ (t - s) ^ (-β) * |derivWithin y (Icc 0 t) s|) volume 0 t := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-β)) volume 0 t := by
      simpa only [sub_zero, sub_self] using (h0.comp_sub_left t).symm
    exact hpow.mul_continuousOn (uIcc_of_le ht0.le ▸ hc_within.abs)
  have hbd := discrete_composition_remainder_of_eq_integral hα0 hα1 ht0 hn hftc hg_int hg_wt
  have hcongr : ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |derivWithin y (Icc 0 t) s| =
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |deriv y s| := by
    rw [intervalIntegral.integral_of_le ht0.le, intervalIntegral.integral_of_le ht0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [heq_within s hs]
  dsimp only at hbd
  rwa [hcongr] at hbd

/-- **Convergence of the discrete composition residue**: for $\alpha \in (0, 1)$, $0 < t < T$,
and $y \in C([0, T)) \cap C^1(0, T)$ with $y' \in L^1([0, t])$, the discrete composition residue
satisfies $\rho_n = |J^\alpha \delta^\alpha y_n - y_n + y_0| \to 0$ as $n \to \infty$ with
$h = t / n$. -/
theorem discrete_composition_tendsto {α t T : ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (htT : t < T)
    (hy_cont : ContinuousOn y (Ico 0 T)) (hy_diff : ContDiffOn ℝ 1 y (Ioo 0 T))
    (hy_int : IntervalIntegrable (deriv y) volume 0 t) :
    Tendsto (fun n : ℕ ↦ discreteCompositionResidue α (t / (n : ℝ)) y n) atTop (𝓝 0) := by
  let β : ℝ := min α (1 - α)
  let M : ℝ := discreteCompositionConst α * ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |deriv y s|
  have hβ_pos : 0 < β := lt_min hα0 (sub_pos.mpr hα1)
  have hM_nn : 0 ≤ M := by
    refine mul_nonneg (discreteCompositionConst_pos hα0 hα1).le ?_
    exact intervalIntegral.integral_nonneg ht0.le fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (abs_nonneg _)
  have hbound : ∀ᶠ n : ℕ in atTop,
      discreteCompositionResidue α (t / (n : ℝ)) y n ≤ M * (t / (n : ℝ)) ^ β := by
    rw [eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨_, hrem⟩ := discrete_composition_remainder_le hα0 hα1 ht0 htT hy_cont hy_diff hy_int hn
    have heq : discreteCompositionResidue α (t / (n : ℝ)) y n =
        |discreteFracIntegral α (t / (n : ℝ))
            (discreteCaputoDeriv α (t / (n : ℝ)) (fun k ↦ y (gridPoint (t / (n : ℝ)) k))) n -
          (y (gridPoint (t / (n : ℝ)) n) - y (gridPoint (t / (n : ℝ)) 0))| := by
      rw [discreteCompositionResidue_def]; congr 1; ring
    rw [heq]
    calc
      _ ≤ discreteCompositionConst α * (t / (n : ℝ)) ^ β *
            ∫ s in (0 : ℝ)..t, (t - s) ^ (-β) * |deriv y s| := hrem
      _ = M * (t / (n : ℝ)) ^ β := by dsimp only [M]; ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦ M * (t / (n : ℝ)) ^ β) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ t / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ β) (𝓝 0) (𝓝 ((0 : ℝ) ^ β)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hβ_pos.le).continuousAt.tendsto
    rw [Real.zero_rpow hβ_pos.ne'] at hrpow
    simpa only [Function.comp_def, mul_zero] using (hrpow.comp hdiv).const_mul M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound

/-! ### 3. Numerical Verifications and Benchmark Functions (`main.tex:225-245`) -/

/-- Quantitative error bound for the Euler–Maclaurin integral error `fIntError` at
$\alpha = 3 / 4$ (`main.tex:228-230`, Eq. (32)). -/
theorem fIntError_three_quarters_le {m : ℕ} (hm : 1 ≤ m) :
    fIntError (3 / 4) m ≤ 2 * mainIntegralConst (3 / 4) * (m : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbd := abs_mul_integral_emKernel_sub_gamma_le (α := 3 / 4) (by norm_num) (by norm_num) hm
  rw [← fIntError_def] at hbd
  have hpow1 : (m : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hpow2 : (m : ℝ) ^ (-(1 - (3 / 4 : ℝ))) = (m : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
  have hmc : 0 ≤ mainIntegralConst (3 / 4) := mainIntegralConst_nonneg _
  rw [hpow2] at hbd
  calc
    fIntError (3 / 4) m
      ≤ mainIntegralConst (3 / 4) * ((m : ℝ) ^ (-(3 / 4 : ℝ)) + (m : ℝ) ^ (-(1 / 4 : ℝ))) := hbd
    _ ≤ mainIntegralConst (3 / 4) * ((m : ℝ) ^ (-(1 / 4 : ℝ)) + (m : ℝ) ^ (-(1 / 4 : ℝ))) := by
        gcongr
    _ = 2 * mainIntegralConst (3 / 4) * (m : ℝ) ^ (-(1 / 4 : ℝ)) := by ring

/-- Convergence `fIntError (3 / 4) m → 0` as $m \to \infty$ (Eq. (32)). -/
theorem tendsto_fIntError_three_quarters :
    Tendsto (fIntError (3 / 4)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ ↦ 2 * mainIntegralConst (3 / 4) * (m : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * mainIntegralConst (3 / 4))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨1, fun _ hm ↦ fIntError_three_quarters_le hm⟩)

/-- Test function 1 (`main.tex:239`): quantitative $O(n^{-1/2})$ residue bound for $y(s) = s^3$ at
$t = 1, \alpha = 1 / 2$ for every $n \ge 1$. -/
theorem discreteCompositionResidue_cube_le {n : ℕ} (hn : 1 ≤ n) :
    discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) (fun s : ℝ ↦ s ^ 3) n ≤
      discreteCompositionConst (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |3 * s ^ 2| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ 3) (Icc 0 1) :=
    (contDiff_id.pow 3).contDiffOn
  have hbd := discrete_composition_remainder_of_contDiffOn (α := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) zero_lt_one hy hn
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ ↦ u ^ 3) s = 3 * s ^ 2 := fun s ↦ by
    simp [(hasDerivAt_pow 3 s).deriv]
  have hbeta : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
  have hpow : (1 / (n : ℝ)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  simp only [hbeta, hderiv, hpow] at hbd
  exact hbd

/-- Test function 2 (`main.tex:239`): quantitative $O(n^{-1/2})$ residue bound for
$y(s) = \sin s$ at $t = 1, \alpha = 1 / 2$ for every $n \ge 1$. -/
theorem discreteCompositionResidue_sin_le {n : ℕ} (hn : 1 ≤ n) :
    discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) Real.sin n ≤
      discreteCompositionConst (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |Real.cos s| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy : ContDiffOn ℝ 1 Real.sin (Icc 0 1) := Real.contDiff_sin.contDiffOn
  have hbd := discrete_composition_remainder_of_contDiffOn (α := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) zero_lt_one hy hn
  have hderiv : ∀ s : ℝ, deriv Real.sin s = Real.cos s := fun s ↦
    (Real.hasDerivAt_sin s).deriv
  have hbeta : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
  have hpow : (1 / (n : ℝ)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  simp only [hbeta, hderiv, hpow] at hbd
  exact hbd

/-- Test function 3 (`main.tex:239`, non-smooth): quantitative $O(n^{-1/2})$ residue bound for
$y(s) = |s - 1 / 2|$ at $t = 1, \alpha = 1 / 2$ for every $n \ge 1$. -/
theorem discreteCompositionResidue_abs_sub_half_le {n : ℕ} (hn : 1 ≤ n) :
    discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) (fun s : ℝ ↦ |s - 1 / 2|) n ≤
      2 * discreteCompositionConst (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let g : ℝ → ℝ := fun s ↦ if s < 1 / 2 then -1 else 1
  have hmeas : Measurable g :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hi_g_ab : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)).mono_fun
      hmeas.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by dsimp only [g]; split_ifs <;> norm_num)
  have hftc_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |b - 1 / 2| - |a - 1 / 2| = ∫ s in a..b, g s := by
    intro a b ha hab hb1
    have hg_left (u v : ℝ) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
        |v - 1 / 2| - |u - 1 / 2| = ∫ s in u..v, g s := by
      have hcongr : ∫ s in u..v, g s = ∫ _ in u..v, (-1 : ℝ) := by
        rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [g]
        split_ifs with h
        · rfl
        · exfalso; linarith [hs.2, hv]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
        abs_of_nonpos (by linarith : v - 1 / 2 ≤ 0),
        abs_of_nonpos (by linarith : u - 1 / 2 ≤ 0)]
      ring
    have hg_right (u v : ℝ) (hu : 1 / 2 ≤ u) (huv : u ≤ v) :
        |v - 1 / 2| - |u - 1 / 2| = ∫ s in u..v, g s := by
      have hcongr : ∫ s in u..v, g s = ∫ _ in u..v, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [g]
        split_ifs with h
        · exfalso; linarith [hs.1, hu]
        · rfl
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
        abs_of_nonneg (by linarith : 0 ≤ v - 1 / 2),
        abs_of_nonneg (by linarith : 0 ≤ u - 1 / 2)]
      ring
    rcases le_or_gt b (1 / 2) with hb_le | hb_gt
    · exact hg_left a b hab hb_le
    · rcases le_or_gt (1 / 2) a with ha_ge | ha_lt
      · exact hg_right a b ha_ge hab
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hi_g_ab a (1 / 2))
            (hi_g_ab (1 / 2) b),
          ← hg_left a (1 / 2) ha_lt.le le_rfl, ← hg_right (1 / 2) b le_rfl hb_gt.le]
        ring
  have hg_int : IntervalIntegrable g volume 0 1 := hi_g_ab 0 1
  have hwt : IntervalIntegrable (fun s ↦ (1 - s) ^ (-min (1 / 2 : ℝ) (1 - 1 / 2)) * |g s|)
      volume 0 1 := by
    rw [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num]
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpow : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa only [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
    refine hpow.congr fun s _ ↦ ?_
    have habs : |g s| = 1 := by dsimp only [g]; split_ifs <;> norm_num
    rw [habs, mul_one]
  have hbd := discrete_composition_remainder_of_eq_integral (α := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) zero_lt_one hn hftc_sub hg_int hwt
  have hbeta : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
  have hpow : (1 / (n : ℝ)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  have hint_val : ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |g s| = 2 := by
    have hcongr : ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |g s| =
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have habs : |g s| = 1 := by dsimp only [g]; split_ifs <;> norm_num
      rw [habs, mul_one]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1
      (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcongr, hcomp, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ))),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
    norm_num
  dsimp only at hbd
  rw [hbeta, hpow, hint_val] at hbd
  linarith

/-- Singular-derivative test function: quantitative $O(n^{-1/2})$ residue bound for
$y(s) = \sqrt{s}$ at $t = 1, \alpha = 1 / 2$ for every $n \ge 1$. -/
theorem discreteCompositionResidue_sqrt_le {n : ℕ} (hn : 1 ≤ n) :
    discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) Real.sqrt n ≤
      discreteCompositionConst (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |deriv Real.sqrt s| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hy_cont : ContinuousOn Real.sqrt (Ico 0 2) := Real.continuous_sqrt.continuousOn
  have hy_diff : ContDiffOn ℝ 1 Real.sqrt (Ioo 0 2) :=
    contDiffOn_id.sqrt fun _ hs ↦ hs.1.ne'
  have hy_int : IntervalIntegrable (deriv Real.sqrt) volume 0 1 := by
    have h0 : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (1 / 2)
    refine h0.congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
    rw [(Real.hasDerivAt_sqrt hs.1.ne').deriv, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
    ring
  obtain ⟨_, hbd⟩ := discrete_composition_remainder_le (α := 1 / 2) (t := 1) (T := 2)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num) hy_cont hy_diff hy_int hn
  have heq : discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) Real.sqrt n =
      |discreteFracIntegral (1 / 2) (1 / (n : ℝ))
          (discreteCaputoDeriv (1 / 2) (1 / (n : ℝ)) (fun k ↦ √(gridPoint (1 / (n : ℝ)) k))) n -
        (√(gridPoint (1 / (n : ℝ)) n) - √(gridPoint (1 / (n : ℝ)) 0))| := by
    rw [discreteCompositionResidue_def]; congr 1; ring
  have hbeta : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
  have hpow : (1 / (n : ℝ)) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  rw [heq]
  simpa only [hbeta, hpow] using hbd

/-- Convergence to $0$ of `discreteCompositionResidue (1 / 2) (1 / n) y n` as $n \to \infty$
for all four test functions $s^3$, $\sin s$, $|s - 1/2|$, and $\sqrt{s}$ (`main.tex:239-245`). -/
theorem tendsto_discreteCompositionResidue_benchmarks :
    Tendsto (fun n : ℕ ↦ discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) (fun s ↦ s ^ 3) n)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) Real.sin n)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) (fun s ↦ |s - 1 / 2|) n)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ discreteCompositionResidue (1 / 2) (1 / (n : ℝ)) Real.sqrt n)
        atTop (𝓝 0) := by
  have hzero (C : ℝ) : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul C
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hzero (discreteCompositionConst (1 / 2) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |3 * s ^ 2|))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun _ hn ↦ by
        simpa only [mul_right_comm] using discreteCompositionResidue_cube_le hn⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hzero (discreteCompositionConst (1 / 2) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |Real.cos s|))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun _ hn ↦ by
        simpa only [mul_right_comm] using discreteCompositionResidue_sin_le hn⟩)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hzero _)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun _ hn ↦ discreteCompositionResidue_abs_sub_half_le hn⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hzero (discreteCompositionConst (1 / 2) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ)) * |deriv Real.sqrt s|))
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun _ hn ↦ by
        simpa only [mul_right_comm] using discreteCompositionResidue_sqrt_le hn⟩)

end Papers.arxiv_2107_10489.DiscreteFractional
