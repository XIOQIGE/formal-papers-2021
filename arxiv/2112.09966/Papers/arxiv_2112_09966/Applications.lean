module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jovanović, Milanka Treml, "An
   application of a moment problem to completely monotonic functions", arXiv:2112.09966,
   https://arxiv.org/abs/2112.09966. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Papers.arxiv_2112_09966.MomentProblem
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Applications to Complete Monotonicity of Trigamma and `sinh` (`arXiv:2112.09966`, Section 3)

Formalization of Section 3 of Vladimir Jovanović and Milanka Treml,
*An application of a moment problem to completely monotonic functions* (`arXiv:2112.09966`,
`2021-12-18`, `main.tex`), answering two questions raised in Qi and
Agarwal (2019, p. 34) for general parameter `m > 0` as well as the explicit cases `m = 1` and
`m = 2`.

## Main declarations

- `Papers.arxiv_2112_09966.not_isCompletelyMonotoneOnIoi_polygamma_sub_sinh`: for every `m > 0`,
  the function `x ↦ ψ'(x + 1) - (1 / m) * sinh (m / (x + 1))` is not completely monotone on
  `(0, ∞)`.
- `Papers.arxiv_2112_09966.isCompletelyMonotoneOnIoi_sinh_sub_polygamma`: for every `m > 0`, the
  function `x ↦ (1 / m) * sinh (m / x) - ψ'(x + 1)` is completely monotone on `(0, ∞)`.
- `Papers.arxiv_2112_09966.not_isCompletelyMonotoneOnIoi_polygamma_one_add_one_sub_sinh_inv`:
  specialized negative answer for `ψ'(x + 1) - sinh (1 / (x + 1))` (`m = 1`).
- `Papers.arxiv_2112_09966.isCompletelyMonotoneOnIoi_half_sinh_two_div_sub_polygamma_one`:
  specialized positive answer for `(1 / 2) * sinh (2 / x) - ψ'(x + 1)` (`m = 2`).

## Source correspondence

- `main.tex`:
  - Section 3 (lines 203–227): `not_isCompletelyMonotoneOnIoi_polygamma_sub_sinh`.
  - Section 3 (lines 229–259): `isCompletelyMonotoneOnIoi_sinh_sub_polygamma`.
  - Section 1 / Section 3 Qi–Agarwal questions (lines 74–75, 201–202):
    `not_isCompletelyMonotoneOnIoi_polygamma_one_add_one_sub_sinh_inv` and
    `isCompletelyMonotoneOnIoi_half_sinh_two_div_sub_polygamma_one`.

## Formalization Notes

None in Section 3 (the Section 2 errata are recorded in `Papers/arxiv_2112_09966/MomentProblem.lean`
and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2112_09966

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal Nat NNReal Topology

private theorem integrableOn_pow_mul_exp_neg_mul_Ioi (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-(r * t))) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr)
    |>.congr_fun (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast])
      measurableSet_Ioi

private theorem integral_pow_mul_exp_neg_mul_Ioi (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ k * exp (-(r * t)) = (k ! : ℝ) / r ^ (k + 1) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div, inv_rpow hr.le,
    show r ^ ((k : ℝ) + 1) = r ^ (k + 1) by exact_mod_cast rpow_natCast r (k + 1)] at he
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * exp (-(r * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ (k : ℝ) * exp (-(r * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [rpow_natCast]
  rw [hcongr, he, div_eq_inv_mul]

/-- The Laplace inverse kernel of `x ↦ (1 / m) * sinh (m / x)`:
`S m t = ∑_{n=0}^∞ m^{2n} t^{2n} / ((2n)! (2n+1)!)`. -/
private def sinhLaplaceSeries (m t : ℝ) : ℝ :=
  ∑' n : ℕ, m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))

private theorem sinhLaplaceSeries_term_nonneg {m t : ℝ} (n : ℕ) :
    0 ≤ m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by
  have hm2 : 0 ≤ m ^ (2 * n) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg m) n
  have ht2 : 0 ≤ t ^ (2 * n) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg t) n
  positivity

private theorem summable_sinhLaplaceSeries_on_compact {m R : ℝ} (hm : 0 ≤ m) (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ m ^ (2 * n) * R ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by
  have h1 : Summable fun n : ℕ ↦ (m * R) ^ (2 * n) / ((2 * n)! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (m * R)).summable.comp_injective
      (fun a b h ↦ by omega)
  refine Summable.of_nonneg_of_le sinhLaplaceSeries_term_nonneg (fun n ↦ ?_) h1
  rw [← mul_pow]
  have hfac : (1 : ℝ) ≤ ((2 * n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfac2 : ((2 * n)! : ℝ) ≤ ((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ) :=
    le_mul_of_one_le_right (by positivity) hfac
  exact div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hm hR) _) (by positivity) hfac2

private theorem summable_sinhLaplaceSeries (m t : ℝ) :
    Summable fun n : ℕ ↦ m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by
  have h := summable_sinhLaplaceSeries_on_compact (m := |m|) (R := |t|)
    (abs_nonneg m) (abs_nonneg t)
  refine h.congr fun n ↦ ?_
  have hm2 : |m| ^ (2 * n) = m ^ (2 * n) := by rw [pow_mul, sq_abs, ← pow_mul]
  have ht2 : |t| ^ (2 * n) = t ^ (2 * n) := by rw [pow_mul, sq_abs, ← pow_mul]
  rw [hm2, ht2]

private theorem continuous_sinhLaplaceSeries (m : ℝ) : Continuous (sinhLaplaceSeries m) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀| + 1
  have hR : 0 ≤ R := by positivity
  have hcontOn : ContinuousOn (sinhLaplaceSeries m) (Metric.closedBall t₀ 1) := by
    refine continuousOn_tsum
      (u := fun n ↦ |m| ^ (2 * n) * R ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)))
      (fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
        m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))).continuousOn)
      (summable_sinhLaplaceSeries_on_compact (abs_nonneg m) hR) ?_
    intro n t ht
    have htn : |t| ≤ R := by
      have hd := Metric.mem_closedBall.mp ht
      rw [Real.dist_eq] at hd
      have htri := abs_sub_abs_le_abs_sub t t₀
      linarith
    have hm_eq : m ^ (2 * n) = |m| ^ (2 * n) := by rw [pow_mul, pow_mul, sq_abs]
    have ht_eq : t ^ (2 * n) = |t| ^ (2 * n) := by rw [pow_mul, pow_mul, sq_abs]
    rw [Real.norm_eq_abs, abs_of_nonneg (sinhLaplaceSeries_term_nonneg n), hm_eq, ht_eq]
    gcongr
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds t₀ one_pos)

private theorem one_le_sinhLaplaceSeries (m t : ℝ) : 1 ≤ sinhLaplaceSeries m t := by
  have hs := summable_sinhLaplaceSeries m t
  have hle := hs.le_tsum 0 (fun n _ ↦ sinhLaplaceSeries_term_nonneg n)
  simpa [sinhLaplaceSeries] using hle

private theorem sq_term_le_sinhLaplaceSeries (m t : ℝ) :
    m ^ 2 * t ^ 2 / 12 ≤ sinhLaplaceSeries m t := by
  have hs := summable_sinhLaplaceSeries m t
  have hle := hs.le_tsum 1 (fun n _ ↦ sinhLaplaceSeries_term_nonneg n)
  have hterm : m ^ (2 * 1) * t ^ (2 * 1) / (((2 * 1)! : ℝ) * ((2 * 1 + 1)! : ℝ)) =
      m ^ 2 * t ^ 2 / 12 := by
    norm_num [Nat.factorial]
  rw [hterm] at hle
  exact hle

private theorem cosh_le_exp {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  have hneg : exp (-x) ≤ exp x := exp_le_exp.mpr (by linarith)
  linarith

private theorem sinhLaplaceSeries_le_exp_mul_exp {m t ε : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hε : 0 < ε) :
    sinhLaplaceSeries m t ≤ exp (m / ε) * exp (ε * t) := by
  let a : ℕ → ℝ := fun n ↦ (m / ε) ^ (2 * n) / ((2 * n)! : ℝ)
  let b : ℕ → ℝ := fun n ↦ (ε * t) ^ (2 * n) / ((2 * n)! : ℝ)
  have ha_nn (n : ℕ) : 0 ≤ a n := by positivity
  have hb_nn (n : ℕ) : 0 ≤ b n := by positivity
  have ha_sum : HasSum a (cosh (m / ε)) := Real.hasSum_cosh (m / ε)
  have hb_sum : HasSum b (cosh (ε * t)) := Real.hasSum_cosh (ε * t)
  have h1_le : ∑' n : ℕ, a n ≤ exp (m / ε) := by
    rw [ha_sum.tsum_eq]
    exact cosh_le_exp (div_nonneg hm hε.le)
  have h2_le : ∑' n : ℕ, b n ≤ exp (ε * t) := by
    rw [hb_sum.tsum_eq]
    exact cosh_le_exp (mul_nonneg hε.le ht)
  have hterm (n : ℕ) :
      m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) ≤ a n * b n := by
    have heq : a n * b n = m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n)! : ℝ)) := by
      dsimp only [a, b]
      have hmul : (m / ε) ^ (2 * n) * (ε * t) ^ (2 * n) = m ^ (2 * n) * t ^ (2 * n) := by
        rw [← mul_pow, show m / ε * (ε * t) = m * t by field_simp, mul_pow]
      rw [div_mul_div_comm, hmul]
    rw [heq]
    have hfac : ((2 * n)! : ℝ) ≤ ((2 * n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hden : ((2 * n)! : ℝ) * ((2 * n)! : ℝ) ≤ ((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ) :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hpartial (s : Finset ℕ) :
      (∑ n ∈ s, m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) ≤
        exp (m / ε) * exp (ε * t) := by
    have h1 : (∑ n ∈ s, m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) ≤
        ∑ n ∈ s, a n * b n := Finset.sum_le_sum fun n _ ↦ hterm n
    have h2 : ∑ n ∈ s, a n * b n ≤ ∑ n ∈ s, a n * (∑ k ∈ s, b k) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ ↦ hb_nn k) hn) (ha_nn n)
    have h3 : (∑ n ∈ s, a n * (∑ k ∈ s, b k)) = (∑ n ∈ s, a n) * (∑ k ∈ s, b k) := by
      rw [← Finset.sum_mul]
    have hsa : ∑ n ∈ s, a n ≤ exp (m / ε) :=
      (ha_sum.summable.sum_le_tsum s (fun k _ ↦ ha_nn k)).trans h1_le
    have hsb : ∑ k ∈ s, b k ≤ exp (ε * t) :=
      (hb_sum.summable.sum_le_tsum s (fun k _ ↦ hb_nn k)).trans h2_le
    calc
      (∑ n ∈ s, m ^ (2 * n) * t ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)))
          ≤ (∑ n ∈ s, a n) * (∑ k ∈ s, b k) := (h1.trans h2).trans_eq h3
      _ ≤ exp (m / ε) * exp (ε * t) :=
          mul_le_mul hsa hsb (Finset.sum_nonneg fun k _ ↦ hb_nn k) (exp_pos _).le
  exact (summable_sinhLaplaceSeries m t).tsum_le_of_sum_le hpartial

private theorem integrableOn_sinhLaplaceSeries_mul_exp_Ioi {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ sinhLaplaceSeries m t * exp (-(r * t))) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (m / (r / 2)) * exp (-((r / 2) * t))) (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ exp (-((r / 2) * t))) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (half_pos hr)).congr_fun
        (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
    exact h0.const_mul (exp (m / (r / 2)))
  refine hexp.mono'
    ((continuous_sinhLaplaceSeries m).mul (by fun_prop)).measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
  have hS0 : 0 ≤ sinhLaplaceSeries m t := by linarith [one_le_sinhLaplaceSeries m t]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS0 (exp_pos _).le)]
  calc
    sinhLaplaceSeries m t * exp (-(r * t))
        ≤ (exp (m / (r / 2)) * exp ((r / 2) * t)) * exp (-(r * t)) :=
          mul_le_mul_of_nonneg_right (sinhLaplaceSeries_le_exp_mul_exp hm ht.le (half_pos hr))
            (exp_pos _).le
    _ = exp (m / (r / 2)) * exp (-((r / 2) * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring

private theorem integral_sinhLaplaceSeries_mul_exp_Ioi {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), sinhLaplaceSeries m t * exp (-(r * t)) = (1 / m) * sinh (m / r) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ sinhLaplaceSeries m t * exp (-(r * t)) :=
    ae_of_all _ fun t ↦ mul_nonneg (by linarith [one_le_sinhLaplaceSeries m t]) (exp_pos _).le
  have hint := integrableOn_sinhLaplaceSeries_mul_exp_Ioi hm.le hr
  have hlhs : ∫ t in Ioi (0 : ℝ), sinhLaplaceSeries m t * exp (-(r * t)) =
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (sinhLaplaceSeries m t * exp (-(r * t)))).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦
        mul_nonneg (by linarith [one_le_sinhLaplaceSeries m t]) (exp_pos _).le)]
  have hpoint (t : ℝ) :
      ENNReal.ofReal (sinhLaplaceSeries m t * exp (-(r * t))) =
        ∑' n : ℕ, ENNReal.ofReal
          ((m ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) *
            (t ^ (2 * n) * exp (-(r * t)))) := by
    have hs := (summable_sinhLaplaceSeries m t).hasSum.mul_right (exp (-(r * t)))
    have hs' : HasSum (fun n : ℕ ↦ (m ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) *
          (t ^ (2 * n) * exp (-(r * t))))
        (sinhLaplaceSeries m t * exp (-(r * t))) := by
      refine hs.congr_fun fun n ↦ ?_
      ring
    rw [← hs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ?_) hs'.summable]
    have ht2 : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) n
    positivity
  have hlint :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (sinhLaplaceSeries m t * exp (-(r * t))) =
        ∑' n : ℕ, ENNReal.ofReal ((m / r) ^ (2 * n + 1) / (m * ((2 * n + 1)! : ℝ))) := by
    simp_rw [hpoint]
    rw [lintegral_tsum fun n ↦ (by fun_prop : Measurable fun t : ℝ ↦
      ENNReal.ofReal ((m ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) *
        (t ^ (2 * n) * exp (-(r * t))))).aemeasurable]
    congr 1
    ext n
    have hterm_int : IntegrableOn (fun t : ℝ ↦
        (m ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) *
          (t ^ (2 * n) * exp (-(r * t)))) (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi (2 * n) hr).const_mul _
    have hterm_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦
        (m ^ (2 * n) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ))) *
          (t ^ (2 * n) * exp (-(r * t))) :=
      ae_of_all _ fun t ↦ by
        have ht2 : 0 ≤ t ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) n
        positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hterm_int hterm_nn, integral_const_mul,
      integral_pow_mul_exp_neg_mul_Ioi (2 * n) hr]
    congr 1
    have hfac : ((2 * n)! : ℝ) ≠ 0 := by positivity
    have hfac2 : ((2 * n + 1)! : ℝ) ≠ 0 := by positivity
    rw [div_pow, pow_succ m (2 * n), pow_succ r (2 * n)]
    field_simp
  have hsinh_sum : HasSum (fun n : ℕ ↦ (m / r) ^ (2 * n + 1) / (m * ((2 * n + 1)! : ℝ)))
      ((1 / m) * sinh (m / r)) := by
    have h := (Real.hasSum_sinh (m / r)).mul_left (1 / m)
    refine h.congr_fun fun n ↦ ?_
    ring
  rw [hlhs, hlint, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsinh_sum.summable,
    hsinh_sum.tsum_eq, ENNReal.toReal_ofReal
      (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr (div_pos hm hr).le))]

private def trigammaKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else t / (1 - exp (-t))

private theorem trigammaKernel_eq_one_div {t : ℝ} (ht : t ≠ 0) :
    trigammaKernel t = t / (1 - exp (-t)) := by
  simp [trigammaKernel, ht]

private theorem trigammaKernel_mul_exp_eq {t : ℝ} (ht : 0 < t) :
    trigammaKernel t * exp (-t) = t * exp (-t) / (1 - exp (-t)) := by
  rw [trigammaKernel_eq_one_div ht.ne', div_mul_eq_mul_div]

private theorem continuous_trigammaKernel : Continuous trigammaKernel := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hlim : Filter.Tendsto (fun u : ℝ ↦ u / (1 - exp (-u))) (𝓝[≠] 0) (nhds 1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - exp (-u)) 1 0 := by
        have h : HasDerivAt (fun u : ℝ ↦ exp (-u)) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h).congr_deriv (by ring)
      have hslope : Filter.Tendsto (fun u : ℝ ↦ (1 - exp (-u)) / u) (𝓝[≠] 0) (nhds 1) := by
        simpa [sub_zero, div_eq_inv_mul] using hd.tendsto_slope_zero
      have hinv := hslope.inv₀ one_ne_zero
      simp only [inv_one, inv_div] at hinv
      exact hinv
    have hcongr : trigammaKernel =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ u / (1 - exp (-u)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact trigammaKernel_eq_one_div hu
    have hlim' : Filter.Tendsto trigammaKernel (𝓝[≠] 0) (nhds 1) := hlim.congr' hcongr.symm
    rw [continuousAt_iff_punctured_nhds, show trigammaKernel 0 = 1 by simp [trigammaKernel]]
    exact hlim'
  · have hden : 1 - exp (-t) ≠ 0 := by
      intro h
      have he : exp (-t) = 1 := (sub_eq_zero.mp h).symm
      rw [exp_eq_one_iff] at he
      exact ht (neg_eq_zero.mp he)
    have hcont : ContinuousAt (fun u : ℝ ↦ u / (1 - exp (-u))) t :=
      continuousAt_id.div (continuousAt_const.sub (continuous_exp.comp continuous_neg).continuousAt)
        hden
    have hev : trigammaKernel =ᶠ[nhds t] fun u : ℝ ↦ u / (1 - exp (-u)) := by
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact trigammaKernel_eq_one_div hu
    exact hcont.congr hev.symm

private theorem trigammaKernel_le_two_mul {t : ℝ} (ht : 1 ≤ t) :
    trigammaKernel t ≤ 2 * t := by
  have hpos : 0 < t := zero_lt_one.trans_le ht
  rw [trigammaKernel_eq_one_div hpos.ne']
  have hexp : exp (-t) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
  have hhalf : 1 / 2 ≤ 1 - exp (-t) := by linarith [exp_neg_one_lt_half]
  calc
    t / (1 - exp (-t)) ≤ t / (1 / 2) := div_le_div_of_nonneg_left hpos.le (by norm_num) hhalf
    _ = 2 * t := by ring

private theorem trigammaKernel_mul_exp_le_one {t : ℝ} (ht : 0 ≤ t) :
    trigammaKernel t * exp (-t) ≤ 1 := by
  rcases ht.lt_or_eq with h | rfl
  · rw [trigammaKernel_mul_exp_eq h]
    have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
    have hle : t * exp (-t) ≤ 1 - exp (-t) := by
      have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_nonneg (-t))
      rw [← exp_add, add_neg_cancel, exp_zero, add_mul, one_mul] at h1
      linarith
    exact (div_le_one hden).mpr hle
  · simp [trigammaKernel]

private theorem polygamma_one_eq_integral_trigammaKernel {x : ℝ} (hx : 0 < x) :
    polygamma 1 x = ∫ t in Ioi (0 : ℝ), trigammaKernel t * exp (-x * t) := by
  have h := neg_one_pow_mul_polygamma_eq_integral (m := 1) le_rfl hx
  simp only [pow_one, one_mul, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [trigammaKernel_eq_one_div ht.ne', div_mul_eq_mul_div]

private theorem integrableOn_trigammaKernel_mul_exp_mul_exp_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ trigammaKernel t * exp (-t) * exp (-x * t)) (Ioi 0) :=
  (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl (by linarith : 0 < x + 1))
    |>.congr_fun (fun t (ht : 0 < t) ↦ by
      dsimp only
      rw [pow_one, trigammaKernel_eq_one_div ht.ne', div_mul_eq_mul_div, div_mul_eq_mul_div,
        mul_assoc, ← exp_add, show -(x + 1) * t = -t + -x * t by ring]) measurableSet_Ioi

/-- For every `m > 0`, the function `x ↦ ψ'(x + 1) - (1 / m) * sinh (m / (x + 1))` is not
completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_polygamma_sub_sinh {m : ℝ} (hm : 0 < m) :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi
        (fun x : ℝ ↦ polygamma 1 (x + 1) - (1 / m) * sinh (m / (x + 1))) := by
  intro hcm
  let ψ0 : ℝ → ℝ := fun t ↦ (trigammaKernel t - sinhLaplaceSeries m t) * exp (-t)
  have hψ0_cont : ContinuousOn ψ0 (Ici 0) :=
    ((continuous_trigammaKernel.sub (continuous_sinhLaplaceSeries m)).mul
      (continuous_exp.comp continuous_neg)).continuousOn
  have hψ0_int : IntegrableOn ψ0 (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ trigammaKernel t * exp (-t)) (Ioi 0) :=
      (integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 1) le_rfl one_pos).congr_fun
        (fun t (ht : 0 < t) ↦ by
          dsimp only
          rw [pow_one, neg_one_mul, trigammaKernel_mul_exp_eq ht]) measurableSet_Ioi
    have h2 : IntegrableOn (fun t : ℝ ↦ sinhLaplaceSeries m t * exp (-t)) (Ioi 0) :=
      (integrableOn_sinhLaplaceSeries_mul_exp_Ioi hm.le one_pos).congr_fun
        (fun t _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioi
    exact (h1.sub h2).congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply, ψ0]; ring) measurableSet_Ioi
  have h_eq (x : ℝ) (hx : 0 < x) :
      polygamma 1 (x + 1) - (1 / m) * sinh (m / (x + 1)) =
        ∫ t in Ioi (0 : ℝ), ψ0 t * exp (-x * t) := by
    have hx1 : 0 < x + 1 := by linarith
    have hpoly : polygamma 1 (x + 1) =
        ∫ t in Ioi (0 : ℝ), trigammaKernel t * exp (-t) * exp (-x * t) := by
      rw [polygamma_one_eq_integral_trigammaKernel hx1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    have hsinh : (1 / m) * sinh (m / (x + 1)) =
        ∫ t in Ioi (0 : ℝ), sinhLaplaceSeries m t * exp (-t) * exp (-x * t) := by
      rw [← integral_sinhLaplaceSeries_mul_exp_Ioi hm hx1]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    have hint1 := integrableOn_trigammaKernel_mul_exp_mul_exp_Ioi hx
    have hint2 : IntegrableOn (fun t : ℝ ↦ sinhLaplaceSeries m t * exp (-t) * exp (-x * t))
        (Ioi 0) :=
      (integrableOn_sinhLaplaceSeries_mul_exp_Ioi hm.le hx1).congr_fun
        (fun t _ ↦ by dsimp only; rw [mul_assoc, ← exp_add]; congr 2; ring) measurableSet_Ioi
    rw [hpoly, hsinh, ← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [ψ0]
    ring
  have hf_cm : TauCeti.IsCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), ψ0 t * exp (-x * t)) :=
    hcm.congr fun x (hx : 0 < x) ↦ (h_eq x hx).symm
  have hψ0_nonneg := nonneg_of_isCompletelyMonotoneOnIoi_laplaceIntegral
    hψ0_cont hψ0_int hf_cm
  let T : ℝ := max 1 (24 / m ^ 2 + 1)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hT_big : 24 / m ^ 2 < T := by
    have hlt : 24 / m ^ 2 < 24 / m ^ 2 + 1 := by linarith
    exact hlt.trans_le (le_max_right _ _)
  have hneg : ψ0 T < 0 := by
    have h1 : trigammaKernel T ≤ 2 * T := trigammaKernel_le_two_mul hT1
    have h2 : m ^ 2 * T ^ 2 / 12 ≤ sinhLaplaceSeries m T := sq_term_le_sinhLaplaceSeries m T
    have hlt : 2 * T < m ^ 2 * T ^ 2 / 12 := by
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      have hmul : 24 < m ^ 2 * T := (div_lt_iff₀' hm2).mp hT_big
      have hTpos : 0 < T := zero_lt_one.trans_le hT1
      nlinarith
    have hsub : trigammaKernel T - sinhLaplaceSeries m T < 0 := by linarith
    exact mul_neg_of_neg_of_pos hsub (exp_pos _)
  exact hneg.not_ge (hψ0_nonneg T hT0)

/-- For every `m > 0`, the function `x ↦ (1 / m) * sinh (m / x) - ψ'(x + 1)` is completely
monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_sinh_sub_polygamma {m : ℝ} (hm : 0 < m) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ (1 / m) * sinh (m / x) - polygamma 1 (x + 1)) := by
  let ψ0 : ℝ → ℝ := fun t ↦ sinhLaplaceSeries m t - trigammaKernel t * exp (-t)
  have hψ0_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ψ0 t := by
    dsimp only [ψ0]
    linarith [trigammaKernel_mul_exp_le_one ht, one_le_sinhLaplaceSeries m t]
  let ρ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (ψ0 t)
  let ν : Measure ℝ≥0 := ρ.map Real.toNNReal
  have hψ0_meas_real : Measurable ψ0 :=
    (continuous_sinhLaplaceSeries m).sub
      (continuous_trigammaKernel.mul (continuous_exp.comp continuous_neg))
      |>.measurable
  have hψ0_nn_meas : Measurable fun t : ℝ ↦ Real.toNNReal (ψ0 t) :=
    continuous_real_toNNReal.measurable.comp hψ0_meas_real
  have hρ_eq : ρ =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ (Real.toNNReal (ψ0 t) : ℝ≥0∞) := by
    ext s hs
    simp only [ρ, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun t _ ↦ ?_
    rfl
  have hint_t (x : ℝ) (hx : 0 < x) :
      IntegrableOn (fun t : ℝ ↦ ψ0 t * exp (-(x * t))) (Ioi 0) := by
    have h1 := integrableOn_sinhLaplaceSeries_mul_exp_Ioi hm.le hx
    have h2 : IntegrableOn (fun t : ℝ ↦ trigammaKernel t * exp (-t) * exp (-(x * t))) (Ioi 0) :=
      (integrableOn_trigammaKernel_mul_exp_mul_exp_Ioi hx).congr_fun
        (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
    exact (h1.sub h2).congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply, ψ0]; ring) measurableSet_Ioi
  have hint_nn (x : ℝ) (hx : 0 < x) :
      Integrable (fun p : ℝ≥0 ↦ exp (-(x * (p : ℝ)))) ν := by
    rw [integrable_map_measure (by fun_prop) continuous_real_toNNReal.aemeasurable,
      hρ_eq, integrable_withDensity_iff_integrable_coe_smul hψ0_nn_meas]
    refine (hint_t x hx).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, Real.coe_toNNReal t ht.le, Real.coe_toNNReal (ψ0 t) (hψ0_nonneg t ht.le),
      mul_comm]
  have heq_t (x : ℝ) (hx : 0 < x) :
      (1 / m) * sinh (m / x) - polygamma 1 (x + 1) = TauCeti.laplaceTransform ν x := by
    have h1 : (1 / m) * sinh (m / x) = ∫ t in Ioi (0 : ℝ), sinhLaplaceSeries m t * exp (-(x * t)) :=
      (integral_sinhLaplaceSeries_mul_exp_Ioi hm hx).symm
    have h2 : polygamma 1 (x + 1) =
        ∫ t in Ioi (0 : ℝ), trigammaKernel t * exp (-t) * exp (-(x * t)) := by
      rw [polygamma_one_eq_integral_trigammaKernel (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    have hint1 := integrableOn_sinhLaplaceSeries_mul_exp_Ioi hm.le hx
    have hint2 : IntegrableOn (fun t : ℝ ↦ trigammaKernel t * exp (-t) * exp (-(x * t))) (Ioi 0) :=
      (integrableOn_trigammaKernel_mul_exp_mul_exp_Ioi hx).congr_fun
        (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have h_sub : (1 / m) * sinh (m / x) - polygamma 1 (x + 1) =
        ∫ t in Ioi (0 : ℝ), ψ0 t * exp (-(x * t)) := by
      rw [h1, h2, ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [ψ0]
      ring
    have h_lap : TauCeti.laplaceTransform ν x = ∫ t in Ioi (0 : ℝ), ψ0 t * exp (-(x * t)) := by
      rw [TauCeti.laplaceTransform_apply, integral_map continuous_real_toNNReal.aemeasurable
        (by fun_prop), hρ_eq, integral_withDensity_eq_integral_smul hψ0_nn_meas]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal t ht.le,
        Real.coe_toNNReal (ψ0 t) (hψ0_nonneg t ht.le), mul_comm]
    rw [h_sub, h_lap]
  have hrep : TauCeti.RepresentsLaplaceOnIoi ν
      (fun x : ℝ ↦ (1 / m) * sinh (m / x) - polygamma 1 (x + 1)) :=
    TauCeti.representsLaplaceOnIoi_iff.mpr ⟨hint_nn, heq_t⟩
  exact hrep.isCompletelyMonotoneOnIoi

/-- The function `x ↦ ψ'(x + 1) - sinh (1 / (x + 1))` is not completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_polygamma_one_add_one_sub_sinh_inv :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi
        (fun x : ℝ ↦ polygamma 1 (x + 1) - sinh (1 / (x + 1))) := by
  simpa using not_isCompletelyMonotoneOnIoi_polygamma_sub_sinh (m := 1) one_pos

/-- The function `x ↦ (1 / 2) * sinh (2 / x) - ψ'(x + 1)` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_half_sinh_two_div_sub_polygamma_one :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ (1 / 2) * sinh (2 / x) - polygamma 1 (x + 1)) :=
  isCompletelyMonotoneOnIoi_sinh_sub_polygamma (m := 2) two_pos

end

end

end Papers.arxiv_2112_09966
