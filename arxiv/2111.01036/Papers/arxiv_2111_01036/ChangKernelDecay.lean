module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreBasis
public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_01036.FredholmOperators
public import Papers.arxiv_2111_01036.KernelSmoothness
public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2111_01036.ImprovedDecay
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Chang's Kernel-Smoothness Decay Theorem and Reade's Lipschitz Singular-Value Rate

This module formalizes Chang's theorem on singular-value decay for Fredholm integral operators
with smoothness in the first variable (Lemma 3, `\label{lem:Allen}`), the $C^\infty$ rapid-decay
corollary, and Reade's $O(i^{-2})$ singular-value bound for the Lipschitz-kernel operator
$\widetilde{A}^* \widetilde{A}$ from Section 4 (`\label{sec:kernel}`, lines 701–723 and 786–792)
of Hofmann and Mathé (`arXiv:2111.01036v2`).

## Main declarations

- `Papers.arxiv_2111_01036.legendreIP_eq_of_hasDerivWithinAt_Icc`,
  `Papers.arxiv_2111_01036.legendreIP_integral_add_const`,
  `Papers.arxiv_2111_01036.tsum_legendreCoeff_sq_tail_le`: universal shifted Legendre
  integration-by-parts identities on $[0, 1]$ (including the antiderivative + constant case via
  Fubini) and the quadratic $\ell^2$-tail reduction.
- `Papers.arxiv_2111_01036.chang_singularValue_decay`,
  `Papers.arxiv_2111_01036.chang_singularValue_decay_of_contDiffOn`: Chang's theorem
  (**Lemma 3, `\label{lem:Allen}`**), proving
  $\sigma_i(G) = o((i + 1)^{-(l + 3/2)})$ under $l$-fold differentiability in $s$ and an $L^2$
  integral representation of $\partial_s^l k(s, t)$ (allowing arbitrary $V : \mathbb{R} \to
  \mathbb{R}$, covering in particular $V \in L^1(0, 1)$).
- `Papers.arxiv_2111_01036.singularValue_fredholmIntegralOp_rapid_decay_of_contDiffOn`:
  rapid decay $\sigma_i(G) = o((i + 1)^{-\eta})$ for every $\eta \in \mathbb{R}$ when
  $k \in C^\infty([0, 1]^2)$.
- `singularValue_adjoint_comp_multiplicationOp_rpow_comp_integrationOp_le`
  (in `Papers.arxiv_2111_01036`):
  Reade's $O((i + 1)^{-2})$ singular-value bound for $\widetilde{A}^* \widetilde{A}$ with
  $\widetilde{A} = B^{(M)} \circ J$ and multiplier $m(t) = t^\theta$ ($\theta > 0$).

## Source correspondence

- `HM-arxiv.tex`, Section 4 (`\label{sec:kernel}`, lines 701–723,
  786–792): Lemma 3 (`\label{lem:Allen}`, `\label{eq:H1}`, `\label{eq:Fredholmrates}`),
  $C^\infty$ corollary, and Reade's rate for $\widetilde{A}^* \widetilde{A}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01036

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real

section UnitMeasureHelpers

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma norm_l2Unit_sq_eq_intervalIntegral (x : L2Unit) :
    ‖x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (x t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, sq]

private lemma inner_l2Unit_eq_intervalIntegral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integrable_l2Unit_sq (x : L2Unit) :
    Integrable (fun t : ℝ ↦ (x t) ^ 2) unitMeasure :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)

private lemma integrable_uncurry_sq_of_memLp {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    Integrable (fun q : ℝ × ℝ ↦ (Function.uncurry k q) ^ 2) (unitMeasure.prod unitMeasure) :=
  (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).1 hk

private lemma memLp_swap {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    MemLp (Function.uncurry fun t s : ℝ ↦ k s t) 2 (unitMeasure.prod unitMeasure) := by
  have hmp := Measure.measurePreserving_swap (μ := unitMeasure) (ν := unitMeasure)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun t s : ℝ ↦ k s t)
      (unitMeasure.prod unitMeasure) :=
    hk.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  exact (memLp_two_iff_integrable_sq hmeas).2 (integrable_uncurry_sq_of_memLp hk).swap

private lemma ae_memLp_slice_snd {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (unitMeasure.prod unitMeasure)) :
    ∀ᵐ t ∂unitMeasure, MemLp (fun τ : ℝ ↦ g τ t) 2 unitMeasure := by
  have hg_swap := memLp_swap hg
  have hsq_swap := integrable_uncurry_sq_of_memLp hg_swap
  have hae_meas : ∀ᵐ t ∂unitMeasure, AEStronglyMeasurable (fun τ : ℝ ↦ g τ t) unitMeasure :=
    hg_swap.aestronglyMeasurable.prodMk_left
  filter_upwards [hae_meas, hsq_swap.prod_right_ae] with t ht_meas ht_int
  exact (memLp_two_iff_integrable_sq ht_meas).2 ht_int

private lemma legendreCoeff_eq_inner_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) (m : ℕ) :
    Polynomial.legendreCoeff f m = ⟪Polynomial.shiftedLegendreLp m, hf.toLp f⟫_ℝ := by
  rw [Polynomial.inner_shiftedLegendreLp_eq_legendreCoeff]
  exact Polynomial.legendreCoeff_congr_ae hf.coeFn_toLp.symm m

private lemma summable_legendreCoeff_sq_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    Summable fun m : ℕ ↦ (Polynomial.legendreCoeff f m) ^ 2 := by
  have h := (Polynomial.hasSum_sq_inner_shiftedLegendreLp (hf.toLp f)).summable
  exact h.congr fun m ↦ by rw [legendreCoeff_eq_inner_of_memLp hf m]

private lemma sum_range_add_eq_sum_Ico (f : ℕ → ℝ) (n K : ℕ) :
    ∑ m ∈ Finset.range K, f (n + m) = ∑ m ∈ Finset.Ico n (n + K), f m := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add f 0 K n, zero_add, add_comm K n]

private lemma sum_range_add_le_sum_range {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (N K : ℕ) :
    ∑ q ∈ Finset.range K, f (N + q) ≤ ∑ m ∈ Finset.range (N + K), f m := by
  rw [sum_range_add_eq_sum_Ico, ← Nat.Ico_zero_eq_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le N))
    fun _ _ _ ↦ hf _

end UnitMeasureHelpers

section UniversalLegendreIBP

private lemma hasDerivAt_legendre_diff_div (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ((Polynomial.legendre (k + 2)).eval (2 * s - 1) -
        (Polynomial.legendre k).eval (2 * s - 1)) / (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)))
      ((Polynomial.legendre (k + 1)).eval (2 * t - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  refine ((((Polynomial.legendre (k + 2)).hasDerivAt (2 * t - 1)).comp t hlin).sub
    (((Polynomial.legendre k).hasDerivAt (2 * t - 1)).comp t hlin)).div_const _ |>.congr_deriv ?_
  have hrel := congr_arg (Polynomial.eval (2 * t - 1))
    (Polynomial.derivative_legendre_succ_two_sub k)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hrel
  rw [show (Polynomial.derivative (Polynomial.legendre (k + 2))).eval (2 * t - 1) * 2 -
      (Polynomial.derivative (Polynomial.legendre k)).eval (2 * t - 1) * 2 =
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) * (Polynomial.legendre (k + 1)).eval (2 * t - 1) by
    push_cast; linarith, mul_div_cancel_left₀ _ (by positivity)]

private lemma legendre_diff_div_eval_zero (k : ℕ) :
    ((Polynomial.legendre (k + 2)).eval (2 * (0 : ℝ) - 1) -
      (Polynomial.legendre k).eval (2 * (0 : ℝ) - 1)) /
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) = 0 := by
  rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, Polynomial.legendre_eval_neg_one,
    Polynomial.legendre_eval_neg_one, pow_add]
  norm_num

private lemma legendre_diff_div_eval_one (k : ℕ) :
    ((Polynomial.legendre (k + 2)).eval (2 * (1 : ℝ) - 1) -
      (Polynomial.legendre k).eval (2 * (1 : ℝ) - 1)) /
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) = 0 := by
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, Polynomial.legendre_eval_one,
    Polynomial.legendre_eval_one]
  ring

/-- Universal Legendre integration-by-parts recurrence for a function differentiable within
`[0, 1]` with an interval-integrable derivative `f'`. -/
theorem legendreIP_eq_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Set.Icc (0 : ℝ) 1) s)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 1) {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.legendreIP f r =
      (Polynomial.legendreIP f' (r - 1) - Polynomial.legendreIP f' (r + 1)) /
        (2 * (2 * (r : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  let ψ : ℝ → ℝ := fun s ↦
    ((Polynomial.legendre (k + 2)).eval (2 * s - 1) - (Polynomial.legendre k).eval (2 * s - 1)) /
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ'_cont : Continuous fun s : ℝ ↦ (Polynomial.legendre (k + 1)).eval (2 * s - 1) := by
    fun_prop
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := fun s hs ↦ (hf s hs).continuousWithinAt
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (Polynomial.legendre (k + 1)).eval (2 * s - 1) * f s)
      MeasureTheory.volume 0 1 :=
    (hψ'_cont.continuousOn.mul hf_cont).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun s : ℝ ↦ ψ s * f' s) MeasureTheory.volume 0 1 :=
    hf'.continuousOn_mul hψ_cont.continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ ψ u * f u)
        ((Polynomial.legendre (k + 1)).eval (2 * s - 1) * f s + ψ s * f' s) s := by
    intro s hs
    have hfs : HasDerivAt f (f' s) s :=
      (hf s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact (hasDerivAt_legendre_diff_div k s).mul hfs
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hψ_cont.continuousOn.mul hf_cont) hderiv (h1.add h2)
  have hψ0 : ψ 0 = 0 := legendre_diff_div_eval_zero k
  have hψ1 : ψ 1 = 0 := legendre_diff_div_eval_one k
  rw [intervalIntegral.integral_add h1 h2] at hibp
  simp only [Pi.mul_apply, hψ1, hψ0, zero_mul, sub_self] at hibp
  have hip_f : Polynomial.legendreIP f (k + 1) =
      ∫ s in (0 : ℝ)..1, (Polynomial.legendre (k + 1)).eval (2 * s - 1) * f s := by
    rw [Polynomial.legendreIP_def]
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  have hip_f' : ∫ s in (0 : ℝ)..1, ψ s * f' s =
      (Polynomial.legendreIP f' (k + 2) - Polynomial.legendreIP f' k) /
        (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1)) := by
    have hsep : (fun s : ℝ ↦ ψ s * f' s) = fun s : ℝ ↦
        (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ *
          (f' s * (Polynomial.legendre (k + 2)).eval (2 * s - 1) -
            f' s * (Polynomial.legendre k).eval (2 * s - 1)) := by
      ext s; dsimp only [ψ]; ring
    rw [hsep, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (hf'.mul_continuousOn (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn)
        (hf'.mul_continuousOn (by fun_prop : Continuous fun s : ℝ ↦ _).continuousOn)]
    rw [← Polynomial.legendreIP_def, ← Polynomial.legendreIP_def, div_eq_inv_mul]
  rw [hip_f, show ∫ s in (0 : ℝ)..1, (Polynomial.legendre (k + 1)).eval (2 * s - 1) * f s =
      -(∫ s in (0 : ℝ)..1, ψ s * f' s) by linarith, hip_f', Nat.add_sub_cancel]
  ring

/-- Universal Legendre integration-by-parts identity for an antiderivative plus a constant
`s ↦ (∫ τ in 0..s, u τ) + c` when `u` is interval-integrable on `[0, 1]` and `1 ≤ r`. -/
theorem legendreIP_integral_add_const {u : ℝ → ℝ}
    (hu : IntervalIntegrable u MeasureTheory.volume 0 1) (c : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    Polynomial.legendreIP (fun s ↦ (∫ τ in (0 : ℝ)..s, u τ) + c) r =
      (Polynomial.legendreIP u (r - 1) - Polynomial.legendreIP u (r + 1)) /
        (2 * (2 * (r : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  let ψ : ℝ → ℝ := fun s ↦
    ((Polynomial.legendre (k + 2)).eval (2 * s - 1) - (Polynomial.legendre k).eval (2 * s - 1)) /
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))
  have hprim_cont : ContinuousOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, u τ) (Set.Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hu
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hP_cont : Continuous fun s : ℝ ↦ (Polynomial.legendre (k + 1)).eval (2 * s - 1) := by
    fun_prop
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ (∫ τ in (0 : ℝ)..s, u τ) * (Polynomial.legendre (k + 1)).eval (2 * s - 1))
      MeasureTheory.volume 0 1 :=
    (hprim_cont.mul hP_cont.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ c * (Polynomial.legendre (k + 1)).eval (2 * s - 1))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hP_cont).intervalIntegrable 0 1
  have hconst_zero :
      ∫ s in (0 : ℝ)..1, c * (Polynomial.legendre (k + 1)).eval (2 * s - 1) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_legendre_diff_div k s)
        (hP_cont.intervalIntegrable 0 1),
      legendre_diff_div_eval_one, legendre_diff_div_eval_zero, sub_self, mul_zero]
  have hsplit : Polynomial.legendreIP (fun s ↦ (∫ τ in (0 : ℝ)..s, u τ) + c) (k + 1) =
      ∫ s in (0 : ℝ)..1, (∫ τ in (0 : ℝ)..s, u τ) *
        (Polynomial.legendre (k + 1)).eval (2 * s - 1) := by
    rw [Polynomial.legendreIP_def,
      show (fun s : ℝ ↦ ((∫ τ in (0 : ℝ)..s, u τ) + c) *
          (Polynomial.legendre (k + 1)).eval (2 * s - 1)) =
        fun s : ℝ ↦ (∫ τ in (0 : ℝ)..s, u τ) * (Polynomial.legendre (k + 1)).eval (2 * s - 1) +
          c * (Polynomial.legendre (k + 1)).eval (2 * s - 1) by ext s; ring,
      intervalIntegral.integral_add hint1 hint2, hconst_zero, add_zero]
  rw [hsplit, intervalIntegral_eq_integral_unit]
  have hu_unit : Integrable u unitMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hu
  let u₀ : ℝ → ℝ := hu_unit.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := hu_unit.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu₀_ae : u =ᵐ[unitMeasure] u₀ := hu_unit.aestronglyMeasurable.ae_eq_mk
  have hu₀_int : Integrable u₀ unitMeasure := hu_unit.congr hu₀_ae
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let F : ℝ × ℝ → ℝ := S.indicator fun q ↦
    (Polynomial.legendre (k + 1)).eval (2 * q.1 - 1) * u₀ q.2
  have hF_int : Integrable F (unitMeasure.prod unitMeasure) := by
    have hdom := (integrable_const (μ := unitMeasure) (1 : ℝ)).mul_prod hu₀_int.norm
    have hmeas : AEStronglyMeasurable F (unitMeasure.prod unitMeasure) :=
      (((hP_cont.comp continuous_fst).measurable.mul
        (hu₀_meas.comp measurable_snd)).indicator hS).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae_box : ∀ᵐ q : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
        q ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    filter_upwards [hae_box] with q ⟨hq1, _⟩
    by_cases hqS : q ∈ S
    · simp only [F, Set.indicator_of_mem hqS, norm_mul, Real.norm_eq_abs, one_mul]
      have hbd : |(Polynomial.legendre (k + 1)).eval (2 * q.1 - 1)| ≤ 1 :=
        Polynomial.abs_legendre_eval_le_one (k + 1) ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
      exact mul_le_of_le_one_left (abs_nonneg _) hbd
    · simp [F, hqS]
  have houter : (fun s : ℝ ↦ (∫ τ in (0 : ℝ)..s, u τ) *
      (Polynomial.legendre (k + 1)).eval (2 * s - 1)) =ᵐ[unitMeasure]
      fun s : ℝ ↦ ∫ τ, F (s, τ) ∂unitMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans hs.2⟩
    have hu_eq : ∫ τ in (0 : ℝ)..s, u τ = ∫ τ in Set.Ioo (0 : ℝ) s, u₀ τ := by
      rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hu₀_ae)
    rw [hu_eq, mul_comm, ← integral_const_mul]
    have hsec : (fun τ : ℝ ↦ F (s, τ)) = (Set.Iio s).indicator fun τ : ℝ ↦
        (Polynomial.legendre (k + 1)).eval (2 * s - 1) * u₀ τ := by
      ext τ; by_cases hτs : τ < s <;> simp [F, S, Set.indicator, hτs]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio s = Set.Ioo (0 : ℝ) s := by
      ext τ; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; constructor
      · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hs.2⟩, h2⟩
    rw [hsec, setIntegral_indicator measurableSet_Iio, hinter]
  rw [integral_congr_ae houter, ← MeasureTheory.integral_prod F hF_int,
    MeasureTheory.integral_prod_symm F hF_int]
  have hinner : (fun τ : ℝ ↦ ∫ s, F (s, τ) ∂unitMeasure) =ᵐ[unitMeasure]
      fun τ : ℝ ↦ u τ * (-ψ τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu₀_ae] with τ hτ huτ
    have hsec : (fun s : ℝ ↦ F (s, τ)) = (Set.Ioi τ).indicator fun s : ℝ ↦
        (Polynomial.legendre (k + 1)).eval (2 * s - 1) * u₀ τ := by
      ext s; by_cases hts : τ < s <;> simp [F, S, Set.indicator, hts]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi τ = Set.Ioo τ 1 := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]; constructor
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hτ.1.trans h1, h2⟩, h1⟩
    rw [hsec, setIntegral_indicator measurableSet_Ioi, hinter, integral_mul_const,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_legendre_diff_div k s)
        (hP_cont.intervalIntegrable τ 1),
      legendre_diff_div_eval_one, ← huτ]
    change (0 - ψ τ) * u τ = u τ * (-ψ τ)
    ring
  rw [integral_congr_ae hinner, ← intervalIntegral_eq_integral_unit]
  have hsep : (fun τ : ℝ ↦ u τ * (-ψ τ)) = fun τ : ℝ ↦
      (2 * (2 * ((k + 1 : ℕ) : ℝ) + 1))⁻¹ *
        (u τ * (Polynomial.legendre k).eval (2 * τ - 1) -
          u τ * (Polynomial.legendre (k + 2)).eval (2 * τ - 1)) := by
    ext τ; dsimp only [ψ]; ring
  rw [hsep, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (hu.mul_continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ _).continuousOn)
      (hu.mul_continuousOn (by fun_prop : Continuous fun τ : ℝ ↦ _).continuousOn),
    ← Polynomial.legendreIP_def, ← Polynomial.legendreIP_def, Nat.add_sub_cancel]
  ring

/-- Universal $\ell^2$-tail reduction under the shifted Legendre integration-by-parts
recurrence: if `a r = (b (r - 1) - b (r + 1)) / (2 * (2 * r + 1))` for all `r ≥ n` (`n ≥ 1`),
and the weighted tail of `b` is square-summable, then the weighted tail of `a` is square-summable
with $\sum_{m=0}^\infty (2(n+m)+1) a_{n+m}^2 \le \frac{1}{4 n^2} \sum_{q=0}^\infty
(2(n-1+q)+1) b_{n-1+q}^2$. -/
theorem tsum_legendreCoeff_sq_tail_le {a b : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hab : ∀ r : ℕ, n ≤ r →
      a r = (b (r - 1) - b (r + 1)) / (2 * (2 * (r : ℝ) + 1)))
    (hsumm_b : Summable fun q : ℕ ↦
      (Real.sqrt (2 * ((n - 1 + q : ℕ) : ℝ) + 1) * b (n - 1 + q)) ^ 2) :
    Summable (fun m : ℕ ↦ (Real.sqrt (2 * ((n + m : ℕ) : ℝ) + 1) * a (n + m)) ^ 2) ∧
      ∑' m : ℕ, (Real.sqrt (2 * ((n + m : ℕ) : ℝ) + 1) * a (n + m)) ^ 2 ≤
        (4 * (n : ℝ) ^ 2)⁻¹ *
          ∑' q : ℕ, (Real.sqrt (2 * ((n - 1 + q : ℕ) : ℝ) + 1) * b (n - 1 + q)) ^ 2 := by
  let A : ℕ → ℝ := fun m ↦ Real.sqrt (2 * (m : ℝ) + 1) * a m
  let B : ℕ → ℝ := fun j ↦ Real.sqrt (2 * (j : ℝ) + 1) * b j
  have hfin : ∀ M : ℕ,
      ∑ m ∈ Finset.Ico n M, A m ^ 2 ≤
        (4 * (n : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.Ico (n - 1) (M + 1), B j ^ 2 := by
    intro M
    have hterm : ∀ m ∈ Finset.Ico n M,
        A m ^ 2 ≤
          B (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) +
            B (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
      intro m hm
      have hm_lo : n ≤ m := (Finset.mem_Ico.mp hm).1
      have hB_eq (k : ℕ) : b k = B k / Real.sqrt (2 * (k : ℝ) + 1) := by
        dsimp only [B]
        rw [mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (by positivity))]
      dsimp only [A]
      rw [hab m hm_lo, hB_eq (m - 1), hB_eq (m + 1)]
      set d0 : ℝ := 2 * (m : ℝ) + 1
      set d1 : ℝ := 2 * ((m - 1 : ℕ) : ℝ) + 1
      set d2 : ℝ := 2 * ((m + 1 : ℕ) : ℝ) + 1
      have hd0 : 0 < d0 := by positivity
      have hd1 : 0 < d1 := by positivity
      have hd2 : 0 < d2 := by positivity
      have h2ab : (B (m - 1) / Real.sqrt d1 - B (m + 1) / Real.sqrt d2) ^ 2 ≤
          2 * (B (m - 1) ^ 2 / d1 + B (m + 1) ^ 2 / d2) := by
        nlinarith [sq_nonneg (B (m - 1) / Real.sqrt d1 + B (m + 1) / Real.sqrt d2),
          show (B (m - 1) / Real.sqrt d1) ^ 2 = B (m - 1) ^ 2 / d1 by
            rw [div_pow, Real.sq_sqrt hd1.le],
          show (B (m + 1) / Real.sqrt d2) ^ 2 = B (m + 1) ^ 2 / d2 by
            rw [div_pow, Real.sq_sqrt hd2.le]]
      calc (Real.sqrt d0 * ((B (m - 1) / Real.sqrt d1 - B (m + 1) / Real.sqrt d2) / (2 * d0))) ^ 2
          = (B (m - 1) / Real.sqrt d1 - B (m + 1) / Real.sqrt d2) ^ 2 / (4 * d0) := by
              rw [mul_pow, div_pow, Real.sq_sqrt hd0.le]; field_simp [hd0.ne']; ring
        _ ≤ (2 * (B (m - 1) ^ 2 / d1 + B (m + 1) ^ 2 / d2)) / (4 * d0) :=
              div_le_div_of_nonneg_right h2ab (by positivity)
        _ = B (m - 1) ^ 2 / (2 * d0 * d1) + B (m + 1) ^ 2 / (2 * d0 * d2) := by
              field_simp [hd0.ne', hd1.ne', hd2.ne']; ring
    let w1 : ℕ → ℝ := fun j ↦ (2 * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1))⁻¹
    let w2 : ℕ → ℝ := fun j ↦
      if n + 1 ≤ j then (2 * (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))⁻¹ else 0
    have hshift_sum (σ : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ j ∈ Finset.Ico (n - 1) (M + 1), 0 ≤ w j)
        (hinj : Set.InjOn σ (Finset.Ico n M))
        (hsub : ∀ m ∈ Finset.Ico n M, σ m ∈ Finset.Ico (n - 1) (M + 1)) :
        ∑ m ∈ Finset.Ico n M, w (σ m) * B (σ m) ^ 2 ≤
          ∑ j ∈ Finset.Ico (n - 1) (M + 1), w j * B j ^ 2 := by
      rw [← Finset.sum_image (f := fun j ↦ w j * B j ^ 2) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j hj _ ↦
        mul_nonneg (hw j hj) (sq_nonneg _)
      rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
      exact hsub m hm
    have h1 :
        ∑ m ∈ Finset.Ico n M,
            B (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) ≤
          ∑ j ∈ Finset.Ico (n - 1) (M + 1), w1 j * B j ^ 2 := by
      have heq :
          ∑ m ∈ Finset.Ico n M,
              B (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) =
            ∑ m ∈ Finset.Ico n M, w1 (m - 1) * B (m - 1) ^ 2 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := hn.trans (Finset.mem_Ico.mp hm).1
        dsimp only [w1]; rw [Nat.cast_sub hm1, Nat.cast_one, div_eq_inv_mul]; congr 2; ring
      rw [heq]
      refine hshift_sum (· - 1) w1 (fun _ _ ↦ inv_nonneg.mpr (by positivity))
        (fun x hx y hy hxy ↦ ?_) (fun m hm ↦ ?_)
      · have hx1 : 1 ≤ x := hn.trans (Finset.mem_Ico.mp hx).1
        have hy1 : 1 ≤ y := hn.trans (Finset.mem_Ico.mp hy).1
        dsimp only at hxy; omega
      · rcases Finset.mem_Ico.mp hm with ⟨hm_lo, hm_hi⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h2 :
        ∑ m ∈ Finset.Ico n M,
            B (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) ≤
          ∑ j ∈ Finset.Ico (n - 1) (M + 1), w2 j * B j ^ 2 := by
      have heq :
          ∑ m ∈ Finset.Ico n M,
              B (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) =
            ∑ m ∈ Finset.Ico n M, w2 (m + 1) * B (m + 1) ^ 2 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lo : n ≤ m := (Finset.mem_Ico.mp hm).1
        dsimp only [w2]
        simp only [show n + 1 ≤ m + 1 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one,
          div_eq_inv_mul]
        congr 2; ring
      rw [heq]
      refine hshift_sum (· + 1) w2 (fun j _ ↦ ?_) (fun _ _ _ _ hxy ↦ by dsimp at hxy; omega)
        (fun m hm ↦ ?_)
      · dsimp only [w2]
        split_ifs with hj
        · have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
          exact inv_nonneg.mpr (by nlinarith)
        · exact le_rfl
      · rcases Finset.mem_Ico.mp hm with ⟨hm_lo, hm_hi⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hw_le : ∀ j ∈ Finset.Ico (n - 1) (M + 1),
        (w1 j + w2 j) * B j ^ 2 ≤ (4 * (n : ℝ) ^ 2)⁻¹ * B j ^ 2 := by
      intro j hj
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hj_lo : n - 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_ge_r : (n : ℝ) - 1 ≤ (j : ℝ) := by
        have : (n : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ j + 1)
        linarith
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [w1, w2]
      split_ifs with hj_hi
      · have hj_r : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_hi
        have ha1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
        have ha2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
        have ha3 : (0 : ℝ) < 2 * (j : ℝ) + 3 := by linarith
        have hcomb :
            (2 * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1))⁻¹ +
              (2 * (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))⁻¹ =
            ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 3))⁻¹ := by
          field_simp [ha1.ne', ha2.ne', ha3.ne']; ring
        rw [hcomb]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((j : ℝ) - (n : ℝ) - 1)])
      · rw [add_zero]
        exact inv_anti₀ (by nlinarith) (by nlinarith [sq_nonneg ((n : ℝ) - 1)])
    calc ∑ m ∈ Finset.Ico n M, A m ^ 2
        ≤ ∑ m ∈ Finset.Ico n M,
            (B (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) +
              B (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1))) :=
          Finset.sum_le_sum hterm
      _ = ∑ m ∈ Finset.Ico n M,
              B (m - 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m - 1 : ℕ) : ℝ) + 1)) +
            ∑ m ∈ Finset.Ico n M,
              B (m + 1) ^ 2 / (2 * (2 * (m : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) :=
          Finset.sum_add_distrib
      _ ≤ ∑ j ∈ Finset.Ico (n - 1) (M + 1), w1 j * B j ^ 2 +
            ∑ j ∈ Finset.Ico (n - 1) (M + 1), w2 j * B j ^ 2 := add_le_add h1 h2
      _ = ∑ j ∈ Finset.Ico (n - 1) (M + 1), (w1 j + w2 j) * B j ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.Ico (n - 1) (M + 1), (4 * (n : ℝ) ^ 2)⁻¹ * B j ^ 2 :=
          Finset.sum_le_sum hw_le
      _ = (4 * (n : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.Ico (n - 1) (M + 1), B j ^ 2 :=
          (Finset.mul_sum _ _ _).symm
  have hpart : ∀ K : ℕ,
      ∑ m ∈ Finset.range K, A (n + m) ^ 2 ≤
        (4 * (n : ℝ) ^ 2)⁻¹ * ∑' q : ℕ, B (n - 1 + q) ^ 2 := by
    intro K
    have hshift2 :
        ∑ j ∈ Finset.Ico (n - 1) (n + K + 1), B j ^ 2 =
          ∑ q ∈ Finset.range (K + 2), B (n - 1 + q) ^ 2 := by
      rw [sum_range_add_eq_sum_Ico (fun j ↦ B j ^ 2) (n - 1) (K + 2),
        show n - 1 + (K + 2) = n + K + 1 by omega]
    have hle_tsum :
        ∑ q ∈ Finset.range (K + 2), B (n - 1 + q) ^ 2 ≤ ∑' q : ℕ, B (n - 1 + q) ^ 2 :=
      hsumm_b.sum_le_tsum (Finset.range (K + 2)) fun _ _ ↦ sq_nonneg _
    rw [sum_range_add_eq_sum_Ico (fun m ↦ A m ^ 2) n K]
    refine (hfin (n + K)).trans ?_
    rw [hshift2]
    exact mul_le_mul_of_nonneg_left hle_tsum (by positivity)
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart⟩

end UniversalLegendreIBP

section ChangTheorem

private lemma adjoint_fredholmIntegralOp_eq_swap {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    ContinuousLinearMap.adjoint (fredholmIntegralOp k hk) =
      fredholmIntegralOp (fun t s : ℝ ↦ k s t) (memLp_swap hk) := by
  ext x : 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    inner_fredholmIntegralOp_eq_integral, inner_fredholmIntegralOp_eq_integral]
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ k q.1 q.2 * y q.2 * x q.1)
      (unitMeasure.prod unitMeasure) := by
    have hsq_k := integrable_uncurry_sq_of_memLp hk
    have hsq_xy : Integrable (fun q : ℝ × ℝ ↦ (x q.1) ^ 2 * (y q.2) ^ 2)
        (unitMeasure.prod unitMeasure) :=
      (integrable_l2Unit_sq x).mul_prod (integrable_l2Unit_sq y)
    have hdom := (hsq_k.add hsq_xy).div_const 2
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ k q.1 q.2 * y q.2 * x q.1)
        (unitMeasure.prod unitMeasure) :=
      (hk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable y).comp_snd)).mul
        ((Lp.aestronglyMeasurable x).comp_fst)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun q ↦ ?_)
    have h1 : 2 * (|k q.1 q.2| * |y q.2 * x q.1|) ≤
        (k q.1 q.2) ^ 2 + (y q.2 * x q.1) ^ 2 :=
      by nlinarith [sq_nonneg (|k q.1 q.2| - |y q.2 * x q.1|),
        sq_abs (k q.1 q.2), sq_abs (y q.2 * x q.1)]
    have h2 : (y q.2 * x q.1) ^ 2 = (x q.1) ^ 2 * (y q.2) ^ 2 := by ring
    have h3 : |k q.1 q.2| * |y q.2 * x q.1| = |k q.1 q.2| * |y q.2| * |x q.1| := by
      rw [abs_mul, mul_assoc]
    have h4 : ‖k q.1 q.2 * y q.2 * x q.1‖ = |k q.1 q.2| * |y q.2| * |x q.1| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h5 : ((fun q : ℝ × ℝ ↦ Function.uncurry k q ^ 2) +
        fun q : ℝ × ℝ ↦ x q.1 ^ 2 * y q.2 ^ 2) q / 2 =
        ((k q.1 q.2) ^ 2 + (x q.1) ^ 2 * (y q.2) ^ 2) / 2 := rfl
    linarith
  have hint_swap : Integrable (fun q : ℝ × ℝ ↦ (fun t s : ℝ ↦ k s t) q.1 q.2 * x q.2 * y q.1)
      (unitMeasure.prod unitMeasure) :=
    hint_prod.swap.congr (Filter.Eventually.of_forall fun q ↦ by
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]; ring)
  rw [MeasureTheory.integral_prod _ hint_prod, MeasureTheory.integral_prod_symm _ hint_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)

private lemma fredholm_swap_shiftedLegendreLp_ae {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (m : ℕ) :
    ∀ᵐ t ∂unitMeasure,
      fredholmIntegralOp (fun t s : ℝ ↦ k s t) (memLp_swap hk)
        (Polynomial.shiftedLegendreLp m) t = Polynomial.legendreCoeff (fun s ↦ k s t) m := by
  filter_upwards [fredholmIntegralOp_coeFn_ae (fun t s : ℝ ↦ k s t) (memLp_swap hk)
    (Polynomial.shiftedLegendreLp m)] with t ht
  rw [ht, Polynomial.legendreCoeff_def, intervalIntegral_eq_integral_unit,
    intervalIntegral_eq_integral_unit]
  exact integral_congr_ae ((Polynomial.shiftedLegendreLp_apply_ae m).mono fun s hs ↦ by
    dsimp only; rw [hs])

private lemma norm_adjoint_fredholm_shiftedLegendreLp_sq {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (m : ℕ) :
    ‖(ContinuousLinearMap.adjoint (fredholmIntegralOp k hk))
        (Polynomial.shiftedLegendreLp m)‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, (Polynomial.legendreCoeff (fun s ↦ k s t) m) ^ 2 := by
  have hcongr :
      (fun t : ℝ ↦ (fredholmIntegralOp (fun t s : ℝ ↦ k s t) (memLp_swap hk)
        (Polynomial.shiftedLegendreLp m) t) ^ 2) =ᵐ[unitMeasure]
      fun t : ℝ ↦ (Polynomial.legendreCoeff (fun s ↦ k s t) m) ^ 2 :=
    (fredholm_swap_shiftedLegendreLp_ae hk m).mono fun t ht ↦ by dsimp only; rw [ht]
  rw [adjoint_fredholmIntegralOp_eq_swap hk, norm_l2Unit_sq_eq_intervalIntegral,
    intervalIntegral_eq_integral_unit, integral_congr_ae hcongr,
    ← intervalIntegral_eq_integral_unit]

private lemma integrable_legendreCoeff_kernel_sq {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (m : ℕ) :
    Integrable (fun t : ℝ ↦ (Polynomial.legendreCoeff (fun s ↦ k s t) m) ^ 2) unitMeasure :=
  (integrable_l2Unit_sq (fredholmIntegralOp (fun t s : ℝ ↦ k s t) (memLp_swap hk)
    (Polynomial.shiftedLegendreLp m))).congr
    ((fredholm_swap_shiftedLegendreLp_ae hk m).mono fun t ht ↦ by dsimp only; rw [ht])

private lemma summable_norm_adjoint_fredholm_shiftedLegendreLp_sq {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    Summable fun m : ℕ ↦
      ‖(ContinuousLinearMap.adjoint (fredholmIntegralOp k hk))
        (Polynomial.shiftedLegendreLp m)‖ ^ 2 := by
  let I : ℝ := ∫ q : ℝ × ℝ, (Function.uncurry k q) ^ 2 ∂(unitMeasure.prod unitMeasure)
  refine summable_of_sum_range_le (c := I) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hsum_eq :
      ∑ m ∈ Finset.range N,
          ‖(ContinuousLinearMap.adjoint (fredholmIntegralOp k hk))
            (Polynomial.shiftedLegendreLp m)‖ ^ 2 =
        ∫ t, ∑ m ∈ Finset.range N,
          (Polynomial.legendreCoeff (fun s ↦ k s t) m) ^ 2 ∂unitMeasure := by
    simp_rw [norm_adjoint_fredholm_shiftedLegendreLp_sq hk, intervalIntegral_eq_integral_unit]
    rw [integral_finsetSum (Finset.range N) fun m _ ↦ integrable_legendreCoeff_kernel_sq hk m]
  have hsum_int :
      Integrable (fun t : ℝ ↦ ∑ m ∈ Finset.range N,
        (Polynomial.legendreCoeff (fun s ↦ k s t) m) ^ 2) unitMeasure :=
    integrable_finsetSum (Finset.range N) fun m _ ↦ integrable_legendreCoeff_kernel_sq hk m
  have hdom_int : Integrable (fun t : ℝ ↦ ∫ s, (k s t) ^ 2 ∂unitMeasure) unitMeasure :=
    (integrable_uncurry_sq_of_memLp (memLp_swap hk)).integral_prod_left
  have hpt : ∀ᵐ t ∂unitMeasure,
      ∑ m ∈ Finset.range N, (Polynomial.legendreCoeff (fun s ↦ k s t) m) ^ 2 ≤
        ∫ s, (k s t) ^ 2 ∂unitMeasure := by
    filter_upwards [ae_memLp_slice_snd hk] with t ht
    rw [← intervalIntegral_eq_integral_unit]
    exact Polynomial.sum_legendreCoeff_sq_le_integral_sq
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (ht.integrable one_le_two))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((memLp_two_iff_integrable_sq ht.aestronglyMeasurable).1 ht)) N
  rw [hsum_eq]
  exact (integral_mono_ae hsum_int hdom_int hpt).trans_eq
    (MeasureTheory.integral_prod_symm _ (integrable_uncurry_sq_of_memLp hk)).symm

private lemma tsum_singularValue_sq_tail_le_tsum_legendreCoeff {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (n : ℕ) :
    ∑' i : ℕ, ((fredholmIntegralOp k hk).singularValue (n + i) : ℝ) ^ 2 ≤
      ∑' m : ℕ, ∫ t in (0 : ℝ)..1, (Polynomial.legendreCoeff (fun s ↦ k s t) (n + m)) ^ 2 := by
  let G := fredholmIntegralOp k hk
  let P : L2Unit →L[ℝ] L2Unit := ContinuousLinearMap.id ℝ L2Unit - Polynomial.legendreProjL n
  let T : L2Unit →L[ℝ] L2Unit := (ContinuousLinearMap.adjoint G).comp P
  let b : HilbertBasis ℕ ℝ L2Unit := Polynomial.shiftedLegendreHilbertBasis
  have htail :=
    tsum_singularValue_sq_tail_le_hilbertSchmidtNorm_sq (ContinuousLinearMap.adjoint G) n
  have hsv :
      (∑' i : ℕ, ((ContinuousLinearMap.adjoint G).singularValue (n + i) : ℝ) ^ 2) =
        ∑' i : ℕ, (G.singularValue (n + i) : ℝ) ^ 2 :=
    tsum_congr fun i ↦ by rw [ContinuousLinearMap.singularValue_adjoint]
  rw [hsv] at htail
  refine htail.trans_eq ?_
  have hP_lt : ∀ j < n, P (b j) = 0 := fun j hj ↦ by
    simp [P, b, Polynomial.legendreProjL_eq_self_of_mem
      (Polynomial.shiftedLegendreLp_mem_legendreSubspace hj), sub_self]
  have hP_ge : ∀ m : ℕ, P (b (n + m)) = Polynomial.shiftedLegendreLp (n + m) := by
    intro m
    have hproj : Polynomial.legendreProjL n (Polynomial.shiftedLegendreLp (n + m)) = 0 := by
      rw [Polynomial.legendreProjL_apply_eq_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < n := Finset.mem_range.1 hr
      have horth :
          ⟪Polynomial.shiftedLegendreLp r, Polynomial.shiftedLegendreLp (n + m)⟫_ℝ = 0 := by
        rw [Polynomial.inner_shiftedLegendreLp]; simp [show r ≠ n + m by omega]
      rw [Polynomial.shiftedLegendreHilbertBasis_apply, horth, zero_smul]
    simp [P, b, hproj]
  have hsplit : (∑' j : ℕ, ‖T (b j)‖ₑ ^ 2) = ∑' m : ℕ, ‖T (b (n + m))‖ₑ ^ 2 := by
    have hN : Tendsto (fun m : ℕ ↦ n + m) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b₀ ↦ ⟨b₀, fun m hm ↦ by omega⟩
    rw [ENNReal.tsum_eq_iSup_nat' hN, ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun m ↦ ?_
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦ ?_, zero_add]
    have hj0 : T (b j) = 0 := by simp [T, hP_lt j (Finset.mem_range.1 hj)]
    simp [hj0]
  have hsumm_tail : Summable fun m : ℕ ↦
      ‖(ContinuousLinearMap.adjoint G) (Polynomial.shiftedLegendreLp (n + m))‖ ^ 2 :=
    (summable_norm_adjoint_fredholm_shiftedLegendreLp_sq hk).comp_injective
      (add_right_injective n)
  rw [T.sq_hilbertSchmidtNorm b, T.hilbertSchmidtEnergy_def b, hsplit]
  have hterm : ∀ m : ℕ,
      ‖T (b (n + m))‖ₑ ^ 2 =
        ENNReal.ofReal
          (‖(ContinuousLinearMap.adjoint G) (Polynomial.shiftedLegendreLp (n + m))‖ ^ 2) := by
    intro m
    have hTm : T (b (n + m)) =
        (ContinuousLinearMap.adjoint G) (Polynomial.shiftedLegendreLp (n + m)) :=
      congrArg (ContinuousLinearMap.adjoint G) (hP_ge m)
    rw [hTm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm_tail,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact tsum_congr fun m ↦ norm_adjoint_fredholm_shiftedLegendreLp_sq hk (n + m)

private lemma iterated_legendreCoeff_sq_tail_le_aux (l : ℕ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ)
    (hg : MemLp g 2 unitMeasure)
    (hderiv : ∀ j < l, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f j) (f (j + 1) s) (Set.Icc (0 : ℝ) 1) s)
    (hlast : ∀ s ∈ Set.Icc (0 : ℝ) 1, f l s = (∫ τ in (0 : ℝ)..s, g τ) + c) :
    ∀ d ≤ l, ∀ N : ℕ, d + 2 ≤ N →
      Summable (fun m : ℕ ↦ (Polynomial.legendreCoeff (f (l - d)) (N + m)) ^ 2) ∧
        ∑' m : ℕ, (Polynomial.legendreCoeff (f (l - d)) (N + m)) ^ 2 ≤
          (∏ i ∈ Finset.range (d + 1), (4 * ((N - i : ℕ) : ℝ) ^ 2)⁻¹) *
            ∑' q : ℕ, (Polynomial.legendreCoeff g (N - (d + 1) + q)) ^ 2 := by
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hg.integrable one_le_two)
  have hsumm_g_all := summable_legendreCoeff_sq_of_memLp hg
  intro d
  induction d with
  | zero =>
    intro _ N hN
    simp only [Nat.sub_zero, Nat.zero_add, Finset.prod_range_one]
    have hae : f l =ᵐ[unitMeasure] fun s : ℝ ↦ (∫ τ in (0 : ℝ)..s, g τ) + c :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hlast s (Ioo_subset_Icc_self hs)
    have hrec : ∀ r : ℕ, N ≤ r →
        Polynomial.legendreIP (f l) r =
          (Polynomial.legendreIP g (r - 1) - Polynomial.legendreIP g (r + 1)) /
            (2 * (2 * (r : ℝ) + 1)) := fun r hr ↦ by
      rw [Polynomial.legendreIP_congr_ae hae r]
      exact legendreIP_integral_add_const hg_int c (by omega)
    have hsumm_g_tail : Summable fun q : ℕ ↦
        (Real.sqrt (2 * ((N - 1 + q : ℕ) : ℝ) + 1) *
          Polynomial.legendreIP g (N - 1 + q)) ^ 2 := by
      have hshift := hsumm_g_all.comp_injective (add_left_injective (N - 1))
      refine hshift.congr fun q ↦ ?_
      dsimp only [Function.comp_apply]
      rw [add_comm q (N - 1), Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP]
    have hres := tsum_legendreCoeff_sq_tail_le (n := N) (by omega) hrec hsumm_g_tail
    simp_rw [← Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP] at hres
    exact hres
  | succ d ih =>
    intro hd1 N hN
    have hd_le : d ≤ l := by omega
    have hN1 : d + 2 ≤ N - 1 := by omega
    have ih_res := ih hd_le (N - 1) hN1
    let r : ℕ := l - (d + 1)
    have hr_lt : r < l := by omega
    have hr_succ : r + 1 = l - d := by omega
    have hf_succ_cont : ContinuousOn (f (r + 1)) (Set.Icc (0 : ℝ) 1) := by
      by_cases hrl : r + 1 < l
      · exact fun s hs ↦ (hderiv (r + 1) hrl s hs).continuousWithinAt
      · rw [show r + 1 = l by omega]
        have hprim : ContinuousOn (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, g τ) (Set.Icc (0 : ℝ) 1) := by
          have h := intervalIntegral.continuousOn_primitive_interval' hg_int
            (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
          rwa [Set.uIcc_of_le zero_le_one] at h
        exact (hprim.add continuousOn_const).congr fun s hs ↦ hlast s hs
    have hf_succ_int : IntervalIntegrable (f (r + 1)) MeasureTheory.volume 0 1 :=
      hf_succ_cont.intervalIntegrable_of_Icc zero_le_one
    have hrec : ∀ m : ℕ, N ≤ m →
        Polynomial.legendreIP (f r) m =
          (Polynomial.legendreIP (f (r + 1)) (m - 1) -
            Polynomial.legendreIP (f (r + 1)) (m + 1)) / (2 * (2 * (m : ℝ) + 1)) :=
      fun m hm ↦ legendreIP_eq_of_hasDerivWithinAt_Icc (hderiv r hr_lt) hf_succ_int (by omega)
    have hsumm_tail : Summable fun q : ℕ ↦
        (Real.sqrt (2 * ((N - 1 + q : ℕ) : ℝ) + 1) *
          Polynomial.legendreIP (f (r + 1)) (N - 1 + q)) ^ 2 :=
      ih_res.1.congr fun q ↦ by rw [hr_succ, ← Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP]
    have hstep := tsum_legendreCoeff_sq_tail_le (n := N) (by omega) hrec hsumm_tail
    simp_rw [← Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP, hr_succ] at hstep
    refine ⟨hstep.1, (hstep.2.trans (mul_le_mul_of_nonneg_left ih_res.2 (by positivity))).trans_eq
      ?_⟩
    rw [← mul_assoc, Finset.prod_range_succ' (fun i ↦ (4 * ((N - i : ℕ) : ℝ) ^ 2)⁻¹) (d + 1),
      Nat.sub_zero, mul_comm (∏ i ∈ Finset.range (d + 1), _)]
    congr 2
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [show N - (i + 1) = N - 1 - i by omega]
    · rw [show N - 1 - (d + 1) = N - (d + 1 + 1) by omega]

private lemma iterated_legendreCoeff_sq_tail_le {k g : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {t : ℝ}
    (l_nat : ℕ) (hg_t : MemLp (fun τ : ℝ ↦ g τ t) 2 unitMeasure)
    (hk_t :
      (∀ j < l_nat, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt
          (fun u ↦ iteratedDerivWithin j (fun u ↦ k u t) (Set.Icc 0 1) u)
          (iteratedDerivWithin (j + 1) (fun u ↦ k u t) (Set.Icc 0 1) s)
          (Set.Icc 0 1) s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin l_nat (fun u ↦ k u t) (Set.Icc 0 1) s =
          (∫ τ in (0 : ℝ)..s, g τ t) + V t)
    {n : ℕ} (hn : 2 * (l_nat + 2) ≤ n) :
    ∑' m : ℕ, (Polynomial.legendreCoeff (fun s ↦ k s t) (n + m)) ^ 2 ≤
      ((n : ℝ) ^ 2)⁻¹ ^ (l_nat + 1) *
        ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (n - (l_nat + 1) + q)) ^ 2 := by
  let f : ℕ → ℝ → ℝ := fun j s ↦ iteratedDerivWithin j (fun u ↦ k u t) (Set.Icc 0 1) s
  have hres := iterated_legendreCoeff_sq_tail_le_aux l_nat f (fun τ ↦ g τ t) (V t) hg_t
    hk_t.1 hk_t.2 l_nat le_rfl n (by omega)
  have hf0 : (fun s : ℝ ↦ k s t) = f (l_nat - l_nat) := by
    ext s; simp [f, iteratedDerivWithin_zero]
  rw [hf0]
  refine hres.2.trans (mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hprod : ∏ i ∈ Finset.range (l_nat + 1), (4 * ((n - i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ∏ _i ∈ Finset.range (l_nat + 1), ((n : ℝ) ^ 2)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hi_le : i ≤ l_nat := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hni : (n : ℝ) / 2 ≤ ((n - i : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - i))
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine inv_anti₀ (by positivity) ?_
    calc (n : ℝ) ^ 2 = 4 * ((n : ℝ) / 2) ^ 2 := by ring
      _ ≤ 4 * ((n - i : ℕ) : ℝ) ^ 2 := by gcongr
  exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_range])

private lemma tsum_legendreCoeff_sq_tail_le_integral {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure)
    (N : ℕ) :
    ∑' q : ℕ, (Polynomial.legendreCoeff f (N + q)) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, (f τ) ^ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) fun K ↦ ?_
  refine (sum_range_add_le_sum_range (fun _ ↦ sq_nonneg _) N K).trans ?_
  exact Polynomial.sum_legendreCoeff_sq_le_integral_sq
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hf.integrable one_le_two))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf)) (N + K)

private lemma aestronglyMeasurable_legendreCoeff_tail_sum {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (unitMeasure.prod unitMeasure)) (N : ℕ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (N + q)) ^ 2)
      unitMeasure := by
  have hg_swap := memLp_swap hg
  have hterm : ∀ m : ℕ,
      AEStronglyMeasurable (fun t : ℝ ↦ (Polynomial.legendreCoeff (fun τ ↦ g τ t) m) ^ 2)
        unitMeasure := by
    intro m
    have hprod : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ g q.2 q.1 * Polynomial.shiftedLegendreOrthonormal m q.2)
        (unitMeasure.prod unitMeasure) :=
      hg_swap.aestronglyMeasurable.mul
        ((Polynomial.continuous_shiftedLegendreOrthonormal m).aestronglyMeasurable.comp_snd)
    have hmeas_coeff : AEStronglyMeasurable
        (fun t : ℝ ↦ Polynomial.legendreCoeff (fun τ ↦ g τ t) m) unitMeasure :=
      hprod.integral_prod_right'.congr (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [Polynomial.legendreCoeff_def, intervalIntegral_eq_integral_unit])
    exact hmeas_coeff.pow 2
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun q _ ↦ hterm (N + q)) ?_
  filter_upwards [ae_memLp_slice_snd hg] with t ht
  exact ((summable_legendreCoeff_sq_of_memLp ht).comp_injective
    (add_right_injective N)).hasSum.tendsto_sum_nat

private lemma tendsto_integral_legendreCoeff_tail {g : ℝ → ℝ → ℝ}
    (hg : MemLp (Function.uncurry g) 2 (unitMeasure.prod unitMeasure)) :
    Tendsto
      (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1,
        ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (N + q)) ^ 2)
      atTop (𝓝 0) := by
  let R : ℕ → ℝ → ℝ := fun N t ↦
    ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (N + q)) ^ 2
  let bound : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..1, (g τ t) ^ 2
  have hsq_swap := integrable_uncurry_sq_of_memLp (memLp_swap hg)
  have hbound_int : Integrable bound unitMeasure := by
    simp only [bound, intervalIntegral_eq_integral_unit]
    exact hsq_swap.integral_prod_left
  have hbound : ∀ N : ℕ, ∀ᵐ t ∂unitMeasure, ‖R N t‖ ≤ bound t := fun N ↦ by
    filter_upwards [ae_memLp_slice_snd hg] with t ht
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact tsum_legendreCoeff_sq_tail_le_integral ht N
  have hlim : ∀ᵐ t ∂unitMeasure, Tendsto (fun N : ℕ ↦ R N t) atTop (𝓝 0) := by
    filter_upwards [ae_memLp_slice_snd hg] with t ht
    have hsumm := summable_legendreCoeff_sq_of_memLp ht
    have heq : (fun N : ℕ ↦ R N t) = fun N : ℕ ↦
        (∑' m : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) m) ^ 2) -
          ∑ m ∈ Finset.range N, (Polynomial.legendreCoeff (fun τ ↦ g τ t) m) ^ 2 := by
      ext N
      have hsub := hsumm.sum_add_tsum_nat_add N
      have hcomm : ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (N + q)) ^ 2 =
          ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (q + N)) ^ 2 :=
        tsum_congr fun q ↦ by rw [Nat.add_comm]
      linarith
    rw [heq]
    have htend := (tendsto_const_nhds
      (x := ∑' m : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) m) ^ 2)).sub
        hsumm.hasSum.tendsto_sum_nat
    rwa [sub_self] at htend
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence bound
    (aestronglyMeasurable_legendreCoeff_tail_sum hg) hbound_int hbound hlim
  simpa only [integral_zero, intervalIntegral_eq_integral_unit] using hdct

/-- **Lemma 3 (`\label{lem:Allen}`, Chang's theorem)**: if $k \in L^2((0, 1)^2)$ has $l$
derivatives in $s$ on $[0, 1]$ for a.e. $t \in (0, 1)$ with
$\partial_s^l k(s, t) = \int_0^s g(\tau, t)\,d\tau + V(t)$ for some $g \in L^2((0, 1)^2)$ and
$V : \mathbb{R} \to \mathbb{R}$ (arbitrary, covering in particular $V \in L^1(0, 1)$), then the
singular values of the Fredholm integral operator $G_k$ satisfy
$\sigma_i(G_k) = o((i + 1)^{-(l + 3/2)})$ as $i \to \infty$. -/
theorem chang_singularValue_decay
    (k g : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (hg : MemLp (Function.uncurry g) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (V : ℝ → ℝ) (l : ℕ)
    (hk_deriv : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∀ j < l, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt
          (fun u ↦ iteratedDerivWithin j (fun u ↦ k u t) (Set.Icc 0 1) u)
          (iteratedDerivWithin (j + 1) (fun u ↦ k u t) (Set.Icc 0 1) s)
          (Set.Icc 0 1) s) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin l (fun u ↦ k u t) (Set.Icc 0 1) s =
          (∫ τ in (0 : ℝ)..s, g τ t) + V t) :
    Tendsto
      (fun i : ℕ ↦ ((i : ℝ) + 1) ^ ((l : ℝ) + 3 / 2) *
        ((fredholmIntegralOp k hk).singularValue i : ℝ))
      atTop (𝓝 0) := by
  let G := fredholmIntegralOp k hk
  let ε : ℕ → ℝ := fun n ↦
    ∫ t in (0 : ℝ)..1,
      ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (n - (l + 1) + q)) ^ 2
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    (tendsto_integral_legendreCoeff_tail hg).comp
      (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b + (l + 1), fun n hn ↦ by omega⟩)
  have htail_bound : ∀ n : ℕ, 2 * (l + 2) ≤ n →
      ∑' i : ℕ, (G.singularValue (n + i) : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ ^ (l + 1) * ε n := by
    intro n hn
    refine (tsum_singularValue_sq_tail_le_tsum_legendreCoeff hk n).trans ?_
    let R_n : ℝ → ℝ := fun t ↦
      ∑' q : ℕ, (Polynomial.legendreCoeff (fun τ ↦ g τ t) (n - (l + 1) + q)) ^ 2
    have hbound_int : Integrable (fun t : ℝ ↦ ∫ τ, (g τ t) ^ 2 ∂unitMeasure) unitMeasure :=
      (integrable_uncurry_sq_of_memLp (memLp_swap hg)).integral_prod_left
    have hR_int : Integrable R_n unitMeasure := by
      refine hbound_int.mono' (aestronglyMeasurable_legendreCoeff_tail_sum hg (n - (l + 1))) ?_
      filter_upwards [ae_memLp_slice_snd hg] with t ht
      rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
        ← intervalIntegral_eq_integral_unit]
      exact tsum_legendreCoeff_sq_tail_le_integral ht (n - (l + 1))
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ intervalIntegral.integral_nonneg zero_le_one
      fun _ _ ↦ sq_nonneg _) fun K ↦ ?_
    dsimp only [ε]
    simp_rw [intervalIntegral_eq_integral_unit]
    rw [← integral_finsetSum (Finset.range K) fun m _ ↦
        integrable_legendreCoeff_kernel_sq hk (n + m),
      ← integral_const_mul]
    refine integral_mono_ae
      (integrable_finsetSum (Finset.range K) fun m _ ↦
        integrable_legendreCoeff_kernel_sq hk (n + m))
      (hR_int.const_mul _) ?_
    filter_upwards [ae_memLp_slice_snd hg, hk_deriv] with t ht_mem ht_deriv
    have hpart_le :
        ∑ m ∈ Finset.range K, (Polynomial.legendreCoeff (fun s ↦ k s t) (n + m)) ^ 2 ≤
          ∑' m : ℕ, (Polynomial.legendreCoeff (fun s ↦ k s t) (n + m)) ^ 2 := by
      have hsumm : Summable fun m : ℕ ↦
          (Polynomial.legendreCoeff (fun s ↦ k s t) (n + m)) ^ 2 := by
        have hres := iterated_legendreCoeff_sq_tail_le_aux l
          (fun j s ↦ iteratedDerivWithin j (fun u ↦ k u t) (Set.Icc 0 1) s)
          (fun τ ↦ g τ t) (V t) ht_mem ht_deriv.1 ht_deriv.2 l le_rfl n (by omega)
        exact hres.1.congr fun m ↦ by simp [iteratedDerivWithin_zero]
      exact hsumm.sum_le_tsum (Finset.range K) fun _ _ ↦ sq_nonneg _
    exact hpart_le.trans (iterated_legendreCoeff_sq_tail_le l ht_mem ht_deriv hn)
  have hsumm_sv : Summable fun j : ℕ ↦ (G.singularValue j : ℝ) ^ 2 := by
    let b := Polynomial.shiftedLegendreHilbertBasis
    have hE_ne : (ContinuousLinearMap.adjoint G).hilbertSchmidtEnergy b ≠ ∞ := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      have hsumm := summable_norm_adjoint_fredholm_shiftedLegendreLp_sq hk
      have heq : (∑' j : ℕ, ‖(ContinuousLinearMap.adjoint G) (b j)‖ₑ ^ 2) =
          ENNReal.ofReal (∑' j : ℕ,
            ‖(ContinuousLinearMap.adjoint G) (Polynomial.shiftedLegendreLp j)‖ ^ 2) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsumm]
        refine tsum_congr fun j ↦ ?_
        rw [Polynomial.shiftedLegendreHilbertBasis_apply, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq]
      exact ENNReal.ofReal_ne_top
    have hsv := (ContinuousLinearMap.adjoint G
      |>.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).1 hE_ne
    exact hsv.congr fun j ↦ by rw [ContinuousLinearMap.singularValue_adjoint]
  have hbound_sq : ∀ᶠ i : ℕ in atTop,
      (((i : ℝ) + 1) ^ ((l : ℝ) + 3 / 2) * (G.singularValue i : ℝ)) ^ 2 ≤
        (3 : ℝ) ^ (2 * l + 3) * ε (i / 2) := by
    filter_upwards [eventually_ge_atTop (4 * (l + 2))] with i hi
    set n : ℕ := i / 2
    have hn : 2 * (l + 2) ≤ n := by dsimp only [n]; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum_n : Summable fun j : ℕ ↦ (G.singularValue (n + j) : ℝ) ^ 2 :=
      hsumm_sv.comp_injective (add_right_injective n)
    have hnsq : (n : ℝ) * (G.singularValue i : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ ^ (l + 1) * ε n := by
      have hterm : ∀ j ∈ Finset.range n,
          (G.singularValue i : ℝ) ^ 2 ≤ (G.singularValue (n + j) : ℝ) ^ 2 := by
        intro j hj
        have hj_lt : j < n := Finset.mem_range.1 hj
        have hanti : (G.singularValue i : ℝ) ≤ (G.singularValue (n + j) : ℝ) :=
          NNReal.coe_le_coe.2 (G.antitone_singularValue (by dsimp only [n]; omega))
        exact pow_le_pow_left₀ (NNReal.coe_nonneg _) hanti 2
      calc (n : ℝ) * (G.singularValue i : ℝ) ^ 2
          = ∑ _j ∈ Finset.range n, (G.singularValue i : ℝ) ^ 2 := by simp
        _ ≤ ∑ j ∈ Finset.range n, (G.singularValue (n + j) : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑' j : ℕ, (G.singularValue (n + j) : ℝ) ^ 2 :=
              hsum_n.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _
        _ ≤ ((n : ℝ) ^ 2)⁻¹ ^ (l + 1) * ε n := htail_bound n hn
    have hdiv : (G.singularValue i : ℝ) ^ 2 ≤ ((n : ℝ) ^ (2 * l + 3))⁻¹ * ε n := by
      refine ((le_div_iff₀' hn_pos).2 hnsq).trans_eq ?_
      have hpow : (n : ℝ) ^ (2 * l + 3) = ((n : ℝ) ^ 2) ^ (l + 1) * (n : ℝ) := by
        rw [← pow_mul, ← pow_succ, show 2 * (l + 1) + 1 = 2 * l + 3 by omega]
      rw [hpow, mul_inv, ← inv_pow, div_eq_mul_inv]
      ring
    have hi_le_3n : (i : ℝ) + 1 ≤ 3 * (n : ℝ) := by
      exact_mod_cast (by dsimp only [n]; omega : i + 1 ≤ 3 * n)
    have hpow_eq : (((i : ℝ) + 1) ^ ((l : ℝ) + 3 / 2)) ^ 2 = ((i : ℝ) + 1) ^ (2 * l + 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ (2 * l + 3)]
      congr 1; push_cast; ring
    have hpow_le :
        ((i : ℝ) + 1) ^ (2 * l + 3) ≤ (3 : ℝ) ^ (2 * l + 3) * (n : ℝ) ^ (2 * l + 3) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hi_le_3n _
    have hε_nn : 0 ≤ ε n := intervalIntegral.integral_nonneg zero_le_one
      fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
    rw [mul_pow, hpow_eq]
    calc ((i : ℝ) + 1) ^ (2 * l + 3) * (G.singularValue i : ℝ) ^ 2
        ≤ ((i : ℝ) + 1) ^ (2 * l + 3) * (((n : ℝ) ^ (2 * l + 3))⁻¹ * ε n) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ ((3 : ℝ) ^ (2 * l + 3) * (n : ℝ) ^ (2 * l + 3)) * (((n : ℝ) ^ (2 * l + 3))⁻¹ * ε n) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (by positivity) hε_nn)
      _ = (3 : ℝ) ^ (2 * l + 3) * ε n := by
          have hne : (n : ℝ) ^ (2 * l + 3) ≠ 0 := by positivity
          field_simp [hne]
  have hsq_tend : Tendsto
      (fun i : ℕ ↦ (((i : ℝ) + 1) ^ ((l : ℝ) + 3 / 2) * (G.singularValue i : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hbound_sq
    have hdiv2 : Tendsto (fun i : ℕ ↦ i / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun i hi ↦ by omega⟩
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := (3 : ℝ) ^ (2 * l + 3))).mul (hε_tend.comp hdiv2)
  have hsqrt_tend := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt_tend
  refine hsqrt_tend.congr fun i ↦ ?_
  exact Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (by positivity) _) (NNReal.coe_nonneg _))

/-- Specialization of `chang_singularValue_decay` when $k(\cdot, t) \in C^l([0, 1])$ for
almost every $t \in (0, 1)$ and $\partial_s^l k(s, t) = \int_0^s g(\tau, t)\,d\tau + V(t)$. -/
theorem chang_singularValue_decay_of_contDiffOn
    (k g : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (hg : MemLp (Function.uncurry g) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (V : ℝ → ℝ) (l : ℕ)
    (hk_cd : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ContDiffOn ℝ l (fun u ↦ k u t) (Set.Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin l (fun u ↦ k u t) (Set.Icc 0 1) s =
          (∫ τ in (0 : ℝ)..s, g τ t) + V t) :
    Tendsto
      (fun i : ℕ ↦ ((i : ℝ) + 1) ^ ((l : ℝ) + 3 / 2) *
        ((fredholmIntegralOp k hk).singularValue i : ℝ))
      atTop (𝓝 0) := by
  refine chang_singularValue_decay k g hk hg V l ?_
  filter_upwards [hk_cd] with t ⟨ht_cd, ht_eq⟩
  refine ⟨fun j hj s hs ↦ ?_, ht_eq⟩
  have hdiff := ht_cd.differentiableOn_iteratedDerivWithin (m := j)
    (by exact_mod_cast hj) (uniqueDiffOn_Icc zero_lt_one)
  have hderiv := (hdiff s hs).hasDerivWithinAt
  rwa [← iteratedDerivWithin_succ] at hderiv

private lemma contDiffOn_box_iteratedDerivWithin_fst {k : ℝ → ℝ → ℝ} {l : ℕ}
    (hk : ContDiffOn ℝ (l : ℕ∞) (Function.uncurry k) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∀ m ≤ l,
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDerivWithin m (fun u ↦ k u q.2) (Set.Icc 0 1) q.1)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_uniq : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  let c : ℕ → ℝ × ℝ → ℝ := fun m q ↦
    iteratedFDerivWithin ℝ m (Function.uncurry k) S q (fun _ : Fin m ↦ ((1 : ℝ), (0 : ℝ)))
  have hc_eq : ∀ m ≤ l, ∀ q ∈ S,
      c m q = iteratedDerivWithin m (fun u ↦ k u q.2) (Set.Icc 0 1) q.1 := by
    intro m
    induction m with
    | zero =>
      intro _ q _
      dsimp only [c]
      rw [iteratedFDerivWithin_zero_apply, iteratedDerivWithin_zero]
      rfl
    | succ m ih =>
      intro hm q hq
      rcases q with ⟨s, t⟩
      rcases hq with ⟨hs, ht⟩
      dsimp only at hs ht ⊢
      have hm_lt : (m : WithTop ℕ∞) < ((l : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_lt_coe.mpr (by exact_mod_cast (by omega : m < l))
      have hdiff_F : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m (Function.uncurry k) S) S :=
        hk.differentiableOn_iteratedFDerivWithin hm_lt hS_uniq
      let D := fderivWithin ℝ (iteratedFDerivWithin ℝ m (Function.uncurry k) S) S (s, t)
      have hc_deriv : HasFDerivWithinAt (c m)
          (D.flipMultilinear (fun _ : Fin m ↦ ((1 : ℝ), (0 : ℝ)))) S (s, t) :=
        (hdiff_F (s, t) ⟨hs, ht⟩).hasFDerivWithinAt.continuousMultilinear_apply_const
          (fun _ : Fin m ↦ ((1 : ℝ), (0 : ℝ)))
      have hpath : HasDerivWithinAt (fun u : ℝ ↦ (u, t)) ((1 : ℝ), (0 : ℝ)) (Set.Icc 0 1) s :=
        (hasDerivWithinAt_id s (Set.Icc 0 1)).prodMk (hasDerivWithinAt_const s (Set.Icc 0 1) t)
      have hmaps : Set.MapsTo (fun u : ℝ ↦ (u, t)) (Set.Icc (0 : ℝ) 1) S :=
        fun u hu ↦ ⟨hu, ht⟩
      have hcongr : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          iteratedDerivWithin m (fun x ↦ k x t) (Set.Icc 0 1) u = c m (u, t) :=
        fun u hu ↦ (ih (Nat.le_of_succ_le hm) (u, t) ⟨hu, ht⟩).symm
      have hd := (hc_deriv.comp_hasDerivWithinAt s hpath hmaps).congr_of_mem hcongr hs
      rw [iteratedDerivWithin_succ, hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      dsimp only [c, D]
      rw [iteratedFDerivWithin_succ_apply_left, ContinuousLinearMap.flipMultilinear_apply_apply]
      rfl
  intro m hm
  have hc_cont : ContinuousOn (c m) S :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn
        (hk.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hS_uniq)
  exact hc_cont.congr fun q hq ↦ (hc_eq m hm q hq).symm

/-- **$C^\infty$ Corollary (`HM-arxiv.tex`, lines 720–722)**: if
$k \in C^\infty([0, 1] \times [0, 1])$, then for every $\eta \in \mathbb{R}$,
$\sigma_i(G_k) = o((i + 1)^{-\eta})$ as $i \to \infty$. -/
theorem singularValue_fredholmIntegralOp_rapid_decay_of_contDiffOn
    (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (hk_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (η : ℝ) :
    Tendsto
      (fun i : ℕ ↦ ((i : ℝ) + 1) ^ η * ((fredholmIntegralOp k hk).singularValue i : ℝ))
      atTop (𝓝 0) := by
  let l : ℕ := Nat.ceil (max η 0)
  have hη_le : η ≤ (l : ℝ) + 3 / 2 := by
    have h1 : max η 0 ≤ (l : ℝ) := Nat.le_ceil (max η 0)
    linarith [le_max_left η 0]
  let g : ℝ → ℝ → ℝ := fun τ t ↦ iteratedDerivWithin (l + 1) (fun u ↦ k u t) (Set.Icc 0 1) τ
  let V : ℝ → ℝ := fun t ↦ iteratedDerivWithin l (fun u ↦ k u t) (Set.Icc 0 1) 0
  have hk_l1 : ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) (Function.uncurry k)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hk_smooth.of_le (by simp)
  have hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    contDiffOn_box_iteratedDerivWithin_fst hk_l1 (l + 1) le_rfl
  have hg_mem : MemLp (Function.uncurry g) 2 (unitMeasure.prod unitMeasure) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
    have hmeas : AEStronglyMeasurable (Function.uncurry g) (unitMeasure.prod unitMeasure) := by
      rw [Measure.prod_restrict]
      exact (hg_cont.mono
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)
    have htop : MemLp (Function.uncurry g) ⊤ (unitMeasure.prod unitMeasure) := by
      refine memLp_top_of_bound hmeas C ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
      exact hC q (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)
    exact htop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
  have hk_cd : ∀ᵐ t ∂unitMeasure,
      ContDiffOn ℝ l (fun u ↦ k u t) (Set.Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin l (fun u ↦ k u t) (Set.Icc 0 1) s =
          (∫ τ in (0 : ℝ)..s, g τ t) + V t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hslice_l1 : ContDiffOn ℝ ((l + 1 : ℕ) : ℕ∞) (fun u ↦ k u t) (Set.Icc (0 : ℝ) 1) :=
      hk_l1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu ↦ ⟨hu, ht_icc⟩
    refine ⟨hslice_l1.of_le (by exact_mod_cast Nat.le_succ l), fun s hs ↦ ?_⟩
    have hcont_l : ContinuousOn (iteratedDerivWithin l (fun u ↦ k u t) (Set.Icc 0 1))
        (Set.Icc (0 : ℝ) 1) :=
      hslice_l1.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_succ l)
        (uniqueDiffOn_Icc zero_lt_one)
    have hcont_g : ContinuousOn (fun τ ↦ g τ t) (Set.Icc (0 : ℝ) 1) :=
      hslice_l1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)
    have hderiv_l : ∀ τ ∈ Set.Ioo (0 : ℝ) s,
        HasDerivAt (iteratedDerivWithin l (fun u ↦ k u t) (Set.Icc 0 1)) (g τ t) τ := by
      intro τ hτ
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le.trans hs.2⟩
      have hdw := (hslice_l1.differentiableOn_iteratedDerivWithin (m := l)
        (by exact_mod_cast Nat.lt_succ_self l) (uniqueDiffOn_Icc zero_lt_one) τ
        hτ_icc).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at hdw
      exact hdw.hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le hs.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hcont_l.mono (Set.Icc_subset_Icc le_rfl hs.2)) hderiv_l
      ((hcont_g.mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    dsimp only [V]; linarith
  have hdecay := chang_singularValue_decay_of_contDiffOn k g hk hg_mem V l hk_cd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Eventually.of_forall fun i ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (NNReal.coe_nonneg _))
    (Eventually.of_forall fun i ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) i]) hη_le)
      (NNReal.coe_nonneg _))

end ChangTheorem

section ReadeLipschitzRate

/-- **Reade Lipschitz rate for $\widetilde{A}^* \widetilde{A}$ (`HM-arxiv.tex`, lines 786–792)**:
for $\theta > 0$ and $\widetilde{A} = B^{(M)} \circ J$ with multiplier $m(t) = t^\theta$,
$\sigma_i(\widetilde{A}^* \widetilde{A}) \le \frac{4}{\pi^2 (i + 1)^2}$ for all
$i \in \mathbb{N}$. -/
theorem singularValue_adjoint_comp_multiplicationOp_rpow_comp_integrationOp_le
    {θ : ℝ} (hθ : 0 < θ) (i : ℕ) :
    (((ContinuousLinearMap.adjoint
        ((multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).comp
          integrationOp)).comp
      ((multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)).comp
        integrationOp)).singularValue i : ℝ) ≤
      4 / (Real.pi ^ 2 * ((i : ℝ) + 1) ^ 2) := by
  let B := multiplicationOp (fun t : ℝ ↦ t ^ θ) (memLp_rpow_top_unit hθ)
  let A_tilde := B.comp integrationOp
  have hB_norm : ‖B‖ ≤ 1 := by
    refine (norm_multiplicationOp_le _ _).trans ?_
    have he_le : eLpNorm (fun t : ℝ ↦ t ^ θ) ⊤ unitMeasure ≤ 1 := by
      refine (eLpNorm_le_of_ae_bound (C := (1 : ℝ))
        (memLp_rpow_top_unit hθ).aestronglyMeasurable ?_).trans_eq (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      exact Real.rpow_le_one ht.1.le ht.2.le hθ.le
    exact (ENNReal.toReal_mono ENNReal.one_ne_top he_le).trans_eq ENNReal.toReal_one
  have hsv_A : (A_tilde.singularValue i : ℝ) ≤ 2 / (Real.pi * ((i : ℝ) + 1)) := by
    calc (A_tilde.singularValue i : ℝ)
        ≤ ‖B‖ * (integrationOp.singularValue i : ℝ) := singularValue_comp_integrationOp_le B i
      _ ≤ 1 * (2 / (Real.pi * ((i : ℝ) + 1))) :=
          mul_le_mul hB_norm (singularValue_integrationOp_le_two_div i)
            (NNReal.coe_nonneg _) zero_le_one
      _ = 2 / (Real.pi * ((i : ℝ) + 1)) := one_mul _
  have hgram : (((ContinuousLinearMap.adjoint A_tilde).comp A_tilde).singularValue i : ℝ) =
      (A_tilde.singularValue i : ℝ) ^ 2 := by
    exact_mod_cast ContinuousLinearMap.singularValue_adjoint_comp_self A_tilde i
  rw [hgram]
  calc (A_tilde.singularValue i : ℝ) ^ 2
      ≤ (2 / (Real.pi * ((i : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ (NNReal.coe_nonneg _) hsv_A 2
    _ = 4 / (Real.pi ^ 2 * ((i : ℝ) + 1) ^ 2) := by
        rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]

end ReadeLipschitzRate

end Papers.arxiv_2111_01036
