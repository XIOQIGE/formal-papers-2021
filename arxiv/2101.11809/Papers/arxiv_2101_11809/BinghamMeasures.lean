module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Bingham, Tasmin L. Symons, "Integral
   Representations of Ultraspherical Polynomials II", arXiv:2101.11809 (v1),
   https://arxiv.org/abs/2101.11809v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2101_11809.BinghamKernels

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Probability, Moment, and Radon–Nikodym Theorems for Bingham Measures

Formalizes §1 (Theorem 1.1) and §2 (Eq. (2.3), Eq. (2.5)) probability,
support, moment, absolute continuity, and Radon–Nikodym properties of `binghamMeasure` and
`binghamMeasureInfty` under standard Lean axioms for N. H. Bingham and Tasmin L. Symons,
"Integral Representations of Ultraspherical Polynomials II" (`arXiv:2101.11809v1`).

## Main declarations

* `Papers.«arxiv-2101.11809».isProbabilityMeasure_binghamMeasure`,
  `Papers.«arxiv-2101.11809».binghamMeasure_compl_Icc`: probability and $[-1, 1]$ support.
* `Papers.«arxiv-2101.11809».eval_ultrasphericalW_eq_integral_binghamMeasure`: projection moment
  identity $W_n^\lambda(x) = \int W_n^\nu(y)\,M_\nu^\lambda(x; \mathrm{d}y)$ for
  $0 \le \nu \le \lambda$ and $x \in [-1, 1]$.
* `Papers.«arxiv-2101.11809».binghamMeasure_absolutelyContinuous`,
  `Papers.«arxiv-2101.11809».rnDeriv_binghamMeasure`: interior absolute continuity and explicit
  Radon–Nikodym derivative for $0 < \nu < \lambda$ and $x \in (-1, 1)$.
* `Papers.«arxiv-2101.11809».isProbabilityMeasure_binghamMeasureInfty`,
  `Papers.«arxiv-2101.11809».pow_eq_integral_binghamMeasureInfty`: $\lambda = \infty$ probability
  and moment theorem.

## Source correspondence

* `intrep_new.tex` (`arXiv:2101.11809v1`, §1–§2).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

private lemma hasSum_inner_binintIntegrand_zero {x y u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 2) *
        (feldheimIntegrand 0 n x u * (ultrasphericalW 0 n).eval y))
      ((1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)) := by
  have hqp := feldheimQuad_pos (Ioo_subset_Icc_self hx) hu
  set S := Real.sqrt (feldheimQuad x u)
  have hS : S ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
  set z := x / S
  have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc (Ioo_subset_Icc_self hx) hu
  have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) := by
    have h1z : S ^ 2 * (1 - z ^ 2) = u ^ 2 * (1 - x ^ 2) := by
      dsimp only [z]
      rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hS.1.ne'), hS2,
        feldheimQuad_eq]
      ring
    have hz1 : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hLHS_sq : (S * Real.sqrt (1 - z ^ 2)) ^ 2 = (u * Real.sqrt (1 - x ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hz1, Real.sq_sqrt hx1, h1z]
    have hL0 : 0 ≤ S * Real.sqrt (1 - z ^ 2) := mul_nonneg hS.1.le (Real.sqrt_nonneg _)
    have hR0 : 0 ≤ u * Real.sqrt (1 - x ^ 2) := mul_nonneg hu.1.le (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (S * Real.sqrt (1 - z ^ 2) - u * Real.sqrt (1 - x ^ 2))]
  set w_m := z * y - Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)
  set w_p := z * y + Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)
  have hw_m : w_m ∈ Icc (-1 : ℝ) 1 := by
    have heq : w_m = (x * y + u * (-1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S := by
      refine (eq_div_iff hS.1.ne').mpr ?_
      dsimp only [w_m]
      calc (z * y - Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S
          = (z * S) * y - (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by ring
        _ = x * y + u * (-1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
          rw [div_mul_cancel₀ x hS.1.ne', hS_sq_z]; ring
    rw [heq]; exact binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) hy hu ⟨le_rfl, by norm_num⟩
  have hw_p : w_p ∈ Icc (-1 : ℝ) 1 := by
    have heq : w_p = (x * y + u * 1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S := by
      refine (eq_div_iff hS.1.ne').mpr ?_
      dsimp only [w_p]
      calc (z * y + Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S
          = (z * S) * y + (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by ring
        _ = x * y + u * 1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
          rw [div_mul_cancel₀ x hS.1.ne', hS_sq_z]; ring
    rw [heq]; exact binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) hy hu ⟨by norm_num, le_rfl⟩
  have hpk_m : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 2) * S ^ n *
        (ultrasphericalW 0 n).eval w_m)
      (binintIntegrand 0 1 x y u (-1)) := by
    have h := hasSum_poisson_zero ⟨by linarith [hS.1], hS.2⟩ (Real.arccos w_m)
    refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
    · rw [← eval_cos_ultrasphericalW_zero, Real.cos_arccos hw_m.1 hw_m.2]
    · rw [Real.cos_arccos hw_m.1 hw_m.2, binintIntegrand_def, binintDenom_def,
        zero_add, Real.rpow_one, one_pow, one_mul, mul_one, ← hS2]
      congr 1
      have hwm_eq : w_m * S =
          x * y + u * (-1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
        dsimp only [w_m]
        calc (z * y - Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S
            = (z * S) * y - (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by ring
          _ = x * y + u * (-1) * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
            rw [div_mul_cancel₀ x hS.1.ne', hS_sq_z]; ring
      rw [show 1 - 2 * S * w_m + S ^ 2 = 1 - 2 * (w_m * S) + S ^ 2 by ring, hwm_eq]
  have hpk_p : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 2) * S ^ n *
        (ultrasphericalW 0 n).eval w_p)
      (binintIntegrand 0 1 x y u 1) := by
    have h := hasSum_poisson_zero ⟨by linarith [hS.1], hS.2⟩ (Real.arccos w_p)
    refine (h.congr_fun fun n ↦ ?_).trans_eq ?_
    · rw [← eval_cos_ultrasphericalW_zero, Real.cos_arccos hw_p.1 hw_p.2]
    · rw [Real.cos_arccos hw_p.1 hw_p.2, binintIntegrand_def, binintDenom_def,
        zero_add, Real.rpow_one, one_pow, one_mul, mul_one, ← hS2]
      congr 1
      have hwp_eq : w_p * S =
          x * y + u * 1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
        dsimp only [w_p]
        calc (z * y + Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S
            = (z * S) * y + (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by ring
          _ = x * y + u * 1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
            rw [div_mul_cancel₀ x hS.1.ne', hS_sq_z]; ring
      rw [show 1 - 2 * S * w_p + S ^ 2 = 1 - 2 * (w_p * S) + S ^ 2 by ring, hwp_eq]
  refine ((hpk_m.add hpk_p).mul_left (1 / 2)).congr_fun fun n ↦ ?_
  rw [feldheimIntegrand_of_mem_Ioo n (Ioo_subset_Icc_self hx) hu]
  have hSn : (feldheimQuad x u) ^ ((n : ℝ) / 2) = S ^ n := by
    rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.1.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  change (if n = 0 then (1 : ℝ) else 2) * ((feldheimQuad x u) ^ ((n : ℝ) / 2) *
      (ultrasphericalW 0 n).eval z * (ultrasphericalW 0 n).eval y) = _
  rw [hSn, mul_assoc (S ^ n), eval_ultrasphericalW_zero_mul_zero_eq_half_sum n hz hy]
  dsimp only [w_m, w_p]
  ring

private lemma integral_inner_binghamZero_mul_ultrasphericalW {x u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∫ y, ((1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)) *
        (ultrasphericalW 0 n).eval y ∂ultrasphericalMeasure 0 =
      feldheimIntegrand 0 n x u := by
  have hprob : IsProbabilityMeasure (ultrasphericalMeasure 0) :=
    isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure 0, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc 0
  set S := Real.sqrt (feldheimQuad x u)
  have hS : S ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
  have hqp := feldheimQuad_pos (Ioo_subset_Icc_self hx) hu
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
  let H : ℕ → ℝ → ℝ := fun k y ↦
    (if k = 0 then (1 : ℝ) else 2) *
      (feldheimIntegrand 0 k x u * (ultrasphericalW 0 k).eval y) * (ultrasphericalW 0 n).eval y
  let bnd : ℕ → ℝ → ℝ := fun k _ ↦ (if k = 0 then (1 : ℝ) else 2) * S ^ k
  have hbnd_sum : Summable (fun k : ℕ ↦ (if k = 0 then (1 : ℝ) else 2) * S ^ k) :=
    summable_chebyshev_weight_mul_pow hS.1.le hS.2
  have hH_meas : ∀ k : ℕ, AEStronglyMeasurable (H k) (ultrasphericalMeasure 0) := fun k ↦
    ((continuous_const.mul (continuous_const.mul (ultrasphericalW 0 k).continuous)).mul
      (ultrasphericalW 0 n).continuous).aestronglyMeasurable
  have hH_le : ∀ k : ℕ, ∀ᵐ y ∂ultrasphericalMeasure 0, ‖H k y‖ ≤ bnd k y := by
    intro k
    filter_upwards [hae_y] with y hy
    dsimp only [H, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hck : 0 ≤ (if k = 0 then (1 : ℝ) else 2) := by split_ifs <;> norm_num
    rw [abs_of_nonneg hck]
    have hfk : |feldheimIntegrand 0 k x u| ≤ S ^ k := by
      rw [feldheimIntegrand_of_mem_Ioo k (Ioo_subset_Icc_self hx) hu, abs_mul]
      have hSk : (feldheimQuad x u) ^ ((k : ℝ) / 2) = S ^ k := by
        rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.1.le,
          show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hSk, abs_of_nonneg (pow_nonneg hS.1.le k)]
      exact mul_le_of_le_one_right (pow_nonneg hS.1.le k)
        (abs_eval_ultrasphericalW_le_one le_rfl k
          (div_sqrt_feldheimQuad_mem_Icc (Ioo_subset_Icc_self hx) hu))
    have hWk := abs_eval_ultrasphericalW_le_one le_rfl k hy
    have hWn := abs_eval_ultrasphericalW_le_one le_rfl n hy
    calc (if k = 0 then (1 : ℝ) else 2) *
          (|feldheimIntegrand 0 k x u| * |(ultrasphericalW 0 k).eval y|) *
          |(ultrasphericalW 0 n).eval y|
        ≤ (if k = 0 then (1 : ℝ) else 2) * (S ^ k * 1) * 1 := by gcongr
      _ = (if k = 0 then (1 : ℝ) else 2) * S ^ k := by ring
  have hH_lim : ∀ᵐ y ∂ultrasphericalMeasure 0,
      HasSum (fun k ↦ H k y)
        (((1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)) *
          (ultrasphericalW 0 n).eval y) := by
    filter_upwards [hae_y] with y hy
    exact (hasSum_inner_binintIntegrand_zero hx hy hu).mul_right ((ultrasphericalW 0 n).eval y)
  have hdom := hasSum_integral_of_dominated_convergence bnd hH_meas hH_le
    (Eventually.of_forall fun _ ↦ hbnd_sum)
    (integrable_const (∑' k, (if k = 0 then (1 : ℝ) else 2) * S ^ k)) hH_lim
  have hsum_single : HasSum (fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure 0)
      (feldheimIntegrand 0 n x u) := by
    refine (hasSum_single n (f := fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure 0)
      fun k hk ↦ ?_).trans_eq ?_
    · dsimp only [H]
      have hcongr : (fun y ↦ (if k = 0 then (1 : ℝ) else 2) *
            (feldheimIntegrand 0 k x u * (ultrasphericalW 0 k).eval y) *
            (ultrasphericalW 0 n).eval y) =
          fun y ↦ ((if k = 0 then (1 : ℝ) else 2) * feldheimIntegrand 0 k x u) *
            ((ultrasphericalW 0 k).eval y * (ultrasphericalW 0 n).eval y) := by
        ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_zero_mul k n,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)), mul_zero]
    · dsimp only [H]
      have hcongr : (fun y ↦ (if n = 0 then (1 : ℝ) else 2) *
            (feldheimIntegrand 0 n x u * (ultrasphericalW 0 n).eval y) *
            (ultrasphericalW 0 n).eval y) =
          fun y ↦ ((if n = 0 then (1 : ℝ) else 2) * feldheimIntegrand 0 n x u) *
            ((ultrasphericalW 0 n).eval y * (ultrasphericalW 0 n).eval y) := by
        ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_zero_mul n n]
      simp only [↓reduceIte]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp [hn0]; ring
  exact hdom.unique hsum_single

private lemma lintegral_binghamZero_inner_eq_one {x u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal
        ((1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1))
      ∂ultrasphericalMeasure 0 = 1 := by
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure 0) :=
    isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure 0, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc 0
  have hker_nn : ∀ᵐ y ∂ultrasphericalMeasure 0,
      0 ≤ (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1) := by
    filter_upwards [hae_y] with y hy
    exact mul_nonneg (by norm_num) (add_nonneg
      (binintIntegrand_one_nonneg hx hy hu ⟨le_rfl, by norm_num⟩)
      (binintIntegrand_one_nonneg hx hy hu ⟨by norm_num, le_rfl⟩))
  have hker_int_eq :
      ∫ y, (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)
        ∂ultrasphericalMeasure 0 = 1 := by
    have h0 := integral_inner_binghamZero_mul_ultrasphericalW hx hu 0
    simp only [ultrasphericalW_zero, eval_one, mul_one] at h0
    have hF0 : feldheimIntegrand 0 0 x u = 1 := by
      rw [feldheimIntegrand_of_mem_Ioo 0 (Ioo_subset_Icc_self hx) hu]; simp [Real.rpow_zero]
    rwa [hF0] at h0
  have hK_integrable :
      Integrable (fun y ↦ (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1))
        (ultrasphericalMeasure 0) := by
    have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
    set S := Real.sqrt (feldheimQuad x u)
    have hS : S ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
    have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hq.1.le
    have hm : AEStronglyMeasurable
        (fun y ↦ (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1))
        (ultrasphericalMeasure 0) :=
      (((measurable_binintIntegrand 0 1 x).comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const)).add
        ((measurable_binintIntegrand 0 1 x).comp
          ((measurable_const.prodMk measurable_id).prodMk measurable_const))).const_mul _
        |>.aestronglyMeasurable
    set C : ℝ := (1 - feldheimQuad x u) / (1 - S) ^ 2
    refine Integrable.of_bound hm C ?_
    filter_upwards [hae_y] with y hy
    have hbd : ∀ v ∈ Icc (-1 : ℝ) 1, binintIntegrand 0 1 x y u v ≤ C := fun v hv ↦ by
      set w := (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S
      have hw := binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) hy hu hv
      have hdenom : binintDenom 1 x y u v = 1 - 2 * S * w + S ^ 2 := by
        rw [binintDenom_def, mul_one, one_pow, one_mul, hS2]
        dsimp only [w]
        rw [mul_assoc 2 S, mul_div_cancel₀ _ hS.1.ne']
      have hdenom_lb : (1 - S) ^ 2 ≤ binintDenom 1 x y u v := by
        rw [hdenom]
        have hsw : S * w ≤ S := mul_le_of_le_one_right hS.1.le hw.2
        nlinarith
      rw [binintIntegrand_def, one_pow, one_mul, zero_add, Real.rpow_one]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hq.2.le)
        (sq_pos_of_pos (sub_pos.mpr hS.2)) hdenom_lb
    have h1 := hbd (-1) ⟨le_rfl, by norm_num⟩
    have h2 := hbd 1 ⟨by norm_num, le_rfl⟩
    have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (add_nonneg (binintIntegrand_one_nonneg (ν := 0) hx hy hu ⟨le_rfl, by norm_num⟩)
        (binintIntegrand_one_nonneg (ν := 0) hx hy hu ⟨by norm_num, le_rfl⟩))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hK_integrable hker_nn, hker_int_eq, ENNReal.ofReal_one]

private lemma integrable_binghamKernelZero_prod {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable
      (Function.uncurry fun u y ↦
        (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1))
      ((sonineMeasure 0 lam).prod (ultrasphericalMeasure 0)) := by
  have hprob_s : IsProbabilityMeasure (sonineMeasure 0 lam) :=
    isProbabilityMeasure_sonineMeasure (by norm_num) hlam
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure 0) :=
    isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
  have hm : Measurable (Function.uncurry fun u y ↦
      (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)) := by
    have hm' : Measurable (fun p : ℝ × ℝ ↦
        (1 / 2) * (binintIntegrand 0 1 x p.2 p.1 (-1) + binintIntegrand 0 1 x p.2 p.1 1)) := by
      simp_rw [binintIntegrand_def, binintDenom_def, feldheimQuad_def]
      fun_prop
    exact hm'
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
  dsimp only [Function.uncurry]
  have hae_u : ∀ᵐ u ∂sonineMeasure 0 lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo 0 lam
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure 0, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc 0
  have hcongr : ∫⁻ u, ∫⁻ y,
        ‖(1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)‖ₑ
        ∂ultrasphericalMeasure 0 ∂sonineMeasure 0 lam =
      ∫⁻ u, (1 : ENNReal) ∂sonineMeasure 0 lam := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_u] with u hu
    rw [← lintegral_binghamZero_inner_eq_one hx hu]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_y] with y hy
    have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (add_nonneg (binintIntegrand_one_nonneg (ν := 0) hx hy hu ⟨le_rfl, by norm_num⟩)
        (binintIntegrand_one_nonneg (ν := 0) hx hy hu ⟨by norm_num, le_rfl⟩))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  rw [hcongr, lintegral_const, measure_univ, one_mul]
  exact ENNReal.one_lt_top

private lemma binghamDensityZero_nonneg_ae {lam x : ℝ} (_hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ᵐ y ∂ultrasphericalMeasure 0, 0 ≤ binghamDensityZero lam x y := by
  have hae_u : ∀ᵐ u ∂sonineMeasure 0 lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo 0 lam
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure 0, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc 0
  filter_upwards [hae_y] with y hy
  rw [binghamDensityZero_def]
  refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
  filter_upwards [hae_u] with u hu
  exact add_nonneg (binintIntegrand_one_nonneg hx hy hu ⟨le_rfl, by norm_num⟩)
    (binintIntegrand_one_nonneg hx hy hu ⟨by norm_num, le_rfl⟩)

private lemma integrable_binghamDensityZero {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (binghamDensityZero lam x) (ultrasphericalMeasure 0) := by
  have : IsProbabilityMeasure (sonineMeasure 0 lam) :=
    isProbabilityMeasure_sonineMeasure (by norm_num) hlam
  have : IsProbabilityMeasure (ultrasphericalMeasure 0) :=
    isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
  have h := (integrable_binghamKernelZero_prod hlam hx).integral_prod_right
  have hfun : (fun y ↦ ∫ u, Function.uncurry (fun u y ↦
      (1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)) (u, y)
      ∂sonineMeasure 0 lam) = binghamDensityZero lam x := by
    ext y
    dsimp only [Function.uncurry]
    rw [binghamDensityZero_def, integral_const_mul]
  rwa [hfun] at h

private lemma integral_binghamDensityZero_mul_ultrasphericalW {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    ∫ y, (ultrasphericalW 0 n).eval y * binghamDensityZero lam x y ∂ultrasphericalMeasure 0 =
      (ultrasphericalW lam n).eval x := by
  have hprob_s : IsProbabilityMeasure (sonineMeasure 0 lam) :=
    isProbabilityMeasure_sonineMeasure (by norm_num) hlam
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure 0) :=
    isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
  have hker := integrable_binghamKernelZero_prod hlam hx
  let G : ℝ → ℝ → ℝ := fun u y ↦
    ((1 / 2) * (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)) *
      (ultrasphericalW 0 n).eval y
  have hG_int : Integrable (Function.uncurry G)
      ((sonineMeasure 0 lam).prod (ultrasphericalMeasure 0)) := by
    have hm_ker : Measurable (fun p : ℝ × ℝ ↦
        (1 / 2) * (binintIntegrand 0 1 x p.2 p.1 (-1) + binintIntegrand 0 1 x p.2 p.1 1)) := by
      simp_rw [binintIntegrand_def, binintDenom_def, feldheimQuad_def]
      fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry G)
        ((sonineMeasure 0 lam).prod (ultrasphericalMeasure 0)) :=
      (hm_ker.mul ((ultrasphericalW 0 n).continuous.measurable.comp
        measurable_snd)).aestronglyMeasurable
    refine hker.mono' hm ?_
    have hae_y : ∀ᵐ y ∂ultrasphericalMeasure 0, y ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc 0
    have hae_u : ∀ᵐ u ∂sonineMeasure 0 lam, u ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact sonineMeasure_compl_Ioo 0 lam
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hae_u).and
      (Measure.quasiMeasurePreserving_snd.ae hae_y)] with p hp
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul]
    have hnn := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (add_nonneg (binintIntegrand_one_nonneg (ν := 0) hx hp.2 hp.1 ⟨le_rfl, by norm_num⟩)
        (binintIntegrand_one_nonneg (ν := 0) hx hp.2 hp.1 ⟨by norm_num, le_rfl⟩))
    rw [abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn
      (abs_eval_ultrasphericalW_le_one le_rfl n hp.2)
  have hswap := integral_integral_swap hG_int
  have hRHS : ∫ u, ∫ y, G u y ∂ultrasphericalMeasure 0 ∂sonineMeasure 0 lam =
      (ultrasphericalW lam n).eval x := by
    have hae_u : ∀ᵐ u ∂sonineMeasure 0 lam, u ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact sonineMeasure_compl_Ioo 0 lam
    have hcongr : ∫ u, ∫ y, G u y ∂ultrasphericalMeasure 0 ∂sonineMeasure 0 lam =
        ∫ u, feldheimIntegrand 0 n x u ∂sonineMeasure 0 lam := by
      refine integral_congr_ae ?_
      filter_upwards [hae_u] with u hu
      exact integral_inner_binghamZero_mul_ultrasphericalW hx hu n
    rw [hcongr, ← eval_ultrasphericalW_zero_eq_feldheim_vilenkin hlam n (Ioo_subset_Icc_self hx)]
  have hLHS : ∫ y, (ultrasphericalW 0 n).eval y * binghamDensityZero lam x y
        ∂ultrasphericalMeasure 0 =
      ∫ y, ∫ u, G u y ∂sonineMeasure 0 lam ∂ultrasphericalMeasure 0 := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [G]
    rw [binghamDensityZero_def, integral_mul_const, integral_const_mul]; ring
  rw [hLHS, ← hswap, hRHS]

/-- `binghamMeasure ν lam x` is a probability measure for all $0 \le \nu \le \lambda$ and
$x \in [-1, 1]$. -/
theorem isProbabilityMeasure_binghamMeasure {ν lam x : ℝ} (hν : 0 ≤ ν) (hlam : ν ≤ lam)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (binghamMeasure ν lam x) := by
  by_cases hx1 : x = 1
  · subst hx1; rw [binghamMeasure_one]; infer_instance
  · by_cases hxm1 : x = -1
    · subst hxm1; rw [binghamMeasure_neg_one]; infer_instance
    · have hx_oo : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩
      rcases hlam.eq_or_lt with rfl | hlam_lt
      · rw [binghamMeasure_self]; infer_instance
      · rcases hν.eq_or_lt with rfl | hν_pos
        · rw [binghamMeasure_zero_of_mem_Ioo hlam_lt hx_oo]
          constructor
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          have hprob0 : IsProbabilityMeasure (ultrasphericalMeasure 0) :=
            isProbabilityMeasure_ultrasphericalMeasure (by norm_num)
          have h0 := integral_binghamDensityZero_mul_ultrasphericalW hlam_lt hx_oo 0
          simp only [ultrasphericalW_zero, eval_one, one_mul] at h0
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_binghamDensityZero hlam_lt hx_oo)
            (binghamDensityZero_nonneg_ae hlam_lt hx_oo), h0, ENNReal.ofReal_one]
        · rw [binghamMeasure_of_mem_Ioo hν_pos hlam_lt hx_oo]
          constructor
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          have hprobν : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
            isProbabilityMeasure_ultrasphericalMeasure (by linarith)
          have h0 := integral_binghamDensity_mul_ultrasphericalW hν_pos hlam_lt hx_oo 0
          simp only [ultrasphericalW_zero, eval_one, one_mul] at h0
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_binghamDensity hν_pos hlam_lt hx_oo)
            (binghamDensity_nonneg_ae hx_oo), h0, ENNReal.ofReal_one]

/-- `binghamMeasure ν lam x` assigns mass $0$ to the complement of $[-1, 1]$ whenever
$x \in [-1, 1]$. -/
@[simp]
theorem binghamMeasure_compl_Icc {ν lam x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    binghamMeasure ν lam x (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [binghamMeasure_def]
  split_ifs
  · simp
  · simp
  · simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hx]
  · rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_measure_zero _ _ (ultrasphericalMeasure_compl_Icc 0)
  · rw [withDensity_apply _ measurableSet_Icc.compl]
    exact setLIntegral_measure_zero _ _ (ultrasphericalMeasure_compl_Icc ν)

/-- **Bingham projection moment identity** (Theorem 1.1, Eq. (2.3)): for all
$0 \le \nu \le \lambda$, $x \in [-1, 1]$, and $n \in \mathbb{N}$,
$W_n^\lambda(x) = \int W_n^\nu(y)\,M_\nu^\lambda(x; \mathrm{d}y)$. -/
theorem eval_ultrasphericalW_eq_integral_binghamMeasure {ν lam x : ℝ} (hν : 0 ≤ ν)
    (hlam : ν ≤ lam) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    (ultrasphericalW lam n).eval x =
      ∫ y, (ultrasphericalW ν n).eval y ∂binghamMeasure ν lam x := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [binghamMeasure_one, integral_dirac, eval_one_ultrasphericalW (by linarith),
      eval_one_ultrasphericalW (by linarith)]
  · by_cases hxm1 : x = -1
    · subst hxm1
      rw [binghamMeasure_neg_one, integral_dirac, eval_neg_one_ultrasphericalW (by linarith),
        eval_neg_one_ultrasphericalW (by linarith)]
    · have hx_oo : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩
      rcases hlam.eq_or_lt with rfl | hlam_lt
      · rw [binghamMeasure_self, integral_dirac]
      · rcases hν.eq_or_lt with rfl | hν_pos
        · rw [binghamMeasure_zero_of_mem_Ioo hlam_lt hx_oo,
            integral_withDensity_eq_integral_toReal_smul
              (measurable_binghamDensityZero lam x).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hcongr : ∫ y, (ENNReal.ofReal (binghamDensityZero lam x y)).toReal •
                (ultrasphericalW 0 n).eval y ∂ultrasphericalMeasure 0 =
              ∫ y, (ultrasphericalW 0 n).eval y * binghamDensityZero lam x y
                ∂ultrasphericalMeasure 0 := by
            refine integral_congr_ae ?_
            filter_upwards [binghamDensityZero_nonneg_ae hlam_lt hx_oo] with y hy
            rw [smul_eq_mul, ENNReal.toReal_ofReal hy, mul_comm]
          rw [hcongr, integral_binghamDensityZero_mul_ultrasphericalW hlam_lt hx_oo n]
        · rw [binghamMeasure_of_mem_Ioo hν_pos hlam_lt hx_oo,
            integral_withDensity_eq_integral_toReal_smul
              (measurable_binghamDensity ν lam x).ennreal_ofReal
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          have hcongr : ∫ y, (ENNReal.ofReal (binghamDensity ν lam x y)).toReal •
                (ultrasphericalW ν n).eval y ∂ultrasphericalMeasure ν =
              ∫ y, (ultrasphericalW ν n).eval y * binghamDensity ν lam x y
                ∂ultrasphericalMeasure ν := by
            refine integral_congr_ae ?_
            filter_upwards [binghamDensity_nonneg_ae hx_oo] with y hy
            rw [smul_eq_mul, ENNReal.toReal_ofReal hy, mul_comm]
          rw [hcongr, integral_binghamDensity_mul_ultrasphericalW hν_pos hlam_lt hx_oo n]

/-- Absolute continuity $M_\nu^\lambda(x) \ll G_\nu$ in the interior regime $0 < \nu < \lambda$
and $x \in (-1, 1)$. -/
theorem binghamMeasure_absolutelyContinuous {ν lam x : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    binghamMeasure ν lam x ≪ ultrasphericalMeasure ν := by
  rw [binghamMeasure_of_mem_Ioo hν hlam hx]
  exact withDensity_absolutelyContinuous _ _

/-- Explicit Radon–Nikodym derivative of $M_\nu^\lambda(x)$ with respect to $G_\nu$ for
$0 < \nu < \lambda$ and $x \in (-1, 1)$:
$\mathrm{d}M_\nu^\lambda(x)/\mathrm{d}G_\nu = m_\nu^\lambda(x; \cdot)$ $G_\nu$-a.e. -/
theorem rnDeriv_binghamMeasure {ν lam x : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (binghamMeasure ν lam x).rnDeriv (ultrasphericalMeasure ν) =ᵐ[ultrasphericalMeasure ν]
      fun y ↦ ENNReal.ofReal (binghamDensity ν lam x y) := by
  have hprob : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  rw [binghamMeasure_of_mem_Ioo hν hlam hx]
  exact Measure.rnDeriv_withDensity (ultrasphericalMeasure ν)
    (measurable_binghamDensity ν lam x).ennreal_ofReal

private lemma poissonKernel_infty_nonneg {ν x y : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1) := by
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hdenom : 0 < 1 - 2 * x * y + x ^ 2 := by
    have hxy : x * y ≤ |x| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (abs_le.mpr hy)
    have hx_abs : |x| < 1 := abs_lt.mpr hx
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx_abs), sq_abs x]
  exact div_nonneg hx1.le (Real.rpow_nonneg hdenom.le _)

private lemma integral_poissonKernel_infty_mul_ultrasphericalW {ν x : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    ∫ y, ((1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1)) * (ultrasphericalW ν n).eval y
        ∂ultrasphericalMeasure ν = x ^ n := by
  have hprob : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  let H : ℕ → ℝ → ℝ := fun k y ↦
    (ultrasphericalWeight ν k * x ^ k * (ultrasphericalW ν k).eval y) * (ultrasphericalW ν n).eval y
  let bnd : ℕ → ℝ → ℝ := fun k _ ↦ ultrasphericalWeight ν k * |x| ^ k
  have hbnd_sum : Summable (fun k : ℕ ↦ ultrasphericalWeight ν k * |x| ^ k) :=
    summable_ultrasphericalWeight_mul_pow hν (abs_nonneg x) (abs_lt.mpr hx)
  have hH_meas : ∀ k : ℕ, AEStronglyMeasurable (H k) (ultrasphericalMeasure ν) := fun k ↦
    (((continuous_const.mul (ultrasphericalW ν k).continuous).mul
      (ultrasphericalW ν n).continuous)).aestronglyMeasurable
  have hH_le : ∀ k : ℕ, ∀ᵐ y ∂ultrasphericalMeasure ν, ‖H k y‖ ≤ bnd k y := by
    intro k
    filter_upwards [hae_y] with y hy
    dsimp only [H, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (ultrasphericalWeight_pos hν k).le, abs_pow]
    have hWk := abs_eval_ultrasphericalW_le_one hν.le k hy
    have hWn := abs_eval_ultrasphericalW_le_one hν.le n hy
    have hw_nn : 0 ≤ ultrasphericalWeight ν k := (ultrasphericalWeight_pos hν k).le
    calc ultrasphericalWeight ν k * |x| ^ k * |(ultrasphericalW ν k).eval y| *
          |(ultrasphericalW ν n).eval y|
        ≤ ultrasphericalWeight ν k * |x| ^ k * 1 * 1 := by gcongr
      _ = ultrasphericalWeight ν k * |x| ^ k := by ring
  have hH_lim : ∀ᵐ y ∂ultrasphericalMeasure ν,
      HasSum (fun k ↦ H k y)
        (((1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1)) * (ultrasphericalW ν n).eval y) := by
    filter_upwards [hae_y] with y hy
    have hpk := hasSum_ultraspherical_poissonKernel hν hy hx
    exact hpk.mul_right ((ultrasphericalW ν n).eval y)
  have hdom := hasSum_integral_of_dominated_convergence bnd hH_meas hH_le
    (Eventually.of_forall fun _ ↦ hbnd_sum)
    (integrable_const (∑' k, ultrasphericalWeight ν k * |x| ^ k)) hH_lim
  have hsum_single : HasSum (fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure ν) (x ^ n) := by
    refine (hasSum_single n (f := fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure ν)
      fun k hk ↦ ?_).trans_eq ?_
    · dsimp only [H]
      have hcongr : (fun y ↦ (ultrasphericalWeight ν k * x ^ k * (ultrasphericalW ν k).eval y) *
            (ultrasphericalW ν n).eval y) =
          fun y ↦ (ultrasphericalWeight ν k * x ^ k) *
            ((ultrasphericalW ν k).eval y * (ultrasphericalW ν n).eval y) := by ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν k n,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)), mul_zero]
    · dsimp only [H]
      have hcongr : (fun y ↦ (ultrasphericalWeight ν n * x ^ n * (ultrasphericalW ν n).eval y) *
            (ultrasphericalW ν n).eval y) =
          fun y ↦ (ultrasphericalWeight ν n * x ^ n) *
            ((ultrasphericalW ν n).eval y * (ultrasphericalW ν n).eval y) := by ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν n n]
      simp only [↓reduceIte]
      rw [mul_right_comm (ultrasphericalWeight ν n) (x ^ n),
        mul_inv_cancel₀ (ultrasphericalWeight_pos hν n).ne', one_mul]
  exact hdom.unique hsum_single

/-- `binghamMeasureInfty ν x` is a probability measure for $0 < \nu$ and $x \in [-1, 1]$. -/
theorem isProbabilityMeasure_binghamMeasureInfty {ν x : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (binghamMeasureInfty ν x) := by
  by_cases hx1 : x = 1
  · subst hx1; rw [binghamMeasureInfty_def]; simp only [↓reduceIte]; infer_instance
  · by_cases hxm1 : x = -1
    · subst hxm1
      rw [binghamMeasureInfty_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
      simp only [↓reduceIte]
      infer_instance
    · have hx_oo : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩
      rw [binghamMeasureInfty_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxm1)]
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hprob : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
        isProbabilityMeasure_ultrasphericalMeasure (by linarith)
      have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
        rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
      have h0 := integral_poissonKernel_infty_mul_ultrasphericalW hν hx_oo 0
      simp only [ultrasphericalW_zero, eval_one, mul_one, pow_zero] at h0
      have hint : Integrable (fun y ↦ (1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1))
          (ultrasphericalMeasure ν) := by
        have hm : AEStronglyMeasurable
            (fun y ↦ (1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1))
            (ultrasphericalMeasure ν) :=
          (by fun_prop : Measurable fun y ↦
            (1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1)).aestronglyMeasurable
        set C : ℝ := (1 - x ^ 2) / (1 - |x|) ^ (2 * (ν + 1))
        refine Integrable.of_bound hm C ?_
        filter_upwards [hae_y] with y hy
        have hnn := poissonKernel_infty_nonneg (ν := ν) hx_oo hy
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hx_abs : |x| < 1 := abs_lt.mpr hx_oo
        have hdenom_lb : (1 - |x|) ^ 2 ≤ 1 - 2 * x * y + x ^ 2 := by
          have hxy : x * y ≤ |x| := (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (abs_le.mpr hy)
          nlinarith [sq_abs x]
        have hpow_eq : (1 - |x|) ^ (2 * (ν + 1)) = ((1 - |x|) ^ 2) ^ (ν + 1) := by
          rw [← Real.rpow_natCast (1 - |x|) 2, ← Real.rpow_mul (sub_nonneg.mpr hx_abs.le)]
          congr 1
        dsimp only [C]
        rw [hpow_eq]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by nlinarith [hx_oo.1, hx_oo.2]))
          (Real.rpow_pos_of_pos (sq_pos_of_pos (sub_pos.mpr hx_abs)) _)
          (Real.rpow_le_rpow (sq_nonneg _) hdenom_lb (by linarith))
      have hnn_ae : ∀ᵐ y ∂ultrasphericalMeasure ν,
          0 ≤ (1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1) := by
        filter_upwards [hae_y] with y hy
        exact poissonKernel_infty_nonneg hx_oo hy
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_ae, h0, ENNReal.ofReal_one]

/-- Moment identity for the limiting Bingham kernel $M_\nu^\infty(x)$: for $0 < \nu$,
$x \in [-1, 1]$, and $n \in \mathbb{N}$, $x^n = \int W_n^\nu(y)\,M_\nu^\infty(x; \mathrm{d}y)$. -/
theorem pow_eq_integral_binghamMeasureInfty {ν x : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    x ^ n = ∫ y, (ultrasphericalW ν n).eval y ∂binghamMeasureInfty ν x := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [binghamMeasureInfty_def]; simp only [↓reduceIte]
    rw [integral_dirac, one_pow, eval_one_ultrasphericalW (lam := ν) (by linarith)]
  · by_cases hxm1 : x = -1
    · subst hxm1
      rw [binghamMeasureInfty_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
      simp only [↓reduceIte]
      rw [integral_dirac, eval_neg_one_ultrasphericalW (lam := ν) (by linarith)]
    · have hx_oo : x ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxm1), lt_of_le_of_ne hx.2 hx1⟩
      rw [binghamMeasureInfty_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxm1)]
      have hm : Measurable (fun y ↦ (1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1)) := by
        fun_prop
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
        rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
      have hcongr : ∫ y, (ENNReal.ofReal ((1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1))).toReal •
            (ultrasphericalW ν n).eval y ∂ultrasphericalMeasure ν =
          ∫ y, ((1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1)) * (ultrasphericalW ν n).eval y
            ∂ultrasphericalMeasure ν := by
        refine integral_congr_ae ?_
        filter_upwards [hae_y] with y hy
        rw [smul_eq_mul, ENNReal.toReal_ofReal (poissonKernel_infty_nonneg hx_oo hy)]
      rw [hcongr, integral_poissonKernel_infty_mul_ultrasphericalW hν hx_oo n]

end Papers.arxiv_2101_11809
