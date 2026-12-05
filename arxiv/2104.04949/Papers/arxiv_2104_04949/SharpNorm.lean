module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jianjun Jin and Shuan Tang, "Generalized Hilbert series operators", arXiv:2104.04949 (v1; Filomat
35 (2021), no. 13, 4577-4586), https://arxiv.org/abs/2104.04949. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2104_04949.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2104_04949.AuxEstimates

/-!
# Sharp Operator Norms and Generalized Hilbert Series Inequalities

This module establishes the sharp operator norm of the density-induced generalized Hilbert series
operator $H_g : l_\alpha^p \to l_\alpha^p$ for a non-negative, non-decreasing, bounded function
$g$ on $[0, 1)$ when $p > 1$ and $-1 < \alpha < p - 1$:
$$\|H_g\|_\alpha = \|g\|_\infty \frac{\pi}{\sin(\pi(1+\alpha)/p)}.$$
As consequences, we obtain the sharp generalized Hilbert series inequality with best constant
factor, Proposition 1.1 for the classical Hilbert series operator $H : l_\alpha^p \to l_\alpha^p$,
its unweighted specialization $\alpha = 0$ ($\|H\| = \pi / \sin(\pi / p)$), and concrete
intended-domain witnesses at $p = 2, \alpha = 0$.

## Main declarations

- `Papers.arxiv_2104_04949.weightedLpNorm_densityHilbertOp_le`: sharp upper norm estimate and
  absolute convergence of $H_g$ on $l_\alpha^p$.
- `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_densityMeasure`,
  `Papers.arxiv_2104_04949.densityHilbertCLM`, `Papers.arxiv_2104_04949.densityHilbertCLM_def`,
  `Papers.arxiv_2104_04949.densityHilbertCLM_apply`,
  `Papers.arxiv_2104_04949.norm_densityHilbertCLM_le`: boundedness, continuous linear map
  bundling, and upper norm bound for $H_g$.
- `Papers.arxiv_2104_04949.norm_densityHilbertCLM_eq`,
  `Papers.arxiv_2104_04949.sSup_weightedLpNorm_densityHilbertOp_eq`: exact operator norm formula
  for $H_g$ on $l_\alpha^p$ (without requiring $\|g\|_\infty > 0$).
- `Papers.arxiv_2104_04949.generalized_hilbert_inequality`,
  `Papers.arxiv_2104_04949.generalized_hilbert_inequality_nonneg`,
  `Papers.arxiv_2104_04949.generalized_hilbert_inequality_sharp`: generalized Hilbert series
  inequality and sharpness of its constant factor.
- `Papers.arxiv_2104_04949.isBoundedGenHilbertOp_unitIcoVolume`,
  `Papers.arxiv_2104_04949.hilbertCLM`, `Papers.arxiv_2104_04949.hilbertCLM_def`,
  `Papers.arxiv_2104_04949.hilbertCLM_apply`, `Papers.arxiv_2104_04949.norm_hilbertCLM_eq`,
  `Papers.arxiv_2104_04949.sSup_weightedLpNorm_hilbertOp_eq`,
  `Papers.arxiv_2104_04949.norm_hilbertCLM_zero`: exact operator norm of the classical Hilbert
  series operator $H$ on $l_\alpha^p$ and $l^p$.
- `Papers.arxiv_2104_04949.norm_hilbertCLM_two_zero_witness`,
  `Papers.arxiv_2104_04949.norm_densityHilbertCLM_id_two_zero_witness`: concrete evaluations at
  $p = 2, \alpha = 0$.

## Source correspondence

Corresponds to Proposition 1.1, Theorem 3.2, and Corollary 3.4 (Eq. (3.1)) of `arXiv:2104.04949v1`
(`main.tex`, lines 113–126 and 269–399). In the lower-bound proof of Theorem 3.2 (Eq. (3.10),
line 375), the decreasing tail sum over $m \ge \mathcal{N}+1$ is bounded above via
$\int_{\mathcal{N}}^\infty$ (`tsum_pnat_tail_le_integral_Ioi`).
-/

public section

namespace Papers.arxiv_2104_04949

open MeasureTheory Set Filter
open scoped ENNReal Topology Papers.arxiv_2104_04949

/-! ### Private Analytic Helpers -/

private lemma pnat_coe_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast n.pos

private lemma pnat_rpow_pos (n : ℕ+) (r : ℝ) : (0 : ℝ) < (n : ℝ) ^ r :=
  Real.rpow_pos_of_pos (pnat_coe_pos n) r

private lemma sin_pi_div_pos {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) :
    0 < Real.sin (Real.pi * (1 + α) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs0 : 0 < (1 + α) / p := div_pos (by linarith) hp0
  have hs1 : (1 + α) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  rw [mul_div_assoc]
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
    (by nlinarith [Real.pi_pos])

private lemma pi_div_sin_pos {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) :
    0 < Real.pi / Real.sin (Real.pi * (1 + α) / p) :=
  div_pos Real.pi_pos (sin_pi_div_pos hp hα0 hα1)

private lemma summable_iff_tsum_ofReal_lt_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Summable f ↔ (∑' i, ENNReal.ofReal (f i)) < ⊤ := by
  constructor
  · exact Summable.tsum_ofReal_lt_top
  · intro hlt
    have hnn : Summable (fun i ↦ (f i).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa [ENNReal.ofReal] using hlt.ne
    refine (NNReal.summable_coe.mpr hnn).congr fun i ↦ ?_
    exact Real.coe_toNNReal (f i) (hf i)

private lemma summable_pnat_rpow_of_lt_neg_one {r : ℝ} (hr : r < -1) :
    Summable fun n : ℕ+ ↦ (n : ℝ) ^ r :=
  (Real.summable_nat_rpow.mpr hr).comp_injective PNat.coe_injective

private lemma summable_pnat_tail_rpow {r : ℝ} (hr : r < -1) (N : ℕ) :
    Summable fun n : ℕ+ ↦ if N < (n : ℕ) then (n : ℝ) ^ r else 0 := by
  refine (summable_pnat_rpow_of_lt_neg_one hr).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs
    · exact (pnat_rpow_pos n r).le
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact (pnat_rpow_pos n r).le

private lemma antitoneOn_Ioi_rpow_neg {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun x : ℝ ↦ x ^ (-r)) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  dsimp only
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx r) (Real.rpow_le_rpow hx.le hxy hr)

/-- Key `ℝ≥0∞` Schur estimate for the unweighted Hilbert kernel `(m + n)⁻¹` on $l_\alpha^p$. -/
private lemma ennnorm_hilbert_tsum_le {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) :
    (∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α) *
        (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p) ≤
      ENNReal.ofReal ((Real.pi / Real.sin (Real.pi * (1 + α) / p)) ^ p *
        (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    dsimp only [q]
    field_simp [hp0.ne', hp1.ne']
    ring⟩
  have hq0 : 0 < q := hpq.symm.pos
  set B : ℝ := Real.pi / Real.sin (Real.pi * (1 + α) / p)
  have hB_eq : ProbabilityTheory.beta ((1 + α) / p) (1 - (1 + α) / p) = B := by
    have hs0 : 0 < (1 + α) / p := div_pos (by linarith) hp0
    have hs1 : (1 + α) / p < 1 := (div_lt_one hp0).mpr (by linarith)
    rw [beta_one_sub_eq_pi_div_sin hs0 hs1, ← mul_div_assoc]
  have hB_pos : 0 < B := pi_div_sin_pos hp hα0 hα1
  have h_inv_p_add : 1 / p + 1 / q = 1 := by
    simpa [one_div] using hpq.inv_add_inv_eq_one
  have h_one_sub : 1 - 1 / p = 1 / q := by linarith
  have h_pq : (p - 1) * q = p := by
    dsimp only [q]
    field_simp [hp1.ne']
  -- Step 1: Pointwise Hölder bound for each `m : ℕ+`
  have hstep1 : ∀ m : ℕ+,
      ENNReal.ofReal ((m : ℝ) ^ α) *
        (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p ≤
      ENNReal.ofReal (B ^ (p / q)) *
        ∑' n : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ))) *
          ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p)) * |a n| ^ p) := by
    intro m
    let u : ℕ+ → ℝ := fun n ↦
      ((1 / ((m : ℝ) + (n : ℝ))) *
        ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p))) ^ (1 / p) * |a n|
    let v : ℕ+ → ℝ := fun n ↦
      ((1 / ((m : ℝ) + (n : ℝ))) *
        ((m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + α) / p)) / (n : ℝ) ^ ((1 + α) / p))) ^ (1 / q)
    have hprod : ∀ n : ℕ+, |a n| / ((m : ℝ) + (n : ℝ)) = u n * v n := by
      intro n
      dsimp only [u, v]
      have hm : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
      have hn : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
      have hmn : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
      have hu1 : ((1 / ((m : ℝ) + (n : ℝ))) *
          ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p))) ^ (1 / p) =
          ((m : ℝ) + (n : ℝ)) ^ (-(1 / p)) * (n : ℝ) ^ (((1 + α) * (1 - 1 / p)) / p) *
            (m : ℝ) ^ (-((1 - (1 + α) / p) / p)) := by
        rw [Real.mul_rpow (one_div_nonneg.mpr hmn.le) (by positivity),
          one_div ((m : ℝ) + (n : ℝ)), Real.inv_rpow hmn.le, ← Real.rpow_neg hmn.le,
          Real.div_rpow (pnat_rpow_pos n _).le (pnat_rpow_pos m _).le,
          ← Real.rpow_mul hn.le, ← Real.rpow_mul hm.le,
          div_eq_mul_inv ((n : ℝ) ^ _), ← Real.rpow_neg hm.le]
        simp only [mul_one_div, mul_assoc]
      have hv1 : ((1 / ((m : ℝ) + (n : ℝ))) *
          ((m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + α) / p)) / (n : ℝ) ^ ((1 + α) / p))) ^ (1 / q) =
          ((m : ℝ) + (n : ℝ)) ^ (-(1 / q)) *
            (m : ℝ) ^ (((1 / (p - 1)) * (1 - (1 + α) / p)) / q) *
            (n : ℝ) ^ (-(((1 + α) / p) / q)) := by
        rw [Real.mul_rpow (one_div_nonneg.mpr hmn.le) (by positivity),
          one_div ((m : ℝ) + (n : ℝ)), Real.inv_rpow hmn.le, ← Real.rpow_neg hmn.le,
          Real.div_rpow (pnat_rpow_pos m _).le (pnat_rpow_pos n _).le,
          ← Real.rpow_mul hm.le, ← Real.rpow_mul hn.le,
          div_eq_mul_inv ((m : ℝ) ^ _), ← Real.rpow_neg hn.le]
        simp only [mul_one_div, mul_assoc]
      rw [hu1, hv1]
      have hexp_mn : -(1 / p) + -(1 / q) = -1 := by linarith
      have hexp_n : ((1 + α) * (1 - 1 / p)) / p + -(((1 + α) / p) / q) = 0 := by
        rw [h_one_sub]
        field_simp [hp0.ne', hq0.ne']
        ring
      have hexp_m : -((1 - (1 + α) / p) / p) + ((1 / (p - 1)) * (1 - (1 + α) / p)) / q = 0 := by
        field_simp [hp0.ne', hp1.ne', hq0.ne']
        nlinarith [h_pq]
      calc |a n| / ((m : ℝ) + (n : ℝ))
          = ((m : ℝ) + (n : ℝ)) ^ (-1 : ℝ) * (n : ℝ) ^ (0 : ℝ) * (m : ℝ) ^ (0 : ℝ) * |a n| := by
            rw [Real.rpow_neg_one, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one,
              div_eq_mul_inv, mul_comm]
        _ = (((m : ℝ) + (n : ℝ)) ^ (-(1 / p)) * ((m : ℝ) + (n : ℝ)) ^ (-(1 / q))) *
            ((n : ℝ) ^ (((1 + α) * (1 - 1 / p)) / p) * (n : ℝ) ^ (-(((1 + α) / p) / q))) *
            ((m : ℝ) ^ (-((1 - (1 + α) / p) / p)) *
              (m : ℝ) ^ (((1 / (p - 1)) * (1 - (1 + α) / p)) / q)) * |a n| := by
            rw [← Real.rpow_add hmn, hexp_mn, ← Real.rpow_add hn, hexp_n,
              ← Real.rpow_add hm, hexp_m]
        _ = _ := by ring
    have hholder : (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ≤
        (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) ^ (1 / p) *
          (∑' n : ℕ+, ENNReal.ofReal (v n) ^ q) ^ (1 / q) := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ+) hpq
        (f := fun n ↦ ENNReal.ofReal (u n)) (g := fun n ↦ ENNReal.ofReal (v n))
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
      simp only [lintegral_count, Pi.mul_apply] at h1
      refine (le_of_eq ?_).trans h1
      refine tsum_congr fun n ↦ ?_
      rw [hprod n, ENNReal.ofReal_mul (by dsimp only [u]; positivity)]
    have hu_pow : ∀ n : ℕ+, ENNReal.ofReal (u n) ^ p =
        ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ))) *
          ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p)) * |a n| ^ p) := by
      intro n
      rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp only [u]; positivity) hp0.le]
      congr 1
      dsimp only [u]
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hv_pow : ∀ n : ℕ+, ENNReal.ofReal (v n) ^ q =
        ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ)) ^ (1 + (α - α) / p)) *
          ((m : ℝ) ^ ((1 / (p - 1)) * (1 - (1 + α) / p)) / (n : ℝ) ^ ((1 + α) / p))) := by
      intro n
      rw [ENNReal.ofReal_rpow_of_nonneg (by dsimp only [v]; positivity) hq0.le]
      congr 1
      dsimp only [v]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one,
        sub_self, zero_div, add_zero, Real.rpow_one]
    have hv_tsum : (∑' n : ℕ+, ENNReal.ofReal (v n) ^ q) ≤
        ENNReal.ofReal (B * (m : ℝ) ^ ((1 - q) * α)) := by
      have hrew : (∑' n : ℕ+, ENNReal.ofReal (v n) ^ q) =
          ENNReal.ofReal (weightCoeff2 p α α m) := by
        rw [weightCoeff2_def, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
          (summable_weightCoeff2_term hp hα0 hα1 hα0 m)]
        exact tsum_congr hv_pow
      rw [hrew]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw := weightCoeff2_le hp hα0 hα1 hα0 m
      rwa [hB_eq] at hw
    have hpow_le : (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p ≤
        (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) *
          ENNReal.ofReal ((B * (m : ℝ) ^ ((1 - q) * α)) ^ (p / q)) := by
      calc (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p
          ≤ ((∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) ^ (1 / p) *
              (∑' n : ℕ+, ENNReal.ofReal (v n) ^ q) ^ (1 / q)) ^ p :=
            ENNReal.rpow_le_rpow hholder hp0.le
        _ = ((∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) ^ (1 / p)) ^ p *
              ((∑' n : ℕ+, ENNReal.ofReal (v n) ^ q) ^ (1 / q)) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ = (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) *
              (∑' n : ℕ+, ENNReal.ofReal (v n) ^ q) ^ (p / q) := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
              ← ENNReal.rpow_mul, one_div_mul_eq_div]
        _ ≤ (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) *
              (ENNReal.ofReal (B * (m : ℝ) ^ ((1 - q) * α))) ^ (p / q) := by
            gcongr
        _ = (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) *
              ENNReal.ofReal ((B * (m : ℝ) ^ ((1 - q) * α)) ^ (p / q)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    have hm_cancel : (m : ℝ) ^ α * (B * (m : ℝ) ^ ((1 - q) * α)) ^ (p / q) = B ^ (p / q) := by
      rw [Real.mul_rpow hB_pos.le (pnat_rpow_pos m _).le,
        ← Real.rpow_mul (pnat_coe_pos m).le]
      have hexp : α + ((1 - q) * α) * (p / q) = 0 := by
        have h1 : (1 - q) * (p / q) = -1 := by
          have : q - 1 = q / p := by
            dsimp only [q]
            field_simp [hp0.ne', hp1.ne']
            ring
          field_simp [hq0.ne']
          linarith [h_pq]
        calc α + ((1 - q) * α) * (p / q) = α * (1 + (1 - q) * (p / q)) := by ring
          _ = α * (1 + -1) := by rw [h1]
          _ = 0 := by ring
      calc (m : ℝ) ^ α * (B ^ (p / q) * (m : ℝ) ^ ((1 - q) * α * (p / q)))
          = B ^ (p / q) * ((m : ℝ) ^ α * (m : ℝ) ^ ((1 - q) * α * (p / q))) := by ring
        _ = B ^ (p / q) * (m : ℝ) ^ (α + ((1 - q) * α) * (p / q)) := by
            rw [← Real.rpow_add (pnat_coe_pos m)]
        _ = B ^ (p / q) := by rw [hexp, Real.rpow_zero, mul_one]
    calc ENNReal.ofReal ((m : ℝ) ^ α) *
            (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p
        ≤ ENNReal.ofReal ((m : ℝ) ^ α) *
            ((∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) *
              ENNReal.ofReal ((B * (m : ℝ) ^ ((1 - q) * α)) ^ (p / q))) := by
          gcongr
      _ = (ENNReal.ofReal ((m : ℝ) ^ α) *
            ENNReal.ofReal ((B * (m : ℝ) ^ ((1 - q) * α)) ^ (p / q))) *
            (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) := by ring
      _ = ENNReal.ofReal (B ^ (p / q)) * (∑' n : ℕ+, ENNReal.ofReal (u n) ^ p) := by
          rw [← ENNReal.ofReal_mul (pnat_rpow_pos m _).le, hm_cancel]
      _ = ENNReal.ofReal (B ^ (p / q)) *
            ∑' n : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ))) *
              ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p)) * |a n| ^ p) := by
          congr 1
          exact tsum_congr hu_pow
  -- Step 2: Sum over `m : ℕ+`, apply Tonelli (`tsum_comm`), and apply `weightCoeff1_le`
  have hB_pow : B ^ (p / q) * B = B ^ p := by
    have hexp : p / q + 1 = p := by
      have h1 : p / q = p - 1 := by
        dsimp only [q]
        field_simp [hp0.ne', hp1.ne']
      linarith
    calc B ^ (p / q) * B = B ^ (p / q) * B ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = B ^ (p / q + 1) := (Real.rpow_add hB_pos _ _).symm
      _ = B ^ p := by rw [hexp]
  calc (∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α) *
          (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p)
      ≤ ∑' m : ℕ+, ENNReal.ofReal (B ^ (p / q)) *
          ∑' n : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ))) *
            ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p)) * |a n| ^ p) :=
        tsum_le_tsum hstep1
    _ = ENNReal.ofReal (B ^ (p / q)) *
          ∑' m : ℕ+, ∑' n : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ))) *
            ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p)) * |a n| ^ p) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (B ^ (p / q)) *
          ∑' n : ℕ+, ∑' m : ℕ+, ENNReal.ofReal ((1 / ((m : ℝ) + (n : ℝ))) *
            ((n : ℝ) ^ ((1 + α) * (1 - 1 / p)) / (m : ℝ) ^ (1 - (1 + α) / p)) * |a n| ^ p) := by
        rw [tsum_comm]
    _ = ENNReal.ofReal (B ^ (p / q)) *
          ∑' n : ℕ+, ENNReal.ofReal (|a n| ^ p) * ENNReal.ofReal (weightCoeff1 p α α n) := by
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [weightCoeff1_def, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
          (summable_weightCoeff1_term hp hα1 hα0 hα1 n), ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
          sub_self, zero_div, add_zero, Real.rpow_one, mul_comm (|a n| ^ p)]
    _ ≤ ENNReal.ofReal (B ^ (p / q)) *
          ∑' n : ℕ+, ENNReal.ofReal (|a n| ^ p) * ENNReal.ofReal (B * (n : ℝ) ^ α) := by
        gcongr with n
        have hw := weightCoeff1_le hp hα1 hα0 hα1 n
        rwa [hB_eq] at hw
    _ = ENNReal.ofReal (B ^ p) *
          ∑' n : ℕ+, ENNReal.ofReal ((n : ℝ) ^ α * |a n| ^ p) := by
        have hrew : (∑' n : ℕ+, ENNReal.ofReal (|a n| ^ p) * ENNReal.ofReal (B * (n : ℝ) ^ α)) =
            ENNReal.ofReal B * ∑' n : ℕ+, ENNReal.ofReal ((n : ℝ) ^ α * |a n| ^ p) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
            ← ENNReal.ofReal_mul hB_pos.le]
          congr 1
          ring
        rw [hrew, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hB_pow]
    _ = ENNReal.ofReal (B ^ p * ∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) := by
        rw [memWeightedLp_def] at ha
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) ha,
          ← ENNReal.ofReal_mul (by positivity)]

/-! ### Upper Bound and Boundedness for $H_g : l_\alpha^p \to l_\alpha^p$ -/

/-- Upper norm estimate and absolute convergence for the density-induced generalized Hilbert
operator $H_g : l_\alpha^p \to l_\alpha^p$ when `1 < p`, `-1 < α < p - 1`, and `g` is
non-negative, non-decreasing, and bounded on `[0, 1)`. -/
theorem weightedLpNorm_densityHilbertOp_le {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t) (hg_mono : Monotone g)
    (hg_bdd : BddAbove (Set.range g)) {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) :
    (∀ m : ℕ+, (∑' n : ℕ+, borelMoment (densityMeasure g) (m + n) * ENNReal.ofReal |a n|) < ⊤) ∧
      MemWeightedLp p α (densityHilbertOp g a) ∧
      weightedLpNorm p α (densityHilbertOp g a) ≤
        supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) * weightedLpNorm p α a := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg_meas : Measurable g := hg_mono.measurable
  have hM : 0 ≤ supNormIco g := supNormIco_nonneg hg_nonneg hg_bdd
  have hB : 0 < Real.pi / Real.sin (Real.pi * (1 + α) / p) := pi_div_sin_pos hp hα0 hα1
  have hmain := ennnorm_hilbert_tsum_le hp hα0 hα1 ha
  have hsum_lt_top : (∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α) *
      (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p) < ⊤ :=
    hmain.trans_lt ENNReal.ofReal_lt_top
  have hrow_hilbert_lt_top : ∀ m : ℕ+,
      (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) < ⊤ := by
    intro m
    have hm_le : ENNReal.ofReal ((m : ℝ) ^ α) *
        (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p < ⊤ :=
      (le_tsum (f := fun m : ℕ+ ↦ ENNReal.ofReal ((m : ℝ) ^ α) *
        (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p) m).trans_lt hsum_lt_top
    have hm_pos : ENNReal.ofReal ((m : ℝ) ^ α) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pnat_rpow_pos m α
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hm_pos] at hm_le
    exact lt_irrefl ⊤ hm_le
  have hrow_le : ∀ m : ℕ+,
      (∑' n : ℕ+, borelMoment (densityMeasure g) (m + n) * ENNReal.ofReal |a n|) ≤
        ENNReal.ofReal (supNormIco g) *
          ∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ))) := by
    intro m
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    rw [borelMoment_densityMeasure hg_nonneg hg_bdd hg_meas (m + n),
      ← ENNReal.ofReal_mul (lambdaMoment_nonneg hg_nonneg (m + n)),
      ← ENNReal.ofReal_mul hM]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlam := lambdaMoment_le_supNormIco_div hg_nonneg hg_bdd hg_meas (m + n)
    rw [PNat.add_coe, Nat.cast_add] at hlam
    calc lambdaMoment g (m + n) * |a n|
        ≤ (supNormIco g / ((m : ℝ) + (n : ℝ))) * |a n| :=
          mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
      _ = supNormIco g * (|a n| / ((m : ℝ) + (n : ℝ))) := by ring
  have hconv : ∀ m : ℕ+,
      (∑' n : ℕ+, borelMoment (densityMeasure g) (m + n) * ENNReal.ofReal |a n|) < ⊤ := fun m ↦
    (hrow_le m).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hrow_hilbert_lt_top m))
  have hpointwise : ∀ m : ℕ+,
      ENNReal.ofReal |densityHilbertOp g a m| ≤
        ENNReal.ofReal (supNormIco g) *
          ∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ))) := by
    intro m
    have hsumm_abs : Summable fun n : ℕ+ ↦ lambdaMoment g (m + n) * |a n| := by
      rw [summable_iff_tsum_ofReal_lt_top
        (fun n ↦ mul_nonneg (lambdaMoment_nonneg hg_nonneg (m + n)) (abs_nonneg _))]
      have heq : (∑' n : ℕ+, ENNReal.ofReal (lambdaMoment g (m + n) * |a n|)) =
          ∑' n : ℕ+, borelMoment (densityMeasure g) (m + n) * ENNReal.ofReal |a n| := by
        refine tsum_congr fun n ↦ ?_
        rw [borelMoment_densityMeasure hg_nonneg hg_bdd hg_meas (m + n),
          ENNReal.ofReal_mul (lambdaMoment_nonneg hg_nonneg (m + n))]
      rw [heq]
      exact hconv m
    have hsumm_norm : Summable fun n : ℕ+ ↦ ‖lambdaMoment g (m + n) * a n‖ := by
      refine hsumm_abs.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lambdaMoment_nonneg hg_nonneg (m + n))]
    have habs : |densityHilbertOp g a m| ≤ ∑' n : ℕ+, lambdaMoment g (m + n) * |a n| := by
      rw [densityHilbertOp_def]
      calc |∑' n : ℕ+, lambdaMoment g (m + n) * a n|
          = ‖∑' n : ℕ+, lambdaMoment g (m + n) * a n‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' n : ℕ+, ‖lambdaMoment g (m + n) * a n‖ := norm_tsum_le_tsum_norm hsumm_norm
        _ = ∑' n : ℕ+, lambdaMoment g (m + n) * |a n| := by
            refine tsum_congr fun n ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lambdaMoment_nonneg hg_nonneg (m + n))]
    calc ENNReal.ofReal |densityHilbertOp g a m|
        ≤ ENNReal.ofReal (∑' n : ℕ+, lambdaMoment g (m + n) * |a n|) :=
          ENNReal.ofReal_le_ofReal habs
      _ = ∑' n : ℕ+, borelMoment (densityMeasure g) (m + n) * ENNReal.ofReal |a n| := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (lambdaMoment_nonneg hg_nonneg (m + n)) (abs_nonneg _)) hsumm_abs]
          refine tsum_congr fun n ↦ ?_
          rw [borelMoment_densityMeasure hg_nonneg hg_bdd hg_meas (m + n),
            ENNReal.ofReal_mul (lambdaMoment_nonneg hg_nonneg (m + n))]
      _ ≤ ENNReal.ofReal (supNormIco g) *
            ∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ))) := hrow_le m
  have htsum_enorm : (∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α * |densityHilbertOp g a m| ^ p)) ≤
      ENNReal.ofReal ((supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p *
        (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p)) := by
    calc (∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α * |densityHilbertOp g a m| ^ p))
        = ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α) *
            (ENNReal.ofReal |densityHilbertOp g a m|) ^ p := by
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.ofReal_mul (pnat_rpow_pos m α).le,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      _ ≤ ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α) *
            (ENNReal.ofReal (supNormIco g) *
              ∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p := by
          refine tsum_le_tsum fun m ↦ ?_
          gcongr
          exact hpointwise m
      _ = ENNReal.ofReal (supNormIco g ^ p) *
            ∑' m : ℕ+, ENNReal.ofReal ((m : ℝ) ^ α) *
              (∑' n : ℕ+, ENNReal.ofReal (|a n| / ((m : ℝ) + (n : ℝ)))) ^ p := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_nonneg hM hp0.le]
          ring
      _ ≤ ENNReal.ofReal (supNormIco g ^ p) *
            ENNReal.ofReal ((Real.pi / Real.sin (Real.pi * (1 + α) / p)) ^ p *
              (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p)) := by
          gcongr
      _ = ENNReal.ofReal ((supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p *
            (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hM hB.le, mul_assoc]
  have hmem : MemWeightedLp p α (densityHilbertOp g a) := by
    rw [memWeightedLp_def, summable_iff_tsum_ofReal_lt_top (fun m ↦ by positivity)]
    exact htsum_enorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hconv, hmem, ?_⟩
  have htsum_real : (∑' m : ℕ+, (m : ℝ) ^ α * |densityHilbertOp g a m| ^ p) ≤
      (supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p *
        (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) := by
    rw [memWeightedLp_def] at hmem
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hmem] at htsum_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (tsum_nonneg fun n ↦ by positivity))).mp htsum_enorm
  rw [weightedLpNorm_def, weightedLpNorm_def]
  calc (∑' m : ℕ+, (m : ℝ) ^ α * |densityHilbertOp g a m| ^ p) ^ (1 / p)
      ≤ ((supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p *
          (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow (tsum_nonneg fun m ↦ by positivity) htsum_real (by positivity)
    _ = ((supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p) ^ (1 / p) *
          (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (tsum_nonneg fun n ↦ by positivity)
    _ = supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) *
          (∑' n : ℕ+, (n : ℝ) ^ α * |a n| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The density-induced generalized Hilbert operator $H_g$ is bounded from $l_\alpha^p$ into
itself for `1 < p`, `-1 < α < p - 1`, and non-negative, non-decreasing, bounded `g` on `[0, 1)`.
-/
theorem isBoundedGenHilbertOp_densityMeasure {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) :
    IsBoundedGenHilbertOp (densityMeasure g) p α α := by
  have hg_eq := genHilbertOp_densityMeasure hg_nonneg hg_bdd hg_mono.measurable
  rw [isBoundedGenHilbertOp_def]
  refine ⟨fun a ha ↦ ?_,
    supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)),
    mul_nonneg (supNormIco_nonneg hg_nonneg hg_bdd) (pi_div_sin_pos hp hα0 hα1).le,
    fun a ha ↦ ?_⟩
  · have h := weightedLpNorm_densityHilbertOp_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd ha
    rw [hg_eq]
    exact ⟨h.1, h.2.1⟩
  · rw [hg_eq]
    exact (weightedLpNorm_densityHilbertOp_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd ha).2.2

/-- The density-induced generalized Hilbert series operator $H_g$ bundled as a continuous linear
map on the Banach space `WeightedSeqLp (ENNReal.ofReal p) α`. -/
noncomputable def densityHilbertCLM {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) :
    WeightedSeqLp (ENNReal.ofReal p) α →L[ℝ] WeightedSeqLp (ENNReal.ofReal p) α :=
  (isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 hg_nonneg hg_mono hg_bdd).toCLM hp.le

/-- Definitional unfolding of `densityHilbertCLM`. -/
theorem densityHilbertCLM_def {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) :
    densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd =
      (isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 hg_nonneg hg_mono hg_bdd).toCLM hp.le := by
  rw [densityHilbertCLM]

/-- Coordinatewise action of `densityHilbertCLM`. -/
@[simp]
theorem densityHilbertCLM_apply {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g))
    (x : WeightedSeqLp (ENNReal.ofReal p) α) (m : ℕ+) :
    (densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd x : ℕ+ → ℝ) m =
      densityHilbertOp g (x : ℕ+ → ℝ) m := by
  rw [densityHilbertCLM_def, IsBoundedGenHilbertOp.toCLM_apply,
    genHilbertOp_densityMeasure hg_nonneg hg_bdd hg_mono.measurable]

/-- Upper bound on the operator norm of `densityHilbertCLM`. -/
theorem norm_densityHilbertCLM_le {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) :
    ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖ ≤
      supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) := by
  rw [densityHilbertCLM_def]
  refine (isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 hg_nonneg hg_mono hg_bdd).norm_toCLM_le
    hp.le (mul_nonneg (supNormIco_nonneg hg_nonneg hg_bdd) (pi_div_sin_pos hp hα0 hα1).le)
    fun a ha ↦ ?_
  rw [genHilbertOp_densityMeasure hg_nonneg hg_bdd hg_mono.measurable]
  exact (weightedLpNorm_densityHilbertOp_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd ha).2.2

/-! ### Sharp Lower Bound and Exact Operator Norm for $H_g$ -/

/-- Eventual lower bound on moments $\Lambda_g[m + n]$ for a non-negative, non-decreasing, bounded
function $g$ on `[0, 1)`: for any `0 < ε < supNormIco g`, there exists `N ≥ 1` such that
`Lambda_g[m + n] ≥ (supNormIco g - ε) / (m + n)` for all `n > N` and all `m : ℕ+`. -/
private lemma exists_nat_lambdaMoment_ge {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) {ε : ℝ} (hε0 : 0 < ε)
    (hεM : ε < supNormIco g) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m n : ℕ+, N < (n : ℕ) →
      (supNormIco g - ε) / ((m : ℝ) + (n : ℝ)) ≤ lambdaMoment g (m + n) := by
  set M : ℝ := supNormIco g
  have hM_half_pos : 0 < M - ε / 2 := by linarith
  have hlt : M - ε / 2 < sSup (Set.range g) := by
    rw [← supNormIco_eq_sSup_range hg_nonneg]
    linarith
  have hne : (Set.range g).Nonempty := ⟨g ⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨_, rfl⟩⟩
  rcases exists_lt_of_lt_csSup hne hlt with ⟨_, ⟨j₀, rfl⟩, hj₀⟩
  set j : ℝ := max (j₀ : ℝ) (1 / 2)
  have hj0 : 0 < j := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hj1 : j < 1 := max_lt j₀.2.2 (by norm_num)
  have hg_ge : ∀ t : Set.Ico (0 : ℝ) 1, j ≤ (t : ℝ) → M - ε / 2 ≤ g t := by
    intro t ht
    have hle : j₀ ≤ t := (le_max_left (j₀ : ℝ) (1 / 2)).trans ht
    exact hj₀.le.trans (hg_mono hle)
  have hmoment_ge : ∀ k : ℕ+,
      (M - ε / 2) * (1 - j ^ (k : ℕ)) / (k : ℝ) ≤ lambdaMoment g k := by
    intro k
    have hmeas_pow : Measurable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((k : ℕ) - 1)) :=
      (continuous_subtype_val.pow _).measurable
    have hint_g : Integrable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((k : ℕ) - 1) * g t)
        unitIcoVolume := by
      refine Integrable.of_bound (hmeas_pow.mul hg_mono.measurable).aestronglyMeasurable M ?_
      refine ae_of_all _ fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg t.2.1 _) (hg_nonneg t))]
      calc (t : ℝ) ^ ((k : ℕ) - 1) * g t
          ≤ 1 * M := mul_le_mul (pow_le_one₀ t.2.1 t.2.2.le)
            (le_supNormIco hg_nonneg hg_bdd t) (hg_nonneg t) zero_le_one
        _ = M := one_mul _
    set S : Set (Set.Ico (0 : ℝ) 1) := {t : Set.Ico (0 : ℝ) 1 | j ≤ (t : ℝ)}
    have hS_meas : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
    have hint_c : Integrable (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ) ^ ((k : ℕ) - 1) * (M - ε / 2))
        unitIcoVolume := by
      refine Integrable.of_bound (hmeas_pow.mul measurable_const).aestronglyMeasurable
        (M - ε / 2) ?_
      refine ae_of_all _ fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg t.2.1 _) hM_half_pos.le)]
      calc (t : ℝ) ^ ((k : ℕ) - 1) * (M - ε / 2)
          ≤ 1 * (M - ε / 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ t.2.1 t.2.2.le)
            hM_half_pos.le
        _ = M - ε / 2 := one_mul _
    have h1 : (∫ t in S, (t : ℝ) ^ ((k : ℕ) - 1) * (M - ε / 2) ∂unitIcoVolume) ≤
        lambdaMoment g k := by
      rw [lambdaMoment_def]
      calc (∫ t in S, (t : ℝ) ^ ((k : ℕ) - 1) * (M - ε / 2) ∂unitIcoVolume)
          ≤ ∫ t in S, (t : ℝ) ^ ((k : ℕ) - 1) * g t ∂unitIcoVolume := by
            refine setIntegral_mono_on hint_c.integrableOn hint_g.integrableOn hS_meas ?_
            intro t ht
            exact mul_le_mul_of_nonneg_left (hg_ge t ht) (pow_nonneg t.2.1 _)
        _ ≤ ∫ t, (t : ℝ) ^ ((k : ℕ) - 1) * g t ∂unitIcoVolume :=
            setIntegral_le_integral hint_g
              (ae_of_all _ fun t ↦ mul_nonneg (pow_nonneg t.2.1 _) (hg_nonneg t))
    have h2 : (∫ t in S, (t : ℝ) ^ ((k : ℕ) - 1) * (M - ε / 2) ∂unitIcoVolume) =
        (M - ε / 2) * (1 - j ^ (k : ℕ)) / (k : ℝ) := by
      rw [integral_mul_const, mul_comm _ (M - ε / 2), ← integral_indicator hS_meas,
        integral_unitIcoVolume]
      have hcongr : (∫ x in Set.Ico (0 : ℝ) 1,
          (if h : x ∈ Set.Ico (0 : ℝ) 1 then S.indicator (fun t : Set.Ico (0 : ℝ) 1 ↦
            (t : ℝ) ^ ((k : ℕ) - 1)) ⟨x, h⟩ else 0)) =
          ∫ x in Set.Ico j 1, x ^ ((k : ℕ) - 1) := by
        have hsub : Set.Ico j 1 ⊆ Set.Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hj0.le.trans hx.1, hx.2⟩
        rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico]
        congr 1
        ext x
        by_cases hx0 : x ∈ Set.Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx0]
          simp only [hx0, ↓reduceDIte]
          by_cases hxj : j ≤ x
          · have hxmem : x ∈ Set.Ico j 1 := ⟨hxj, hx0.2⟩
            rw [Set.indicator_of_mem hxmem, Set.indicator_of_mem (show ⟨x, hx0⟩ ∈ S from hxj)]
          · have hxnot : x ∉ Set.Ico j 1 := fun h ↦ hxj h.1
            rw [Set.indicator_of_notMem hxnot, Set.indicator_of_notMem (show ⟨x, hx0⟩ ∉ S from hxj)]
        · have hxnot : x ∉ Set.Ico j 1 := fun h ↦ hx0 (hsub h)
          rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hxnot]
      have hcast : (((k : ℕ) - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel k.pos
      rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hj1.le, integral_pow,
        Nat.sub_add_cancel k.pos, hcast, one_pow, mul_div_assoc]
    exact h2 ▸ h1
  have htend : Tendsto (fun n : ℕ ↦ j ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hj0.le hj1
  have hδ_pos : 0 < (ε / 2) / (M - ε / 2) := div_pos (half_pos hε0) hM_half_pos
  have hev : ∀ᶠ n : ℕ in atTop, j ^ n < (ε / 2) / (M - ε / 2) :=
    htend.eventually (gt_mem_nhds hδ_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun m n hn ↦ ?_⟩
  have hge := hmoment_ge (m + n)
  rw [PNat.add_coe, Nat.cast_add] at hge
  have hn_ge : N₀ ≤ (n : ℕ) := (le_max_left N₀ 1).trans hn.le
  have hjpow : j ^ ((m : ℕ) + (n : ℕ)) ≤ j ^ (n : ℕ) :=
    pow_le_pow_of_le_one hj0.le hj1.le (Nat.le_add_left _ _)
  have hjn : j ^ (n : ℕ) ≤ (ε / 2) / (M - ε / 2) := (hN₀ (n : ℕ) hn_ge).le
  have hnum : M - ε ≤ (M - ε / 2) * (1 - j ^ ((m : ℕ) + (n : ℕ))) := by
    have h1 : 1 - (ε / 2) / (M - ε / 2) ≤ 1 - j ^ ((m : ℕ) + (n : ℕ)) := by
      linarith [hjpow.trans hjn]
    have h2 : (M - ε / 2) * (1 - (ε / 2) / (M - ε / 2)) = M - ε := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hM_half_pos.ne']
      ring
    calc M - ε = (M - ε / 2) * (1 - (ε / 2) / (M - ε / 2)) := h2.symm
      _ ≤ (M - ε / 2) * (1 - j ^ ((m : ℕ) + (n : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 hM_half_pos.le
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hge

/-- Pointwise lower bound for the tail integral
`∫ t in ((N + 1) / m, ∞), (1 + t)⁻¹ * t ^ (-s)` using splitting and Bernoulli's inequality. -/
private lemma tail_integral_rpow_ge {p s c : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    (hc : 0 < c) :
    (Real.pi / Real.sin (Real.pi * s)) ^ p *
        (1 - p * (c ^ (1 - s) / (1 - s)) / (Real.pi / Real.sin (Real.pi * s))) ≤
      (∫ t in Set.Ioi c, (1 + t)⁻¹ * t ^ (-s)) ^ p := by
  set D : ℝ := Real.pi / Real.sin (Real.pi * s)
  set h : ℝ → ℝ := fun t ↦ (1 + t)⁻¹ * t ^ (-s)
  have hD_pos : 0 < D :=
    div_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
      (by nlinarith [Real.pi_pos]))
  have hint_all : IntegrableOn h (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_inv_one_add_mul_rpow hs0 hs1
  have hD_eq : ∫ t in Set.Ioi (0 : ℝ), h t = D :=
    integral_Ioi_inv_one_add_mul_rpow hs0 hs1
  have hsplit : (∫ t in Set.Ioc (0 : ℝ) c, h t) + (∫ t in Set.Ioi c, h t) = D := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi hc.le)),
      Set.Ioc_union_Ioi_eq_Ioi hc.le, hD_eq]
  set E : ℝ := ∫ t in Set.Ioc (0 : ℝ) c, h t
  have htail_nonneg : 0 ≤ ∫ t in Set.Ioi c, h t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 < t := hc.trans ht
      dsimp only [h]
      positivity
  have htail_eq : ∫ t in Set.Ioi c, h t = D - E := by linarith
  have hED : E ≤ D := by linarith
  have hE_le : E ≤ c ^ (1 - s) / (1 - s) := by
    have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Set.Ioc (0 : ℝ) c) :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -s) (by linarith)).1
    have h1 : E ≤ ∫ t in Set.Ioc (0 : ℝ) c, t ^ (-s) := by
      refine setIntegral_mono_on (hint_all.mono_set Set.Ioc_subset_Ioi_self) hint_pow
        measurableSet_Ioc fun t ht ↦ ?_
      dsimp only [h]
      have hinv : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ht.1])
      calc (1 + t)⁻¹ * t ^ (-s) ≤ 1 * t ^ (-s) :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg ht.1.le _)
        _ = t ^ (-s) := one_mul _
    have h2 : ∫ t in Set.Ioc (0 : ℝ) c, t ^ (-s) = c ^ (1 - s) / (1 - s) := by
      rw [← intervalIntegral.integral_of_le hc.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -s))]
      have hexp : -s + 1 = 1 - s := by ring
      rw [hexp, Real.zero_rpow (sub_pos.mpr hs1).ne', sub_zero]
    exact h1.trans_eq h2
  have hbern : 1 - p * (E / D) ≤ (1 - E / D) ^ p :=
    one_sub_mul_le_rpow_one_sub hp.le ((div_le_one hD_pos).mpr hED)
  have hfactor : D - E = D * (1 - E / D) := by
    field_simp [hD_pos.ne']
  have h1_le : 1 - p * (c ^ (1 - s) / (1 - s)) / D ≤ 1 - p * (E / D) := by
    have hdiv : E / D ≤ (c ^ (1 - s) / (1 - s)) / D := div_le_div_of_nonneg_right hE_le hD_pos.le
    have hmul : p * (E / D) ≤ p * ((c ^ (1 - s) / (1 - s)) / D) :=
      mul_le_mul_of_nonneg_left hdiv (by linarith)
    linarith [mul_div_assoc p (c ^ (1 - s) / (1 - s)) D]
  rw [htail_eq, hfactor, Real.mul_rpow hD_pos.le (sub_nonneg.mpr ((div_le_one hD_pos).mpr hED))]
  exact mul_le_mul_of_nonneg_left (h1_le.trans hbern) (Real.rpow_nonneg hD_pos.le p)

/-- Fixed-`τ` lower bound on `‖densityHilbertCLM‖ ^ p` obtained from the test sequence
`aHat n = (τ * N^τ)^(1/p) * n^(-(1+α+τ)/p)` for `n > N`. -/
private lemma opNorm_rpow_ge_of_tau {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) {ε : ℝ} (hεM : ε < supNormIco g)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hlam : ∀ m n : ℕ+, N < (n : ℕ) →
      (supNormIco g - ε) / ((m : ℝ) + (n : ℝ)) ≤ lambdaMoment g (m + n))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < p - 1 - α) :
    ((supNormIco g - ε) * (Real.pi / Real.sin (Real.pi * ((1 + α + τ) / p)))) ^ p *
        (((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ τ -
          τ * (p * ((N + 1 : ℕ) : ℝ) ^ (1 - (1 + α + τ) / p) /
            ((1 - (1 + α + τ) / p) * (Real.pi / Real.sin (Real.pi * ((1 + α + τ) / p))))) /
            ((τ + (1 - (1 + α + τ) / p)) * (N : ℝ) ^ (1 - (1 + α + τ) / p))) ≤
      ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set s : ℝ := (1 + α + τ) / p
  have hs0 : 0 < s := div_pos (by linarith) hp0
  have hs1 : s < 1 := (div_lt_one hp0).mpr (by linarith)
  set δ : ℝ := 1 - s
  have hδ0 : 0 < δ := sub_pos.mpr hs1
  set D : ℝ := Real.pi / Real.sin (Real.pi * s)
  have hD_pos : 0 < D :=
    div_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0)
      (by nlinarith [Real.pi_pos]))
  set Mε : ℝ := supNormIco g - ε
  have hMε_pos : 0 < Mε := sub_pos.mpr hεM
  set Cτ : ℝ := (τ * (N : ℝ) ^ τ) ^ (1 / p)
  have hCτ_pos : 0 < Cτ := Real.rpow_pos_of_pos (mul_pos hτ0 (Real.rpow_pos_of_pos hN_pos τ)) _
  have hCτ_pow : Cτ ^ p = τ * (N : ℝ) ^ τ := by
    dsimp only [Cτ]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  -- Define the test sequence `aHat`
  let aHat : ℕ+ → ℝ := fun n ↦ if N < (n : ℕ) then Cτ * (n : ℝ) ^ (-s) else 0
  have haHat_term : ∀ n : ℕ+, (n : ℝ) ^ α * |aHat n| ^ p =
      (τ * (N : ℝ) ^ τ) * (if N < (n : ℕ) then (n : ℝ) ^ (-1 - τ) else 0) := by
    intro n
    dsimp only [aHat]
    split_ifs with h
    · rw [abs_of_nonneg (mul_nonneg hCτ_pos.le (pnat_rpow_pos n (-s)).le),
        Real.mul_rpow hCτ_pos.le (pnat_rpow_pos n (-s)).le, hCτ_pow,
        ← Real.rpow_mul (pnat_coe_pos n).le]
      have hexp : α + (-s) * p = -1 - τ := by
        dsimp only [s]
        field_simp [hp0.ne']
        ring
      calc (n : ℝ) ^ α * (τ * (N : ℝ) ^ τ * (n : ℝ) ^ (-s * p))
          = (τ * (N : ℝ) ^ τ) * ((n : ℝ) ^ α * (n : ℝ) ^ (-s * p)) := by ring
        _ = (τ * (N : ℝ) ^ τ) * (n : ℝ) ^ (α + (-s) * p) := by
            rw [← Real.rpow_add (pnat_coe_pos n)]
        _ = (τ * (N : ℝ) ^ τ) * (n : ℝ) ^ (-1 - τ) := by rw [hexp]
    · rw [abs_zero, Real.zero_rpow hp0.ne', mul_zero, mul_zero]
  have haHat_mem : MemWeightedLp p α aHat := by
    rw [memWeightedLp_def]
    refine ((summable_pnat_tail_rpow (r := -1 - τ) (by linarith) N).mul_left
      (τ * (N : ℝ) ^ τ)).congr fun n ↦ (haHat_term n).symm
  have haHat_norm_le : weightedLpNorm p α aHat ≤ 1 := by
    have htsum_le : (∑' n : ℕ+, (n : ℝ) ^ α * |aHat n| ^ p) ≤ 1 := by
      have heq : (∑' n : ℕ+, (n : ℝ) ^ α * |aHat n| ^ p) =
          (τ * (N : ℝ) ^ τ) * ∑' n : ℕ+, (if N < (n : ℕ) then (n : ℝ) ^ (-1 - τ) else 0) := by
        rw [← tsum_mul_left]
        exact tsum_congr haHat_term
      rw [heq]
      have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-1 - τ)) (Set.Ici (N : ℝ)) := by
        have h1 : (fun x : ℝ ↦ x ^ (-1 - τ)) = fun x : ℝ ↦ x ^ (-(1 + τ)) := by
          ext x; congr 1; ring
        rw [h1]
        exact (antitoneOn_Ioi_rpow_neg (by linarith)).mono fun x hx ↦ hN_pos.trans_le hx
      have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - τ)) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos
      have htail := tsum_pnat_tail_le_integral_Ioi hanti
        (fun x hx ↦ Real.rpow_nonneg (hN_pos.trans hx).le _) hint
      rw [integral_Ioi_rpow_neg_one_sub hN_pos hτ0] at htail
      calc (τ * (N : ℝ) ^ τ) * ∑' n : ℕ+, (if N < (n : ℕ) then (n : ℝ) ^ (-1 - τ) else 0)
          ≤ (τ * (N : ℝ) ^ τ) * (τ * (N : ℝ) ^ τ)⁻¹ :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 1 := mul_inv_cancel₀ (mul_pos hτ0 (Real.rpow_pos_of_pos hN_pos τ)).ne'
    rw [weightedLpNorm_def]
    calc (∑' n : ℕ+, (n : ℝ) ^ α * |aHat n| ^ p) ^ (1 / p)
        ≤ (1 : ℝ) ^ (1 / p) :=
          Real.rpow_le_rpow (tsum_nonneg fun n ↦ by positivity) htsum_le (by positivity)
      _ = 1 := Real.one_rpow _
  -- Relate `weightedLpNorm p α (densityHilbertOp g aHat)` to `‖densityHilbertCLM ...‖`
  set T := densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd
  have hnorm_le_T : weightedLpNorm p α (densityHilbertOp g aHat) ≤ ‖T‖ := by
    have hfun : (T (toWeightedSeqLp hp0 α aHat haHat_mem) : ℕ+ → ℝ) =
        densityHilbertOp g aHat := by
      ext m
      rw [densityHilbertCLM_apply]
      congr 1
      ext n
      exact toWeightedSeqLp_apply hp0 α aHat haHat_mem n
    calc weightedLpNorm p α (densityHilbertOp g aHat)
        = ‖T (toWeightedSeqLp hp0 α aHat haHat_mem)‖ := by
          rw [← hfun, weightedLpNorm_coeFn_eq_norm hp0]
      _ ≤ ‖T‖ * ‖toWeightedSeqLp hp0 α aHat haHat_mem‖ := T.le_opNorm _
      _ = ‖T‖ * weightedLpNorm p α aHat := by rw [norm_toWeightedSeqLp]
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left haHat_norm_le (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  -- Pointwise lower bound on `densityHilbertOp g aHat m`
  have hHg_mem : MemWeightedLp p α (densityHilbertOp g aHat) :=
    (weightedLpNorm_densityHilbertOp_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd haHat_mem).2.1
  have hrow_ge : ∀ m : ℕ+,
      Mε * Cτ * (m : ℝ) ^ (-s) *
          (∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s)) ≤
        densityHilbertOp g aHat m := by
    intro m
    have hbdd := isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 hg_nonneg hg_mono hg_bdd
    have hsumm_Hg : Summable fun n : ℕ+ ↦ lambdaMoment g (m + n) * aHat n := by
      have h1 := hbdd.summable hp0 haHat_mem m
      refine h1.congr fun n ↦ ?_
      rw [borelMoment_densityMeasure hg_nonneg hg_bdd hg_mono.measurable (m + n),
        ENNReal.toReal_ofReal (lambdaMoment_nonneg hg_nonneg (m + n))]
    have hsumm_tail : Summable fun n : ℕ+ ↦
        if N < (n : ℕ) then ((m : ℝ) + (n : ℝ))⁻¹ * (n : ℝ) ^ (-s) else 0 := by
      refine (summable_pnat_rpow_of_lt_neg_one (r := -(1 + s)) (by linarith)).of_nonneg_of_le
        (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      split_ifs
      · have hn : (0 : ℝ) < (n : ℝ) := pnat_coe_pos n
        have hinv : ((m : ℝ) + (n : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ :=
          inv_anti₀ hn (by linarith [pnat_coe_pos m])
        calc ((m : ℝ) + (n : ℝ))⁻¹ * (n : ℝ) ^ (-s)
            ≤ (n : ℝ)⁻¹ * (n : ℝ) ^ (-s) :=
              mul_le_mul_of_nonneg_right hinv (pnat_rpow_pos n (-s)).le
          _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-s) := by rw [Real.rpow_neg_one]
          _ = (n : ℝ) ^ (-(1 + s)) := by
              rw [← Real.rpow_add hn]
              congr 1
              ring
      · exact (pnat_rpow_pos n _).le
    have hsum_le : Mε * Cτ *
        (∑' n : ℕ+, if N < (n : ℕ) then ((m : ℝ) + (n : ℝ))⁻¹ * (n : ℝ) ^ (-s) else 0) ≤
        densityHilbertOp g aHat m := by
      rw [densityHilbertOp_def, ← tsum_mul_left]
      refine (hsumm_tail.mul_left (Mε * Cτ)).tsum_le_tsum (fun n ↦ ?_) hsumm_Hg
      dsimp only [aHat]
      split_ifs with h
      · have hl := hlam m n h
        calc Mε * Cτ * (((m : ℝ) + (n : ℝ))⁻¹ * (n : ℝ) ^ (-s))
            = (Mε / ((m : ℝ) + (n : ℝ))) * (Cτ * (n : ℝ) ^ (-s)) := by
              rw [div_eq_mul_inv]; ring
          _ ≤ lambdaMoment g (m + n) * (Cτ * (n : ℝ) ^ (-s)) :=
              mul_le_mul_of_nonneg_right hl (by positivity)
      · rw [mul_zero, mul_zero]
    -- Compare the tail sum with the tail integral from `N + 1` to `∞`
    let f : ℝ → ℝ := fun x ↦ ((m : ℝ) + x)⁻¹ * x ^ (-s)
    have hf_anti : AntitoneOn f (Set.Ici ((N + 1 : ℕ) : ℝ)) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := hN1_pos.trans_le hx
      have hy0 : 0 < y := hN1_pos.trans_le hy
      dsimp only [f]
      refine mul_le_mul (inv_anti₀ (by linarith [pnat_coe_pos m]) (by linarith))
        (antitoneOn_Ioi_rpow_neg hs0.le hx0 hy0 hxy) (Real.rpow_nonneg hy0.le _) (by positivity)
    have hint_le : (∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), f x) ≤
        ∑' n : ℕ+, if N < (n : ℕ) then f (n : ℝ) else 0 :=
      tsum_pnat_tail_ge_integral_Ioi hf_anti
        (fun x hx ↦ by
          have hx0 : 0 < x := hN1_pos.trans hx
          dsimp only [f]; positivity) hsumm_tail
    -- Substitute `x = m * t`
    have hsubst : (∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), f x) =
        (m : ℝ) ^ (-s) * ∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
      have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' f (((N + 1 : ℕ) : ℝ) / (m : ℝ)) hm0
      rw [mul_div_cancel₀ _ hm0.ne', smul_eq_mul] at hcomp
      rw [← hcomp, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := (div_pos hN1_pos hm0).trans ht
      dsimp only [f]
      rw [show (m : ℝ) + (m : ℝ) * t = (m : ℝ) * (1 + t) by ring, mul_inv,
        Real.mul_rpow hm0.le ht0.le]
      field_simp [hm0.ne']
    calc Mε * Cτ * (m : ℝ) ^ (-s) *
            (∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s))
        = Mε * Cτ * ((m : ℝ) ^ (-s) *
            ∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s)) := by ring
      _ = Mε * Cτ * ∫ x in Set.Ioi ((N + 1 : ℕ) : ℝ), f x := by rw [← hsubst]
      _ ≤ Mε * Cτ * ∑' n : ℕ+, if N < (n : ℕ) then f (n : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ densityHilbertOp g aHat m := hsum_le
  -- Sum the `p`-th powers over `m > N`
  set K : ℝ := p * ((N + 1 : ℕ) : ℝ) ^ δ / (δ * D)
  have hK_nonneg : 0 ≤ K := by positivity
  have hterm_ge : ∀ m : ℕ+,
      (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
          (if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ)) else 0) ≤
        (m : ℝ) ^ α * |densityHilbertOp g aHat m| ^ p := by
    intro m
    split_ifs with hmN
    · have hm0 : (0 : ℝ) < (m : ℝ) := pnat_coe_pos m
      have hI_nonneg : 0 ≤ ∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s) :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
          have ht0 : 0 < t := (div_pos hN1_pos hm0).trans ht
          positivity
      have hlow1 : (Mε * Cτ * (m : ℝ) ^ (-s) *
          (∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s))) ^ p ≤
          |densityHilbertOp g aHat m| ^ p := by
        have h1 := hrow_ge m
        have hHg_nonneg : 0 ≤ densityHilbertOp g aHat m :=
          (mul_nonneg (mul_nonneg (mul_nonneg hMε_pos.le hCτ_pos.le) (pnat_rpow_pos m (-s)).le)
            hI_nonneg).trans h1
        rw [abs_of_nonneg hHg_nonneg]
        exact Real.rpow_le_rpow (by positivity) h1 hp0.le
      have hexp_m : α + (-s) * p = -1 - τ := by
        dsimp only [s]
        field_simp [hp0.ne']
        ring
      have hber := tail_integral_rpow_ge hp hs0 hs1 (div_pos hN1_pos hm0)
      have hK_eq : p * ((((N + 1 : ℕ) : ℝ) / (m : ℝ)) ^ δ / δ) / D = K * (m : ℝ) ^ (-δ) := by
        rw [Real.div_rpow hN1_pos.le hm0.le, Real.rpow_neg hm0.le]
        dsimp only [K]
        field_simp [hδ0.ne', hD_pos.ne', (pnat_rpow_pos m δ).ne']
      rw [hK_eq] at hber
      have hexp_m2 : (m : ℝ) ^ (-1 - τ) * (m : ℝ) ^ (-δ) = (m : ℝ) ^ (-1 - (τ + δ)) := by
        rw [← Real.rpow_add hm0]
        congr 1
        ring
      calc (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) * ((m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ)))
          = Mε ^ p * (τ * (N : ℝ) ^ τ) * (m : ℝ) ^ (-1 - τ) *
              (D ^ p * (1 - K * (m : ℝ) ^ (-δ))) := by
            rw [Real.mul_rpow hMε_pos.le hD_pos.le, ← hexp_m2]
            ring
        _ ≤ Mε ^ p * (τ * (N : ℝ) ^ τ) * (m : ℝ) ^ (-1 - τ) *
              (∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s)) ^ p :=
            mul_le_mul_of_nonneg_left hber (by positivity)
        _ = (m : ℝ) ^ α * (Mε * Cτ * (m : ℝ) ^ (-s) *
              (∫ t in Set.Ioi (((N + 1 : ℕ) : ℝ) / (m : ℝ)), (1 + t)⁻¹ * t ^ (-s))) ^ p := by
            rw [Real.mul_rpow (by positivity) hI_nonneg,
              Real.mul_rpow (by positivity) (pnat_rpow_pos m (-s)).le,
              Real.mul_rpow hMε_pos.le hCτ_pos.le, hCτ_pow,
              ← Real.rpow_mul hm0.le, ← hexp_m, Real.rpow_add hm0]
            ring
        _ ≤ (m : ℝ) ^ α * |densityHilbertOp g aHat m| ^ p :=
            mul_le_mul_of_nonneg_left hlow1 (pnat_rpow_pos m α).le
    · rw [mul_zero]
      positivity
  have hs1_m : Summable fun m : ℕ+ ↦ if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) else 0 :=
    summable_pnat_tail_rpow (r := -1 - τ) (by linarith) N
  have hs2_m : Summable fun m : ℕ+ ↦ if N < (m : ℕ) then K * (m : ℝ) ^ (-1 - (τ + δ)) else 0 := by
    refine ((summable_pnat_tail_rpow (r := -1 - (τ + δ)) (by linarith) N).mul_left K).congr
      fun m ↦ ?_
    split_ifs <;> ring
  have hsub_summ : Summable fun m : ℕ+ ↦
      if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ)) else 0 := by
    refine (hs1_m.sub hs2_m).congr fun m ↦ ?_
    split_ifs <;> ring
  have htsum_sub :
      (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ)) else 0) =
      (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) else 0) -
        K * (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - (τ + δ)) else 0) := by
    have h1 : (fun m : ℕ+ ↦
        if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ)) else 0) =
        fun m : ℕ+ ↦ (if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) else 0) -
          (if N < (m : ℕ) then K * (m : ℝ) ^ (-1 - (τ + δ)) else 0) := by
      ext m; split_ifs <;> ring
    rw [h1, hs1_m.tsum_sub hs2_m, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun m ↦ ?_
    split_ifs <;> ring
  -- Integral lower bound for the first sum and integral upper bound for the second sum
  have hsum1_ge : (τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ ≤
      ∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) else 0 := by
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-1 - τ)) (Set.Ici ((N + 1 : ℕ) : ℝ)) := by
      have h1 : (fun x : ℝ ↦ x ^ (-1 - τ)) = fun x : ℝ ↦ x ^ (-(1 + τ)) := by
        ext x; congr 1; ring
      rw [h1]
      exact (antitoneOn_Ioi_rpow_neg (by linarith)).mono fun x hx ↦ hN1_pos.trans_le hx
    have hge := tsum_pnat_tail_ge_integral_Ioi hanti
      (fun x hx ↦ Real.rpow_nonneg (hN1_pos.trans hx).le _) hs1_m
    rwa [integral_Ioi_rpow_neg_one_sub hN1_pos hτ0] at hge
  have hsum2_le : (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - (τ + δ)) else 0) ≤
      ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹ := by
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-1 - (τ + δ))) (Set.Ici (N : ℝ)) := by
      have h1 : (fun x : ℝ ↦ x ^ (-1 - (τ + δ))) = fun x : ℝ ↦ x ^ (-(1 + (τ + δ))) := by
        ext x; congr 1; ring
      rw [h1]
      exact (antitoneOn_Ioi_rpow_neg (by linarith)).mono fun x hx ↦ hN_pos.trans_le hx
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - (τ + δ))) (Set.Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos
    have hle := tsum_pnat_tail_le_integral_Ioi hanti
      (fun x hx ↦ Real.rpow_nonneg (hN_pos.trans hx).le _) hint
    rwa [integral_Ioi_rpow_neg_one_sub hN_pos (by linarith)] at hle
  -- Assemble the final inequality
  have hsum_all : (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
      ((τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ - K * ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹) ≤
      ‖T‖ ^ p := by
    have htsum_ge : (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
        (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ))
          else 0) ≤
        ∑' m : ℕ+, (m : ℝ) ^ α * |densityHilbertOp g aHat m| ^ p := by
      rw [← tsum_mul_left]
      exact (hsub_summ.mul_left _).tsum_le_tsum hterm_ge ((memWeightedLp_def _ _ _).mp hHg_mem)
    have hdiff_le : (τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ - K * ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹ ≤
        (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) else 0) -
          K * (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - (τ + δ)) else 0) :=
      sub_le_sub hsum1_ge (mul_le_mul_of_nonneg_left hsum2_le hK_nonneg)
    calc (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
            ((τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ - K * ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹)
        ≤ (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
            ((∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) else 0) -
              K * (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - (τ + δ)) else 0)) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
            (∑' m : ℕ+, if N < (m : ℕ) then (m : ℝ) ^ (-1 - τ) - K * (m : ℝ) ^ (-1 - (τ + δ))
              else 0) := by rw [htsum_sub]
      _ ≤ ∑' m : ℕ+, (m : ℝ) ^ α * |densityHilbertOp g aHat m| ^ p := htsum_ge
      _ = weightedLpNorm p α (densityHilbertOp g aHat) ^ p :=
          (weightedLpNorm_rpow_eq_tsum hp0 α _).symm
      _ ≤ ‖T‖ ^ p := Real.rpow_le_rpow (weightedLpNorm_nonneg p α _) hnorm_le_T hp0.le
  have h1 : (τ * (N : ℝ) ^ τ) * (τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ =
      ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ τ := by
    rw [Real.div_rpow hN_pos.le hN1_pos.le]
    field_simp [hτ0.ne', (Real.rpow_pos_of_pos hN1_pos τ).ne']
  have h2 : (τ * (N : ℝ) ^ τ) * (K * ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹) =
      τ * K / ((τ + δ) * (N : ℝ) ^ δ) := by
    rw [Real.rpow_add hN_pos]
    field_simp [hτ0.ne', (by linarith : τ + δ ≠ 0), (Real.rpow_pos_of_pos hN_pos τ).ne',
      (Real.rpow_pos_of_pos hN_pos δ).ne']
  calc (Mε * D) ^ p * (((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ τ - τ * K / ((τ + δ) * (N : ℝ) ^ δ))
      = (Mε * D) ^ p * ((τ * (N : ℝ) ^ τ) * (τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ -
          (τ * (N : ℝ) ^ τ) * (K * ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹)) := by
        rw [h1, h2]
    _ = (Mε * D) ^ p * (τ * (N : ℝ) ^ τ) *
          ((τ * ((N + 1 : ℕ) : ℝ) ^ τ)⁻¹ - K * ((τ + δ) * (N : ℝ) ^ (τ + δ))⁻¹) := by
        rw [← mul_sub]; ring
    _ ≤ ‖T‖ ^ p := hsum_all

/-- Letting `τ → 0+` in `opNorm_rpow_ge_of_tau` yields
`(supNormIco g - ε) * (π / sin (π (1 + α) / p)) ≤ ‖densityHilbertCLM‖`. -/
private lemma norm_densityHilbertCLM_ge_sub_eps {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ}
    (hg_nonneg : ∀ t, 0 ≤ g t) (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g))
    {ε : ℝ} (hε0 : 0 < ε) (hεM : ε < supNormIco g) :
    (supNormIco g - ε) * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) ≤
      ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨N, hN1, hlam⟩ := exists_nat_lambdaMoment_ge hg_nonneg hg_mono hg_bdd hε0 hεM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set T := densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd
  let D : ℝ → ℝ := fun τ ↦ Real.pi / Real.sin (Real.pi * ((1 + α + τ) / p))
  let δ : ℝ → ℝ := fun τ ↦ 1 - (1 + α + τ) / p
  let K : ℝ → ℝ := fun τ ↦ p * ((N + 1 : ℕ) : ℝ) ^ (δ τ) / (δ τ * D τ)
  let L : ℝ → ℝ := fun τ ↦
    ((supNormIco g - ε) * D τ) ^ p *
      (((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ τ - τ * K τ / ((τ + δ τ) * (N : ℝ) ^ (δ τ)))
  have hδ0_pos : 0 < δ 0 := by
    dsimp only [δ]
    rw [add_zero, sub_pos, div_lt_one hp0]
    linarith
  have hD0_eq : D 0 = Real.pi / Real.sin (Real.pi * (1 + α) / p) := by
    dsimp only [D]
    rw [add_zero, mul_div_assoc]
  have hD0_pos : 0 < D 0 := by
    rw [hD0_eq]
    exact pi_div_sin_pos hp hα0 hα1
  have hsin0_ne : Real.sin (Real.pi * ((1 + α + 0) / p)) ≠ 0 := by
    rw [add_zero, ← mul_div_assoc]
    exact (sin_pi_div_pos hp hα0 hα1).ne'
  have hδ_cont : ContinuousAt δ 0 := by
    dsimp only [δ]
    fun_prop
  have hD_cont : ContinuousAt D 0 := by
    dsimp only [D]
    exact continuousAt_const.div
      (Real.continuous_sin.continuousAt.comp (by fun_prop)) hsin0_ne
  have hK_cont : ContinuousAt K 0 := by
    dsimp only [K]
    refine ContinuousAt.div ?_ (hδ_cont.mul hD_cont) (mul_pos hδ0_pos hD0_pos).ne'
    exact continuousAt_const.mul (continuousAt_const.rpow hδ_cont (Or.inl hN1_pos.ne'))
  have hL_cont : ContinuousAt L 0 := by
    dsimp only [L]
    have h1 : ContinuousAt (fun τ : ℝ ↦ ((supNormIco g - ε) * D τ) ^ p) 0 :=
      (continuousAt_const.mul hD_cont).rpow continuousAt_const
        (Or.inl (mul_pos (sub_pos.mpr hεM) hD0_pos).ne')
    have h2 : ContinuousAt (fun τ : ℝ ↦ ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ τ) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl (div_pos hN_pos hN1_pos).ne')
    have h3 : ContinuousAt (fun τ : ℝ ↦ τ * K τ / ((τ + δ τ) * (N : ℝ) ^ (δ τ))) 0 := by
      refine (continuousAt_id.mul hK_cont).div ?_ ?_
      · exact (continuousAt_id.add hδ_cont).mul
          (continuousAt_const.rpow hδ_cont (Or.inl hN_pos.ne'))
      · exact (mul_pos (by linarith : 0 < 0 + δ 0) (Real.rpow_pos_of_pos hN_pos (δ 0))).ne'
    exact h1.mul (h2.sub h3)
  have hL_val : L 0 = ((supNormIco g - ε) * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p := by
    dsimp only [L]
    rw [hD0_eq, Real.rpow_zero, zero_mul, zero_div, sub_zero, mul_one]
  have hL_tend : Tendsto L (𝓝[>] (0 : ℝ)) (nhds (L 0)) :=
    hL_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), L τ ≤ ‖T‖ ^ p := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (by linarith : α < p - 1) : 0 < p - 1 - α)]
      with τ hτ
    exact opNorm_rpow_ge_of_tau hp hα0 hα1 hg_nonneg hg_mono hg_bdd hεM hN1 hlam hτ.1 hτ.2
  have hrpow_le :
      ((supNormIco g - ε) * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) ^ p ≤ ‖T‖ ^ p := by
    rw [← hL_val]
    exact le_of_tendsto hL_tend hev
  exact (Real.rpow_le_rpow_iff
    (mul_nonneg (sub_pos.mpr hεM).le (pi_div_sin_pos hp hα0 hα1).le)
    (norm_nonneg T) hp0).mp hrpow_le

/-- Exact operator norm of the density-induced generalized Hilbert series operator
$H_g : l_\alpha^p \to l_\alpha^p$ for `1 < p`, `-1 < α < p - 1`, and a non-negative,
non-decreasing, bounded function `g` on `[0, 1)`. -/
theorem norm_densityHilbertCLM_eq {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) :
    ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖ =
      supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) := by
  have hle := norm_densityHilbertCLM_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd
  refine le_antisymm hle ?_
  have hM_nonneg : 0 ≤ supNormIco g := supNormIco_nonneg hg_nonneg hg_bdd
  rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
  · rw [← hM0, zero_mul]
    exact norm_nonneg _
  · by_contra hlt
    push Not at hlt
    set C : ℝ := Real.pi / Real.sin (Real.pi * (1 + α) / p)
    have hC_pos : 0 < C := pi_div_sin_pos hp hα0 hα1
    set ε : ℝ := min (supNormIco g / 2)
      ((supNormIco g * C - ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖) / (2 * C))
    have hε0 : 0 < ε := lt_min (half_pos hM_pos) (div_pos (sub_pos.mpr hlt) (by positivity))
    have hεM : ε < supNormIco g := (min_le_left _ _).trans_lt (half_lt_self hM_pos)
    have hge := norm_densityHilbertCLM_ge_sub_eps hp hα0 hα1 hg_nonneg hg_mono hg_bdd hε0 hεM
    have hεC : ε * C ≤
        (supNormIco g * C - ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖) / 2 := by
      have h1 : ε ≤
          (supNormIco g * C - ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖) / (2 * C) :=
        min_le_right _ _
      calc ε * C
          ≤ ((supNormIco g * C -
              ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖) / (2 * C)) * C :=
            mul_le_mul_of_nonneg_right h1 hC_pos.le
        _ = (supNormIco g * C - ‖densityHilbertCLM hp hα0 hα1 hg_nonneg hg_mono hg_bdd‖) / 2 := by
            field_simp [hC_pos.ne']
    linarith [sub_mul (supNormIco g) ε C]

/-- Supremum-formula characterization of the operator norm of `densityHilbertOp g`:
`sSup {‖H_g a‖_{p, α} / ‖a‖_{p, α} | a ∈ l_α^p, a ≠ 0} = supNormIco g * (π / sin (π(1+α)/p))`. -/
theorem sSup_weightedLpNorm_densityHilbertOp_eq {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) :
    sSup {r : ℝ | ∃ (a : ℕ+ → ℝ), MemWeightedLp p α a ∧ a ≠ 0 ∧
        r = weightedLpNorm p α (densityHilbertOp g a) / weightedLpNorm p α a} =
      supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  have h :=
    (isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 hg_nonneg hg_mono hg_bdd).norm_toCLM_eq_sSup
      hp.le
  rw [← densityHilbertCLM_def hp hα0 hα1 hg_nonneg hg_mono hg_bdd,
    norm_densityHilbertCLM_eq hp hα0 hα1 hg_nonneg hg_mono hg_bdd,
    genHilbertOp_densityMeasure hg_nonneg hg_bdd hg_mono.measurable] at h
  exact h.symm

/-! ### Generalized Hilbert Series Inequality with Best Constant -/

/-- Generalized Hilbert series inequality: for `1 < p`, `-1 < α < p - 1`, non-negative,
non-decreasing, bounded `g` on `[0, 1)`, and any `a ∈ l_α^p`,
`(∑' m, m ^ α * |H_g a m| ^ p) ^ (1 / p) ≤ supNormIco g * (π / sin (π(1+α)/p)) * ‖a‖_{p, α}`. -/
theorem generalized_hilbert_inequality {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t) (hg_mono : Monotone g)
    (hg_bdd : BddAbove (Set.range g)) {a : ℕ+ → ℝ} (ha : MemWeightedLp p α a) :
    (∑' m : ℕ+, (m : ℝ) ^ α * |densityHilbertOp g a m| ^ p) ^ (1 / p) ≤
      supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) * weightedLpNorm p α a := by
  rw [← weightedLpNorm_def]
  exact (weightedLpNorm_densityHilbertOp_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd ha).2.2

/-- Non-negative specialization of the generalized Hilbert series inequality without absolute
values. -/
theorem generalized_hilbert_inequality_nonneg {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) {a : ℕ+ → ℝ}
    (ha_nonneg : ∀ n : ℕ+, 0 ≤ a n) (ha : MemWeightedLp p α a) :
    (∑' m : ℕ+, (m : ℝ) ^ α * (densityHilbertOp g a m) ^ p) ^ (1 / p) ≤
      supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p)) * weightedLpNorm p α a := by
  have heq : (∑' m : ℕ+, (m : ℝ) ^ α * (densityHilbertOp g a m) ^ p) =
      ∑' m : ℕ+, (m : ℝ) ^ α * |densityHilbertOp g a m| ^ p := by
    refine tsum_congr fun m ↦ ?_
    have hnonneg : 0 ≤ densityHilbertOp g a m := by
      rw [densityHilbertOp_def]
      exact tsum_nonneg fun n ↦ mul_nonneg (lambdaMoment_nonneg hg_nonneg (m + n)) (ha_nonneg n)
    rw [abs_of_nonneg hnonneg]
  rw [heq]
  exact generalized_hilbert_inequality hp hα0 hα1 hg_nonneg hg_mono hg_bdd ha

/-- Sharpness (best constant factor) for the generalized Hilbert series inequality:
for every `C < supNormIco g * (π / sin (π(1+α)/p))`, there exists a non-negative nonzero sequence
`a ∈ l_α^p` with `C * ‖a‖_{p, α} < ‖H_g a‖_{p, α}`. -/
theorem generalized_hilbert_inequality_sharp {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) {g : Set.Ico (0 : ℝ) 1 → ℝ} (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_mono : Monotone g) (hg_bdd : BddAbove (Set.range g)) {C : ℝ}
    (hC : C < supNormIco g * (Real.pi / Real.sin (Real.pi * (1 + α) / p))) :
    ∃ a : ℕ+ → ℝ, (∀ n : ℕ+, 0 ≤ a n) ∧ a ≠ 0 ∧ MemWeightedLp p α a ∧
      C * weightedLpNorm p α a < weightedLpNorm p α (densityHilbertOp g a) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set S : Set ℝ := {r : ℝ | ∃ (a : ℕ+ → ℝ), MemWeightedLp p α a ∧ a ≠ 0 ∧
    r = weightedLpNorm p α (densityHilbertOp g a) / weightedLpNorm p α a}
  have hne : S.Nonempty := by
    refine ⟨weightedLpNorm p α (densityHilbertOp g (Pi.single 1 1)) /
        weightedLpNorm p α (Pi.single 1 1),
      Pi.single 1 1, MemWeightedLp.single hp0 α 1 1, ?_, rfl⟩
    intro h0
    have h1 : (Pi.single (1 : ℕ+) (1 : ℝ) : ℕ+ → ℝ) 1 = (0 : ℕ+ → ℝ) 1 := congr_fun h0 1
    simp at h1
  rw [← sSup_weightedLpNorm_densityHilbertOp_eq hp hα0 hα1 hg_nonneg hg_mono hg_bdd] at hC
  rcases exists_lt_of_lt_csSup hne hC with ⟨r, ⟨a₀, ha₀, ha₀_ne, rfl⟩, hr⟩
  have hnorm_pos : 0 < weightedLpNorm p α a₀ :=
    lt_of_le_of_ne (weightedLpNorm_nonneg p α a₀)
      (Ne.symm (mt (weightedLpNorm_eq_zero_iff hp0 ha₀).mp ha₀_ne))
  have hlt₀ : C * weightedLpNorm p α a₀ < weightedLpNorm p α (densityHilbertOp g a₀) :=
    (lt_div_iff₀ hnorm_pos).mp hr
  let a : ℕ+ → ℝ := fun n ↦ |a₀ n|
  have ha_mem : MemWeightedLp p α a := ha₀.abs
  have ha_ne : a ≠ 0 := by
    intro h0
    apply ha₀_ne
    ext n
    exact abs_eq_zero.mp (congr_fun h0 n)
  have hbdd := isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 hg_nonneg hg_mono hg_bdd
  have hHg_le : weightedLpNorm p α (densityHilbertOp g a₀) ≤
      weightedLpNorm p α (densityHilbertOp g a) := by
    have hHg_a_mem : MemWeightedLp p α (densityHilbertOp g a) :=
      (weightedLpNorm_densityHilbertOp_le hp hα0 hα1 hg_nonneg hg_mono hg_bdd ha_mem).2.1
    refine weightedLpNorm_le_of_le hp0 hHg_a_mem fun m ↦ ?_
    have hsumm_norm : Summable fun n : ℕ+ ↦ ‖lambdaMoment g (m + n) * a₀ n‖ := by
      have h1 := hbdd.summable_abs hp0 ha₀ m
      refine h1.congr fun n ↦ ?_
      rw [borelMoment_densityMeasure hg_nonneg hg_bdd hg_mono.measurable (m + n),
        ENNReal.toReal_ofReal (lambdaMoment_nonneg hg_nonneg (m + n)), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (lambdaMoment_nonneg hg_nonneg (m + n))]
    have hnonneg_a : 0 ≤ densityHilbertOp g a m := by
      rw [densityHilbertOp_def]
      exact tsum_nonneg fun n ↦ mul_nonneg (lambdaMoment_nonneg hg_nonneg (m + n)) (abs_nonneg _)
    rw [abs_of_nonneg hnonneg_a, densityHilbertOp_def, densityHilbertOp_def]
    calc |∑' n : ℕ+, lambdaMoment g (m + n) * a₀ n|
        = ‖∑' n : ℕ+, lambdaMoment g (m + n) * a₀ n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ+, ‖lambdaMoment g (m + n) * a₀ n‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ = ∑' n : ℕ+, lambdaMoment g (m + n) * |a₀ n| := by
          refine tsum_congr fun n ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lambdaMoment_nonneg hg_nonneg (m + n))]
  refine ⟨a, fun n ↦ abs_nonneg (a₀ n), ha_ne, ha_mem, ?_⟩
  rw [show weightedLpNorm p α a = weightedLpNorm p α a₀ from weightedLpNorm_abs p α a₀]
  exact hlt₀.trans_le hHg_le

/-! ### Proposition 1.1: Classical Hilbert Series Operator on $l_\alpha^p$ and $l^p$ -/

private lemma densityMeasure_const_one :
    densityMeasure (fun _ : Set.Ico (0 : ℝ) 1 ↦ (1 : ℝ)) = unitIcoVolume := by
  rw [densityMeasure_def]
  simp only [ENNReal.ofReal_one]
  exact withDensity_one

private lemma bddAbove_range_const_one :
    BddAbove (Set.range (fun _ : Set.Ico (0 : ℝ) 1 ↦ (1 : ℝ))) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- The classical Hilbert series operator $H$ is bounded from $l_\alpha^p$ into itself for
`1 < p` and `-1 < α < p - 1`. -/
theorem isBoundedGenHilbertOp_unitIcoVolume {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α)
    (hα1 : α < p - 1) :
    IsBoundedGenHilbertOp unitIcoVolume p α α := by
  rw [← densityMeasure_const_one]
  exact isBoundedGenHilbertOp_densityMeasure hp hα0 hα1 (fun _ ↦ zero_le_one) monotone_const
    bddAbove_range_const_one

/-- The classical Hilbert series operator $H$ bundled as a continuous linear map on
`WeightedSeqLp (ENNReal.ofReal p) α`. -/
noncomputable def hilbertCLM {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    WeightedSeqLp (ENNReal.ofReal p) α →L[ℝ] WeightedSeqLp (ENNReal.ofReal p) α :=
  (isBoundedGenHilbertOp_unitIcoVolume hp hα0 hα1).toCLM hp.le

/-- Definitional unfolding of `hilbertCLM`. -/
theorem hilbertCLM_def {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    hilbertCLM hp hα0 hα1 = (isBoundedGenHilbertOp_unitIcoVolume hp hα0 hα1).toCLM hp.le := by
  rw [hilbertCLM]

/-- Coordinatewise action of `hilbertCLM`. -/
@[simp]
theorem hilbertCLM_apply {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] (x : WeightedSeqLp (ENNReal.ofReal p) α) (m : ℕ+) :
    (hilbertCLM hp hα0 hα1 x : ℕ+ → ℝ) m = hilbertOp (x : ℕ+ → ℝ) m := by
  rw [hilbertCLM_def, IsBoundedGenHilbertOp.toCLM_apply, genHilbertOp_unitIcoVolume]

/-- Exact operator norm of the classical Hilbert series operator
$H : l_\alpha^p \to l_\alpha^p$ for `1 < p` and `-1 < α < p - 1`:
`‖hilbertCLM hp hα0 hα1‖ = Real.pi / Real.sin (Real.pi * (1 + α) / p)`. -/
theorem norm_hilbertCLM_eq {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖hilbertCLM hp hα0 hα1‖ = Real.pi / Real.sin (Real.pi * (1 + α) / p) := by
  have heq : hilbertCLM hp hα0 hα1 =
      densityHilbertCLM hp hα0 hα1 (fun _ ↦ zero_le_one) monotone_const
        bddAbove_range_const_one := by
    ext x
    rw [weightedSeqMeasure_ae_eq_iff]
    intro m
    rw [hilbertCLM_apply, densityHilbertCLM_apply, densityHilbertOp_const_one]
  rw [heq, norm_densityHilbertCLM_eq, supNormIco_const_one, one_mul]

/-- Supremum-formula characterization of the operator norm of `hilbertOp`:
`sSup {‖H a‖_{p, α} / ‖a‖_{p, α} | a ∈ l_α^p, a ≠ 0} = Real.pi / Real.sin (Real.pi * (1 + α) / p)`.
-/
theorem sSup_weightedLpNorm_hilbertOp_eq {p α : ℝ} (hp : 1 < p) (hα0 : -1 < α) (hα1 : α < p - 1) :
    sSup {r : ℝ | ∃ (a : ℕ+ → ℝ), MemWeightedLp p α a ∧ a ≠ 0 ∧
        r = weightedLpNorm p α (hilbertOp a) / weightedLpNorm p α a} =
      Real.pi / Real.sin (Real.pi * (1 + α) / p) := by
  have h := sSup_weightedLpNorm_densityHilbertOp_eq hp hα0 hα1 (fun _ ↦ zero_le_one)
    monotone_const bddAbove_range_const_one
  simpa only [densityHilbertOp_const_one, supNormIco_const_one, one_mul] using h

/-- Unweighted (`α = 0`) Hardy–Littlewood–Pólya norm of the classical Hilbert series operator
$H : l^p \to l^p$ for `1 < p`: `‖H‖ = π / sin (π / p)`. -/
theorem norm_hilbertCLM_zero {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ‖hilbertCLM hp (by norm_num : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < p - 1)‖ =
      Real.pi / Real.sin (Real.pi / p) := by
  rw [norm_hilbertCLM_eq]
  simp only [add_zero, mul_one]

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete evaluation at `p = 2, α = 0`: the classical Hilbert series operator on $l^2$ has
operator norm $\pi$. -/
theorem norm_hilbertCLM_two_zero_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
    ‖hilbertCLM (p := 2) (α := 0) (by norm_num) (by norm_num) (by norm_num)‖ = Real.pi := by
  dsimp only
  have _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
  rw [norm_hilbertCLM_eq]
  simp [Real.sin_pi_div_two]

/-- Concrete non-constant evaluation at `p = 2, α = 0` for the non-decreasing bounded density
$g(t) = t$ on $[0, 1)$ (which satisfies $\|g\|_\infty = 1$): $\|H_g\| = \pi$. -/
theorem norm_densityHilbertCLM_id_two_zero_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
    ‖densityHilbertCLM (p := 2) (α := 0) (by norm_num) (by norm_num) (by norm_num)
        (g := fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ)) (fun t ↦ (Set.mem_Ico.mp t.2).1)
        (Subtype.mono_coe _)
        (by exact ⟨1, by rintro _ ⟨t, rfl⟩; exact (Set.mem_Ico.mp t.2).2.le⟩ :
          BddAbove (Set.range (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ))))‖ =
      Real.pi := by
  dsimp only
  have _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := fact_one_le_ofReal (by norm_num)
  have hbdd : BddAbove (Set.range (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ))) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (Set.mem_Ico.mp t.2).2.le⟩
  rw [norm_densityHilbertCLM_eq]
  have hsup : supNormIco (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ)) = 1 := by
    apply le_antisymm
    · exact supNormIco_le (fun t ↦ (Set.mem_Ico.mp t.2).1) (fun t ↦ (Set.mem_Ico.mp t.2).2.le)
    · by_contra hlt
      push Not at hlt
      set s : ℝ := supNormIco (fun t : Set.Ico (0 : ℝ) 1 ↦ (t : ℝ))
      have hs0 : 0 ≤ s := supNormIco_nonneg (fun t ↦ (Set.mem_Ico.mp t.2).1) hbdd
      set t : Set.Ico (0 : ℝ) 1 := ⟨(s + 1) / 2, by linarith, by linarith⟩
      have hle := le_supNormIco (g := fun u : Set.Ico (0 : ℝ) 1 ↦ (u : ℝ))
        (fun u ↦ (Set.mem_Ico.mp u.2).1) hbdd t
      change (s + 1) / 2 ≤ s at hle
      linarith
  rw [hsup, one_mul]
  simp [Real.sin_pi_div_two]

end Papers.arxiv_2104_04949

end
