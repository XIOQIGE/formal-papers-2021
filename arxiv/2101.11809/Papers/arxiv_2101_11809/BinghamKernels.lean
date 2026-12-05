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
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2101_11809.Semigroup

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bingham Projection Kernels and Densities

Defines the Bingham projection densities (`binghamDensity`, `binghamDensityZero`), the projection
measures (`binghamMeasure`, `binghamMeasureInfty`), and establishes the interior
($0 < \nu < \lambda$) and Chebyshev ($\nu = 0$) integral kernel moment identities in Lean with
standard axioms for N. H. Bingham and Tasmin L. Symons, "Integral Representations of
Ultraspherical Polynomials II" (`arXiv:2101.11809v1`).

## Main declarations

* `Papers.«arxiv-2101.11809».binghamDensity`, `Papers.«arxiv-2101.11809».binghamDensityZero`:
  interior and Chebyshev-endpoint Bingham projection densities.
* `Papers.«arxiv-2101.11809».binghamMeasure`, `Papers.«arxiv-2101.11809».binghamMeasureInfty`:
  Bingham projection measures $M_\nu^\lambda(x)$ and limiting kernel $M_\nu^\infty(x)$.
* `Papers.«arxiv-2101.11809».binghamMeasure_one`,
  `Papers.«arxiv-2101.11809».binghamMeasure_neg_one`,
  `Papers.«arxiv-2101.11809».binghamMeasure_self`: Dirac boundary cases.

## Source correspondence

* `intrep_new.tex` (`arXiv:2101.11809v1`, §1–§2):
  - §1 (Theorem 1.1): `binghamDensity`, `binghamMeasure`.
  - §2 (Eq. (2.3), Eq. (2.5)): Dirac boundary laws, Chebyshev endpoint
    `binghamDensityZero`, and $\lambda = \infty$ kernel `binghamMeasureInfty`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2101_11809

/-! ### 1. Bingham Density and Projection Measures -/

/-- Bingham projection density $m_\nu^\lambda(x; y)$ as a double integral over the Sonine law
$H_\nu^\lambda(\mathrm{d}u)$ and the ultraspherical law $G_{\nu - 1/2}(\mathrm{d}v)$ at $r = 1$. -/
def binghamDensity (ν lam x y : ℝ) : ℝ :=
  ∫ u, (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
    ∂sonineMeasure ν lam

/-- Definitional expansion of `binghamDensity`. -/
theorem binghamDensity_def (ν lam x y : ℝ) :
    binghamDensity ν lam x y =
      ∫ u, (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
        ∂sonineMeasure ν lam := rfl

/-- Bingham projection density at the Chebyshev endpoint $\nu = 0 < \lambda$, where
$G_{-1/2} = \tfrac{1}{2}(\delta_{-1} + \delta_1)$. -/
def binghamDensityZero (lam x y : ℝ) : ℝ :=
  (1 / 2) * ∫ u, (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)
    ∂sonineMeasure 0 lam

/-- Definitional expansion of `binghamDensityZero`. -/
theorem binghamDensityZero_def (lam x y : ℝ) :
    binghamDensityZero lam x y =
      (1 / 2) * ∫ u, (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)
        ∂sonineMeasure 0 lam := rfl

/-- The Bingham projection measure $M_\nu^\lambda(x; \mathrm{d}y)$ on $[-1, 1]$ for
$0 \le \nu \le \lambda$ and $x \in [-1, 1]$. -/
def binghamMeasure (ν lam x : ℝ) : MeasureTheory.Measure ℝ :=
  if x = 1 then MeasureTheory.Measure.dirac 1
  else if x = -1 then MeasureTheory.Measure.dirac (-1)
  else if lam ≤ ν then MeasureTheory.Measure.dirac x
  else if ν = 0 then
    (ultrasphericalMeasure 0).withDensity (fun y ↦ ENNReal.ofReal (binghamDensityZero lam x y))
  else
    (ultrasphericalMeasure ν).withDensity (fun y ↦ ENNReal.ofReal (binghamDensity ν lam x y))

/-- Definitional expansion of `binghamMeasure`. -/
theorem binghamMeasure_def (ν lam x : ℝ) :
    binghamMeasure ν lam x =
      if x = 1 then MeasureTheory.Measure.dirac 1
      else if x = -1 then MeasureTheory.Measure.dirac (-1)
      else if lam ≤ ν then MeasureTheory.Measure.dirac x
      else if ν = 0 then
        (ultrasphericalMeasure 0).withDensity (fun y ↦ ENNReal.ofReal (binghamDensityZero lam x y))
      else
        (ultrasphericalMeasure ν).withDensity (fun y ↦ ENNReal.ofReal (binghamDensity ν lam x y)) :=
  rfl

/-- Dirac boundary case $x = 1$: $M_\nu^\lambda(1) = \delta_1$. -/
@[simp]
theorem binghamMeasure_one (ν lam : ℝ) :
    binghamMeasure ν lam 1 = MeasureTheory.Measure.dirac 1 := by
  simp [binghamMeasure_def]

/-- Dirac boundary case $x = -1$: $M_\nu^\lambda(-1) = \delta_{-1}$. -/
@[simp]
theorem binghamMeasure_neg_one (ν lam : ℝ) :
    binghamMeasure ν lam (-1) = MeasureTheory.Measure.dirac (-1) := by
  simp [binghamMeasure_def, (by norm_num : (-1 : ℝ) ≠ 1)]

/-- Dirac diagonal case $\lambda = \nu$: $M_\nu^\nu(x) = \delta_x$. -/
theorem binghamMeasure_self (ν x : ℝ) :
    binghamMeasure ν ν x = MeasureTheory.Measure.dirac x := by
  rw [binghamMeasure_def]
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · rfl
  · exact absurd le_rfl (by assumption)
  · exact absurd le_rfl (by assumption)

/-- Density formula for `binghamMeasure` in the interior regime $0 < \nu < \lambda$ and
$x \in (-1, 1)$. -/
theorem binghamMeasure_of_mem_Ioo {ν lam x : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    binghamMeasure ν lam x =
      (ultrasphericalMeasure ν).withDensity
        (fun y ↦ ENNReal.ofReal (binghamDensity ν lam x y)) := by
  rw [binghamMeasure_def]
  simp [hx.2.ne, hx.1.ne', not_le_of_gt hlam, hν.ne']

/-- Density formula for `binghamMeasure` at the Chebyshev endpoint $\nu = 0 < \lambda$ and
$x \in (-1, 1)$. -/
theorem binghamMeasure_zero_of_mem_Ioo {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    binghamMeasure 0 lam x =
      (ultrasphericalMeasure 0).withDensity
        (fun y ↦ ENNReal.ofReal (binghamDensityZero lam x y)) := by
  rw [binghamMeasure_def]
  simp [hx.2.ne, hx.1.ne', not_le_of_gt hlam]

/-- Limiting Bingham measure $M_\nu^\infty(x; \mathrm{d}y)$ for $0 < \nu$ and $x \in [-1, 1]$. -/
def binghamMeasureInfty (ν x : ℝ) : MeasureTheory.Measure ℝ :=
  if x = 1 then MeasureTheory.Measure.dirac 1
  else if x = -1 then MeasureTheory.Measure.dirac (-1)
  else
    (ultrasphericalMeasure ν).withDensity
      (fun y ↦ ENNReal.ofReal ((1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1)))

/-- Definitional expansion of `binghamMeasureInfty`. -/
theorem binghamMeasureInfty_def (ν x : ℝ) :
    binghamMeasureInfty ν x =
      if x = 1 then MeasureTheory.Measure.dirac 1
      else if x = -1 then MeasureTheory.Measure.dirac (-1)
      else
        (ultrasphericalMeasure ν).withDensity
          (fun y ↦ ENNReal.ofReal ((1 - x ^ 2) / (1 - 2 * x * y + x ^ 2) ^ (ν + 1))) := rfl

theorem feldheimQuad_mem_Ioo_of_mem_Ioo {x u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    feldheimQuad x u ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.mem_Ioo, feldheimQuad_eq]
  have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hu0 : 0 < u ^ 2 := sq_pos_of_pos hu.1
  have hu1 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  exact ⟨by nlinarith, by nlinarith⟩

theorem sqrt_feldheimQuad_mem_Ioo {x u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (feldheimQuad x u) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  exact ⟨Real.sqrt_pos.mpr hq.1, by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq.1.le hq.2⟩

private lemma sqrt_feldheimQuad_mul_sqrt_one_sub_sq_loc {x u : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (feldheimQuad x u) * Real.sqrt (1 - (x / Real.sqrt (feldheimQuad x u)) ^ 2) =
      u * Real.sqrt (1 - x ^ 2) := by
  have hqp := feldheimQuad_pos hx hu
  set S := Real.sqrt (feldheimQuad x u)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
  have hz : x / S ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
  have h1z : S ^ 2 * (1 - (x / S) ^ 2) = u ^ 2 * (1 - x ^ 2) := by
    rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hS_pos.ne'), hS2,
      feldheimQuad_eq]
    ring
  have hz1 : 0 ≤ 1 - (x / S) ^ 2 := by nlinarith [hz.1, hz.2]
  have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hLHS_sq : (S * Real.sqrt (1 - (x / S) ^ 2)) ^ 2 = (u * Real.sqrt (1 - x ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hz1, Real.sq_sqrt hx1, h1z]
  have hL0 : 0 ≤ S * Real.sqrt (1 - (x / S) ^ 2) := mul_nonneg hS_pos.le (Real.sqrt_nonneg _)
  have hR0 : 0 ≤ u * Real.sqrt (1 - x ^ 2) := mul_nonneg hu.1.le (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (S * Real.sqrt (1 - (x / S) ^ 2) - u * Real.sqrt (1 - x ^ 2))]

theorem binint_w_mem_Icc_loc {x y u v : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) /
        Real.sqrt (feldheimQuad x u) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hqp := feldheimQuad_pos hx hu
  set S := Real.sqrt (feldheimQuad x u)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
  set z := x / S
  have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc hx hu
  have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) :=
    sqrt_feldheimQuad_mul_sqrt_one_sub_sq_loc hx hu
  have hw_eq : (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S =
      z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2) := by
    refine (div_eq_iff hS_pos.ne').mpr ?_
    calc x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)
        = (z * S) * y + v * (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by
          rw [div_mul_cancel₀ x hS_pos.ne', hS_sq_z]; ring
      _ = (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S := by ring
  rw [hw_eq, Set.mem_Icc, ← abs_le]
  have hz_sq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith [hz.1, hz.2])
  have hy_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  have hcs : (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
    have h2 : (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 +
        (z * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - z ^ 2)) ^ 2 =
        (z ^ 2 + Real.sqrt (1 - z ^ 2) ^ 2) * (y ^ 2 + v ^ 2 * Real.sqrt (1 - y ^ 2) ^ 2) := by
      ring
    rw [hz_sq, hy_sq] at h2
    have hRHS : (z ^ 2 + (1 - z ^ 2)) * (y ^ 2 + v ^ 2 * (1 - y ^ 2)) ≤ 1 := by
      have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      nlinarith
    nlinarith [sq_nonneg (z * (v * Real.sqrt (1 - y ^ 2)) - y * Real.sqrt (1 - z ^ 2))]
  nlinarith [sq_abs (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)),
    abs_nonneg (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2))]

private lemma binintDenom_one_lb {x y u v : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (1 - Real.sqrt (feldheimQuad x u)) ^ 2 ≤ binintDenom 1 x y u v ∧
      0 < binintDenom 1 x y u v := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  set S := Real.sqrt (feldheimQuad x u)
  have hS : S ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hq.1.le
  set w := (x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S
  have hw := binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) hy hu hv
  have hdenom : binintDenom 1 x y u v = 1 - 2 * S * w + S ^ 2 := by
    rw [binintDenom_def, mul_one, one_pow, one_mul, hS2]
    dsimp only [w]
    rw [mul_assoc 2 S, mul_div_cancel₀ _ hS.1.ne']
  have hlb : (1 - S) ^ 2 ≤ binintDenom 1 x y u v := by
    rw [hdenom]
    have hsw : S * w ≤ S := mul_le_of_le_one_right hS.1.le hw.2
    nlinarith
  exact ⟨hlb, lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hS.2)) hlb⟩

theorem binintIntegrand_one_nonneg {ν x y u v : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ binintIntegrand ν 1 x y u v := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  have hdenom_pos := (binintDenom_one_lb hx hy hu hv).2
  rw [binintIntegrand_def, one_pow, one_mul]
  exact div_nonneg (sub_nonneg.mpr hq.2.le) (Real.rpow_nonneg hdenom_pos.le _)

private lemma binintIntegrand_one_pos {ν x y u v : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    0 < binintIntegrand ν 1 x y u v := by
  have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
  have hdenom_pos := (binintDenom_one_lb hx hy hu hv).2
  rw [binintIntegrand_def, one_pow, one_mul]
  exact div_pos (sub_pos.mpr hq.2) (Real.rpow_pos_of_pos hdenom_pos _)

private lemma sfinite_ultrasphericalMeasure (μ : ℝ) : SFinite (ultrasphericalMeasure μ) := by
  rw [ultrasphericalMeasure_def]; infer_instance

theorem measurable_binintIntegrand (ν r x : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ ↦ binintIntegrand ν r x p.1.2 p.1.1 p.2) := by
  simp_rw [binintIntegrand_def, binintDenom_def, feldheimQuad_def]
  fun_prop

private lemma measurable_binghamKernel (ν x : ℝ) :
    Measurable (Function.uncurry fun u y ↦
      ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) := by
  have : SFinite (ultrasphericalMeasure (ν - 1 / 2)) := sfinite_ultrasphericalMeasure _
  have hm : StronglyMeasurable
      (Function.uncurry fun (q : ℝ × ℝ) (v : ℝ) ↦ binintIntegrand ν 1 x q.2 q.1 v) :=
    (measurable_binintIntegrand ν 1 x).stronglyMeasurable
  exact hm.integral_prod_right.measurable

theorem measurable_binghamDensity (ν lam x : ℝ) :
    Measurable (binghamDensity ν lam x) := by
  have : SFinite (sonineMeasure ν lam) := by rw [sonineMeasure_def]; infer_instance
  have : SFinite (ultrasphericalMeasure (ν - 1 / 2)) := sfinite_ultrasphericalMeasure _
  have hm_top : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ binintIntegrand ν 1 x p.1.1 p.1.2 p.2) := by
    simp_rw [binintIntegrand_def, binintDenom_def, feldheimQuad_def]
    fun_prop
  have hm : Measurable (fun q : ℝ × ℝ ↦
      ∫ v, binintIntegrand ν 1 x q.1 q.2 v ∂ultrasphericalMeasure (ν - 1 / 2)) :=
    hm_top.stronglyMeasurable.integral_prod_right'.measurable
  have hfun : binghamDensity ν lam x = fun y ↦
      ∫ u, ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)
        ∂sonineMeasure ν lam :=
    funext (binghamDensity_def ν lam x)
  rw [hfun]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_binghamDensityZero (lam x : ℝ) :
    Measurable (binghamDensityZero lam x) := by
  have : SFinite (sonineMeasure 0 lam) := by rw [sonineMeasure_def]; infer_instance
  have hm : Measurable (fun q : ℝ × ℝ ↦
      binintIntegrand 0 1 x q.1 q.2 (-1) + binintIntegrand 0 1 x q.1 q.2 1) := by
    simp_rw [binintIntegrand_def, binintDenom_def, feldheimQuad_def]
    fun_prop
  have hfun : binghamDensityZero lam x = fun y ↦
      (1 / 2) * ∫ u, (binintIntegrand 0 1 x y u (-1) + binintIntegrand 0 1 x y u 1)
        ∂sonineMeasure 0 lam :=
    funext (binghamDensityZero_def lam x)
  rw [hfun]
  exact (hm.stronglyMeasurable.integral_prod_right'.measurable).const_mul (1 / 2)

private lemma hasSum_inner_binintIntegrand {ν x y u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦ ultrasphericalWeight ν n *
        (feldheimIntegrand ν n x u * (ultrasphericalW ν n).eval y))
      (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) := by
  have hμv : -1 / 2 < ν - 1 / 2 := by linarith
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure hμv
  have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
  have hqp := feldheimQuad_pos (Ioo_subset_Icc_self hx) hu
  set S := Real.sqrt (feldheimQuad x u)
  have hS : S ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
  set z := x / S
  have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc (Ioo_subset_Icc_self hx) hu
  have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) :=
    sqrt_feldheimQuad_mul_sqrt_one_sub_sq_loc (Ioo_subset_Icc_self hx) hu
  let G : ℕ → ℝ → ℝ := fun n v ↦
    ultrasphericalWeight ν n * S ^ n *
      (ultrasphericalW ν n).eval
        ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S)
  let bnd_v : ℕ → ℝ → ℝ := fun n _ ↦ ultrasphericalWeight ν n * S ^ n
  have hbnd_sum : Summable (fun n : ℕ ↦ ultrasphericalWeight ν n * S ^ n) :=
    summable_ultrasphericalWeight_mul_pow hν hS.1.le hS.2
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) (ultrasphericalMeasure (ν - 1 / 2)) := by
    intro n
    have hcont : Continuous fun v : ℝ ↦ ultrasphericalWeight ν n * S ^ n *
        (ultrasphericalW ν n).eval
          ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S) :=
      continuous_const.mul ((ultrasphericalW ν n).continuous.comp
        ((Continuous.add continuous_const
          (((continuous_const.mul continuous_id).mul continuous_const).mul
            continuous_const)).div_const S))
    exact hcont.aestronglyMeasurable
  have hG_le : ∀ n : ℕ, ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), ‖G n v‖ ≤ bnd_v n v := by
    intro n
    filter_upwards [hae_v] with v hv
    dsimp only [G, bnd_v]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ultrasphericalWeight_pos hν n).le,
      abs_pow, abs_of_pos hS.1]
    have hw_mem := binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) hy hu hv
    exact mul_le_of_le_one_right (mul_nonneg (ultrasphericalWeight_pos hν n).le (by positivity))
      (abs_eval_ultrasphericalW_le_one hν.le n hw_mem)
  have hG_lim : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2),
      HasSum (fun n ↦ G n v) (binintIntegrand ν 1 x y u v) := by
    filter_upwards [hae_v] with v hv
    have hw_mem := binint_w_mem_Icc_loc (Ioo_subset_Icc_self hx) hy hu hv
    have hpk := hasSum_ultraspherical_poissonKernel hν hw_mem ⟨by linarith [hS.1], hS.2⟩
    refine (hpk.congr_fun fun n ↦ rfl).trans_eq ?_
    rw [binintIntegrand_def, binintDenom_def, mul_one, one_pow, one_mul, hS2]
    congr 2
    have hS_ne : S ≠ 0 := hS.1.ne'
    rw [show S = Real.sqrt (feldheimQuad x u) by rfl] at hS_ne ⊢
    field_simp [hS_ne]
  have hdom := hasSum_integral_of_dominated_convergence bnd_v hG_meas hG_le
    (Eventually.of_forall fun _ ↦ hbnd_sum)
    (integrable_const (∑' n, ultrasphericalWeight ν n * S ^ n)) hG_lim
  refine hdom.congr_fun fun n ↦ ?_
  dsimp only [G]
  rw [feldheimIntegrand_of_mem_Ioo n (Ioo_subset_Icc_self hx) hu]
  have hSn : (feldheimQuad x u) ^ ((n : ℝ) / 2) = S ^ n := by
    rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.1.le,
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hSn]
  have hmul_G := ultrasphericalW_mul_eq_integral hν n hz hy
  have hmul_congr :
      ∫ v, (ultrasphericalW ν n).eval
        (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2))
        ∂ultrasphericalMeasure (ν - 1 / 2) =
      ∫ v, (ultrasphericalW ν n).eval
        ((x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) / S)
        ∂ultrasphericalMeasure (ν - 1 / 2) := by
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    congr 1
    refine (eq_div_iff hS.1.ne').mpr ?_
    calc (z * y + v * Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) * S
        = (z * S) * y + v * (S * Real.sqrt (1 - z ^ 2)) * Real.sqrt (1 - y ^ 2) := by ring
      _ = x * y + u * v * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
        rw [div_mul_cancel₀ x hS.1.ne', hS_sq_z]; ring
  rw [hmul_congr] at hmul_G
  rw [integral_const_mul, ← hmul_G]
  ring

private lemma integral_inner_binghamKernel_mul_ultrasphericalW {ν x u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    ∫ y, (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) *
        (ultrasphericalW ν n).eval y ∂ultrasphericalMeasure ν =
      feldheimIntegrand ν n x u := by
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  set S := Real.sqrt (feldheimQuad x u)
  have hS : S ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
  have hqp := feldheimQuad_pos (Ioo_subset_Icc_self hx) hu
  have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
  let H : ℕ → ℝ → ℝ := fun k y ↦
    ultrasphericalWeight ν k *
      (feldheimIntegrand ν k x u * (ultrasphericalW ν k).eval y) * (ultrasphericalW ν n).eval y
  let bnd : ℕ → ℝ → ℝ := fun k _ ↦ ultrasphericalWeight ν k * S ^ k
  have hbnd_sum : Summable (fun k : ℕ ↦ ultrasphericalWeight ν k * S ^ k) :=
    summable_ultrasphericalWeight_mul_pow hν hS.1.le hS.2
  have hH_meas : ∀ k : ℕ, AEStronglyMeasurable (H k) (ultrasphericalMeasure ν) := fun k ↦
    ((continuous_const.mul (continuous_const.mul (ultrasphericalW ν k).continuous)).mul
      (ultrasphericalW ν n).continuous).aestronglyMeasurable
  have hH_le : ∀ k : ℕ, ∀ᵐ y ∂ultrasphericalMeasure ν, ‖H k y‖ ≤ bnd k y := by
    intro k
    filter_upwards [hae_y] with y hy
    dsimp only [H, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (ultrasphericalWeight_pos hν k).le]
    have hfk : |feldheimIntegrand ν k x u| ≤ S ^ k := by
      have h1 := abs_feldheimIntegrand_le hν k (Ioo_subset_Icc_self hx) hu
      have hSk : (feldheimQuad x u) ^ ((k : ℝ) / 2) = S ^ k := by
        rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.1.le,
          show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
      rwa [hSk] at h1
    have hWk := abs_eval_ultrasphericalW_le_one hν.le k hy
    have hWn := abs_eval_ultrasphericalW_le_one hν.le n hy
    have hw_nn : 0 ≤ ultrasphericalWeight ν k := (ultrasphericalWeight_pos hν k).le
    calc ultrasphericalWeight ν k * (|feldheimIntegrand ν k x u| * |(ultrasphericalW ν k).eval y|) *
          |(ultrasphericalW ν n).eval y|
        ≤ ultrasphericalWeight ν k * (S ^ k * 1) * 1 := by
          gcongr
      _ = ultrasphericalWeight ν k * S ^ k := by ring
  have hH_lim : ∀ᵐ y ∂ultrasphericalMeasure ν,
      HasSum (fun k ↦ H k y)
        ((∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) *
          (ultrasphericalW ν n).eval y) := by
    filter_upwards [hae_y] with y hy
    exact (hasSum_inner_binintIntegrand hν hx hy hu).mul_right ((ultrasphericalW ν n).eval y)
  have hdom := hasSum_integral_of_dominated_convergence bnd hH_meas hH_le
    (Eventually.of_forall fun _ ↦ hbnd_sum)
    (integrable_const (∑' k, ultrasphericalWeight ν k * S ^ k)) hH_lim
  have hsum_single : HasSum (fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure ν)
      (feldheimIntegrand ν n x u) := by
    refine (hasSum_single n (f := fun k ↦ ∫ y, H k y ∂ultrasphericalMeasure ν)
      fun k hk ↦ ?_).trans_eq ?_
    · dsimp only [H]
      have hcongr : (fun y ↦ ultrasphericalWeight ν k *
            (feldheimIntegrand ν k x u * (ultrasphericalW ν k).eval y) *
            (ultrasphericalW ν n).eval y) =
          fun y ↦ (ultrasphericalWeight ν k * feldheimIntegrand ν k x u) *
            ((ultrasphericalW ν k).eval y * (ultrasphericalW ν n).eval y) := by
        ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν k n,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)), mul_zero]
    · dsimp only [H]
      have hcongr : (fun y ↦ ultrasphericalWeight ν n *
            (feldheimIntegrand ν n x u * (ultrasphericalW ν n).eval y) *
            (ultrasphericalW ν n).eval y) =
          fun y ↦ (ultrasphericalWeight ν n * feldheimIntegrand ν n x u) *
            ((ultrasphericalW ν n).eval y * (ultrasphericalW ν n).eval y) := by
        ext y; ring
      rw [hcongr, integral_const_mul, integral_ultrasphericalW_mul hν n n]
      simp only [↓reduceIte]
      rw [mul_right_comm, mul_inv_cancel₀ (ultrasphericalWeight_pos hν n).ne', one_mul]
  exact hdom.unique hsum_single

private lemma binghamKernel_inner_nonneg {ν x y u : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2) := by
  refine integral_nonneg_of_ae ?_
  have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
  filter_upwards [hae_v] with v hv
  exact binintIntegrand_one_nonneg hx hy hu hv

private lemma lintegral_binghamKernel_inner_eq_one {ν x u : ℝ} (hν : 0 < ν)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ y, ENNReal.ofReal
        (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
      ∂ultrasphericalMeasure ν = 1 := by
  have hprob_v : IsProbabilityMeasure (ultrasphericalMeasure (ν - 1 / 2)) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  have hker_nn : ∀ᵐ y ∂ultrasphericalMeasure ν,
      0 ≤ ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2) := by
    filter_upwards [hae_y] with y hy
    exact binghamKernel_inner_nonneg hx hy hu
  have hker_int_eq :
      ∫ y, (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
        ∂ultrasphericalMeasure ν = 1 := by
    have h0 := integral_inner_binghamKernel_mul_ultrasphericalW hν hx hu 0
    simp only [ultrasphericalW_zero, eval_one, mul_one] at h0
    have hF0 : feldheimIntegrand ν 0 x u = 1 := by
      rw [feldheimIntegrand_of_mem_Ioo 0 (Ioo_subset_Icc_self hx) hu]
      simp [Real.rpow_zero]
    rwa [hF0] at h0
  have hS : Real.sqrt (feldheimQuad x u) ∈ Ioo (0 : ℝ) 1 := sqrt_feldheimQuad_mem_Ioo hx hu
  have hK_integrable :
      Integrable (fun y ↦ ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
        (ultrasphericalMeasure ν) := by
    have hm : AEStronglyMeasurable
        (fun y ↦ ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
        (ultrasphericalMeasure ν) :=
      ((measurable_binghamKernel ν x).comp measurable_prodMk_left).aestronglyMeasurable
    have hae_v : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), v ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc (ν - 1 / 2)
    have hq := feldheimQuad_mem_Ioo_of_mem_Ioo hx hu
    set S := Real.sqrt (feldheimQuad x u)
    set C : ℝ := (1 - feldheimQuad x u) / ((1 - S) ^ 2) ^ (ν + 1)
    refine Integrable.of_bound hm C ?_
    filter_upwards [hae_y] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae (by
      filter_upwards [hae_v] with v hv
      exact binintIntegrand_one_nonneg hx hy hu hv))]
    have hbd_ae : ∀ᵐ v ∂ultrasphericalMeasure (ν - 1 / 2), binintIntegrand ν 1 x y u v ≤ C := by
      filter_upwards [hae_v] with v hv
      have hdenom_lb := (binintDenom_one_lb hx hy hu hv).1
      have hnum_nn : 0 ≤ 1 - feldheimQuad x u := sub_nonneg.mpr hq.2.le
      rw [binintIntegrand_def, one_pow, one_mul]
      exact div_le_div_of_nonneg_left hnum_nn
        (Real.rpow_pos_of_pos (sq_pos_of_pos (sub_pos.mpr hS.2)) _)
        (Real.rpow_le_rpow (sq_nonneg _) hdenom_lb (by linarith))
    have h_int_v : Integrable (fun v ↦ binintIntegrand ν 1 x y u v)
        (ultrasphericalMeasure (ν - 1 / 2)) := by
      have hm_v : AEStronglyMeasurable (fun v ↦ binintIntegrand ν 1 x y u v)
          (ultrasphericalMeasure (ν - 1 / 2)) :=
        ((measurable_binintIntegrand ν 1 x).comp
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aestronglyMeasurable
      refine Integrable.of_bound hm_v C ?_
      filter_upwards [hae_v, hbd_ae] with v hv hle
      rw [Real.norm_eq_abs, abs_of_nonneg (binintIntegrand_one_nonneg hx hy hu hv)]
      exact hle
    have hmono := integral_mono_ae h_int_v (integrable_const C) hbd_ae
    simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul] using hmono
  rw [← ofReal_integral_eq_lintegral_ofReal hK_integrable hker_nn, hker_int_eq, ENNReal.ofReal_one]

private lemma integrable_binghamKernel_prod {ν lam x : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable
      (Function.uncurry fun u y ↦
        ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2))
      ((sonineMeasure ν lam).prod (ultrasphericalMeasure ν)) := by
  have hprob_s : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) hlam
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hm := measurable_binghamKernel ν x
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
  dsimp only [Function.uncurry]
  have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  have hcongr : ∫⁻ u, ∫⁻ y, ‖∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)‖ₑ
        ∂ultrasphericalMeasure ν ∂sonineMeasure ν lam =
      ∫⁻ u, (1 : ENNReal) ∂sonineMeasure ν lam := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_u] with u hu
    rw [← lintegral_binghamKernel_inner_eq_one hν hx hu]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_y] with y hy
    have hnn : 0 ≤ ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2) := by
      exact binghamKernel_inner_nonneg hx hy hu
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
  rw [hcongr, lintegral_const, measure_univ, one_mul]
  exact ENNReal.one_lt_top

theorem binghamDensity_nonneg_ae {ν lam x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ᵐ y ∂ultrasphericalMeasure ν, 0 ≤ binghamDensity ν lam x y := by
  have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
  have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
  filter_upwards [hae_y] with y hy
  rw [binghamDensity_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hae_u] with u hu
  exact binghamKernel_inner_nonneg hx hy hu

theorem integrable_binghamDensity {ν lam x : ℝ} (hν : 0 < ν) (hlam : ν < lam)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Integrable (binghamDensity ν lam x) (ultrasphericalMeasure ν) := by
  have : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) hlam
  have : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have h := (integrable_binghamKernel_prod hν hlam hx).integral_prod_right
  have hfun : (fun y ↦ ∫ u, Function.uncurry (fun u y ↦
      ∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) (u, y)
      ∂sonineMeasure ν lam) = binghamDensity ν lam x := by
    ext y; rw [binghamDensity_def]; rfl
  rwa [hfun] at h

theorem integral_binghamDensity_mul_ultrasphericalW {ν lam x : ℝ} (hν : 0 < ν)
    (hlam : ν < lam) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (n : ℕ) :
    ∫ y, (ultrasphericalW ν n).eval y * binghamDensity ν lam x y ∂ultrasphericalMeasure ν =
      (ultrasphericalW lam n).eval x := by
  have hprob_s : IsProbabilityMeasure (sonineMeasure ν lam) :=
    isProbabilityMeasure_sonineMeasure (by linarith) hlam
  have hprob_y : IsProbabilityMeasure (ultrasphericalMeasure ν) :=
    isProbabilityMeasure_ultrasphericalMeasure (by linarith)
  have hker := integrable_binghamKernel_prod hν hlam hx
  let G : ℝ → ℝ → ℝ := fun u y ↦
    (∫ v, binintIntegrand ν 1 x y u v ∂ultrasphericalMeasure (ν - 1 / 2)) *
      (ultrasphericalW ν n).eval y
  have hG_int : Integrable (Function.uncurry G)
      ((sonineMeasure ν lam).prod (ultrasphericalMeasure ν)) := by
    have hm : AEStronglyMeasurable (Function.uncurry G)
        ((sonineMeasure ν lam).prod (ultrasphericalMeasure ν)) :=
      ((measurable_binghamKernel ν x).mul
        ((ultrasphericalW ν n).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    refine hker.mono' hm ?_
    have hae_y : ∀ᵐ y ∂ultrasphericalMeasure ν, y ∈ Icc (-1 : ℝ) 1 := by
      rw [ae_iff]; exact ultrasphericalMeasure_compl_Icc ν
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(sonineMeasure ν lam).prod (ultrasphericalMeasure ν),
        p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 := by
      have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
        rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
      exact (Measure.quasiMeasurePreserving_fst.ae hae_u).and
        (Measure.quasiMeasurePreserving_snd.ae hae_y)
    filter_upwards [hae_prod] with p hp
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ ∫ v, binintIntegrand ν 1 x p.2 p.1 v ∂ultrasphericalMeasure (ν - 1 / 2) := by
      exact binghamKernel_inner_nonneg hx hp.2 hp.1
    rw [abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn
      (abs_eval_ultrasphericalW_le_one hν.le n hp.2)
  have hswap := integral_integral_swap hG_int
  have hRHS : ∫ u, ∫ y, G u y ∂ultrasphericalMeasure ν ∂sonineMeasure ν lam =
      (ultrasphericalW lam n).eval x := by
    have hae_u : ∀ᵐ u ∂sonineMeasure ν lam, u ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact sonineMeasure_compl_Ioo ν lam
    have hcongr : ∫ u, ∫ y, G u y ∂ultrasphericalMeasure ν ∂sonineMeasure ν lam =
        ∫ u, feldheimIntegrand ν n x u ∂sonineMeasure ν lam := by
      refine integral_congr_ae ?_
      filter_upwards [hae_u] with u hu
      exact integral_inner_binghamKernel_mul_ultrasphericalW hν hx hu n
    rw [hcongr, ← eval_ultrasphericalW_eq_feldheim_vilenkin hν hlam n (Ioo_subset_Icc_self hx)]
  have hLHS : ∫ y, (ultrasphericalW ν n).eval y * binghamDensity ν lam x y
        ∂ultrasphericalMeasure ν =
      ∫ y, ∫ u, G u y ∂sonineMeasure ν lam ∂ultrasphericalMeasure ν := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [G, binghamDensity]
    rw [integral_mul_const, mul_comm]
  rw [hLHS, ← hswap, hRHS]

theorem hasSum_poisson_zero {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 2) * r ^ n * Real.cos ((n : ℝ) * θ))
      ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)) := by
  have hz_norm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_lt.mpr hr
  have hgeom := hasSum_geometric_of_norm_lt_one hz_norm
  have hgeom' : HasSum (fun n : ℕ ↦ ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n)
      (1 / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))) := by
    simpa only [one_div] using hgeom
  have hre : HasSum
      (fun n : ℕ ↦ (((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n).re)
      ((1 / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))).re) :=
    Complex.reCLM.hasSum hgeom'
  have hre_doubled : HasSum
      (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 2) * r ^ n * Real.cos ((n : ℝ) * θ))
      (2 * (1 / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))).re - 1) := by
    have hcomb := (hre.mul_left 2).sub
      (hasSum_single 0 (f := fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) fun k hk ↦ by simp [hk])
    simp only [↓reduceIte] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    have hpow : ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n =
        (r ^ n : ℝ) * Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
      congr 2
      push_cast
      ring
    have hre_n : (((r : ℂ) * Complex.exp (θ * Complex.I)) ^ n).re =
        r ^ n * Real.cos ((n : ℝ) * θ) := by
      rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
        mul_one]
    rcases n with _ | m
    · simp; norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, hre_n]; ring
  suffices hsum_eq : 2 * (1 / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))).re - 1 =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) by
    exact hsum_eq ▸ hre_doubled
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hz_re : z.re = r * Real.cos θ := by
    dsimp only [z]
    rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hz_normSq : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [Complex.normSq_sub, Complex.normSq_one, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    have hz_nsq : Complex.normSq z = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    rw [hz_nsq, hz_re]
    ring
  have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
    have hrc : r * Real.cos θ ≤ |r| := (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
    nlinarith [sq_pos_of_pos (sub_pos.mpr (abs_lt.mpr hr)), sq_abs r]
  have h1z_re : (1 / (1 - z)).re = (1 - r * Real.cos θ) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.sub_re, Complex.one_re, hz_re, hz_normSq]
  rw [h1z_re]
  field_simp [hden_pos.ne']
  ring

theorem summable_chebyshev_weight_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 2) * r ^ n) := by
  refine ((summable_geometric_of_lt_one hr0 hr1).mul_left 2).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
  split_ifs
  · rw [abs_one]; nlinarith [pow_nonneg hr0 n]
  · rw [abs_of_pos two_pos]

private lemma integral_ultrasphericalMeasure_zero_eq_cos (f : ℝ → ℝ) :
    ∫ y, f y ∂ultrasphericalMeasure 0 =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos,
    Polynomial.Chebyshev.integral_measureT,
    integral_ultrasphericalMeasure_eq_intervalIntegral (by norm_num : (-1 / 2 : ℝ) < 0)]
  rw [zero_add, zero_add, zero_sub, Real.Gamma_one, Real.Gamma_one_half_eq]
  have hcongr : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) ^ (-(1 / 2 : ℝ)) * f y =
      ∫ y in (-1 : ℝ)..1, f y * (Real.sqrt (1 - y ^ 2))⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ y ∂volume, y ≠ (1 : ℝ) by rw [ae_iff]; simp] with y hy1 hy
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, lt_of_le_of_ne hy.2 hy1]
    rw [Real.rpow_neg hy2.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hcongr, Real.mul_self_sqrt Real.pi_pos.le]
  simp only [Real.sqrt_inv]

theorem integral_ultrasphericalW_zero_mul (m n : ℕ) :
    ∫ y, (ultrasphericalW 0 m).eval y * (ultrasphericalW 0 n).eval y ∂ultrasphericalMeasure 0 =
      if m = n then (if n = 0 then (1 : ℝ) else 1 / 2) else 0 := by
  rw [integral_ultrasphericalMeasure_zero_eq_cos]
  simp only [ultrasphericalW_zero_param]
  rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos
    (f := fun x ↦ (Polynomial.Chebyshev.T ℝ m).eval x * (Polynomial.Chebyshev.T ℝ n).eval x)]
  split_ifs with hmn hn
  · subst hmn hn
    rw [Nat.cast_zero]
    exact (congrArg (fun x ↦ 1 / Real.pi * x)
      Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero).trans
      (one_div_mul_cancel Real.pi_pos.ne')
  · subst hmn
    rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hn]
    field_simp [Real.pi_pos.ne']
  · rw [Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmn, mul_zero]

theorem eval_ultrasphericalW_zero_mul_zero_eq_half_sum (n : ℕ) {z y : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (ultrasphericalW 0 n).eval z * (ultrasphericalW 0 n).eval y =
      (1 / 2) * ((ultrasphericalW 0 n).eval
        (z * y - Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2)) +
        (ultrasphericalW 0 n).eval (z * y + Real.sqrt (1 - z ^ 2) * Real.sqrt (1 - y ^ 2))) := by
  set α := Real.arccos z
  set β := Real.arccos y
  have hcos_α : Real.cos α = z := Real.cos_arccos hz.1 hz.2
  have hcos_β : Real.cos β = y := Real.cos_arccos hy.1 hy.2
  have hsin_α : Real.sin α = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
  have hsin_β : Real.sin β = Real.sqrt (1 - y ^ 2) := Real.sin_arccos y
  rw [← hsin_α, ← hsin_β, ← hcos_α, ← hcos_β, ← Real.cos_add, ← Real.cos_sub,
    eval_cos_ultrasphericalW_zero, eval_cos_ultrasphericalW_zero,
    eval_cos_ultrasphericalW_zero, eval_cos_ultrasphericalW_zero]
  have h := Real.two_mul_cos_mul_cos ((n : ℝ) * α) ((n : ℝ) * β)
  rw [show (n : ℝ) * (α + β) = (n : ℝ) * α + (n : ℝ) * β by ring,
    show (n : ℝ) * (α - β) = (n : ℝ) * α - (n : ℝ) * β by ring]
  linarith

theorem eval_ultrasphericalW_zero_eq_feldheim_vilenkin {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (ultrasphericalW lam n).eval x =
      ∫ u, feldheimIntegrand 0 n x u ∂sonineMeasure 0 lam := by
  have hprob_s : IsProbabilityMeasure (sonineMeasure 0 lam) :=
    isProbabilityMeasure_sonineMeasure (by norm_num) hlam
  have hae_u : ∀ᵐ u ∂sonineMeasure 0 lam, u ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; exact sonineMeasure_compl_Ioo 0 lam
  have h_odd_s : ∀ m : ℕ, Odd m →
      ∫ t, t ^ m ∂ultrasphericalMeasure (lam - 1 / 2) = 0 := by
    rintro m ⟨q, rfl⟩
    rw [integral_ultrasphericalMeasure_eq_intervalIntegral (by linarith)]
    let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * q + 1)
    have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
    have hn : ∫ t in (-1 : ℝ)..1, f (-t) = -(∫ t in (-1 : ℝ)..1, f t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [f]; rw [neg_sq, Odd.neg_pow ⟨q, rfl⟩, mul_neg]
    rw [neg_neg, hn] at hc
    have h0 : ∫ t in (-1 : ℝ)..1, f t = 0 := by linarith
    dsimp only [f] at h0; rw [h0, mul_zero]
  have h_even_lam : ∀ j : ℕ,
      ∫ t, t ^ (2 * j) ∂ultrasphericalMeasure (lam - 1 / 2) =
        (Real.Gamma (lam + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2)) /
          (Real.sqrt Real.pi * Real.Gamma (lam + (j : ℝ) + 1 / 2)) := by
    intro j
    rw [integral_ultrasphericalMeasure_eq_intervalIntegral (by linarith)]
    have hsplit : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * j) =
        2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * j) := by
      let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * j)
      have hneg := intervalIntegral.integral_comp_neg g (a := (-1 : ℝ)) (b := 0)
      rw [neg_neg, neg_zero] at hneg
      have hg_even : ∫ s in (-1 : ℝ)..0, g (-s) = ∫ s in (-1 : ℝ)..0, g s :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [g]; rw [neg_sq, pow_mul, neg_sq, ← pow_mul]
      have hfull : IntervalIntegrable g volume (-1) 1 := by
        refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := lam - 1) (β := lam - 1)
          (by linarith) (by linarith) (continuous_pow (2 * j)).continuousOn).congr fun t ht ↦ ?_
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        dsimp only [g]
        rw [show lam - 1 / 2 - 1 / 2 = lam - 1 by ring,
          show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
          Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
      have hsub1 : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_right zero_le_one
      have hsub2 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_left (by norm_num)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hfull.mono_set hsub1) (hfull.mono_set hsub2)
      change ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t
      linarith
    have h01 : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * j) =
        ProbabilityTheory.beta ((j : ℝ) + 1 / 2) lam / 2 := by
      have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
        ext s; simp only [mem_image, Set.mem_Ioo]
        refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hts⟩ ↦ hts ▸ ⟨by positivity, by nlinarith⟩,
          fun ⟨hs0, hs1⟩ ↦ ⟨Real.sqrt s, ⟨Real.sqrt_pos.mpr hs0, ?_⟩, Real.sq_sqrt hs0.le⟩⟩
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs0.le hs1
      have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun t ht s hs hts ↦ by
        nlinarith [sq_nonneg (t - s), ht.1, hs.1]
      have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt) hinj
        (fun s ↦ s ^ ((j : ℝ) + 1 / 2 - 1) * (1 - s) ^ (lam - 1))
      rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j]) hlam]
        at hsub
      have hcongr : ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
            ((t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (lam - 1)) =
          2 * ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) * t ^ (2 * j) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht0 : 0 < t := ht.1
        have hpow : t * (t ^ 2) ^ ((j : ℝ) + 1 / 2 - 1) = t ^ (2 * j) := by
          rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht0, show 1 + (2 : ℝ) * ((j : ℝ) + 1 / 2 - 1) = ((2 * j : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast]
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one, smul_eq_mul,
          abs_of_pos (mul_pos two_pos ht0)]
        rw [show lam - 1 / 2 - 1 / 2 = lam - 1 by ring]
        linear_combination 2 * (1 - t ^ 2) ^ (lam - 1) * hpow
      rw [hcongr] at hsub
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      linarith
    rw [hsplit, h01, ProbabilityTheory.beta,
      show lam - 1 / 2 + 1 = lam + 1 / 2 by ring,
      show lam - 1 / 2 + 1 / 2 = lam by ring,
      show (j : ℝ) + 1 / 2 + lam = lam + (j : ℝ) + 1 / 2 by ring]
    have hGl : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hGlj : Real.Gamma (lam + (j : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hGl, hGlj, hpi]
  have hmoment : ∀ k : ℕ,
      ∫ t, t ^ k ∂ultrasphericalMeasure (lam - 1 / 2) =
        (∫ u, u ^ k ∂sonineMeasure 0 lam) *
          ((1 / 2 : ℝ) * ((-1 : ℝ) ^ k + (1 : ℝ) ^ k)) := by
    intro k
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hk
    · rw [show j + j = 2 * j by omega, h_even_lam j,
        integral_pow_even_sonineMeasure (by norm_num) hlam j, zero_add]
      have hneg1 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [hneg1, one_pow]
      rw [zero_add, Real.Gamma_one_half_eq]
      have hGj : Real.Gamma ((j : ℝ) + 1 / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
      have hGlj : Real.Gamma (lam + (j : ℝ) + 1 / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hGj, hGlj, hpi]; ring
    · rw [h_odd_s k hk, hk.neg_one_pow, one_pow]; ring
  have hlap_lam :
      (((ultrasphericalW lam n).eval x : ℝ) : ℂ) =
        ∫ t, ((x : ℂ) + Complex.I * (t : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n
          ∂ultrasphericalMeasure (lam - 1 / 2) := by
    have hlap := Polynomial.eval_gegenbauerPoly_div_eval_one_eq_laplace_integral hlam n hx
    rw [← eval_ultrasphericalW_eq_div_gegenbauerPoly hlam n x] at hlap
    have hmeas : Measurable (ultrasphericalDensity (lam - 1 / 2)) := by
      have hfun : ultrasphericalDensity (lam - 1 / 2) = fun t ↦
          (Real.Gamma (lam - 1 / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma (lam - 1 / 2 + 1 / 2))) *
            (1 - t ^ 2) ^ (lam - 1 / 2 - 1 / 2) := funext (ultrasphericalDensity_def _)
      rw [hfun]
      exact measurable_const.mul ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _)
    rw [hlap, ultrasphericalMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [ENNReal.toReal_ofReal (ultrasphericalDensity_nonneg (by linarith) hs), Complex.real_smul,
      ultrasphericalDensity_def, show lam - 1 / 2 + 1 = lam + 1 / 2 by ring,
      show lam - 1 / 2 + 1 / 2 = lam by ring, show lam - 1 / 2 - 1 / 2 = lam - 1 by ring]
    push_cast; ring
  have hlap_zero : ∀ z : ℝ, z ∈ Set.Icc (-1 : ℝ) 1 →
      (((ultrasphericalW 0 n).eval z : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (((z : ℂ) + Complex.I * (-1 : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ)) ^ n +
          ((z : ℂ) + Complex.I * (1 : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ)) ^ n) := by
    intro z hz
    set θ := Real.arccos z
    have hcz : Real.cos θ = z := Real.cos_arccos hz.1 hz.2
    have hsz : Real.sin θ = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
    rw [← hcz, eval_cos_ultrasphericalW_zero, hcz, ← hsz, ← hcz]
    have hexp_pos : ((Real.cos θ : ℂ) + Complex.I * (1 : ℂ) * (Real.sin θ : ℂ)) ^ n =
        Real.cos ((n : ℝ) * θ) + Complex.I * Real.sin ((n : ℝ) * θ) := by
      have h1 : (Real.cos θ : ℂ) + Complex.I * (1 : ℂ) * (Real.sin θ : ℂ) =
          Complex.exp (θ * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [h1, ← Complex.exp_nat_mul, show (n : ℂ) * (θ * Complex.I) = ((n : ℝ) * θ : ℝ) * Complex.I
        by push_cast; ring, Complex.exp_mul_I]
      push_cast; ring
    have hexp_neg : ((Real.cos θ : ℂ) + Complex.I * (-1 : ℂ) * (Real.sin θ : ℂ)) ^ n =
        Real.cos ((n : ℝ) * θ) - Complex.I * Real.sin ((n : ℝ) * θ) := by
      have h1 : (Real.cos θ : ℂ) + Complex.I * (-1 : ℂ) * (Real.sin θ : ℂ) =
          Complex.exp ((-θ : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [h1, ← Complex.exp_nat_mul, show (n : ℂ) * ((-θ : ℝ) * Complex.I) =
        (-((n : ℝ) * θ) : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [hexp_pos, hexp_neg]
    push_cast; ring
  let c : ℕ → ℂ := fun k ↦
    (n.choose k : ℂ) * (x : ℂ) ^ (n - k) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ k
  have h_pow_int_c : ∀ k : ℕ,
      ∫ t : ℝ, (t : ℂ) ^ k ∂ultrasphericalMeasure (lam - 1 / 2) =
        ((∫ t : ℝ, t ^ k ∂ultrasphericalMeasure (lam - 1 / 2) : ℝ) : ℂ) := by
    intro k
    have hint := integrable_ultrasphericalMeasure_of_continuousOn
      (μ := lam - 1 / 2) (by linarith) (continuous_pow k).continuousOn
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  have h_pow_int_s : ∀ k : ℕ,
      ∫ u : ℝ, (u : ℂ) ^ k ∂sonineMeasure 0 lam =
        ((∫ u : ℝ, u ^ k ∂sonineMeasure 0 lam : ℝ) : ℂ) := by
    intro k
    have hint := integrable_sonineMeasure_of_continuousOn (by norm_num) hlam
      (continuous_pow k).continuousOn
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  have hsum_int_c : ∀ (N : ℕ) (G : ℕ → ℝ → ℂ),
      (∀ k ∈ range N, Integrable (G k) (ultrasphericalMeasure (lam - 1 / 2))) →
      (Integrable (fun t ↦ ∑ k ∈ range N, G k t) (ultrasphericalMeasure (lam - 1 / 2)) ∧
        ∫ t, (∑ k ∈ range N, G k t) ∂ultrasphericalMeasure (lam - 1 / 2) =
          ∑ k ∈ range N, ∫ t, G k t ∂ultrasphericalMeasure (lam - 1 / 2)) := by
    intro N G hG
    have : IsProbabilityMeasure (ultrasphericalMeasure (lam - 1 / 2)) :=
      isProbabilityMeasure_ultrasphericalMeasure (by linarith)
    induction N with
    | zero => simp
    | succ M ih =>
      have hM : ∀ k ∈ range M, Integrable (G k) (ultrasphericalMeasure (lam - 1 / 2)) :=
        fun k hk ↦ hG k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      obtain ⟨hiM, heqM⟩ := ih hM
      have hi_last := hG M (Finset.mem_range.mpr (Nat.lt_succ_self M))
      simp_rw [Finset.sum_range_succ]
      exact ⟨hiM.add hi_last, by rw [integral_add hiM hi_last, heqM]⟩
  have hsum_int_s : ∀ (N : ℕ) (G : ℕ → ℝ → ℂ),
      (∀ k ∈ range N, Integrable (G k) (sonineMeasure 0 lam)) →
      (Integrable (fun u ↦ ∑ k ∈ range N, G k u) (sonineMeasure 0 lam) ∧
        ∫ u, (∑ k ∈ range N, G k u) ∂sonineMeasure 0 lam =
          ∑ k ∈ range N, ∫ u, G k u ∂sonineMeasure 0 lam) := by
    intro N G hG
    induction N with
    | zero => simp
    | succ M ih =>
      have hM : ∀ k ∈ range M, Integrable (G k) (sonineMeasure 0 lam) :=
        fun k hk ↦ hG k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      obtain ⟨hiM, heqM⟩ := ih hM
      have hi_last := hG M (Finset.mem_range.mpr (Nat.lt_succ_self M))
      simp_rw [Finset.sum_range_succ]
      exact ⟨hiM.add hi_last, by rw [integral_add hiM hi_last, heqM]⟩
  have hLHS : (((ultrasphericalW lam n).eval x : ℝ) : ℂ) =
      ∑ k ∈ range (n + 1), c k * ((∫ t, t ^ k ∂ultrasphericalMeasure (lam - 1 / 2) : ℝ) : ℂ) := by
    rw [hlap_lam]
    have hexp : (fun t : ℝ ↦ ((x : ℂ) + Complex.I * (t : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)) ^ n) =
        fun t : ℝ ↦ ∑ k ∈ range (n + 1), c k * (t : ℂ) ^ k := by
      ext t
      rw [add_comm (x : ℂ), add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]
      rw [show Complex.I * (t : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
        (t : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) by ring, mul_pow]
      ring
    rw [hexp, (hsum_int_c (n + 1) (fun k (t : ℝ) ↦ c k * (t : ℂ) ^ k) fun k _ ↦ by
      have hint := (Complex.ofRealCLM.integrable_comp
        (integrable_ultrasphericalMeasure_of_continuousOn (μ := lam - 1 / 2) (by linarith)
          (continuous_pow k).continuousOn)).const_mul (c k)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hint).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, h_pow_int_c k]
  have hint_F : Integrable (feldheimIntegrand 0 n x) (sonineMeasure 0 lam) := by
    have hmeas : AEStronglyMeasurable (feldheimIntegrand 0 n x) (sonineMeasure 0 lam) := by
      have hcont : ContinuousOn (fun u : ℝ ↦ (feldheimQuad x u) ^ ((n : ℝ) / 2) *
          (ultrasphericalW 0 n).eval (x / Real.sqrt (feldheimQuad x u))) (Ioo (0 : ℝ) 1) := by
        refine ContinuousOn.mul ?_ ?_
        · exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
            (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity))
        · refine (ultrasphericalW 0 n).continuous.comp_continuousOn ?_
          refine ContinuousOn.div continuousOn_const ?_ fun u hu ↦
            (Real.sqrt_pos.mpr (feldheimQuad_pos hx hu)).ne'
          exact (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
            (continuous_pow 2)).continuousOn.sqrt)
      refine AEStronglyMeasurable.congr (f := Set.indicator (Ioo (0 : ℝ) 1)
        (fun u ↦ (feldheimQuad x u) ^ ((n : ℝ) / 2) *
          (ultrasphericalW 0 n).eval (x / Real.sqrt (feldheimQuad x u))))
        ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hcont.aestronglyMeasurable measurableSet_Ioo)) ?_
      filter_upwards [hae_u] with u hu
      simp [hu, feldheimIntegrand_of_mem_Ioo n hx hu]
    refine Integrable.of_bound hmeas 1 ?_
    filter_upwards [hae_u] with u hu
    rw [Real.norm_eq_abs, feldheimIntegrand_of_mem_Ioo n hx hu, abs_mul]
    have hqm := feldheimQuad_mem_Icc hx (Ioo_subset_Icc_self hu)
    have hrp : |(feldheimQuad x u) ^ ((n : ℝ) / 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hqm.1 _)]
      exact Real.rpow_le_one hqm.1 hqm.2 (by positivity)
    exact (mul_le_mul hrp
      (abs_eval_ultrasphericalW_le_one le_rfl n (div_sqrt_feldheimQuad_mem_Icc hx hu))
      (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hRHS_complex : ((∫ u, feldheimIntegrand 0 n x u ∂sonineMeasure 0 lam : ℝ) : ℂ) =
      ∑ k ∈ range (n + 1), c k *
        ((∫ u, u ^ k ∂sonineMeasure 0 lam : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * ((-1 : ℂ) ^ k + (1 : ℂ) ^ k)) := by
    have hcomp_F := Complex.ofRealCLM.integral_comp_comm hint_F
    simp only [Complex.ofRealCLM_apply] at hcomp_F
    rw [← hcomp_F]
    have hcongr_u : ∫ u, ((feldheimIntegrand 0 n x u : ℝ) : ℂ) ∂sonineMeasure 0 lam =
        ∫ u, ∑ k ∈ range (n + 1), c k * (u : ℂ) ^ k *
          ((1 / 2 : ℂ) * ((-1 : ℂ) ^ k + (1 : ℂ) ^ k))
          ∂sonineMeasure 0 lam := by
      refine integral_congr_ae ?_
      filter_upwards [hae_u] with u hu
      have hqp := feldheimQuad_pos hx hu
      set S := Real.sqrt (feldheimQuad x u)
      have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
      have hS2 : S ^ 2 = feldheimQuad x u := Real.sq_sqrt hqp.le
      set z := x / S
      have hz : z ∈ Icc (-1 : ℝ) 1 := div_sqrt_feldheimQuad_mem_Icc hx hu
      rw [feldheimIntegrand_of_mem_Ioo n hx hu]
      have hSn : (feldheimQuad x u) ^ ((n : ℝ) / 2) = S ^ n := by
        rw [← hS2, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS_pos.le,
          show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hSn, Complex.ofReal_mul, hlap_zero z hz]
      have hS_sq_z : S * Real.sqrt (1 - z ^ 2) = u * Real.sqrt (1 - x ^ 2) :=
        sqrt_feldheimQuad_mul_sqrt_one_sub_sq_loc hx hu
      have hS_mul_c : (S : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ) =
          (u : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) := by exact_mod_cast hS_sq_z
      have harg_pm : ∀ ε : ℂ,
          (S : ℂ) * ((z : ℂ) + Complex.I * ε * (Real.sqrt (1 - z ^ 2) : ℂ)) =
          (x : ℂ) + ε * (u : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) := fun ε ↦ by
        calc (S : ℂ) * ((z : ℂ) + Complex.I * ε * (Real.sqrt (1 - z ^ 2) : ℂ))
            = (S : ℂ) * (z : ℂ) + Complex.I * ε * ((S : ℂ) * (Real.sqrt (1 - z ^ 2) : ℂ)) := by
              ring
          _ = (x : ℂ) +
              ε * (u : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) := by
            rw [show (S : ℂ) * (z : ℂ) = (x : ℂ) by
              exact_mod_cast (mul_div_cancel₀ x hS_pos.ne'), hS_mul_c]; ring
      rw [Complex.ofReal_pow, mul_left_comm ((S : ℂ) ^ n) (1 / 2 : ℂ), mul_add,
        ← mul_pow,
        ← mul_pow, harg_pm (-1), harg_pm 1]
      have hexp_pm : ∀ ε : ℂ,
          ((x : ℂ) + ε * (u : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))) ^ n =
          ∑ k ∈ range (n + 1), c k * (u : ℂ) ^ k * ε ^ k := fun ε ↦ by
        rw [add_comm (x : ℂ), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [c]
        rw [mul_pow, mul_pow]
        ring
      rw [hexp_pm (-1), hexp_pm 1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcongr_u, (hsum_int_s (n + 1) (fun k (u : ℝ) ↦ c k * (u : ℂ) ^ k *
        ((1 / 2 : ℂ) * ((-1 : ℂ) ^ k + (1 : ℂ) ^ k))) fun k _ ↦ by
      have hint := ((Complex.ofRealCLM.integrable_comp
        (integrable_sonineMeasure_of_continuousOn (by norm_num) hlam
          (continuous_pow k).continuousOn)).const_mul (c k)).mul_const
        ((1 / 2 : ℂ) * ((-1 : ℂ) ^ k + (1 : ℂ) ^ k))
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using hint).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, h_pow_int_s k, mul_assoc]
  exact Complex.ofReal_injective <| hLHS.trans (by
    rw [hRHS_complex]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmoment k, Complex.ofReal_mul]
    push_cast
    dsimp only [c]; ring)


end Papers.arxiv_2101_11809
