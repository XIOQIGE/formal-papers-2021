module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang
   Wang, "Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic
   Geometry", arXiv:2103.02450 (v1), https://arxiv.org/abs/2103.02450. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# System Model: Device Deployment, Rayleigh Fading, Path Loss, and NOMA Signal Model

This module formalizes Section II of `arXiv:2103.02450v1` (*Multi-cell NOMA: Coherent
Reconfigurable Intelligent Surfaces Model With Stochastic Geometry*):

1. **Spatial deployment and 2-D HPPP nearest-neighbor distance distributions** (Section II-A):
   - Planar annulus `annulus a b` ($\mathbb{O}(a, b)$) and nearest-BS association distance
     `nearestBsDist` (Eq. (1)).
   - The $n$-th nearest base-station distance PDF `nthNearestBsPdf` (Eq. (2), ``)
     and nearest base-station distance PDF `nearestBsPdf` (Eq. (3), ``), their
     identification with the transformed Erlang/Gamma law, their exact cumulative distribution
     functions in terms of `TauCeti.regularizedGamma` (the 2-D homogeneous Poisson point process
     ball-count tail), and normalization over $(0, \infty)$.
2. **Multi-path Rayleigh fading and path loss model** (Section II-B):
   - Rayleigh amplitude PDF `rayleighPdf` and CDF `rayleighCdf`, derivative and integral
     identities, normalization on $(0, \infty)$, and bridge from squared Rayleigh amplitude to
     the unit-rate exponential / Gamma law `ProbabilityTheory.gammaMeasure 1 1`.
   - Canonical Rayleigh fading measure `rayleighMeasure` defined as the specialization
     `ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2)` from
     `PaperLib.Probability.Distributions.Rayleigh`, together with density bridge lemmas
     `rayleighPDFReal_eq_rayleighPdf` and `rayleighPDFReal_eq_ite`.
   - Distance-dependent path loss functions `pathLossBR`, `pathLossRU`, `pathLossBU`, and
     `pathLossConnected` (Eqs. (4)–(7)).
3. **Downlink RIS-aided NOMA signal and SINR model** (Section II-C):
   - Complex channel gains `channelGainBU`, `channelVecRU`, `channelVecBR`, diagonal RIS
     reflection matrix `risPhaseShiftMatrix` ($\mathbf{\Theta}$), and composite channel
     `compositeRisChannel` ($\mathbf{G}_{RU}\mathbf{\Theta}\mathbf{G}_{BR} + G_{BU}$).
   - Typical-user SIC SINR `sinrSIC` (Eq. (8)), two-portion multi-cell interference
     `interferenceTypical` (Eq. (9)), post-SIC decoding SINR `sinrTypical` (Eq. (10)),
     connected-user decoding SINR `sinrConnected` (Eq. (11)), connected-user interference
     `interferenceConnected` (Eq. (12)), and exact threshold equivalences reducing joint NOMA
     coverage events to small-scale fading power thresholds.

## Main declarations

* `Papers.arxiv_2103_02450.annulus`, `Papers.arxiv_2103_02450.nearestBsDist`,
  `Papers.arxiv_2103_02450.nthNearestBsPdf`, `Papers.arxiv_2103_02450.nearestBsPdf`,
  `Papers.arxiv_2103_02450.hpppIntensity`,
  `Papers.arxiv_2103_02450.isPoissonRandomMeasure_nearestBs_cdf`,
  `Papers.arxiv_2103_02450.isPoissonRandomMeasure_nthNearestBs_cdf`.
* `Papers.arxiv_2103_02450.nthNearestBsPdf_one`,
  `Papers.arxiv_2103_02450.nthNearestBsPdf_eq_mul_gammaPDFReal`,
  `Papers.arxiv_2103_02450.hasDerivAt_regularizedGamma_nthNearestBsPdf`,
  `Papers.arxiv_2103_02450.integral_nthNearestBsPdf`,
  `Papers.arxiv_2103_02450.integral_nthNearestBsPdf_Ioi`,
  `Papers.arxiv_2103_02450.integral_nearestBsPdf`,
  `Papers.arxiv_2103_02450.integral_nearestBsPdf_Ioi`.
* `Papers.arxiv_2103_02450.rayleighPdf`, `Papers.arxiv_2103_02450.rayleighCdf`,
  `Papers.arxiv_2103_02450.rayleighPDFReal_eq_rayleighPdf`,
  `Papers.arxiv_2103_02450.rayleighPDFReal_eq_ite`,
  `Papers.arxiv_2103_02450.rayleighMeasure`,
  `Papers.arxiv_2103_02450.isProbabilityMeasure_rayleighMeasure`,
  `Papers.arxiv_2103_02450.ae_pos_rayleighMeasure`,
  `Papers.arxiv_2103_02450.integral_rayleighMeasure_eq_Ioi`,
  `Papers.arxiv_2103_02450.rayleighMeasure_real_Iic`,
  `Papers.arxiv_2103_02450.map_sq_rayleighMeasure`,
  `Papers.arxiv_2103_02450.hasDerivAt_rayleighCdf`,
  `Papers.arxiv_2103_02450.integral_rayleighPdf`,
  `Papers.arxiv_2103_02450.integral_rayleighPdf_Ioi`,
  `Papers.arxiv_2103_02450.rayleighCdf_sqrt_eq_cdf_gammaMeasure_one`.
* `Papers.arxiv_2103_02450.pathLossBR`, `Papers.arxiv_2103_02450.pathLossRU`,
  `Papers.arxiv_2103_02450.pathLossBU`, `Papers.arxiv_2103_02450.pathLossConnected`.
* `Papers.arxiv_2103_02450.risPhaseShiftMatrix`, `Papers.arxiv_2103_02450.channelGainBU`,
  `Papers.arxiv_2103_02450.channelVecRU`, `Papers.arxiv_2103_02450.channelVecBR`,
  `Papers.arxiv_2103_02450.compositeRisChannel`,
  `Papers.arxiv_2103_02450.compositeRisChannel_eq_sum`.
* `Papers.arxiv_2103_02450.sinrSIC`, `Papers.arxiv_2103_02450.interferenceTypical`,
  `Papers.arxiv_2103_02450.sinrTypical`, `Papers.arxiv_2103_02450.sinrConnected`,
  `Papers.arxiv_2103_02450.interferenceConnected`,
  `Papers.arxiv_2103_02450.upsilonThreshold`,
  `Papers.arxiv_2103_02450.sinrSIC_gt_and_sinrTypical_gt_iff`,
  `Papers.arxiv_2103_02450.sinrConnected_gt_iff`.

## Source correspondence

* `double.tex` (Section II, lines 90–184):
  - Eq. (1) (line 115) and Footnote 1 (line 117): `annulus`, `nearestBsDist`, `hpppIntensity`.
  - Eq. (2) (``, line 121): `nthNearestBsPdf`,
    `nthNearestBsPdf_eq_mul_gammaPDFReal`, `hasDerivAt_regularizedGamma_nthNearestBsPdf`,
    `integral_nthNearestBsPdf`, `integral_nthNearestBsPdf_Ioi`,
    `isPoissonRandomMeasure_nthNearestBs_cdf`.
  - Eq. (3) (``, line 125): `nearestBsPdf`, `nthNearestBsPdf_one`,
    `integral_nearestBsPdf`, `integral_nearestBsPdf_Ioi`,
    `isPoissonRandomMeasure_nearestBs_cdf`.
  - Section II-B.1 (line 135): `rayleighPdf`, `rayleighCdf`, `rayleighPDFReal_eq_rayleighPdf`,
    `rayleighPDFReal_eq_ite`, `rayleighMeasure`, `isProbabilityMeasure_rayleighMeasure`,
    `ae_pos_rayleighMeasure`, `integral_rayleighMeasure_eq_Ioi`, `rayleighMeasure_real_Iic`,
    `map_sq_rayleighMeasure`, `hasDerivAt_rayleighCdf`, `integral_rayleighPdf`,
    `integral_rayleighPdf_Ioi`, `rayleighCdf_sqrt_eq_cdf_gammaMeasure_one`.
  - Eqs. (4)–(7) (lines 145–150): `pathLossBR`, `pathLossRU`, `pathLossBU`, `pathLossConnected`.
  - Eqs. (8)–(12) (lines 162–183): `risPhaseShiftMatrix`, `compositeRisChannel`, `sinrSIC`,
    `interferenceTypical`, `sinrTypical`, `sinrConnected`, `interferenceConnected`,
    `upsilonThreshold`, `sinrSIC_gt_and_sinrTypical_gt_iff`, `sinrConnected_gt_iff`.

## Formalization notes

None in Section II.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_02450

/-! ### 1. Spatial Deployment and 2-D HPPP Distance Distributions -/

/-- Planar annulus $\mathbb{O}(a, b) = \{\mathbf{x} \in \mathbb{R}^2 : a \le \|\mathbf{x}\| < b\}$
with inner radius `a` and outer radius `b`. -/
def annulus (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a ≤ ‖x‖ ∧ ‖x‖ < b}

theorem annulus_def (a b : ℝ) :
    annulus a b = {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x‖ ∧ ‖x‖ < b} := by
  rfl

@[simp, grind =]
theorem mem_annulus_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ annulus a b ↔ a ≤ ‖x‖ ∧ ‖x‖ < b := by
  rfl

/-- When the outer radius is at most the inner radius, the annulus $\mathbb{O}(a, b)$ is empty. -/
theorem annulus_eq_empty_of_le {a b : ℝ} (hab : b ≤ a) : annulus a b = ∅ := by
  ext x
  simp only [mem_annulus_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hax
  exact hab.trans hax

/-- Association distance $r_{BR} = \inf_{\mathbf{x}_B \in \Phi_B} \|\mathbf{x}_B - \mathbf{x}_R\|$
between the RIS at `x_R` and the nearest base station in `Φ_B`. -/
def nearestBsDist (Φ_B : Set (EuclideanSpace ℝ (Fin 2))) (x_R : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf ((fun x_B ↦ ‖x_B - x_R‖) '' Φ_B)

theorem nearestBsDist_def (Φ_B : Set (EuclideanSpace ℝ (Fin 2)))
    (x_R : EuclideanSpace ℝ (Fin 2)) :
    nearestBsDist Φ_B x_R = sInf ((fun x_B ↦ ‖x_B - x_R‖) '' Φ_B) := by
  rfl

/-- The nearest-BS distance $r_{BR}$ is always nonnegative. -/
theorem nearestBsDist_nonneg (Φ_B : Set (EuclideanSpace ℝ (Fin 2)))
    (x_R : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ nearestBsDist Φ_B x_R := by
  rw [nearestBsDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x_B, _, rfl⟩
  exact norm_nonneg _

/-- Any candidate base station $\mathbf{x}_B \in \Phi_B$ is at distance at least $r_{BR}$ from
$\mathbf{x}_R$. -/
theorem nearestBsDist_le_of_mem {Φ_B : Set (EuclideanSpace ℝ (Fin 2))}
    {x_B : EuclideanSpace ℝ (Fin 2)} (hx : x_B ∈ Φ_B) (x_R : EuclideanSpace ℝ (Fin 2)) :
    nearestBsDist Φ_B x_R ≤ ‖x_B - x_R‖ := by
  rw [nearestBsDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x_B, hx, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  exact norm_nonneg _

/-- Reverse triangle inequality bounding the discrepancy between the BS-to-RIS distance
$\|\mathbf{x}_B - \mathbf{x}_R\|$ and the BS-to-origin (typical user) distance $\|\mathbf{x}_B\|$
by the RIS-to-origin distance $r_{RU} = \|\mathbf{x}_R\|$. -/
theorem abs_norm_sub_norm_le_risDist (x_B x_R : EuclideanSpace ℝ (Fin 2)) :
    |‖x_B - x_R‖ - ‖x_B‖| ≤ ‖x_R‖ := by
  have h := abs_norm_sub_norm_le (x_B - x_R) x_B
  have hsub : x_B - x_R - x_B = -x_R := by abel
  rwa [hsub, norm_neg] at h

/-- Probability density function $f_{r_{BU}}(x, n) = \frac{2(\pi \lambda_b)^n}{(n-1)!} x^{2n-1}
\exp(-\pi \lambda_b x^2)$ of the distance to the $n$-th nearest base station in a 2-D homogeneous
Poisson point process of density $\lambda_b$. -/
def nthNearestBsPdf (lam_b x : ℝ) (n : ℕ) : ℝ :=
  2 * (Real.pi * lam_b) ^ n / ((n - 1).factorial : ℝ) * x ^ (2 * n - 1) *
    Real.exp (-Real.pi * lam_b * x ^ 2)

theorem nthNearestBsPdf_def (lam_b x : ℝ) (n : ℕ) :
    nthNearestBsPdf lam_b x n =
      2 * (Real.pi * lam_b) ^ n / ((n - 1).factorial : ℝ) * x ^ (2 * n - 1) *
        Real.exp (-Real.pi * lam_b * x ^ 2) := by
  rfl

/-- For $n \ge 1$, the $n$-th nearest base-station distance PDF vanishes at $x = 0$. -/
@[simp, grind =]
theorem nthNearestBsPdf_zero_left (lam_b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    nthNearestBsPdf lam_b 0 n = 0 := by
  have h2n : 2 * n - 1 ≠ 0 := by omega
  simp [nthNearestBsPdf_def, zero_pow h2n]

/-- Probability density function $f_{r_{BU}}(x) = 2\pi \lambda_b x \exp(-\pi \lambda_b x^2)$ of the
distance to the nearest base station ($n = 1$) in a 2-D homogeneous Poisson point process of
density $\lambda_b$. -/
def nearestBsPdf (lam_b x : ℝ) : ℝ :=
  2 * Real.pi * lam_b * x * Real.exp (-Real.pi * lam_b * x ^ 2)

theorem nearestBsPdf_def (lam_b x : ℝ) :
    nearestBsPdf lam_b x = 2 * Real.pi * lam_b * x * Real.exp (-Real.pi * lam_b * x ^ 2) := by
  rfl

@[simp, grind =]
theorem nearestBsPdf_zero (lam_b : ℝ) : nearestBsPdf lam_b 0 = 0 := by
  simp [nearestBsPdf_def]

/-- The nearest base-station distance PDF `nearestBsPdf` is the $n = 1$ specialization of
`nthNearestBsPdf`. -/
@[simp, grind =]
theorem nthNearestBsPdf_one (lam_b x : ℝ) :
    nthNearestBsPdf lam_b x 1 = nearestBsPdf lam_b x := by
  simp only [nthNearestBsPdf_def, nearestBsPdf_def, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one]
  ring

/-- Nonnegativity of `nthNearestBsPdf` on $[0, \infty)$ for $\lambda_b \ge 0$. -/
theorem nthNearestBsPdf_nonneg {lam_b x : ℝ} (hlam : 0 ≤ lam_b) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ nthNearestBsPdf lam_b x n := by
  rw [nthNearestBsPdf_def]
  positivity

/-- Strict positivity of `nthNearestBsPdf` on $(0, \infty)$ for $\lambda_b > 0$. -/
theorem nthNearestBsPdf_pos {lam_b x : ℝ} (hlam : 0 < lam_b) (hx : 0 < x) (n : ℕ) :
    0 < nthNearestBsPdf lam_b x n := by
  rw [nthNearestBsPdf_def]
  positivity

/-- Nonnegativity of `nearestBsPdf` on $[0, \infty)$ for $\lambda_b \ge 0$. -/
theorem nearestBsPdf_nonneg {lam_b x : ℝ} (hlam : 0 ≤ lam_b) (hx : 0 ≤ x) :
    0 ≤ nearestBsPdf lam_b x := by
  rw [← nthNearestBsPdf_one]
  exact nthNearestBsPdf_nonneg hlam hx 1

/-- Strict positivity of `nearestBsPdf` on $(0, \infty)$ for $\lambda_b > 0$. -/
theorem nearestBsPdf_pos {lam_b x : ℝ} (hlam : 0 < lam_b) (hx : 0 < x) :
    0 < nearestBsPdf lam_b x := by
  rw [← nthNearestBsPdf_one]
  exact nthNearestBsPdf_pos hlam hx 1

/-- Under the radial area substitution $u = x^2$, `nthNearestBsPdf lam_b x n` equals the Jacobian
factor $2x$ times the Gamma/Erlang density `gammaPDFReal n (π * lam_b) (x^2)`. -/
theorem nthNearestBsPdf_eq_mul_gammaPDFReal (lam_b x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    nthNearestBsPdf lam_b x n =
      2 * x * ProbabilityTheory.gammaPDFReal n (Real.pi * lam_b) (x ^ 2) := by
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hn (sq_nonneg x), nthNearestBsPdf_def]
  have hpow : x * (x ^ 2) ^ (n - 1) = x ^ (2 * n - 1) := by
    rw [← pow_mul, ← pow_succ', show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have hexp : -(Real.pi * lam_b * x ^ 2) = -Real.pi * lam_b * x ^ 2 := by ring
  rw [hexp, ← hpow]
  ring

/-- The derivative of the 2-D HPPP $n$-th nearest-BS cumulative distribution function
$r \mapsto P(n, \pi \lambda_b r^2) = 1 - \exp(-\pi \lambda_b r^2)\sum_{j < n}
\frac{(\pi \lambda_b r^2)^j}{j!}$ at $x > 0$ is `nthNearestBsPdf lam_b x n`. -/
theorem hasDerivAt_regularizedGamma_nthNearestBsPdf {lam_b x : ℝ} (hlam : 0 < lam_b) (hx : 0 < x)
    {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt (fun r : ℝ ↦ TauCeti.regularizedGamma n (Real.pi * lam_b * r ^ 2))
      (nthNearestBsPdf lam_b x n) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have harg_pos : 0 < Real.pi * lam_b * x ^ 2 := by positivity
  have hinner : HasDerivAt (fun r : ℝ ↦ Real.pi * lam_b * r ^ 2)
      (Real.pi * lam_b * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (Real.pi * lam_b)
  have houter := TauCeti.hasDerivAt_regularizedGamma (s := (n : ℝ))
    (x := Real.pi * lam_b * x ^ 2) hn_pos harg_pos
  refine (houter.comp x hinner).congr_deriv ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrpow : (Real.pi * lam_b * x ^ 2) ^ (((m + 1 : ℕ) : ℝ) - 1) =
      (Real.pi * lam_b) ^ m * x ^ (2 * m) := by
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast, mul_pow, ← pow_mul]
  rw [hrpow, Nat.cast_succ, Real.Gamma_nat_eq_factorial, nthNearestBsPdf_def, Nat.add_sub_cancel]
  have hxp : x ^ (2 * (m + 1) - 1) = x ^ (2 * m) * x := by
    rw [← pow_succ, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  rw [hxp, pow_succ (Real.pi * lam_b) m,
    show -(Real.pi * lam_b * x ^ 2) = -Real.pi * lam_b * x ^ 2 by ring]
  ring

/-- The definite integral of `nthNearestBsPdf lam_b x n` over $[0, r]$ ($r \ge 0$) equals the
regularized incomplete Gamma value $P(n, \pi \lambda_b r^2)$. -/
theorem integral_nthNearestBsPdf {lam_b r : ℝ} (hlam : 0 < lam_b) (hr : 0 ≤ r) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..r, nthNearestBsPdf lam_b x n =
      TauCeti.regularizedGamma n (Real.pi * lam_b * r ^ 2) := by
  have hcont_pdf : Continuous (fun x : ℝ ↦ nthNearestBsPdf lam_b x n) := by
    unfold nthNearestBsPdf
    fun_prop
  have hcont_cdf : ContinuousOn
      (fun x : ℝ ↦ TauCeti.regularizedGamma n (Real.pi * lam_b * x ^ 2)) (Icc 0 r) :=
    ((TauCeti.continuous_regularizedGamma n).comp (by fun_prop)).continuousOn
  have hderiv : ∀ x ∈ Ioo 0 r,
      HasDerivAt (fun t : ℝ ↦ TauCeti.regularizedGamma n (Real.pi * lam_b * t ^ 2))
        (nthNearestBsPdf lam_b x n) x :=
    fun x hx ↦ hasDerivAt_regularizedGamma_nthNearestBsPdf hlam hx.1 hn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont_cdf hderiv
    (hcont_pdf.intervalIntegrable 0 r)
  simpa using hftc

/-- Explicit Poisson-sum cumulative distribution formula for the $n$-th nearest-BS distance PDF:
$\int_0^r f_{r_{BU}}(x, n)\,dx = 1 - \exp(-\pi \lambda_b r^2)\sum_{j=0}^{n-1}
\frac{(\pi \lambda_b r^2)^j}{j!}$. -/
theorem integral_nthNearestBsPdf_eq_one_sub_sum {lam_b r : ℝ} (hlam : 0 < lam_b) (hr : 0 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..r, nthNearestBsPdf lam_b x n =
      1 - Real.exp (-(Real.pi * lam_b * r ^ 2)) *
        ∑ j ∈ Finset.range n, (Real.pi * lam_b * r ^ 2) ^ j / (j.factorial : ℝ) := by
  rw [integral_nthNearestBsPdf hlam hr hn]
  exact TauCeti.regularizedGamma_natCast (by omega) (by positivity)

/-- The $n$-th nearest-BS distance PDF integrates to $1$ over $(0, \infty)$ for every
$\lambda_b > 0$ and $n \ge 1$. -/
theorem integral_nthNearestBsPdf_Ioi {lam_b : ℝ} (hlam : 0 < lam_b) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Ioi (0 : ℝ), nthNearestBsPdf lam_b x n = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcont_cdf : ContinuousWithinAt
      (fun x : ℝ ↦ TauCeti.regularizedGamma n (Real.pi * lam_b * x ^ 2)) (Ici 0) 0 :=
    ((TauCeti.continuous_regularizedGamma n).comp (by fun_prop)).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ TauCeti.regularizedGamma n (Real.pi * lam_b * t ^ 2))
        (nthNearestBsPdf lam_b x n) x :=
    fun x hx ↦ hasDerivAt_regularizedGamma_nthNearestBsPdf hlam hx hn
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ nthNearestBsPdf lam_b x n :=
    fun x hx ↦ nthNearestBsPdf_nonneg hlam.le hx.le n
  have hlim : Tendsto (fun t : ℝ ↦ TauCeti.regularizedGamma n (Real.pi * lam_b * t ^ 2))
      atTop (𝓝 1) := by
    have hsq : Tendsto (fun t : ℝ ↦ Real.pi * lam_b * t ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
    exact (TauCeti.tendsto_regularizedGamma_atTop hn_pos).comp hsq
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont_cdf hderiv hnonneg hlim
  simpa using h

/-- Derivative of the nearest-BS distance CDF $r \mapsto 1 - \exp(-\pi \lambda_b r^2)$ is
`nearestBsPdf lam_b x`. -/
theorem hasDerivAt_nearestBsCdf (lam_b x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-Real.pi * lam_b * r ^ 2))
      (nearestBsPdf lam_b x) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ -Real.pi * lam_b * r ^ 2)
      (-Real.pi * lam_b * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (-Real.pi * lam_b)
  refine (h1.exp.const_sub 1).congr_deriv ?_
  rw [nearestBsPdf_def]
  ring

/-- The definite integral of `nearestBsPdf lam_b` over $[0, r]$ is
$1 - \exp(-\pi \lambda_b r^2)$. -/
theorem integral_nearestBsPdf (lam_b r : ℝ) :
    ∫ x in (0 : ℝ)..r, nearestBsPdf lam_b x = 1 - Real.exp (-Real.pi * lam_b * r ^ 2) := by
  have hcont : Continuous (nearestBsPdf lam_b) := by
    unfold nearestBsPdf
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_nearestBsCdf lam_b x) (hcont.intervalIntegrable 0 r)
  simpa using h

/-- For $\lambda_b > 0$, the nearest-BS distance PDF `nearestBsPdf lam_b` integrates to $1$ over
$(0, \infty)$. -/
theorem integral_nearestBsPdf_Ioi {lam_b : ℝ} (hlam : 0 < lam_b) :
    ∫ x in Ioi (0 : ℝ), nearestBsPdf lam_b x = 1 := by
  simpa only [nthNearestBsPdf_one] using integral_nthNearestBsPdf_Ioi hlam le_rfl

/-- Planar homogeneous Poisson point process intensity measure
$\Lambda = \lambda_b \cdot \mathrm{vol}$ on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
def hpppIntensity (lam_b : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal lam_b • (volume : Measure (EuclideanSpace ℝ (Fin 2)))

theorem hpppIntensity_def (lam_b : ℝ) :
    hpppIntensity lam_b = ENNReal.ofReal lam_b • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- The 2-D HPPP intensity measure of the open disk $B(0, r)$ ($r \ge 0, \lambda_b \ge 0$) is
$\pi \lambda_b r^2$. -/
theorem hpppIntensity_ball {lam_b r : ℝ} (hlam : 0 ≤ lam_b) (hr : 0 ≤ r) :
    hpppIntensity lam_b (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (Real.pi * lam_b * r ^ 2) := by
  rw [hpppIntensity_def, smul_apply, smul_eq_mul, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
    ← ENNReal.ofReal_mul hlam]
  congr 1
  ring

/-- **2-D HPPP derivation of Eq. (3) (``)**: for a planar homogeneous Poisson point
process `N` of intensity `hpppIntensity lam_b` ($\lambda_b > 0$), the probability that the nearest
base station lies within radius $r \ge 0$ of the origin equals
$\int_0^r f_{r_{BU}}(x)\,dx = 1 - \exp(-\pi \lambda_b r^2)$. -/
theorem isPoissonRandomMeasure_nearestBs_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_b r : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (hpppIntensity lam_b))
    (hlam : 0 < lam_b) (hr : 0 ≤ r) :
    1 - P.real {ω | N ω (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = 0} =
      ∫ x in (0 : ℝ)..r, nearestBsPdf lam_b x := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  have hB : MeasurableSet B := measurableSet_ball
  have hind : (fun x ↦ 1 - (ENNReal.expNeg (B.indicator (fun _ ↦ ∞) x) : ℝ≥0∞)) =
      B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  have hvoid : P {ω | N ω B = 0} = (ENNReal.expNeg (hpppIntensity lam_b B) : ℝ≥0∞) := by
    rw [← MeasureTheory.Measure.laplaceFunctional_indicator_top hN.measurable hB,
      hN.laplaceFunctional_eq_expNeg (measurable_const.indicator hB), hind,
      lintegral_indicator_one hB]
  rw [measureReal_def, hvoid, hpppIntensity_ball hlam.le hr, integral_nearestBsPdf lam_b r]
  have hnn : 0 ≤ Real.pi * lam_b * r ^ 2 := by positivity
  rw [ENNReal.ofReal_eq_coe_nnreal hnn, ENNReal.expNeg_coe, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.exp_pos _).le]
  congr 2
  dsimp
  ring

/-- **2-D HPPP derivation of Eq. (2) (``)**: for a planar homogeneous Poisson point
process `N` of intensity `hpppIntensity lam_b` ($\lambda_b > 0$), the probability that the $n$-th
nearest base station lies within radius $r \ge 0$ of the origin (i.e., $N(B(0, r)) \ge n$) equals
$\int_0^r f_{r_{BU}}(x, n)\,dx$. -/
theorem isPoissonRandomMeasure_nthNearestBs_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam_b r : ℝ} {n : ℕ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (hpppIntensity lam_b))
    (hlam : 0 < lam_b) (hr : 0 ≤ r) (hn : 1 ≤ n) :
    P.real {ω | (n : ℝ≥0∞) ≤ N ω (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)} =
      ∫ x in (0 : ℝ)..r, nthNearestBsPdf lam_b x n := by
  let _ := hN.isProbabilityMeasure
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  have hB : MeasurableSet B := measurableSet_ball
  have hμ_nn : 0 ≤ Real.pi * lam_b * r ^ 2 := by positivity
  let μ : ℝ≥0 := ⟨Real.pi * lam_b * r ^ 2, hμ_nn⟩
  have hΛB : hpppIntensity lam_b B = (μ : ℝ≥0∞) := by
    rw [hpppIntensity_ball hlam.le hr, ENNReal.ofReal_eq_coe_nnreal hμ_nn]
    rfl
  have hfin : hpppIntensity lam_b B < ∞ := hΛB ▸ ENNReal.coe_lt_top
  have hfloor_ae := hN.ae_natCast_natFloor_eq hB hfin
  have hlaw := hN.hasLaw_natFloor hB hfin
  have htoNN : (hpppIntensity lam_b B).toNNReal = μ := by rw [hΛB, ENNReal.toNNReal_coe]
  rw [htoNN] at hlaw
  have hset_ae :
      ({ω | (n : ℝ≥0∞) ≤ N ω B} : Set Ω) =ᵐ[P] {ω | n ≤ ⌊(N ω B).toNNReal⌋₊} := by
    filter_upwards [hfloor_ae] with ω hω
    conv_lhs => rw [← hω]
    rw [Nat.cast_le]
  rw [measureReal_congr hset_ae]
  have hpre :
      {ω | n ≤ ⌊(N ω B).toNNReal⌋₊} = (fun ω ↦ ⌊(N ω B).toNNReal⌋₊) ⁻¹' Set.Ici n := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_Ici : MeasurableSet (Set.Ici n)), hlaw.map_eq]
  have hcompl : Set.Ici n = (↑(Finset.range n) : Set ℕ)ᶜ := by
    ext k
    simp
  have hfin_set : MeasurableSet (↑(Finset.range n) : Set ℕ) := Finset.measurableSet _
  rw [hcompl, measure_compl hfin_set (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one,
    integral_nthNearestBsPdf_eq_one_sub_sum hlam hr hn]
  have hsum : (poissonMeasure μ (↑(Finset.range n) : Set ℕ)).toReal =
      Real.exp (-(Real.pi * lam_b * r ^ 2)) *
        ∑ j ∈ Finset.range n, (Real.pi * lam_b * r ^ 2) ^ j / (j.factorial : ℝ) := by
    have hbi : (↑(Finset.range n) : Set ℕ) = ⋃ j ∈ Finset.range n, ({j} : Set ℕ) := by
      ext k
      simp
    rw [hbi, measure_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
      show (μ : ℝ) = Real.pi * lam_b * r ^ 2 from rfl]
    ring
  rw [hsum]

/-! ### 2. Multi-Path Rayleigh Fading and Path Loss Model -/

/-- Rayleigh fading amplitude probability density function $f(x) = 2x \exp(-x^2)$. -/
def rayleighPdf (x : ℝ) : ℝ :=
  2 * x * Real.exp (-x ^ 2)

/-- Rayleigh fading amplitude cumulative distribution function $F(x) = 1 - \exp(-x^2)$. -/
def rayleighCdf (x : ℝ) : ℝ :=
  1 - Real.exp (-x ^ 2)

theorem rayleighPdf_def (x : ℝ) : rayleighPdf x = 2 * x * Real.exp (-x ^ 2) := by
  rfl

theorem rayleighCdf_def (x : ℝ) : rayleighCdf x = 1 - Real.exp (-x ^ 2) := by
  rfl

@[simp, grind =]
theorem rayleighPdf_zero : rayleighPdf 0 = 0 := by simp [rayleighPdf_def]

@[simp, grind =]
theorem rayleighCdf_zero : rayleighCdf 0 = 0 := by simp [rayleighCdf_def]

theorem rayleighPdf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rayleighPdf x := by
  rw [rayleighPdf_def]
  positivity

theorem rayleighPdf_pos {x : ℝ} (hx : 0 < x) : 0 < rayleighPdf x := by
  rw [rayleighPdf_def]
  positivity

theorem rayleighCdf_nonneg (x : ℝ) : 0 ≤ rayleighCdf x := by
  rw [rayleighCdf_def, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))

theorem rayleighCdf_lt_one (x : ℝ) : rayleighCdf x < 1 := by
  rw [rayleighCdf_def, sub_lt_self_iff]
  exact Real.exp_pos _

/-- The Rayleigh amplitude PDF is the special case of `nearestBsPdf` at $\lambda_b = 1 / \pi$. -/
theorem rayleighPdf_eq_nearestBsPdf_inv_pi (x : ℝ) :
    rayleighPdf x = nearestBsPdf (Real.pi⁻¹) x := by
  rw [rayleighPdf_def, nearestBsPdf_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- The derivative of `rayleighCdf` is `rayleighPdf`. -/
theorem hasDerivAt_rayleighCdf (x : ℝ) : HasDerivAt rayleighCdf (rayleighPdf x) x := by
  have h := hasDerivAt_nearestBsCdf (Real.pi⁻¹) x
  have hfun : (fun r : ℝ ↦ 1 - Real.exp (-Real.pi * Real.pi⁻¹ * r ^ 2)) = rayleighCdf := by
    ext r
    rw [rayleighCdf_def, neg_mul, mul_inv_cancel₀ Real.pi_pos.ne', neg_one_mul]
  rw [hfun, ← rayleighPdf_eq_nearestBsPdf_inv_pi] at h
  exact h

/-- The definite integral of `rayleighPdf` over $[0, x]$ equals `rayleighCdf x`. -/
theorem integral_rayleighPdf (x : ℝ) :
    ∫ t in (0 : ℝ)..x, rayleighPdf t = rayleighCdf x := by
  have hcont : Continuous rayleighPdf := by
    unfold rayleighPdf
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_rayleighCdf t) (hcont.intervalIntegrable 0 x)
  simpa using h

/-- The Rayleigh amplitude PDF integrates to $1$ over $(0, \infty)$. -/
theorem integral_rayleighPdf_Ioi :
    ∫ x in Ioi (0 : ℝ), rayleighPdf x = 1 := by
  simp_rw [rayleighPdf_eq_nearestBsPdf_inv_pi]
  exact integral_nearestBsPdf_Ioi (inv_pos.mpr Real.pi_pos)

/-- For $y \ge 0$, evaluating the Rayleigh amplitude CDF at $\sqrt{y}$ recovers the unit-rate
exponential / Gamma(1, 1) CDF $1 - \exp(-y)$ of the squared fading power $|h|^2$. -/
theorem rayleighCdf_sqrt_eq_cdf_gammaMeasure_one {y : ℝ} (hy : 0 ≤ y) :
    rayleighCdf (Real.sqrt y) = ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure 1 1) y := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq one_pos one_pos y, one_mul,
    TauCeti.regularizedGamma_one hy, rayleighCdf_def, Real.sq_sqrt hy]

/-- For $x > 0$, the canonical Rayleigh density `ProbabilityTheory.rayleighPDFReal (1 / √2) x`
agrees with `rayleighPdf x`. -/
theorem rayleighPDFReal_eq_rayleighPdf {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2) x = rayleighPdf x := by
  have hσ : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hσ2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [ProbabilityTheory.rayleighPDFReal_of_pos hσ hx, hσ2, rayleighPdf_def,
    show -x ^ 2 / (2 * (1 / 2)) = -x ^ 2 by ring, show x / (1 / 2 : ℝ) = 2 * x by ring]

/-- For all $x \in \mathbb{R}$, `ProbabilityTheory.rayleighPDFReal (1 / √2) x` equals
`if 0 < x then rayleighPdf x else 0`. -/
theorem rayleighPDFReal_eq_ite (x : ℝ) :
    ProbabilityTheory.rayleighPDFReal (1 / Real.sqrt 2) x =
      if 0 < x then rayleighPdf x else 0 := by
  split_ifs with hx
  · exact rayleighPDFReal_eq_rayleighPdf hx
  · exact ProbabilityTheory.rayleighPDFReal_of_nonpos (not_lt.mp hx)

/-- Canonical probability measure on $\mathbb{R}$ for Rayleigh fading amplitudes with density
$f(x) = 2x \exp(-x^2)$ on $(0, \infty)$ (Section II-B.1, line 135), defined as
`ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2)`. -/
abbrev rayleighMeasure : Measure ℝ :=
  ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2)

theorem rayleighMeasure_def :
    rayleighMeasure = ProbabilityTheory.rayleighMeasure (1 / Real.sqrt 2) :=
  rfl

/-- `rayleighMeasure` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_rayleighMeasure : IsProbabilityMeasure rayleighMeasure :=
  ProbabilityTheory.isProbabilityMeasure_rayleighMeasure (by positivity)

/-- Every Rayleigh amplitude drawn from `rayleighMeasure` is almost surely strictly positive. -/
theorem ae_pos_rayleighMeasure : ∀ᵐ x ∂rayleighMeasure, 0 < x :=
  ProbabilityTheory.ae_pos_rayleighMeasure (by positivity)

/-- Bochner integration against `rayleighMeasure` equals integration against `rayleighPdf` on
$(0, \infty)$. -/
theorem integral_rayleighMeasure_eq_Ioi {f : ℝ → ℝ} :
    ∫ x, f x ∂rayleighMeasure = ∫ x in Ioi (0 : ℝ), rayleighPdf x * f x := by
  rw [rayleighMeasure_def, ProbabilityTheory.integral_rayleighMeasure_eq]
  simp_rw [smul_eq_mul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (fun x hx ↦ by
      rw [ProbabilityTheory.rayleighPDFReal_of_nonpos (not_lt.mp hx), zero_mul])]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [rayleighPDFReal_eq_rayleighPdf hx]

/-- For $x \ge 0$, `rayleighMeasure.real (Iic x) = rayleighCdf x`. -/
theorem rayleighMeasure_real_Iic {x : ℝ} (hx : 0 ≤ x) :
    rayleighMeasure.real (Iic x) = rayleighCdf x := by
  let _ : IsProbabilityMeasure rayleighMeasure := isProbabilityMeasure_rayleighMeasure
  have hσ2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [← ProbabilityTheory.cdf_eq_real, rayleighMeasure_def,
    ProbabilityTheory.cdf_rayleighMeasure_of_nonneg (by positivity) hx,
    hσ2, show -x ^ 2 / (2 * (1 / 2)) = -x ^ 2 by ring, rayleighCdf_def]

/-- Pushing `rayleighMeasure` forward by $x \mapsto x^2$ yields the unit-rate exponential
distribution `ProbabilityTheory.expMeasure 1` (the fading power law $|h|^2 \sim \mathrm{Exp}(1)$).
-/
theorem map_sq_rayleighMeasure :
    rayleighMeasure.map (fun x : ℝ ↦ x ^ 2) = ProbabilityTheory.expMeasure 1 := by
  have hσ2 : (2 * (1 / Real.sqrt 2) ^ 2)⁻¹ = (1 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [rayleighMeasure_def, ProbabilityTheory.rayleighMeasure_map_sq (by positivity), hσ2]

/-- BS-to-RIS path loss $P_{BR}(\mathbf{x}_{B,\mathrm{near}}, \mathbf{x}_R) =
C_{BR} \|\mathbf{x}_{B,\mathrm{near}} - \mathbf{x}_R\|^{-\alpha_t}$ (Eq. (4)). -/
def pathLossBR (C_BR α_t : ℝ) (x_B x_R : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C_BR * ‖x_B - x_R‖ ^ (-α_t)

/-- RIS-to-typical-user path loss $P_{RU}(O, \mathbf{x}_R) = C_{RU} \|\mathbf{x}_R\|^{-\alpha_t}$
(Eq. (5)). -/
def pathLossRU (C_RU α_t : ℝ) (x_R : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C_RU * ‖x_R‖ ^ (-α_t)

/-- BS-to-typical-user direct path loss $P_{BU}(O, \mathbf{x}_{B,\mathrm{near}}) =
C_{BU} \|\mathbf{x}_{B,\mathrm{near}}\|^{-\alpha_t}$ (Eq. (6)). -/
def pathLossBU (C_BU α_t : ℝ) (x_B : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C_BU * ‖x_B‖ ^ (-α_t)

/-- BS-to-connected-user path loss $P_c(\mathbf{x}_{B,\mathrm{near}}, \mathbf{x}_C) =
C_c \|\mathbf{x}_{B,\mathrm{near}} - \mathbf{x}_C\|^{-\alpha_c}$ (Eq. (7)). -/
def pathLossConnected (C_c α_c : ℝ) (x_B x_C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C_c * ‖x_B - x_C‖ ^ (-α_c)

theorem pathLossBR_def (C_BR α_t : ℝ) (x_B x_R : EuclideanSpace ℝ (Fin 2)) :
    pathLossBR C_BR α_t x_B x_R = C_BR * ‖x_B - x_R‖ ^ (-α_t) := by
  rfl

theorem pathLossRU_def (C_RU α_t : ℝ) (x_R : EuclideanSpace ℝ (Fin 2)) :
    pathLossRU C_RU α_t x_R = C_RU * ‖x_R‖ ^ (-α_t) := by
  rfl

theorem pathLossBU_def (C_BU α_t : ℝ) (x_B : EuclideanSpace ℝ (Fin 2)) :
    pathLossBU C_BU α_t x_B = C_BU * ‖x_B‖ ^ (-α_t) := by
  rfl

theorem pathLossConnected_def (C_c α_c : ℝ) (x_B x_C : EuclideanSpace ℝ (Fin 2)) :
    pathLossConnected C_c α_c x_B x_C = C_c * ‖x_B - x_C‖ ^ (-α_c) := by
  rfl

/-- When the connected user is at fixed distance $r_c = \|\mathbf{x}_B - \mathbf{x}_C\|$ from its
associated base station, $P_c(\mathbf{x}_B, \mathbf{x}_C) = C_c r_c^{-\alpha_c}$. -/
theorem pathLossConnected_of_dist_eq (C_c α_c : ℝ) {x_B x_C : EuclideanSpace ℝ (Fin 2)}
    {r_c : ℝ} (hr : ‖x_B - x_C‖ = r_c) :
    pathLossConnected C_c α_c x_B x_C = C_c * r_c ^ (-α_c) := by
  rw [pathLossConnected_def, hr]

/-! ### 3. RIS-Aided NOMA Signal and SINR Model -/

/-- Diagonal RIS reflection phase-shift matrix $\mathbf{\Theta} = \mathrm{diag}[\beta_1 \phi_1,
\dots, \beta_n \phi_n]$ with amplitude coefficients $\beta_i$ and phase shifts
$\phi_i = \exp(j \theta_i)$. -/
def risPhaseShiftMatrix {n : ℕ} (β θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i ↦ (β i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)))

/-- Direct BS-to-typical-user complex channel gain $G_{BU} = h_{BU} \sqrt{P_{BU}}$. -/
def channelGainBU (h_BU : ℂ) (P_BU : ℝ) : ℂ :=
  h_BU * (Real.sqrt P_BU : ℂ)

/-- RIS-to-typical-user $1 \times n$ complex channel vector $\mathbf{G}_{RU} = \mathbf{H}_{RU}
\sqrt{P_{RU}}$. -/
def channelVecRU {n : ℕ} (h_RU : Fin n → ℂ) (P_RU : ℝ) : Fin n → ℂ :=
  fun i ↦ h_RU i * (Real.sqrt P_RU : ℂ)

/-- BS-to-RIS $n \times 1$ complex channel vector $\mathbf{G}_{BR} = \mathbf{H}_{BR}\sqrt{P_{BR}}$
where $\mathbf{H}_{BR} = [h_{BR,1}, \dots, h_{BR,n}]^H$. -/
def channelVecBR {n : ℕ} (h_BR : Fin n → ℂ) (P_BR : ℝ) : Fin n → ℂ :=
  fun i ↦ star (h_BR i) * (Real.sqrt P_BR : ℂ)

/-- Composite complex channel gain $\mathbf{G}_{RU}\mathbf{\Theta}\mathbf{G}_{BR} + G_{BU}$ between
a base station and the typical user via the $n$-element RIS and direct link. -/
def compositeRisChannel {n : ℕ} (h_RU h_BR : Fin n → ℂ) (h_BU : ℂ) (β θ : Fin n → ℝ)
    (P_RU P_BR P_BU : ℝ) : ℂ :=
  dotProduct (channelVecRU h_RU P_RU)
    ((risPhaseShiftMatrix β θ).mulVec (channelVecBR h_BR P_BR)) +
    channelGainBU h_BU P_BU

/-- Expansion of the composite RIS-aided complex channel $\mathbf{G}_{RU}\mathbf{\Theta}
\mathbf{G}_{BR} + G_{BU}$ into a sum over the $n$ RIS elements plus the direct link. -/
@[simp, grind =]
theorem compositeRisChannel_eq_sum {n : ℕ} (h_RU h_BR : Fin n → ℂ) (h_BU : ℂ)
    (β θ : Fin n → ℝ) (P_RU P_BR P_BU : ℝ) :
    compositeRisChannel h_RU h_BR h_BU β θ P_RU P_BR P_BU =
      (∑ i : Fin n,
        (h_RU i * (Real.sqrt P_RU : ℂ)) *
          (((β i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))) *
            (star (h_BR i) * (Real.sqrt P_BR : ℂ)))) +
        h_BU * (Real.sqrt P_BU : ℂ) := by
  simp [compositeRisChannel, channelVecRU, channelVecBR, channelGainBU, risPhaseShiftMatrix,
    dotProduct, Matrix.mulVec_diagonal]

/-- SINR $\gamma_{\mathrm{SIC}}$ of the successive interference cancellation (SIC) stage at the
typical user decoding the connected user's message first (Eq. (8)). -/
def sinrSIC (a_c a_t P_t gSq I_t σ_sq : ℝ) : ℝ :=
  a_c * P_t * gSq / (a_t * P_t * gSq + I_t + σ_sq)

theorem sinrSIC_def (a_c a_t P_t gSq I_t σ_sq : ℝ) :
    sinrSIC a_c a_t P_t gSq I_t σ_sq = a_c * P_t * gSq / (a_t * P_t * gSq + I_t + σ_sq) := by
  rfl

/-- Two-portion inter-cell interference $I_{t,\rho_I}$ at the typical user from interfering base
stations split by the RIS reflection ratio $\rho_I \in [0, 1]$ (Eq. (9)). -/
def interferenceTypical {ι : Type*} (s : Finset ι) (ρ_I P_t : ℝ)
    (gSq hBuSq P_BU : ι → ℝ) : ℝ :=
  ρ_I * (∑ i ∈ s, P_t * gSq i) + (1 - ρ_I) * (∑ i ∈ s, P_t * hBuSq i * P_BU i)

theorem interferenceTypical_def {ι : Type*} (s : Finset ι) (ρ_I P_t : ℝ)
    (gSq hBuSq P_BU : ι → ℝ) :
    interferenceTypical s ρ_I P_t gSq hBuSq P_BU =
      ρ_I * (∑ i ∈ s, P_t * gSq i) + (1 - ρ_I) * (∑ i ∈ s, P_t * hBuSq i * P_BU i) := by
  rfl

/-- Decoding SINR $\gamma_t$ for the typical user's own message after SIC removal of the connected
user's signal (Eq. (10)). -/
def sinrTypical (a_t P_t gSq I_t σ_sq : ℝ) : ℝ :=
  a_t * P_t * gSq / (I_t + σ_sq)

theorem sinrTypical_def (a_t P_t gSq I_t σ_sq : ℝ) :
    sinrTypical a_t P_t gSq I_t σ_sq = a_t * P_t * gSq / (I_t + σ_sq) := by
  rfl

/-- Direct decoding SINR $\gamma_c$ for the connected user treating the typical user's signal as
intra-pair interference (Eq. (11)). -/
def sinrConnected (a_c a_t P_t hcSq P_c I_c σ_sq : ℝ) : ℝ :=
  a_c * P_t * hcSq * P_c / (a_t * P_t * hcSq * P_c + I_c + σ_sq)

theorem sinrConnected_def (a_c a_t P_t hcSq P_c I_c σ_sq : ℝ) :
    sinrConnected a_c a_t P_t hcSq P_c I_c σ_sq =
      a_c * P_t * hcSq * P_c / (a_t * P_t * hcSq * P_c + I_c + σ_sq) := by
  rfl

/-- Inter-cell interference $I_c$ at the connected user from interfering base stations
(Eq. (12)). -/
def interferenceConnected {ι : Type*} (s : Finset ι) (P_t : ℝ) (hcSq P_c : ι → ℝ) : ℝ :=
  ∑ i ∈ s, P_t * hcSq i * P_c i

theorem interferenceConnected_def {ι : Type*} (s : Finset ι) (P_t : ℝ) (hcSq P_c : ι → ℝ) :
    interferenceConnected s P_t hcSq P_c = ∑ i ∈ s, P_t * hcSq i * P_c i := by
  rfl

/-- Combined SIC and post-SIC SINR threshold coefficient
$\Upsilon = \max\left(\frac{\gamma_{\mathrm{SIC}}^{th}}{a_c - \gamma_{\mathrm{SIC}}^{th} a_t},
\frac{\gamma_t^{th}}{a_t}\right)$ from Theorem 2 (line 274). -/
def upsilonThreshold (γ_SIC_th γ_t_th a_c a_t : ℝ) : ℝ :=
  max (γ_SIC_th / (a_c - γ_SIC_th * a_t)) (γ_t_th / a_t)

theorem upsilonThreshold_def (γ_SIC_th γ_t_th a_c a_t : ℝ) :
    upsilonThreshold γ_SIC_th γ_t_th a_c a_t =
      max (γ_SIC_th / (a_c - γ_SIC_th * a_t)) (γ_t_th / a_t) := by
  rfl

/-- Equivalence reducing the SIC threshold event
$\gamma_{\mathrm{SIC}} > \gamma_{\mathrm{SIC}}^{th}$ to a lower bound on the received channel
power $P_t |g_{BU}|^2$ whenever $a_c - \gamma_{\mathrm{SIC}}^{th} a_t > 0$. -/
theorem sinrSIC_gt_iff {a_c a_t P_t gSq I_t σ_sq γ_SIC_th : ℝ}
    (ha : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) (hPt : 0 < P_t) (hg : 0 ≤ gSq)
    (hW : 0 < I_t + σ_sq) :
    γ_SIC_th < sinrSIC a_c a_t P_t gSq I_t σ_sq ↔
      γ_SIC_th / (a_c - γ_SIC_th * a_t) * (I_t + σ_sq) < P_t * gSq := by
  have hden : 0 < a_t * P_t * gSq + I_t + σ_sq := by
    have : 0 ≤ a_t * P_t * gSq := by positivity
    linarith
  rw [sinrSIC_def, lt_div_iff₀ hden, div_mul_eq_mul_div, div_lt_iff₀ ha]
  constructor <;> intro h <;> linarith

/-- When $a_c - \gamma_{\mathrm{SIC}}^{th} a_t \le 0$, the SIC SINR $\gamma_{\mathrm{SIC}}$ cannot
exceed $\gamma_{\mathrm{SIC}}^{th}$. -/
theorem not_sinrSIC_gt_of_sub_nonpos {a_c a_t P_t gSq I_t σ_sq γ_SIC_th : ℝ}
    (ha : a_c - γ_SIC_th * a_t ≤ 0) (hat : 0 < a_t) (hPt : 0 ≤ P_t) (hg : 0 ≤ gSq)
    (hW : 0 < I_t + σ_sq) (hγ : 0 ≤ γ_SIC_th) :
    ¬ (γ_SIC_th < sinrSIC a_c a_t P_t gSq I_t σ_sq) := by
  have hden : 0 < a_t * P_t * gSq + I_t + σ_sq := by
    have : 0 ≤ a_t * P_t * gSq := by positivity
    linarith
  rw [sinrSIC_def, lt_div_iff₀ hden]
  intro hlt
  have h1 : (a_c - γ_SIC_th * a_t) * (P_t * gSq) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha (by positivity)
  have h2 : 0 ≤ γ_SIC_th * (I_t + σ_sq) := by positivity
  linarith

/-- Equivalence reducing the joint NOMA typical-user coverage event
$(\gamma_{\mathrm{SIC}} > \gamma_{\mathrm{SIC}}^{th} \wedge \gamma_t > \gamma_t^{th})$ with
$|g_{BU}|^2 = C_t d_t^{-\alpha_t} |f_{BU}|^2$ to the single small-scale fading power threshold
$|f_{BU}|^2 > \frac{\Upsilon d_t^{\alpha_t} (I_{t,\rho_I} + \sigma^2)}{P_t C_t}$ used in the proof
of Theorem 2 (lines 280–282). -/
theorem sinrSIC_gt_and_sinrTypical_gt_iff {a_c a_t P_t C_t d_t α_t fBuSq I_t σ_sq
    γ_SIC_th γ_t_th : ℝ}
    (ha : 0 < a_c - γ_SIC_th * a_t) (hat : 0 < a_t) (hPt : 0 < P_t) (hCt : 0 < C_t)
    (hdt : 0 < d_t) (hf : 0 ≤ fBuSq) (hW : 0 < I_t + σ_sq) :
    (γ_SIC_th < sinrSIC a_c a_t P_t (C_t * d_t ^ (-α_t) * fBuSq) I_t σ_sq ∧
      γ_t_th < sinrTypical a_t P_t (C_t * d_t ^ (-α_t) * fBuSq) I_t σ_sq) ↔
      upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t + σ_sq) / (P_t * C_t) <
        fBuSq := by
  have hd_neg : 0 < d_t ^ (-α_t) := Real.rpow_pos_of_pos hdt (-α_t)
  have hd_pos : 0 < d_t ^ α_t := Real.rpow_pos_of_pos hdt α_t
  have hg : 0 ≤ C_t * d_t ^ (-α_t) * fBuSq := by positivity
  have hPtCt : 0 < P_t * C_t := mul_pos hPt hCt
  have h1 := sinrSIC_gt_iff (I_t := I_t) (σ_sq := σ_sq) ha hat hPt hg hW
  have h2 : γ_t_th < sinrTypical a_t P_t (C_t * d_t ^ (-α_t) * fBuSq) I_t σ_sq ↔
      (γ_t_th / a_t) * (I_t + σ_sq) < P_t * (C_t * d_t ^ (-α_t) * fBuSq) := by
    rw [sinrTypical_def, lt_div_iff₀ hW, div_mul_eq_mul_div, div_lt_iff₀ hat]
    constructor <;> intro h <;> linarith
  rw [h1, h2, ← max_lt_iff, ← max_mul_of_nonneg _ _ hW.le,
    ← upsilonThreshold_def, div_lt_iff₀ hPtCt]
  have hpow_mul : d_t ^ (-α_t) * d_t ^ α_t = 1 := by
    rw [← Real.rpow_add hdt, neg_add_cancel, Real.rpow_zero]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hd_pos
    calc upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t + σ_sq)
        = upsilonThreshold γ_SIC_th γ_t_th a_c a_t * (I_t + σ_sq) * d_t ^ α_t := by ring
      _ < P_t * (C_t * d_t ^ (-α_t) * fBuSq) * d_t ^ α_t := hmul
      _ = fBuSq * (P_t * C_t) * (d_t ^ (-α_t) * d_t ^ α_t) := by ring
      _ = fBuSq * (P_t * C_t) := by rw [hpow_mul, mul_one]
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hd_neg
    calc upsilonThreshold γ_SIC_th γ_t_th a_c a_t * (I_t + σ_sq)
        = upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t + σ_sq) *
            d_t ^ (-α_t) := by
          calc upsilonThreshold γ_SIC_th γ_t_th a_c a_t * (I_t + σ_sq)
              = upsilonThreshold γ_SIC_th γ_t_th a_c a_t * (I_t + σ_sq) *
                  (d_t ^ (-α_t) * d_t ^ α_t) := by rw [hpow_mul, mul_one]
            _ = upsilonThreshold γ_SIC_th γ_t_th a_c a_t * d_t ^ α_t * (I_t + σ_sq) *
                  d_t ^ (-α_t) := by ring
      _ < fBuSq * (P_t * C_t) * d_t ^ (-α_t) := hmul
      _ = P_t * (C_t * d_t ^ (-α_t) * fBuSq) := by ring

/-- Equivalence reducing the connected-user decoding SINR event $\gamma_c > \gamma_c^{th}$ with
$P_c(\mathbf{x}_{B,\mathrm{near}}, \mathbf{x}_C) = C_c r_c^{-\alpha_c}$ to the small-scale fading
power threshold $|h_c|^2 > \frac{\gamma_c^{th} r_c^{\alpha_c} (I_c + \sigma^2)}{(a_c -
\gamma_c^{th} a_t) P_t C_c}$ used in Theorem 3 (lines 309–314). -/
theorem sinrConnected_gt_iff {a_c a_t P_t C_c r_c α_c hcSq I_c σ_sq γ_c_th : ℝ}
    (ha : 0 < a_c - γ_c_th * a_t) (hat : 0 < a_t) (hPt : 0 < P_t) (hCc : 0 < C_c)
    (hrc : 0 < r_c) (hhc : 0 ≤ hcSq) (hW : 0 < I_c + σ_sq) :
    γ_c_th < sinrConnected a_c a_t P_t hcSq (C_c * r_c ^ (-α_c)) I_c σ_sq ↔
      γ_c_th * r_c ^ α_c * (I_c + σ_sq) / ((a_c - γ_c_th * a_t) * P_t * C_c) < hcSq := by
  have hr_neg : 0 < r_c ^ (-α_c) := Real.rpow_pos_of_pos hrc (-α_c)
  have hr_pos : 0 < r_c ^ α_c := Real.rpow_pos_of_pos hrc α_c
  have hden_c : 0 < (a_c - γ_c_th * a_t) * P_t * C_c := by positivity
  have h1 : sinrConnected a_c a_t P_t hcSq (C_c * r_c ^ (-α_c)) I_c σ_sq =
      sinrSIC a_c a_t P_t (hcSq * (C_c * r_c ^ (-α_c))) I_c σ_sq := by
    simp only [sinrConnected_def, sinrSIC_def]
    ring
  rw [h1, sinrSIC_gt_iff ha hat hPt (by positivity) hW, div_lt_iff₀ hden_c,
    div_mul_eq_mul_div, div_lt_iff₀ ha]
  have hpow_mul : r_c ^ (-α_c) * r_c ^ α_c = 1 := by
    rw [← Real.rpow_add hrc, neg_add_cancel, Real.rpow_zero]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hr_pos
    calc γ_c_th * r_c ^ α_c * (I_c + σ_sq)
        = γ_c_th * (I_c + σ_sq) * r_c ^ α_c := by ring
      _ < P_t * (hcSq * (C_c * r_c ^ (-α_c))) * (a_c - γ_c_th * a_t) * r_c ^ α_c := hmul
      _ = hcSq * ((a_c - γ_c_th * a_t) * P_t * C_c) * (r_c ^ (-α_c) * r_c ^ α_c) := by ring
      _ = hcSq * ((a_c - γ_c_th * a_t) * P_t * C_c) := by rw [hpow_mul, mul_one]
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hr_neg
    calc γ_c_th * (I_c + σ_sq)
        = γ_c_th * (I_c + σ_sq) * (r_c ^ (-α_c) * r_c ^ α_c) := by rw [hpow_mul, mul_one]
      _ = γ_c_th * r_c ^ α_c * (I_c + σ_sq) * r_c ^ (-α_c) := by ring
      _ < hcSq * ((a_c - γ_c_th * a_t) * P_t * C_c) * r_c ^ (-α_c) := hmul
      _ = P_t * (hcSq * (C_c * r_c ^ (-α_c))) * (a_c - γ_c_th * a_t) := by ring

end Papers.arxiv_2103_02450

end
