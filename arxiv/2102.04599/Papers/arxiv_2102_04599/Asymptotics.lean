/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04599.Defs
public import Papers.arxiv_2102_04599.PlanarDesign
public import PaperLib.NumericalAnalysis.SphericalDesign.AreaRegularPartition
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.NumericalAnalysis.SphericalDesign.KuijlaarsSaff
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Minimax Spherical Designs: Asymptotic Analysis (Section 3)

Asymptotic behavior of the minimal worst-case spherical energy $\mathcal{E}_{n,p}$ in both the
fixed-dimension regime ($p$ fixed, $n \to \infty$) and the high-dimensional arbitrary-$p$ regime
($1 \le p < n$), together with the average-energy monotonicity conjecture and its supporting
results.

## Main declarations

- `Papers.«arxiv-2102.04599».gammaRatio`: canonical Gamma-function constant
  $\Gamma(p/2) / (\sqrt{\pi}\,\Gamma((p+1)/2))$, with positivity, special values at $p = 1, 2$,
  and strict bound `< 1` for $p \ge 2$.
- `Papers.«arxiv-2102.04599».firstCoord_uniformSphereMeasure_eq_map_stdGaussian`,
  `Papers.«arxiv-2102.04599».hasPDF_firstCoord_uniformSphereMeasure`,
  `Papers.«arxiv-2102.04599».pdf_firstCoord_uniformSphereMeasure`,
  `Papers.«arxiv-2102.04599».integral_abs_inner_eq_firstCoord`,
  `Papers.«arxiv-2102.04599».integral_abs_inner_uniformSphereMeasure`: Gaussian-ratio law,
  first-coordinate density on $(-1, 1)$ for $p \ge 2$ (and discrete Rademacher counterexample at
  $p = 1$), and expected absolute projection $\mathbb{E}_{v \sim \mathrm{Unif}(S^{p-1})}|\langle
  v, u\rangle| = \gamma_p$ for all $p \ge 1$.
- `Papers.«arxiv-2102.04599».unitSphereEquivQuadrature`,
  `Papers.«arxiv-2102.04599».euclidDiam`,
  `Papers.«arxiv-2102.04599».IsAreaRegularSpherePartition`,
  `Papers.«arxiv-2102.04599».exists_areaRegularPartition_euclidDiam_le`,
  `Papers.«arxiv-2102.04599».exists_areaRegularSpherePartition_euclidDiam_le`: isometric bridge
  to `Quadrature.UnitSphere (p - 1)`, area-regular partitions with $O(n^{-1/(p-1)})$ and
  $O(n^{-1/p})$ Euclidean diameter bounds for $p \ge 2$, and impossibility at $p = 1, n \ge 3$.
- `Papers.«arxiv-2102.04599».gammaRatio_le_minimalEnergy_div`,
  `Papers.«arxiv-2102.04599».minimalEnergy_div_asymptotics`,
  `Papers.«arxiv-2102.04599».tendsto_maxEnergy_div_minimalEnergy_one`,
  `Papers.«arxiv-2102.04599».minimalEnergy_arbitrary_dim_bounds`: fixed-$p$ rate bounds, relative
  convergence $E_{n,p}(u^\star) / \mathcal{E}_{n,p} \to 1$ for arbitrary cellwise picks, and
  arbitrary-dimension bounds $\sqrt{2/\pi}\,n/\sqrt{p+1} < \mathcal{E}_{n,p} < (\sqrt{5}/2)\,n /
  \sqrt{p}$.
- `Papers.«arxiv-2102.04599».averageEnergy`,
  `Papers.«arxiv-2102.04599».AverageEnergyMonotoneConjecture`,
  `Papers.«arxiv-2102.04599».averageEnergy_eq_inv_sqrt_of_le`,
  `Papers.«arxiv-2102.04599».strictAntiOn_averageEnergy_Icc`,
  `Papers.«arxiv-2102.04599».averageEnergy_two_mul_le`,
  `Papers.«arxiv-2102.04599».averageEnergyMonotoneConjecture_two`,
  `Papers.«arxiv-2102.04599».averageEnergy_three_four_lt_three_three`: average energy $R_p(n)$,
  monotonicity conjecture, and supporting exact and submultiplicative bounds.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`,
Section 3, `\label{sec: asymptotic energy}`, lines 965–1128):
- Lemma `\label{lem: distribution, uniform sphere}` (lines 975–999): `gammaRatio`,
  `firstCoord_uniformSphereMeasure_eq_map_stdGaussian`, `hasPDF_firstCoord_uniformSphereMeasure`,
  `pdf_firstCoord_uniformSphereMeasure`, `integral_abs_inner_eq_firstCoord`,
  `integral_abs_inner_uniformSphereMeasure`.
- Lemma `\label{lem: area-regular partition}` (lines 1004–1008): `unitSphereEquivQuadrature`,
  `euclidDiam`, `IsAreaRegularSpherePartition`, `exists_areaRegularPartition_euclidDiam_le`,
  `exists_areaRegularSpherePartition_euclidDiam_le`.
- Theorem `\label{thm: asymptotics, fix p}` (lines 1013–1077): `gammaRatio_le_minimalEnergy_div`,
  `minimalEnergy_div_asymptotics`.
- Corollary `\label{cor: asymptotic minimax design}` (lines 1081–1083):
  `tendsto_minimalEnergy_div_atTop`, `tendsto_maxEnergy_div_minimalEnergy_one`,
  `tendsto_maxEnergy_div_minimalEnergy_one_of_quadrature`.
- Theorem `\label{thm: asymptotics, arbitrary p}` (lines 1087–1115):
  `minimalEnergy_arbitrary_dim_bounds`.
- Conjecture `\label{conj: average energy}` and discussion (lines 1118–1121): `averageEnergy`,
  `AverageEnergyMonotoneConjecture`, `averageEnergy_one`, `averageEnergy_eq_inv_sqrt_of_le`,
  `strictAntiOn_averageEnergy_Icc`, `averageEnergy_two_mul_le`,
  `averageEnergyMonotoneConjecture_two`, `averageEnergy_three_four_lt_three_three`.

## Formalization notes

- Lemma `\label{lem: distribution, uniform sphere}` (line 978): the continuous Lebesgue density
  holds for $p \ge 2$ and fails at $p = 1$, where the coordinate law is the discrete Rademacher
  measure (`not_hasPDF_firstCoord_uniformSphereMeasure_one`); the expectation formula holds for
  all $p \ge 1$.
- Lemma `\label{lem: area-regular partition}` (line 1005): area-regular $n$-cell partitions do
  not exist on $S^0$ ($p = 1$) for $n \ge 3$ (`not_exists_equalMeasure_unitSphere_one`,
  `not_exists_isAreaRegularSpherePartition_one`); the result holds for all $p \ge 2$ (both for
  closed null-overlap partitions and strictly disjoint measurable partitions, see
  `exists_disjoint_areaRegularSpherePartition_euclidDiam_le`).
- Conjecture `\label{conj: average energy}` discussion (line 1121): the remark that the first $p$
  terms of $R_p(n) = \mathcal{E}_{n,p}/n$ equal $1$ holds only at $n = 1$ (and for
  $\mathcal{E}_{n,p}/\sqrt{n}$ when $1 \le n \le p$); in fact $R_p(n) = 1/\sqrt{n}$ for
  $1 \le n \le p$ (`averageEnergy_eq_inv_sqrt_of_le`, `averageEnergy_two_two_ne_one`), matching
  the same paragraph's $R_3(3) = \sqrt{3}/3$.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_04599

open Filter MeasureTheory Metric ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Topology

/-! ### Canonical Gamma Ratio -/

/-- Canonical spherical $L^1$ projection expectation constant
$\Gamma(p/2) / (\sqrt{\pi}\,\Gamma((p+1)/2))$. -/
def gammaRatio (p : ℕ) : ℝ :=
  Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) + 1) / 2))

/-- Definitional unfolding of `gammaRatio`. -/
theorem gammaRatio_def (p : ℕ) :
    gammaRatio p =
      Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) + 1) / 2)) :=
  (rfl)

/-- For `1 ≤ p`, `gammaRatio p` is strictly positive. -/
theorem gammaRatio_pos {p : ℕ} (hp : 1 ≤ p) : 0 < gammaRatio p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hp1_pos : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  rw [gammaRatio_def]
  exact div_pos (Real.Gamma_pos_of_pos hp_pos)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hp1_pos))

/-- Explicit value `gammaRatio 1 = 1`. -/
@[simp]
theorem gammaRatio_one : gammaRatio 1 = 1 := by
  rw [gammaRatio_def, Nat.cast_one]
  norm_num [Real.Gamma_one_half_eq]
  exact Real.sqrt_ne_zero'.mpr Real.pi_pos

/-- Explicit value `gammaRatio 2 = 2 / Real.pi`. -/
@[simp]
theorem gammaRatio_two : gammaRatio 2 = 2 / Real.pi := by
  rw [gammaRatio_def]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have h22 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h22, h32, Real.Gamma_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [Real.pi_pos.ne']
  linarith [hsq]

private lemma gammaRatio_three : gammaRatio 3 = 1 / 2 := by
  rw [gammaRatio_def]
  have h32 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have h2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [h32, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_two]
  have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hsq_pos.ne']

/-- Step-two recurrence `gammaRatio (p + 2) = p / (p + 1) * gammaRatio p` for `1 ≤ p`. -/
theorem gammaRatio_add_two {p : ℕ} (hp : 1 ≤ p) :
    gammaRatio (p + 2) = (p : ℝ) / ((p : ℝ) + 1) * gammaRatio p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) / 2 ≠ 0 := by positivity
  have hp1_ne : ((p : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hg1_ne : Real.Gamma (((p : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsq_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [gammaRatio_def, gammaRatio_def]
  have hnum : (((p + 2 : ℕ) : ℝ) / 2) = (p : ℝ) / 2 + 1 := by push_cast; ring
  have hden : ((((p + 2 : ℕ) : ℝ) + 1) / 2) = ((p : ℝ) + 1) / 2 + 1 := by push_cast; ring
  rw [hnum, hden, Real.Gamma_add_one hp_ne, Real.Gamma_add_one hp1_ne]
  field_simp [hp_ne, hp1_ne, hg1_ne, hsq_ne]

/-- For `2 ≤ p`, `gammaRatio p < 1`. -/
theorem gammaRatio_lt_one {p : ℕ} (hp : 2 ≤ p) : gammaRatio p < 1 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases eq_or_lt_of_le hp with rfl | hp3
    · rw [gammaRatio_two, div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp3) with rfl | hp4
      · rw [gammaRatio_three]; norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
        have hk2 : 2 ≤ k := by omega
        have hlt := ih k (by omega) hk2
        have hpos := gammaRatio_pos (by omega : 1 ≤ k)
        have hratio_lt : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        rw [gammaRatio_add_two (by omega : 1 ≤ k)]
        nlinarith

/-! ### Uniform-Sphere Coordinate Law, Density, and Mean Absolute Projection -/

private lemma measurable_firstCoord (p : ℕ) (hp : 1 ≤ p) :
    Measurable (fun v : UnitSphere p ↦ (v.1 ⟨0, hp⟩ : ℝ)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hp⟩ : Fin p)).continuous.comp
    continuous_subtype_val).measurable

private lemma stdGaussian_singleton_zero {p : ℕ} (hp : 1 ≤ p) :
    stdGaussian (EuclideanSpace ℝ (Fin p)) {0} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, 0, fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x ⟨0, hp⟩) h
      simp at this⟩⟩
  rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0),
    lintegral_singleton, measure_singleton, mul_zero]

/-- Normal-ratio representation of the first coordinate on `UnitSphere p` (`1 ≤ p`) via
`TauCeti.sphereDirection`. -/
theorem firstCoord_uniformSphereMeasure_eq_map_stdGaussian_sphereDirection {p : ℕ} (hp : 1 ≤ p) :
    let e₀ : UnitSphere p := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map (fun v : UnitSphere p ↦ v.1 ⟨0, hp⟩) =
      (stdGaussian (EuclideanSpace ℝ (Fin p))).map
        (fun x ↦ (TauCeti.sphereDirection e₀ x : EuclideanSpace ℝ (Fin p)) ⟨0, hp⟩) := by
  intro e₀
  rw [← stdGaussian_map_sphereDirection e₀,
    Measure.map_map (measurable_firstCoord p hp) (measurable_sphereDirection e₀)]
  rfl

/-- Normal-ratio representation of the first coordinate on `UnitSphere p` (`1 ≤ p`) as
$Z_0 / \|Z\|$ under `stdGaussian`. -/
theorem firstCoord_uniformSphereMeasure_eq_map_stdGaussian {p : ℕ} (hp : 1 ≤ p) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map (fun v : UnitSphere p ↦ v.1 ⟨0, hp⟩) =
      (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun x ↦ x ⟨0, hp⟩ / ‖x‖) := by
  rw [firstCoord_uniformSphereMeasure_eq_map_stdGaussian_sphereDirection hp]
  refine Measure.map_congr ?_
  have hne : ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin p))), x ≠ 0 := by
    rw [ae_iff, show {x : EuclideanSpace ℝ (Fin p) | ¬ x ≠ 0} = {0} by ext x; simp]
    exact stdGaussian_singleton_zero hp
  filter_upwards [hne] with x hx
  let e₀ : UnitSphere p := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩
  change (TauCeti.sphereDirection e₀ x : EuclideanSpace ℝ (Fin p)) ⟨0, hp⟩ = x ⟨0, hp⟩ / ‖x‖
  rw [coe_sphereDirection_of_ne_zero e₀ hx, NormedSpace.normalize, PiLp.smul_apply,
    smul_eq_mul, inv_mul_eq_div]

/-- For `2 ≤ p`, the first coordinate on `UnitSphere p` admits a Lebesgue probability density
under `uniformSphereMeasure`. -/
theorem hasPDF_firstCoord_uniformSphereMeasure {p : ℕ} (hp : 2 ≤ p) :
    HasPDF (fun v : UnitSphere p ↦ v.1 ⟨0, by omega⟩)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) volume := by
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let i₀ : Fin p := ⟨0, by omega⟩
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  let X : UnitSphere p → ℝ := fun v ↦ (v.1 i₀ + 1) / 2
  have hX_meas : Measurable X := by dsimp only [X]; fun_prop
  have hX_map : μ.map X = betaMeasure (((p : ℝ) - 1) / 2) (((p : ℝ) - 1) / 2) := by
    simp [μ, X]
  have hY_map : μ.map (fun v : UnitSphere p ↦ v.1 i₀) =
      volume.withDensity
        (affineDensity (-1) 2 (betaPDF (((p : ℝ) - 1) / 2) (((p : ℝ) - 1) / 2))) := by
    have hcomp : (fun v : UnitSphere p ↦ v.1 i₀) = (fun x : ℝ ↦ -1 + 2 * x) ∘ X := by
      ext v; dsimp [X]; ring
    rw [hcomp, ← Measure.map_map (by fun_prop) hX_meas, hX_map]
    exact map_affine_withDensity_volume _ (by norm_num)
  exact hasPDF_of_map_eq_withDensity (measurable_firstCoord p (by omega)).aemeasurable _
    (measurable_affineDensity (measurable_betaPDF _ _) (-1) 2).aemeasurable hY_map

/-- For `2 ≤ p`, the Lebesgue probability density of the first coordinate on `UnitSphere p` equals
`(1 - s^2)^(p/2 - 3/2) / Beta((p - 1)/2, 1/2)` on `(-1, 1)` almost everywhere. -/
theorem pdf_firstCoord_uniformSphereMeasure {p : ℕ} (hp : 2 ≤ p) :
    pdf (fun v : UnitSphere p ↦ v.1 ⟨0, by omega⟩)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) volume =ᵐ[volume]
      Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (fun s ↦ ENNReal.ofReal
          ((1 - s ^ 2) ^ ((p : ℝ) / 2 - 3 / 2) / beta (((p : ℝ) - 1) / 2) (1 / 2))) := by
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let i₀ : Fin p := ⟨0, by omega⟩
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  let X : UnitSphere p → ℝ := fun v ↦ (v.1 i₀ + 1) / 2
  let a : ℝ := ((p : ℝ) - 1) / 2
  have hX_meas : Measurable X := by dsimp only [X]; fun_prop
  have hX_map : μ.map X = betaMeasure a a := by
    simp [μ, X, a]
  have hY_map : μ.map (fun v : UnitSphere p ↦ v.1 i₀) =
      volume.withDensity (affineDensity (-1) 2 (betaPDF a a)) := by
    have hcomp : (fun v : UnitSphere p ↦ v.1 i₀) = (fun x : ℝ ↦ -1 + 2 * x) ∘ X := by
      ext v; dsimp [X]; ring
    rw [hcomp, ← Measure.map_map (by fun_prop) hX_meas, hX_map]
    exact map_affine_withDensity_volume _ (by norm_num)
  have : HasPDF (fun v : UnitSphere p ↦ v.1 i₀) μ volume :=
    hasPDF_firstCoord_uniformSphereMeasure hp
  have hpdf : pdf (fun v : UnitSphere p ↦ v.1 i₀) μ volume =ᵐ[volume]
      affineDensity (-1) 2 (betaPDF a a) :=
    (pdf.eq_of_map_eq_withDensity (affineDensity (-1) 2 (betaPDF a a))
      (measurable_affineDensity (measurable_betaPDF a a) (-1) 2).aemeasurable).mp hY_map
  refine hpdf.trans (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [affineDensity_apply, show |(2 : ℝ)|⁻¹ = 1 / 2 by norm_num,
    show (s - (-1 : ℝ)) / 2 = (s + 1) / 2 by ring, betaPDF, ← ENNReal.ofReal_mul (by norm_num)]
  by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hs, betaPDFReal_self_add_one_div_two a hs, beta_comm]
    congr 1
    have hexp : a - 1 = (p : ℝ) / 2 - 3 / 2 := by dsimp [a]; ring
    rw [hexp]
    ring
  · have hs01 : ¬ (0 < (s + 1) / 2 ∧ (s + 1) / 2 < 1) := by
      intro h; exact hs ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem hs, betaPDFReal, ite_eq_right hs01, mul_zero,
      ENNReal.ofReal_zero]

/-- At `p = 1`, the first coordinate of `uniformSphereMeasure` is the discrete Rademacher law. -/
theorem map_firstCoord_uniformSphereMeasure_one :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).map (fun v : UnitSphere 1 ↦ v.1 0) =
      rademacherMeasure := by
  let e₀ : UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hinner : (fun v : UnitSphere 1 ↦ v.1 0) =
      fun v : UnitSphere 1 ↦ ⟪e₀.1, v.1⟫_ℝ := by
    ext v; simp [e₀, EuclideanSpace.inner_single_left]
  rw [hinner]
  exact map_inner_uniformSphereMeasure_of_finrank_eq_one hfin e₀

/-- Source Erratum #1 witness: at `p = 1`, the first coordinate on `UnitSphere 1` has no Lebesgue
density (`HasPDF` fails). -/
theorem not_hasPDF_firstCoord_uniformSphereMeasure_one :
    ¬ HasPDF (fun v : UnitSphere 1 ↦ v.1 0)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) volume := by
  intro hpdf
  have habs := hpdf.absolutelyContinuous
  have h1 : (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).map
      (fun v : UnitSphere 1 ↦ v.1 0) {1} = 0 :=
    habs (by simp : (volume : Measure ℝ) {1} = 0)
  rw [map_firstCoord_uniformSphereMeasure_one, rademacherMeasure_singleton] at h1
  norm_num at h1

/-- Rotational invariance of $\mathbb{E}_{v \sim \mathrm{Unif}(S^{p-1})}|\langle v, u\rangle|$
for every `1 ≤ p` and `u : UnitSphere p`. -/
theorem integral_abs_inner_eq_firstCoord {p : ℕ} (hp : 1 ≤ p) (u : UnitSphere p) :
    ∫ v : UnitSphere p, |⟪v.1, u.1⟫_ℝ| ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) =
      ∫ v : UnitSphere p, |v.1 ⟨0, hp⟩| ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) := by
  let e₀ : UnitSphere p := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩
  obtain ⟨U, hUe⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)) e₀ u
  have hUe_val : U e₀.1 = u.1 := by
    simpa [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val hUe
  let g : UnitSphere p → UnitSphere p := Subtype.map U fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := U.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map g =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin p)) :=
    U.map_uniformSphereMeasure
  have haes : AEStronglyMeasurable (fun v : UnitSphere p ↦ |⟪v.1, u.1⟫_ℝ|)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map g) := by
    rw [hmap]
    exact ((continuous_subtype_val.inner continuous_const).abs).aestronglyMeasurable
  have hint := integral_map hg_meas.aemeasurable haes
  rw [hmap] at hint
  rw [hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  change |⟪(g v).1, u.1⟫_ℝ| = |v.1 ⟨0, hp⟩|
  rw [Subtype.map_coe, ← hUe_val, U.inner_map_map]
  simp [e₀, EuclideanSpace.inner_single_right]

/-- Expected absolute projection formula: for all `1 ≤ p` and `u : UnitSphere p`,
$\mathbb{E}_{v \sim \mathrm{Unif}(S^{p-1})}|\langle v, u\rangle| = \gamma_p$. -/
theorem integral_abs_inner_uniformSphereMeasure {p : ℕ} (hp : 1 ≤ p) (u : UnitSphere p) :
    ∫ v : UnitSphere p, |⟪v.1, u.1⟫_ℝ| ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) =
      gammaRatio p := by
  rw [integral_abs_inner_eq_firstCoord hp u]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hmeas0 : Measurable (fun v : UnitSphere 1 ↦ (v.1 0 : ℝ)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        continuous_subtype_val).measurable
    have haes : AEStronglyMeasurable (fun x : ℝ ↦ |x|)
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).map
          (fun v : UnitSphere 1 ↦ (v.1 0 : ℝ))) := by
      rw [map_firstCoord_uniformSphereMeasure_one]
      exact continuous_abs.aestronglyMeasurable
    have hint := integral_map hmeas0.aemeasurable haes
    rw [map_firstCoord_uniformSphereMeasure_one, integral_rademacherMeasure] at hint
    have heq0 : (fun v : UnitSphere 1 ↦ |v.1 ⟨0, hp⟩|) =
        fun v : UnitSphere 1 ↦ |(v.1 0 : ℝ)| := by
      ext v; simp
    rw [heq0, ← hint, gammaRatio_one]
    norm_num
  · let e₀ : UnitSphere p := ⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩
    let a : ℝ := ((p : ℝ) - 1) / 2
    have ha_pos : 0 < a := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      dsimp [a]; linarith
    have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := by
      rw [finrank_euclideanSpace_fin]; omega
    have hsq_map : (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map
        (fun v : UnitSphere p ↦ ⟪e₀.1, v.1⟫_ℝ ^ 2) = betaMeasure (1 / 2) a := by
      have h := map_sq_inner_uniformSphereMeasure hdim e₀.1
      have he₀ : ‖e₀.1‖ = 1 := norm_eq_of_mem_sphere e₀
      simpa [finrank_euclideanSpace_fin, a, he₀] using h
    have hsqrt_aes : AEStronglyMeasurable Real.sqrt
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map
          (fun v : UnitSphere p ↦ ⟪e₀.1, v.1⟫_ℝ ^ 2)) := by
      rw [hsq_map]
      exact Real.continuous_sqrt.aestronglyMeasurable
    have hmeas_sq : AEMeasurable (fun v : UnitSphere p ↦ ⟪e₀.1, v.1⟫_ℝ ^ 2)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) :=
      ((continuous_const.inner continuous_subtype_val).pow 2).measurable.aemeasurable
    have hint_eq : ∫ v : UnitSphere p, |v.1 ⟨0, hp⟩|
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) =
        ∫ y : ℝ, Real.sqrt y ∂(betaMeasure (1 / 2) a) := by
      have hfun : (fun v : UnitSphere p ↦ |v.1 ⟨0, hp⟩|) =
          fun v ↦ Real.sqrt (⟪e₀.1, v.1⟫_ℝ ^ 2) := by
        ext v; simp [e₀, EuclideanSpace.inner_single_left, Real.sqrt_sq_eq_abs]
      rw [hfun, ← hsq_map]
      exact (integral_map hmeas_sq hsqrt_aes).symm
    have hbeta_eq : ∫ y : ℝ, Real.sqrt y ∂(betaMeasure (1 / 2) a) =
        beta (1 / 2 + 1 / 2) (a + 0) / beta (1 / 2) a := by
      have hae : (fun y : ℝ ↦ Real.sqrt y) =ᵐ[betaMeasure (1 / 2) a]
          fun y ↦ y ^ (1 / 2 : ℝ) * (1 - y) ^ (0 : ℝ) := by
        filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) a] with y hy
        rw [Real.sqrt_eq_rpow, Real.rpow_zero, mul_one]
      rw [integral_congr_ae hae]
      exact integral_rpow_mul_one_sub_rpow_betaMeasure (by norm_num) ha_pos (by norm_num)
        (by simpa using ha_pos)
    rw [hint_eq, hbeta_eq, add_zero, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      beta_one_left ha_pos, beta, gammaRatio_def]
    have ha_add : 1 / 2 + a = (p : ℝ) / 2 := by dsimp [a]; ring
    have ha_add1 : a + 1 = ((p : ℝ) + 1) / 2 := by dsimp [a]; ring
    have hGa_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
    have hGp_pos : 0 < Real.Gamma ((p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [ha_add, Real.Gamma_one_half_eq, ← ha_add1, Real.Gamma_add_one ha_pos.ne']
    field_simp [ha_pos.ne', hGa_pos.ne', hGp_pos.ne', hsq_pos.ne']

/-! ### Isometric Bridge, Euclidean Diameter, and Area-Regular Partitions -/

private def finCongrLIE {m n : ℕ} (h : m = n) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i ↦ x (i.cast h.symm))
  invFun y := WithLp.toLp 2 (fun i ↦ y (i.cast h))
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    subst h
    change ‖WithLp.toLp 2 (fun i : Fin m ↦ x (i.cast rfl))‖ = ‖x‖
    congr 1

/-- Isometric equivalence between `UnitSphere p` (`Fin p`) and `Quadrature.UnitSphere (p - 1)`
(`Fin ((p - 1) + 1)`) for `1 ≤ p`. -/
def unitSphereEquivQuadrature {p : ℕ} (hp : 1 ≤ p) :
    UnitSphere p ≃ᵢ Quadrature.UnitSphere (p - 1) :=
  (finCongrLIE (by omega : p = (p - 1) + 1)).unitSphereIsometryEquiv

@[simp, grind =]
theorem unitSphereEquivQuadrature_apply_coe {p : ℕ} (hp : 1 ≤ p) (x : UnitSphere p)
    (i : Fin ((p - 1) + 1)) :
    (unitSphereEquivQuadrature hp x).1 i = x.1 (i.cast (by omega)) := by
  rw [unitSphereEquivQuadrature, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
  rfl

@[simp, grind =]
theorem unitSphereEquivQuadrature_symm_apply_coe {p : ℕ} (hp : 1 ≤ p)
    (y : Quadrature.UnitSphere (p - 1)) (i : Fin p) :
    ((unitSphereEquivQuadrature hp).symm y).1 i = y.1 (i.cast (by omega)) := by
  rw [unitSphereEquivQuadrature, LinearIsometryEquiv.unitSphereIsometryEquiv_symm,
    LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
  rfl

/-- `unitSphereEquivQuadrature` preserves normalized uniform sphere probability measure. -/
theorem map_uniformSphereMeasure_unitSphereEquivQuadrature {p : ℕ} (hp : 1 ≤ p) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map (unitSphereEquivQuadrature hp) =
      Quadrature.sphereProbMeasure (p - 1) := by
  let L := finCongrLIE (by omega : p = (p - 1) + 1)
  have hfun : ⇑(unitSphereEquivQuadrature hp) =
      Subtype.map L (fun x hx ↦ by simpa using hx) := funext fun x ↦ by
    apply Subtype.ext
    rw [unitSphereEquivQuadrature, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
    rfl
  rw [Quadrature.sphereProbMeasure_def, hfun]
  exact L.map_uniformSphereMeasure

/-- The inverse of `unitSphereEquivQuadrature` maps `Quadrature.sphereProbMeasure (p - 1)` to
`uniformSphereMeasure (EuclideanSpace ℝ (Fin p))`. -/
theorem map_sphereProbMeasure_unitSphereEquivQuadrature_symm {p : ℕ} (hp : 1 ≤ p) :
    (Quadrature.sphereProbMeasure (p - 1)).map (unitSphereEquivQuadrature hp).symm =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin p)) := by
  have hcomp : ⇑(unitSphereEquivQuadrature hp).symm ∘ ⇑(unitSphereEquivQuadrature hp) = id :=
    funext fun x ↦ (unitSphereEquivQuadrature hp).symm_apply_apply x
  rw [← map_uniformSphereMeasure_unitSphereEquivQuadrature hp,
    Measure.map_map (unitSphereEquivQuadrature hp).symm.continuous.measurable
      (unitSphereEquivQuadrature hp).continuous.measurable,
    hcomp, Measure.map_id]

/-- Euclidean chordal diameter $\sup_{x, y \in S} \|x - y\|$ of a subset $S \subseteq S^{p-1}$. -/
def euclidDiam {p : ℕ} (S : Set (UnitSphere p)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = ‖x.1 - y.1‖}

/-- Definitional unfolding of `euclidDiam`. -/
theorem euclidDiam_def {p : ℕ} (S : Set (UnitSphere p)) :
    euclidDiam S = sSup {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = ‖x.1 - y.1‖} :=
  (rfl)

private lemma bddAbove_euclidDiam {p : ℕ} (S : Set (UnitSphere p)) :
    BddAbove {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = ‖x.1 - y.1‖} := by
  refine ⟨2, ?_⟩
  rintro r ⟨x, _, y, _, rfl⟩
  calc
    ‖x.1 - y.1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]; norm_num

/-- Nonnegativity of `euclidDiam S`. -/
theorem euclidDiam_nonneg {p : ℕ} (S : Set (UnitSphere p)) : 0 ≤ euclidDiam S := by
  rw [euclidDiam_def]
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact le_csSup_of_le (bddAbove_euclidDiam S) ⟨x, hx, x, hx, rfl⟩ (norm_nonneg _)
  · have hempty : {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = ‖x.1 - y.1‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; exact hne ⟨x, hx⟩
    rw [hempty, Real.sSup_empty]

/-- Any two points `x, y ∈ S` satisfy `‖x.1 - y.1‖ ≤ euclidDiam S`. -/
theorem norm_sub_le_euclidDiam {p : ℕ} {S : Set (UnitSphere p)} {x y : UnitSphere p}
    (hx : x ∈ S) (hy : y ∈ S) :
    ‖x.1 - y.1‖ ≤ euclidDiam S :=
  le_csSup (bddAbove_euclidDiam S) ⟨x, hx, y, hy, rfl⟩

/-- Criterion `euclidDiam S ≤ B` from pairwise chordal bounds on `S`. -/
theorem euclidDiam_le_of_forall_le {p : ℕ} {S : Set (UnitSphere p)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ S, ∀ y ∈ S, ‖x.1 - y.1‖ ≤ B) :
    euclidDiam S ≤ B := by
  rw [euclidDiam_def]
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine csSup_le ⟨‖x₀.1 - x₀.1‖, x₀, hx₀, x₀, hx₀, rfl⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  · have hempty : {r : ℝ | ∃ x ∈ S, ∃ y ∈ S, r = ‖x.1 - y.1‖} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩; exact hne ⟨x, hx⟩
    rw [hempty, Real.sSup_empty]
    exact hB

/-- Area-regular $n$-cell partition of `UnitSphere p`: $n \ge 1$ closed subsets covering
$S^{p-1}$ with pairwise null overlaps and equal normalized measure $1 / n$. -/
def IsAreaRegularSpherePartition (p n : ℕ) (R : Fin n → Set (UnitSphere p)) : Prop :=
  1 ≤ n ∧ (∀ i, IsClosed (R i)) ∧ (⋃ i, R i = Set.univ) ∧
    (∀ ⦃i j : Fin n⦄, i ≠ j →
      uniformSphereMeasure (EuclideanSpace ℝ (Fin p)) (R i ∩ R j) = 0) ∧
    (∀ i, (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real (R i) = (n : ℝ)⁻¹)

/-- Definitional unfolding of `IsAreaRegularSpherePartition`. -/
theorem isAreaRegularSpherePartition_def (p n : ℕ) (R : Fin n → Set (UnitSphere p)) :
    IsAreaRegularSpherePartition p n R =
      (1 ≤ n ∧ (∀ i, IsClosed (R i)) ∧ (⋃ i, R i = Set.univ) ∧
        (∀ ⦃i j : Fin n⦄, i ≠ j →
          uniformSphereMeasure (EuclideanSpace ℝ (Fin p)) (R i ∩ R j) = 0) ∧
        (∀ i, (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real (R i) = (n : ℝ)⁻¹)) :=
  (rfl)

/-- Equivalence characterization of `IsAreaRegularSpherePartition`. -/
@[grind =]
theorem isAreaRegularSpherePartition_iff (p n : ℕ) (R : Fin n → Set (UnitSphere p)) :
    IsAreaRegularSpherePartition p n R ↔
      1 ≤ n ∧ (∀ i, IsClosed (R i)) ∧ (⋃ i, R i = Set.univ) ∧
        (∀ ⦃i j : Fin n⦄, i ≠ j →
          uniformSphereMeasure (EuclideanSpace ℝ (Fin p)) (R i ∩ R j) = 0) ∧
        (∀ i, (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real (R i) = (n : ℝ)⁻¹) :=
  Iff.rfl

/-- Every cell of an area-regular partition of `UnitSphere p` is nonempty. -/
theorem IsAreaRegularSpherePartition.nonempty_cell {p n : ℕ} {R : Fin n → Set (UnitSphere p)}
    (hR : IsAreaRegularSpherePartition p n R) (i : Fin n) : (R i).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hm := hR.2.2.2.2 i
  rw [hempty, measureReal_empty] at hm
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hR.1)
  linarith

/-- Equivalence between `IsAreaRegularSpherePartition p n R` and
`Quadrature.IsAreaRegularPartition (p - 1) n (fun i ↦ unitSphereEquivQuadrature hp '' R i)`. -/
theorem isAreaRegularSpherePartition_iff_quadrature {p n : ℕ} (hp : 1 ≤ p)
    (R : Fin n → Set (UnitSphere p)) :
    IsAreaRegularSpherePartition p n R ↔
      Quadrature.IsAreaRegularPartition (p - 1) n
        (fun i ↦ unitSphereEquivQuadrature hp '' R i) := by
  let e := unitSphereEquivQuadrature hp
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  have hpre : ∀ i, e ⁻¹' (e '' R i) = R i := fun i ↦ e.injective.preimage_image (R i)
  have heq_meas : ∀ S : Set (UnitSphere p), MeasurableSet S →
      Quadrature.sphereProbMeasure (p - 1) (e '' S) = μ S := fun S hS ↦ by
    rw [← map_uniformSphereMeasure_unitSphereEquivQuadrature hp,
      Measure.map_apply e.continuous.measurable
        ((e.isometry.isEmbedding.measurableEmbedding
          (by rw [e.surjective.range_eq]; exact MeasurableSet.univ)).measurableSet_image.mpr hS),
      e.injective.preimage_image]
  constructor
  · intro hR
    rw [Quadrature.isAreaRegularPartition_iff]
    refine ⟨hR.1, ?_, ?_, ?_, ?_⟩
    · intro i; exact e.toHomeomorph.isClosed_image.mpr (hR.2.1 i)
    · rw [← Set.image_iUnion, hR.2.2.1, Set.image_univ, e.surjective.range_eq]
    · intro i j hij
      rw [← Set.image_inter e.injective]
      exact heq_meas _ ((hR.2.1 i).inter (hR.2.1 j)).measurableSet |>.trans (hR.2.2.2.1 hij)
    · intro i
      rw [Measure.real, heq_meas _ (hR.2.1 i).measurableSet]
      exact hR.2.2.2.2 i
  · intro hQ
    refine ⟨hQ.one_le, ?_, ?_, ?_, ?_⟩
    · intro i; exact e.toHomeomorph.isClosed_image.mp (hQ.isClosed_cell i)
    · apply e.injective.image_injective
      rw [Set.image_iUnion, hQ.iUnion_eq_univ, Set.image_univ, e.surjective.range_eq]
    · intro i j hij
      have hcl : MeasurableSet (R i ∩ R j) :=
        ((e.toHomeomorph.isClosed_image.mp (hQ.isClosed_cell i)).inter
          (e.toHomeomorph.isClosed_image.mp (hQ.isClosed_cell j))).measurableSet
      rw [← heq_meas _ hcl, Set.image_inter e.injective]
      exact hQ.inter_measure_zero hij
    · intro i
      have hcl : MeasurableSet (R i) :=
        (e.toHomeomorph.isClosed_image.mp (hQ.isClosed_cell i)).measurableSet
      rw [Measure.real, ← heq_meas _ hcl]
      exact hQ.measureReal_eq i

/-- Sum of cell integrals over an area-regular partition of `UnitSphere p` equals the full
spherical integral. -/
theorem IsAreaRegularSpherePartition.sum_setIntegral_eq {p n : ℕ} {R : Fin n → Set (UnitSphere p)}
    (hR : IsAreaRegularSpherePartition p n R) {f : UnitSphere p → ℝ} (hf : Continuous f) :
    (∑ i : Fin n, ∫ x in R i, f x ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p)))) =
      ∫ x, f x ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin p))) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  have hf_int : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfin : ∀ t : Finset (Fin n),
      (∑ i ∈ t, ∫ x in R i, f x ∂μ) = ∫ x in (⋃ i ∈ t, R i), f x ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      have hae : AEDisjoint μ (R i) (⋃ j ∈ t, R j) := by
        change μ (R i ∩ ⋃ j ∈ t, R j) = 0
        have hsub : (R i ∩ ⋃ j ∈ t, R j) ⊆ ⋃ j ∈ (t : Set (Fin n)), (R i ∩ R j) := by
          intro x hx
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe] at hx ⊢
          rcases hx with ⟨hxi, j, hj, hxj⟩
          exact ⟨j, hj, hxi, hxj⟩
        exact measure_mono_null hsub ((measure_biUnion_null_iff t.countable_toSet).mpr
          fun j hj ↦ hR.2.2.2.1 fun hij ↦ hi (hij ▸ hj))
      have hmeas_t : MeasurableSet (⋃ j ∈ t, R j) :=
        MeasurableSet.biUnion t.countable_toSet fun j _ ↦ (hR.2.1 j).measurableSet
      have hunion_ins : (⋃ j ∈ insert i t, R j) = R i ∪ ⋃ j ∈ t, R j := by ext x; simp
      rw [Finset.sum_insert hi, ih, hunion_ins,
        setIntegral_union₀ hae hmeas_t.nullMeasurableSet hf_int.integrableOn hf_int.integrableOn]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin n)), R i) = Set.univ := by
    simpa using hR.2.2.1
  rw [hfin Finset.univ, huniv, setIntegral_univ]

/-- **Lemma `lem: area-regular partition` (`O(n^{-1/(p-1)})` Euclidean bound on
`Quadrature.UnitSphere (p - 1)`)**: for `2 ≤ p`, there exists `C_p > 0` such that every
`n ≥ 1` admits an area-regular partition with cellwise Euclidean diameter at most
`C_p * n ^ (-(1 : ℝ) / (p - 1))`. -/
theorem exists_areaRegularPartition_euclidDiam_le {p : ℕ} (hp : 2 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1, ∃ R : Fin n → Set (Quadrature.UnitSphere (p - 1)),
      Quadrature.IsAreaRegularPartition (p - 1) n R ∧
        (∀ i, ∀ x ∈ R i, ∀ y ∈ R i,
          ‖x.1 - y.1‖ ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
  obtain ⟨C_p, hC_pos, hpart⟩ :=
    Quadrature.exists_areaRegularPartition_norm_le (d := p - 1) (by omega)
  refine ⟨C_p, hC_pos, fun n hn ↦ ?_⟩
  obtain ⟨R, hR, hnorm⟩ := hpart n hn
  refine ⟨R, hR, fun i x hx y hy ↦ ?_⟩
  exact (norm_sub_le_sphericalDist x y).trans
    ((Quadrature.sphericalDist_le_partitionNorm R hx hy).trans hnorm)

private lemma rpow_neg_one_div_sub_one_le {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le hp1_pos hp1_le

/-- Deduces the paper's `O(n^{-1/p})` Euclidean diameter bound on `Quadrature.UnitSphere (p - 1)`
from `exists_areaRegularPartition_euclidDiam_le` (`2 ≤ p`). -/
theorem exists_areaRegularPartition_euclidDiam_le_neg_inv_dim {p : ℕ} (hp : 2 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1, ∃ R : Fin n → Set (Quadrature.UnitSphere (p - 1)),
      Quadrature.IsAreaRegularPartition (p - 1) n R ∧
        (∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ‖x.1 - y.1‖ ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularPartition_euclidDiam_le hp
  refine ⟨C_p, hC_pos, fun n hn ↦ ?_⟩
  obtain ⟨R, hR, hbound⟩ := hpart n hn
  exact ⟨R, hR, fun i x hx y hy ↦
    (hbound i x hx y hy).trans
      (mul_le_mul_of_nonneg_left (rpow_neg_one_div_sub_one_le hp hn) hC_pos.le)⟩

/-- Area-regular partition on `UnitSphere p` (`2 ≤ p`) with sharper `O(n^{-1/(p-1)})` Euclidean
diameter bound. -/
theorem exists_areaRegularSpherePartition_euclidDiam_le_sharp {p : ℕ} (hp : 2 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1, ∃ R : Fin n → Set (UnitSphere p),
      IsAreaRegularSpherePartition p n R ∧
        (∀ i, euclidDiam (R i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularPartition_euclidDiam_le hp
  refine ⟨C_p, hC_pos, fun n hn ↦ ?_⟩
  obtain ⟨R_Q, hR_Q, hdiam_Q⟩ := hpart n hn
  let e := unitSphereEquivQuadrature (by omega : 1 ≤ p)
  let R : Fin n → Set (UnitSphere p) := fun i ↦ e.symm '' R_Q i
  have himg : (fun i ↦ e '' R i) = R_Q := by
    ext i y
    simp only [Set.mem_image, R]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ by rw [← hxy, e.apply_symm_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hR : IsAreaRegularSpherePartition p n R :=
    (isAreaRegularSpherePartition_iff_quadrature (by omega : 1 ≤ p) R).mpr (himg ▸ hR_Q)
  refine ⟨R, hR, fun i ↦ ?_⟩
  refine euclidDiam_le_of_forall_le (by positivity) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hnorm : ‖(e.symm x).1 - (e.symm y).1‖ = ‖x.1 - y.1‖ := by
    change dist (e.symm x) (e.symm y) = dist x y
    exact e.symm.dist_eq x y
  rw [hnorm]
  exact hdiam_Q i x hx y hy

/-- **Lemma `lem: area-regular partition`** on `UnitSphere p` (`2 ≤ p`): there exists `C_p > 0`
such that every `n ≥ 1` admits an area-regular partition `R` with
`euclidDiam (R i) ≤ C_p * n ^ (-(1 : ℝ) / p)`. -/
theorem exists_areaRegularSpherePartition_euclidDiam_le {p : ℕ} (hp : 2 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1, ∃ R : Fin n → Set (UnitSphere p),
      IsAreaRegularSpherePartition p n R ∧
        (∀ i, euclidDiam (R i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularSpherePartition_euclidDiam_le_sharp hp
  refine ⟨C_p, hC_pos, fun n hn ↦ ?_⟩
  obtain ⟨R, hR, hbound⟩ := hpart n hn
  exact ⟨R, hR, fun i ↦
    (hbound i).trans (mul_le_mul_of_nonneg_left (rpow_neg_one_div_sub_one_le hp hn) hC_pos.le)⟩

/-- Strictly disjoint measurable variant of Lemma `lem: area-regular partition` on `UnitSphere p`
(`2 ≤ p`): trimming null overlaps yields pairwise disjoint measurable cells covering `Set.univ`
with equal normalized measure `n⁻¹` and `euclidDiam (R i) ≤ C_p * n ^ (-1 / p)`. -/
theorem exists_disjoint_areaRegularSpherePartition_euclidDiam_le {p : ℕ} (hp : 2 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1, ∃ R : Fin n → Set (UnitSphere p),
      (∀ i, MeasurableSet (R i)) ∧ (Pairwise fun i j ↦ Disjoint (R i) (R j)) ∧
        (⋃ i, R i = Set.univ) ∧
        (∀ i, (uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).real (R i) = (n : ℝ)⁻¹) ∧
        (∀ i, euclidDiam (R i) ≤ C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularSpherePartition_euclidDiam_le hp
  refine ⟨C_p, hC_pos, fun n hn ↦ ?_⟩
  obtain ⟨R, hR, hdiam⟩ := hpart n hn
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  let R' : Fin n → Set (UnitSphere p) := fun i ↦ R i \ ⋃ j < i, R j
  refine ⟨R', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hR.2.1 i).measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ (hR.2.1 j).measurableSet)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 (Set.mem_iUnion₂_of_mem hlt hxi.1)
    · exact hij rfl
    · exact hxi.2 (Set.mem_iUnion₂_of_mem hgt hxj.1)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    have hcov : ∃ i : Fin n, x ∈ R i := Set.mem_iUnion.mp (hR.2.2.1 ▸ Set.mem_univ x)
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x ∈ R i
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hcov
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    refine ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hj hxj
    exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  · intro i
    have hdiff : R' i = R i \ (R i ∩ ⋃ j < i, R j) := by
      ext x; simp [R']
    have hnull : μ (R i ∩ ⋃ j < i, R j) = 0 := by
      have hsub : (R i ∩ ⋃ j < i, R j) ⊆ ⋃ j ∈ {j : Fin n | j < i}, (R i ∩ R j) := by
        intro x ⟨hxi, hxu⟩
        simp only [Set.mem_iUnion] at hxu ⊢
        obtain ⟨j, hj, hxj⟩ := hxu
        exact ⟨j, hj, hxi, hxj⟩
      exact measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).mpr
        fun j hj ↦ hR.2.2.2.1 (ne_of_gt hj))
    rw [Measure.real, hdiff, measure_sdiff_null hnull, ← Measure.real, hR.2.2.2.2 i]
  · intro i
    refine euclidDiam_le_of_forall_le (by positivity) fun x hx y hy ↦ ?_
    exact (norm_sub_le_euclidDiam hx.1 hy.1).trans (hdiam i)

/-- Source Erratum #2 witness (assumption-minimal): on `UnitSphere 1` ($S^0$), no $n$-tuple of
subsets (even without closedness, measurability, covering, or disjointness assumptions) can each
have normalized uniform measure `n⁻¹` when `3 ≤ n`. -/
theorem not_exists_equalMeasure_unitSphere_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ R : Fin n → Set (UnitSphere 1),
      ∀ i, (uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))).real (R i) = (n : ℝ)⁻¹ := by
  rintro ⟨R, hR⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  let e₀ : UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hunif : uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) :=
    uniformSphereMeasure_eq_of_finrank_eq_one hfin e₀
  have hm := hR ⟨0, by omega⟩
  rw [Measure.real, hunif] at hm
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply] at hm
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h12 : ((2⁻¹ + 2⁻¹ : ℝ≥0∞)).toReal = 1 := by
    rw [ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]
  by_cases h1 : e₀ ∈ R ⟨0, by omega⟩ <;> by_cases h2 : -e₀ ∈ R ⟨0, by omega⟩
  · simp [h1, h2, h12] at hm; linarith
  · simp [h1, h2] at hm; linarith
  · simp [h1, h2] at hm; linarith
  · simp [h1, h2] at hm; linarith

/-- Source Erratum #2 witness: on `UnitSphere 1` ($S^0$), no area-regular $n$-cell partition exists
for `3 ≤ n`. -/
theorem not_exists_isAreaRegularSpherePartition_one {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ R : Fin n → Set (UnitSphere 1), IsAreaRegularSpherePartition 1 n R :=
  fun ⟨R, hR⟩ ↦ not_exists_equalMeasure_unitSphere_one hn ⟨R, hR.2.2.2.2⟩

/-- Source Erratum #2 witness on `Quadrature.UnitSphere 0`: no
`Quadrature.IsAreaRegularPartition 0 n` exists for `3 ≤ n`. -/
theorem not_exists_quadrature_isAreaRegularPartition_zero {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ R : Fin n → Set (Quadrature.UnitSphere 0), Quadrature.IsAreaRegularPartition 0 n R := by
  rintro ⟨R, hR⟩
  let e := unitSphereEquivQuadrature (p := 1) le_rfl
  let R' : Fin n → Set (UnitSphere 1) := fun i ↦ e.symm '' R i
  have himg : (fun i ↦ e '' R' i) = R := by
    ext i y
    simp only [Set.mem_image, R']
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ by rw [← hxy, e.apply_symm_apply]; exact hx,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  exact not_exists_isAreaRegularSpherePartition_one hn
    ⟨R', (isAreaRegularSpherePartition_iff_quadrature le_rfl R').mpr (himg ▸ hR)⟩

/-! ### Fixed-Dimension Asymptotics (`thm: asymptotics, fix p`) -/

/-- Universal lower bound: for all `1 ≤ p` and `n : ℕ`, `n * gammaRatio p ≤ minimalEnergy n p`. -/
theorem gammaRatio_mul_le_minimalEnergy {p n : ℕ} (hp : 1 ≤ p) :
    (n : ℝ) * gammaRatio p ≤ minimalEnergy n p := by
  rw [le_minimalEnergy_iff hp]
  intro u
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, 0, fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x ⟨0, hp⟩) h
      simp at this⟩⟩
  have hterm_int : ∀ i : Fin n,
      Integrable (fun v : UnitSphere p ↦ |⟪(u i).1, v.1⟫_ℝ|) μ := fun i ↦
    ((continuous_const.inner continuous_subtype_val).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_dir : Integrable (directionalEnergy u) μ :=
    (continuous_directionalEnergy u).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : ∫ v : UnitSphere p, directionalEnergy u v ∂μ = (n : ℝ) * gammaRatio p := by
    simp_rw [directionalEnergy_def]
    rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
    have hconst : ∀ i : Fin n, ∫ v : UnitSphere p, |⟪(u i).1, v.1⟫_ℝ| ∂μ = gammaRatio p :=
      fun i ↦ by
        simp only [real_inner_comm]
        exact integral_abs_inner_uniformSphereMeasure hp (u i)
    simp [hconst]
  calc
    (n : ℝ) * gammaRatio p = ∫ v : UnitSphere p, directionalEnergy u v ∂μ := hsum_int.symm
    _ ≤ ∫ _ : UnitSphere p, maxEnergy u ∂μ :=
        integral_mono hint_dir (integrable_const _) (directionalEnergy_le_maxEnergy u)
    _ = maxEnergy u := by simp

/-- Universal lower bound in average-energy form: for `1 ≤ p` and `1 ≤ n`,
`gammaRatio p ≤ minimalEnergy n p / n`. -/
theorem gammaRatio_le_minimalEnergy_div {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    gammaRatio p ≤ minimalEnergy n p / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (le_div_iff₀ hn_pos).mpr (by linarith [gammaRatio_mul_le_minimalEnergy (n := n) hp])

/-- Upper energy bound for any cellwise point choice inside an area-regular partition. -/
theorem maxEnergy_div_le_of_isAreaRegularSpherePartition {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {R : Fin n → Set (UnitSphere p)} (hR : IsAreaRegularSpherePartition p n R)
    {u : Fin n → UnitSphere p} (hu : ∀ i, u i ∈ R i) {δ : ℝ}
    (hdiam : ∀ i, euclidDiam (R i) ≤ δ) :
    maxEnergy u / n ≤ gammaRatio p + δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin p))
  rw [div_le_iff₀ hn_pos, maxEnergy_le_iff hp]
  intro v₀
  have hv₀_norm : ‖v₀.1‖ = 1 := norm_eq_of_mem_sphere v₀
  have hf_cont : Continuous (fun w : UnitSphere p ↦ |⟪w.1, v₀.1⟫_ℝ|) :=
    (continuous_subtype_val.inner continuous_const).abs
  have hf_int : Integrable (fun w : UnitSphere p ↦ |⟪w.1, v₀.1⟫_ℝ|) μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcell_le : ∀ i : Fin n,
      (n : ℝ)⁻¹ * |⟪(u i).1, v₀.1⟫_ℝ| ≤
        (∫ w in R i, |⟪w.1, v₀.1⟫_ℝ| ∂μ) + (n : ℝ)⁻¹ * δ := fun i ↦ by
    have hmono : ∫ _ in R i, |⟪(u i).1, v₀.1⟫_ℝ| ∂μ ≤
        ∫ w in R i, (|⟪w.1, v₀.1⟫_ℝ| + δ) ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ (R i)))
        (hf_int.integrableOn.add (integrableOn_const (hs := measure_ne_top μ (R i))))
        (hR.2.1 i).measurableSet fun w hw ↦ ?_
      have hdiff : |⟪(u i).1, v₀.1⟫_ℝ| - |⟪w.1, v₀.1⟫_ℝ| ≤ δ := by
        calc
          |⟪(u i).1, v₀.1⟫_ℝ| - |⟪w.1, v₀.1⟫_ℝ|
            ≤ |⟪(u i).1 - w.1, v₀.1⟫_ℝ| := by
              rw [inner_sub_left]; exact abs_sub_abs_le_abs_sub _ _
          _ ≤ ‖(u i).1 - w.1‖ * ‖v₀.1‖ := abs_real_inner_le_norm _ _
          _ = ‖w.1 - (u i).1‖ := by rw [hv₀_norm, mul_one, norm_sub_rev]
          _ ≤ δ := (norm_sub_le_euclidDiam hw (hu i)).trans (hdiam i)
      linarith
    have hconst : ∫ _ in R i, |⟪(u i).1, v₀.1⟫_ℝ| ∂μ = (n : ℝ)⁻¹ * |⟪(u i).1, v₀.1⟫_ℝ| := by
      rw [setIntegral_const, smul_eq_mul, hR.2.2.2.2 i]
    have hrhs : ∫ w in R i, (|⟪w.1, v₀.1⟫_ℝ| + δ) ∂μ =
        (∫ w in R i, |⟪w.1, v₀.1⟫_ℝ| ∂μ) + (n : ℝ)⁻¹ * δ := by
      rw [integral_add hf_int.integrableOn (integrableOn_const (hs := measure_ne_top μ (R i))),
        setIntegral_const, smul_eq_mul, hR.2.2.2.2 i]
    linarith
  have hcell_mul : ∀ i : Fin n,
      |⟪(u i).1, v₀.1⟫_ℝ| ≤ (n : ℝ) * (∫ w in R i, |⟪w.1, v₀.1⟫_ℝ| ∂μ) + δ := fun i ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hcell_le i) hn_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, ← mul_assoc,
      mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    exact hmul
  calc
    directionalEnergy u v₀ = ∑ i : Fin n, |⟪(u i).1, v₀.1⟫_ℝ| := directionalEnergy_def u v₀
    _ ≤ ∑ i : Fin n, ((n : ℝ) * (∫ w in R i, |⟪w.1, v₀.1⟫_ℝ| ∂μ) + δ) :=
        Finset.sum_le_sum fun i _ ↦ hcell_mul i
    _ = (n : ℝ) * (∑ i : Fin n, ∫ w in R i, |⟪w.1, v₀.1⟫_ℝ| ∂μ) + (n : ℝ) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ = (n : ℝ) * (∫ w : UnitSphere p, |⟪w.1, v₀.1⟫_ℝ| ∂μ) + (n : ℝ) * δ := by
        rw [hR.sum_setIntegral_eq hf_cont]
    _ = (n : ℝ) * gammaRatio p + (n : ℝ) * δ := by
        rw [integral_abs_inner_uniformSphereMeasure hp v₀]
    _ = (gammaRatio p + δ) * n := by ring

/-- **Theorem `thm: asymptotics, fix p` (`O(n^{-1/(p-1)})` sharper bound for `2 ≤ p`)**. -/
theorem minimalEnergy_div_asymptotics_sharp {p : ℕ} (hp : 2 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1,
      gammaRatio p ≤ minimalEnergy n p / n ∧
        minimalEnergy n p / n ≤ gammaRatio p + C_p * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  obtain ⟨C_p, hC_pos, hpart⟩ := exists_areaRegularSpherePartition_euclidDiam_le_sharp hp
  refine ⟨C_p, hC_pos, fun n hn ↦ ⟨gammaRatio_le_minimalEnergy_div (by omega) hn, ?_⟩⟩
  obtain ⟨R, hR, hdiam⟩ := hpart n hn
  choose u hu using fun i : Fin n ↦ hR.nonempty_cell i
  have hle : minimalEnergy n p / n ≤ maxEnergy u / n :=
    div_le_div_of_nonneg_right (minimalEnergy_le_maxEnergy u) (Nat.cast_nonneg n)
  exact hle.trans (maxEnergy_div_le_of_isAreaRegularSpherePartition (by omega) hn hR hu hdiam)

/-- **Theorem `thm: asymptotics, fix p`**: for every fixed `1 ≤ p`, there exists `C_p > 0` such
that for all `n ≥ 1`,
`gammaRatio p ≤ minimalEnergy n p / n ≤ gammaRatio p + C_p * n ^ (-1 / p)`. -/
theorem minimalEnergy_div_asymptotics {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_p > 0, ∀ n ≥ 1,
      gammaRatio p ≤ minimalEnergy n p / n ∧
        minimalEnergy n p / n ≤ gammaRatio p + C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · refine ⟨1, one_pos, fun n hn ↦ ⟨gammaRatio_le_minimalEnergy_div le_rfl hn, ?_⟩⟩
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [minimalEnergy_one_right, div_self hn_ne, gammaRatio_one]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 : ℝ) / ((1 : ℕ) : ℝ))]
  · obtain ⟨C_p, hC_pos, hbound⟩ := minimalEnergy_div_asymptotics_sharp hp2
    refine ⟨C_p, hC_pos, fun n hn ↦ ⟨(hbound n hn).1, ?_⟩⟩
    exact (hbound n hn).2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (rpow_neg_one_div_sub_one_le hp2 hn) hC_pos.le) _)

/-! ### Asymptotic Minimax Design (`cor: asymptotic minimax design`) -/

/-- For every fixed `1 ≤ p`, `minimalEnergy n p / n → gammaRatio p` as `n → ∞`. -/
theorem tendsto_minimalEnergy_div_atTop {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ minimalEnergy n p / n) atTop (𝓝 (gammaRatio p)) := by
  obtain ⟨C_p, _, hbound⟩ := minimalEnergy_div_asymptotics hp
  have hrpow : Tendsto (fun n : ℕ ↦ gammaRatio p + C_p * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)))
      atTop (𝓝 (gammaRatio p)) := by
    have hp_pos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := by positivity
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp [neg_div]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbound n hn).1⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbound n hn).2⟩)

/-- **Corollary `cor: asymptotic minimax design`** (`2 ≤ p`, on `UnitSphere p`): for any
sequence of area-regular partitions `R n` with cellwise diameters `≤ C * n ^ (-1 / p)` and any
deterministic selection `u n i ∈ R n i`, both `maxEnergy (u n) / n` and `minimalEnergy n p / n`
converge to `gammaRatio p`, so `maxEnergy (u n) / minimalEnergy n p → 1`. -/
theorem tendsto_maxEnergy_div_minimalEnergy_one {p : ℕ} (hp : 2 ≤ p) {C : ℝ}
    {R : (n : ℕ) → Fin n → Set (UnitSphere p)}
    (hR : ∀ n, 1 ≤ n → IsAreaRegularSpherePartition p n (R n))
    (hdiam : ∀ n, 1 ≤ n → ∀ i : Fin n, euclidDiam (R n i) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)))
    {u : (n : ℕ) → Fin n → UnitSphere p} (hu : ∀ n, 1 ≤ n → ∀ i : Fin n, u n i ∈ R n i) :
    Tendsto (fun n ↦ maxEnergy (u n) / n) atTop (𝓝 (gammaRatio p)) ∧
      Tendsto (fun n ↦ minimalEnergy n p / n) atTop (𝓝 (gammaRatio p)) ∧
      Tendsto (fun n ↦ maxEnergy (u n) / minimalEnergy n p) atTop (𝓝 1) := by
  have hp1 : 1 ≤ p := by omega
  have hmin : Tendsto (fun n : ℕ ↦ minimalEnergy n p / n) atTop (𝓝 (gammaRatio p)) :=
    tendsto_minimalEnergy_div_atTop hp1
  have hrpow : Tendsto (fun n : ℕ ↦ gammaRatio p + C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)))
      atTop (𝓝 (gammaRatio p)) := by
    have hp_pos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) := by positivity
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ))) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp [neg_div]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hmax : Tendsto (fun n ↦ maxEnergy (u n) / n) atTop (𝓝 (gammaRatio p)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hrpow
      (eventually_atTop.mpr ⟨1, fun n hn ↦
        div_le_div_of_nonneg_right (minimalEnergy_le_maxEnergy (u n)) (Nat.cast_nonneg n)⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦
        maxEnergy_div_le_of_isAreaRegularSpherePartition hp1 hn (hR n hn) (hu n hn)
          (hdiam n hn)⟩)
  have hratio : Tendsto (fun n ↦ maxEnergy (u n) / minimalEnergy n p) atTop (𝓝 1) := by
    have hdiv := hmax.div hmin (gammaRatio_pos hp1).ne'
    rw [div_self (gammaRatio_pos hp1).ne'] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only [Pi.div_apply]
    field_simp [hn_ne]
  exact ⟨hmax, hmin, hratio⟩

/-- **Corollary `cor: asymptotic minimax design`** (`2 ≤ p`, via
`Quadrature.IsAreaRegularPartition` and `Quadrature.partitionNorm`). -/
theorem tendsto_maxEnergy_div_minimalEnergy_one_of_quadrature {p : ℕ} (hp : 2 ≤ p) {C : ℝ}
    {R : (n : ℕ) → Fin n → Set (Quadrature.UnitSphere (p - 1))}
    (hR : ∀ n, 1 ≤ n → Quadrature.IsAreaRegularPartition (p - 1) n (R n))
    (hnorm : ∀ n, 1 ≤ n →
      Quadrature.partitionNorm (R n) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)))
    {u : (n : ℕ) → Fin n → UnitSphere p}
    (hu : ∀ n, 1 ≤ n → ∀ i : Fin n, unitSphereEquivQuadrature (by omega) (u n i) ∈ R n i) :
    Tendsto (fun n ↦ maxEnergy (u n) / n) atTop (𝓝 (gammaRatio p)) ∧
      Tendsto (fun n ↦ minimalEnergy n p / n) atTop (𝓝 (gammaRatio p)) ∧
      Tendsto (fun n ↦ maxEnergy (u n) / minimalEnergy n p) atTop (𝓝 1) := by
  let e := unitSphereEquivQuadrature (by omega : 1 ≤ p)
  let R' : (n : ℕ) → Fin n → Set (UnitSphere p) := fun n i ↦ e.symm '' R n i
  have hR' : ∀ n, 1 ≤ n → IsAreaRegularSpherePartition p n (R' n) := fun n hn ↦ by
    have himg : (fun i ↦ e '' R' n i) = R n := by
      ext i y
      simp only [Set.mem_image, R']
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ by rw [← hxy, e.apply_symm_apply]; exact hx,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    exact (isAreaRegularSpherePartition_iff_quadrature (by omega : 1 ≤ p) (R' n)).mpr
      (himg ▸ hR n hn)
  have hu' : ∀ n, 1 ≤ n → ∀ i : Fin n, u n i ∈ R' n i := fun n hn i ↦
    ⟨e (u n i), hu n hn i, e.symm_apply_apply (u n i)⟩
  have hC : 0 ≤ C := by
    have hn1 := (Quadrature.partitionNorm_nonneg (R 1)).trans (hnorm 1 le_rfl)
    simpa using hn1
  have hdiam : ∀ n, 1 ≤ n → ∀ i : Fin n,
      euclidDiam (R' n i) ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) := fun n hn i ↦ by
    refine euclidDiam_le_of_forall_le (by positivity) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hdist : ‖(e.symm x).1 - (e.symm y).1‖ = ‖x.1 - y.1‖ := by
      change dist (e.symm x) (e.symm y) = dist x y
      exact e.symm.dist_eq x y
    rw [hdist]
    calc
      ‖x.1 - y.1‖ ≤ sphericalDist x y := norm_sub_le_sphericalDist x y
      _ ≤ Quadrature.partitionNorm (R n) := Quadrature.sphericalDist_le_partitionNorm (R n) hx hy
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := hnorm n hn
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_neg_one_div_sub_one_le hp hn) hC
  exact tendsto_maxEnergy_div_minimalEnergy_one hp hR' hdiam hu'

/-- Degenerate `p = 1` case of `cor: asymptotic minimax design`: every sequence `u n` satisfies
exact ratio `maxEnergy (u n) / minimalEnergy n 1 = 1`. -/
theorem tendsto_maxEnergy_div_minimalEnergy_one_of_one (u : (n : ℕ) → Fin n → UnitSphere 1) :
    Tendsto (fun n ↦ maxEnergy (u n) / n) atTop (𝓝 (gammaRatio 1)) ∧
      Tendsto (fun n ↦ minimalEnergy n 1 / n) atTop (𝓝 (gammaRatio 1)) ∧
      Tendsto (fun n ↦ maxEnergy (u n) / minimalEnergy n 1) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [maxEnergy_one_right, gammaRatio_one, div_self (Nat.cast_pos.mpr hn).ne']
  · exact tendsto_minimalEnergy_div_atTop le_rfl
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [maxEnergy_one_right, minimalEnergy_one_right, div_self (Nat.cast_pos.mpr hn).ne']

/-! ### Arbitrary-Dimension Bounds (`thm: asymptotics, arbitrary p`) -/

private lemma minimalEnergy_arbitrary_dim_lower {p n : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    Real.sqrt (2 / Real.pi) * ((n : ℝ) / Real.sqrt (p + 1)) < minimalEnergy n p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [minimalEnergy_one_right, Nat.cast_one]
    have hsqrt2 : Real.sqrt (2 / Real.pi) / Real.sqrt (1 + 1) = (Real.sqrt Real.pi)⁻¹ := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_div (by norm_num),
        div_div_cancel_left₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [mul_div_assoc', mul_div_right_comm, hsqrt2]
    have hpi1 : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
    calc
      (Real.sqrt Real.pi)⁻¹ * (n : ℝ) < 1 * (n : ℝ) :=
        mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ hpi1) hn_pos
      _ = n := one_mul _
  · let x : ℝ := ((p : ℝ) - 1) / 2
    have hx : 0 < x := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      dsimp [x]; linarith
    have hwendel :=
      Real.mul_rpow_le_Gamma_add_div_Gamma (s := 1 / 2) hx ⟨by norm_num, by norm_num⟩
    have hxs : x + 1 / 2 = (p : ℝ) / 2 := by dsimp [x]; ring
    have hx1 : x + 1 = ((p : ℝ) + 1) / 2 := by dsimp [x]; ring
    rw [hxs, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hwendel
    have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
    have hG_ratio : ((p : ℝ) / 2) ^ (-(1 / 2 : ℝ)) ≤
        Real.Gamma ((p : ℝ) / 2) / Real.Gamma (((p : ℝ) + 1) / 2) := by
      rw [← hx1, Real.Gamma_add_one hx.ne']
      calc
        ((p : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = (x * ((p : ℝ) / 2) ^ (-(1 / 2 : ℝ))) / x := by
          field_simp [hx.ne']
        _ ≤ (Real.Gamma ((p : ℝ) / 2) / Real.Gamma x) / x :=
          div_le_div_of_nonneg_right hwendel hx.le
        _ = Real.Gamma ((p : ℝ) / 2) / (x * Real.Gamma x) := by rw [div_div, mul_comm]
    have hrpow_sqrt : ((p : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / Real.sqrt p := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by positivity), inv_div]
    have hgamma_ge : Real.sqrt (2 / Real.pi) / Real.sqrt p ≤ gammaRatio p := by
      rw [gammaRatio_def, Real.sqrt_div (by norm_num)]
      have hdiv := div_le_div_of_nonneg_right (hrpow_sqrt ▸ hG_ratio)
        (Real.sqrt_nonneg Real.pi)
      calc
        Real.sqrt 2 / Real.sqrt Real.pi / Real.sqrt p
          = Real.sqrt 2 / Real.sqrt p / Real.sqrt Real.pi := by ring
        _ ≤ Real.Gamma ((p : ℝ) / 2) / Real.Gamma (((p : ℝ) + 1) / 2) / Real.sqrt Real.pi := hdiv
        _ = Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) + 1) / 2)) := by
          ring
    have hsqrt_lt : Real.sqrt p < Real.sqrt (p + 1) :=
      Real.sqrt_lt_sqrt hp_pos.le (by linarith)
    have hconst_pos : 0 < Real.sqrt (2 / Real.pi) * (n : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hn_pos
    calc
      Real.sqrt (2 / Real.pi) * ((n : ℝ) / Real.sqrt (p + 1))
        = (Real.sqrt (2 / Real.pi) * (n : ℝ)) / Real.sqrt (p + 1) := by ring
      _ < (Real.sqrt (2 / Real.pi) * (n : ℝ)) / Real.sqrt p :=
          div_lt_div_of_pos_left hconst_pos (Real.sqrt_pos.mpr hp_pos) hsqrt_lt
      _ = (n : ℝ) * (Real.sqrt (2 / Real.pi) / Real.sqrt p) := by ring
      _ ≤ (n : ℝ) * gammaRatio p := mul_le_mul_of_nonneg_left hgamma_ge hn_pos.le
      _ ≤ minimalEnergy n p := gammaRatio_mul_le_minimalEnergy hp

private lemma minimalEnergy_arbitrary_dim_upper {p n : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    minimalEnergy n p < (Real.sqrt 5 / 2) * ((n : ℝ) / Real.sqrt p) := by
  let k : ℕ := n / p
  let r : ℕ := n % p
  have hr_lt : r < p := Nat.mod_lt n hp
  have hn_eq : n = k * p + r := by
    dsimp only [k, r]
    linarith [Nat.div_add_mod n p, Nat.mul_comm p (n / p)]
  let σ : Fin n ≃ (Fin k × Fin p) ⊕ Fin r := Fintype.equivOfCardEq (by simp [hn_eq])
  let u' : (Fin k × Fin p) ⊕ Fin r → UnitSphere p
    | Sum.inl (_, j) => ⟨EuclideanSpace.single j 1, by simp⟩
    | Sum.inr j => ⟨EuclideanSpace.single ⟨j.1, lt_trans j.2 hr_lt⟩ 1, by simp⟩
  let u : Fin n → UnitSphere p := u' ∘ σ
  have hcoord : ∀ (δ : SignVec n) (j : Fin p),
      |(signedSum u δ) j| ≤ (k : ℝ) + if j.1 < r then 1 else 0 := fun δ j ↦ by
    have hsum : (signedSum u δ) j =
        (∑ q : Fin k, δ.1 (σ.symm (Sum.inl (q, j)))) +
          if h : j.1 < r then δ.1 (σ.symm (Sum.inr ⟨j.1, h⟩)) else 0 := by
      change (EuclideanSpace.proj (𝕜 := ℝ) j) (signedSum u δ) = _
      rw [signedSum_def, map_sum, ← Equiv.sum_comp σ.symm]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_smul, smul_eq_mul,
        PiLp.proj_apply]
      congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp [u, u']
        · intro m _ hm
          simp [u, u', hm.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · by_cases hj : j.1 < r
        · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp [u, u']
          · intro m _ hm
            have hne : j ≠ ⟨m.1, lt_trans m.2 hr_lt⟩ :=
              fun h ↦ hm (Fin.ext (congrArg Fin.val h).symm)
            simp [u, u', hne]
          · intro hmem
            exact absurd (Finset.mem_univ (⟨j.1, hj⟩ : Fin r)) hmem
        · rw [dite_eq_right hj]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hne : j ≠ ⟨m.1, lt_trans m.2 hr_lt⟩ := fun h ↦ hj (h ▸ m.2)
          simp [u, u', hne]
    rw [hsum]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp [abs_signVec]
    · split_ifs with h
      · simp [abs_signVec]
      · simp
  have hsq_le :
      discreteEnergySq u ≤ (r : ℝ) * ((k : ℝ) + 1) ^ 2 + ((p : ℝ) - r) * (k : ℝ) ^ 2 := by
    rw [discreteEnergySq_le_iff]
    intro δ
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit_sum : ∑ j : Fin p, ‖(signedSum u δ) j‖ ^ 2 ≤
        ∑ j : Fin p, ((k : ℝ) + if j.1 < r then 1 else 0) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord δ j) 2
    have hcard : (Finset.univ.filter fun j : Fin p ↦ j.1 < r).card = r := by
      have himg : (Finset.univ.filter fun j : Fin p ↦ j.1 < r) =
          (Finset.univ : Finset (Fin r)).map
            ⟨fun m ↦ ⟨m.1, lt_trans m.2 hr_lt⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_not : (Finset.univ.filter fun j : Fin p ↦ ¬ j.1 < r).card = p - r := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
        (p := fun j ↦ j.1 < r)
      rw [hcard, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hsum_eval : (∑ j : Fin p, ((k : ℝ) + if j.1 < r then 1 else 0) ^ 2) =
        (r : ℝ) * ((k : ℝ) + 1) ^ 2 + ((p : ℝ) - r) * (k : ℝ) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p)) (fun j ↦ j.1 < r)]
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < r),
          ((k : ℝ) + if j.1 < r then 1 else 0) ^ 2) = (r : ℝ) * ((k : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_congr rfl (fun j hj ↦ by
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hj).2 h)]),
          Finset.sum_const, hcard, nsmul_eq_mul]
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ j.1 < r),
          ((k : ℝ) + if j.1 < r then 1 else 0) ^ 2) = ((p : ℝ) - r) * (k : ℝ) ^ 2 := by
        rw [Finset.sum_congr rfl (fun j hj ↦ by
            rw [ite_eq_right (Finset.mem_filter.mp hj).2, add_zero]),
          Finset.sum_const, hcard_not, nsmul_eq_mul, Nat.cast_sub hr_lt.le]
      rw [h1, h2]
    clear * - hsplit_sum hsum_eval
    have hnorm_sum : ∑ j : Fin p, ‖(signedSum u δ) j‖ ^ 2 ≤
        (r : ℝ) * ((k : ℝ) + 1) ^ 2 + ((p : ℝ) - r) * (k : ℝ) ^ 2 :=
      hsplit_sum.trans_eq hsum_eval
    exact hnorm_sum
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_real : (n : ℝ) = (k : ℝ) * (p : ℝ) + r := by exact_mod_cast hn_eq
  have hquad : (p : ℝ) * ((r : ℝ) * ((k : ℝ) + 1) ^ 2 + ((p : ℝ) - r) * (k : ℝ) ^ 2) =
      (n : ℝ) ^ 2 + (r : ℝ) * ((p : ℝ) - r) := by
    rw [hn_real]; ring
  have hr_prod : (r : ℝ) * ((p : ℝ) - r) ≤ (p : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * (r : ℝ) - (p : ℝ))]
  have hpn_sq : (p : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
    have hlt : (p : ℝ) < (n : ℝ) := by exact_mod_cast hpn
    nlinarith
  have hbound_sq : discreteEnergySq u < (5 / 4 : ℝ) * (n : ℝ) ^ 2 / p := by
    rw [lt_div_iff₀ hp_pos]
    calc
      discreteEnergySq u * p
        ≤ (p : ℝ) * ((r : ℝ) * ((k : ℝ) + 1) ^ 2 + ((p : ℝ) - r) * (k : ℝ) ^ 2) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq_le hp_pos.le
      _ = (n : ℝ) ^ 2 + (r : ℝ) * ((p : ℝ) - r) := hquad
      _ ≤ (n : ℝ) ^ 2 + (p : ℝ) ^ 2 / 4 := add_le_add_right hr_prod _
      _ < (n : ℝ) ^ 2 + (n : ℝ) ^ 2 / 4 := by linarith
      _ = (5 / 4 : ℝ) * (n : ℝ) ^ 2 := by ring
  have hmax_sq : maxEnergy u ^ 2 < ((Real.sqrt 5 / 2) * ((n : ℝ) / Real.sqrt p)) ^ 2 := by
    rw [maxEnergy_sq_eq_discreteEnergySq hp u, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hp_pos.le]
    rw [show (5 : ℝ) / 2 ^ 2 * ((n : ℝ) ^ 2 / (p : ℝ)) = (5 / 4 : ℝ) * (n : ℝ) ^ 2 / p by ring]
    exact hbound_sq
  have hrhs_pos : 0 ≤ (Real.sqrt 5 / 2) * ((n : ℝ) / Real.sqrt p) := by positivity
  exact (minimalEnergy_le_maxEnergy u).trans_lt
    ((lt_of_pow_lt_pow_left₀ 2 hrhs_pos hmax_sq))

/-- **Theorem `thm: asymptotics, arbitrary p`**: for all positive integers `1 ≤ p` and `p < n`,
`Real.sqrt (2 / Real.pi) * (n / Real.sqrt (p + 1)) < minimalEnergy n p` and
`minimalEnergy n p < (Real.sqrt 5 / 2) * (n / Real.sqrt p)`. -/
theorem minimalEnergy_arbitrary_dim_bounds {p n : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    Real.sqrt (2 / Real.pi) * ((n : ℝ) / Real.sqrt (p + 1)) < minimalEnergy n p ∧
      minimalEnergy n p < (Real.sqrt 5 / 2) * ((n : ℝ) / Real.sqrt p) :=
  ⟨minimalEnergy_arbitrary_dim_lower hp hpn, minimalEnergy_arbitrary_dim_upper hp hpn⟩

/-! ### Average Energy Conjecture (`conj: average energy`) and Supporting Evidence -/

/-- Average minimax spherical energy $R_p(n) = \mathcal{E}_{n,p} / n$. -/
def averageEnergy (p n : ℕ) : ℝ :=
  minimalEnergy n p / n

/-- Definitional unfolding of `averageEnergy`. -/
theorem averageEnergy_def (p n : ℕ) :
    averageEnergy p n = minimalEnergy n p / n :=
  (rfl)

/-- `averageEnergy p n` is nonnegative. -/
theorem averageEnergy_nonneg (p n : ℕ) : 0 ≤ averageEnergy p n :=
  div_nonneg (minimalEnergy_nonneg n p) (Nat.cast_nonneg n)

/-- **Conjecture `conj: average energy`**: for fixed dimension `p`, `n ↦ averageEnergy p n` is
non-increasing on `{n : ℕ | 1 ≤ n}`. -/
def AverageEnergyMonotoneConjecture (p : ℕ) : Prop :=
  AntitoneOn (averageEnergy p) (Set.Ici 1)

/-- Unfolding equivalence for `AverageEnergyMonotoneConjecture`. -/
@[simp]
theorem averageEnergyMonotoneConjecture_iff (p : ℕ) :
    AverageEnergyMonotoneConjecture p ↔ AntitoneOn (averageEnergy p) (Set.Ici 1) :=
  Iff.rfl

/-- At `n = 1` (for `1 ≤ p`), `averageEnergy p 1 = 1`. -/
@[simp]
theorem averageEnergy_one {p : ℕ} (hp : 1 ≤ p) : averageEnergy p 1 = 1 := by
  rw [averageEnergy_def, (minimalEnergy_eq_sqrt_iff_le hp).mpr hp]
  norm_num

/-- Sharp repair of the `1 ≤ n ≤ p` average-energy formula:
`averageEnergy p n = (Real.sqrt n)⁻¹`. -/
theorem averageEnergy_eq_inv_sqrt_of_le {p n : ℕ} (hn : 1 ≤ n) (hnp : n ≤ p) :
    averageEnergy p n = (Real.sqrt n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [averageEnergy_def, (minimalEnergy_eq_sqrt_iff_le (hn.trans hnp)).mpr hnp]
  calc
    Real.sqrt n / n = Real.sqrt n / (Real.sqrt n * Real.sqrt n) := by
      rw [Real.mul_self_sqrt hn_pos.le]
    _ = (Real.sqrt n)⁻¹ := by field_simp [hsq_pos.ne']

/-- On `1 ≤ n ≤ p`, `averageEnergy p` is strictly decreasing (`1, 1/√2, …, 1/√p`). -/
theorem strictAntiOn_averageEnergy_Icc (p : ℕ) :
    StrictAntiOn (averageEnergy p) (Set.Icc 1 p) := by
  intro m hm n hn hmn
  rw [averageEnergy_eq_inv_sqrt_of_le hm.1 hm.2, averageEnergy_eq_inv_sqrt_of_le hn.1 hn.2]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.1
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr hm_pos)
    (Real.sqrt_lt_sqrt hm_pos.le (Nat.cast_lt.mpr hmn))

/-- Exact value `averageEnergy 3 3 = Real.sqrt 3 / 3` (matching `R_3(3) = √3 / 3`). -/
theorem averageEnergy_three_three_eq : averageEnergy 3 3 = Real.sqrt 3 / 3 := by
  rw [averageEnergy_def, (minimalEnergy_eq_sqrt_iff_le (by decide : 1 ≤ 3)).mpr le_rfl]
  norm_num

/-- Source counterexample to the literal `arXiv:2102.04599` line 1121 remark that the first `p`
terms of `R_p(n)` equal `1`: `averageEnergy 2 2 ≠ 1`
(indeed `averageEnergy 2 2 = (Real.sqrt 2)⁻¹`). -/
theorem averageEnergy_two_two_ne_one : averageEnergy 2 2 ≠ 1 := by
  rw [averageEnergy_eq_inv_sqrt_of_le (by decide : 1 ≤ 2) le_rfl]
  intro h
  have hsq : Real.sqrt 2 = 1 := inv_eq_one.mp h
  have h2 : Real.sqrt 2 ^ 2 = 1 ^ 2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num), one_pow] at h2
  norm_num at h2

/-- Supporting evidence: for `1 ≤ p` and `1 ≤ n`,
`averageEnergy p (2 * n) ≤ averageEnergy p n`. -/
theorem averageEnergy_two_mul_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    averageEnergy p (2 * n) ≤ averageEnergy p n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [averageEnergy_def, averageEnergy_def, Nat.cast_mul, Nat.cast_ofNat]
  calc
    minimalEnergy (2 * n) p / (2 * (n : ℝ))
      ≤ (2 * minimalEnergy n p) / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right (minimalEnergy_two_mul_le hp) (by positivity)
    _ = minimalEnergy n p / n := by field_simp [hn_pos.ne']

/-- Supporting evidence: `AverageEnergyMonotoneConjecture 2` holds unconditionally. -/
theorem averageEnergyMonotoneConjecture_two : AverageEnergyMonotoneConjecture 2 :=
  antitoneOn_minimalEnergy_two_div

/-- Supporting evidence at `p = 3`: `averageEnergy 3 4 < averageEnergy 3 3`. -/
theorem averageEnergy_three_four_lt_three_three :
    averageEnergy 3 4 < averageEnergy 3 3 := by
  have h4 : averageEnergy 3 4 ≤ Real.sqrt 5 / 4 := by
    rw [averageEnergy_def]
    have hmin4 : minimalEnergy 4 3 ≤ Real.sqrt 5 :=
      (minimalEnergy_le_maxEnergy standardTriangularPyramidConfig).trans_eq
        (maxEnergy_of_isTriangularPyramidType
          isTriangularPyramidType_standardTriangularPyramidConfig)
    exact div_le_div_of_nonneg_right hmin4 (by norm_num)
  have hlt : Real.sqrt 5 / 4 < Real.sqrt 3 / 3 := by
    have hsq : (3 * Real.sqrt 5) ^ 2 < (4 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hmul : 3 * Real.sqrt 5 < 4 * Real.sqrt 3 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    linarith
  exact h4.trans_lt (hlt.trans_eq averageEnergy_three_three_eq.symm)

end Papers.arxiv_2102_04599
