module

/- Source paper attribution (adapted work):
Title: Obstructions to extension of Wasserstein distances for variable masses
Authors: Luca Lombardini, Francesco Rossi
Source: arXiv:2112.04763 (https://arxiv.org/abs/2112.04763),
  Proc. Amer. Math. Soc. (2022), DOI: https://doi.org/10.1090/proc/16030
Copyright: Copyright (c) 2021-2022 Luca Lombardini and Francesco Rossi (retained under license).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or publisher is implied. -/

public import PaperLib.Geometry.Metric.WarpedProduct
public import PaperLib.MeasureTheory.OptimalTransport.CompactSupport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2112_04763.ProductMetrics

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Examples of Variable-Mass Wasserstein Metrics on Euclidean Space

This module formalizes Section 3.1 of Luca Lombardini and Francesco Rossi,
*Obstructions to extension of Wasserstein distances for variable masses* (`arXiv:2112.04763`),
constructing concrete families of metrics on the space of nonzero compactly supported Borel
measures on $\mathbb{R}^n$ whose restriction to each constant-mass fiber is proportional to the
$p$-Wasserstein metric:

1. **General $\ell^2$ product metrics**:
   $\sqrt{d(|\mu_1|, |\mu_2|)^2 + \lambda^2 W_p(\mu_1/|\mu_1|, \mu_2/|\mu_2|)^2}$ for any metric
   $d$ on $(0, \infty)$ and $\lambda > 0$.
2. **$\ell^q$ and $\ell^\infty$ product metrics**: exact fiber scaling, exact vertical distance
   $|m_0 - m|$, local uniform vertical bounds, mass continuity, and invariance under isometries of
   $\mathbb{R}^n$.
3. **Bounded additive mass metrics and the discrete mass metric**: global vertical bounds and
   failure of mass continuity at every mass and probability measure when using the discrete metric
   on $(0, \infty)$.
4. **Warped product metrics**: the warped product metric $d_{\mathcal{M}, g}$ on
   $\mathcal{M}_c^*(\mathbb{R}^n)$, its equivalence to the integral infimum over
   $d_{\mathcal{M}, 2}$-Lipschitz curves, equal-mass fiber isometry, vertical upper bound and mass
   continuity, the two warping functions $1 + W_p(\mu, \delta_0)$ and
   $1 + \inf_{x \in \mathbb{R}^n} W_p(\mu, \delta_x)$, and non-extendability to the zero measure.

## Main declarations

- `Papers.arxiv_2112_04763.wassersteinDist_map_isometry`
- `Papers.arxiv_2112_04763.l2ProdMeasureDist`, `Papers.arxiv_2112_04763.l2ProdMeasureMetricSpace`,
  `Papers.arxiv_2112_04763.l2ProdMeasureMetricSpace_fiber`
- `Papers.arxiv_2112_04763.lpProdMeasureDist`, `Papers.arxiv_2112_04763.lpProdMeasureMetricSpace`,
  `Papers.arxiv_2112_04763.lpProdMeasureMetricSpace_fiber`,
  `Papers.arxiv_2112_04763.lpProdMeasureMetricSpace_vertical`,
  `Papers.arxiv_2112_04763.lpProdMeasureMetricSpace_map_isometry`
- `Papers.arxiv_2112_04763.linfProdMeasureDist`,
  `Papers.arxiv_2112_04763.linfProdMeasureMetricSpace`,
  `Papers.arxiv_2112_04763.linfProdMeasureMetricSpace_fiber`,
  `Papers.arxiv_2112_04763.linfProdMeasureMetricSpace_vertical`,
  `Papers.arxiv_2112_04763.linfProdMeasureMetricSpace_map_isometry`
- `Papers.arxiv_2112_04763.boundedMassAddMeasureDist`,
  `Papers.arxiv_2112_04763.boundedMassAddMeasureMetricSpace`,
  `Papers.arxiv_2112_04763.discreteMassAddMeasureMetricSpace`,
  `Papers.arxiv_2112_04763.not_tendsto_discreteMassAddMeasureMetricSpace_vertical`
- `Papers.arxiv_2112_04763.warpedMeasureDist`, `Papers.arxiv_2112_04763.warpedMeasureMetricSpace`,
  `Papers.arxiv_2112_04763.warpedMeasureDist_eq_sInf_lpTwo_curves`,
  `Papers.arxiv_2112_04763.warpedMeasureDist_smulPos`,
  `Papers.arxiv_2112_04763.warpedMeasureDist_vertical_le`,
  `Papers.arxiv_2112_04763.tendsto_warpedMeasureDist_vertical`,
  `Papers.arxiv_2112_04763.warpedWeightDiracZero`,
  `Papers.arxiv_2112_04763.not_unif_mass_bound_warpedWeightDiracZero`,
  `Papers.arxiv_2112_04763.warpedWeightInfDirac`,
  `Papers.arxiv_2112_04763.unif_mass_bound_warpedWeightInfDirac_dirac`,
  `Papers.arxiv_2112_04763.exists_seq_warpedWeightInfDirac_ge`,
  `Papers.arxiv_2112_04763.not_global_unif_mass_bound_warpedWeightInfDirac`,
  `Papers.arxiv_2112_04763.no_zero_extension_warpedMeasureMetricSpace`

## Source correspondence

In `Obstruction_Wass_dist.tex` (Section 3.1):
- General $\ell^2$ product metric (lines 540–544): `l2ProdMeasureDist`,
  `l2ProdMeasureMetricSpace`, `l2ProdMeasureMetricSpace_fiber`.
- `\label{exe_prod}`: `lpProdMeasureDist`, `lpProdMeasureMetricSpace`, `linfProdMeasureDist`,
  `linfProdMeasureMetricSpace`, and their fiber, vertical, continuity, and isometry properties.
- `\label{discont_exe}`: `boundedMassAddMeasureDist`, `boundedMassAddMeasureMetricSpace`,
  `discreteMassAddMeasureMetricSpace`, `not_tendsto_discreteMassAddMeasureMetricSpace_vertical`.
- `\label{warped_exe}` and `\label{eqn_wrp}`: `warpedMeasureDist`, `warpedMeasureMetricSpace`,
  `warpedMeasureDist_eq_sInf_lpTwo_curves`, `warpedMeasureDist_smulPos`,
  `warpedMeasureDist_eq_wassersteinDist_of_mass_eq`, `warpedMeasureDist_vertical_le`,
  `tendsto_warpedMeasureDist_vertical`, `warpedWeightDiracZero`,
  `not_unif_mass_bound_warpedWeightDiracZero`, `warpedWeightInfDirac`,
  `unif_mass_bound_warpedWeightInfDirac_dirac`, `exists_seq_warpedWeightInfDirac_ge`,
  `not_global_unif_mass_bound_warpedWeightInfDirac`, `no_zero_extension_warpedMeasureMetricSpace`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2112_04763

open CompactSupportProbabilityMeasure
  (wassersteinDist wassersteinDist_nonneg wassersteinDist_comm wassersteinDist_self
    wassersteinMetricSpace wassersteinMetricSpace_dist)

/-! ### Private Minkowski and Wasserstein helpers -/

private lemma lp_two_triangle {q : ℝ} (hq : 1 ≤ q) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    ((a₁ + a₂) ^ q + (b₁ + b₂) ^ q) ^ (1 / q) ≤
      (a₁ ^ q + b₁ ^ q) ^ (1 / q) + (a₂ ^ q + b₂ ^ q) ^ (1 / q) := by
  let f : Fin 2 → ℝ := ![a₁, b₁]
  let g : Fin 2 → ℝ := ![a₂, b₂]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f i := fun i _ ↦ by
    fin_cases i <;> assumption
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ g i := fun i _ ↦ by
    fin_cases i <;> assumption
  simpa [f, g, Fin.sum_univ_two] using
    Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset (Fin 2))) (f := f) (g := g) hq hf hg

private lemma lp_two_mono {q : ℝ} (hq : 1 ≤ q) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ ^ q + b₁ ^ q) ^ (1 / q) ≤ (a₂ ^ q + b₂ ^ q) ^ (1 / q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha₁ q) (Real.rpow_nonneg hb₁ q))
    (add_le_add (Real.rpow_le_rpow ha₁ ha hq0) (Real.rpow_le_rpow hb₁ hb hq0))
    (one_div_nonneg.mpr hq0)

private lemma wassersteinDist_triangle_euc {n : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p)
    (μ₁ μ₂ μ₃ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    wassersteinDist p μ₁ μ₃ ≤ wassersteinDist p μ₁ μ₂ + wassersteinDist p μ₂ μ₃ := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  simpa only [wassersteinMetricSpace_dist] using dW.dist_triangle μ₁ μ₂ μ₃

private lemma wassersteinDist_eq_zero_iff_euc {n : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p)
    {μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))} :
    wassersteinDist p μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  simpa only [wassersteinMetricSpace_dist] using (@dist_eq_zero _ dW μ₁ μ₂)

private lemma mul_wassersteinDist_triangle_euc {n : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (μ₁ μ₂ μ₃ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    lam * wassersteinDist p μ₁ μ₃ ≤
      lam * wassersteinDist p μ₁ μ₂ + lam * wassersteinDist p μ₂ μ₃ := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (wassersteinDist_triangle_euc p hp μ₁ μ₂ μ₃) hlam

private lemma posMass_eq_of_mass_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ₁ μ₂ : PosCompactSupportMeasure X} (hm : μ₁.mass = μ₂.mass) :
    μ₁.posMass = μ₂.posMass :=
  Subtype.ext (by simp only [PosCompactSupportMeasure.coe_posMass, hm])

private lemma tendsto_abs_sub_Ioi (m₀ : Set.Ioi (0 : ℝ)) :
    Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦ |(m₀ : ℝ) - (m : ℝ)|) (𝓝 m₀) (𝓝 0) := by
  have hcont : Continuous fun m : Set.Ioi (0 : ℝ) ↦ |(m₀ : ℝ) - (m : ℝ)| :=
    (continuous_const.sub continuous_subtype_val).abs
  simpa only [sub_self, abs_zero] using (hcont.continuousAt (x := m₀)).tendsto

/-- Pushforward by any isometry of Euclidean space preserves the `p`-Wasserstein distance between
compactly supported probability measures. -/
theorem wassersteinDist_map_isometry {n : ℕ} (p : ℝ≥0∞)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Isometry T)
    (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    wassersteinDist p (μ₁.map T hT.continuous) (μ₂.map T hT.continuous) =
      wassersteinDist p μ₁ μ₂ := by
  rw [CompactSupportProbabilityMeasure.wassersteinDist_def,
    CompactSupportProbabilityMeasure.wassersteinDist_def]
  have hme : MeasurableEmbedding T := hT.isClosedEmbedding.measurableEmbedding
  have hmap (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      (((μ.map T hT.continuous : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n)))) =
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
          Measure (EuclideanSpace ℝ (Fin n))).map T := by
    rw [← CompactSupportProbabilityMeasure.toMeasure_def,
      ← CompactSupportProbabilityMeasure.toMeasure_def,
      CompactSupportProbabilityMeasure.toMeasure_map]
  rw [hmap μ₁, hmap μ₂, TauCeti.wassersteinEDist_map_eq hme hT]

/-! ### 1. General `ℓ²` product metrics -/

section L2Prod

variable {n : ℕ}

/-- General `ℓ²` product distance on nonzero compactly supported measures on `ℝ^n` combining an
arbitrary metric `d` on `(0, ∞)` with a `lam`-scaled `p`-Wasserstein metric on normalized
probabilities. -/
def l2ProdMeasureDist (p : ℝ≥0∞) (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Real.sqrt
    (d.dist μ₁.posMass μ₂.posMass ^ 2 + lam ^ 2 * wassersteinDist p μ₁.normalize μ₂.normalize ^ 2)

/-- Definitional formula for `l2ProdMeasureDist`. -/
theorem l2ProdMeasureDist_def (p : ℝ≥0∞) (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    l2ProdMeasureDist p d lam μ₁ μ₂ =
      Real.sqrt (d.dist μ₁.posMass μ₂.posMass ^ 2 +
        lam ^ 2 * wassersteinDist p μ₁.normalize μ₂.normalize ^ 2) :=
  rfl

/-- Metric space structure on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` induced by
`l2ProdMeasureDist` for any metric `d` on `(0, ∞)` and any `lam > 0`. -/
@[instance_reducible]
def l2ProdMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p) (d : MetricSpace (Set.Ioi (0 : ℝ)))
    (lam : ℝ) (hlam : 0 < lam) :
    MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) where
  dist := l2ProdMeasureDist p d lam
  dist_self μ := by simp [l2ProdMeasureDist, d.dist_self]
  dist_comm μ₁ μ₂ := by simp only [l2ProdMeasureDist, d.dist_comm, wassersteinDist_comm]
  dist_triangle μ₁ μ₂ μ₃ := by
    simp only [l2ProdMeasureDist]
    have hd_nn (a b : Set.Ioi (0 : ℝ)) : 0 ≤ d.dist a b := @dist_nonneg _ d.toPseudoMetricSpace _ _
    have hw_nn (a b : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        0 ≤ lam * wassersteinDist p a b := mul_nonneg hlam.le (wassersteinDist_nonneg _ _ _)
    have hsq_eq (a b : ℝ) :
        Real.sqrt (a ^ 2 + b ^ 2) = (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two]
    have hmul_sq (x : ℝ) : lam ^ 2 * x ^ 2 = (lam * x) ^ 2 := by ring
    simp_rw [hmul_sq, hsq_eq]
    exact (lp_two_mono one_le_two (hd_nn _ _) (hw_nn _ _) (d.dist_triangle _ _ _)
        (mul_wassersteinDist_triangle_euc p hp hlam.le _ _ _)).trans
      (lp_two_triangle one_le_two (hd_nn _ _) (hw_nn _ _) (hd_nn _ _) (hw_nn _ _))
  eq_of_dist_eq_zero := by
    intro μ₁ μ₂ h
    simp only [l2ProdMeasureDist] at h
    have hsum : d.dist μ₁.posMass μ₂.posMass ^ 2 +
        lam ^ 2 * wassersteinDist p μ₁.normalize μ₂.normalize ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp h
    have hd0 : d.dist μ₁.posMass μ₂.posMass = 0 :=
      sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg (lam * wassersteinDist p μ₁.normalize μ₂.normalize)])
    have hw0 : wassersteinDist p μ₁.normalize μ₂.normalize = 0 := by
      have hsq : (lam * wassersteinDist p μ₁.normalize μ₂.normalize) ^ 2 = 0 := by
        nlinarith [sq_nonneg (d.dist μ₁.posMass μ₂.posMass)]
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_left hlam.ne'
    have hm : μ₁.posMass = μ₂.posMass := d.eq_of_dist_eq_zero hd0
    have hn : μ₁.normalize = μ₂.normalize := (wassersteinDist_eq_zero_iff_euc p hp).mp hw0
    rw [← μ₁.smulPos_normalize, ← μ₂.smulPos_normalize, hm, hn]

/-- Distance formula for `l2ProdMeasureMetricSpace`. -/
@[simp]
theorem l2ProdMeasureMetricSpace_dist (p : ℝ≥0∞) (hp : 1 ≤ p)
    (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ) (hlam : 0 < lam)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (l2ProdMeasureMetricSpace p hp d lam hlam).dist μ₁ μ₂ =
      Real.sqrt (d.dist μ₁.posMass μ₂.posMass ^ 2 +
        lam ^ 2 * wassersteinDist p μ₁.normalize μ₂.normalize ^ 2) :=
  rfl

/-- On each constant-mass fiber, `l2ProdMeasureMetricSpace` agrees with `lam` times the
`p`-Wasserstein distance. -/
theorem l2ProdMeasureMetricSpace_fiber (p : ℝ≥0∞) (hp : 1 ≤ p)
    (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ) (hlam : 0 < lam) (m : Set.Ioi (0 : ℝ))
    (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (l2ProdMeasureMetricSpace p hp d lam hlam).dist (μ₁.smulPos m) (μ₂.smulPos m) =
      lam * wassersteinDist p μ₁ μ₂ := by
  simp only [l2ProdMeasureMetricSpace_dist, CompactSupportProbabilityMeasure.smulPos_posMass,
    d.dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    PosCompactSupportMeasure.normalize_smulPos]
  rw [show lam ^ 2 * wassersteinDist p μ₁ μ₂ ^ 2 = (lam * wassersteinDist p μ₁ μ₂) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg hlam.le (wassersteinDist_nonneg p μ₁ μ₂))]

end L2Prod

/-! ### 2. `ℓ^q` and `ℓ^∞` product metrics -/

section LpLinfProd

variable {n : ℕ}

/-- The `ℓ^q` product distance on nonzero compactly supported measures on `ℝ^n` for `q ≥ 1` and
`lam > 0`. -/
def lpProdMeasureDist (p : ℝ≥0∞) (q lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (|μ₁.mass - μ₂.mass| ^ q + lam ^ q * wassersteinDist p μ₁.normalize μ₂.normalize ^ q) ^ (1 / q)

/-- Definitional formula for `lpProdMeasureDist`. -/
theorem lpProdMeasureDist_def (p : ℝ≥0∞) (q lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    lpProdMeasureDist p q lam μ₁ μ₂ =
      (|μ₁.mass - μ₂.mass| ^ q +
        lam ^ q * wassersteinDist p μ₁.normalize μ₂.normalize ^ q) ^ (1 / q) :=
  rfl

/-- Metric space structure on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` given by the
`ℓ^q` product distance for `q ≥ 1` and `lam > 0`. -/
@[instance_reducible]
def lpProdMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam) :
    MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) where
  dist := lpProdMeasureDist p q lam
  dist_self μ := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    simp [lpProdMeasureDist, Real.zero_rpow hq0, Real.zero_rpow (inv_ne_zero hq0)]
  dist_comm μ₁ μ₂ := by simp only [lpProdMeasureDist, abs_sub_comm, wassersteinDist_comm]
  dist_triangle μ₁ μ₂ μ₃ := by
    simp only [lpProdMeasureDist]
    have hmul_rpow (x : ℝ) (hx : 0 ≤ x) : lam ^ q * x ^ q = (lam * x) ^ q :=
      (Real.mul_rpow hlam.le hx).symm
    rw [hmul_rpow _ (wassersteinDist_nonneg _ _ _), hmul_rpow _ (wassersteinDist_nonneg _ _ _),
      hmul_rpow _ (wassersteinDist_nonneg _ _ _)]
    have hw_nn (a b : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
        0 ≤ lam * wassersteinDist p a b := mul_nonneg hlam.le (wassersteinDist_nonneg _ _ _)
    exact (lp_two_mono hq (abs_nonneg _) (hw_nn _ _) (abs_sub_le _ _ _)
        (mul_wassersteinDist_triangle_euc p hp hlam.le _ _ _)).trans
      (lp_two_triangle hq (abs_nonneg _) (hw_nn _ _) (abs_nonneg _) (hw_nn _ _))
  eq_of_dist_eq_zero := by
    intro μ₁ μ₂ h
    have hq_pos : 0 < q := zero_lt_one.trans_le hq
    simp only [lpProdMeasureDist] at h
    have ha_nn : 0 ≤ |μ₁.mass - μ₂.mass| ^ q := Real.rpow_nonneg (abs_nonneg _) q
    have hb_nn : 0 ≤ lam ^ q * wassersteinDist p μ₁.normalize μ₂.normalize ^ q :=
      mul_nonneg (Real.rpow_nonneg hlam.le q)
        (Real.rpow_nonneg (wassersteinDist_nonneg _ _ _) q)
    have hsum : |μ₁.mass - μ₂.mass| ^ q +
        lam ^ q * wassersteinDist p μ₁.normalize μ₂.normalize ^ q = 0 :=
      (Real.rpow_eq_zero (add_nonneg ha_nn hb_nn) (one_div_pos.mpr hq_pos).ne').mp h
    have hm_rpow : |μ₁.mass - μ₂.mass| ^ q = 0 := by linarith
    have hw_rpow : lam ^ q * wassersteinDist p μ₁.normalize μ₂.normalize ^ q = 0 := by linarith
    have hm : μ₁.posMass = μ₂.posMass := posMass_eq_of_mass_eq <|
      sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq_pos.ne').mp hm_rpow))
    have hw0 : wassersteinDist p μ₁.normalize μ₂.normalize = 0 :=
      (Real.rpow_eq_zero (wassersteinDist_nonneg _ _ _) hq_pos.ne').mp
        ((mul_eq_zero.mp hw_rpow).resolve_left (Real.rpow_pos_of_pos hlam q).ne')
    have hn : μ₁.normalize = μ₂.normalize := (wassersteinDist_eq_zero_iff_euc p hp).mp hw0
    rw [← μ₁.smulPos_normalize, ← μ₂.smulPos_normalize, hm, hn]

/-- Distance formula for `lpProdMeasureMetricSpace`. -/
@[simp]
theorem lpProdMeasureMetricSpace_dist (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (lpProdMeasureMetricSpace p hp q hq lam hlam).dist μ₁ μ₂ =
      (|μ₁.mass - μ₂.mass| ^ q +
        lam ^ q * wassersteinDist p μ₁.normalize μ₂.normalize ^ q) ^ (1 / q) :=
  rfl

/-- On each constant-mass fiber, `lpProdMeasureMetricSpace` equals `lam` times the
`p`-Wasserstein distance. -/
theorem lpProdMeasureMetricSpace_fiber (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam) (m : Set.Ioi (0 : ℝ))
    (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (lpProdMeasureMetricSpace p hp q hq lam hlam).dist (μ₁.smulPos m) (μ₂.smulPos m) =
      lam * wassersteinDist p μ₁ μ₂ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  simp only [lpProdMeasureMetricSpace_dist, CompactSupportProbabilityMeasure.smulPos_mass,
    sub_self, abs_zero, Real.zero_rpow hq0, zero_add, PosCompactSupportMeasure.normalize_smulPos]
  rw [← Real.mul_rpow hlam.le (wassersteinDist_nonneg _ _ _),
    ← Real.rpow_mul (mul_nonneg hlam.le (wassersteinDist_nonneg _ _ _)),
    mul_one_div_cancel hq0, Real.rpow_one]

/-- Along vertical sections of a fixed probability measure, `lpProdMeasureMetricSpace` equals
`|(m₀ : ℝ) - m|`. -/
theorem lpProdMeasureMetricSpace_vertical (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam) (m₀ m : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (lpProdMeasureMetricSpace p hp q hq lam hlam).dist (μ.smulPos m₀) (μ.smulPos m) =
      |(m₀ : ℝ) - m| := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  simp only [lpProdMeasureMetricSpace_dist, CompactSupportProbabilityMeasure.smulPos_mass,
    PosCompactSupportMeasure.normalize_smulPos, wassersteinDist_self, Real.zero_rpow hq0,
    mul_zero, add_zero]
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq0, Real.rpow_one]

/-- `lpProdMeasureMetricSpace` satisfies the local uniform vertical bound on every subset of
probability measures. -/
theorem lpProdMeasureMetricSpace_unif_mass_bound (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam) (m₀ : Set.Ioi (0 : ℝ)) :
    ∃ r > 0, ∃ C > 0, ∀ m ∈ Metric.ball m₀ r,
      ∀ μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        (lpProdMeasureMetricSpace p hp q hq lam hlam).dist (μ.smulPos m₀) (μ.smulPos m) ≤ C := by
  refine ⟨1, one_pos, 1, one_pos, fun m hm μ ↦ ?_⟩
  rw [lpProdMeasureMetricSpace_vertical, abs_sub_comm]
  exact (Metric.mem_ball.mp hm).le

/-- `lpProdMeasureMetricSpace` is continuous with respect to mass variation for every probability
measure. -/
theorem tendsto_lpProdMeasureMetricSpace_vertical (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam) (m₀ : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto
      (fun m : Set.Ioi (0 : ℝ) ↦
        (lpProdMeasureMetricSpace p hp q hq lam hlam).dist (μ.smulPos m₀) (μ.smulPos m))
      (𝓝 m₀) (𝓝 0) := by
  simp_rw [lpProdMeasureMetricSpace_vertical]; exact tendsto_abs_sub_Ioi m₀

/-- `lpProdMeasureMetricSpace` is invariant under pushforward by any isometry of Euclidean space. -/
theorem lpProdMeasureMetricSpace_map_isometry (p : ℝ≥0∞) (hp : 1 ≤ p) (q : ℝ) (hq : 1 ≤ q)
    (lam : ℝ) (hlam : 0 < lam)
    {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Isometry T)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (lpProdMeasureMetricSpace p hp q hq lam hlam).dist
        (μ₁.map T hT.continuous) (μ₂.map T hT.continuous) =
      (lpProdMeasureMetricSpace p hp q hq lam hlam).dist μ₁ μ₂ := by
  simp only [lpProdMeasureMetricSpace_dist, PosCompactSupportMeasure.mass_map,
    PosCompactSupportMeasure.map_normalize, wassersteinDist_map_isometry p hT]

/-- The `ℓ^∞` product distance on nonzero compactly supported measures on `ℝ^n` for `lam > 0`. -/
def linfProdMeasureDist (p : ℝ≥0∞) (lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  max |μ₁.mass - μ₂.mass| (lam * wassersteinDist p μ₁.normalize μ₂.normalize)

/-- Definitional formula for `linfProdMeasureDist`. -/
theorem linfProdMeasureDist_def (p : ℝ≥0∞) (lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    linfProdMeasureDist p lam μ₁ μ₂ =
      max |μ₁.mass - μ₂.mass| (lam * wassersteinDist p μ₁.normalize μ₂.normalize) :=
  rfl

/-- Metric space structure on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` given by the
`ℓ^∞` product distance for `lam > 0`. -/
@[instance_reducible]
def linfProdMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ) (hlam : 0 < lam) :
    MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) where
  dist := linfProdMeasureDist p lam
  dist_self μ := by simp [linfProdMeasureDist]
  dist_comm μ₁ μ₂ := by simp only [linfProdMeasureDist, abs_sub_comm, wassersteinDist_comm]
  dist_triangle μ₁ μ₂ μ₃ := by
    simp only [linfProdMeasureDist]
    exact max_le
      ((abs_sub_le μ₁.mass μ₂.mass μ₃.mass).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((mul_wassersteinDist_triangle_euc p hp hlam.le _ _ _).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _)))
  eq_of_dist_eq_zero := by
    intro μ₁ μ₂ h
    simp only [linfProdMeasureDist] at h
    have hm0 : |μ₁.mass - μ₂.mass| = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq h) (abs_nonneg _)
    have hw0 : lam * wassersteinDist p μ₁.normalize μ₂.normalize = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq h)
        (mul_nonneg hlam.le (wassersteinDist_nonneg _ _ _))
    have hm : μ₁.posMass = μ₂.posMass :=
      posMass_eq_of_mass_eq (sub_eq_zero.mp (abs_eq_zero.mp hm0))
    have hn : μ₁.normalize = μ₂.normalize :=
      (wassersteinDist_eq_zero_iff_euc p hp).mp ((mul_eq_zero.mp hw0).resolve_left hlam.ne')
    rw [← μ₁.smulPos_normalize, ← μ₂.smulPos_normalize, hm, hn]

/-- Distance formula for `linfProdMeasureMetricSpace`. -/
@[simp]
theorem linfProdMeasureMetricSpace_dist (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ) (hlam : 0 < lam)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (linfProdMeasureMetricSpace p hp lam hlam).dist μ₁ μ₂ =
      max |μ₁.mass - μ₂.mass| (lam * wassersteinDist p μ₁.normalize μ₂.normalize) :=
  rfl

/-- On each constant-mass fiber, `linfProdMeasureMetricSpace` equals `lam` times the
`p`-Wasserstein distance. -/
theorem linfProdMeasureMetricSpace_fiber (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ) (hlam : 0 < lam)
    (m : Set.Ioi (0 : ℝ))
    (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (linfProdMeasureMetricSpace p hp lam hlam).dist (μ₁.smulPos m) (μ₂.smulPos m) =
      lam * wassersteinDist p μ₁ μ₂ := by
  simp only [linfProdMeasureMetricSpace_dist, CompactSupportProbabilityMeasure.smulPos_mass,
    sub_self, abs_zero, PosCompactSupportMeasure.normalize_smulPos]
  exact max_eq_right (mul_nonneg hlam.le (wassersteinDist_nonneg _ _ _))

/-- Along vertical sections of a fixed probability measure, `linfProdMeasureMetricSpace` equals
`|(m₀ : ℝ) - m|`. -/
theorem linfProdMeasureMetricSpace_vertical (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ) (hlam : 0 < lam)
    (m₀ m : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (linfProdMeasureMetricSpace p hp lam hlam).dist (μ.smulPos m₀) (μ.smulPos m) =
      |(m₀ : ℝ) - m| := by
  simp only [linfProdMeasureMetricSpace_dist, CompactSupportProbabilityMeasure.smulPos_mass,
    PosCompactSupportMeasure.normalize_smulPos, wassersteinDist_self, mul_zero]
  exact max_eq_left (abs_nonneg _)

/-- `linfProdMeasureMetricSpace` satisfies the local uniform vertical bound on every subset of
probability measures. -/
theorem linfProdMeasureMetricSpace_unif_mass_bound (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ)
    (hlam : 0 < lam) (m₀ : Set.Ioi (0 : ℝ)) :
    ∃ r > 0, ∃ C > 0, ∀ m ∈ Metric.ball m₀ r,
      ∀ μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        (linfProdMeasureMetricSpace p hp lam hlam).dist (μ.smulPos m₀) (μ.smulPos m) ≤ C := by
  refine ⟨1, one_pos, 1, one_pos, fun m hm μ ↦ ?_⟩
  rw [linfProdMeasureMetricSpace_vertical, abs_sub_comm]
  exact (Metric.mem_ball.mp hm).le

/-- `linfProdMeasureMetricSpace` is continuous with respect to mass variation for every probability
measure. -/
theorem tendsto_linfProdMeasureMetricSpace_vertical (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ)
    (hlam : 0 < lam) (m₀ : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto
      (fun m : Set.Ioi (0 : ℝ) ↦
        (linfProdMeasureMetricSpace p hp lam hlam).dist (μ.smulPos m₀) (μ.smulPos m))
      (𝓝 m₀) (𝓝 0) := by
  simp_rw [linfProdMeasureMetricSpace_vertical]; exact tendsto_abs_sub_Ioi m₀

/-- `linfProdMeasureMetricSpace` is invariant under pushforward by any isometry of Euclidean
space. -/
theorem linfProdMeasureMetricSpace_map_isometry (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ)
    (hlam : 0 < lam) {T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hT : Isometry T)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (linfProdMeasureMetricSpace p hp lam hlam).dist
        (μ₁.map T hT.continuous) (μ₂.map T hT.continuous) =
      (linfProdMeasureMetricSpace p hp lam hlam).dist μ₁ μ₂ := by
  simp only [linfProdMeasureMetricSpace_dist, PosCompactSupportMeasure.mass_map,
    PosCompactSupportMeasure.map_normalize, wassersteinDist_map_isometry p hT]

end LpLinfProd

/-! ### 3. Bounded additive mass metrics and the discrete mass metric -/

section BoundedAddMass

variable {n : ℕ}

/-- Additive product distance `d.dist μ₁.posMass μ₂.posMass + lam * W_p(μ₁.normalize, μ₂.normalize)`
on nonzero compactly supported measures on `ℝ^n`. -/
def boundedMassAddMeasureDist (p : ℝ≥0∞) (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  d.dist μ₁.posMass μ₂.posMass + lam * wassersteinDist p μ₁.normalize μ₂.normalize

/-- Definitional formula for `boundedMassAddMeasureDist`. -/
theorem boundedMassAddMeasureDist_def (p : ℝ≥0∞) (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    boundedMassAddMeasureDist p d lam μ₁ μ₂ =
      d.dist μ₁.posMass μ₂.posMass + lam * wassersteinDist p μ₁.normalize μ₂.normalize :=
  rfl

/-- Metric space structure on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` given by
`boundedMassAddMeasureDist`, pulled back from `Metric.scaledAddProdMetricSpace` via
`PosCompactSupportMeasure.polarEquiv`. -/
@[instance_reducible]
def boundedMassAddMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p)
    (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ) (hlam : 0 < lam) :
    MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :=
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  MetricSpace.induced PosCompactSupportMeasure.polarEquiv
    PosCompactSupportMeasure.polarEquiv.injective
    (@scaledAddProdMetricSpace (Set.Ioi (0 : ℝ))
      (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) d dW lam hlam)

/-- Distance formula for `boundedMassAddMeasureMetricSpace`. -/
@[simp]
theorem boundedMassAddMeasureMetricSpace_dist (p : ℝ≥0∞) (hp : 1 ≤ p)
    (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ) (hlam : 0 < lam)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (boundedMassAddMeasureMetricSpace p hp d lam hlam).dist μ₁ μ₂ =
      d.dist μ₁.posMass μ₂.posMass + lam * wassersteinDist p μ₁.normalize μ₂.normalize := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  change (@scaledAddProdMetricSpace (Set.Ioi (0 : ℝ))
    (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) d dW lam hlam).dist
      (PosCompactSupportMeasure.polarEquiv μ₁) (PosCompactSupportMeasure.polarEquiv μ₂) = _
  rw [PosCompactSupportMeasure.polarEquiv_apply, PosCompactSupportMeasure.polarEquiv_apply,
    scaledAddProdMetricSpace_dist]
  exact congrArg (d.dist μ₁.posMass μ₂.posMass + lam * ·)
    (wassersteinMetricSpace_dist p hp μ₁.normalize μ₂.normalize)

/-- On each constant-mass fiber, `boundedMassAddMeasureMetricSpace` equals `lam` times the
`p`-Wasserstein distance. -/
theorem boundedMassAddMeasureMetricSpace_fiber (p : ℝ≥0∞) (hp : 1 ≤ p)
    (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ) (hlam : 0 < lam) (m : Set.Ioi (0 : ℝ))
    (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (boundedMassAddMeasureMetricSpace p hp d lam hlam).dist (μ₁.smulPos m) (μ₂.smulPos m) =
      lam * wassersteinDist p μ₁ μ₂ := by
  simp [d.dist_self]

/-- When `d` is globally bounded by `Cd`, `boundedMassAddMeasureMetricSpace` has vertical distances
globally bounded by `Cd`. -/
theorem boundedMassAddMeasureMetricSpace_vertical_le (p : ℝ≥0∞) (hp : 1 ≤ p)
    (d : MetricSpace (Set.Ioi (0 : ℝ))) (lam : ℝ) (hlam : 0 < lam) {Cd : ℝ}
    (hCd : ∀ m₁ m₂ : Set.Ioi (0 : ℝ), d.dist m₁ m₂ ≤ Cd) (m₀ m : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (boundedMassAddMeasureMetricSpace p hp d lam hlam).dist (μ.smulPos m₀) (μ.smulPos m) ≤ Cd := by
  simp only [boundedMassAddMeasureMetricSpace_dist,
    CompactSupportProbabilityMeasure.smulPos_posMass, PosCompactSupportMeasure.normalize_smulPos,
    wassersteinDist_self, mul_zero, add_zero]
  exact hCd m₀ m

/-- The discrete distance function (`0` on the diagonal, `1` off the diagonal) on
`Set.Ioi (0 : ℝ)`. -/
def discreteIoiDist (m₁ m₂ : Set.Ioi (0 : ℝ)) : ℝ := by
  classical exact if m₁ = m₂ then 0 else 1

/-- The discrete metric (`0` on the diagonal, `1` off the diagonal) on `Set.Ioi (0 : ℝ)`. -/
@[instance_reducible]
def discreteIoiMetricSpace : MetricSpace (Set.Ioi (0 : ℝ)) where
  dist := discreteIoiDist
  dist_self m := by classical simp [discreteIoiDist]
  dist_comm m₁ m₂ := by classical by_cases h : m₁ = m₂ <;> simp [discreteIoiDist, h, eq_comm]
  dist_triangle m₁ m₂ m₃ := by
    classical
    by_cases h13 : m₁ = m₃
    · simp only [discreteIoiDist, h13, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases h12 : m₁ = m₂
      · subst h12; simp [discreteIoiDist, h13]
      · simp only [discreteIoiDist, h13, h12, ↓reduceIte]; split_ifs <;> norm_num
  eq_of_dist_eq_zero := by
    intro m₁ m₂ h
    classical
    by_contra hne; simp [discreteIoiDist, hne] at h

/-- Distance formula for `discreteIoiMetricSpace`. -/
@[simp]
theorem discreteIoiMetricSpace_dist (m₁ m₂ : Set.Ioi (0 : ℝ)) :
    discreteIoiMetricSpace.dist m₁ m₂ = discreteIoiDist m₁ m₂ :=
  rfl

/-- Additive metric on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` using the discrete
metric on `(0, ∞)` and `lam`-scaled `p`-Wasserstein distance on probabilities. -/
@[instance_reducible]
def discreteMassAddMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p) (lam : ℝ) (hlam : 0 < lam) :
    MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :=
  boundedMassAddMeasureMetricSpace p hp discreteIoiMetricSpace lam hlam

/-- `discreteMassAddMeasureMetricSpace` has vertical distances globally bounded by `1`. -/
theorem discreteMassAddMeasureMetricSpace_vertical_le (p : ℝ≥0∞) (hp : 1 ≤ p)
    (lam : ℝ) (hlam : 0 < lam) (m₀ m : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    (discreteMassAddMeasureMetricSpace p hp lam hlam).dist (μ.smulPos m₀) (μ.smulPos m) ≤ 1 := by
  refine boundedMassAddMeasureMetricSpace_vertical_le p hp discreteIoiMetricSpace lam hlam ?_ m₀ m μ
  intro a b
  classical
  simp only [discreteIoiMetricSpace_dist, discreteIoiDist]
  split_ifs <;> norm_num

/-- `discreteMassAddMeasureMetricSpace` fails continuity in the mass at every positive mass `m₀`
and every compactly supported probability measure `μ`. -/
theorem not_tendsto_discreteMassAddMeasureMetricSpace_vertical (p : ℝ≥0∞) (hp : 1 ≤ p)
    (lam : ℝ) (hlam : 0 < lam) (m₀ : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    ¬ Filter.Tendsto
        (fun m : Set.Ioi (0 : ℝ) ↦
          (discreteMassAddMeasureMetricSpace p hp lam hlam).dist (μ.smulPos m₀) (μ.smulPos m))
        (𝓝 m₀) (𝓝 0) := by
  intro htend
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.eventually_nhds_iff.mp (htend.eventually (gt_mem_nhds one_pos))
  have hm₀_pos : 0 < (m₀ : ℝ) := Set.mem_Ioi.mp m₀.2
  let m₁ : Set.Ioi (0 : ℝ) := ⟨(m₀ : ℝ) + r / 2, Set.mem_Ioi.mpr (by linarith)⟩
  have hdist : dist m₁ m₀ < r := by
    rw [Subtype.dist_eq, Real.dist_eq, show (m₁ : ℝ) - (m₀ : ℝ) = r / 2 by simp [m₁],
      abs_of_pos (half_pos hr_pos)]
    linarith
  have hne : m₀ ≠ m₁ := fun h ↦ by
    have hv := congrArg Subtype.val h; simp only [m₁] at hv; linarith
  have hlt := hr hdist
  classical
  simp [boundedMassAddMeasureMetricSpace_dist, discreteIoiMetricSpace_dist,
    discreteIoiDist, hne] at hlt

end BoundedAddMass

/-! ### 4. Warped product metrics and warping-function counterexamples -/

section WarpedProduct

variable {n : ℕ}

/-- The warped product distance on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` associated
with a warping function `g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ`. -/
def warpedMeasureDist (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  @Metric.warpedProdDist (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (Set.Ioi (0 : ℝ)) dW.toPseudoMetricSpace _ g
    (μ₁.normalize, μ₁.posMass) (μ₂.normalize, μ₂.posMass)

/-- Definitional formula for `warpedMeasureDist`. -/
theorem warpedMeasureDist_def (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    warpedMeasureDist p hp g μ₁ μ₂ =
      @Metric.warpedProdDist (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
        (Set.Ioi (0 : ℝ))
        (wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp).toPseudoMetricSpace _ g
        (μ₁.normalize, μ₁.posMass) (μ₂.normalize, μ₂.posMass) :=
  rfl

/-- Genuine `MetricSpace` structure on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))`
defined by the warped product distance for any `W_p`-continuous strictly positive warping function
`g`. -/
@[instance_reducible]
def warpedMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hg_cont : @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ g)
    (hg_pos : ∀ μ, 0 < g μ) :
    MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :=
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  let hGeoB := CompactSupportProbabilityMeasure.isGeodesicSpace_wasserstein
    (E := EuclideanSpace ℝ (Fin n)) p hp
  let e : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)) →
      CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) × Set.Ioi (0 : ℝ) :=
    fun μ ↦ (μ.normalize, μ.posMass)
  have he_inj : Function.Injective e := fun μ₁ μ₂ h ↦ by
    have hfst : μ₁.normalize = μ₂.normalize := congrArg Prod.fst h
    have hsnd : μ₁.posMass = μ₂.posMass := congrArg Prod.snd h
    rw [← μ₁.smulPos_normalize, ← μ₂.smulPos_normalize, hfst, hsnd]
  MetricSpace.induced e he_inj
    (@Metric.warpedProdMetricSpace _ _ dW _ hGeoB Metric.isGeodesicSpace_Ioi_zero g hg_cont hg_pos)

/-- Distance formula for `warpedMeasureMetricSpace`. -/
@[simp]
theorem warpedMeasureMetricSpace_dist (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hg_cont : @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ g)
    (hg_pos : ∀ μ, 0 < g μ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    (warpedMeasureMetricSpace p hp g hg_cont hg_pos).dist μ₁ μ₂ =
      warpedMeasureDist p hp g μ₁ μ₂ :=
  rfl

/-- Equivalence between `warpedMeasureDist` and the infimum of the warped length integral over
curves Lipschitz with respect to the `ℓ²` product metric `lpProdMeasureMetricSpace p hp 2 _ 1 _`,
using the classical derivative of the mass coordinate and the `W_p`-metric derivative of the
normalized probability coordinate. -/
theorem warpedMeasureDist_eq_sInf_lpTwo_curves (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
    let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
    let d2 := lpProdMeasureMetricSpace (n := n) p hp 2 one_le_two 1 one_pos
    warpedMeasureDist p hp g μ₁ μ₂ =
      sInf {L : ℝ | ∃ γ : unitInterval → PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)),
        (∃ K : ℝ≥0, @LipschitzWith unitInterval _ _ d2.toPseudoEMetricSpace K γ) ∧
        γ 0 = μ₁ ∧ γ 1 = μ₂ ∧
        L = ∫ t in (0 : ℝ)..1,
          Real.sqrt
            (g (Set.IccExtend zero_le_one (fun s ↦ (γ s).normalize) t) ^ 2 *
              |deriv (Set.IccExtend zero_le_one (fun s ↦ (γ s).mass)) t| ^ 2 +
              (@TauCeti.metricDerivative _ dW.toPseudoEMetricSpace
                (Set.IccExtend zero_le_one (fun s ↦ (γ s).normalize)) t).toReal ^ 2)} := by
  intro dW d2
  let dProd : PseudoMetricSpace
      (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) × Set.Ioi (0 : ℝ)) :=
    @Prod.pseudoMetricSpaceMax _ _ dW.toPseudoMetricSpace _
  have hd2_eq (ν₁ ν₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
      d2.dist ν₁ ν₂ =
        Real.sqrt (|ν₁.mass - ν₂.mass| ^ 2 + wassersteinDist p ν₁.normalize ν₂.normalize ^ 2) := by
    simp only [d2, lpProdMeasureMetricSpace_dist, Real.sqrt_eq_rpow]
    rw [Real.rpow_two, Real.rpow_two, Real.rpow_two, one_pow, one_mul]
  have hdProd_eq (ν₁ ν₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
      dProd.dist (ν₁.normalize, ν₁.posMass) (ν₂.normalize, ν₂.posMass) =
        max (wassersteinDist p ν₁.normalize ν₂.normalize) |ν₁.mass - ν₂.mass| := by
    change max (dW.dist ν₁.normalize ν₂.normalize) (dist ν₁.posMass ν₂.posMass) = _
    rw [wassersteinMetricSpace_dist, Subtype.dist_eq, Real.dist_eq,
      PosCompactSupportMeasure.coe_posMass, PosCompactSupportMeasure.coe_posMass]
  have hdProd_le_d2 (ν₁ ν₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
      dProd.dist (ν₁.normalize, ν₁.posMass) (ν₂.normalize, ν₂.posMass) ≤ d2.dist ν₁ ν₂ := by
    rw [hdProd_eq, hd2_eq]
    refine max_le ?_ ?_
    · exact (Real.sqrt_sq (wassersteinDist_nonneg _ _ _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
    · exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hd2_le_two_dProd (ν₁ ν₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
      d2.dist ν₁ ν₂ ≤ 2 * dProd.dist (ν₁.normalize, ν₁.posMass) (ν₂.normalize, ν₂.posMass) := by
    rw [hd2_eq, hdProd_eq]
    set M := max (wassersteinDist p ν₁.normalize ν₂.normalize) |ν₁.mass - ν₂.mass|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
    calc Real.sqrt (|ν₁.mass - ν₂.mass| ^ 2 + wassersteinDist p ν₁.normalize ν₂.normalize ^ 2)
        ≤ Real.sqrt (M ^ 2 + M ^ 2) := Real.sqrt_le_sqrt (add_le_add
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2)
          (pow_le_pow_left₀ (wassersteinDist_nonneg _ _ _) (le_max_left _ _) 2))
      _ ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * M := Real.sqrt_sq (by linarith)
  rw [warpedMeasureDist_def, Metric.warpedProdDist_def]
  refine congrArg sInf (Set.ext fun L ↦ ⟨?_, ?_⟩)
  · rintro ⟨η, ⟨K, hK⟩, h0, h1, rfl⟩
    let γ : unitInterval → PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)) :=
      fun s ↦ (η s).1.smulPos (η s).2
    have hη_eq (s : unitInterval) : ((γ s).normalize, (γ s).posMass) = η s :=
      Prod.ext (PosCompactSupportMeasure.normalize_smulPos _ _)
        (CompactSupportProbabilityMeasure.smulPos_posMass _ _)
    have hγ_lip : @LipschitzWith unitInterval _ _ d2.toPseudoEMetricSpace (2 * K) γ := by
      refine @LipschitzWith.of_dist_le_mul _ _ _ d2.toPseudoMetricSpace (2 * K) γ fun s t ↦ ?_
      have hKst : dProd.dist (η s) (η t) ≤ (K : ℝ) * dist s t :=
        @LipschitzWith.dist_le_mul _ _ _ dProd K η hK s t
      calc d2.dist (γ s) (γ t)
          ≤ 2 * dProd.dist ((γ s).normalize, (γ s).posMass) ((γ t).normalize, (γ t).posMass) :=
            hd2_le_two_dProd (γ s) (γ t)
        _ = 2 * dProd.dist (η s) (η t) := by rw [hη_eq s, hη_eq t]
        _ ≤ 2 * ((K : ℝ) * dist s t) := mul_le_mul_of_nonneg_left hKst zero_le_two
        _ = ((2 * K : ℝ≥0) : ℝ) * dist s t := by push_cast; ring
    have hlen := @Metric.warpedCurveLength_eq_deriv_Ioi _ dW.toPseudoMetricSpace g K η hK
    have hfst_eq : Prod.fst ∘ η = fun s ↦ (γ s).normalize :=
      funext fun s ↦ (PosCompactSupportMeasure.normalize_smulPos (η s).2 (η s).1).symm
    have hsnd_eq : (fun s ↦ ((η s).2 : ℝ)) = fun s ↦ (γ s).mass :=
      funext fun s ↦ (CompactSupportProbabilityMeasure.smulPos_mass (η s).2 (η s).1).symm
    rw [hfst_eq, hsnd_eq] at hlen
    exact ⟨γ, ⟨2 * K, hγ_lip⟩, by dsimp [γ]; rw [h0]; exact μ₁.smulPos_normalize,
      by dsimp [γ]; rw [h1]; exact μ₂.smulPos_normalize, hlen⟩
  · rintro ⟨γ, ⟨K, hK⟩, h0, h1, rfl⟩
    let η : unitInterval →
        CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) × Set.Ioi (0 : ℝ) :=
      fun s ↦ ((γ s).normalize, (γ s).posMass)
    have hη_lip : @LipschitzWith unitInterval _ _ dProd.toPseudoEMetricSpace K η :=
      @LipschitzWith.of_dist_le_mul _ _ _ dProd K η fun s t ↦
        (hdProd_le_d2 (γ s) (γ t)).trans
          (@LipschitzWith.dist_le_mul _ _ _ d2.toPseudoMetricSpace K γ hK s t)
    have hlen := @Metric.warpedCurveLength_eq_deriv_Ioi _ dW.toPseudoMetricSpace g K η hη_lip
    have hsnd_eq : (fun s ↦ ((η s).2 : ℝ)) = fun s ↦ (γ s).mass :=
      funext fun s ↦ PosCompactSupportMeasure.coe_posMass (γ s)
    rw [hsnd_eq] at hlen
    exact ⟨η, ⟨K, hη_lip⟩, by simp [η, h0], by simp [η, h1], hlen.symm⟩

/-- On each constant-mass fiber, `warpedMeasureDist` coincides with the `p`-Wasserstein distance
between normalized probability measures. -/
theorem warpedMeasureDist_smulPos (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hg_cont : @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ g)
    (m : Set.Ioi (0 : ℝ))
    (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    warpedMeasureDist p hp g (μ₁.smulPos m) (μ₂.smulPos m) = wassersteinDist p μ₁ μ₂ := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  let hGeoB := CompactSupportProbabilityMeasure.isGeodesicSpace_wasserstein
    (E := EuclideanSpace ℝ (Fin n)) p hp
  rw [warpedMeasureDist_def]
  simp only [PosCompactSupportMeasure.normalize_smulPos,
    CompactSupportProbabilityMeasure.smulPos_posMass]
  exact (@Metric.warpedProdDist_same_snd _ (Set.Ioi (0 : ℝ)) dW.toPseudoMetricSpace _ hGeoB
    g hg_cont μ₁ μ₂ m).trans (wassersteinMetricSpace_dist p hp μ₁ μ₂)

/-- Equal-mass characterization of `warpedMeasureDist`: if `μ₁.mass = μ₂.mass`, then
`warpedMeasureDist p hp g μ₁ μ₂ = wassersteinDist p μ₁.normalize μ₂.normalize`. -/
theorem warpedMeasureDist_eq_wassersteinDist_of_mass_eq (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hg_cont : @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ g)
    {μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))} (hm : μ₁.mass = μ₂.mass) :
    warpedMeasureDist p hp g μ₁ μ₂ = wassersteinDist p μ₁.normalize μ₂.normalize := by
  have hpos : μ₁.posMass = μ₂.posMass := posMass_eq_of_mass_eq hm
  conv_lhs => rw [← μ₁.smulPos_normalize, ← μ₂.smulPos_normalize, ← hpos]
  exact warpedMeasureDist_smulPos p hp g hg_cont μ₁.posMass μ₁.normalize μ₂.normalize

/-- Vertical upper bound for `warpedMeasureDist`: varying only the mass from `m₀` to `m` costs at
most `g μ * |(m : ℝ) - m₀|`. -/
theorem warpedMeasureDist_vertical_le (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    {μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hgμ : 0 ≤ g μ)
    (m₀ m : Set.Ioi (0 : ℝ)) :
    warpedMeasureDist p hp g (μ.smulPos m₀) (μ.smulPos m) ≤ g μ * |(m : ℝ) - m₀| := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  rw [warpedMeasureDist_def]
  simp only [PosCompactSupportMeasure.normalize_smulPos,
    CompactSupportProbabilityMeasure.smulPos_posMass]
  have hle := @Metric.warpedProdDist_same_fst_le _ (Set.Ioi (0 : ℝ)) dW.toPseudoMetricSpace _
    Metric.isGeodesicSpace_Ioi_zero g μ hgμ m₀ m
  simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hle

/-- Every warped product metric is continuous with respect to mass variation at every positive
mass `m₀` and every probability measure `μ`. -/
theorem tendsto_warpedMeasureDist_vertical (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hg_pos : ∀ μ, 0 < g μ) (m₀ : Set.Ioi (0 : ℝ))
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto
      (fun m : Set.Ioi (0 : ℝ) ↦ warpedMeasureDist p hp g (μ.smulPos m₀) (μ.smulPos m))
      (𝓝 m₀) (𝓝 0) := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  refine squeeze_zero
    (fun m ↦ @Metric.warpedProdDist_nonneg _ (Set.Ioi (0 : ℝ)) dW.toPseudoMetricSpace _ g _ _)
    (fun m ↦ warpedMeasureDist_vertical_le p hp g (hg_pos μ).le m₀ m) ?_
  have hcont : Continuous fun m : Set.Ioi (0 : ℝ) ↦ g μ * |(m : ℝ) - (m₀ : ℝ)| :=
    continuous_const.mul (continuous_subtype_val.sub continuous_const).abs
  simpa only [sub_self, abs_zero, mul_zero] using (hcont.continuousAt (x := m₀)).tendsto

/-- First warping function `g(μ) = 1 + W_p(μ, δ_0)` on `CompactSupportProbabilityMeasure ℝ^n`. -/
def warpedWeightDiracZero (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  1 + wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac 0)

/-- Definitional formula for `warpedWeightDiracZero`. -/
theorem warpedWeightDiracZero_def (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    warpedWeightDiracZero p μ =
      1 + wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac 0) :=
  rfl

/-- `warpedWeightDiracZero` is strictly positive everywhere (in fact at least `1`). -/
theorem warpedWeightDiracZero_pos (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    0 < warpedWeightDiracZero p μ := by
  rw [warpedWeightDiracZero_def]
  linarith [wassersteinDist_nonneg p μ (CompactSupportProbabilityMeasure.dirac 0)]

/-- `warpedWeightDiracZero` is `1`-Lipschitz with respect to the `p`-Wasserstein metric. -/
theorem lipschitzWith_warpedWeightDiracZero (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @LipschitzWith _ _
      (wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp).toPseudoEMetricSpace _
      1 (warpedWeightDiracZero p) := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  refine @LipschitzWith.of_dist_le_mul _ _ dW.toPseudoMetricSpace _ 1 _ fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, warpedWeightDiracZero_def, warpedWeightDiracZero_def,
    add_sub_add_left_eq_sub, wassersteinMetricSpace_dist]
  have h1 := wassersteinDist_triangle_euc p hp μ ν (CompactSupportProbabilityMeasure.dirac 0)
  have h2 := wassersteinDist_triangle_euc p hp ν μ (CompactSupportProbabilityMeasure.dirac 0)
  rw [wassersteinDist_comm p ν μ] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- `warpedWeightDiracZero` is continuous with respect to the `p`-Wasserstein topology. -/
theorem continuous_warpedWeightDiracZero (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ (warpedWeightDiracZero p) :=
  @LipschitzWith.continuous _ _
    (wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp).toPseudoEMetricSpace _ _ _
    (lipschitzWith_warpedWeightDiracZero p hp)

private lemma exists_shifted_mass_in_ball (m₀ : Set.Ioi (0 : ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ (δ : ℝ) (m : Set.Ioi (0 : ℝ)), 0 < δ ∧ δ ≤ 1 ∧ m ∈ Metric.ball m₀ r ∧ dist m₀ m = δ := by
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr) one_pos
  have hm₀_pos : 0 < (m₀ : ℝ) := Set.mem_Ioi.mp m₀.2
  let m : Set.Ioi (0 : ℝ) := ⟨(m₀ : ℝ) + δ, Set.mem_Ioi.mpr (by linarith)⟩
  have hsub : (m : ℝ) - (m₀ : ℝ) = δ := by simp [m]
  refine ⟨δ, m, hδ_pos, min_le_right _ _, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hsub, abs_of_pos hδ_pos]
    linarith [min_le_left (r / 2) 1]
  · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, hsub, abs_of_pos hδ_pos]

/-- For every unbounded set `S ⊆ ℝ^n` and every base mass `m₀ > 0`, the warped product metric
with warping function `1 + W_p(μ, δ_0)` fails the local uniform vertical boundedness condition on
Dirac measures supported in `S`. -/
theorem not_unif_mass_bound_warpedWeightDiracZero (p : ℝ≥0∞) (hp : 1 ≤ p)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ¬ Bornology.IsBounded S) (m₀ : Set.Ioi (0 : ℝ)) :
    ¬ ∃ r > 0, ∃ C > 0, ∀ m ∈ Metric.ball m₀ r, ∀ x ∈ S,
        warpedMeasureDist p hp (warpedWeightDiracZero p)
          ((CompactSupportProbabilityMeasure.dirac x).smulPos m₀)
          ((CompactSupportProbabilityMeasure.dirac x).smulPos m) ≤ C := by
  rintro ⟨r, hr_pos, C, _hC_pos, hbound⟩
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  obtain ⟨δ, m, hδ_pos, hδ_le_one, hm_ball, hm_dist⟩ := exists_shifted_mass_in_ball m₀ hr_pos
  refine hS ((Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
    ⟨2 * C / δ, fun x hx ↦ ?_⟩)
  rw [Metric.mem_closedBall]
  have hlow := @Metric.warpedProdDist_same_fst_ge_of_lipschitzWith _ (Set.Ioi (0 : ℝ))
    dW.toPseudoMetricSpace _ Metric.isGeodesicSpace_Ioi_zero (warpedWeightDiracZero p) 1
    (lipschitzWith_warpedWeightDiracZero p hp) (by norm_num)
    (CompactSupportProbabilityMeasure.dirac x) m₀ m
  have hup := hbound m hm_ball x hx
  rw [warpedMeasureDist_def, PosCompactSupportMeasure.normalize_smulPos,
    PosCompactSupportMeasure.normalize_smulPos,
    CompactSupportProbabilityMeasure.smulPos_posMass,
    CompactSupportProbabilityMeasure.smulPos_posMass] at hup
  have hcomb := hlow.trans hup
  rw [hm_dist, NNReal.coe_one, div_one, min_eq_right hδ_le_one, warpedWeightDiracZero_def,
    CompactSupportProbabilityMeasure.wassersteinDist_dirac_dirac (zero_lt_one.trans_le hp).ne']
    at hcomb
  exact (le_div_iff₀ hδ_pos).mpr (by linarith)

/-- Second warping function `g(μ) = 1 + inf_{x ∈ ℝ^n} W_p(μ, δ_x)` on
`CompactSupportProbabilityMeasure ℝ^n`. -/
def warpedWeightInfDirac (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  1 + sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
    wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac x))

/-- Definitional formula for `warpedWeightInfDirac`. -/
theorem warpedWeightInfDirac_def (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    warpedWeightInfDirac p μ =
      1 + sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac x)) :=
  rfl

/-- `warpedWeightInfDirac` is strictly positive everywhere (at least `1`). -/
theorem warpedWeightInfDirac_pos (p : ℝ≥0∞)
    (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
    0 < warpedWeightInfDirac p μ := by
  rw [warpedWeightInfDirac_def]
  have hnn : 0 ≤ sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac x)) :=
    Real.sInf_nonneg <| by rintro _ ⟨x, rfl⟩; exact wassersteinDist_nonneg _ _ _
  linarith

/-- On every Dirac measure, `warpedWeightInfDirac` equals `1`. -/
@[simp]
theorem warpedWeightInfDirac_dirac (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    warpedWeightInfDirac p (CompactSupportProbabilityMeasure.dirac x) = 1 := by
  rw [warpedWeightInfDirac_def]
  have hinf : sInf (Set.range fun y : EuclideanSpace ℝ (Fin n) ↦
      wassersteinDist p (CompactSupportProbabilityMeasure.dirac x)
        (CompactSupportProbabilityMeasure.dirac y)) = 0 := by
    refine le_antisymm ?_
      (Real.sInf_nonneg <| by rintro _ ⟨y, rfl⟩; exact wassersteinDist_nonneg _ _ _)
    exact csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact wassersteinDist_nonneg _ _ _⟩
      ⟨x, wassersteinDist_self p _⟩
  rw [hinf, add_zero]

/-- `warpedWeightInfDirac` is `1`-Lipschitz with respect to the `p`-Wasserstein metric. -/
theorem lipschitzWith_warpedWeightInfDirac (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @LipschitzWith _ _
      (wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp).toPseudoEMetricSpace _
      1 (warpedWeightInfDirac p) := by
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  have honeside (μ ν : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
          wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac x)) -
        sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
          wassersteinDist p ν (CompactSupportProbabilityMeasure.dirac x)) ≤
        wassersteinDist p μ ν := by
    have hbddμ : BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac x)) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact wassersteinDist_nonneg _ _ _⟩
    suffices h : sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        wassersteinDist p μ (CompactSupportProbabilityMeasure.dirac x)) -
        wassersteinDist p μ ν ≤
      sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        wassersteinDist p ν (CompactSupportProbabilityMeasure.dirac x)) by linarith
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    have hle := csInf_le hbddμ ⟨x, rfl⟩
    have htri := wassersteinDist_triangle_euc p hp μ ν (CompactSupportProbabilityMeasure.dirac x)
    linarith
  refine @LipschitzWith.of_dist_le_mul _ _ dW.toPseudoMetricSpace _ 1 _ fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, warpedWeightInfDirac_def, warpedWeightInfDirac_def,
    add_sub_add_left_eq_sub, wassersteinMetricSpace_dist]
  have h1 := honeside μ ν
  have h2 := honeside ν μ
  rw [wassersteinDist_comm p ν μ] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- `warpedWeightInfDirac` is continuous with respect to the `p`-Wasserstein topology. -/
theorem continuous_warpedWeightInfDirac (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ (warpedWeightInfDirac p) :=
  @LipschitzWith.continuous _ _
    (wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp).toPseudoEMetricSpace _ _ _
    (lipschitzWith_warpedWeightInfDirac p hp)

/-- For the warping function `1 + inf_x W_p(μ, δ_x)`, the warped product metric satisfies the
local uniform vertical boundedness condition on all Dirac measures (with `Σ = Set.univ`). -/
theorem unif_mass_bound_warpedWeightInfDirac_dirac (p : ℝ≥0∞) (hp : 1 ≤ p) (m₀ : Set.Ioi (0 : ℝ)) :
    ∃ r > 0, ∃ C > 0, ∀ m ∈ Metric.ball m₀ r, ∀ x : EuclideanSpace ℝ (Fin n),
      warpedMeasureDist p hp (warpedWeightInfDirac p)
        ((CompactSupportProbabilityMeasure.dirac x).smulPos m₀)
        ((CompactSupportProbabilityMeasure.dirac x).smulPos m) ≤ C := by
  refine ⟨1, one_pos, 1, one_pos, fun m hm x ↦ ?_⟩
  have hle := warpedMeasureDist_vertical_le p hp (warpedWeightInfDirac p)
    (warpedWeightInfDirac_pos p (CompactSupportProbabilityMeasure.dirac x)).le m₀ m
  rw [warpedWeightInfDirac_dirac, one_mul] at hle
  exact hle.trans (Metric.mem_ball.mp hm).le

/-- When `n ≥ 1`, the warping function `1 + inf_x W_p(μ, δ_x)` is unbounded on
`CompactSupportProbabilityMeasure ℝ^n`: for every `k : ℕ`, there is a compactly supported
probability measure `μ` with `k ≤ warpedWeightInfDirac p μ`. -/
theorem exists_seq_warpedWeightInfDirac_ge [NeZero n] (p : ℝ≥0∞) (hp : 1 ≤ p) (k : ℕ) :
    ∃ μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
      (k : ℝ) ≤ warpedWeightInfDirac p μ := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let b : EuclideanSpace ℝ (Fin n) := (2 * (k : ℝ)) • e₀
  refine ⟨CompactSupportProbabilityMeasure.twoPointHalf 0 b, ?_⟩
  rw [warpedWeightInfDirac_def]
  have hdist : dist (0 : EuclideanSpace ℝ (Fin n)) b = 2 * (k : ℝ) := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp [e₀, PiLp.norm_single]
  have hinf : (k : ℝ) ≤ sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      wassersteinDist p (CompactSupportProbabilityMeasure.twoPointHalf 0 b)
        (CompactSupportProbabilityMeasure.dirac x)) := by
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    have hhalf :=
      CompactSupportProbabilityMeasure.half_dist_le_wassersteinDist_twoPointHalf_dirac hp 0 b x
    rw [hdist] at hhalf; linarith
  linarith

/-- When `n ≥ 1`, the warped product metric with warping function `1 + inf_x W_p(μ, δ_x)` does
not satisfy the uniform vertical boundedness condition globally over all probability measures
`μ ∈ P_c(ℝ^n)`. -/
theorem not_global_unif_mass_bound_warpedWeightInfDirac [NeZero n] (p : ℝ≥0∞) (hp : 1 ≤ p) :
    ¬ ∃ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0, ∀ m ∈ Metric.ball m₀ r,
        ∀ μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
          warpedMeasureDist p hp (warpedWeightInfDirac p) (μ.smulPos m₀) (μ.smulPos m) ≤ C := by
  rintro ⟨m₀, r, hr_pos, C, _hC_pos, hbound⟩
  let dW := wassersteinMetricSpace (X := EuclideanSpace ℝ (Fin n)) p hp
  obtain ⟨δ, m, hδ_pos, hδ_le_one, hm_ball, hm_dist⟩ := exists_shifted_mass_in_ball m₀ hr_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C / δ)
  obtain ⟨μ, hμk⟩ := exists_seq_warpedWeightInfDirac_ge (n := n) p hp k
  have hlow := @Metric.warpedProdDist_same_fst_ge_of_lipschitzWith _ (Set.Ioi (0 : ℝ))
    dW.toPseudoMetricSpace _ Metric.isGeodesicSpace_Ioi_zero (warpedWeightInfDirac p) 1
    (lipschitzWith_warpedWeightInfDirac p hp) (by norm_num) μ m₀ m
  have hup := hbound m hm_ball μ
  rw [warpedMeasureDist_def, PosCompactSupportMeasure.normalize_smulPos,
    PosCompactSupportMeasure.normalize_smulPos,
    CompactSupportProbabilityMeasure.smulPos_posMass,
    CompactSupportProbabilityMeasure.smulPos_posMass] at hup
  have hcomb := hlow.trans hup
  rw [hm_dist, NNReal.coe_one, div_one, min_eq_right hδ_le_one] at hcomb
  have hk_mul : 2 * C < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  have hmul : (k : ℝ) * δ ≤ warpedWeightInfDirac p μ * δ :=
    mul_le_mul_of_nonneg_right hμk hδ_pos.le
  linarith

/-- No warped product metric `warpedMeasureMetricSpace` can be extended to a metric on all of
`CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` for which `m • μ₁ → 0` and `m • μ₂ → 0` as
`m ↘ 0` for two distinct compactly supported probability measures `μ₁ ≠ μ₂`. -/
theorem no_zero_extension_warpedMeasureMetricSpace (p : ℝ≥0∞) (hp : 1 ≤ p)
    (g : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hg_cont : @Continuous _ _
      (wassersteinMetricSpace
        (X := EuclideanSpace ℝ (Fin n)) p hp).toUniformSpace.toTopologicalSpace
      _ g)
    (hg_pos : ∀ μ, 0 < g μ) :
    ¬ ∃ d : MetricSpace (CompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
        (∀ μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)),
          d.dist (μ₁ : CompactSupportMeasure _) (μ₂ : CompactSupportMeasure _) =
            (warpedMeasureMetricSpace p hp g hg_cont hg_pos).dist μ₁ μ₂) ∧
        ∃ μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
          μ₁ ≠ μ₂ ∧
          Filter.Tendsto
            (fun m : Set.Ioi (0 : ℝ) ↦
              d.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
            (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
          Filter.Tendsto
            (fun m : Set.Ioi (0 : ℝ) ↦
              d.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
            (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  rintro ⟨d, hext, μ₁, μ₂, hne, hlim₁, hlim₂⟩
  have hW_pos : 0 < wassersteinDist p μ₁ μ₂ :=
    lt_of_le_of_ne (wassersteinDist_nonneg p μ₁ μ₂)
      (Ne.symm (mt (wassersteinDist_eq_zero_iff_euc p hp).mp hne))
  have hsum : Filter.Tendsto
      (fun m : Set.Ioi (0 : ℝ) ↦
        d.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) +
          d.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [add_zero] using hlim₁.add hlim₂
  have hev : ∀ᶠ m : Set.Ioi (0 : ℝ) in Filter.comap Subtype.val (𝓝[>] (0 : ℝ)),
      d.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) +
        d.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) <
      wassersteinDist p μ₁ μ₂ :=
    hsum.eventually (gt_mem_nhds hW_pos)
  have hneBot : Filter.NeBot (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))) := by
    rw [Filter.comap_neBot_iff]
    intro t ht
    obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu_mem
    refine ⟨⟨ε / 2, half_pos hε⟩, hu_sub ⟨hball ?_, half_pos hε⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  obtain ⟨m, hm⟩ := hev.exists
  have htri := d.dist_triangle
    ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
    0
    ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
  rw [hext, warpedMeasureMetricSpace_dist, warpedMeasureDist_smulPos p hp g hg_cont m μ₁ μ₂,
    d.dist_comm ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) 0] at htri
  linarith

end WarpedProduct

end Papers.arxiv_2112_04763

end
