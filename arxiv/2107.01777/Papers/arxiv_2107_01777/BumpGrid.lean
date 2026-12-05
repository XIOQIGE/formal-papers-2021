module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2107_01777.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# Smooth Bump Grid on `[0, 1]^d`, Joint Distribution, and KL Bounds

Construction and regularity/support/$L^2$-norm analysis of the standard radial bump function
$g(x) = \exp(1 - (1 - \|x\|_2^2)^{-1}) \mathbf{1}_{\{\|x\|_2 < 1\}}$, the disjoint grid of
$M^d$ rescaled bumps on $[0, 1]^d \subset \mathbb{R}^d$, the elementary logarithmic bound
$-\log(1 + x) \le x^2 - x$ for $x \ge -2/3$, and the joint classification law $P_\eta$ on
$[0, 1]^d \times \mathrm{Bool}$ with single-sample and $n$-sample i.i.d. KL divergence bounds
from Singh and Khim (*Optimal Binary Classification Beyond Accuracy*, `arXiv:2107.01777`,
Appendix, Section `app:knn_lower_bound_proofs`).

## Main declarations

- `minimaxCube`, `volume_euclideanBox`, `volume_minimaxCube`, `uniformCubeMeasure`,
  `instIsProbabilityMeasureUniformCubeMeasure`: the unit cube `[0, 1]^d` in
  `EuclideanSpace ℝ (Fin d)` and its uniform Lebesgue probability measure.
- `stdBump`, `stdBump_zero`, `stdBump_mem_Icc`, `stdBump_eq_zero_of_norm_ge`,
  `stdBump_lipschitz`, `continuous_stdBump`, `stdBump_holderWith`: standard radial bump function
  and its explicit `4`-Lipschitz and `(4, α)`-Hölder bounds.
- `bumpCenter`, `bumpGrid`, `bumpGrid_center`, `bumpGrid_support`, `bumpGrid_disjoint`,
  `bumpGrid_holderWith`, `integral_bumpGrid_sq_le`: disjoint $M^d$-bump grid inside `[0, 1]^d`
  and its $L^2$ mass bound `M^(-d)`.
- `neg_log_one_add_le`: `-Real.log (1 + x) ≤ x ^ 2 - x` for `x ≥ -2 / 3`.
- `bernoulliLabelKernel`, `jointLaw`, `jointLaw_fst`, `jointLaw_conditional_prob`,
  `jointLaw_ae_eq_condExp`, `jointLawIID`, `binaryKL_scale_le`, `klDiv_jointLaw_le`,
  `klDiv_jointLaw_bump_le`, `klDiv_jointLawIID_bump_le`: joint covariate-label law and KL bounds.

## Source correspondence

- `stdBump`, `bumpGrid`, `bumpGrid_disjoint`, `bumpGrid_holderWith`, `integral_bumpGrid_sq_le`:
  `appendix.tex` lines 803–828 (Eq. `eq:eta_m`).
- `neg_log_one_add_le`, `binaryKL_scale_le`, `klDiv_jointLaw_le`, `klDiv_jointLaw_bump_le`,
  `klDiv_jointLawIID_bump_le`: `appendix.tex` lines 829–855.

## Formalization Notes

None (the rescaled argument `2 * M * x_i - (2 * m_i + 1)` aligns the unit-ball bump support
strictly inside each cell `[m_i / M, (m_i + 1) / M]` of `[0, 1]^d`).
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ### Unit Cube and Uniform Measure on `EuclideanSpace ℝ (Fin d)` -/

section MinimaxCube

/-- The `d`-dimensional unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def minimaxCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 }

theorem minimaxCube_def (d : ℕ) :
    minimaxCube d = { x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 } := by
  rfl

@[simp]
theorem mem_minimaxCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ minimaxCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

theorem measurableSet_minimaxCube (d : ℕ) : MeasurableSet (minimaxCube d) := by
  have h : minimaxCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp [minimaxCube_def]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- Volume of an axis-aligned box in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_euclideanBox {d : ℕ} (a b : Fin d → ℝ) :
    volume { x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i) } =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := { x | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i) }
  have hS : MeasurableSet S := by
    have heq : S = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
        Set.Icc (a i) (b i) := by ext x; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' S = Set.univ.pi fun i => Set.Icc (a i) (b i) := by
    ext f; simp [S, Pi.le_def, forall_and]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hS.nullMeasurableSet, hpre,
    show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => volume) from rfl,
    Measure.pi_pi]
  simp [Real.volume_Icc]

theorem volume_minimaxCube (d : ℕ) : volume (minimaxCube d) = 1 := by
  rw [minimaxCube_def, volume_euclideanBox]; simp

/-- Uniform Lebesgue probability measure on the `d`-dimensional unit cube `minimaxCube d`. -/
noncomputable def uniformCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (minimaxCube d)

theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d = volume.restrict (minimaxCube d) := by rfl

instance instIsProbabilityMeasureUniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) :=
  ⟨by rw [uniformCubeMeasure_def, Measure.restrict_apply_univ, volume_minimaxCube]⟩

end MinimaxCube

/-! ### Standard Radial Bump Function -/

section StandardBump

private noncomputable def bumpProfile (t : ℝ) : ℝ :=
  if t < 1 then Real.exp (1 - 1 / (1 - t)) else 0

private lemma bumpProfile_nonneg (t : ℝ) : 0 ≤ bumpProfile t := by
  unfold bumpProfile; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]

private lemma bumpProfile_le_one {t : ℝ} (ht : 0 ≤ t) : bumpProfile t ≤ 1 := by
  unfold bumpProfile
  split_ifs with hlt
  · rw [Real.exp_le_one_iff]
    have h2 : 1 ≤ 1 / (1 - t) := (one_le_div (sub_pos.mpr hlt)).mpr (by linarith)
    linarith
  · exact zero_le_one

private lemma bumpProfile_le_one_sub {t : ℝ} (ht : t < 1) : bumpProfile t ≤ 1 - t := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  unfold bumpProfile; rw [ite_eq_left ht]
  have hinv : 1 / (1 - t) ≤ Real.exp (1 / (1 - t) - 1) := by
    linarith [Real.add_one_le_exp (1 / (1 - t) - 1)]
  rw [show 1 - 1 / (1 - t) = -(1 / (1 - t) - 1) by ring, Real.exp_neg]
  calc (Real.exp (1 / (1 - t) - 1))⁻¹ ≤ (1 / (1 - t))⁻¹ := inv_anti₀ (div_pos one_pos h1) hinv
    _ = 1 - t := by rw [one_div, inv_inv]

private lemma sq_mul_exp_one_sub_le_two {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * Real.exp (1 - s) ≤ 2 := by
  have h1 : s / 2 ≤ Real.exp (s / 2 - 1) := by linarith [Real.add_one_le_exp (s / 2 - 1)]
  have hsq : (s / 2) ^ 2 ≤ (Real.exp (s / 2 - 1)) ^ 2 := by nlinarith [Real.exp_pos (s / 2 - 1)]
  have hexp2 : (Real.exp (s / 2 - 1)) ^ 2 = Real.exp (s - 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hmul : s ^ 2 * Real.exp (1 - s) ≤ 4 * Real.exp (-1) := by
    have h4 : s ^ 2 ≤ 4 * Real.exp (s - 2) := by rw [← hexp2]; linarith
    calc s ^ 2 * Real.exp (1 - s)
        ≤ (4 * Real.exp (s - 2)) * Real.exp (1 - s) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 4 * Real.exp (-1) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  linarith

private lemma hasDerivAt_bumpProfile {t : ℝ} (ht : t < 1) :
    HasDerivAt bumpProfile (-(1 / (1 - t)) ^ 2 * Real.exp (1 - 1 / (1 - t))) t := by
  have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hd_sub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext u; rfl
    · norm_num
  have hd_inner : HasDerivAt (fun u : ℝ => 1 - 1 / (1 - u)) (-(1 / (1 - t)) ^ 2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hd_sub.inv h1) using 1
    · ext u; simp [one_div]
    · field_simp [h1]; ring
  have hd_exp := hd_inner.exp
  rw [mul_comm] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds ht] with u hu
  unfold bumpProfile; exact ite_eq_left hu

private lemma abs_bumpProfile_sub_le {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |bumpProfile t₁ - bumpProfile t₂| ≤ 2 * |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂]; exact this ht₂ ht₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  by_cases h₂ : t₂ < 1
  · have hcont : ContinuousOn bumpProfile (Set.Icc t₁ t₂) := fun u hu =>
      (hasDerivAt_bumpProfile (lt_of_le_of_lt hu.2 h₂)).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo t₁ t₂,
        HasDerivAt bumpProfile (-(1 / (1 - u)) ^ 2 * Real.exp (1 - 1 / (1 - u))) u :=
      fun u hu => hasDerivAt_bumpProfile (lt_trans hu.2 h₂)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope bumpProfile _ hlt hcont hdiff
    have hsub : bumpProfile t₂ - bumpProfile t₁ =
        (-(1 / (1 - c)) ^ 2 * Real.exp (1 - 1 / (1 - c))) * (t₂ - t₁) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; linarith
    rw [abs_sub_comm, abs_sub_comm t₁ t₂, hsub, abs_mul, neg_mul, abs_neg,
      abs_of_nonneg (by positivity), abs_of_pos (sub_pos.mpr hlt)]
    have hbd := sq_mul_exp_one_sub_le_two
      (div_nonneg zero_le_one (sub_pos.mpr (lt_trans hc.2 h₂)).le)
    nlinarith [sub_pos.mpr hlt]
  · push Not at h₂
    have hφ2 : bumpProfile t₂ = 0 := by unfold bumpProfile; exact ite_eq_right (not_lt.mpr h₂)
    rw [hφ2, sub_zero, abs_of_nonneg (bumpProfile_nonneg t₁),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    by_cases h₁ : t₁ < 1
    · linarith [bumpProfile_le_one_sub h₁]
    · have hφ1 : bumpProfile t₁ = 0 := by unfold bumpProfile; exact ite_eq_right h₁
      rw [hφ1]; linarith

/-- The standard radial bump function `g(x) = exp(1 - 1 / (1 - ‖x‖^2))` for `‖x‖ < 1` and `0`
otherwise on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdBump (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖x‖ < 1 then Real.exp (1 - 1 / (1 - ‖x‖ ^ 2)) else 0

theorem stdBump_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdBump d x = if ‖x‖ < 1 then Real.exp (1 - 1 / (1 - ‖x‖ ^ 2)) else 0 := by rfl

private lemma stdBump_eq_bumpProfile (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdBump d x = bumpProfile (‖x‖ ^ 2) := by
  rw [stdBump_def]; unfold bumpProfile
  have hiff : ‖x‖ < 1 ↔ ‖x‖ ^ 2 < 1 :=
    ⟨fun h => by nlinarith [norm_nonneg x], fun h => by nlinarith [norm_nonneg x]⟩
  by_cases hx : ‖x‖ < 1
  · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hiff.mpr hx)]

@[simp]
theorem stdBump_zero (d : ℕ) : stdBump d 0 = 1 := by simp [stdBump_def]

theorem stdBump_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ stdBump d x := by
  rw [stdBump_eq_bumpProfile]; exact bumpProfile_nonneg _

theorem stdBump_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : stdBump d x ≤ 1 := by
  rw [stdBump_eq_bumpProfile]; exact bumpProfile_le_one (sq_nonneg _)

theorem stdBump_mem_Icc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdBump d x ∈ Set.Icc (0 : ℝ) 1 := ⟨stdBump_nonneg d x, stdBump_le_one d x⟩

theorem stdBump_eq_zero_of_norm_ge {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) :
    stdBump d x = 0 := by rw [stdBump_def]; exact ite_eq_right (not_lt.mpr hx)

/-- The standard radial bump `stdBump d` is `4`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem stdBump_lipschitz (d : ℕ) : LipschitzWith 4 (stdBump d) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm, stdBump_eq_bumpProfile, stdBump_eq_bumpProfile]
  simp only [NNReal.coe_ofNat]
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [abs_sub_comm, norm_sub_rev]; exact this y x (le_of_not_ge hxy)
  by_cases hx : ‖x‖ < 1
  · by_cases hy : ‖y‖ ≤ 1
    · have hsq : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * ‖x - y‖ := by
        rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
        nlinarith [abs_norm_sub_norm_le x y, norm_nonneg x, norm_nonneg y,
          abs_nonneg (‖x‖ - ‖y‖)]
      linarith [abs_bumpProfile_sub_le (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
    · push Not at hy
      have hφy : bumpProfile (‖y‖ ^ 2) = 0 := by
        unfold bumpProfile; exact ite_eq_right (not_lt.mpr (by nlinarith))
      rw [hφy, sub_zero, abs_of_nonneg (bumpProfile_nonneg _)]
      have h1 : bumpProfile (‖x‖ ^ 2) ≤ 1 - ‖x‖ ^ 2 :=
        bumpProfile_le_one_sub (by nlinarith [norm_nonneg x])
      have h4 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        have := abs_norm_sub_norm_le y x; rw [norm_sub_rev] at this
        exact (le_abs_self _).trans this
      nlinarith [norm_nonneg x]
  · push Not at hx
    have hφx : bumpProfile (‖x‖ ^ 2) = 0 := by
      unfold bumpProfile; exact ite_eq_right (not_lt.mpr (by nlinarith))
    have hφy : bumpProfile (‖y‖ ^ 2) = 0 := by
      unfold bumpProfile; exact ite_eq_right (not_lt.mpr (by nlinarith))
    rw [hφx, hφy, sub_self, abs_zero]; positivity

@[fun_prop]
theorem continuous_stdBump (d : ℕ) : Continuous (stdBump d) := (stdBump_lipschitz d).continuous

/-- For every Hölder exponent `α ≤ 1`, `stdBump d` is `(4, α)`-Hölder continuous on
`EuclideanSpace ℝ (Fin d)`. -/
theorem stdBump_holderWith (d : ℕ) {α : ℝ≥0} (hα1 : α ≤ 1) : HolderWith 4 α (stdBump d) := by
  intro x y
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    show ((4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hd : dist x y ≤ 1
  · have hlip := (stdBump_lipschitz d).dist_le_mul x y
    have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
      · rw [← h0]; exact Real.rpow_nonneg le_rfl _
      · calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hd hα1
    simp only [NNReal.coe_ofNat] at hlip; linarith
  · push Not at hd
    have h1 : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd.le α.coe_nonneg
    have hx := stdBump_mem_Icc d x; have hy := stdBump_mem_Icc d y
    have habs : dist (stdBump d x) (stdBump d y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    linarith

end StandardBump

/-! ### Disjoint Grid of Rescaled Bumps on `[0, 1]^d` -/

section BumpGrid

private def gridAffine (d M : ℕ) (m : Fin d → Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d => 2 * (M : ℝ) * x i - (2 * (m i : ℝ) + 1)

private lemma gridAffine_lipschitz (d M : ℕ) (m : Fin d → Fin M) :
    LipschitzWith (2 * (M : ℝ≥0)) (gridAffine d M m) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hsub : gridAffine d M m x - gridAffine d M m y = (2 * (M : ℝ)) • (x - y) := by
    ext i; simp [gridAffine]; ring
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))]
  simp

/-- Center of the `m`-th grid cell in `[0, 1]^d`: `c_m i = (2 * m_i + 1) / (2 * M)`. -/
noncomputable def bumpCenter (d M : ℕ) (m : Fin d → Fin M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d => (2 * (m i : ℝ) + 1) / (2 * (M : ℝ))

theorem bumpCenter_apply (d M : ℕ) (m : Fin d → Fin M) (i : Fin d) :
    bumpCenter d M m i = (2 * (m i : ℝ) + 1) / (2 * (M : ℝ)) := by rfl

theorem bumpCenter_mem_minimaxCube {d M : ℕ} (m : Fin d → Fin M) :
    bumpCenter d M m ∈ minimaxCube d := fun i => by
  rw [bumpCenter_apply]
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Fin.pos (m i))
  have hlt : ((m i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (m i).isLt
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Rescaled bump function supported inside cell `∏ i, (m_i / M, (m_i + 1) / M)` of `[0, 1]^d`. -/
noncomputable def bumpGrid (d M : ℕ) (m : Fin d → Fin M) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdBump d (gridAffine d M m x)

theorem bumpGrid_def (d M : ℕ) (m : Fin d → Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    bumpGrid d M m x =
      stdBump d (WithLp.toLp 2 fun i : Fin d => 2 * (M : ℝ) * x i - (2 * (m i : ℝ) + 1)) := by
  rfl

@[simp]
theorem bumpGrid_center {d M : ℕ} (m : Fin d → Fin M) :
    bumpGrid d M m (bumpCenter d M m) = 1 := by
  have hzero : gridAffine d M m (bumpCenter d M m) = 0 := by
    ext i
    have hM : (M : ℝ) ≠ 0 := by have := Fin.pos (m i); positivity
    simp only [gridAffine, bumpCenter, WithLp.ofLp_toLp, PiLp.zero_apply]
    field_simp [hM]; ring
  rw [bumpGrid, hzero, stdBump_zero]

theorem bumpGrid_nonneg (d M : ℕ) (m : Fin d → Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bumpGrid d M m x := stdBump_nonneg d _

theorem bumpGrid_le_one (d M : ℕ) (m : Fin d → Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    bumpGrid d M m x ≤ 1 := stdBump_le_one d _

theorem bumpGrid_mem_Icc (d M : ℕ) (m : Fin d → Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    bumpGrid d M m x ∈ Set.Icc (0 : ℝ) 1 := stdBump_mem_Icc d _

/-- Any point where `bumpGrid d M m x ≠ 0` lies strictly inside the open cell
`∏ i, (m_i / M, (m_i + 1) / M)`. -/
theorem bumpGrid_support {d M : ℕ} {m : Fin d → Fin M} {x : EuclideanSpace ℝ (Fin d)}
    (hx : bumpGrid d M m x ≠ 0) (i : Fin d) :
    x i ∈ Set.Ioo ((m i : ℝ) / (M : ℝ)) (((m i : ℝ) + 1) / (M : ℝ)) := by
  have hnorm : ‖gridAffine d M m x‖ < 1 := by
    by_contra hge; push Not at hge; exact hx (stdBump_eq_zero_of_norm_ge hge)
  have hcoord : |2 * (M : ℝ) * x i - (2 * (m i : ℝ) + 1)| < 1 := by
    simpa [gridAffine, Real.norm_eq_abs] using
      lt_of_le_of_lt (PiLp.norm_apply_le (gridAffine d M m x) i) hnorm
  rw [abs_lt] at hcoord
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Fin.pos (m i))
  exact ⟨(div_lt_iff₀ hM).mpr (by linarith), (lt_div_iff₀ hM).mpr (by linarith)⟩

/-- Distinct grid bumps `bumpGrid d M m` and `bumpGrid d M m'` have disjoint supports. -/
theorem bumpGrid_disjoint {d M : ℕ} {m m' : Fin d → Fin M} (hne : m ≠ m')
    (x : EuclideanSpace ℝ (Fin d)) :
    bumpGrid d M m x = 0 ∨ bumpGrid d M m' x = 0 := by
  by_contra h; push Not at h
  have hcoord : ∃ i : Fin d, m i ≠ m' i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  have h1 := bumpGrid_support h.1 i; have h2 := bumpGrid_support h.2 i
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Fin.pos (m i))
  rcases lt_or_gt_of_ne (fun heq => hi (Fin.ext heq)) with hlt | hlt
  · have hle : ((m i : ℕ) : ℝ) + 1 ≤ ((m' i : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith [h1.2, h2.1, div_le_div_of_nonneg_right hle hM.le]
  · have hle : ((m' i : ℕ) : ℝ) + 1 ≤ ((m i : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith [h2.2, h1.1, div_le_div_of_nonneg_right hle hM.le]

/-- Hölder regularity of `bumpGrid d M m`: `HolderWith (4 * (2 * M)^α) α`. -/
theorem bumpGrid_holderWith (d M : ℕ) (m : Fin d → Fin M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    HolderWith (4 * (2 * (M : ℝ≥0)) ^ (α : ℝ)) α (bumpGrid d M m) := by
  have hcomp := (stdBump_holderWith d hα1).comp (gridAffine_lipschitz d M m).holderWith
  change HolderWith _ _ (stdBump d ∘ gridAffine d M m)
  simpa only [mul_one] using hcomp

@[fun_prop]
theorem continuous_bumpGrid (d M : ℕ) (m : Fin d → Fin M) : Continuous (bumpGrid d M m) :=
  (continuous_stdBump d).comp (gridAffine_lipschitz d M m).continuous

/-- Squared `L²` norm bound on `[0, 1]^d`: `∫ x in minimaxCube d, (bumpGrid d M m x)^2 ≤ M^(-d)`. -/
theorem integral_bumpGrid_sq_le {d M : ℕ} (hM : 1 ≤ M) (m : Fin d → Fin M) :
    ∫ x in minimaxCube d, (bumpGrid d M m x) ^ 2 ≤ (M : ℝ) ^ (-(d : ℝ)) := by
  let cell : Set (EuclideanSpace ℝ (Fin d)) :=
    { x | ∀ i : Fin d, x i ∈ Set.Icc ((m i : ℝ) / (M : ℝ)) (((m i : ℝ) + 1) / (M : ℝ)) }
  have hcell_meas : MeasurableSet cell := by
    have heq : cell = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
        Set.Icc ((m i : ℝ) / (M : ℝ)) (((m i : ℝ) + 1) / (M : ℝ)) := by ext x; simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hcell_sub : cell ⊆ minimaxCube d := fun x hx i => by
    have hlt : ((m i : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (m i).isLt
    exact ⟨le_trans (by positivity) (hx i).1, le_trans (hx i).2 ((div_le_one hMpos).mpr hlt)⟩
  have hpt : ∀ x, (bumpGrid d M m x) ^ 2 ≤ cell.indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases h0 : bumpGrid d M m x = 0
    · rw [h0, zero_pow two_ne_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · have hxcell : x ∈ cell := fun i => let hs := bumpGrid_support h0 i; ⟨hs.1.le, hs.2.le⟩
      rw [Set.indicator_of_mem hxcell]
      have hmem := bumpGrid_mem_Icc d M m x; nlinarith [hmem.1, hmem.2]
  have hf_int : Integrable (fun x => (bumpGrid d M m x) ^ 2) (uniformCubeMeasure d) :=
    Integrable.of_mem_Icc 0 1 ((continuous_bumpGrid d M m).pow 2).measurable.aemeasurable
      (ae_of_all _ fun x => by
        have hm := bumpGrid_mem_Icc d M m x
        exact ⟨sq_nonneg _, by nlinarith [hm.1, hm.2]⟩)
  have hle := integral_mono hf_int ((integrable_const (1 : ℝ)).indicator hcell_meas) hpt
  have hind : ∫ x in minimaxCube d, cell.indicator (fun _ => (1 : ℝ)) x = volume.real cell := by
    rw [integral_indicator hcell_meas, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply hcell_meas, Set.inter_eq_left.mpr hcell_sub]
  have hvol : volume cell = ENNReal.ofReal ((M : ℝ) ^ (-(d : ℝ))) := by
    rw [volume_euclideanBox]
    have hdiff : ∀ i : Fin d, ((m i : ℝ) + 1) / (M : ℝ) - (m i : ℝ) / (M : ℝ) = (M : ℝ)⁻¹ :=
      fun i => by field_simp [hMpos.ne']; ring
    simp_rw [hdiff]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hMpos.le), inv_pow,
      Real.rpow_neg hMpos.le, Real.rpow_natCast]
  rw [uniformCubeMeasure_def, hind, measureReal_def, hvol,
    ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

end BumpGrid

/-! ### Elementary Logarithmic Bound -/

section LogInequality

/-- Elementary quadratic-linear upper bound on `-log (1 + x)` for `x ≥ -2 / 3`
(`appendix.tex` line 829). -/
theorem neg_log_one_add_le {x : ℝ} (hx : -(2 / 3 : ℝ) ≤ x) :
    -Real.log (1 + x) ≤ x ^ 2 - x := by
  let f : ℝ → ℝ := fun t => t ^ 2 - t + Real.log (1 + t)
  suffices hf : 0 ≤ f x by dsimp [f] at hf; linarith
  have hderiv : ∀ t > (-1 : ℝ), HasDerivAt f (t * (2 * t + 1) / (1 + t)) t := fun t ht => by
    have h1t : 1 + t ≠ 0 := by linarith
    have hd1p : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hd1 : HasDerivAt (fun u : ℝ => u ^ 2 - u) (2 * t - 1) t :=
      hd1p.sub (hasDerivAt_id t)
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
    convert hd1.add hd2 using 1; field_simp [h1t]; ring
  have hf_cont : ∀ {a b : ℝ}, (-1 : ℝ) < a → ContinuousOn f (Set.Icc a b) := fun ha t ht =>
    (hderiv t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hf_left : 0 ≤ f (-(2 / 3 : ℝ)) := by
    have hlog3 : Real.log 3 ≤ 10 / 9 := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 10 / 9) 5
      have hval : (3 : ℝ) ≤ ∑ i ∈ Finset.range 5, (10 / 9 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      calc Real.log 3 ≤ Real.log (Real.exp (10 / 9)) :=
            Real.log_le_log (by norm_num) (hval.trans hsum)
        _ = 10 / 9 := Real.log_exp _
    dsimp [f]; rw [show (1 : ℝ) + -(2 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith
  by_cases h1 : x ≤ -(1 / 2 : ℝ)
  · have hmono : MonotoneOn f (Set.Icc (-(2 / 3 : ℝ)) (-(1 / 2 : ℝ))) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hf_cont (by norm_num))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; rw [(hderiv t (by linarith [ht.1])).deriv]
          exact div_nonneg (by nlinarith [ht.1, ht.2]) (by linarith [ht.1]))
    exact hf_left.trans (hmono ⟨le_rfl, by norm_num⟩ ⟨hx, h1⟩ hx)
  · push Not at h1
    by_cases h2 : x ≤ 0
    · have hanti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hf_cont (by norm_num))
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hderiv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht; rw [(hderiv t (by linarith [ht.1])).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [ht.1, ht.2]) (by linarith [ht.1]))
      exact hf0 ▸ hanti ⟨h1.le, h2⟩ ⟨by norm_num, le_rfl⟩ h2
    · push Not at h2
      have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t ht => (hderiv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            have ht' : -1 < t := by linarith [Set.mem_Ioi.mp ht]
            exact (hderiv t ht').differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht; rw [(hderiv t (by linarith [Set.mem_Ioi.mp ht])).deriv]
            have ht0 : 0 < t := ht; exact div_nonneg (by positivity) (by linarith))
      exact hf0 ▸ hmono Set.self_mem_Ici h2.le h2.le

end LogInequality

/-! ### Joint Distribution on `[0, 1]^d × Bool` and KL Divergence Bounds -/

section JointLawAndKL

/-- Markov kernel `x ↦ Bernoulli(η x)` on `Bool` for a measurable `[0, 1]`-valued regression
function `η`. -/
noncomputable def bernoulliLabelKernel {X : Type*} [MeasurableSpace X]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    Kernel X Bool :=
  ⟨fun x => bernoulliMeasure true false ⟨η x, hηI x⟩,
    Measurable.bernoulliMeasure measurable_const measurable_const hη.subtype_mk⟩

@[simp]
theorem bernoulliLabelKernel_apply {X : Type*} [MeasurableSpace X]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    bernoulliLabelKernel η hη hηI x = bernoulliMeasure true false ⟨η x, hηI x⟩ := by rfl

instance instIsMarkovKernelBernoulliLabelKernel {X : Type*} [MeasurableSpace X]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (bernoulliLabelKernel η hη hηI) :=
  ⟨fun x => by rw [bernoulliLabelKernel_apply]; infer_instance⟩

/-- Joint probability distribution of `(X, Y)` on `EuclideanSpace ℝ (Fin d) × Bool` with
`X ~ Uniform([0, 1]^d)` and `Y | X = x ~ Bernoulli(η x)`. -/
noncomputable def jointLaw (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    Measure (EuclideanSpace ℝ (Fin d) × Bool) :=
  uniformCubeMeasure d ⊗ₘ bernoulliLabelKernel η hη hηI

theorem jointLaw_def (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    jointLaw d η hη hηI = uniformCubeMeasure d ⊗ₘ bernoulliLabelKernel η hη hηI := by rfl

instance instIsProbabilityMeasureJointLaw (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (jointLaw d η hη hηI) := by rw [jointLaw_def]; infer_instance

/-- The covariate marginal of `jointLaw d η` is `uniformCubeMeasure d`. -/
theorem jointLaw_fst (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (jointLaw d η hη hηI).map Prod.fst = uniformCubeMeasure d := by
  rw [jointLaw_def, ← Measure.fst, Measure.fst_compProd]

/-- Conditional class-1 probability characterization of `jointLaw d η`. -/
theorem jointLaw_conditional_prob (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (jointLaw d η hη hηI).real (A ×ˢ {true}) = ∫ x in A, η x ∂(uniformCubeMeasure d) := by
  have hcomp : jointLaw d η hη hηI (A ×ˢ {true}) =
      ∫⁻ x in A, ENNReal.ofReal (η x) ∂(uniformCubeMeasure d) := by
    rw [jointLaw_def, Measure.compProd_apply_prod hA (measurableSet_singleton true)]
    refine setLIntegral_congr_fun hA fun x _ => ?_
    rw [bernoulliLabelKernel_apply,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
    congr 1; ext; simp [Real.toNNReal, unitInterval.toNNReal, max_eq_left (hηI x).1]; rfl
  have hint : IntegrableOn η A (uniformCubeMeasure d) :=
    (Integrable.of_mem_Icc 0 1 hη.aemeasurable (ae_of_all _ hηI)).integrableOn
  rw [measureReal_def, hcomp,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (hηI x).1),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (hηI x).1)]

/-- Under `jointLaw d η`, `η ∘ Prod.fst` is the conditional expectation of `Y` given `X`. -/
theorem jointLaw_ae_eq_condExp (d : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (fun p : EuclideanSpace ℝ (Fin d) × Bool => η p.1) =ᵐ[jointLaw d η hη hηI]
      (jointLaw d η hη hηI)[(fun p : EuclideanSpace ℝ (Fin d) × Bool =>
          if p.2 then (1 : ℝ) else 0) |
        MeasurableSpace.comap Prod.fst inferInstance] :=
  ae_eq_condExp_of_conditional_prob (jointLaw d η hη hηI) η hη hηI fun A hA => by
    rw [jointLaw_fst, jointLaw_conditional_prob d η hη hηI hA]

/-- The `n`-sample i.i.d. product law `(jointLaw d η)^{⊗ n}` on
`Fin n → EuclideanSpace ℝ (Fin d) × Bool`. -/
noncomputable def jointLawIID (d n : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d) × Bool) :=
  Measure.pi fun _ : Fin n => jointLaw d η hη hηI

theorem jointLawIID_def (d n : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    jointLawIID d n η hη hηI = Measure.pi fun _ : Fin n => jointLaw d η hη hηI := by rfl

instance instIsProbabilityMeasureJointLawIID (d n : ℕ) (η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (jointLawIID d n η hη hηI) := by rw [jointLawIID_def]; infer_instance

/-- Pointwise binary KL bound (`appendix.tex:830-842`): for `r ∈ (0, 1]` and `a, b ∈ [1/4, 3/4]`,
`binaryKL (r * b) (r * a) ≤ 8 * r * (b - a)^2`. -/
theorem binaryKL_scale_le {r a b : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (hb : b ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    binaryKL ⟨r * b, by nlinarith [hr.1, hr.2, hb.1, hb.2], by nlinarith [hr.1, hr.2, hb.1, hb.2]⟩
      ⟨r * a, by nlinarith [hr.1, hr.2, ha.1, ha.2], by nlinarith [hr.1, hr.2, ha.1, ha.2]⟩ ≤
      ENNReal.ofReal (8 * r * (b - a) ^ 2) := by
  have hr0 : 0 < r := hr.1; have hr1 : r ≤ 1 := hr.2
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have h1rb_pos : 0 < 1 - r * b := by nlinarith [hb.2]
  rw [binaryKL_of_pos_of_lt_one _ (mul_pos hr0 ha0) (by nlinarith [ha.2])]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only
  have hterm1 : (r * b) * Real.log ((r * b) / (r * a)) ≤ r * (4 * (a - b) ^ 2 - a + b) := by
    have hdiv : (r * b) / (r * a) = (1 + (a - b) / b)⁻¹ := by
      rw [show 1 + (a - b) / b = a / b by field_simp [hb0.ne']; ring, inv_div]
      field_simp [hr0.ne', ha0.ne', hb0.ne']
    rw [hdiv, Real.log_inv]
    have hx1 : -(2 / 3 : ℝ) ≤ (a - b) / b := (le_div_iff₀ hb0).mpr (by linarith [ha.1, hb.2])
    have hlog := neg_log_one_add_le hx1
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hr0.le hb0.le)
    have hsim : r * b * (((a - b) / b) ^ 2 - (a - b) / b) =
        r * ((a - b) ^ 2 / b - a + b) := by field_simp [hb0.ne']; ring
    have h4b : (a - b) ^ 2 / b ≤ 4 * (a - b) ^ 2 :=
      (div_le_iff₀ hb0).mpr (by nlinarith [sq_nonneg (a - b), hb.1])
    nlinarith
  have hterm2 : (1 - r * b) * Real.log ((1 - r * b) / (1 - r * a)) ≤
      r * (4 * (a - b) ^ 2 + a - b) := by
    have hdiv : (1 - r * b) / (1 - r * a) = (1 + r * (b - a) / (1 - r * b))⁻¹ := by
      rw [show 1 + r * (b - a) / (1 - r * b) = (1 - r * a) / (1 - r * b) by
        field_simp [h1rb_pos.ne']; ring, inv_div]
    rw [hdiv, Real.log_inv]
    have hx2 : -(2 / 3 : ℝ) ≤ r * (b - a) / (1 - r * b) :=
      (le_div_iff₀ h1rb_pos).mpr (by nlinarith [ha.2, hb.1])
    have hlog := neg_log_one_add_le hx2
    have hmul := mul_le_mul_of_nonneg_left hlog h1rb_pos.le
    have hsim : (1 - r * b) * ((r * (b - a) / (1 - r * b)) ^ 2 - r * (b - a) / (1 - r * b)) =
        r ^ 2 * (a - b) ^ 2 / (1 - r * b) + r * (a - b) := by field_simp [h1rb_pos.ne']; ring
    have h4rb : r ^ 2 * (a - b) ^ 2 / (1 - r * b) ≤ 4 * r * (a - b) ^ 2 := by
      rw [div_le_iff₀ h1rb_pos]
      have h14 : (1 / 4 : ℝ) ≤ 1 - r * b := by nlinarith [hb.2]
      have hrr : r ^ 2 ≤ r := by nlinarith
      have hsq : 0 ≤ r * (a - b) ^ 2 := mul_nonneg hr0.le (sq_nonneg _)
      nlinarith [sq_nonneg (a - b)]
    linarith
  linarith [show (b - a) ^ 2 = (a - b) ^ 2 by ring]

/-- Single-sample KL bound between `jointLaw d (r • ζ₁)` and `jointLaw d (r • ζ₀)` for
`[1/4, 3/4]`-valued measurable functions `ζ₁, ζ₀` (`appendix.tex:843-846`). -/
theorem klDiv_jointLaw_le {d : ℕ} {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {ζ₁ ζ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ₁ : Measurable ζ₁) (hζ₀ : Measurable ζ₀)
    (hζ₁I : ∀ x, ζ₁ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hζ₀I : ∀ x, ζ₀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (hη₁I : ∀ x, r * ζ₁ x ∈ Set.Icc (0 : ℝ) 1)
    (hη₀I : ∀ x, r * ζ₀ x ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (jointLaw d (fun x => r * ζ₁ x) (hζ₁.const_mul r) hη₁I)
          (jointLaw d (fun x => r * ζ₀ x) (hζ₀.const_mul r) hη₀I) ≤
      ENNReal.ofReal (8 * r * ∫ x in minimaxCube d, (ζ₁ x - ζ₀ x) ^ 2) := by
  have hr0 : 0 < r := hr.1
  rw [jointLaw_def, jointLaw_def, TauCeti.klDiv_compProd_right]
  have hle : ∫⁻ x, klDiv (bernoulliLabelKernel (fun y => r * ζ₁ y) (hζ₁.const_mul r) hη₁I x)
      (bernoulliLabelKernel (fun y => r * ζ₀ y) (hζ₀.const_mul r) hη₀I x) ∂(uniformCubeMeasure d) ≤
      ∫⁻ x, ENNReal.ofReal (8 * r * (ζ₁ x - ζ₀ x) ^ 2) ∂(uniformCubeMeasure d) :=
    lintegral_mono fun x => by
      simpa only [bernoulliLabelKernel_apply, ← binaryKL_def] using
        binaryKL_scale_le hr (hζ₀I x) (hζ₁I x)
  have hint : Integrable (fun x => 8 * r * (ζ₁ x - ζ₀ x) ^ 2) (uniformCubeMeasure d) :=
    Integrable.of_mem_Icc 0 8 (measurable_const.mul ((hζ₁.sub hζ₀).pow_const 2)).aemeasurable
      (ae_of_all _ fun x => by
        have h1 := hζ₁I x; have h0 := hζ₀I x
        have hdiff : (ζ₁ x - ζ₀ x) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2, h0.1, h0.2]
        exact ⟨by positivity, by nlinarith [hr.1, hr.2]⟩)
  refine hle.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity),
    uniformCubeMeasure_def, integral_const_mul]

/-- Single-sample KL bound for the grid bump perturbation
`ζ_m(x) = 1/4 + δ * bumpGrid d M m x` against `ζ₀ ≡ 1/4` (`appendix.tex:846-849`). -/
theorem klDiv_jointLaw_bump_le {d M : ℕ} (hM : 1 ≤ M) {α : ℝ≥0} {r δ : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-(α : ℝ)))
    (m : Fin d → Fin M)
    (hηm : Measurable fun x => r * (1 / 4 + δ * bumpGrid d M m x))
    (hηmI : ∀ x, r * (1 / 4 + δ * bumpGrid d M m x) ∈ Set.Icc (0 : ℝ) 1)
    (hη0 : Measurable fun _ : EuclideanSpace ℝ (Fin d) => r * (1 / 4 : ℝ))
    (hη0I : ∀ _ : EuclideanSpace ℝ (Fin d), r * (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (jointLaw d (fun x => r * (1 / 4 + δ * bumpGrid d M m x)) hηm hηmI)
          (jointLaw d (fun _ => r * (1 / 4 : ℝ)) hη0 hη0I) ≤
      ENNReal.ofReal (2 * r * (M : ℝ) ^ (-(2 * (α : ℝ) + (d : ℝ)))) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hδhalf : δ ≤ 1 / 2 := by
    have hpow : (M : ℝ) ^ (-(α : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hMpos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hM1 α.coe_nonneg)
    linarith
  have hζm_meas : Measurable (fun x => 1 / 4 + δ * bumpGrid d M m x) :=
    measurable_const.add (measurable_const.mul (continuous_bumpGrid d M m).measurable)
  have hζmI : ∀ x, 1 / 4 + δ * bumpGrid d M m x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun x =>
    let hb := bumpGrid_mem_Icc d M m x; ⟨by nlinarith [hb.1], by nlinarith [hb.1, hb.2]⟩
  refine (klDiv_jointLaw_le hr hζm_meas measurable_const hζmI
    (fun _ => ⟨le_rfl, by norm_num⟩) hηmI hη0I).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (fun x => (1 / 4 + δ * bumpGrid d M m x - 1 / 4) ^ 2) =
      fun x => δ ^ 2 * (bumpGrid d M m x) ^ 2 by ext x; ring, integral_const_mul]
  have hδsq : δ ^ 2 ≤ (1 / 4 : ℝ) * (M : ℝ) ^ (-(2 * (α : ℝ))) := by
    calc δ ^ 2 ≤ ((1 / 2 : ℝ) * (M : ℝ) ^ (-(α : ℝ))) ^ 2 := by nlinarith
      _ = (1 / 4 : ℝ) * (M : ℝ) ^ (-(2 * (α : ℝ))) := by
        rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (-(α : ℝ))) 2, ← Real.rpow_mul hMpos.le]
        norm_num; congr 2; ring
  have hcomb : (M : ℝ) ^ (-(2 * (α : ℝ))) * (M : ℝ) ^ (-(d : ℝ)) =
      (M : ℝ) ^ (-(2 * (α : ℝ) + (d : ℝ))) := by rw [← Real.rpow_add hMpos]; congr 1; ring
  have h1 := mul_le_mul hδsq (integral_bumpGrid_sq_le hM m)
    (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have h2 : 8 * r * (((1 / 4 : ℝ) * (M : ℝ) ^ (-(2 * (α : ℝ)))) * (M : ℝ) ^ (-(d : ℝ))) =
      2 * r * (M : ℝ) ^ (-(2 * (α : ℝ) + (d : ℝ))) := by rw [← hcomb]; ring
  nlinarith [hr.1]

/-- `n`-sample i.i.d. KL bound for the grid bump perturbation via
`InformationTheory.toReal_klDiv_pi_fin_const` (`appendix.tex:844-849`). -/
theorem klDiv_jointLawIID_bump_le {d M n : ℕ} (hM : 1 ≤ M) {α : ℝ≥0} {r δ : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (-(α : ℝ)))
    (m : Fin d → Fin M)
    (hηm : Measurable fun x => r * (1 / 4 + δ * bumpGrid d M m x))
    (hηmI : ∀ x, r * (1 / 4 + δ * bumpGrid d M m x) ∈ Set.Icc (0 : ℝ) 1)
    (hη0 : Measurable fun _ : EuclideanSpace ℝ (Fin d) => r * (1 / 4 : ℝ))
    (hη0I : ∀ _ : EuclideanSpace ℝ (Fin d), r * (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (jointLawIID d n (fun x => r * (1 / 4 + δ * bumpGrid d M m x)) hηm hηmI)
          (jointLawIID d n (fun _ => r * (1 / 4 : ℝ)) hη0 hη0I) ≤
      ENNReal.ofReal (2 * (n : ℝ) * r * (M : ℝ) ^ (-(2 * (α : ℝ) + (d : ℝ)))) := by
  have hr0 : 0 < r := hr.1
  have h1 := klDiv_jointLaw_bump_le hM hr hδ0 hδ m hηm hηmI hη0 hη0I
  have hpi_fin := klDiv_pi_const_ne_top (ι := Fin n) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
  rw [jointLawIID_def, jointLawIID_def, ← ENNReal.ofReal_toReal hpi_fin, toReal_klDiv_pi_fin_const]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1_real : (klDiv (jointLaw d (fun x => r * (1 / 4 + δ * bumpGrid d M m x)) hηm hηmI)
      (jointLaw d (fun _ => r * (1 / 4 : ℝ)) hη0 hη0I)).toReal ≤
      2 * r * (M : ℝ) ^ (-(2 * (α : ℝ) + (d : ℝ))) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hmul := mul_le_mul_of_nonneg_left h1_real (Nat.cast_nonneg n)
  linarith

end JointLawAndKL

end Papers.arxiv_2107_01777
