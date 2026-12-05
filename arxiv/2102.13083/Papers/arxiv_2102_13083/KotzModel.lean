module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.AdditiveBalancedLoss
public import Papers.arxiv_2102_13083.CompositeBalancedLoss
public import Papers.arxiv_2102_13083.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2102_13083.LossExamples
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Kotz-Type Distribution Illustrations and Closed-Form Dominance Cutoffs

This module formalizes Sections 2.3.4 and 3.2.3 of Hobbad, Marchand, and Ouassou
(`arXiv:2102.13083`), verifying spherical location density membership, non-unimodality for
$2s\nu > d$ and unimodality on $(0, \infty)$ for $2s\nu \le d$, the Gamma law
$\|X - \theta\|^{2s} \sim \mathrm{Gamma}(\nu, r)$, closed-form cutoffs for reflected normal loss
$\rho(t) = 1 - e^{-\alpha t}$ (`s = 1`) and power loss $\ell(t) = t^q$, minimaxity when
$2\nu \le d$, and simultaneous $L^{q/2}$ dominance for $q \in [q_0, 1]$.

## Main declarations

- `Papers.arxiv_2102_13083.kotzDensity`,
  `Papers.arxiv_2102_13083.kotzDensity_normal_eq`,
  `Papers.arxiv_2102_13083.not_antitoneOn_kotzDensity_of_lt`,
  `Papers.arxiv_2102_13083.not_antitoneOn_Ici_kotzDensity_of_lt`,
  `Papers.arxiv_2102_13083.antitoneOn_kotzDensity_of_le`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_kotzDensity`,
  `Papers.arxiv_2102_13083.map_rpow_sq_norm_sub_kotzDensity`.
- `Papers.arxiv_2102_13083.additiveCutoff₂_kotz_one_sub_exp`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_kotz_one_sub_exp`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_baranchik_additiveBalanced_kotz_one_sub_exp`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_kotz_witness`.
- `Papers.arxiv_2102_13083.compositeCutoffLq_kotz`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_kotz_rpow`,
  `Papers.arxiv_2102_13083.weaklyDominatesUnder_compositeBalancedRisk_kotz_rpow`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_kotz_witness`.

## Source correspondence

- `manuscrit.tex`: Section 2.3.4 (lines 360–371),
  Section 3.2.3 (lines 474–480).

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

section KotzModel

/-- Kotz-type radial density profile (``, Section 2.3.4):
$$f(t) = \frac{s \, \Gamma(d/2)}{\pi^{d/2} \, \Gamma(\nu)} r^\nu \, t^{s\nu - d/2} e^{-r t^s}
\, \mathbb{I}_{(0, \infty)}(t).$$ -/
def kotzDensity (d : ℕ) (r s ν t : ℝ) : ℝ :=
  if 0 < t then
    (s * Real.Gamma ((d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν)) * r ^ ν *
      t ^ (s * ν - (d : ℝ) / 2) * Real.exp (-r * t ^ s)
  else 0

lemma kotzDensity_def (d : ℕ) (r s ν t : ℝ) :
    kotzDensity d r s ν t = if 0 < t then
      (s * Real.Gamma ((d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν)) * r ^ ν *
        t ^ (s * ν - (d : ℝ) / 2) * Real.exp (-r * t ^ s)
    else 0 := rfl

@[simp, grind =] lemma kotzDensity_of_pos (d : ℕ) (r s ν : ℝ) {t : ℝ} (ht : 0 < t) :
    kotzDensity d r s ν t =
      (s * Real.Gamma ((d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν)) * r ^ ν *
        t ^ (s * ν - (d : ℝ) / 2) * Real.exp (-r * t ^ s) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp, grind =] lemma kotzDensity_of_nonpos (d : ℕ) (r s ν : ℝ) {t : ℝ} (ht : t ≤ 0) :
    kotzDensity d r s ν t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt

lemma measurable_kotzDensity (d : ℕ) (r s ν : ℝ) : Measurable (kotzDensity d r s ν) := by
  unfold kotzDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem kotzDensity_nonneg (d : ℕ) {r s ν : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) (t : ℝ) :
    0 ≤ kotzDensity d r s ν t := by
  rw [kotzDensity_def]
  split_ifs
  · have hΓ1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ν)
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hΓ2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2)
      positivity
  · exact le_rfl

/-- **Section 2.3.4 normal specialization (`manuscrit.tex` line 367)**: for `r = 1 / 2`, `s = 1`,
and `ν = d / 2` (`d ≥ 1`), `kotzDensity` reduces on `(0, ∞)` to the standard normal radial
profile $(2\pi)^{-d/2} e^{-t/2}$. -/
theorem kotzDensity_normal_eq {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    kotzDensity d (1 / 2) 1 ((d : ℝ) / 2) t =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-t / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  have hΓ : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [kotzDensity_of_pos d (1 / 2) 1 ((d : ℝ) / 2) ht,
    show (1 : ℝ) * ((d : ℝ) / 2) - (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Real.rpow_one,
    show -(1 / 2 : ℝ) * t = -t / 2 by ring,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
    Real.mul_rpow (by norm_num) Real.pi_pos.le, one_div, Real.inv_rpow (by norm_num)]
  field_simp [hΓ, hpi, h2]

/-- **Section 2.3.4 non-unimodality (`manuscrit.tex` line 367)**: for `d ≥ 1` and `r, s, ν > 0`
with `2 * s * ν > d`, `kotzDensity d r s ν` vanishes at `0⁺` while remaining strictly positive
at `1`, so it is not antitone (hence non-unimodal) on `(0, ∞)`. -/
theorem not_antitoneOn_kotzDensity_of_lt {d : ℕ} (hd : 1 ≤ d) {r s ν : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hν : 0 < ν) (hgt : (d : ℝ) < 2 * s * ν) :
    ¬ AntitoneOn (kotzDensity d r s ν) (Set.Ioi 0) := by
  intro hanti
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  have hΓd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have hΓν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  set c : ℝ :=
    (s * Real.Gamma ((d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν)) * r ^ ν
  have hc : 0 < c := by positivity
  have hexp_pos : 0 < s * ν - (d : ℝ) / 2 := by linarith
  have h1_pos : 0 < kotzDensity d r s ν 1 := by
    rw [kotzDensity_of_pos d r s ν zero_lt_one]
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos zero_lt_one _)) (Real.exp_pos _)
  let g : ℝ → ℝ := fun t ↦ c * t ^ (s * ν - (d : ℝ) / 2) * Real.exp (-r * t ^ s)
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_rpow_const hexp_pos.le)).mul
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hs.le)))
  have hg_zero : g 0 = 0 := by simp [g, Real.zero_rpow hexp_pos.ne']
  have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hg_zero ▸ hg_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ g t < kotzDensity d r s ν 1 :=
    Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (htend (Iio_mem_nhds h1_pos))
  obtain ⟨t, ht_mem, hgt_val⟩ := hev.exists
  have hlt : kotzDensity d r s ν t < kotzDensity d r s ν 1 := by
    rwa [kotzDensity_of_pos d r s ν ht_mem.1]
  have hle := hanti ht_mem.1 (mem_Ioi.mpr zero_lt_one) ht_mem.2.le
  linarith

/-- **Section 2.3.4 non-unimodality on `[0, ∞)` (`manuscrit.tex` line 367)**: for `d ≥ 1` and
`r, s, ν > 0` with `2 * s * ν > d`, `kotzDensity d r s ν` is not antitone on `[0, ∞)`. -/
theorem not_antitoneOn_Ici_kotzDensity_of_lt {d : ℕ} (hd : 1 ≤ d) {r s ν : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hν : 0 < ν) (hgt : (d : ℝ) < 2 * s * ν) :
    ¬ AntitoneOn (kotzDensity d r s ν) (Set.Ici 0) :=
  fun h ↦ not_antitoneOn_kotzDensity_of_lt hd hr hs hν hgt (h.mono Set.Ioi_subset_Ici_self)

/-- **Section 2.3.4 unimodality (`manuscrit.tex` line 367)**: for `r, s, ν > 0` with
`2 * s * ν ≤ d`, `kotzDensity d r s ν` is antitone on `(0, ∞)`. -/
theorem antitoneOn_kotzDensity_of_le {d : ℕ} {r s ν : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hν : 0 < ν) (hle : 2 * s * ν ≤ (d : ℝ)) :
    AntitoneOn (kotzDensity d r s ν) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have ht₁' : 0 < t₁ := mem_Ioi.mp ht₁
  have ht₂' : 0 < t₂ := mem_Ioi.mp ht₂
  rw [kotzDensity_of_pos d r s ν ht₁', kotzDensity_of_pos d r s ν ht₂']
  have hΓd : 0 ≤ Real.Gamma ((d : ℝ) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
  have hc : 0 ≤ (s * Real.Gamma ((d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν)) *
      r ^ ν := by
    have hΓν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
    positivity
  have hpow : t₂ ^ (s * ν - (d : ℝ) / 2) ≤ t₁ ^ (s * ν - (d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos ht₁' ht (by linarith)
  have hexp : Real.exp (-r * t₂ ^ s) ≤ Real.exp (-r * t₁ ^ s) := by
    refine Real.exp_le_exp.mpr ?_
    have hs_le : t₁ ^ s ≤ t₂ ^ s := Real.rpow_le_rpow ht₁'.le ht hs.le
    nlinarith
  have hmul := mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_nonneg ht₁'.le _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hc

/-- Exact Jacobian identity: on `(0, ∞)`, `sqNormDensity E (kotzDensity d r s ν) w` equals
`gammaPDFReal ν r (w ^ s) * (s * w ^ (s - 1))`. -/
private lemma sqNormDensity_kotzDensity_eq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (r s ν : ℝ) {w : ℝ}
    (hw : 0 < w) :
    sqNormDensity E (kotzDensity (Module.finrank ℝ E) r s ν) w =
      gammaPDFReal ν r (w ^ s) * (s * w ^ (s - 1)) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr Module.finrank_pos)
  have hΓd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hws : 0 < w ^ s := Real.rpow_pos_of_pos hw s
  rw [sqNormDensity_of_pos hw, kotzDensity_of_pos d r s ν hw,
    TauCeti.Probability.gammaPDFReal_of_nonneg hws.le]
  have hpow1 : (w ^ s) ^ (ν - 1) = w ^ (s * ν - s) := by
    rw [← Real.rpow_mul hw.le]; congr 1; ring
  have hpow2 : w ^ ((d : ℝ) / 2 - 1) * w ^ (s * ν - (d : ℝ) / 2) =
      w ^ (s * ν - s) * w ^ (s - 1) := by
    rw [← Real.rpow_add hw, ← Real.rpow_add hw]; congr 1; ring
  rw [hpow1]
  calc (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) * w ^ ((d : ℝ) / 2 - 1) *
        ((s * Real.Gamma ((d : ℝ) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma ν)) * r ^ ν *
          w ^ (s * ν - (d : ℝ) / 2) * Real.exp (-r * w ^ s))
      = (s * r ^ ν / Real.Gamma ν) * (w ^ ((d : ℝ) / 2 - 1) * w ^ (s * ν - (d : ℝ) / 2)) *
          Real.exp (-(r * w ^ s)) := by
        rw [show -r * w ^ s = -(r * w ^ s) by ring]
        field_simp [hΓd, hpi]
    _ = (s * r ^ ν / Real.Gamma ν) * (w ^ (s * ν - s) * w ^ (s - 1)) *
          Real.exp (-(r * w ^ s)) := by rw [hpow2]
    _ = (r ^ ν / Real.Gamma ν * w ^ (s * ν - s) * Real.exp (-(r * w ^ s))) *
          (s * w ^ (s - 1)) := by ring

/-- Every Kotz density (``) with `r, s, ν > 0` defines a genuine spherical
location probability density on any nontrivial finite-dimensional space `E`. -/
theorem isSphericalLocationDensity_kotzDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial
    E]
    {r s ν : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) :
    IsSphericalLocationDensity (kotzDensity (Module.finrank ℝ E) r s ν) E := by
  set d := Module.finrank ℝ E
  refine ⟨measurable_kotzDensity d r s ν, fun t _ ↦ kotzDensity_nonneg d hr hs hν t, ⟨?_⟩⟩
  rw [sphericalLocationMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [sub_zero]
  have hf_enn : Measurable (fun x : E ↦ ENNReal.ofReal (kotzDensity d r s ν (‖x‖ ^ 2))) :=
    ((measurable_kotzDensity d r s ν).comp (by fun_prop)).ennreal_ofReal
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hf_enn]
  have hΓd : 0 < Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (half_pos (Nat.cast_pos.mpr Module.finrank_pos))
  have hpi : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hray : ∀ u : sphere (0 : E) 1,
      (∫⁻ rad in Set.Ioi (0 : ℝ), ENNReal.ofReal (rad ^ (d - 1)) *
        ENNReal.ofReal (kotzDensity d r s ν (‖rad • (u : E)‖ ^ 2))) =
      ENNReal.ofReal (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) := fun u ↦ by
    have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hcon : (∫⁻ rad in Set.Ioi (0 : ℝ), ENNReal.ofReal (rad ^ (d - 1)) *
          ENNReal.ofReal (kotzDensity d r s ν (‖rad • (u : E)‖ ^ 2))) =
        ∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.Gamma ((d : ℝ) / 2) /
          (2 * Real.pi ^ ((d : ℝ) / 2))) *
          ENNReal.ofReal (gammaPDFReal ν r (w ^ s) * (s * w ^ (s - 1))) := by
      let F : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) *
        ENNReal.ofReal (kotzDensity d r s ν w)
      have hmap_sq := congrArg (fun ν₀ : Measure ℝ ↦ ν₀ Set.univ)
        (TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi F)
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter] at hmap_sq
      have hLHS : (∫⁻ rad in Set.Ioi (0 : ℝ), ENNReal.ofReal (rad ^ (d - 1)) *
            ENNReal.ofReal (kotzDensity d r s ν (‖rad • (u : E)‖ ^ 2))) =
          ∫⁻ rad in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * rad) * F (rad ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun rad (hrad : 0 < rad) ↦ ?_
        have hnr : ‖rad • (u : E)‖ = rad := by
          rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hrad.le]
        rw [hnr]
        have hd1 : 1 ≤ d := Module.finrank_pos
        have hrpow : (2 * rad) * ((1 / 2 : ℝ) * (rad ^ 2) ^ ((d : ℝ) / 2 - 1)) =
            rad ^ (d - 1) := by
          have h1 : (2 * rad) * ((1 / 2 : ℝ) * (rad ^ 2) ^ ((d : ℝ) / 2 - 1)) =
              rad ^ (1 : ℝ) * (rad ^ (2 : ℝ)) ^ ((d : ℝ) / 2 - 1) := by
            rw [Real.rpow_one, Real.rpow_two]; ring
          rw [h1, ← Real.rpow_mul hrad.le, ← Real.rpow_add hrad,
            show (1 : ℝ) + 2 * ((d : ℝ) / 2 - 1) = ((d - 1 : ℕ) : ℝ) by
              rw [Nat.cast_sub hd1]; ring,
            Real.rpow_natCast]
        dsimp [F]
        rw [← ENNReal.ofReal_mul (p := 1 / 2 * (rad ^ 2) ^ ((d : ℝ) / 2 - 1)) (by positivity),
          ← ENNReal.ofReal_mul (p := 2 * rad) (by positivity),
          ← ENNReal.ofReal_mul (p := rad ^ (d - 1)) (by positivity), ← mul_assoc, hrpow]
      rw [hLHS, hmap_sq]
      refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
      dsimp [F]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hdens := sqNormDensity_kotzDensity_eq E r s ν hw
      have hfactor : (1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1) * kotzDensity d r s ν w =
          (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) *
            sqNormDensity E (kotzDensity (Module.finrank ℝ E) r s ν) w := by
        rw [sqNormDensity_of_pos hw]
        change (1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1) * kotzDensity d r s ν w =
          (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) *
            ((Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) * w ^ ((d : ℝ) / 2 - 1) *
              kotzDensity d r s ν w)
        field_simp [hΓd.ne', hpi.ne']
      rw [hfactor, hdens]
    rw [hcon, lintegral_const_mul _ (by fun_prop)]
    have hmap_rpow : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun w : ℝ ↦
        ENNReal.ofReal (s * w ^ (s - 1)) * ENNReal.ofReal (gammaPDFReal ν r (w ^ s))).map
        (fun w : ℝ ↦ w ^ s) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          fun u : ℝ ↦ ENNReal.ofReal (gammaPDFReal ν r u) := by
      have himg : (fun w : ℝ ↦ w ^ s) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; constructor
        · rintro ⟨w, hw, rfl⟩; exact Real.rpow_pos_of_pos hw s
        · intro hu; refine ⟨u ^ s⁻¹, Real.rpow_pos_of_pos hu _, ?_⟩
          dsimp only; rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
      have hinj : InjOn (fun w : ℝ ↦ w ^ s) (Set.Ioi 0) := fun w₁ hw₁ w₂ hw₂ h ↦ by
        have h' := congrArg (· ^ s⁻¹) h
        dsimp only at h'
        rwa [← Real.rpow_mul (mem_Ioi.mp hw₁).le, ← Real.rpow_mul (mem_Ioi.mp hw₂).le,
          mul_inv_cancel₀ hs.ne', Real.rpow_one, Real.rpow_one] at h'
      have hderiv : ∀ w ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ s)
          (s * w ^ (s - 1)) (Set.Ioi 0) w := fun w hw ↦
        (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hw).ne')).hasDerivWithinAt
      have hwt : (fun w : ℝ ↦
          ENNReal.ofReal (s * w ^ (s - 1)) * ENNReal.ofReal (gammaPDFReal ν r (w ^ s))) =ᵐ[
          volume.restrict (Set.Ioi 0)]
          fun w ↦ ENNReal.ofReal |s * w ^ (s - 1)| * ENNReal.ofReal (gammaPDFReal ν r (w ^ s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        rw [abs_of_pos (mul_pos hs (Real.rpow_pos_of_pos hw _))]
      rw [withDensity_congr_ae hwt]
      have hmt := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
        (φ := fun w : ℝ ↦ w ^ s) (φ' := fun w : ℝ ↦ s * w ^ (s - 1))
        (f := fun u : ℝ ↦ ENNReal.ofReal (gammaPDFReal ν r u)) measurableSet_Ioi hderiv hinj
      simpa only [himg] using hmt
    have hgamma_univ : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        fun u : ℝ ↦ ENNReal.ofReal (gammaPDFReal ν r u)) Set.univ = 1 := by
      have : IsProbabilityMeasure (gammaMeasure ν r) :=
        ProbabilityTheory.isProbabilityMeasure_gammaMeasure hν hr
      have hgm : gammaMeasure ν r Set.univ = 1 := measure_univ
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi] at hgm
      exact hgm
    have hlint_one : (∫⁻ w in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal ν r (w ^ s) *
        (s * w ^ (s - 1)))) = 1 := by
      have hmap_univ := congrArg (· Set.univ) hmap_rpow
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hgamma_univ] at hmap_univ
      rw [← hmap_univ]
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      rw [mul_comm (gammaPDFReal ν r (w ^ s)),
        ← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.rpow_nonneg hw.le _))]
    rw [hlint_one, mul_one]
  rw [lintegral_congr hray, lintegral_const, TauCeti.toSphere_volume_apply_univ,
    ← ENNReal.ofReal_mul (by positivity)]
  have h1 : (Real.Gamma ((d : ℝ) / 2) / (2 * Real.pi ^ ((d : ℝ) / 2))) *
      (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) = 1 := by
    field_simp [hΓd.ne', hpi.ne']
  rw [h1, ENNReal.ofReal_one]

/-- Under a Kotz-type model (``), $W^s = \|X - \theta\|^{2s}$ has the exact
`Gamma(ν, r)` distribution (`gammaMeasure ν r`), Section 2.3.4 line 368. -/
theorem map_rpow_sq_norm_sub_kotzDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial
    E]
    {r s ν : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) (θ : E) :
    (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) θ).map
        (fun x : E ↦ (‖x - θ‖ ^ 2) ^ s) =
      gammaMeasure ν r := by
  set d := Module.finrank ℝ E
  have hf := isSphericalLocationDensity_kotzDensity (E := E) hr hs hν
  have hcomp : (fun x : E ↦ (‖x - θ‖ ^ 2) ^ s) = (fun w : ℝ ↦ w ^ s) ∘ (fun x : E ↦ ‖x - θ‖ ^ 2) :=
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sq_norm_sub_sphericalLocationMeasure hf θ]
  have hind : (fun w : ℝ ↦ ENNReal.ofReal (sqNormDensity E (kotzDensity d r s ν) w)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun w ↦ ENNReal.ofReal (s * w ^ (s - 1)) * ENNReal.ofReal (gammaPDFReal ν r (w ^ s))) := by
    ext w
    by_cases hw : 0 < w
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hw), sqNormDensity_kotzDensity_eq E r s ν hw,
        mul_comm, ← ENNReal.ofReal_mul (mul_nonneg hs.le (Real.rpow_nonneg hw.le _))]
    · rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hw), sqNormDensity_of_nonpos (not_lt.mp hw),
        ENNReal.ofReal_zero]
  have himg : (fun w : ℝ ↦ w ^ s) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; constructor
    · rintro ⟨w, hw, rfl⟩; exact Real.rpow_pos_of_pos hw s
    · intro hu; refine ⟨u ^ s⁻¹, Real.rpow_pos_of_pos hu _, ?_⟩
      dsimp only; rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hinj : InjOn (fun w : ℝ ↦ w ^ s) (Set.Ioi 0) := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have h' := congrArg (· ^ s⁻¹) h
    dsimp only at h'
    rwa [← Real.rpow_mul (mem_Ioi.mp hw₁).le, ← Real.rpow_mul (mem_Ioi.mp hw₂).le,
      mul_inv_cancel₀ hs.ne', Real.rpow_one, Real.rpow_one] at h'
  have hderiv : ∀ w ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ s)
      (s * w ^ (s - 1)) (Set.Ioi 0) w := fun w hw ↦
    (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hw).ne')).hasDerivWithinAt
  have hwt : (fun w : ℝ ↦
      ENNReal.ofReal (s * w ^ (s - 1)) * ENNReal.ofReal (gammaPDFReal ν r (w ^ s))) =ᵐ[
      volume.restrict (Set.Ioi 0)]
      fun w ↦ ENNReal.ofReal |s * w ^ (s - 1)| * ENNReal.ofReal (gammaPDFReal ν r (w ^ s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [abs_of_pos (mul_pos hs (Real.rpow_pos_of_pos hw _))]
  rw [hind, withDensity_indicator measurableSet_Ioi, withDensity_congr_ae hwt]
  have hmt := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
    (φ := fun w : ℝ ↦ w ^ s) (φ' := fun w : ℝ ↦ s * w ^ (s - 1))
    (f := fun u : ℝ ↦ ENNReal.ofReal (gammaPDFReal ν r u)) measurableSet_Ioi hderiv hinj
  rw [himg] at hmt
  rw [hmt, TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
  rfl

theorem integrable_rpow_sq_norm_kotzDensity_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial
    E]
    {r s ν p : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ p)
        (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) ↔
      0 < p / s + ν := by
  have hlaw : (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)).map
      (fun x : E ↦ (‖x‖ ^ 2) ^ s) = gammaMeasure ν r := by
    simpa only [sub_zero] using map_rpow_sq_norm_sub_kotzDensity hr hs hν (0 : E)
  have heq : (fun x : E ↦ (‖x‖ ^ 2) ^ p) =ᵐ[sphericalLocationMeasure
      (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)]
      (fun x : E ↦ ((‖x‖ ^ 2) ^ s) ^ (p / s)) := by
    filter_upwards [ae_ne_zero_sphericalLocationMeasure _ (0 : E)] with x _
    rw [← Real.rpow_mul (sq_nonneg _), mul_div_cancel₀ _ hs.ne']
  rw [integrable_congr heq]
  have hcomp : (fun x : E ↦ ((‖x‖ ^ 2) ^ s) ^ (p / s)) =
      (fun u : ℝ ↦ u ^ (p / s)) ∘ (fun x : E ↦ (‖x‖ ^ 2) ^ s) := rfl
  rw [hcomp, ← integrable_map_measure (by fun_prop) (by fun_prop), hlaw,
    TauCeti.Probability.integrable_rpow_gammaMeasure_iff hν hr]
  constructor <;> intro h <;> linarith

theorem integral_rpow_sq_norm_kotzDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial
    E]
    {r s ν p : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) (hp : 0 < p / s + ν) :
    (∫ x : E, (‖x‖ ^ 2) ^ p
        ∂sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) =
      r ^ (-(p / s)) * Real.Gamma (p / s + ν) / Real.Gamma ν := by
  have hlaw : (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)).map
      (fun x : E ↦ (‖x‖ ^ 2) ^ s) = gammaMeasure ν r := by
    simpa only [sub_zero] using map_rpow_sq_norm_sub_kotzDensity hr hs hν (0 : E)
  have heq : (fun x : E ↦ (‖x‖ ^ 2) ^ p) =ᵐ[sphericalLocationMeasure
      (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)]
      (fun x : E ↦ ((‖x‖ ^ 2) ^ s) ^ (p / s)) := by
    filter_upwards [ae_ne_zero_sphericalLocationMeasure _ (0 : E)] with x _
    rw [← Real.rpow_mul (sq_nonneg _), mul_div_cancel₀ _ hs.ne']
  rw [integral_congr_ae heq]
  change (∫ x : E, (fun u : ℝ ↦ u ^ (p / s)) ((‖x‖ ^ 2) ^ s)
      ∂sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) = _
  rw [← integral_map (by fun_prop)
      (by fun_prop : Measurable fun u : ℝ ↦ u ^ (p / s)).aestronglyMeasurable,
    hlaw, TauCeti.Probability.integral_rpow_gammaMeasure hν hr (by linarith : -ν < p / s),
    add_comm ν (p / s)]

/-- **Section 2.3.4 closed-form cutoff (`manuscrit.tex` line 369)**: for `s = 1`, `ν > 1`, `r > 0`,
and reflected normal loss $\rho(t) = 1 - e^{-\alpha t}$ ($\alpha > 0$) on `E` (`[Nontrivial E]`),
$$a_0 = \frac{2(\nu - 1)(1 - 2/d) / (r + \alpha)}{\omega (1 + \alpha/r)^\nu + (1 - \omega)}.$$ -/
theorem additiveCutoff₂_kotz_one_sub_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial
    E]
    (ω : ℝ) {r ν α : ℝ} (hr : 0 < r) (hν : 1 < ν) (hα : 0 < α) :
    additiveCutoff₂ ω (kotzDensity (Module.finrank ℝ E) r 1 ν)
        (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) E =
      2 * (ν - 1) * (1 - 2 / (Module.finrank ℝ E : ℝ)) / (r + α) /
        (ω * (1 + α / r) ^ ν + (1 - ω)) := by
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hlaw : (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)).map
      (fun x : E ↦ ‖x‖ ^ 2) = gammaMeasure ν r := by
    simpa only [sub_zero, Real.rpow_one] using map_rpow_sq_norm_sub_kotzDensity hr one_pos hν_pos (0
    : E)
  have hderiv_at : ∀ t : ℝ, deriv (fun u : ℝ ↦ 1 - Real.exp (-(α * u))) t =
      α * Real.exp (-(α * t)) := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(α * x)) (-α) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) t := by
        simpa using (hasDerivAt_id t).const_mul (-α)
      convert h1 using 1; ext x; ring
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).congr_deriv
      (by ring : (0 : ℝ) - Real.exp (-(α * t)) * -α = α * Real.exp (-(α * t)))
    exact h2.deriv
  have hdw0 : derivWithin (fun u : ℝ ↦ 1 - Real.exp (-(α * u))) (Set.Ici 0) 0 = α := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(α * x)) (-α) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-α)
      convert h1 using 1; ext x; ring
    have hd : HasDerivWithinAt (fun u : ℝ ↦ 1 - Real.exp (-(α * u)))
        ((0 : ℝ) - Real.exp (-(α * 0)) * -α) (Set.Ici 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hlin.exp).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0)]; simp
  have hK : additiveTiltingNormConst E (kotzDensity (Module.finrank ℝ E) r 1 ν)
      (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) = α * (1 + α / r) ^ (-ν) := by
    rw [additiveTiltingNormConst_eq_integral_deriv]
    simp_rw [hderiv_at, show ∀ w : ℝ, -(α * w) = -α * w from fun w ↦ (neg_mul α w).symm]
    rw [integral_const_mul]
    change α * ∫ x : E, (fun w : ℝ ↦ Real.exp (-α * w)) (‖x‖ ^ 2)
        ∂sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E) = _
    rw [← integral_map (φ := fun x : E ↦ ‖x‖ ^ 2) (f := fun w : ℝ ↦ Real.exp (-α * w))
      (by fun_prop) (by fun_prop), hlaw]
    have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hν_pos hr (t := -α) (by linarith)
    rw [ProbabilityTheory.mgf] at hmgf
    simp only [id_eq] at hmgf
    rw [hmgf, show 1 - -α / r = 1 + α / r by ring]
  have hI : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator
        (deriv (fun t : ℝ ↦ 1 - Real.exp (-(α * t)))) (‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)) =
      α * ((r + α) / (ν - 1)) * (1 + α / r) ^ (-ν) := by
    have hcongr : (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator
          (deriv (fun t : ℝ ↦ 1 - Real.exp (-(α * t)))) (‖x‖ ^ 2) / ‖x‖ ^ 2) =ᵐ[
          sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)]
        fun x : E ↦ (fun w : ℝ ↦ α * (w⁻¹ * Real.exp (-(α * w)))) (‖x‖ ^ 2) := by
      filter_upwards [ae_ne_zero_sphericalLocationMeasure _ (0 : E)] with x hx
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      rw [Set.indicator_of_mem hsq, hderiv_at, div_eq_mul_inv]; ring
    rw [integral_congr_ae hcongr,
      ← integral_map (φ := fun x : E ↦ ‖x‖ ^ 2)
        (f := fun w : ℝ ↦ α * (w⁻¹ * Real.exp (-(α * w)))) (by fun_prop) (by fun_prop),
      hlaw, integral_const_mul, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hν_pos hr]
    simp only [smul_eq_mul]
    have hint_eq : (∫ w in Set.Ioi (0 : ℝ), (r ^ ν / Real.Gamma ν * w ^ (ν - 1) *
          Real.exp (-(r * w))) * (w⁻¹ * Real.exp (-(α * w)))) =
        (r ^ ν / Real.Gamma ν) * ∫ w in Set.Ioi (0 : ℝ), w ^ ((ν - 1) - 1) *
          Real.exp (-((r + α) * w)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hwp : w ^ ((ν - 1) - 1) = w ^ (ν - 1) * w⁻¹ := by
        rw [Real.rpow_sub_one hw.ne', div_eq_mul_inv]
      have hexp : Real.exp (-(r * w)) * Real.exp (-(α * w)) = Real.exp (-((r + α) * w)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hwp, ← hexp]; ring
    have hΓν : Real.Gamma ν = (ν - 1) * Real.Gamma (ν - 1) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by ring]
      exact Real.Gamma_add_one (by linarith : ν - 1 ≠ 0)
    rw [hint_eq, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by linarith), hΓν]
    have hΓ : Real.Gamma (ν - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hadd_pos : 0 < r + α := by linarith
    have hdiv_rpow : 1 + α / r = (r + α) / r := by field_simp [hr.ne']
    rw [hdiv_rpow, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      Real.div_rpow hr.le hadd_pos.le, one_div, Real.inv_rpow hadd_pos.le,
      Real.rpow_sub_one hadd_pos.ne']
    field_simp [hr.ne', hadd_pos.ne', hΓ, (by linarith : ν - 1 ≠ 0),
      (Real.rpow_pos_of_pos hadd_pos ν).ne', (Real.rpow_pos_of_pos hr ν).ne']
  rw [additiveCutoff₂_def]
  dsimp only
  rw [hK, hdw0, hI]
  have h1r_pos : 0 < 1 + α / r := by positivity
  have hp_pos : (1 + α / r) ^ ν ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
  have hpow_neg_eq : (1 + α / r) ^ (-ν) = ((1 + α / r) ^ ν)⁻¹ := Real.rpow_neg h1r_pos.le ν
  have h_d_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have h_num1 : 1 - 2 / (Module.finrank ℝ E : ℝ) =
      ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ) := by
    field_simp [h_d_ne]
  rw [h_num1, hpow_neg_eq]
  set P := (1 + α / r) ^ ν
  have hP : P ≠ 0 := hp_pos
  have hden_iff : ω * α + α * P⁻¹ * (1 - ω) = 0 ↔ ω * P + (1 - ω) = 0 := by
    have h_eq : ω * α + α * P⁻¹ * (1 - ω) = (α * P⁻¹) * (ω * P + (1 - ω)) := by
      field_simp [hP]
    rw [h_eq, mul_eq_zero]
    simp [hα.ne', hP]
  by_cases hden : ω * P + (1 - ω) = 0
  · have hden0 := hden_iff.mpr hden
    simp [hden, hden0]
  · have hden0 : ω * α + α * P⁻¹ * (1 - ω) ≠ 0 := mt hden_iff.mp hden
    field_simp [hα.ne', (by linarith : ν - 1 ≠ 0), (by linarith : r + α ≠ 0),
      hP, h_d_ne, hden, hden0]

/-- **Section 2.3.4 Baranchik dominance under reflected normal loss (`manuscrit.tex` line 369)**:
for a Kotz-type model with `s = 1`, `r > 0`, `ν > 1`, dimension `4 ≤ Module.finrank ℝ E`, weight
`ω ∈ [0, 1)`, reflected normal loss $\rho(t) = 1 - e^{-\alpha t}$ ($\alpha > 0$), Baranchik
weight `s`, and `0 < a < additiveCutoff₂ ω (kotzDensity d r 1 ν) ρ E`, the Baranchik estimator
`baranchikEstimator ω a s` strictly dominates `id` under `additiveBalancedRisk`. -/
theorem dominatesUnder_additiveBalancedRisk_kotz_one_sub_exp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω r ν α : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hr : 0 < r)
    (hν : 1 < ν) (hα : 0 < α) {s : ℝ → ℝ} (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < additiveCutoff₂ ω (kotzDensity (Module.finrank ℝ E) r 1 ν)
      (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) E) :
    DominatesUnder
      (additiveBalancedRisk ω (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) id id
        (sphericalLocationMeasure (E := E) (kotzDensity (Module.finrank ℝ E) r 1 ν)))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hf := isSphericalLocationDensity_kotzDensity (E := E) hr one_pos hν_pos
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)) := by
    simpa only [Real.rpow_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := 1) hr one_pos hν_pos).mpr
        (by linarith)
  have hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)) := by
    simpa only [Real.rpow_neg_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := -1) hr one_pos hν_pos).mpr
        (by linarith)
  have hρ := isAdditiveLossFn_one_sub_exp hα
  exact dominatesUnder_additiveBalancedRisk_baranchik_id_of_lt_cutoff₂ hd hω hf hnorm_sq
    hinv_norm_sq hρ hs ha_pos ha_lt

/-- **Section 2.3.4 minimaxity under reflected normal loss**: when `4 ≤ Module.finrank ℝ E`,
`ω ∈ [0, 1)`, `r > 0`, `1 < ν`, `2 * ν ≤ Module.finrank ℝ E` (so `kotzDensity d r 1 ν` is
antitone on `(0, ∞)`), `α > 0`, `IsBaranchikWeight s`, and
`0 < a ≤ additiveCutoff₂ ω (kotzDensity d r 1 ν) (fun t ↦ 1 - exp (-(α * t))) E`,
`baranchikEstimator ω a s` is minimax among `AdditiveBalancedIntegrable` estimators. -/
theorem isMinimaxDetEstimator_baranchik_additiveBalanced_kotz_one_sub_exp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) {ω r ν α : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hr : 0 < r) (hν : 1 < ν)
    (hνd : 2 * ν ≤ (Module.finrank ℝ E : ℝ)) (hα : 0 < α) {s : ℝ → ℝ}
    (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ additiveCutoff₂ ω (kotzDensity (Module.finrank ℝ E) r 1 ν)
      (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) E) :
    IsMinimaxDetEstimator
      (additiveBalancedRisk ω (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) id id
        (sphericalLocationMeasure (E := E) (kotzDensity (Module.finrank ℝ E) r 1 ν)))
      (AdditiveBalancedIntegrable ω (fun t : ℝ ↦ 1 - Real.exp (-(α * t))) id id
        (sphericalLocationMeasure (E := E) (kotzDensity (Module.finrank ℝ E) r 1 ν)))
      (baranchikEstimator ω a s) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hν_pos : 0 < ν := zero_lt_one.trans hν
  have hf := isSphericalLocationDensity_kotzDensity (E := E) hr one_pos hν_pos
  have hf_anti := antitoneOn_kotzDensity_of_le (d := Module.finrank ℝ E) hr one_pos hν_pos
    (by linarith)
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)) := by
    simpa only [Real.rpow_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := 1) hr one_pos hν_pos).mpr
        (by linarith)
  have hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r 1 ν) (0 : E)) := by
    simpa only [Real.rpow_neg_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := -1) hr one_pos hν_pos).mpr
        (by linarith)
  have hρ := isAdditiveLossFn_one_sub_exp hα
  rw [← additiveCutoff₁_eq_additiveCutoff₂ ω hf hρ hinv_norm_sq] at ha_le
  exact isMinimaxDetEstimator_baranchik_additiveBalanced_of_antitoneOn_Ioi hd hω hf hf_anti
    hnorm_sq hinv_norm_sq hρ hs ha_pos ha_le

/-- Unconditional joint-hypothesis witness instantiating
`dominatesUnder_additiveBalancedRisk_kotz_one_sub_exp` on `EuclideanSpace ℝ (Fin 4)` with
`r = 1`, `s_kotz = 1`, `ν = 2`, `α = 1`, `ω = 1 / 2`, `s = fun _ ↦ 1`, and `a = 1 / 10 < 1 / 5`. -/
theorem dominatesUnder_additiveBalancedRisk_kotz_witness :
    DominatesUnder
      (additiveBalancedRisk (1 / 2 : ℝ) (fun t : ℝ ↦ 1 - Real.exp (-t)) id id
        (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 4)) (kotzDensity 4 1 1 2)))
      (baranchikEstimator (1 / 2 : ℝ) (1 / 10 : ℝ) (fun _ : ℝ ↦ (1 : ℝ))) id := by
  have hd : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin]
  have hω : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr : (0 : ℝ) < 1 := zero_lt_one
  have hν : (1 : ℝ) < 2 := by norm_num
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hs : IsBaranchikWeight (fun _ : ℝ ↦ (1 : ℝ)) := isBaranchikWeight_const_one
  have ha_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have ha_lt : (1 / 10 : ℝ) < additiveCutoff₂ (1 / 2)
      (kotzDensity (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) 1 1 2)
      (fun t : ℝ ↦ 1 - Real.exp (-((1 : ℝ) * t))) (EuclideanSpace ℝ (Fin 4)) := by
    rw [additiveCutoff₂_kotz_one_sub_exp (1 / 2) hr hν hα, finrank_euclideanSpace_fin]
    norm_num
  have hdom := dominatesUnder_additiveBalancedRisk_kotz_one_sub_exp
    (E := EuclideanSpace ℝ (Fin 4)) hd hω hr hν hα hs ha_pos ha_lt
  simpa only [finrank_euclideanSpace_fin, one_mul] using hdom

/-- **Section 3.2.3 closed-form $L^{q/2}$ cutoff (`manuscrit.tex` line 479)**: for a Kotz model
with parameters `r, s, ν > 0` and `(q - 2) / s + ν > 0` (`q > 0`),
$$a_0 = \frac{2(d - 2)}{d} \frac{\Gamma\bigl(\frac{q - 1}{s} + \nu\bigr)}
{\Gamma\bigl(\frac{q - 2}{s} + \nu\bigr)} r^{-1/s}.$$ -/
theorem compositeCutoffLq_kotz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {r s ν q : ℝ} (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) (hq : 0 < (q - 2) / s + ν) :
    compositeCutoffLq (kotzDensity (Module.finrank ℝ E) r s ν) E q =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
        (Real.Gamma ((q - 1) / s + ν) / Real.Gamma ((q - 2) / s + ν)) * r ^ (-s⁻¹) := by
  have h1 : 0 < (q - 1) / s + ν := by
    have : (q - 2) / s < (q - 1) / s := by gcongr; norm_num
    linarith
  have hI1 := integral_rpow_sq_norm_kotzDensity (E := E) hr hs hν h1
  have hI2 := integral_rpow_sq_norm_kotzDensity (E := E) hr hs hν hq
  rw [compositeCutoffLq_def, hI1, hI2]
  have hΓ1 : Real.Gamma ((q - 1) / s + ν) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hΓ2 : Real.Gamma ((q - 2) / s + ν) ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hΓν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hr_pow : r ^ (-((q - 1) / s)) / r ^ (-((q - 2) / s)) = r ^ (-s⁻¹) := by
    rw [← Real.rpow_sub hr]
    congr 1; field_simp [hs.ne']; ring
  calc 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
        (r ^ (-((q - 1) / s)) * Real.Gamma ((q - 1) / s + ν) / Real.Gamma ν) /
        (r ^ (-((q - 2) / s)) * Real.Gamma ((q - 2) / s + ν) / Real.Gamma ν)
      = 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
          (Real.Gamma ((q - 1) / s + ν) / Real.Gamma ((q - 2) / s + ν)) *
          (r ^ (-((q - 1) / s)) / r ^ (-((q - 2) / s))) := by
        field_simp [hΓ1, hΓ2, hΓν, (Real.rpow_pos_of_pos hr _).ne']
    _ = 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
          (Real.Gamma ((q - 1) / s + ν) / Real.Gamma ((q - 2) / s + ν)) * r ^ (-s⁻¹) := by
        rw [hr_pow]

/-- **Section 3.2.3 simultaneous $L^{q/2}$ dominance (`manuscrit.tex` lines 477–480)**: for
`4 ≤ Module.finrank ℝ E`, `ω ∈ [0, 1)`, `0 < q₀ ≤ 1`, Kotz parameters `r, s, ν > 0` satisfying
`(q₀ - 2) / s + ν > 0`, Baranchik weight `sw`, and
`0 < a < 2 * ((d - 2) / d) * (Γ((q₀ - 1)/s + ν) / Γ((q₀ - 2)/s + ν)) * r ^ (-s⁻¹)`,
`baranchikEstimator ω a sw` strictly dominates `id` simultaneously across all $L^{q/2}$ power
losses $\ell(t) = t^q$ with $q \in [q_0, 1]$. -/
theorem dominatesUnder_compositeBalancedRisk_kotz_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ r s ν : ℝ} {sw : ℝ → ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) (hq : 0 < (q₀ - 2) / s + ν)
    (hs_wt : IsBaranchikWeight sw) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
      (Real.Gamma ((q₀ - 1) / s + ν) / Real.Gamma ((q₀ - 2) / s + ν)) * r ^ (-s⁻¹)) :
    ∀ q ∈ Set.Icc q₀ 1,
      DominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := E) (kotzDensity (Module.finrank ℝ E) r s ν)))
        (baranchikEstimator ω a sw) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hf := isSphericalLocationDensity_kotzDensity (E := E) hr hs hν
  have h1 : 0 < 1 / s + ν := by
    have : (q₀ - 2) / s < 1 / s := by gcongr; linarith
    linarith
  have hm1 : 0 < (-1 : ℝ) / s + ν := by
    have : (q₀ - 2) / s ≤ (-1 : ℝ) / s := by gcongr; linarith
    linarith
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) := by
    simpa only [Real.rpow_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := 1) hr hs hν).mpr h1
  have hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) := by
    simpa only [Real.rpow_neg_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := -1) hr hs hν).mpr hm1
  rw [← compositeCutoffLq_kotz (E := E) hr hs hν hq] at ha_lt
  exact simultaneous_dominatesUnder_compositeBalancedRisk_rpow hd hω hq₀ hq₀1 hf hnorm_sq
    hinv_norm_sq hs_wt ha_pos ha_lt

/-- Boundary weak simultaneous $L^{q/2}$ dominance for Kotz models
(`manuscrit.tex` lines 477–480). -/
theorem weaklyDominatesUnder_compositeBalancedRisk_kotz_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ r s ν : ℝ} {sw : ℝ → ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀) (hq₀1 : q₀ ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hν : 0 < ν) (hq : 0 < (q₀ - 2) / s + ν)
    (hs_wt : IsBaranchikWeight sw) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
      (Real.Gamma ((q₀ - 1) / s + ν) / Real.Gamma ((q₀ - 2) / s + ν)) * r ^ (-s⁻¹)) :
    ∀ q ∈ Set.Icc q₀ 1,
      WeaklyDominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := E) (kotzDensity (Module.finrank ℝ E) r s ν)))
        (baranchikEstimator ω a sw) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hf := isSphericalLocationDensity_kotzDensity (E := E) hr hs hν
  have h1 : 0 < 1 / s + ν := by
    have : (q₀ - 2) / s < 1 / s := by gcongr; linarith
    linarith
  have hm1 : 0 < (-1 : ℝ) / s + ν := by
    have : (q₀ - 2) / s ≤ (-1 : ℝ) / s := by gcongr; linarith
    linarith
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) := by
    simpa only [Real.rpow_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := 1) hr hs hν).mpr h1
  have hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure (kotzDensity (Module.finrank ℝ E) r s ν) (0 : E)) := by
    simpa only [Real.rpow_neg_one] using
      (integrable_rpow_sq_norm_kotzDensity_iff (E := E) (p := -1) hr hs hν).mpr hm1
  rw [← compositeCutoffLq_kotz (E := E) hr hs hν hq] at ha_le
  exact simultaneous_weaklyDominatesUnder_compositeBalancedRisk_rpow hd hω hq₀ hq₀1 hf hnorm_sq
    hinv_norm_sq hs_wt ha_pos ha_le

/-- Unconditional joint-hypothesis witness instantiating
`dominatesUnder_compositeBalancedRisk_kotz_rpow` on `EuclideanSpace ℝ (Fin 4)` with
`ω = 1 / 2`, `q₀ = 1 / 2`, `r = 1`, `s = 1`, `ν = 3`, `sw = fun _ ↦ 1`, and `a = 1 < 3 / 2`. -/
theorem dominatesUnder_compositeBalancedRisk_kotz_witness :
    ∀ q ∈ Set.Icc (1 / 2 : ℝ) 1,
      DominatesUnder
        (compositeBalancedRisk (1 / 2 : ℝ) (fun t : ℝ ↦ t ^ q) id id
          (sphericalLocationMeasure (E := EuclideanSpace ℝ (Fin 4)) (kotzDensity 4 1 1 3)))
        (baranchikEstimator (1 / 2 : ℝ) (1 : ℝ) (fun _ : ℝ ↦ (1 : ℝ))) id := by
  have hd : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin]
  have hω : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hq₀1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hr : (0 : ℝ) < 1 := zero_lt_one
  have hs : (0 : ℝ) < 1 := zero_lt_one
  have hν : (0 : ℝ) < 3 := by norm_num
  have hq : 0 < (1 / 2 - 2 : ℝ) / 1 + 3 := by norm_num
  have hs_wt : IsBaranchikWeight (fun _ : ℝ ↦ (1 : ℝ)) := isBaranchikWeight_const_one
  have ha_pos : (0 : ℝ) < 1 := zero_lt_one
  have ha_lt : (1 : ℝ) < 2 * (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) - 2) /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ)) *
      (Real.Gamma (((1 / 2 : ℝ) - 1) / 1 + 3) /
        Real.Gamma (((1 / 2 : ℝ) - 2) / 1 + 3)) * (1 : ℝ) ^ (-(1 : ℝ)⁻¹) := by
    rw [finrank_euclideanSpace_fin, Real.one_rpow]
    have hG : Real.Gamma (((1 / 2 : ℝ) - 1) / 1 + 3) =
        (3 / 2 : ℝ) * Real.Gamma (((1 / 2 : ℝ) - 2) / 1 + 3) := by
      have harg : (((1 / 2 : ℝ) - 1) / 1 + 3) = (((1 / 2 : ℝ) - 2) / 1 + 3) + 1 := by norm_num
      have harg_val : ((1 / 2 : ℝ) - 2) / 1 + 3 = 3 / 2 := by norm_num
      rw [harg, Real.Gamma_add_one (by norm_num), harg_val]
    have hG_ne : Real.Gamma (((1 / 2 : ℝ) - 2) / 1 + 3) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [hG, mul_div_cancel_right₀ _ hG_ne]
    norm_num
  have hdom := dominatesUnder_compositeBalancedRisk_kotz_rpow
    (E := EuclideanSpace ℝ (Fin 4)) hd hω hq₀ hq₀1 hr hs hν hq hs_wt ha_pos ha_lt
  simpa only [finrank_euclideanSpace_fin] using hdom

end KotzModel

end Papers.arxiv_2102_13083
