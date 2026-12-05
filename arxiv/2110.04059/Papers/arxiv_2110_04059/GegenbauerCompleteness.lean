module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_04059.ExceptionalGegenbauer

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Polynomial

/-!
# $L^2$-Completeness Transfer and Isospectral Eigenfamily Stability

Formalizes the completeness and spectral-stability core of Section 4.3 (`\label{subsec:CDTGeg}`,
lines 1839–2026) of `arxiv-xgegen.tex`
(`arXiv:2110.04059v1`) under standard Lean axioms.

## Main declarations

* **Normalized eigenfunctions**:
  - `normalizedEigenPoly`, `normalizedEigenPoly_def`, `continuousOn_normalizedEigenPoly`,
    `normalizedEigenPoly_mul_self`.
* **Confluent Darboux identities for normalized eigenfunctions**:
  - `sqrt_gegenbauerWeight_cdt_eq`, `normalizedEigenPoly_cdt_eq`,
    `normalizedEigenPoly_cdt_self_eq` (`\label{eq:trhomm}`–`\label{eq:tpim}`).
* **$L^2$-completeness transfer**:
  - `isComplete_gegenbauerMeasure_cdt`, proved via Fubini's theorem and
    an integrating-factor ODE argument on `[-1, 1]`.
* **Isospectral eigenfamily stability**:
  - `isExceptionalGegenbauerEigenFamily_of_isospectral`, transferring degree injectivity and
    finite codimension across isospectral transformations.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2110_04059

/-! ### Private Helpers -/

private lemma half_le_of_isPosHalfInt {α : ℝ} (hα : IsPosHalfInt α) : 1 / 2 ≤ α := by
  obtain ⟨k, rfl⟩ := isPosHalfInt_iff.mp hα
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma continuousOn_gegenbauerWeight {α : ℝ} (hα : 1 / 2 ≤ α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) :
    ContinuousOn (gegenbauerWeight α τ) (Set.Icc (-1 : ℝ) 1) := by
  have hfun : gegenbauerWeight α τ =
      fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1 / 2) / (τ.eval z) ^ 2 :=
    funext (gegenbauerWeight_def α τ)
  rw [hfun]
  have hnum : ContinuousOn (fun z : ℝ ↦ (1 - z ^ 2) ^ (α - 1 / 2)) (Set.Icc (-1 : ℝ) 1) := by
    rcases eq_or_lt_of_le hα with rfl | hlt
    · have h0 : (fun z : ℝ ↦ (1 - z ^ 2) ^ ((1 / 2 : ℝ) - 1 / 2)) = fun _ ↦ (1 : ℝ) := by
        ext z; simp
      rw [h0]
      exact continuousOn_const
    · exact ((continuous_const.sub (continuous_pow 2)).rpow_const
        fun _ ↦ Or.inr (by linarith)).continuousOn
  exact hnum.div (τ.continuous.continuousOn.pow 2) fun z hz ↦ pow_ne_zero 2 (hτ z hz)

private lemma ae_gegenbauerMeasure_iff_ae_Ioc {α : ℝ} {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) {p : ℝ → Prop} :
    (∀ᵐ z ∂(gegenbauerMeasure α τ), p z) ↔
      ∀ᵐ z ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)), p z := by
  rw [gegenbauerMeasure_def, MeasureTheory.weightedIntervalMeasure_def,
    ae_withDensity_iff (measurable_gegenbauerWeight α τ).ennreal_ofReal,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with z hz hzIoo
    exact hz (ENNReal.ofReal_pos.mpr (gegenbauerWeight_pos α hτ hzIoo)).ne'
  · intro h
    filter_upwards [h] with z hz _
    exact hz

private lemma restrict_Ioc_absolutelyContinuous_gegenbauerMeasure {α : ℝ} {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) :
    volume.restrict (Set.Ioc (-1 : ℝ) 1) ≪ gegenbauerMeasure α τ := by
  intro s hs
  have h1 : ∀ᵐ z ∂(gegenbauerMeasure α τ), z ∉ s := by
    rw [ae_iff]; simpa using hs
  have h2 := (ae_gegenbauerMeasure_iff_ae_Ioc hτ).mp h1
  rw [ae_iff] at h2
  simpa using h2

private lemma isFiniteMeasure_restrict_Ioc :
    IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private lemma memLp_two_of_continuousOn_Icc {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    MemLp g 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := isFiniteMeasure_restrict_Ioc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound
    ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact hC z (Set.Ioc_subset_Icc_self hz)

private lemma intervalIntegrable_of_continuousOn_Icc {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable g volume a b :=
  (hg.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

/-! ### Normalized Eigenfunctions -/

/-- The weight-normalized eigenfunction `W_τ^{(α)}(z)^{1/2} π(z)`. -/
def normalizedEigenPoly (α : ℝ) (τ π : ℝ[X]) (z : ℝ) : ℝ :=
  Real.sqrt (gegenbauerWeight α τ z) * π.eval z

/-- Definitional expansion of `normalizedEigenPoly`. -/
theorem normalizedEigenPoly_def (α : ℝ) (τ π : ℝ[X]) (z : ℝ) :
    normalizedEigenPoly α τ π z = Real.sqrt (gegenbauerWeight α τ z) * π.eval z := by rfl

/-- Continuity of `normalizedEigenPoly α τ π` on `[-1, 1]` when `1 / 2 ≤ α` and `τ` has no zeros
in `[-1, 1]`. -/
theorem continuousOn_normalizedEigenPoly {α : ℝ} (hα : 1 / 2 ≤ α) {τ : ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0) (π : ℝ[X]) :
    ContinuousOn (normalizedEigenPoly α τ π) (Set.Icc (-1 : ℝ) 1) := by
  have hfun : normalizedEigenPoly α τ π =
      fun z : ℝ ↦ Real.sqrt (gegenbauerWeight α τ z) * π.eval z :=
    funext (normalizedEigenPoly_def α τ π)
  rw [hfun]
  exact (Real.continuous_sqrt.comp_continuousOn (continuousOn_gegenbauerWeight hα hτ)).mul
    π.continuous.continuousOn

/-- Pointwise product identity for normalized eigenfunctions on `[-1, 1]`. -/
theorem normalizedEigenPoly_mul_self (α : ℝ) (τ π₁ π₂ : ℝ[X]) {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    normalizedEigenPoly α τ π₁ z * normalizedEigenPoly α τ π₂ z =
      π₁.eval z * π₂.eval z * gegenbauerWeight α τ z := by
  rw [normalizedEigenPoly_def, normalizedEigenPoly_def]
  calc
    Real.sqrt (gegenbauerWeight α τ z) * π₁.eval z *
        (Real.sqrt (gegenbauerWeight α τ z) * π₂.eval z)
      = π₁.eval z * π₂.eval z *
          (Real.sqrt (gegenbauerWeight α τ z) * Real.sqrt (gegenbauerWeight α τ z)) := by ring
    _ = π₁.eval z * π₂.eval z * gegenbauerWeight α τ z := by
        rw [Real.mul_self_sqrt (gegenbauerWeight_nonneg α τ hz)]

/-! ### Part 1: Normalized Eigenfunction Identities Under a Confluent Darboux Transformation -/

/-- Transformation of the square-root Gegenbauer weight under a confluent Darboux step
`τ_m(z) = τ(z) (1 + t r_mm)` with `1 + t r_mm > 0`. -/
theorem sqrt_gegenbauerWeight_cdt_eq (α : ℝ) {τ τ_m : ℝ[X]} {z t r_mm : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (h1t : 0 < 1 + t * r_mm)
    (hτm : τ_m.eval z = τ.eval z * (1 + t * r_mm)) :
    Real.sqrt (gegenbauerWeight α τ_m z) =
      Real.sqrt (gegenbauerWeight α τ z) / (1 + t * r_mm) := by
  have hwt : gegenbauerWeight α τ_m z = gegenbauerWeight α τ z / (1 + t * r_mm) ^ 2 := by
    rw [gegenbauerWeight_def, gegenbauerWeight_def, hτm, mul_pow, div_mul_eq_div_div]
  rw [hwt, Real.sqrt_div (gegenbauerWeight_nonneg α τ hz), Real.sqrt_sq h1t.le]

/-- Transformation identity for normalized eigenfunctions under a confluent Darboux step. -/
theorem normalizedEigenPoly_cdt_eq (α : ℝ) {τ τ_m π_i π_m π_mi : ℝ[X]} {z t r_mm r_im : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (h1t : 0 < 1 + t * r_mm)
    (hτm : τ_m.eval z = τ.eval z * (1 + t * r_mm))
    (hπmi : π_mi.eval z = (1 + t * r_mm) * π_i.eval z - t * r_im * π_m.eval z) :
    normalizedEigenPoly α τ_m π_mi z =
      normalizedEigenPoly α τ π_i z -
        t * r_im * (normalizedEigenPoly α τ π_m z / (1 + t * r_mm)) := by
  rw [normalizedEigenPoly_def, normalizedEigenPoly_def, normalizedEigenPoly_def,
    sqrt_gegenbauerWeight_cdt_eq α hz h1t hτm, hπmi]
  have hne : 1 + t * r_mm ≠ 0 := h1t.ne'
  field_simp [hne]

/-- Seed-index scaling identity for normalized eigenfunctions under a confluent Darboux step. -/
theorem normalizedEigenPoly_cdt_self_eq (α : ℝ) {τ τ_m π_m : ℝ[X]} {z t r_mm : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (h1t : 0 < 1 + t * r_mm)
    (hτm : τ_m.eval z = τ.eval z * (1 + t * r_mm)) :
    normalizedEigenPoly α τ π_m z =
      (1 + t * r_mm) * normalizedEigenPoly α τ_m π_m z := by
  rw [normalizedEigenPoly_def, normalizedEigenPoly_def,
    sqrt_gegenbauerWeight_cdt_eq α hz h1t hτm]
  have hne : 1 + t * r_mm ≠ 0 := h1t.ne'
  field_simp [hne]

/-! ### Part 2: Rigorous $L^2$-Completeness Transfer -/

/-- Rigorous $L^2$-completeness transfer under a single confluent Darboux transformation at a
positive half-integer parameter `α`: if `{π_i}` is complete in `L²(gegenbauerMeasure α τ)` and
`1 + t ρ_mm > 0` on `[-1, 1]`, then `{π_new i}` is complete in `L²(gegenbauerMeasure α τ_m)`. -/
theorem isComplete_gegenbauerMeasure_cdt {α : ℝ} (hα : IsPosHalfInt α)
    {τ τ_m : ℝ[X]} {π π_new : ℕ → ℝ[X]} {m : ℕ} {t : ℝ}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (h1t : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      0 < 1 + t * ∫ u in (-1 : ℝ)..z, (π m).eval u * (π m).eval u * gegenbauerWeight α τ u)
    (hτm : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      τ_m.eval z = τ.eval z *
        (1 + t * ∫ u in (-1 : ℝ)..z, (π m).eval u * (π m).eval u * gegenbauerWeight α τ u))
    (hπ_new : ∀ i : ℕ, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      (π_new i).eval z =
        (1 + t * ∫ u in (-1 : ℝ)..z, (π m).eval u * (π m).eval u * gegenbauerWeight α τ u) *
          (π i).eval z -
        t * (∫ u in (-1 : ℝ)..z, (π i).eval u * (π m).eval u * gegenbauerWeight α τ u) *
          (π m).eval z)
    (hcomp : ∀ f : ℝ → ℝ, MemLp f 2 (gegenbauerMeasure α τ) →
      (∀ i : ℕ, ∫ z, f z * (π i).eval z ∂(gegenbauerMeasure α τ) = 0) →
      f =ᵐ[gegenbauerMeasure α τ] 0) :
    ∀ f : ℝ → ℝ, MemLp f 2 (gegenbauerMeasure α τ_m) →
      (∀ i : ℕ, ∫ z, f z * (π_new i).eval z ∂(gegenbauerMeasure α τ_m) = 0) →
      f =ᵐ[gegenbauerMeasure α τ_m] 0 := by
  intro f hf hzero
  have hα_half : 1 / 2 ≤ α := half_le_of_isPosHalfInt hα
  set μ_τ : Measure ℝ := gegenbauerMeasure α τ
  set μ_m : Measure ℝ := gegenbauerMeasure α τ_m
  set I : Set ℝ := Set.Ioc (-1 : ℝ) 1
  set ν : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_Ioc
  set ρ : ℕ → ℝ → ℝ := fun i z ↦
    ∫ u in (-1 : ℝ)..z, (π i).eval u * (π m).eval u * gegenbauerWeight α τ u
  set D : ℝ → ℝ := fun z ↦ 1 + t * ρ m z
  have hτm_ne : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ_m.eval z ≠ 0 := fun z hz ↦ by
    rw [hτm z hz]
    exact mul_ne_zero (hτ z hz) (h1t z hz).ne'
  have hW_cont : ContinuousOn (gegenbauerWeight α τ) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_gegenbauerWeight hα_half hτ
  have hρ_integrand_cont : ∀ i : ℕ,
      ContinuousOn (fun u ↦ (π i).eval u * (π m).eval u * gegenbauerWeight α τ u)
        (Set.Icc (-1 : ℝ) 1) := fun i ↦
    ((π i).continuous.continuousOn.mul (π m).continuous.continuousOn).mul hW_cont
  have hρ_cont : ∀ i : ℕ, ContinuousOn (ρ i) (Set.Icc (-1 : ℝ) 1) := fun i ↦ by
    have hint : IntervalIntegrable
        (fun u ↦ (π i).eval u * (π m).eval u * gegenbauerWeight α τ u) volume (-1) 1 :=
      intervalIntegrable_of_continuousOn_Icc (hρ_integrand_cont i)
        (by norm_num) (by norm_num)
    simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hD_cont : ContinuousOn D (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul (hρ_cont m))
  have hμm_eq : μ_m = ν.withDensity (fun z ↦ ENNReal.ofReal (gegenbauerWeight α τ_m z)) := by
    dsimp only [μ_m, ν, I]
    rw [gegenbauerMeasure_def, MeasureTheory.weightedIntervalMeasure_def]
  have hμτ_eq : μ_τ = ν.withDensity (fun z ↦ ENNReal.ofReal (gegenbauerWeight α τ z)) := by
    dsimp only [μ_τ, ν, I]
    rw [gegenbauerMeasure_def, MeasureTheory.weightedIntervalMeasure_def]
  -- Step 1: weighted square-root reduction `h z = f z * √W_{τ_m}(z)` in `L²(I)`
  set h : ℝ → ℝ := fun z ↦ f z * Real.sqrt (gegenbauerWeight α τ_m z)
  have hf_meas : AEStronglyMeasurable f ν :=
    hf.aestronglyMeasurable.mono_ac (restrict_Ioc_absolutelyContinuous_gegenbauerMeasure hτm_ne)
  have hh_meas : AEStronglyMeasurable h ν :=
    hf_meas.mul ((measurable_gegenbauerWeight α τ_m).sqrt.aestronglyMeasurable)
  have hh_L2 : MemLp h 2 ν := by
    rw [memLp_two_iff_integrable_sq hh_meas]
    have hsq_m : Integrable (fun z ↦ f z ^ 2) μ_m :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hcoe : (fun z : ℝ ↦ ENNReal.ofReal (gegenbauerWeight α τ_m z)) =
        fun z : ℝ ↦ ((Real.toNNReal (gegenbauerWeight α τ_m z) : NNReal) : ENNReal) := rfl
    rw [hμm_eq, hcoe, integrable_withDensity_iff_integrable_smul₀
        (measurable_gegenbauerWeight α τ_m).real_toNNReal.aemeasurable] at hsq_m
    refine hsq_m.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hnn := gegenbauerWeight_nonneg α τ_m (Set.Ioc_subset_Icc_self hz)
    simp only [h, NNReal.smul_def, Real.coe_toNNReal _ hnn, smul_eq_mul, mul_pow,
      Real.sq_sqrt hnn, mul_comm]
  have hh_orth : ∀ i : ℕ,
      ∫ z in (-1 : ℝ)..1, h z * normalizedEigenPoly α τ_m (π_new i) z = 0 := fun i ↦ by
    have hz0 := hzero i
    rw [integral_gegenbauerMeasure_eq_intervalIntegral] at hz0
    rw [← hz0]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    have hnn := gegenbauerWeight_nonneg α τ_m hz
    simp only [h, normalizedEigenPoly_def]
    calc
      f z * Real.sqrt (gegenbauerWeight α τ_m z) *
          (Real.sqrt (gegenbauerWeight α τ_m z) * (π_new i).eval z)
        = (Real.sqrt (gegenbauerWeight α τ_m z) * Real.sqrt (gegenbauerWeight α τ_m z)) *
            (f z * (π_new i).eval z) := by ring
      _ = gegenbauerWeight α τ_m z * (f z * (π_new i).eval z) := by rw [Real.mul_self_sqrt hnn]
  -- Step 2: continuous auxiliary functions `φ_m`, `H`, and `G` on `[-1, 1]`
  set φ_m : ℝ → ℝ := fun z ↦ normalizedEigenPoly α τ (π m) z / D z
  have hφm_cont : ContinuousOn φ_m (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_normalizedEigenPoly hα_half hτ (π m)).div hD_cont fun z hz ↦ (h1t z hz).ne'
  have hhφm_int : Integrable (fun z ↦ h z * φ_m z) ν :=
    hh_L2.integrable_mul (memLp_two_of_continuousOn_Icc hφm_cont)
  have hhφm_ivl : IntervalIntegrable (fun z ↦ h z * φ_m z) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr hhφm_int
  set H : ℝ → ℝ := fun u ↦ ∫ z in u..1, h z * φ_m z
  set G : ℝ → ℝ := fun u ↦ normalizedEigenPoly α τ (π m) u * H u
  have hH_cont : ContinuousOn H (Set.Icc (-1 : ℝ) 1) := by
    have hprim : ContinuousOn (fun u ↦ ∫ z in (1 : ℝ)..u, h z * φ_m z) (Set.Icc (-1 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
        intervalIntegral.continuousOn_primitive_interval' hhφm_ivl right_mem_uIcc
    have hneg : H = fun u ↦ -(∫ z in (1 : ℝ)..u, h z * φ_m z) :=
      funext fun u ↦ intervalIntegral.integral_symm 1 u
    rw [hneg]
    exact hprim.neg
  have hG_cont : ContinuousOn G (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_normalizedEigenPoly hα_half hτ (π m)).mul hH_cont
  -- Step 3: Fubini swap on `(-1, 1] × (-1, 1]`
  have hfubini : ∀ i : ℕ,
      ∫ z in (-1 : ℝ)..1, h z * ρ i z * φ_m z =
        ∫ u in (-1 : ℝ)..1, G u * normalizedEigenPoly α τ (π i) u := fun i ↦ by
    set a : ℝ → ℝ := fun z ↦ h z * φ_m z
    set b : ℝ → ℝ := fun u ↦
      normalizedEigenPoly α τ (π i) u * normalizedEigenPoly α τ (π m) u
    set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    set F : ℝ → ℝ → ℝ := fun z u ↦ S.indicator (fun p : ℝ × ℝ ↦ a p.1 * b p.2) (z, u)
    have hS_meas : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
    have hb_cont : ContinuousOn b (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_normalizedEigenPoly hα_half hτ (π i)).mul
        (continuousOn_normalizedEigenPoly hα_half hτ (π m))
    have hb_int : Integrable b ν :=
      (memLp_two_of_continuousOn_Icc hb_cont).integrable one_le_two
    have hF_int : Integrable (Function.uncurry F) (ν.prod ν) :=
      (hhφm_int.mul_prod hb_int).indicator hS_meas
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have hlhs : ∫ z, (∫ u, F z u ∂ν) ∂ν = ∫ z in (-1 : ℝ)..1, h z * ρ i z * φ_m z := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
      have hind : (fun u ↦ F z u) = (Set.Iic z).indicator (fun u ↦ a z * b u) := by
        ext u; by_cases hu : u ≤ z <;> simp [F, S, hu]
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hset : Set.Iic z ∩ I = Set.Ioc (-1 : ℝ) z := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, I]
        constructor
        · rintro ⟨huz, hm, _⟩; exact ⟨hm, huz⟩
        · rintro ⟨hm, huz⟩; exact ⟨huz, hm, huz.trans hz.2⟩
      rw [hset, integral_const_mul, ← intervalIntegral.integral_of_le hz.1.le]
      have hρeq : ∫ u in (-1 : ℝ)..z, b u = ρ i z := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hz.1.le] at hu
        exact normalizedEigenPoly_mul_self α τ (π i) (π m) ⟨hu.1, hu.2.trans hz.2⟩
      rw [hρeq]; dsimp only [a]; ring
    have hrhs : ∫ u, (∫ z, F z u ∂ν) ∂ν =
        ∫ u in (-1 : ℝ)..1, G u * normalizedEigenPoly α τ (π i) u := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hind : (fun z ↦ F z u) = (Set.Ici u).indicator (fun z ↦ a z * b u) := by
        ext z; by_cases hz : u ≤ z <;> simp [F, S, hz]
      rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hset : Set.Ici u ∩ I = Set.Icc u 1 := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc, I]
        constructor
        · rintro ⟨huz, _, hz1⟩; exact ⟨huz, hz1⟩
        · rintro ⟨huz, hz1⟩; exact ⟨huz, lt_of_lt_of_le hu.1 huz, hz1⟩
      rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, integral_mul_const,
        ← intervalIntegral.integral_of_le hu.2]
      dsimp only [a, b, G, H]; ring
    rw [← hlhs, ← hrhs]
    exact hswap
  -- Step 4: apply `hcomp` to `k u = (h u - t * G u) / √W_τ(u)`
  set ψ : ℝ → ℝ := fun u ↦ h u - t * G u
  have hψ_L2 : MemLp ψ 2 ν :=
    hh_L2.sub ((memLp_two_of_continuousOn_Icc hG_cont).const_mul t)
  set k : ℝ → ℝ := fun u ↦ ψ u / Real.sqrt (gegenbauerWeight α τ u)
  have hk_meas_ν : AEStronglyMeasurable k ν :=
    hψ_L2.aestronglyMeasurable.mul
      ((measurable_gegenbauerWeight α τ).sqrt.inv.aestronglyMeasurable)
  have hk_meas_τ : AEStronglyMeasurable k μ_τ := by
    rw [hμτ_eq]
    exact hk_meas_ν.mono_ac (withDensity_absolutelyContinuous _ _)
  have hk_L2 : MemLp k 2 μ_τ := by
    rw [memLp_two_iff_integrable_sq hk_meas_τ]
    have hcoe : (fun u : ℝ ↦ ENNReal.ofReal (gegenbauerWeight α τ u)) =
        fun u : ℝ ↦ ((Real.toNNReal (gegenbauerWeight α τ u) : NNReal) : ENNReal) := rfl
    rw [hμτ_eq, hcoe, integrable_withDensity_iff_integrable_smul₀
        (measurable_gegenbauerWeight α τ).real_toNNReal.aemeasurable]
    have hψ_sq : Integrable (fun u ↦ ψ u ^ 2) ν :=
      (memLp_two_iff_integrable_sq hψ_L2.aestronglyMeasurable).mp hψ_L2
    rw [show ν = volume.restrict (Set.Ioo (-1 : ℝ) 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm] at hψ_sq ⊢
    refine hψ_sq.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hpos := gegenbauerWeight_pos α hτ hu
    simp only [k, NNReal.smul_def, Real.coe_toNNReal _ hpos.le, smul_eq_mul, div_pow,
      Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  have hk_orth : ∀ i : ℕ, ∫ u, k u * (π i).eval u ∂μ_τ = 0 := fun i ↦ by
    rw [integral_gegenbauerMeasure_eq_intervalIntegral]
    have hcongr1 :
        ∫ u in (-1 : ℝ)..1, gegenbauerWeight α τ u * (k u * (π i).eval u) =
          ∫ u in (-1 : ℝ)..1, ψ u * normalizedEigenPoly α τ (π i) u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have hnn := gegenbauerWeight_nonneg α τ hu
      by_cases h0 : gegenbauerWeight α τ u = 0
      · simp [k, normalizedEigenPoly_def, h0]
      · have hs : Real.sqrt (gegenbauerWeight α τ u) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm h0))).ne'
        simp only [k, normalizedEigenPoly_def]
        have hsq := Real.mul_self_sqrt hnn
        calc
          gegenbauerWeight α τ u * (ψ u / Real.sqrt (gegenbauerWeight α τ u) * (π i).eval u)
            = (Real.sqrt (gegenbauerWeight α τ u) * Real.sqrt (gegenbauerWeight α τ u)) *
                (ψ u / Real.sqrt (gegenbauerWeight α τ u) * (π i).eval u) := by rw [hsq]
          _ = ψ u * (Real.sqrt (gegenbauerWeight α τ u) * (π i).eval u) := by field_simp [hs]
    have hint1 : IntervalIntegrable
        (fun u ↦ h u * normalizedEigenPoly α τ (π i) u) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr <|
        hh_L2.integrable_mul
          (memLp_two_of_continuousOn_Icc (continuousOn_normalizedEigenPoly hα_half hτ (π i)))
    have hint2 : IntervalIntegrable
        (fun u ↦ t * (G u * normalizedEigenPoly α τ (π i) u)) volume (-1) 1 :=
      intervalIntegrable_of_continuousOn_Icc
        (continuousOn_const.mul
          (hG_cont.mul (continuousOn_normalizedEigenPoly hα_half hτ (π i))))
        (by norm_num) (by norm_num)
    have hint3 : IntervalIntegrable (fun z ↦ t * (h z * ρ i z * φ_m z)) volume (-1) 1 := by
      have hρiφm : ContinuousOn (fun z ↦ t * (ρ i z * φ_m z)) (Set.Icc (-1 : ℝ) 1) :=
        continuousOn_const.mul ((hρ_cont i).mul hφm_cont)
      have hint_prod : Integrable (fun z ↦ h z * (t * (ρ i z * φ_m z))) ν :=
        hh_L2.integrable_mul (memLp_two_of_continuousOn_Icc hρiφm)
      have hint_ivl : IntervalIntegrable
          (fun z ↦ h z * (t * (ρ i z * φ_m z))) volume (-1) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr hint_prod
      exact hint_ivl.congr fun z _ ↦ by ring
    rw [hcongr1]
    calc
      ∫ u in (-1 : ℝ)..1, ψ u * normalizedEigenPoly α τ (π i) u
        = ∫ u in (-1 : ℝ)..1,
            (h u * normalizedEigenPoly α τ (π i) u -
              t * (G u * normalizedEigenPoly α τ (π i) u)) :=
          intervalIntegral.integral_congr fun u _ ↦ by dsimp only [ψ]; ring
      _ = (∫ u in (-1 : ℝ)..1, h u * normalizedEigenPoly α τ (π i) u) -
            ∫ u in (-1 : ℝ)..1, t * (G u * normalizedEigenPoly α τ (π i) u) :=
          intervalIntegral.integral_sub hint1 hint2
      _ = (∫ z in (-1 : ℝ)..1, h z * normalizedEigenPoly α τ (π i) z) -
            ∫ z in (-1 : ℝ)..1, t * (h z * ρ i z * φ_m z) := by
          rw [intervalIntegral.integral_const_mul, ← hfubini i,
            ← intervalIntegral.integral_const_mul]
      _ = ∫ z in (-1 : ℝ)..1,
            (h z * normalizedEigenPoly α τ (π i) z - t * (h z * ρ i z * φ_m z)) :=
          (intervalIntegral.integral_sub hint1 hint3).symm
      _ = ∫ z in (-1 : ℝ)..1, h z * normalizedEigenPoly α τ_m (π_new i) z := by
          refine intervalIntegral.integral_congr fun z hz ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
          have hcdt := normalizedEigenPoly_cdt_eq α hz (h1t z hz) (hτm z hz) (hπ_new i z hz)
          rw [hcdt]; dsimp only [φ_m, D, ρ]; ring
      _ = 0 := hh_orth i
  have hk_zero : k =ᵐ[μ_τ] 0 := hcomp k hk_L2 hk_orth
  have hh_ae : h =ᵐ[ν] fun u ↦ t * G u := by
    have hk_Ioc : k =ᵐ[ν] 0 := (ae_gegenbauerMeasure_iff_ae_Ioc hτ).mp hk_zero
    rw [show ν = volume.restrict (Set.Ioo (-1 : ℝ) 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm] at hk_Ioc ⊢
    filter_upwards [hk_Ioc, ae_restrict_mem measurableSet_Ioo] with u hu huIoo
    have hs : Real.sqrt (gegenbauerWeight α τ u) ≠ 0 :=
      (Real.sqrt_pos.mpr (gegenbauerWeight_pos α hτ huIoo)).ne'
    have hψ0 : ψ u = 0 := by
      have : ψ u / Real.sqrt (gegenbauerWeight α τ u) = 0 := hu
      exact (div_eq_zero_iff.mp this).resolve_right hs
    exact sub_eq_zero.mp hψ0
  -- Step 5: integrating-factor ODE for `H` on `[-1, 1]`
  set q : ℝ → ℝ := fun z ↦
    t * ((π m).eval z ^ 2 * gegenbauerWeight α τ z / D z) * H z
  have hq_cont : ContinuousOn q (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_const.mul
      ((((π m).continuous.continuousOn.pow 2).mul hW_cont).div hD_cont
        fun z hz ↦ (h1t z hz).ne')).mul hH_cont
  have hH_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, H u = ∫ z in u..1, q z := fun u hu ↦ by
    dsimp only [H]
    rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
    have hsub : Set.Ioc u 1 ⊆ I := Set.Ioc_subset_Ioc_left hu.1
    have hae_sub : ∀ᵐ z ∂(volume.restrict (Set.Ioc u 1)), h z = t * G z :=
      ae_restrict_of_ae_restrict_of_subset hsub hh_ae
    refine integral_congr_ae ?_
    filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioc] with z hz hzIoc
    have hzIcc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_trans hu.1 hzIoc.1.le, hzIoc.2⟩
    rw [hz]
    dsimp only [G, φ_m, q]
    have hmul := normalizedEigenPoly_mul_self α τ (π m) (π m) hzIcc
    calc
      t * (normalizedEigenPoly α τ (π m) z * H z) *
          (normalizedEigenPoly α τ (π m) z / D z)
        = t * ((normalizedEigenPoly α τ (π m) z * normalizedEigenPoly α τ (π m) z) / D z) *
            H z := by ring
      _ = t * ((π m).eval z ^ 2 * gegenbauerWeight α τ z / D z) * H z := by
          rw [hmul, sq]
  set Φ : ℝ → ℝ := fun x ↦ D x * H x
  have hΦ_cont : ContinuousOn Φ (Set.Icc (-1 : ℝ) 1) := hD_cont.mul hH_cont
  have hΦ_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt Φ 0 u := fun u hu ↦ by
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    have hH_ev : H =ᶠ[𝓝 u] fun x ↦ -(∫ z in (1 : ℝ)..x, q z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      rw [hH_eq x (Set.Ioo_subset_Icc_self hx), intervalIntegral.integral_symm]
    have hq_at : ContinuousAt q u := hq_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hq_sm : StronglyMeasurableAtFilter q (𝓝 u) volume :=
      (hq_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hH_deriv : HasDerivAt H (-q u) u := by
      have hint_q : IntervalIntegrable q volume 1 u :=
        intervalIntegrable_of_continuousOn_Icc hq_cont (by norm_num) huIcc
      exact (intervalIntegral.integral_hasDerivAt_right hint_q hq_sm
        hq_at).neg.congr_of_eventuallyEq hH_ev
    have hρ_at : ContinuousAt
        (fun s ↦ (π m).eval s * (π m).eval s * gegenbauerWeight α τ s) u :=
      (hρ_integrand_cont m).continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hρ_sm : StronglyMeasurableAtFilter
        (fun s ↦ (π m).eval s * (π m).eval s * gegenbauerWeight α τ s) (𝓝 u) volume :=
      ((hρ_integrand_cont m).mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo u hu
    have hρ_deriv : HasDerivAt (ρ m)
        ((π m).eval u * (π m).eval u * gegenbauerWeight α τ u) u :=
      intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_of_continuousOn_Icc (hρ_integrand_cont m) (by norm_num) huIcc)
        hρ_sm hρ_at
    have hD_deriv : HasDerivAt D
        (t * ((π m).eval u * (π m).eval u * gegenbauerWeight α τ u)) u :=
      (hρ_deriv.const_mul t).const_add 1
    refine (hD_deriv.mul hH_deriv).congr_deriv ?_
    have hDu : D u ≠ 0 := (h1t u huIcc).ne'
    dsimp only [q]
    field_simp [hDu]
    ring
  have hΦ_one : Φ 1 = 0 := by
    simp [Φ, H]
  have hH_zero : ∀ u ∈ Set.Icc (-1 : ℝ) 1, H u = 0 := fun u hu ↦ by
    have hΦ_u : Φ u = 0 := by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hΦ_one
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) hlt
          (hΦ_cont.mono fun x hx ↦ ⟨le_trans hu.1 hx.1, hx.2⟩)
          (fun x hx ↦ hΦ_deriv x ⟨lt_of_le_of_lt hu.1 hx.1, hx.2⟩)
        rw [hΦ_one, zero_sub] at hc
        have hneg : -Φ u = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
        linarith
    exact (mul_eq_zero.mp hΦ_u).resolve_left (h1t u hu).ne'
  have hh_zero : h =ᵐ[ν] 0 := by
    filter_upwards [hh_ae, ae_restrict_mem measurableSet_Ioc] with u hu huIoc
    rw [hu]
    simp [G, hH_zero u (Set.Ioc_subset_Icc_self huIoc)]
  change ∀ᵐ z ∂(gegenbauerMeasure α τ_m), f z = 0
  rw [ae_gegenbauerMeasure_iff_ae_Ioc hτm_ne]
  change f =ᵐ[ν] 0
  rw [show ν = volume.restrict (Set.Ioo (-1 : ℝ) 1) from
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm] at hh_zero ⊢
  filter_upwards [hh_zero, ae_restrict_mem measurableSet_Ioo] with z hz hzIoo
  have hs : Real.sqrt (gegenbauerWeight α τ_m z) ≠ 0 :=
    (Real.sqrt_pos.mpr (gegenbauerWeight_pos α hτm_ne hzIoo)).ne'
  exact (mul_eq_zero.mp hz).resolve_right hs

/-! ### Part 3: Isospectral Degree Injectivity and Finite Codimension Transfer -/

/-- Stability of `IsExceptionalGegenbauerEigenFamily` under an isospectral transformation for
`0 < α`: if `π` is an exceptional Gegenbauer eigenfamily for `(α, τ)` (with `τ ≠ 0` on `[-1, 1]`)
and `π_new` is a sequence of nonzero eigenpolynomials of `exceptionalGegenbauerOp α τ_new` sharing
the same eigenvalue as `π i` for each `i`, then `π_new` is also an exceptional Gegenbauer
eigenfamily for `(α, τ_new)`. -/
theorem isExceptionalGegenbauerEigenFamily_of_isospectral {α : ℝ} (hα : 0 < α)
    {τ τ_new : ℝ[X]} {π π_new : ℕ → ℝ[X]}
    (hτ : ∀ z ∈ Set.Icc (-1 : ℝ) 1, τ.eval z ≠ 0)
    (hτ_new : τ_new ≠ 0)
    (hfam : IsExceptionalGegenbauerEigenFamily α τ π)
    (hπ_new_ne : ∀ i, π_new i ≠ 0)
    (hiso : ∀ i : ℕ, ∀ lam : ℝ,
      (exceptionalGegenbauerOp α τ).apply (algebraMap ℝ[X] (RatFunc ℝ) (π i)) =
        RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) (π i) →
      (exceptionalGegenbauerOp α τ_new).apply (algebraMap ℝ[X] (RatFunc ℝ) (π_new i)) =
        RatFunc.C lam * algebraMap ℝ[X] (RatFunc ℝ) (π_new i)) :
    IsExceptionalGegenbauerEigenFamily α τ_new π_new := by
  obtain ⟨hτ_ne, hπ_ne, hπ_eig, hπ_inj, hπ_cofin⟩ :=
    isExceptionalGegenbauerEigenFamily_iff.mp hfam
  rw [isExceptionalGegenbauerEigenFamily_iff]
  refine ⟨hτ_new, hπ_new_ne, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨lam, hlam⟩ := hπ_eig i
    exact ⟨lam, hiso i lam hlam⟩
  · dsimp only at hij
    obtain ⟨lam₁, hlam₁⟩ := hπ_eig i
    obtain ⟨lam₂, hlam₂⟩ := hπ_eig j
    have heq₁ := eigenvalue_eq_of_exceptionalGegenbauerOp hτ_new (hπ_new_ne i) (hiso i lam₁ hlam₁)
    have heq₂ := eigenvalue_eq_of_exceptionalGegenbauerOp hτ_new (hπ_new_ne j) (hiso j lam₂ hlam₂)
    have hlam_eq : lam₁ = lam₂ := by rw [heq₁, heq₂, hij]
    by_contra hne
    exact eigenvalue_ne_of_natDegree_ne (by linarith : -1 / 2 < α) hτ (hπ_ne i) (hπ_ne j)
      hlam₁ hlam₂ (fun hdeg ↦ hne (hπ_inj hdeg)) hlam_eq
  · have hdeg_shift : ∀ i : ℕ, τ.natDegree + τ_new.natDegree ≤ (π i).natDegree →
        (π_new i).natDegree + τ.natDegree = (π i).natDegree + τ_new.natDegree := fun i hlarge ↦ by
      obtain ⟨lam, hlam⟩ := hπ_eig i
      have h1 := eigenvalue_eq_of_exceptionalGegenbauerOp hτ_ne (hπ_ne i) hlam
      have h2 := eigenvalue_eq_of_exceptionalGegenbauerOp hτ_new (hπ_new_ne i) (hiso i lam hlam)
      have hquad :
          (((π_new i).natDegree : ℝ) - (τ_new.natDegree : ℝ) -
            (((π i).natDegree : ℝ) - (τ.natDegree : ℝ))) *
          (((π_new i).natDegree : ℝ) - (τ_new.natDegree : ℝ) +
            (((π i).natDegree : ℝ) - (τ.natDegree : ℝ)) + 2 * α) = 0 := by
        have h12 : -(((π i).natDegree : ℝ) - (τ.natDegree : ℝ)) *
            (2 * α + (((π i).natDegree : ℝ) - (τ.natDegree : ℝ))) =
          -(((π_new i).natDegree : ℝ) - (τ_new.natDegree : ℝ)) *
            (2 * α + (((π_new i).natDegree : ℝ) - (τ_new.natDegree : ℝ))) := by
          push_cast at h1 h2; linarith
        linear_combination h12
      have hsum_pos :
          0 < ((π_new i).natDegree : ℝ) - (τ_new.natDegree : ℝ) +
            (((π i).natDegree : ℝ) - (τ.natDegree : ℝ)) + 2 * α := by
        have hlargeR : (τ.natDegree : ℝ) + (τ_new.natDegree : ℝ) ≤ ((π i).natDegree : ℝ) := by
          exact_mod_cast hlarge
        linarith [Nat.cast_nonneg (α := ℝ) (π_new i).natDegree]
      have hdiff : ((π_new i).natDegree : ℝ) - (τ_new.natDegree : ℝ) =
          ((π i).natDegree : ℝ) - (τ.natDegree : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right hsum_pos.ne')
      have hcast : (((π_new i).natDegree + τ.natDegree : ℕ) : ℝ) =
          (((π i).natDegree + τ_new.natDegree : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_injective hcast
    set N : ℕ := τ.natDegree + 2 * τ_new.natDegree
    have hfin : (Set.Iio N ∪ (fun k ↦ k + τ_new.natDegree - τ.natDegree) ''
        (Set.univ \ Set.range (fun i ↦ (π i).natDegree))).Finite :=
      (Set.finite_lt_nat N).union (hπ_cofin.image _)
    refine hfin.subset fun k hk ↦ ?_
    by_cases hlt : k < N
    · exact Or.inl hlt
    · refine Or.inr ⟨k + τ.natDegree - τ_new.natDegree, ?_, by dsimp only; omega⟩
      refine ⟨Set.mem_univ _, fun ⟨i, hi⟩ ↦ hk.2 ⟨i, ?_⟩⟩
      dsimp only at hi ⊢
      have hshift := hdeg_shift i (by omega)
      omega

end Papers.arxiv_2110_04059
