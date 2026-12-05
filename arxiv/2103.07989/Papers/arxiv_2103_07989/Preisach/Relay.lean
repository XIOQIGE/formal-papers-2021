module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2103_07989.SwitchedModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Preisach Triangle, Densities, and Non-Ideal Relay Trajectories

This submodule formalizes the foundational hysteresis objects from §3.1–3.2 and §4 of
Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard Lean axioms:

- `preisachHalfPlane`, `preisachTriangle`: the Preisach half-plane and triangle `Π`, with
  measurability, boundedness, and exact Lebesgue measure `1 / 2`.
- `IsPreisachDensity`, `preisachSup`, `uniformPreisachDensity`, `truncatedGaussianDensity`:
  bounded positive probability densities on `Π`, including the truncated Gaussian family.
- `IsCompatibleInit`, `preisachState`: compatible initial states and non-ideal relay evolution
  (built directly on `IsCompatibleRelayInit` and `relayOp` from `SwitchedModel`), measurability,
  semigroup concatenation, finite-jump property on compact intervals, monotonicity, and 1D
  diagonal-slice oscillation estimates.

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- Section 3.1–3.2 & 6.1 (`\label{v1}`–`\label{compatibility}`, `\label{q}`): `preisachTriangle`,
  `IsPreisachDensity`, `IsCompatibleInit`, `preisachState`, finite-jump theorem, and `L¹(Π)`
  diagonal-slice oscillation bounds.
- Section 4 (`\label{density}`): `truncatedGaussianDensity` and
  `isPreisachDensity_truncatedGaussian`.

## Formalization notes

None in this submodule.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2103_07989

/-! ### 1. Preisach Half-Plane and Triangle -/

/-- The open Preisach half-plane `{(α₁, α₂) | α₁ < α₂}` parameterizing threshold pairs. -/
def preisachHalfPlane : Set (ℝ × ℝ) := {α | α.1 < α.2}

/-- The Preisach triangle `Π = {(α₁, α₂) | 0 ≤ α₁ < α₂ ≤ 1}`. -/
def preisachTriangle : Set (ℝ × ℝ) := {α | 0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1}

@[simp, grind =]
theorem mem_preisachHalfPlane {α : ℝ × ℝ} : α ∈ preisachHalfPlane ↔ α.1 < α.2 := Iff.rfl

@[simp, grind =]
theorem mem_preisachTriangle {α : ℝ × ℝ} :
    α ∈ preisachTriangle ↔ 0 ≤ α.1 ∧ α.1 < α.2 ∧ α.2 ≤ 1 := Iff.rfl

theorem preisachTriangle_subset_halfPlane : preisachTriangle ⊆ preisachHalfPlane :=
  fun _ h ↦ h.2.1

theorem preisachTriangle_subset_Icc_prod :
    preisachTriangle ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro α hα
  exact ⟨⟨hα.1, hα.2.1.le.trans hα.2.2⟩, ⟨hα.1.trans hα.2.1.le, hα.2.2⟩⟩

theorem measurableSet_preisachHalfPlane : MeasurableSet preisachHalfPlane :=
  measurableSet_lt measurable_fst measurable_snd

theorem measurableSet_preisachTriangle : MeasurableSet preisachTriangle := by
  have h : preisachTriangle =
      {α : ℝ × ℝ | 0 ≤ α.1} ∩ {α : ℝ × ℝ | α.1 < α.2} ∩ {α : ℝ × ℝ | α.2 ≤ 1} := by
    ext α; simp [and_assoc]
  rw [h]
  exact ((measurableSet_le measurable_const measurable_fst).inter
    measurableSet_preisachHalfPlane).inter (measurableSet_le measurable_snd measurable_const)

theorem isBounded_preisachTriangle : Bornology.IsBounded preisachTriangle :=
  (Metric.isBounded_Icc (0 : ℝ) 1).prod (Metric.isBounded_Icc 0 1) |>.subset
    preisachTriangle_subset_Icc_prod

theorem preisachTriangle_nonempty : preisachTriangle.Nonempty :=
  ⟨(1 / 4, 3 / 4), by norm_num⟩

private lemma integrableOn_one_Icc_prod :
    IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  have hvol : volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact integrableOn_const hvol.ne

private lemma integrableOn_indicator_preisachTriangle :
    IntegrableOn (preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
  integrableOn_one_Icc_prod.indicator measurableSet_preisachTriangle

theorem volume_preisachTriangle : volume preisachTriangle = ENNReal.ofReal (1 / 2) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hinter : Q ∩ preisachTriangle = preisachTriangle :=
    Set.inter_eq_right.mpr preisachTriangle_subset_Icc_prod
  have h_eq : ∫ α in Q, preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) α =
      (volume preisachTriangle).toReal := by
    rw [← MeasureTheory.integral_indicator hQ_meas]
    have hfun : ∀ α, Q.indicator (preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) α =
        preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) α := by
      intro α
      rw [Set.indicator_indicator, hinter]
    simp_rw [hfun]
    rw [MeasureTheory.integral_indicator measurableSet_preisachTriangle,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have h_fub : ∫ α in Q, preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) α = 1 / 2 := by
    rw [← MeasureTheory.integral_indicator hQ_meas, Measure.volume_eq_prod,
      MeasureTheory.integral_prod]
    · have h_inner : ∀ x : ℝ, (∫ y : ℝ,
          Q.indicator (preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (x, y)) =
          (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ 1 - x) x := by
        intro x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
          have h_ind : ∀ y : ℝ,
              Q.indicator (preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (x, y) =
              (Set.Ioc x 1).indicator (fun _ ↦ (1 : ℝ)) y := by
            intro y
            by_cases hy : y ∈ Set.Ioc x 1
            · have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1.le, hy.2⟩
              have hprod : (x, y) ∈ Q := ⟨hx, hy_icc⟩
              have htri : (x, y) ∈ preisachTriangle := ⟨hx.1, hy.1, hy.2⟩
              rw [Set.indicator_of_mem hprod, Set.indicator_of_mem htri, Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy]
              by_cases hprod : (x, y) ∈ Q
              · have hntri : (x, y) ∉ preisachTriangle := fun htri ↦ hy ⟨htri.2.1, htri.2.2⟩
                rw [Set.indicator_of_mem hprod, Set.indicator_of_notMem hntri]
              · rw [Set.indicator_of_notMem hprod]
          simp_rw [h_ind]
          rw [MeasureTheory.integral_indicator measurableSet_Ioc,
            MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hx.2)]
        · rw [Set.indicator_of_notMem hx]
          have hzero : ∀ y : ℝ,
              Q.indicator (preisachTriangle.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (x, y) = 0 := by
            intro y
            exact Set.indicator_of_notMem (fun (h : (x, y) ∈ Q) ↦ hx h.1) _
          simp_rw [hzero, MeasureTheory.integral_zero]
      simp_rw [h_inner]
      rw [MeasureTheory.integral_indicator measurableSet_Icc]
      have h_ae : Set.Ioc (0 : ℝ) 1 =ᵐ[volume] Set.Icc (0 : ℝ) 1 :=
        MeasureTheory.Ioc_ae_eq_Icc
      rw [← MeasureTheory.setIntegral_congr_set h_ae,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      change ∫ x in (0 : ℝ)..1, ((1 : ℝ) - id x) = 1 / 2
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
        (continuous_id.intervalIntegrable 0 1), intervalIntegral.integral_const]
      change (1 - 0) • (1 : ℝ) - ∫ x in (0 : ℝ)..1, x = 1 / 2
      rw [integral_id]
      norm_num
    · rw [← Measure.volume_eq_prod]
      exact integrableOn_indicator_preisachTriangle.integrable_indicator hQ_meas
  have h_toReal : (volume preisachTriangle).toReal = 1 / 2 := h_eq.symm.trans h_fub
  have h_lt_top : volume preisachTriangle < ⊤ := by
    refine lt_of_le_of_lt (measure_mono preisachTriangle_subset_Icc_prod) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal h_lt_top.ne, h_toReal]

theorem volume_preisachTriangle_toReal : (volume preisachTriangle).toReal = 1 / 2 := by
  rw [volume_preisachTriangle, ENNReal.toReal_ofReal (by norm_num)]

theorem volume_preisachTriangle_pos : 0 < volume preisachTriangle := by
  rw [volume_preisachTriangle]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

theorem volume_preisachTriangle_lt_top : volume preisachTriangle < ⊤ := by
  rw [volume_preisachTriangle]
  exact ENNReal.ofReal_lt_top

lemma isFiniteMeasure_restrict_preisachTriangle :
    IsFiniteMeasure (volume.restrict preisachTriangle) :=
  ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact volume_preisachTriangle_lt_top⟩

/-! ### 2. Preisach Density Functions and Truncated Gaussian -/

/-- A bounded, strictly positive measurable probability density `q` on `Π`. -/
def IsPreisachDensity (q : ℝ × ℝ → ℝ) : Prop :=
  Measurable q ∧
  (∀ α ∈ preisachTriangle, 0 < q α) ∧
  (∃ K ≥ 0, ∀ α ∈ preisachTriangle, q α ≤ K) ∧
  ∫ α in preisachTriangle, q α = 1

theorem isPreisachDensity_def (q : ℝ × ℝ → ℝ) :
    IsPreisachDensity q ↔
      Measurable q ∧ (∀ α ∈ preisachTriangle, 0 < q α) ∧
      (∃ K ≥ 0, ∀ α ∈ preisachTriangle, q α ≤ K) ∧
      ∫ α in preisachTriangle, q α = 1 :=
  Iff.rfl

/-- The supremum `K = sup_{α ∈ Π} q(α)` of a Preisach density on the triangle `Π`. -/
noncomputable def preisachSup (q : ℝ × ℝ → ℝ) : ℝ := sSup (q '' preisachTriangle)

theorem preisachSup_def (q : ℝ × ℝ → ℝ) :
    preisachSup q = sSup (q '' preisachTriangle) :=
  rfl

theorem IsPreisachDensity.bddAbove {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    BddAbove (q '' preisachTriangle) := by
  rcases hq.2.2.1 with ⟨K, _, hK⟩
  exact ⟨K, fun y ⟨α, hα, hy⟩ ↦ hy ▸ hK α hα⟩

theorem IsPreisachDensity.le_preisachSup {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {α : ℝ × ℝ} (hα : α ∈ preisachTriangle) : q α ≤ preisachSup q :=
  le_csSup hq.bddAbove ⟨α, hα, rfl⟩

theorem IsPreisachDensity.preisachSup_pos {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    0 < preisachSup q := by
  obtain ⟨α₀, hα₀⟩ := preisachTriangle_nonempty
  exact lt_of_lt_of_le (hq.2.1 α₀ hα₀) (hq.le_preisachSup hα₀)

theorem IsPreisachDensity.preisachSup_nonneg {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    0 ≤ preisachSup q :=
  hq.preisachSup_pos.le

theorem IsPreisachDensity.integrableOn {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    IntegrableOn q preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  obtain ⟨K, _, hK⟩ := hq.2.2.1
  refine MeasureTheory.Integrable.of_bound hq.1.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
  rw [Real.norm_eq_abs, abs_of_pos (hq.2.1 α hα)]
  exact hK α hα

/-- Uniform Preisach density `q ≡ 2` on `Π`, integrating to `2 * (1 / 2) = 1`. -/
def uniformPreisachDensity : ℝ × ℝ → ℝ := fun _ ↦ (2 : ℝ)

@[simp]
theorem uniformPreisachDensity_apply (α : ℝ × ℝ) : uniformPreisachDensity α = 2 := rfl

theorem isPreisachDensity_uniform : IsPreisachDensity uniformPreisachDensity := by
  refine ⟨measurable_const, fun _ _ ↦ by unfold uniformPreisachDensity; norm_num,
    ⟨2, by norm_num, fun _ _ ↦ le_rfl⟩, ?_⟩
  change ∫ _ in preisachTriangle, (2 : ℝ) = 1
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
    volume_preisachTriangle_toReal]
  norm_num

theorem preisachSup_uniform : preisachSup uniformPreisachDensity = 2 := by
  have h_img : uniformPreisachDensity '' preisachTriangle = {(2 : ℝ)} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff, uniformPreisachDensity]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl
      obtain ⟨α₀, hα₀⟩ := preisachTriangle_nonempty
      exact ⟨α₀, hα₀, rfl⟩
  rw [preisachSup, h_img, csSup_singleton]

/-- Unnormalized bivariate Gaussian kernel on the Preisach plane centered at `(I_nat, I_int)`. -/
noncomputable def truncatedGaussianUnnorm (Inat Iint σ : ℝ) (α : ℝ × ℝ) : ℝ :=
  Real.exp (-((α.1 - Inat) ^ 2 + (α.2 - Iint) ^ 2) / (2 * σ ^ 2))

/-- Normalization constant `∫_Π exp(-((α₁ - I_nat)² + (α₂ - I_int)²)/(2σ²)) dα` for `σ > 0`. -/
noncomputable def truncatedGaussianNorm (Inat Iint σ : ℝ) : ℝ :=
  ∫ α in preisachTriangle, truncatedGaussianUnnorm Inat Iint σ α

/-- Normalized truncated Gaussian Preisach density on `Π`. -/
noncomputable def truncatedGaussianDensity (Inat Iint σ : ℝ) : ℝ × ℝ → ℝ :=
  fun α ↦ (truncatedGaussianNorm Inat Iint σ)⁻¹ * truncatedGaussianUnnorm Inat Iint σ α

private lemma continuous_truncatedGaussianUnnorm (Inat Iint σ : ℝ) :
    Continuous (truncatedGaussianUnnorm Inat Iint σ) := by
  unfold truncatedGaussianUnnorm
  fun_prop

theorem truncatedGaussianUnnorm_pos (Inat Iint σ : ℝ) (α : ℝ × ℝ) :
    0 < truncatedGaussianUnnorm Inat Iint σ α :=
  Real.exp_pos _

theorem truncatedGaussianUnnorm_le_one (Inat Iint σ : ℝ) (α : ℝ × ℝ) :
    truncatedGaussianUnnorm Inat Iint σ α ≤ 1 := by
  rw [truncatedGaussianUnnorm, Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith [sq_nonneg (α.1 - Inat), sq_nonneg (α.2 - Iint)]
  · positivity

theorem integrableOn_truncatedGaussianUnnorm (Inat Iint σ : ℝ) :
    IntegrableOn (truncatedGaussianUnnorm Inat Iint σ) preisachTriangle volume := by
  have := isFiniteMeasure_restrict_preisachTriangle
  refine MeasureTheory.Integrable.of_bound
    (continuous_truncatedGaussianUnnorm Inat Iint σ).measurable.aestronglyMeasurable 1 ?_
  filter_upwards with α
  rw [Real.norm_eq_abs, abs_of_pos (truncatedGaussianUnnorm_pos Inat Iint σ α)]
  exact truncatedGaussianUnnorm_le_one Inat Iint σ α

theorem truncatedGaussianNorm_pos (Inat Iint : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    0 < truncatedGaussianNorm Inat Iint σ := by
  let c : ℝ := Real.exp (-((1 + |Inat|) ^ 2 + (1 + |Iint|) ^ 2) / (2 * σ ^ 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have h_le : ∀ α ∈ preisachTriangle, c ≤ truncatedGaussianUnnorm Inat Iint σ α := by
    intro α hα
    have hprod := preisachTriangle_subset_Icc_prod hα
    have h1 : |α.1 - Inat| ≤ 1 + |Inat| := by
      calc |α.1 - Inat| ≤ |α.1| + |Inat| := abs_sub _ _
      _ = α.1 + |Inat| := by rw [abs_of_nonneg hprod.1.1]
      _ ≤ 1 + |Inat| := by linarith [hprod.1.2]
    have h2 : |α.2 - Iint| ≤ 1 + |Iint| := by
      calc |α.2 - Iint| ≤ |α.2| + |Iint| := abs_sub _ _
      _ = α.2 + |Iint| := by rw [abs_of_nonneg hprod.2.1]
      _ ≤ 1 + |Iint| := by linarith [hprod.2.2]
    have hsq1 : (α.1 - Inat) ^ 2 ≤ (1 + |Inat|) ^ 2 := by
      rw [← sq_abs (α.1 - Inat)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (α.2 - Iint) ^ 2 ≤ (1 + |Iint|) ^ 2 := by
      rw [← sq_abs (α.2 - Iint)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [truncatedGaussianUnnorm, Real.exp_le_exp]
    have hden : 0 < 2 * σ ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have := isFiniteMeasure_restrict_preisachTriangle
  have h_int_c : IntegrableOn (fun _ : ℝ × ℝ ↦ c) preisachTriangle volume :=
    integrableOn_const volume_preisachTriangle_lt_top.ne
  have h_bound : ∫ _ in preisachTriangle, c ≤ truncatedGaussianNorm Inat Iint σ := by
    refine MeasureTheory.setIntegral_mono_on h_int_c (integrableOn_truncatedGaussianUnnorm _ _ _)
      measurableSet_preisachTriangle h_le
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
    volume_preisachTriangle_toReal] at h_bound
  linarith

theorem isPreisachDensity_truncatedGaussian (Inat Iint : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsPreisachDensity (truncatedGaussianDensity Inat Iint σ) := by
  have hnorm_pos : 0 < truncatedGaussianNorm Inat Iint σ := truncatedGaussianNorm_pos Inat Iint hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((continuous_truncatedGaussianUnnorm Inat Iint σ).measurable.const_mul _)
  · intro α _
    exact mul_pos (inv_pos.mpr hnorm_pos) (truncatedGaussianUnnorm_pos Inat Iint σ α)
  · refine ⟨(truncatedGaussianNorm Inat Iint σ)⁻¹, (inv_pos.mpr hnorm_pos).le, ?_⟩
    intro α _
    calc (truncatedGaussianNorm Inat Iint σ)⁻¹ * truncatedGaussianUnnorm Inat Iint σ α
        ≤ (truncatedGaussianNorm Inat Iint σ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (truncatedGaussianUnnorm_le_one _ _ _ _)
            (inv_pos.mpr hnorm_pos).le
      _ = (truncatedGaussianNorm Inat Iint σ)⁻¹ := mul_one _
  · simp only [truncatedGaussianDensity, MeasureTheory.integral_const_mul]
    exact inv_mul_cancel₀ hnorm_pos.ne'

/-! ### 3. Non-Ideal Relay State, Compatibility, Measurability, and Finite-Jump Property -/

/-- Compatibility of an initial relay state function `r₀ : ℝ × ℝ → ℝ` on `Π` with initial
infection density `i₀`. -/
def IsCompatibleInit (i₀ : ℝ) (r₀ : (ℝ × ℝ) → ℝ) : Prop :=
  Measurable r₀ ∧ ∀ α ∈ preisachTriangle, IsCompatibleRelayInit α i₀ (r₀ α)

theorem isCompatibleInit_def (i₀ : ℝ) (r₀ : (ℝ × ℝ) → ℝ) :
    IsCompatibleInit i₀ r₀ ↔
      Measurable r₀ ∧
      ∀ α ∈ preisachTriangle,
        (r₀ α = 0 ∨ r₀ α = 1) ∧ (i₀ ≤ α.1 → r₀ α = 0) ∧ (α.2 ≤ i₀ → r₀ α = 1) :=
  Iff.rfl

/-- Non-ideal relay state `R_α[r₀](I)(t)` at time `t ≥ 0` and threshold pair `α = (α₁, α₂)`. -/
noncomputable def preisachState (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) (α : ℝ × ℝ) : ℝ :=
  relayOp α (r₀ α) I t

theorem preisachState_eq_relayOp (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) (α : ℝ × ℝ) :
    preisachState r₀ I t α = relayOp α (r₀ α) I t :=
  rfl

private def relayBranch0 (I : ℝ → ℝ) (t : ℝ) (α : ℝ × ℝ) : Prop :=
  ∃ t₁ ∈ Set.Icc 0 t, I t₁ ≤ α.1 ∧ ∀ τ ∈ Set.Ioc t₁ t, I τ < α.2

private def relayBranch1 (I : ℝ → ℝ) (t : ℝ) (α : ℝ × ℝ) : Prop :=
  ∃ t₁ ∈ Set.Icc 0 t, α.2 ≤ I t₁ ∧ ∀ τ ∈ Set.Ioc t₁ t, α.1 < I τ

private lemma relayBranch_disjoint {I : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ} (hα : α.1 < α.2) :
    ¬ (relayBranch0 I t α ∧ relayBranch1 I t α) := by
  rintro ⟨⟨t₀, ht₀, h0a, h0b⟩, ⟨t₁, ht₁, h1a, h1b⟩⟩
  rcases lt_trichotomy t₀ t₁ with hlt | heq | hgt
  · have := h0b t₁ ⟨hlt, ht₁.2⟩
    linarith
  · rw [heq] at h0a
    linarith
  · have := h1b t₀ ⟨hgt, ht₀.2⟩
    linarith

private lemma preisachState_eq_ite (r₀ : (ℝ × ℝ) → ℝ) (I : ℝ → ℝ) (t : ℝ) (α : ℝ × ℝ) :
    preisachState r₀ I t α =
      @ite ℝ (relayBranch0 I t α) (Classical.propDecidable _) 0
        (@ite ℝ (relayBranch1 I t α) (Classical.propDecidable _) 1 (r₀ α)) :=
  rfl

@[simp]
theorem preisachState_zero {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {α : ℝ × ℝ}
    (hα : α ∈ preisachTriangle) (hr₀ : IsCompatibleInit (I 0) r₀) :
    preisachState r₀ I 0 α = r₀ α := by
  classical
  rw [preisachState_eq_ite]
  have hcomp := hr₀.2 α hα
  split_ifs with h0 h1
  · rcases h0 with ⟨t₁, ht₁, hI, _⟩
    have ht10 : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    rw [ht10] at hI
    exact (hcomp.2.1 hI).symm
  · rcases h1 with ⟨t₁, ht₁, hI, _⟩
    have ht10 : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
    rw [ht10] at hI
    exact (hcomp.2.2 hI).symm
  · rfl

theorem preisachState_eq_zero_of_le {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {α : ℝ × ℝ} (hI : I t ≤ α.1) :
    preisachState r₀ I t α = 0 := by
  rw [preisachState_eq_ite]
  exact ite_eq_left ⟨t, ⟨ht, le_rfl⟩, hI, fun _ hτ ↦ absurd hτ.1 (not_lt_of_ge hτ.2)⟩

theorem preisachState_eq_one_of_ge {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {α : ℝ × ℝ} (hα : α.1 < α.2) (hI : α.2 ≤ I t) :
    preisachState r₀ I t α = 1 := by
  rw [preisachState_eq_ite]
  have hn0 : ¬ relayBranch0 I t α := fun h0 ↦
    relayBranch_disjoint hα ⟨h0, ⟨t, ⟨ht, le_rfl⟩, hI,
      fun _ hτ ↦ absurd hτ.1 (not_lt_of_ge hτ.2)⟩⟩
  rw [ite_eq_right hn0]
  exact ite_eq_left ⟨t, ⟨ht, le_rfl⟩, hI, fun _ hτ ↦ absurd hτ.1 (not_lt_of_ge hτ.2)⟩

theorem preisachState_mem_zero_one {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hα : α ∈ preisachTriangle) (hr₀ : IsCompatibleInit (I 0) r₀) :
    preisachState r₀ I t α = 0 ∨ preisachState r₀ I t α = 1 := by
  classical
  rw [preisachState_eq_ite]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hr₀.2 α hα).1

theorem preisachState_nonneg {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hα : α ∈ preisachTriangle) (hr₀ : IsCompatibleInit (I 0) r₀) :
    0 ≤ preisachState r₀ I t α := by
  rcases preisachState_mem_zero_one hα hr₀ with h | h <;> linarith

theorem preisachState_le_one {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hα : α ∈ preisachTriangle) (hr₀ : IsCompatibleInit (I 0) r₀) :
    preisachState r₀ I t α ≤ 1 := by
  rcases preisachState_mem_zero_one hα hr₀ with h | h <;> linarith

theorem preisachState_eq_init_of_mem_Ioo {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hI : ∀ τ ∈ Set.Icc 0 t, α.1 < I τ ∧ I τ < α.2) :
    preisachState r₀ I t α = r₀ α := by
  classical
  rw [preisachState_eq_ite]
  split_ifs with h0 h1
  · rcases h0 with ⟨t₁, ht₁, hle, _⟩
    linarith [(hI t₁ ht₁).1]
  · rcases h1 with ⟨t₁, ht₁, hle, _⟩
    linarith [(hI t₁ ht₁).2]
  · rfl

theorem preisachState_mono {r₀₁ r₀₂ : (ℝ × ℝ) → ℝ} {I₁ I₂ : ℝ → ℝ} {t : ℝ} {α : ℝ × ℝ}
    (hI : ∀ τ ∈ Set.Icc 0 t, I₁ τ ≤ I₂ τ)
    (hr : r₀₁ α ≤ r₀₂ α) (hr₁ : 0 ≤ r₀₁ α) (hr₂ : r₀₂ α ≤ 1) :
    preisachState r₀₁ I₁ t α ≤ preisachState r₀₂ I₂ t α := by
  classical
  rw [preisachState_eq_ite]
  conv_rhs => rw [preisachState_eq_ite]
  have h0_imp : relayBranch0 I₂ t α → relayBranch0 I₁ t α := by
    rintro ⟨t₁, ht₁, hle, hlt⟩
    exact ⟨t₁, ht₁, (hI t₁ ht₁).trans hle,
      fun τ hτ ↦ lt_of_le_of_lt (hI τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩) (hlt τ hτ)⟩
  have h1_imp : relayBranch1 I₁ t α → relayBranch1 I₂ t α := by
    rintro ⟨t₁, ht₁, hge, hgt⟩
    exact ⟨t₁, ht₁, hge.trans (hI t₁ ht₁),
      fun τ hτ ↦ lt_of_lt_of_le (hgt τ hτ) (hI τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩)⟩
  by_cases h01 : relayBranch0 I₁ t α
  · rw [ite_eq_left h01]
    by_cases h02 : relayBranch0 I₂ t α
    · rw [ite_eq_left h02]
    · rw [ite_eq_right h02]
      split_ifs
      · exact zero_le_one
      · exact hr₁.trans hr
  · rw [ite_eq_right h01]
    have hn02 : ¬ relayBranch0 I₂ t α := fun h ↦ h01 (h0_imp h)
    rw [ite_eq_right hn02]
    by_cases h11 : relayBranch1 I₁ t α
    · have h12 : relayBranch1 I₂ t α := h1_imp h11
      rw [ite_eq_left h11, ite_eq_left h12]
    · rw [ite_eq_right h11]
      split_ifs
      · exact hr.trans hr₂
      · exact hr

private lemma relayBranch_or_of_exists_outside {I : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hI : ContinuousOn I (Set.Icc a b)) {α : ℝ × ℝ} (_hα : α.1 < α.2)
    (hex : ∃ τ ∈ Set.Icc a b, I τ ≤ α.1 ∨ α.2 ≤ I τ) :
    (∃ t₁ ∈ Set.Icc a b, I t₁ ≤ α.1 ∧ ∀ τ ∈ Set.Ioc t₁ b, I τ < α.2) ∨
    (∃ t₁ ∈ Set.Icc a b, α.2 ≤ I t₁ ∧ ∀ τ ∈ Set.Ioc t₁ b, α.1 < I τ) := by
  let S : Set ℝ := Set.Icc a b ∩ I ⁻¹' (Set.Iic α.1 ∪ Set.Ici α.2)
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨τ, hτ, h⟩
    exact ⟨τ, hτ, h⟩
  have hS_closed : IsClosed S :=
    hI.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hS_bdd : BddAbove S := hS_compact.bddAbove
  let t₁ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_compact.isClosed.csSup_mem hS_ne hS_bdd
  have h_after : ∀ τ ∈ Set.Ioc t₁ b, α.1 < I τ ∧ I τ < α.2 := by
    intro τ hτ
    have hτ_icc : τ ∈ Set.Icc a b := ⟨ht₁_mem.1.1.trans hτ.1.le, hτ.2⟩
    have hτ_nmem : τ ∉ S := fun h ↦ not_lt_of_ge (le_csSup hS_bdd h) hτ.1
    by_contra hcon
    apply hτ_nmem
    refine ⟨hτ_icc, ?_⟩
    by_cases h1 : I τ ≤ α.1
    · exact Or.inl h1
    · exact Or.inr (le_of_not_gt fun h2 ↦ hcon ⟨lt_of_not_ge h1, h2⟩)
  rcases ht₁_mem.2 with hle | hge
  · exact Or.inl ⟨t₁, ht₁_mem.1, hle, fun τ hτ ↦ (h_after τ hτ).2⟩
  · exact Or.inr ⟨t₁, ht₁_mem.1, hge, fun τ hτ ↦ (h_after τ hτ).1⟩

/-- Semigroup property of the non-ideal relay: evolving on `[0, s + u]` equals evolving on `[0, s]`
and then from `r(s)` on `[s, s + u]` (shifted by `s`). -/
theorem preisachState_add {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hI : ContinuousOn I (Set.Icc s (s + u))) {α : ℝ × ℝ} (hα : α.1 < α.2) :
    preisachState (preisachState r₀ I s) (fun τ ↦ I (s + τ)) u α =
      preisachState r₀ I (s + u) α := by
  classical
  have h0su : s ≤ s + u := le_add_of_nonneg_right hu
  by_cases hex : ∃ τ ∈ Set.Icc s (s + u), I τ ≤ α.1 ∨ α.2 ≤ I τ
  · rcases relayBranch_or_of_exists_outside h0su hI hα hex with
        ⟨t₁, ht₁, hle, hlt⟩ | ⟨t₁, ht₁, hge, hgt⟩
    · have h_lhs : relayBranch0 (fun τ ↦ I (s + τ)) u α := by
        refine ⟨t₁ - s, ⟨sub_nonneg.mpr ht₁.1, sub_le_iff_le_add'.mpr ht₁.2⟩, ?_, ?_⟩
        · simpa [add_sub_cancel] using hle
        · intro τ hτ
          exact hlt (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h_rhs : relayBranch0 I (s + u) α :=
        ⟨t₁, ⟨hs.trans ht₁.1, ht₁.2⟩, hle, hlt⟩
      rw [preisachState_eq_ite]
      symm
      rw [preisachState_eq_ite]
      symm
      rw [ite_eq_left h_lhs, ite_eq_left h_rhs]
    · have h_lhs1 : relayBranch1 (fun τ ↦ I (s + τ)) u α := by
        refine ⟨t₁ - s, ⟨sub_nonneg.mpr ht₁.1, sub_le_iff_le_add'.mpr ht₁.2⟩, ?_, ?_⟩
        · simpa [add_sub_cancel] using hge
        · intro τ hτ
          exact hgt (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h_rhs1 : relayBranch1 I (s + u) α :=
        ⟨t₁, ⟨hs.trans ht₁.1, ht₁.2⟩, hge, hgt⟩
      have h_lhs0 : ¬ relayBranch0 (fun τ ↦ I (s + τ)) u α :=
        fun h0 ↦ relayBranch_disjoint hα ⟨h0, h_lhs1⟩
      have h_rhs0 : ¬ relayBranch0 I (s + u) α :=
        fun h0 ↦ relayBranch_disjoint hα ⟨h0, h_rhs1⟩
      rw [preisachState_eq_ite]
      symm
      rw [preisachState_eq_ite]
      symm
      rw [ite_eq_right h_lhs0, ite_eq_left h_lhs1, ite_eq_right h_rhs0, ite_eq_left h_rhs1]
  · push Not at hex
    have h_inside : ∀ τ ∈ Set.Icc s (s + u), α.1 < I τ ∧ I τ < α.2 := hex
    have h_lhs : preisachState (preisachState r₀ I s) (fun τ ↦ I (s + τ)) u α =
        preisachState r₀ I s α := by
      apply preisachState_eq_init_of_mem_Ioo
      intro τ hτ
      exact h_inside (s + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [h_lhs]
    have hb0_iff : relayBranch0 I (s + u) α ↔ relayBranch0 I s α := by
      constructor
      · rintro ⟨t₁, ht₁, hle, hlt⟩
        have ht₁s : t₁ < s := by
          by_contra hge
          exact absurd hle (not_le_of_gt (h_inside t₁ ⟨le_of_not_gt hge, ht₁.2⟩).1)
        exact ⟨t₁, ⟨ht₁.1, ht₁s.le⟩, hle, fun τ hτ ↦ hlt τ ⟨hτ.1, hτ.2.trans h0su⟩⟩
      · rintro ⟨t₁, ht₁, hle, hlt⟩
        refine ⟨t₁, ⟨ht₁.1, ht₁.2.trans h0su⟩, hle, fun τ hτ ↦ ?_⟩
        by_cases hτs : τ ≤ s
        · exact hlt τ ⟨hτ.1, hτs⟩
        · exact (h_inside τ ⟨le_of_not_ge hτs, hτ.2⟩).2
    have hb1_iff : relayBranch1 I (s + u) α ↔ relayBranch1 I s α := by
      constructor
      · rintro ⟨t₁, ht₁, hge, hgt⟩
        have ht₁s : t₁ < s := by
          by_contra hge'
          exact absurd hge (not_le_of_gt (h_inside t₁ ⟨le_of_not_gt hge', ht₁.2⟩).2)
        exact ⟨t₁, ⟨ht₁.1, ht₁s.le⟩, hge, fun τ hτ ↦ hgt τ ⟨hτ.1, hτ.2.trans h0su⟩⟩
      · rintro ⟨t₁, ht₁, hge, hgt⟩
        refine ⟨t₁, ⟨ht₁.1, ht₁.2.trans h0su⟩, hge, fun τ hτ ↦ ?_⟩
        by_cases hτs : τ ≤ s
        · exact hgt τ ⟨hτ.1, hτs⟩
        · exact (h_inside τ ⟨le_of_not_ge hτs, hτ.2⟩).1
    rw [preisachState_eq_ite]
    symm
    rw [preisachState_eq_ite]
    symm
    simp_rw [hb0_iff, hb1_iff]

theorem preisachState_ne_imp_close {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {s t ε : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hI : ContinuousOn I (Set.Icc 0 (max s t)))
    (h_osc : ∀ τ ∈ Set.uIcc s t, |I τ - I t| ≤ ε)
    {α : ℝ × ℝ} (hα : α.1 < α.2) (hne : preisachState r₀ I s α ≠ preisachState r₀ I t α) :
    |α.1 - I t| ≤ ε ∨ |α.2 - I t| ≤ ε := by
  by_contra hnot
  push Not at hnot
  have hε : 0 ≤ ε := by simpa using h_osc t Set.right_mem_uIcc
  rcases lt_or_gt_of_ne (show α.1 - I t ≠ 0 from fun h ↦ by
    have : |α.1 - I t| = 0 := by rw [h, abs_zero]
    linarith [hnot.1]) with h1_neg | h1_pos
  · have hα1_lt : α.1 < I t - ε := by
      have : -(α.1 - I t) > ε := by simpa [abs_of_neg h1_neg] using hnot.1
      linarith
    rcases lt_or_gt_of_ne (show α.2 - I t ≠ 0 from fun h ↦ by
      have : |α.2 - I t| = 0 := by rw [h, abs_zero]
      linarith [hnot.2]) with h2_neg | h2_pos
    · have hα2_lt : α.2 < I t - ε := by
        have : -(α.2 - I t) > ε := by simpa [abs_of_neg h2_neg] using hnot.2
        linarith
      have hIs : α.2 ≤ I s := by
        have := (abs_le.mp (h_osc s Set.left_mem_uIcc)).1
        linarith
      have hIt : α.2 ≤ I t := by
        have := (abs_le.mp (h_osc t Set.right_mem_uIcc)).1
        linarith
      exact hne ((preisachState_eq_one_of_ge hs hα hIs).trans
        (preisachState_eq_one_of_ge ht hα hIt).symm)
    · have hα2_gt : I t + ε < α.2 := by
        have : α.2 - I t > ε := by simpa [abs_of_pos h2_pos] using hnot.2
        linarith
      have h_inside : ∀ τ ∈ Set.uIcc s t, α.1 < I τ ∧ I τ < α.2 := by
        intro τ hτ
        have hb := abs_le.mp (h_osc τ hτ)
        exact ⟨by linarith, by linarith⟩
      rcases le_total s t with hst | hts
      · have h_add := preisachState_add (r₀ := r₀) (I := I) hs (sub_nonneg.mpr hst)
          (hI.mono fun τ hτ ↦ ⟨hs.trans hτ.1, by linarith [hτ.2, le_max_right s t]⟩) hα
        have h_eq : preisachState (preisachState r₀ I s) (fun u ↦ I (s + u)) (t - s) α =
            preisachState r₀ I s α := by
          apply preisachState_eq_init_of_mem_Ioo
          intro u hu
          have hmem : s + u ∈ Set.uIcc s t := by
            rw [Set.uIcc_of_le hst]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact h_inside (s + u) hmem
        rw [h_eq, add_sub_cancel] at h_add
        exact hne h_add
      · have h_add := preisachState_add (r₀ := r₀) (I := I) ht (sub_nonneg.mpr hts)
          (hI.mono fun τ hτ ↦ ⟨ht.trans hτ.1, by linarith [hτ.2, le_max_left s t]⟩) hα
        have h_eq : preisachState (preisachState r₀ I t) (fun u ↦ I (t + u)) (s - t) α =
            preisachState r₀ I t α := by
          apply preisachState_eq_init_of_mem_Ioo
          intro u hu
          have hmem : t + u ∈ Set.uIcc s t := by
            rw [Set.uIcc_of_ge hts]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact h_inside (t + u) hmem
        rw [h_eq, add_sub_cancel] at h_add
        exact hne h_add.symm
  · have hα1_gt : I t + ε < α.1 := by
      have : α.1 - I t > ε := by simpa [abs_of_pos h1_pos] using hnot.1
      linarith
    have hIs : I s ≤ α.1 := by
      have := (abs_le.mp (h_osc s Set.left_mem_uIcc)).2
      linarith
    have hIt : I t ≤ α.1 := by
      have := (abs_le.mp (h_osc t Set.right_mem_uIcc)).2
      linarith
    exact hne ((preisachState_eq_zero_of_le hs hIs).trans
      (preisachState_eq_zero_of_le ht hIt).symm)

section RelayMeasurability

private noncomputable def maxOnIcc (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (I '' Set.Icc 0 t)

private noncomputable def minOnIcc (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (I '' Set.Icc 0 t)

private noncomputable def lastAbove (I : ℝ → ℝ) (t y : ℝ) : ℝ :=
  sSup (Set.Icc 0 t ∩ I ⁻¹' Set.Ici y)

private noncomputable def minAfterLastAbove (I : ℝ → ℝ) (t y : ℝ) : ℝ := by
  classical
  exact if y ≤ maxOnIcc I t then sInf (I '' Set.Icc (lastAbove I t y) t) else minOnIcc I t - 1

private lemma minAfterLastAbove_def (I : ℝ → ℝ) (t y : ℝ) :
    minAfterLastAbove I t y =
      @ite ℝ (y ≤ maxOnIcc I t) (Classical.propDecidable _)
        (sInf (I '' Set.Icc (lastAbove I t y) t)) (minOnIcc I t - 1) :=
  rfl

private lemma attained_maxOnIcc {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) :
    (∀ τ ∈ Set.Icc 0 t, I τ ≤ maxOnIcc I t) ∧ ∃ τ ∈ Set.Icc 0 t, I τ = maxOnIcc I t := by
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := ⟨0, ⟨le_rfl, ht⟩⟩
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hI
  have hbdd : BddAbove (I '' Set.Icc 0 t) := ⟨I τ₀, fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmax hτ⟩
  have hle : ∀ τ ∈ Set.Icc 0 t, I τ ≤ maxOnIcc I t :=
    fun τ hτ ↦ le_csSup hbdd ⟨τ, hτ, rfl⟩
  have heq : maxOnIcc I t = I τ₀ := by
    apply le_antisymm
    · exact csSup_le (hne.image I) (fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmax hτ)
    · exact hle τ₀ hτ₀
  exact ⟨hle, τ₀, hτ₀, heq.symm⟩

private lemma attained_minOnIcc {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) :
    (∀ τ ∈ Set.Icc 0 t, minOnIcc I t ≤ I τ) ∧ ∃ τ ∈ Set.Icc 0 t, I τ = minOnIcc I t := by
  have hne : (Set.Icc (0 : ℝ) t).Nonempty := ⟨0, ⟨le_rfl, ht⟩⟩
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hI
  have hbdd : BddBelow (I '' Set.Icc 0 t) := ⟨I τ₀, fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmin hτ⟩
  have hge : ∀ τ ∈ Set.Icc 0 t, minOnIcc I t ≤ I τ :=
    fun τ hτ ↦ csInf_le hbdd ⟨τ, hτ, rfl⟩
  have heq : minOnIcc I t = I τ₀ := by
    apply le_antisymm
    · exact hge τ₀ hτ₀
    · exact le_csInf (hne.image I) (fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmin hτ)
  exact ⟨hge, τ₀, hτ₀, heq.symm⟩

private lemma lastAbove_mem {I : ℝ → ℝ} {t y : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hy : y ≤ maxOnIcc I t) :
    lastAbove I t y ∈ Set.Icc 0 t ∧ y ≤ I (lastAbove I t y) ∧
      ∀ τ ∈ Set.Ioc (lastAbove I t y) t, I τ < y := by
  obtain ⟨_, τm, hτm, hτm_eq⟩ := attained_maxOnIcc ht hI
  let S : Set ℝ := Set.Icc 0 t ∩ I ⁻¹' Set.Ici y
  have hS_ne : S.Nonempty := ⟨τm, hτm, by change y ≤ I τm; linarith⟩
  have hS_closed : IsClosed S := hI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hS_bdd : BddAbove S := hS_compact.bddAbove
  have hmem : lastAbove I t y ∈ S := hS_compact.isClosed.csSup_mem hS_ne hS_bdd
  refine ⟨hmem.1, hmem.2, fun τ hτ ↦ ?_⟩
  by_contra hge
  have hτ_mem : τ ∈ S := ⟨⟨hmem.1.1.trans hτ.1.le, hτ.2⟩, le_of_not_gt hge⟩
  exact absurd (le_csSup hS_bdd hτ_mem) (not_le_of_gt hτ.1)

private lemma minAfterLastAbove_antitone {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) :
    Antitone (minAfterLastAbove I t) := by
  intro y₁ y₂ hy
  rw [minAfterLastAbove_def, minAfterLastAbove_def]
  by_cases h2 : y₂ ≤ maxOnIcc I t
  · have h1 : y₁ ≤ maxOnIcc I t := hy.trans h2
    rw [ite_eq_left h1, ite_eq_left h2]
    have hs1 := lastAbove_mem ht hI h1
    have hs2 := lastAbove_mem ht hI h2
    have h_last : lastAbove I t y₂ ≤ lastAbove I t y₁ := by
      refine le_csSup ?_ ⟨hs2.1, hy.trans hs2.2.1⟩
      exact ⟨t, fun _ h ↦ h.1.2⟩
    have h_sub : Set.Icc (lastAbove I t y₁) t ⊆ Set.Icc (lastAbove I t y₂) t :=
      fun τ hτ ↦ ⟨h_last.trans hτ.1, hτ.2⟩
    have hne1 : (I '' Set.Icc (lastAbove I t y₁) t).Nonempty :=
      ⟨I t, t, ⟨hs1.1.2, le_rfl⟩, rfl⟩
    obtain ⟨τ₀, hτ₀, hmin₀⟩ := isCompact_Icc.exists_isMinOn
      ⟨t, ⟨hs2.1.2, le_rfl⟩⟩ (hI.mono (fun τ hτ ↦ ⟨hs2.1.1.trans hτ.1, hτ.2⟩))
    have hbdd2 : BddBelow (I '' Set.Icc (lastAbove I t y₂) t) :=
      ⟨I τ₀, fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmin₀ hτ⟩
    exact csInf_le_csInf hbdd2 hne1 (Set.image_mono h_sub)
  · by_cases h1 : y₁ ≤ maxOnIcc I t
    · rw [ite_eq_left h1, ite_eq_right h2]
      have hs1 := lastAbove_mem ht hI h1
      have hne1 : (I '' Set.Icc (lastAbove I t y₁) t).Nonempty :=
        ⟨I t, t, ⟨hs1.1.2, le_rfl⟩, rfl⟩
      have hmin_le : minOnIcc I t - 1 ≤ minOnIcc I t := by linarith
      refine hmin_le.trans (le_csInf hne1 ?_)
      rintro z ⟨τ, hτ, rfl⟩
      exact (attained_minOnIcc ht hI).1 τ ⟨hs1.1.1.trans hτ.1, hτ.2⟩
    · rw [ite_eq_right h1, ite_eq_right h2]

private lemma minAfterLastAbove_attained {I : ℝ → ℝ} {t y : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hy : y ≤ maxOnIcc I t) :
    (∀ τ ∈ Set.Icc (lastAbove I t y) t, minAfterLastAbove I t y ≤ I τ) ∧
      ∃ τ ∈ Set.Icc (lastAbove I t y) t, I τ = minAfterLastAbove I t y := by
  have hs := lastAbove_mem ht hI hy
  have hne : (Set.Icc (lastAbove I t y) t).Nonempty := ⟨t, ⟨hs.1.2, le_rfl⟩⟩
  have hIc : ContinuousOn I (Set.Icc (lastAbove I t y) t) :=
    hI.mono (fun τ hτ ↦ ⟨hs.1.1.trans hτ.1, hτ.2⟩)
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hIc
  have hbdd : BddBelow (I '' Set.Icc (lastAbove I t y) t) :=
    ⟨I τ₀, fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmin hτ⟩
  rw [minAfterLastAbove_def, ite_eq_left hy]
  have hge : ∀ τ ∈ Set.Icc (lastAbove I t y) t, sInf (I '' Set.Icc (lastAbove I t y) t) ≤ I τ :=
    fun τ hτ ↦ csInf_le hbdd ⟨τ, hτ, rfl⟩
  have heq : sInf (I '' Set.Icc (lastAbove I t y) t) = I τ₀ := by
    apply le_antisymm (hge τ₀ hτ₀)
      (le_csInf (hne.image I) (fun z ⟨τ, hτ, hz⟩ ↦ hz ▸ hmin hτ))
  exact ⟨hge, τ₀, hτ₀, heq.symm⟩

private lemma relayBranch0_iff_of_halfPlane {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) {α : ℝ × ℝ} (hα : α.1 < α.2) :
    relayBranch0 I t α ↔
      @ite Prop (maxOnIcc I t < α.2) (Classical.propDecidable _)
        (minOnIcc I t ≤ α.1) (minAfterLastAbove I t α.2 ≤ α.1) := by
  by_cases hM : maxOnIcc I t < α.2
  · rw [ite_eq_left hM]
    constructor
    · rintro ⟨t₁, ht₁, hle, _⟩
      exact ((attained_minOnIcc ht hI).1 t₁ ht₁).trans hle
    · intro hle
      obtain ⟨t₁, ht₁, ht₁_eq⟩ := (attained_minOnIcc ht hI).2
      refine ⟨t₁, ht₁, ht₁_eq.symm ▸ hle, fun τ hτ ↦ ?_⟩
      exact lt_of_le_of_lt ((attained_maxOnIcc ht hI).1 τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩) hM
  · rw [ite_eq_right hM]
    have hy : α.2 ≤ maxOnIcc I t := le_of_not_gt hM
    have hs := lastAbove_mem ht hI hy
    constructor
    · rintro ⟨t₁, ht₁, hle, hlt⟩
      have hge : lastAbove I t α.2 ≤ t₁ := by
        by_contra hlt'
        exact absurd (hlt (lastAbove I t α.2) ⟨lt_of_not_ge hlt', hs.1.2⟩) (not_lt_of_ge hs.2.1)
      exact ((minAfterLastAbove_attained ht hI hy).1 t₁ ⟨hge, ht₁.2⟩).trans hle
    · intro hle
      obtain ⟨t₁, ht₁, ht₁_eq⟩ := (minAfterLastAbove_attained ht hI hy).2
      have ht₁_ne : t₁ ≠ lastAbove I t α.2 := by
        intro heq
        rw [heq] at ht₁_eq
        linarith [hs.2.1]
      have ht₁_gt : lastAbove I t α.2 < t₁ := lt_of_le_of_ne ht₁.1 ht₁_ne.symm
      refine ⟨t₁, ⟨hs.1.1.trans ht₁.1, ht₁.2⟩, ht₁_eq.symm ▸ hle, fun τ hτ ↦ ?_⟩
      exact hs.2.2 τ ⟨ht₁_gt.trans hτ.1, hτ.2⟩

private lemma relayBranch1_iff_of_halfPlane_le {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) {α : ℝ × ℝ} (hα : α.1 < α.2)
    (hy : α.2 ≤ maxOnIcc I t) :
    relayBranch1 I t α ↔ α.1 < minAfterLastAbove I t α.2 := by
  have hs := lastAbove_mem ht hI hy
  constructor
  · intro h1
    by_contra hle
    have h0 : relayBranch0 I t α := by
      rw [relayBranch0_iff_of_halfPlane ht hI hα, ite_eq_right (not_lt_of_ge hy)]
      exact le_of_not_gt hle
    exact relayBranch_disjoint hα ⟨h0, h1⟩
  · intro hlt
    refine ⟨lastAbove I t α.2, hs.1, hs.2.1, fun τ hτ ↦ ?_⟩
    exact lt_of_lt_of_le hlt ((minAfterLastAbove_attained ht hI hy).1 τ ⟨hτ.1.le, hτ.2⟩)

end RelayMeasurability

/-- Rotated-coordinate 1D slice bound for ordered relay states (`Im ≤ Ip ≤ Im + δ`). -/
theorem preisachState_ordered_slice_le {r₀m r₀p : (ℝ × ℝ) → ℝ} {Im Ip : ℝ → ℝ} {t δ v : ℝ}
    (ht : 0 ≤ t) (_hδ : 0 ≤ δ) (hv0 : 0 < v) (_hv1 : v ≤ 1 / 2)
    (hIm : ContinuousOn Im (Set.Icc 0 t)) (hIp : ContinuousOn Ip (Set.Icc 0 t))
    (hr₀m : IsCompatibleInit (Im 0) r₀m) (hr₀p : IsCompatibleInit (Ip 0) r₀p)
    (hI_le : ∀ τ ∈ Set.Icc 0 t, Im τ ≤ Ip τ)
    (hI_gap : ∀ τ ∈ Set.Icc 0 t, Ip τ ≤ Im τ + δ)
    (hr_le : ∀ α ∈ preisachTriangle, r₀m α ≤ r₀p α) :
    ∃ a₁ a₂ b₁ b₂ : ℝ,
      a₁ ≤ a₂ ∧ a₂ ≤ a₁ + δ ∧ b₁ ≤ b₂ ∧ b₂ ≤ b₁ + δ ∧
      ∀ u ∈ Set.Icc v (1 - v),
        preisachState r₀p Ip t (u - v, u + v) - preisachState r₀m Im t (u - v, u + v) ≤
          (r₀p (u - v, u + v) - r₀m (u - v, u + v)) +
          (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u +
          (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u := by
  classical
  let Am : Set ℝ := {u | relayBranch1 Im t (u - v, u + v)}
  let Ap : Set ℝ := {u | relayBranch1 Ip t (u - v, u + v)}
  let Bm : Set ℝ := {u | relayBranch0 Im t (u - v, u + v)}
  let Bp : Set ℝ := {u | relayBranch0 Ip t (u - v, u + v)}
  have hAm_sub : Am ⊆ Ap := by
    rintro u ⟨t₁, ht₁, hge, hgt⟩
    exact ⟨t₁, ht₁, hge.trans (hI_le t₁ ht₁),
      fun τ hτ ↦ lt_of_lt_of_le (hgt τ hτ) (hI_le τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩)⟩
  have hAp_shift : ∀ u ∈ Ap, u - δ ∈ Am := by
    rintro u ⟨t₁, ht₁, hge, hgt⟩
    refine ⟨t₁, ht₁, ?_, ?_⟩
    · have := hI_gap t₁ ht₁
      linarith
    · intro τ hτ
      have := hgt τ hτ
      have := hI_gap τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩
      linarith
  have hAm_down : ∀ {u u' : ℝ}, u' ≤ u → u ∈ Am → u' ∈ Am := by
    rintro u u' hu' ⟨t₁, ht₁, hge, hgt⟩
    exact ⟨t₁, ht₁, by linarith, fun τ hτ ↦ lt_of_le_of_lt (by linarith) (hgt τ hτ)⟩
  have hAp_down : ∀ {u u' : ℝ}, u' ≤ u → u ∈ Ap → u' ∈ Ap := by
    rintro u u' hu' ⟨t₁, ht₁, hge, hgt⟩
    exact ⟨t₁, ht₁, by linarith, fun τ hτ ↦ lt_of_le_of_lt (by linarith) (hgt τ hτ)⟩
  have hAm_ne : Am.Nonempty := by
    refine ⟨minOnIcc Im t - v - 1, 0, ⟨le_rfl, ht⟩, ?_, ?_⟩
    · have := (attained_minOnIcc ht hIm).1 0 ⟨le_rfl, ht⟩
      linarith
    · intro τ hτ
      have := (attained_minOnIcc ht hIm).1 τ ⟨hτ.1.le, hτ.2⟩
      linarith
  have hAp_ne : Ap.Nonempty := hAm_ne.mono hAm_sub
  have hAp_bdd : BddAbove Ap := by
    refine ⟨maxOnIcc Ip t - v, fun u hu ↦ ?_⟩
    rcases hu with ⟨t₁, ht₁, hge, _⟩
    have := (attained_maxOnIcc ht hIp).1 t₁ ht₁
    linarith
  have hAm_bdd : BddAbove Am := hAp_bdd.mono hAm_sub
  have hBp_sub : Bp ⊆ Bm := by
    rintro u ⟨t₁, ht₁, hle, hlt⟩
    exact ⟨t₁, ht₁, (hI_le t₁ ht₁).trans hle,
      fun τ hτ ↦ lt_of_le_of_lt (hI_le τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩) (hlt τ hτ)⟩
  have hBm_shift : ∀ u ∈ Bm, u + δ ∈ Bp := by
    rintro u ⟨t₁, ht₁, hle, hlt⟩
    refine ⟨t₁, ht₁, ?_, ?_⟩
    · have := hI_gap t₁ ht₁
      linarith
    · intro τ hτ
      have := hlt τ hτ
      have := hI_gap τ ⟨ht₁.1.trans hτ.1.le, hτ.2⟩
      linarith
  have hBp_up : ∀ {u u' : ℝ}, u ≤ u' → u ∈ Bp → u' ∈ Bp := by
    rintro u u' hu' ⟨t₁, ht₁, hle, hlt⟩
    exact ⟨t₁, ht₁, by linarith, fun τ hτ ↦ lt_of_lt_of_le (hlt τ hτ) (by linarith)⟩
  have hBp_ne : Bp.Nonempty := by
    refine ⟨maxOnIcc Ip t + v + 1, 0, ⟨le_rfl, ht⟩, ?_, ?_⟩
    · have := (attained_maxOnIcc ht hIp).1 0 ⟨le_rfl, ht⟩
      linarith
    · intro τ hτ
      have := (attained_maxOnIcc ht hIp).1 τ ⟨hτ.1.le, hτ.2⟩
      linarith
  have hBm_ne : Bm.Nonempty := hBp_ne.mono hBp_sub
  have hBm_bdd : BddBelow Bm := by
    refine ⟨minOnIcc Im t + v, fun u hu ↦ ?_⟩
    rcases hu with ⟨t₁, ht₁, hle, _⟩
    have := (attained_minOnIcc ht hIm).1 t₁ ht₁
    linarith
  have hBp_bdd : BddBelow Bp := hBm_bdd.mono hBp_sub
  let a₁ := sSup Am
  let a₂ := sSup Ap
  let b₁ := sInf Bm
  let b₂ := sInf Bp
  have ha12 : a₁ ≤ a₂ := csSup_le_csSup hAp_bdd hAm_ne hAm_sub
  have ha2_gap : a₂ ≤ a₁ + δ := by
    refine csSup_le hAp_ne fun u hu ↦ ?_
    have : u - δ ≤ a₁ := le_csSup hAm_bdd (hAp_shift u hu)
    linarith
  have hb12 : b₁ ≤ b₂ := csInf_le_csInf hBm_bdd hBp_ne hBp_sub
  have hb2_gap : b₂ ≤ b₁ + δ := by
    have : b₂ - δ ≤ b₁ := by
      refine le_csInf hBm_ne fun u hu ↦ ?_
      have : b₂ ≤ u + δ := csInf_le hBp_bdd (hBm_shift u hu)
      linarith
    linarith
  refine ⟨a₁, a₂, b₁, b₂, ha12, ha2_gap, hb12, hb2_gap, fun u hu ↦ ?_⟩
  have htri : (u - v, u + v) ∈ preisachTriangle :=
    ⟨by linarith [hu.1], by linarith, by linarith [hu.2]⟩
  have hα : (u - v : ℝ) < u + v := by linarith
  have hRp_01 := preisachState_mem_zero_one htri hr₀p (I := Ip) (t := t)
  have hRm_01 := preisachState_mem_zero_one htri hr₀m (I := Im) (t := t)
  have hr_diff_nonneg : 0 ≤ r₀p (u - v, u + v) - r₀m (u - v, u + v) :=
    sub_nonneg.mpr (hr_le _ htri)
  have h_ind1_nonneg : 0 ≤ (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h_ind2_nonneg : 0 ≤ (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rcases hRp_01 with hRp0 | hRp1
  · rcases hRm_01 with hRm0 | hRm1
    · rw [hRp0, hRm0, sub_zero]; linarith
    · rw [hRp0, hRm1]; linarith
  · rcases hRm_01 with hRm0 | hRm1
    · rw [hRp1, hRm0, sub_zero]
      by_cases huAp : u ∈ Ap
      · have huAm : u ∉ Am := by
          intro hmem
          have hmem' : relayBranch1 Im t (u - v, u + v) := hmem
          have h0m : ¬ relayBranch0 Im t (u - v, u + v) :=
            fun h0 ↦ relayBranch_disjoint hα ⟨h0, hmem'⟩
          have h1_eq : preisachState r₀m Im t (u - v, u + v) = 1 := by
            rw [preisachState_eq_ite, ite_eq_right h0m, ite_eq_left hmem']
          linarith [h1_eq, hRm0]
        have hu_mem : u ∈ Set.Icc a₁ a₂ := by
          refine ⟨?_, le_csSup hAp_bdd huAp⟩
          by_contra hlt
          obtain ⟨w, hw_mem, hwu⟩ := exists_lt_of_lt_csSup hAm_ne (lt_of_not_ge hlt)
          exact huAm (hAm_down hwu.le hw_mem)
        have hind : (Set.Icc a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) u = 1 :=
          Set.indicator_of_mem hu_mem _
        linarith
      · have h_nBp : u ∉ Bp := by
          intro hmem
          have hmem' : relayBranch0 Ip t (u - v, u + v) := hmem
          have h0_eq : preisachState r₀p Ip t (u - v, u + v) = 0 := by
            rw [preisachState_eq_ite, ite_eq_left hmem']
          linarith [h0_eq, hRp1]
        have huAp' : ¬ relayBranch1 Ip t (u - v, u + v) := huAp
        have h_nBp' : ¬ relayBranch0 Ip t (u - v, u + v) := h_nBp
        have hrp_one : r₀p (u - v, u + v) = 1 := by
          have h_eq := preisachState_eq_ite r₀p Ip t (u - v, u + v)
          rw [ite_eq_right h_nBp', ite_eq_right huAp'] at h_eq
          linarith
        by_cases huBm : u ∈ Bm
        · have hu_mem : u ∈ Set.Icc b₁ b₂ := by
            refine ⟨csInf_le hBm_bdd huBm, ?_⟩
            by_contra hlt
            obtain ⟨w, hw_mem, hwu⟩ := exists_lt_of_csInf_lt hBp_ne (lt_of_not_ge hlt)
            exact h_nBp (hBp_up hwu.le hw_mem)
          have hind : (Set.Icc b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) u = 1 :=
            Set.indicator_of_mem hu_mem _
          linarith
        · have hu_nAm : ¬ relayBranch1 Im t (u - v, u + v) := fun h ↦ huAp (hAm_sub h)
          have huBm' : ¬ relayBranch0 Im t (u - v, u + v) := huBm
          have hrm_zero : r₀m (u - v, u + v) = 0 := by
            have h_eq := preisachState_eq_ite r₀m Im t (u - v, u + v)
            rw [ite_eq_right huBm', ite_eq_right hu_nAm] at h_eq
            linarith
          linarith
    · rw [hRp1, hRm1, sub_self]; linarith

/-- Measurability of `α ↦ preisachState r₀ I t α` on the full Preisach plane `ℝ × ℝ`
whenever `I` is continuous on `[0, t]` and `r₀` is measurable. -/
theorem measurable_preisachState {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : Measurable r₀) :
    Measurable (preisachState r₀ I t) := by
  classical
  let μ := minAfterLastAbove I t
  have hμ_meas : Measurable μ := (minAfterLastAbove_antitone ht hI).measurable
  let M := maxOnIcc I t
  let m := minOnIcc I t
  let g : ℝ × ℝ → ℝ := fun α ↦
    if α.1 < α.2 then
      if M < α.2 then (if m ≤ α.1 then 0 else r₀ α)
      else (if μ α.2 ≤ α.1 then 0 else 1)
    else
      if I t ≤ α.1 then 0 else if α.2 ≤ I t then 1 else r₀ α
  have hg_meas : Measurable g := by
    refine Measurable.ite measurableSet_preisachHalfPlane ?_ ?_
    · refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ ?_
      · exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
          measurable_const hr₀
      · exact Measurable.ite (measurableSet_le (hμ_meas.comp measurable_snd) measurable_fst)
          measurable_const measurable_const
    · refine Measurable.ite (measurableSet_le measurable_const measurable_fst)
        measurable_const ?_
      exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
        measurable_const hr₀
  have h_eq : preisachState r₀ I t = g := by
    ext α
    rw [preisachState_eq_ite]
    by_cases hα : α.1 < α.2
    · simp only [g, ite_eq_left hα]
      by_cases hM : M < α.2
      · simp only [ite_eq_left hM]
        have hb0 : relayBranch0 I t α ↔ m ≤ α.1 := by
          simpa [M, m, hM] using relayBranch0_iff_of_halfPlane ht hI hα
        have hb1 : ¬ relayBranch1 I t α := by
          rintro ⟨t₁, ht₁, hge, _⟩
          exact absurd ((attained_maxOnIcc ht hI).1 t₁ ht₁) (not_le_of_gt (lt_of_lt_of_le hM hge))
        rw [hb0, ite_eq_right hb1]
      · simp only [ite_eq_right hM]
        have hy : α.2 ≤ M := le_of_not_gt hM
        have hb0 : relayBranch0 I t α ↔ μ α.2 ≤ α.1 := by
          simpa [M, μ, hM] using relayBranch0_iff_of_halfPlane ht hI hα
        have hb1 : relayBranch1 I t α ↔ α.1 < μ α.2 :=
          relayBranch1_iff_of_halfPlane_le ht hI hα hy
        rw [hb0, hb1]
        split_ifs with h1 h2 <;> try rfl
        exact absurd (lt_of_not_ge h1) (not_lt_of_ge (le_of_not_gt h2))
    · have hα' : α.2 ≤ α.1 := le_of_not_gt hα
      simp only [g, ite_eq_right hα]
      have hb0 : relayBranch0 I t α ↔ I t ≤ α.1 := by
        constructor
        · rintro ⟨t₁, ht₁, hle, hlt⟩
          rcases eq_or_lt_of_le ht₁.2 with rfl | hlt_t
          · exact hle
          · exact (hlt t ⟨hlt_t, le_rfl⟩).le.trans hα'
        · intro hle
          exact ⟨t, ⟨ht, le_rfl⟩, hle, fun _ hτ ↦ absurd hτ.1 (not_lt_of_ge hτ.2)⟩
      have hb1 : relayBranch1 I t α ↔ α.2 ≤ I t := by
        constructor
        · rintro ⟨t₁, ht₁, hge, hgt⟩
          rcases eq_or_lt_of_le ht₁.2 with rfl | hlt_t
          · exact hge
          · exact hα'.trans (hgt t ⟨hlt_t, le_rfl⟩).le
        · intro hge
          exact ⟨t, ⟨ht, le_rfl⟩, hge, fun _ hτ ↦ absurd hτ.1 (not_lt_of_ge hτ.2)⟩
      simp_rw [hb0, hb1]
  rwa [h_eq]

/-- Compatibility of the relay state persists at all times `t ≥ 0` for continuous inputs. -/
theorem isCompatibleInit_preisachState {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : ContinuousOn I (Set.Icc 0 t)) (hr₀ : IsCompatibleInit (I 0) r₀) :
    IsCompatibleInit (I t) (preisachState r₀ I t) := by
  refine ⟨measurable_preisachState ht hI hr₀.1, fun α hα ↦ ⟨?_, ?_, ?_⟩⟩
  · exact preisachState_mem_zero_one hα hr₀
  · exact fun hle ↦ preisachState_eq_zero_of_le ht hle
  · exact fun hge ↦ preisachState_eq_one_of_ge ht hα.2.1 hge

private lemma preisachState_const_subinterval {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hI : ContinuousOn I (Set.Icc 0 b)) {α : ℝ × ℝ}
    (hα : α.1 < α.2)
    (h_small : ∀ τ ∈ Set.Icc a b, ∀ τ' ∈ Set.Icc a b, |I τ - I τ'| < α.2 - α.1) :
    ∃ s ∈ Set.Icc a b,
      (∀ t ∈ Set.Ico a s, preisachState r₀ I t α = preisachState r₀ I a α) ∧
      (∀ t ∈ Set.Icc s b, preisachState r₀ I t α = preisachState r₀ I s α) := by
  classical
  have hIab : ContinuousOn I (Set.Icc a b) := hI.mono (fun τ hτ ↦ ⟨ha.trans hτ.1, hτ.2⟩)
  by_cases h_below : ∃ τ ∈ Set.Icc a b, I τ ≤ α.1
  · have h_nupper : ∀ τ ∈ Set.Icc a b, I τ < α.2 := by
      intro τ hτ
      rcases h_below with ⟨τ₀, hτ₀, hle⟩
      have hd := h_small τ hτ τ₀ hτ₀
      linarith [(abs_lt.mp hd).2]
    let S : Set ℝ := Set.Icc a b ∩ I ⁻¹' Set.Iic α.1
    have hS_ne : S.Nonempty := by
      rcases h_below with ⟨τ₀, hτ₀, hle⟩
      exact ⟨τ₀, hτ₀, hle⟩
    have hS_closed : IsClosed S := hIab.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    let s := sInf S
    have hs_mem : s ∈ S := hS_compact.isClosed.csInf_mem hS_ne hS_compact.bddBelow
    refine ⟨s, hs_mem.1, ?_, ?_⟩
    · intro t ht
      have ht_ge : a ≤ t := ht.1
      have ht_le : t ≤ b := ht.2.le.trans hs_mem.1.2
      have h_add := preisachState_add (r₀ := r₀) (I := I) ha (sub_nonneg.mpr ht_ge)
        (hI.mono fun τ hτ ↦ ⟨ha.trans hτ.1, by linarith [hτ.2, ht_le]⟩) hα
      have h_id : preisachState (preisachState r₀ I a) (fun u ↦ I (a + u)) (t - a) α =
          preisachState r₀ I a α := by
        apply preisachState_eq_init_of_mem_Ioo
        intro u hu
        have hau_mem : a + u ∈ Set.Icc a b := ⟨by linarith [hu.1], by linarith [hu.2, ht_le]⟩
        have hau_lt : a + u < s := by linarith [hu.2, ht.2]
        have h_nmem : a + u ∉ S := fun h ↦ not_lt_of_ge (csInf_le hS_compact.bddBelow h) hau_lt
        refine ⟨lt_of_not_ge fun hle ↦ h_nmem ⟨hau_mem, hle⟩, h_nupper (a + u) hau_mem⟩
      rw [h_id] at h_add
      simpa [add_sub_cancel] using h_add.symm
    · intro t ht
      have hs0 : 0 ≤ s := ha.trans hs_mem.1.1
      have h_s0 : preisachState r₀ I s α = 0 := preisachState_eq_zero_of_le hs0 hs_mem.2
      have h_t0 : preisachState r₀ I t α = 0 := by
        rw [preisachState_eq_ite]
        exact ite_eq_left ⟨s, ⟨hs0, ht.1⟩, hs_mem.2, fun τ hτ ↦
          h_nupper τ ⟨hs_mem.1.1.trans hτ.1.le, hτ.2.trans ht.2⟩⟩
      rw [h_t0, h_s0]
  · push Not at h_below
    have h_nlower : ∀ τ ∈ Set.Icc a b, α.1 < I τ := h_below
    by_cases h_above : ∃ τ ∈ Set.Icc a b, α.2 ≤ I τ
    · let S : Set ℝ := Set.Icc a b ∩ I ⁻¹' Set.Ici α.2
      have hS_ne : S.Nonempty := by
        rcases h_above with ⟨τ₀, hτ₀, hge⟩
        exact ⟨τ₀, hτ₀, hge⟩
      have hS_closed : IsClosed S := hIab.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_compact : IsCompact S :=
        isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
      let s := sInf S
      have hs_mem : s ∈ S := hS_compact.isClosed.csInf_mem hS_ne hS_compact.bddBelow
      refine ⟨s, hs_mem.1, ?_, ?_⟩
      · intro t ht
        have ht_ge : a ≤ t := ht.1
        have ht_le : t ≤ b := ht.2.le.trans hs_mem.1.2
        have h_add := preisachState_add (r₀ := r₀) (I := I) ha (sub_nonneg.mpr ht_ge)
          (hI.mono fun τ hτ ↦ ⟨ha.trans hτ.1, by linarith [hτ.2, ht_le]⟩) hα
        have h_id : preisachState (preisachState r₀ I a) (fun u ↦ I (a + u)) (t - a) α =
            preisachState r₀ I a α := by
          apply preisachState_eq_init_of_mem_Ioo
          intro u hu
          have hau_mem : a + u ∈ Set.Icc a b := ⟨by linarith [hu.1], by linarith [hu.2, ht_le]⟩
          have hau_lt : a + u < s := by linarith [hu.2, ht.2]
          have h_nmem : a + u ∉ S := fun h ↦ not_lt_of_ge (csInf_le hS_compact.bddBelow h) hau_lt
          refine ⟨h_nlower (a + u) hau_mem, lt_of_not_ge fun hge ↦ h_nmem ⟨hau_mem, hge⟩⟩
        rw [h_id] at h_add
        simpa [add_sub_cancel] using h_add.symm
      · intro t ht
        have hs0 : 0 ≤ s := ha.trans hs_mem.1.1
        have h_s1 : preisachState r₀ I s α = 1 := preisachState_eq_one_of_ge hs0 hα hs_mem.2
        have h_t1 : preisachState r₀ I t α = 1 := by
          have hb1 : relayBranch1 I t α := ⟨s, ⟨hs0, ht.1⟩, hs_mem.2, fun τ hτ ↦
            h_nlower τ ⟨hs_mem.1.1.trans hτ.1.le, hτ.2.trans ht.2⟩⟩
          have hn0 : ¬ relayBranch0 I t α := fun h0 ↦ relayBranch_disjoint hα ⟨h0, hb1⟩
          rw [preisachState_eq_ite]
          rw [ite_eq_right hn0, ite_eq_left hb1]
        rw [h_t1, h_s1]
    · push Not at h_above
      refine ⟨b, ⟨hab, le_rfl⟩, ?_, ?_⟩
      · intro t ht
        have ht_le : t ≤ b := ht.2.le
        have h_add := preisachState_add (r₀ := r₀) (I := I) ha (sub_nonneg.mpr ht.1)
          (hI.mono fun τ hτ ↦ ⟨ha.trans hτ.1, by linarith [hτ.2, ht_le]⟩) hα
        have h_id : preisachState (preisachState r₀ I a) (fun u ↦ I (a + u)) (t - a) α =
            preisachState r₀ I a α := by
          apply preisachState_eq_init_of_mem_Ioo
          intro u hu
          have hau_mem : a + u ∈ Set.Icc a b := ⟨by linarith [hu.1], by linarith [hu.2, ht_le]⟩
          exact ⟨h_nlower (a + u) hau_mem, h_above (a + u) hau_mem⟩
        rw [h_id] at h_add
        simpa [add_sub_cancel] using h_add.symm
      · intro t ht
        have htb : t = b := le_antisymm ht.2 ht.1
        rw [htb]

/-- Finite-jump property of a non-ideal relay: on any compact time interval `[t₀, t₁]`,
the trajectory `t ↦ preisachState r₀ I t α` takes only finitely many constant pieces on a
strictly increasing finite partition `t₀ = τ₀ < τ₁ < ... < τₙ = t₁`. -/
theorem exists_finite_partition_preisachState {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ}
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (hI : ContinuousOn I (Set.Icc 0 t₁))
    {α : ℝ × ℝ} (hα : α.1 < α.2) :
    ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ),
      StrictMono τ ∧ τ 0 = t₀ ∧ τ ⟨n, Nat.lt_succ_self n⟩ = t₁ ∧
      ∀ k : Fin n, ∃ c : ℝ,
        ∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), preisachState r₀ I t α = c := by
  rcases eq_or_lt_of_le ht₀₁ with rfl | ht_lt
  · refine ⟨0, fun _ ↦ t₀, fun i j hij ↦ absurd hij (not_lt_of_ge (by omega)), rfl, rfl, ?_⟩
    intro k
    exact Fin.elim0 k
  · have h_uc : UniformContinuousOn I (Set.Icc 0 t₁) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hI
    rw [Metric.uniformContinuousOn_iff] at h_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := h_uc (α.2 - α.1) (sub_pos.mpr hα)
    obtain ⟨N, hN⟩ := exists_nat_gt ((t₁ - t₀) / δ)
    have hN_pos : 0 < N := by
      by_contra hN0
      have hN_zero : N = 0 := Nat.eq_zero_of_not_pos hN0
      rw [hN_zero, Nat.cast_zero] at hN
      have hpos : 0 < (t₁ - t₀) / δ := div_pos (sub_pos.mpr ht_lt) hδ_pos
      linarith
    let step : ℝ := (t₁ - t₀) / N
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr ht_lt) (Nat.cast_pos.mpr hN_pos)
    have hstep_lt : step < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      calc t₁ - t₀ = ((t₁ - t₀) / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ < (N : ℝ) * δ := mul_lt_mul_of_pos_right hN hδ_pos
        _ = δ * (N : ℝ) := mul_comm _ _
    let grid : ℕ → ℝ := fun j ↦ t₀ + (j : ℝ) * step
    have h_grid_mono : ∀ j, grid j < grid (j + 1) := by
      intro j
      simp only [grid, Nat.cast_add, Nat.cast_one]
      linarith
    have h_grid_0 : grid 0 = t₀ := by simp [grid]
    have h_grid_N : grid N = t₁ := by
      simp only [grid, step]
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
      ring
    have h_extend : ∀ {n : ℕ} (τ : Fin (n + 1) → ℝ) (hτ : StrictMono τ)
        (b : ℝ) (hab : τ ⟨n, Nat.lt_succ_self n⟩ < b)
        (h_part : ∀ k : Fin n, ∃ c : ℝ,
          ∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), preisachState r₀ I t α = c)
        (h_const : ∃ c : ℝ, ∀ t ∈ Set.Ico (τ ⟨n, Nat.lt_succ_self n⟩) b,
          preisachState r₀ I t α = c),
        ∃ (m : ℕ) (τ' : Fin (m + 1) → ℝ),
          StrictMono τ' ∧ τ' 0 = τ 0 ∧ τ' ⟨m, Nat.lt_succ_self m⟩ = b ∧
          ∀ k : Fin m, ∃ c : ℝ,
            ∀ t ∈ Set.Ico (τ' k.castSucc) (τ' k.succ), preisachState r₀ I t α = c := by
      intro n τ hτ b hab h_part h_const
      refine ⟨n + 1, Fin.snoc τ b, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (lt_irrefl _)
          | cast i' =>
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact lt_of_le_of_lt (hτ.monotone (Fin.le_last i')) hab
        | cast j' =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
          | cast i' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hτ (Fin.castSucc_lt_castSucc_iff.mp hij)
      · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
        rw [h0, Fin.snoc_castSucc]
      · dsimp [Fin.snoc]
        split_ifs with hlt
        · exact absurd hlt (lt_irrefl _)
        · rfl
      · intro k
        induction k using Fin.lastCases with
        | last =>
          rcases h_const with ⟨c, hc⟩
          refine ⟨c, fun t ht ↦ hc t ?_⟩
          have h1 : (Fin.last n).castSucc = (Fin.last n : Fin (n + 1)).castSucc := rfl
          have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
          rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_last] at ht
          exact ht
        | cast k' =>
          rcases h_part k' with ⟨c, hc⟩
          refine ⟨c, fun t ht ↦ hc t ?_⟩
          have h2 : (k'.castSucc).succ = (k'.succ).castSucc := rfl
          rw [Fin.snoc_castSucc, h2, Fin.snoc_castSucc] at ht
          exact ht
    have h_ind : ∀ j : ℕ, j ≤ N →
        ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ),
          StrictMono τ ∧ τ 0 = t₀ ∧ τ ⟨n, Nat.lt_succ_self n⟩ = grid j ∧
          ∀ k : Fin n, ∃ c : ℝ,
            ∀ t ∈ Set.Ico (τ k.castSucc) (τ k.succ), preisachState r₀ I t α = c := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨0, fun _ ↦ t₀, fun a b hab ↦ absurd hab (not_lt_of_ge (by omega)), rfl, ?_, ?_⟩
        · simp [h_grid_0]
        · intro k; exact Fin.elim0 k
      | succ j ih =>
        obtain ⟨n, τ, hτ, h0, hlast, hpart⟩ := ih (Nat.le_of_succ_le hj)
        have h_ga_nonneg : 0 ≤ grid j := by
          have : 0 ≤ (j : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
          linarith [ht₀, show grid j = t₀ + (j : ℝ) * step from rfl]
        have h_gb_le : grid (j + 1) ≤ t₁ := by
          rw [← h_grid_N]
          simp only [grid]
          have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
          nlinarith [hstep_pos]
        have h_small : ∀ x ∈ Set.Icc (grid j) (grid (j + 1)),
            ∀ y ∈ Set.Icc (grid j) (grid (j + 1)), |I x - I y| < α.2 - α.1 := by
          intro x hx y hy
          have hx0 : x ∈ Set.Icc 0 t₁ := ⟨h_ga_nonneg.trans hx.1, hx.2.trans h_gb_le⟩
          have hy0 : y ∈ Set.Icc 0 t₁ := ⟨h_ga_nonneg.trans hy.1, hy.2.trans h_gb_le⟩
          have hdist : dist x y < δ := by
            rw [Real.dist_eq, abs_lt]
            have hsub : grid (j + 1) - grid j = step := by
              simp only [grid, Nat.cast_add, Nat.cast_one]; ring
            constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
          simpa [Real.dist_eq] using hδ x hx0 y hy0 hdist
        obtain ⟨s, hs_mem, hs_left, hs_right⟩ := preisachState_const_subinterval h_ga_nonneg
          (h_grid_mono j).le (hI.mono fun z hz ↦ ⟨hz.1, hz.2.trans h_gb_le⟩) hα h_small
        rcases eq_or_lt_of_le hs_mem.1 with hs_eq_a | hs_gt_a
        · obtain ⟨m, τ', hτ', h0', hlast', hpart'⟩ :=
            h_extend τ hτ (grid (j + 1)) (hlast.symm ▸ h_grid_mono j) hpart
              ⟨preisachState r₀ I s α, fun t ht ↦ hs_right t
                ⟨hs_eq_a.symm ▸ hlast ▸ ht.1, ht.2.le⟩⟩
          exact ⟨m, τ', hτ', h0'.trans h0, hlast', hpart'⟩
        · rcases eq_or_lt_of_le hs_mem.2 with hs_eq_b | hs_lt_b
          · obtain ⟨m, τ', hτ', h0', hlast', hpart'⟩ :=
              h_extend τ hτ (grid (j + 1)) (hlast.symm ▸ h_grid_mono j) hpart
                ⟨preisachState r₀ I (grid j) α, fun t ht ↦ hs_left t
                  ⟨hlast ▸ ht.1, hs_eq_b ▸ ht.2⟩⟩
            exact ⟨m, τ', hτ', h0'.trans h0, hlast', hpart'⟩
          · obtain ⟨n', τ', hτ', h0', hlast', hpart'⟩ :=
              h_extend τ hτ s (hlast.symm ▸ hs_gt_a) hpart
                ⟨preisachState r₀ I (grid j) α, fun t ht ↦ hs_left t ⟨hlast ▸ ht.1, ht.2⟩⟩
            obtain ⟨n'', τ'', hτ'', h0'', hlast'', hpart''⟩ :=
              h_extend τ' hτ' (grid (j + 1)) (hlast'.symm ▸ hs_lt_b) hpart'
                ⟨preisachState r₀ I s α, fun t ht ↦ hs_right t ⟨hlast' ▸ ht.1, ht.2.le⟩⟩
            exact ⟨n'', τ'', hτ'', h0''.trans (h0'.trans h0), hlast'', hpart''⟩
    obtain ⟨n, τ, hτ, h0, hlast, hpart⟩ := h_ind N le_rfl
    exact ⟨n, τ, hτ, h0, hlast.trans h_grid_N, hpart⟩

end Papers.arxiv_2103_07989
