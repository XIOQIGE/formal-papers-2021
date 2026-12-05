module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.VariationalSPDE.Solution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Papers.arxiv_2102_10943.HilbertSchmidtProj

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measurability, Closedness, Drift Integrability, and CFWD Weak Solutions

This module formalizes Lemmas 2.1 and 2.2 (`lem:measurability`, `lem:closabilityofA`) from
Section 2 of Vitalii Konarovskyi's preprint *On Number of Particles in Coalescing-Fragmentating
Wasserstein Dynamics* (`arXiv:2102.10943`), Borel measurability and Bochner integrability of the
projection drift `s ↦ ξ - pr_{X_s} ξ`, and the weak solution predicate `IsCFWDWeakSolution`
for Equation `(1)`:

1. **Lemma 2.1 (`lem:measurability`)**: `lem_measurability` and
   `measurable_iSup_distinctValuesCount_process`.
2. **Lemma 2.2 (`lem:closabilityofA`)**: `lem_closabilityofA`.
3. **Drift measurability and continuity**: `stronglyMeasurable_projCLM_apply`,
   `integrableOn_sub_projCLM`, and `continuous_integral_sub_projCLM`.
4. **CFWD weak solutions (`IsCFWDWeakSolution`)**: Equation `(1)` of `arXiv:2102.10943`, together
   with path continuity of the stochastic integral and almost-sure simultaneous validity for all
   `t ≥ 0` (`IsCFWDWeakSolution.exists_stochasticIntegral_ae_forall`).

## Main declarations

* `Papers.«arxiv-2102.10943».lem_measurability`
* `Papers.«arxiv-2102.10943».lem_closabilityofA`
* `Papers.«arxiv-2102.10943».stronglyMeasurable_projCLM_apply`
* `Papers.«arxiv-2102.10943».continuous_integral_sub_projCLM`
* `Papers.«arxiv-2102.10943».IsCFWDWeakSolution`
* `Papers.«arxiv-2102.10943».IsCFWDWeakSolution.exists_stochasticIntegral_ae_forall`

## Source correspondence

* `Konarovskyi.tex`, Section 1 (Equation `(1)`) and Section 2
  (`lem:measurability`, `lem:closabilityofA`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

/-! ### Lemma 2.1 (`lem:measurability`) and Lemma 2.2 (`lem:closabilityofA`) -/

/-- The map `f ↦ ⨆ t : Set.Icc a b, (♯(f t)).toENNReal` is lower semicontinuous on
`C(Set.Icc a b, L₂↑)`. -/
theorem lowerSemicontinuous_iSup_distinctValuesCount (a b : ℝ≥0) :
    LowerSemicontinuous
      (fun f : C(Set.Icc a b, L2Monotone) ↦
        ⨆ t : Set.Icc a b, (distinctValuesCount (f t).1).toENNReal) :=
  lowerSemicontinuous_iSup fun t ↦
    lowerSemicontinuous_distinctValuesCount.comp (continuous_eval_const t)

/-- **Lemma 2.1 (`lem:measurability`)**: For each `a b : ℝ≥0`, the map
`f ↦ sup_{t ∈ [a, b]} ♯(f t)` from `C([a, b], L₂↑)` to `ℝ≥0∞` is Borel measurable. -/
theorem lem_measurability (a b : ℝ≥0) :
    Measurable
      (fun f : C(Set.Icc a b, L2Monotone) ↦
        ⨆ t : Set.Icc a b, (distinctValuesCount (f t).1).toENNReal) :=
  (lowerSemicontinuous_iSup_distinctValuesCount a b).measurable

/-- Hilbert–Schmidt energy version of **Lemma 2.1 (`lem:measurability`)**. -/
theorem lem_measurability_hsEnergy {ι : Type*} (b₀ : HilbertBasis ι ℝ L2Unit) (a b : ℝ≥0) :
    Measurable
      (fun f : C(Set.Icc a b, L2Monotone) ↦
        ⨆ t : Set.Icc a b, (projCLM (f t).1).hilbertSchmidtEnergy b₀) := by
  simpa only [hilbertSchmidtEnergy_projCLM] using lem_measurability a b

/-- Norm form of **Lemma 2.1 (`lem:measurability`)**: `f ↦ ⨆ t ∈ [a, b], ‖pr_{f t}‖_HS` is Borel
measurable into `ℝ≥0∞`. -/
theorem lem_measurability_hsNorm {ι : Type*} (b₀ : HilbertBasis ι ℝ L2Unit) (a b : ℝ≥0) :
    Measurable
      (fun f : C(Set.Icc a b, L2Monotone) ↦
        ⨆ t : Set.Icc a b, ((projCLM (f t).1).hilbertSchmidtEnergy b₀) ^ (1 / 2 : ℝ)) := by
  refine (lowerSemicontinuous_iSup fun t ↦ ?_).measurable
  exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
    ((lowerSemicontinuous_hilbertSchmidtEnergy_projCLM b₀).comp (continuous_eval_const t))
    fun _ _ h ↦ ENNReal.rpow_le_rpow h (by positivity)

theorem iSup_le_iff_dense {α : Type*} [TopologicalSpace α] {D : Set α} (hD : Dense D)
    {φ : α → ℝ≥0∞} (hφ : LowerSemicontinuous φ) (c : ℝ≥0∞) :
    (⨆ x : α, φ x) ≤ c ↔ ∀ x ∈ D, φ x ≤ c := by
  constructor
  · intro hle x _
    exact (le_iSup φ x).trans hle
  · intro hD_le
    refine iSup_le fun x ↦ ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨d, hdD, hcd⟩ := hD.exists_mem_open (hφ.isOpen_preimage c) ⟨x, hlt⟩
    exact absurd (hD_le d hdD) (not_le.mpr hcd)

theorem iSup_eq_iSup_dense {α : Type*} [TopologicalSpace α] {q : ℕ → α} (hq : DenseRange q)
    {φ : α → ℝ≥0∞} (hφ : LowerSemicontinuous φ) :
    (⨆ x : α, φ x) = ⨆ n : ℕ, φ (q n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ le_iSup φ (q n))
  exact (iSup_le_iff_dense hq hφ _).mpr fun x ⟨n, hn⟩ ↦ hn ▸ le_iSup (fun m ↦ φ (q m)) n

/-- Measurability of `ω ↦ ⨆ t ∈ [a, b], (♯(X t ω)).toENNReal` for any adapted continuous
`L₂↑`-valued process `X`. -/
theorem measurable_iSup_distinctValuesCount_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → L2Monotone} (hXm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω ↦ (X t ω).1))
    (hXc : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) {a b : ℝ≥0} (hab : a ≤ b) :
    Measurable (fun ω ↦ ⨆ t : Set.Icc a b, (distinctValuesCount (X t.1 ω).1).toENNReal) := by
  let _ : MeasurableSpace L2Unit := borel L2Unit
  have _ : BorelSpace L2Unit := ⟨rfl⟩
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Set.Icc a b)
  have heq (ω : Ω) :
      (⨆ t : Set.Icc a b, (distinctValuesCount (X t.1 ω).1).toENNReal) =
        ⨆ n : ℕ, (distinctValuesCount (X (q n).1 ω).1).toENNReal := by
    have hlsc :
        LowerSemicontinuous (fun t : Set.Icc a b ↦ (distinctValuesCount (X t.1 ω).1).toENNReal) :=
      lowerSemicontinuous_distinctValuesCount.comp ((hXc ω).comp continuous_subtype_val)
    exact iSup_eq_iSup_dense hq hlsc
  simp_rw [heq]
  refine Measurable.iSup fun n ↦ ?_
  have hXn : Measurable (fun ω ↦ X (q n).1 ω) := (hXm (q n).1).measurable.subtype_mk
  exact lowerSemicontinuous_distinctValuesCount.measurable.comp hXn

/-- **Lemma 2.2 (`lem:closabilityofA`)**: For every `f ∈ C([0, ∞), L₂↑)`, `c : ℝ≥0∞`, and
`a b : ℝ≥0`, the set `A_c^{f,a,b} = {t ∈ [a, b] | ♯(f_t) ≤ c}` is closed in `ℝ≥0`. -/
theorem lem_closabilityofA (f : C(ℝ≥0, L2Monotone)) (c : ℝ≥0∞) (a b : ℝ≥0) :
    IsClosed {t : ℝ≥0 | t ∈ Set.Icc a b ∧ (distinctValuesCount (f t).1).toENNReal ≤ c} := by
  have hsub : IsClosed {t : ℝ≥0 | (distinctValuesCount (f t).1).toENNReal ≤ c} := by
    rw [← isOpen_compl_iff]
    have hcompl : {t : ℝ≥0 | (distinctValuesCount (f t).1).toENNReal ≤ c}ᶜ =
        {t : ℝ≥0 | c < (distinctValuesCount (f t).1).toENNReal} := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl]
    exact (lowerSemicontinuous_distinctValuesCount.comp f.continuous).isOpen_preimage c
  exact isClosed_Icc.inter hsub

/-- Hilbert–Schmidt energy form of **Lemma 2.2 (`lem:closabilityofA`)**. -/
theorem lem_closabilityofA_hsEnergy {ι : Type*} (b₀ : HilbertBasis ι ℝ L2Unit)
    (f : C(ℝ≥0, L2Monotone)) (c : ℝ≥0∞) (a b : ℝ≥0) :
    IsClosed {t : ℝ≥0 | t ∈ Set.Icc a b ∧ (projCLM (f t).1).hilbertSchmidtEnergy b₀ ≤ c} := by
  simpa only [hilbertSchmidtEnergy_projCLM] using lem_closabilityofA f c a b

/-! ### Borel measurability and Bochner integrability of the drift `h ↦ pr_h u` -/

private lemma measurable_inner_projCLM_apply_borel (u v : L2Unit) :
    @Measurable L2Monotone ℝ (borel L2Monotone) _ (fun h ↦ ⟪projCLM h.1 u, v⟫_ℝ) := by
  let _ : MeasurableSpace L2Monotone := borel L2Monotone
  have _ : BorelSpace L2Monotone := ⟨rfl⟩
  have heq (h : L2Monotone) :
      ⟪projCLM h.1 u, v⟫_ℝ = (‖projCLM h.1 (u + v)‖ ^ 2 - ‖projCLM h.1 (u - v)‖ ^ 2) / 4 := by
    have hid1 : ⟪projCLM h.1 u, v⟫_ℝ = ⟪projCLM h.1 u, projCLM h.1 v⟫_ℝ := by
      rw [← inner_projCLM_left, projCLM_projCLM]
    have hid2 :
        ⟪projCLM h.1 u, projCLM h.1 v⟫_ℝ =
          (‖projCLM h.1 u + projCLM h.1 v‖ ^ 2 - ‖projCLM h.1 u - projCLM h.1 v‖ ^ 2) / 4 := by
      linarith [norm_add_sq_real (projCLM h.1 u) (projCLM h.1 v),
        norm_sub_sq_real (projCLM h.1 u) (projCLM h.1 v)]
    rw [← (projCLM h.1).map_add, ← (projCLM h.1).map_sub] at hid2
    exact hid1.trans hid2
  simp_rw [heq]
  have h1 : Measurable (fun h : L2Monotone ↦ ‖projCLM h.1 (u + v)‖) :=
    (lowerSemicontinuous_norm_projCLM_apply (u + v)).measurable
  have h2 : Measurable (fun h : L2Monotone ↦ ‖projCLM h.1 (u - v)‖) :=
    (lowerSemicontinuous_norm_projCLM_apply (u - v)).measurable
  exact (((h1.pow_const 2).sub (h2.pow_const 2))).div_const 4

private lemma measurable_projCLM_apply_borel (u : L2Unit) :
    @Measurable L2Monotone L2Unit (borel L2Monotone) (borel L2Unit) (fun h ↦ projCLM h.1 u) := by
  let _ : MeasurableSpace L2Monotone := borel L2Monotone
  have _ : BorelSpace L2Monotone := ⟨rfl⟩
  let _ : MeasurableSpace L2Unit := borel L2Unit
  have _ : BorelSpace L2Unit := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace L2Unit := separableSpace_L2Unit
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense L2Unit
  have : Countable D := hD_cnt.to_subtype
  have hball_meas (d : L2Unit) (r : ℝ) :
      MeasurableSet ((fun h : L2Monotone ↦ projCLM h.1 u) ⁻¹' Metric.ball d r) := by
    have hnorm : Measurable (fun h : L2Monotone ↦ ‖projCLM h.1 u‖) :=
      (lowerSemicontinuous_norm_projCLM_apply u).measurable
    have hinner : Measurable (fun h : L2Monotone ↦ ⟪projCLM h.1 u, d⟫_ℝ) :=
      measurable_inner_projCLM_apply_borel u d
    have hdist : Measurable (fun h : L2Monotone ↦ dist (projCLM h.1 u) d) := by
      have heq (h : L2Monotone) :
          dist (projCLM h.1 u) d =
            Real.sqrt (‖projCLM h.1 u‖ ^ 2 - 2 * ⟪projCLM h.1 u, d⟫_ℝ + ‖d‖ ^ 2) := by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real]
      simp_rw [heq]
      exact (((hnorm.pow_const 2).sub (hinner.const_mul 2)).add measurable_const).sqrt
    exact hdist measurableSet_Iio
  refine measurable_of_isOpen fun U hU ↦ ?_
  let P := {p : D × {q : ℚ // 0 < q} // Metric.ball p.1.1 (p.2.1 : ℝ) ⊆ U}
  have : Countable P := Subtype.countable
  have heqU : U = ⋃ p : P, Metric.ball p.1.1.1 (p.1.2.1 : ℝ) := by
    ext x
    constructor
    · intro hxU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      obtain ⟨q, hq0_r, hqε⟩ := exists_rat_btwn (half_pos hε)
      have hq0 : (0 : ℚ) < q := Rat.cast_pos.mp hq0_r
      obtain ⟨d, hxd, hdD⟩ := Metric.dense_iff.mp hD_dense x (q : ℝ) hq0_r
      have hxd_dist : dist d x < (q : ℝ) := Metric.mem_ball.mp hxd
      have hsub : Metric.ball d (q : ℝ) ⊆ U := by
        intro y hy
        refine hball ?_
        have h1 : dist y d < (q : ℝ) := Metric.mem_ball.mp hy
        have hq_lt : (q : ℝ) < ε / 2 := hqε
        exact (dist_triangle y d x).trans_lt (by linarith)
      exact Set.mem_iUnion.mpr ⟨⟨(⟨d, hdD⟩, ⟨q, hq0⟩), hsub⟩, by simpa [dist_comm] using hxd_dist⟩
    · rintro ⟨_, ⟨p, rfl⟩, hxp⟩
      exact p.2 hxp
  rw [heqU, Set.preimage_iUnion]
  exact MeasurableSet.iUnion fun p ↦ hball_meas p.1.1.1 (p.1.2.1 : ℝ)

/-- For fixed `u : L₂`, the map `h ↦ pr_h u` from `(L₂↑, Borel)` to `L₂` is strongly
measurable. -/
theorem stronglyMeasurable_projCLM_apply (u : L2Unit) :
    @StronglyMeasurable L2Monotone L2Unit inferInstance (borel L2Monotone)
      (fun h ↦ projCLM h.1 u) := by
  let _ : MeasurableSpace L2Monotone := borel L2Monotone
  let _ : MeasurableSpace L2Unit := borel L2Unit
  have _ : BorelSpace L2Unit := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace L2Unit := separableSpace_L2Unit
  exact stronglyMeasurable_iff_measurable.mpr (measurable_projCLM_apply_borel u)

theorem aestronglyMeasurable_sub_projCLM {X : ℝ≥0 → L2Monotone} (hXc : Continuous X)
    (ξ : L2Unit) :
    AEStronglyMeasurable (fun s : ℝ ↦ ξ - projCLM (X s.toNNReal).1 ξ) volume := by
  let _ : MeasurableSpace L2Monotone := borel L2Monotone
  have _ : BorelSpace L2Monotone := ⟨rfl⟩
  have hXm : Measurable (fun s : ℝ ↦ X s.toNNReal) :=
    (hXc.comp continuous_real_toNNReal).measurable
  exact (stronglyMeasurable_const.sub
    ((stronglyMeasurable_projCLM_apply ξ).comp_measurable hXm)).aestronglyMeasurable

theorem integrableOn_sub_projCLM {X : ℝ≥0 → L2Monotone} (hXc : Continuous X)
    (ξ : L2Unit) (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ ξ - projCLM (X s.toNNReal).1 ξ) (Set.Icc a b) volume := by
  refine (integrableOn_const (C := 2 * ‖ξ‖) (hs := measure_Icc_lt_top.ne)).mono'
    (aestronglyMeasurable_sub_projCLM hXc ξ).restrict (Eventually.of_forall fun s ↦ ?_)
  have h1 : ‖ξ - projCLM (X s.toNNReal).1 ξ‖ ≤ ‖ξ‖ + ‖projCLM (X s.toNNReal).1 ξ‖ :=
    norm_sub_le ξ (projCLM (X s.toNNReal).1 ξ)
  have h2 : ‖projCLM (X s.toNNReal).1 ξ‖ ≤ ‖ξ‖ :=
    norm_projCLM_apply_le (X s.toNNReal).1 ξ
  linarith

theorem continuous_integral_sub_projCLM {X : ℝ≥0 → L2Monotone} (hXc : Continuous X)
    (ξ : L2Unit) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Icc (0 : ℝ) t, (ξ - projCLM (X s.toNNReal).1 ξ)) := by
  let f : ℝ → L2Unit := fun s ↦ ξ - projCLM (X s.toNNReal).1 ξ
  have hf_cont : Continuous (fun t : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) t, f s) := by
    have h_int_loc : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
      rcases le_total a b with hab | hba
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (integrableOn_sub_projCLM hXc ξ a b)
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
          (integrableOn_sub_projCLM hXc ξ b a)).symm
    have hprim := intervalIntegral.continuous_primitive h_int_loc 0
    have hrew : (fun y : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) y, f s) =
        fun y : ℝ ↦ ∫ s in (0 : ℝ)..max 0 y, f s := by
      ext y
      by_cases hy : 0 ≤ y
      · rw [max_eq_right hy, intervalIntegral.integral_of_le hy, integral_Icc_eq_integral_Ioc]
      · have hy' : y < 0 := not_le.mp hy
        rw [max_eq_left hy'.le, intervalIntegral.integral_same, Set.Icc_eq_empty_of_lt hy',
          setIntegral_empty]
    rw [hrew]
    exact hprim.comp (continuous_const.max continuous_id)
  exact hf_cont.comp continuous_subtype_val

/-! ### CFWD weak solution predicate (Equation `(1)`) -/

/-- Weak solution to the **Coalescing-Fragmentating Wasserstein Dynamics (CFWD)** stochastic
differential equation `(1)` (`Konarovskyi.tex:84-101`):
`dX_t = pr_{X_t} dW_t + (ξ - pr_{X_t} ξ) dt`, `X_0 = g`,
where `(ℱ, P, β)` is a normal cylindrical Brownian motion, `e` is an orthonormal basis of `L₂`,
`X` is a continuous adapted square-integrable `L₂↑`-valued process, and for every finite horizon
`T` the stochastic integral `I` represents `∫_0^• pr_{X_s} dW_s` on `[0, T]` with integrand
matching `pr_{X_s}` almost everywhere. -/
def IsCFWDWeakSolution {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ L2Unit) (g ξ : L2Monotone)
    (X : ℝ≥0 → Ω → L2Monotone) : Prop :=
  ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P ∧
    (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
    (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (fun ω ↦ (X t ω).1)) ∧
    (∀ t : ℝ≥0, MemLp (fun ω ↦ (X t ω).1) 2 P) ∧
    ∃ I : ℝ≥0 → Ω → L2Unit,
      (∀ T : ℝ≥0, ∃ Φ : ℝ≥0 → Ω → (L2Unit →L[ℝ] L2Unit),
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
          Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        (X t ω).1 = g.1 + I t ω +
          ∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1))

theorem isCFWDWeakSolution_iff {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ L2Unit) (g ξ : L2Monotone)
    (X : ℝ≥0 → Ω → L2Monotone) :
    IsCFWDWeakSolution ℱ P β e g ξ X ↔
      (ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P ∧
        (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) ∧
        (∀ t : ℝ≥0, StronglyMeasurable[ℱ t] (fun ω ↦ (X t ω).1)) ∧
        (∀ t : ℝ≥0, MemLp (fun ω ↦ (X t ω).1) 2 P) ∧
        ∃ I : ℝ≥0 → Ω → L2Unit,
          (∀ T : ℝ≥0, ∃ Φ : ℝ≥0 → Ω → (L2Unit →L[ℝ] L2Unit),
            ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
            (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
              Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1)) ∧
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
            (X t ω).1 = g.1 + I t ω +
              ∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1))) := by
  unfold IsCFWDWeakSolution; rfl

/-- Along any weak solution `X`, the stochastic integral `I` has continuous paths on `[0, ∞)` and
Equation `(1)` holds simultaneously for all `t ≥ 0` almost surely. -/
theorem IsCFWDWeakSolution.exists_stochasticIntegral_ae_forall {Ω κ : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone}
    {X : ℝ≥0 → Ω → L2Monotone} (hX : IsCFWDWeakSolution ℱ P β e g ξ X) :
    ∃ I : ℝ≥0 → Ω → L2Unit,
      (∀ T : ℝ≥0, ∃ Φ : ℝ≥0 → Ω → (L2Unit →L[ℝ] L2Unit),
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
          Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1)) ∧
      (∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ I t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (X t ω).1 = g.1 + I t ω +
          ∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1)) := by
  obtain ⟨_, hXc, _, _, I, hI_int, hI_eq⟩ := hX
  have hIc (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ I t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨Φ, hΦ, _⟩ := hI_int (t + 1)
    have hco := hΦ.hasContinuousSupMoment.continuousOn_path ω
    have hnhds : Set.Iic (t + 1) ∈ 𝓝 t :=
      Iic_mem_nhds (lt_add_of_pos_right t zero_lt_one)
    exact hco.continuousAt hnhds
  let Qnn := {q : ℚ // 0 ≤ q}
  let toNN : Qnn → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
  have : Countable Qnn := Subtype.countable
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : Qnn,
      (X (toNN q) ω).1 = g.1 + I (toNN q) ω +
        ∫ s in Set.Icc (0 : ℝ) (toNN q), (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1) :=
    ae_all_iff.mpr fun q ↦ hI_eq (toNN q)
  refine ⟨I, hI_int, hIc, hae_rat.mono fun ω hω t ↦ ?_⟩
  have hex (n : ℕ) :
      ∃ q : Qnn, t < toNN q ∧ (q.1 : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) := by
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (t : ℝ) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨⟨q, by exact_mod_cast t.2.trans hq1.le⟩, NNReal.coe_lt_coe.mp hq1, hq2⟩
  choose q hq_gt hq_lt using hex
  have hq_lim : Tendsto (fun n ↦ toNN (q n)) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hup : Tendsto (fun n : ℕ ↦ (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ NNReal.coe_le_coe.mpr (hq_gt n).le) (fun n ↦ (hq_lt n).le)
  have hL : Tendsto (fun n ↦ (X (toNN (q n)) ω).1) atTop (𝓝 (X t ω).1) :=
    ((continuous_subtype_val.comp (hXc ω)).tendsto t).comp hq_lim
  have hR_I : Tendsto (fun n ↦ I (toNN (q n)) ω) atTop (𝓝 (I t ω)) :=
    ((hIc ω).tendsto t).comp hq_lim
  have hR_drift :
      Tendsto (fun n ↦ ∫ s in Set.Icc (0 : ℝ) (toNN (q n)),
          (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1)) atTop
        (𝓝 (∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1))) :=
    ((continuous_integral_sub_projCLM (hXc ω) ξ.1).tendsto t).comp hq_lim
  have hR : Tendsto (fun n ↦ g.1 + I (toNN (q n)) ω +
      ∫ s in Set.Icc (0 : ℝ) (toNN (q n)), (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1)) atTop
      (𝓝 (g.1 + I t ω + ∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1))) :=
    (tendsto_const_nhds.add hR_I).add hR_drift
  have hL_eq : (fun n ↦ (X (toNN (q n)) ω).1) = fun n ↦ g.1 + I (toNN (q n)) ω +
      ∫ s in Set.Icc (0 : ℝ) (toNN (q n)), (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1) := by
    funext n; exact hω (q n)
  rw [hL_eq] at hL
  exact tendsto_nhds_unique hL hR

end Papers.arxiv_2102_10943
