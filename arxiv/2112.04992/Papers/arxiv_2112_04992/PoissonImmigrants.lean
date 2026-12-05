module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Order.Cadlag
public import Papers.arxiv_2112_04992.TransitionKernel
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Progressive

/-!
# Poisson Immigrant Space and Right-Continuous Population Process

Pathwise realization of the infinite age-structured population Markov process on a product space
with initial configurations, uniform survival thresholds, and shell-indexed space-time Poisson
immigrant blocks (`main.tex`, `arXiv:2112.04992v1`, Sec. 4.1–4.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### Clamped uniforms and immigrant birth times -/

section ClampedUniform

/-- Clamp real numbers outside `(0, 1)` to `1 / 2`. -/
def unitOpenClamp (r : ℝ) : ℝ := if 0 < r ∧ r < 1 then r else 1 / 2

/-- Definitional unfolding of `unitOpenClamp`. -/
theorem unitOpenClamp_def (r : ℝ) : unitOpenClamp r = if 0 < r ∧ r < 1 then r else 1 / 2 := by rfl

/-- Strict positivity of `unitOpenClamp`. -/
theorem unitOpenClamp_pos (r : ℝ) : 0 < unitOpenClamp r := by
  rw [unitOpenClamp_def]; split_ifs <;> linarith

/-- Strict upper bound `unitOpenClamp r < 1`. -/
theorem unitOpenClamp_lt_one (r : ℝ) : unitOpenClamp r < 1 := by
  rw [unitOpenClamp_def]; split_ifs <;> linarith

/-- Borel measurability of `unitOpenClamp`. -/
@[fun_prop] theorem measurable_unitOpenClamp : Measurable unitOpenClamp :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) measurable_id measurable_const

/-- `unitOpenClamp` agrees `unitUniformMeasure`-a.e. with `id`. -/
theorem unitOpenClamp_ae_eq_id : unitOpenClamp =ᵐ[unitUniformMeasure] id := by
  rw [Filter.EventuallyEq, unitUniformMeasure_def, ae_restrict_iff' measurableSet_Icc]
  refine measure_mono_null (fun r hr ↦ ?_)
    (((Set.finite_singleton (1 : ℝ)).insert 0).measure_zero volume)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr ⊢
  by_contra! h01; exact hr.2 (by rw [unitOpenClamp_def, ite_eq_left_iff.mpr fun h ↦
    absurd ⟨lt_of_le_of_ne hr.1.1 (Ne.symm h01.1), lt_of_le_of_ne hr.1.2 h01.2⟩ h]; rfl)

/-- Birth time of an immigrant in unit time block `j` with uniform parameter `r`. -/
def immBirthTime (j : ℕ) (r : ℝ) : ℝ≥0 := (j : ℝ≥0) + Real.toNNReal (unitOpenClamp r)

/-- Definitional unfolding of `immBirthTime`. -/
theorem immBirthTime_def (j : ℕ) (r : ℝ) :
    immBirthTime j r = (j : ℝ≥0) + Real.toNNReal (unitOpenClamp r) := by rfl

/-- Every immigrant birth time in block `j` is strictly greater than `j`. -/
theorem lt_immBirthTime (j : ℕ) (r : ℝ) : (j : ℝ≥0) < immBirthTime j r :=
  immBirthTime_def j r ▸ lt_add_of_pos_right _ (Real.toNNReal_pos.mpr (unitOpenClamp_pos r))

/-- Every immigrant birth time is strictly positive. -/
theorem immBirthTime_pos (j : ℕ) (r : ℝ) : 0 < immBirthTime j r :=
  lt_of_le_of_lt (Nat.cast_nonneg j) (lt_immBirthTime j r)

/-- Every immigrant birth time in block `j` is strictly less than `j + 1`. -/
theorem immBirthTime_lt_succ (j : ℕ) (r : ℝ) : immBirthTime j r < ((j + 1 : ℕ) : ℝ≥0) := by
  rw [immBirthTime_def, Nat.cast_succ, add_lt_add_iff_left, ← NNReal.coe_lt_coe,
    Real.coe_toNNReal _ (unitOpenClamp_pos r).le, NNReal.coe_one]; exact unitOpenClamp_lt_one r

/-- Immigrants in blocks `j ≥ ⌊t⌋₊ + 1` have birth times strictly exceeding `t`. -/
theorem not_immBirthTime_le_of_floor_succ_le {t : ℝ≥0} {j : ℕ} (hj : ⌊(t : ℝ)⌋₊ + 1 ≤ j)
    (r : ℝ) : ¬ immBirthTime j r ≤ t :=
  not_le_of_gt ((NNReal.coe_lt_coe.mp (by rw [NNReal.coe_natCast]; exact
    (Nat.lt_floor_add_one (t : ℝ)).trans_le (by exact_mod_cast hj))).trans (lt_immBirthTime j r))

/-- Borel measurability of `immBirthTime j`. -/
@[fun_prop] theorem measurable_immBirthTime (j : ℕ) : Measurable (immBirthTime j) :=
  measurable_const.add (measurable_real_toNNReal.comp measurable_unitOpenClamp)

/-- Integration of a function of `immBirthTime j` under `unitUniformMeasure`. -/
theorem integral_immBirthTime_unitUniformMeasure (j : ℕ) {Φ : ℝ≥0 → ℝ} :
    ∫ r, Φ (immBirthTime j r) ∂unitUniformMeasure =
      ∫ τ in (j : ℝ)..((j + 1 : ℕ) : ℝ), Φ (Real.toNNReal τ) := by
  have hae : (fun r ↦ Φ (immBirthTime j r)) =ᵐ[unitUniformMeasure]
      fun r ↦ Φ (Real.toNNReal ((j : ℝ) + r)) :=
    (unitOpenClamp_ae_eq_id.and (unitUniformMeasure_def ▸
      ae_restrict_mem measurableSet_Icc)).mono fun r ⟨hr, hmem⟩ ↦ congrArg Φ (NNReal.eq (by
        rw [immBirthTime_def, NNReal.coe_add, Real.coe_toNNReal _ (unitOpenClamp_pos r).le,
          hr, id_eq, NNReal.coe_natCast,
          Real.coe_toNNReal _ (add_nonneg j.cast_nonneg hmem.1)]))
  rw [integral_congr_ae hae, unitUniformMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left (fun τ ↦ Φ (Real.toNNReal τ)) (j : ℝ)]
  simp [Nat.cast_succ]

end ClampedUniform

/-! ### Spatial-shell laws and space-time immigrant probability space -/

section ProbabilitySpace

variable {X : Type*} [TopologicalSpace X]

/-- Sample space `AgePopOmega V σ` for initial configurations, survival thresholds, and
Poisson immigrant blocks. -/
abbrev AgePopOmega (V : SpatialTestFamily X) (σ : AgeExponentSeq) : Type _ :=
  MarkedConfig V σ × (ℕ × ℕ → ℝ) × ((ℕ × ℕ) → (ℕ × (ℕ → Option X × ℝ × ℝ)))

variable [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X]

/-- Normalized spatial law on `Option X` supported on `some '' shellSet X n`. -/
def immSpatialOptLaw (χ : Measure X) (n : ℕ) : Measure (Option X) := by
  classical
  exact if χ (shellSet X n) = 0 then Measure.dirac none
    else ((χ (shellSet X n))⁻¹ • χ.restrict (shellSet X n)).map some

/-- Definitional unfolding of `immSpatialOptLaw`. -/
theorem immSpatialOptLaw_def (χ : Measure X) (n : ℕ) :
    immSpatialOptLaw χ n = by
      classical
      exact if χ (shellSet X n) = 0 then Measure.dirac none
        else ((χ (shellSet X n))⁻¹ • χ.restrict (shellSet X n)).map some := by rfl

private lemma shellSet_measure_ne_top (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (n : ℕ) :
    χ (shellSet X n) ≠ ⊤ := ((measure_mono (shellSet_subset n)).trans_lt
  ((CompactExhaustion.choice X).isCompact n).measure_lt_top).ne

/-- `immSpatialOptLaw χ n` is a probability measure whenever `χ` is finite on compacts. -/
instance instIsProbabilityMeasureImmSpatialOptLaw (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (n : ℕ) : IsProbabilityMeasure (immSpatialOptLaw χ n) := by
  classical
  rw [immSpatialOptLaw_def]; by_cases h0 : χ (shellSet X n) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; infer_instance
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]; refine ⟨?_⟩
    rw [Measure.map_apply Option.measurable_some MeasurableSet.univ, Set.preimage_univ,
      smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel h0 (shellSet_measure_ne_top χ n)

/-- Integration against `immSpatialOptLaw χ n` recovers the `χ`-integral over `shellSet X n`. -/
theorem mul_integral_immSpatialOptLaw (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (n : ℕ)
    {φ : X → ℝ} (hφ : Measurable φ) :
    (χ (shellSet X n)).toReal * ∫ ox, ox.elim 0 φ ∂immSpatialOptLaw χ n =
      ∫ x in shellSet X n, φ x ∂χ := by
  classical
  rw [immSpatialOptLaw_def]; by_cases h0 : χ (shellSet X n) = 0
  · rw [h0, ENNReal.toReal_zero, zero_mul, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      integral_map Option.measurable_some.aemeasurable
        (Option.measurable_elim 0 hφ).aestronglyMeasurable, integral_smul_measure, smul_eq_mul]
    simp only [Option.elim_some]; rw [ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, shellSet_measure_ne_top χ n⟩), one_mul]

/-- Single-immigrant law on `Option X × ℝ × ℝ` in spatial shell `n`. -/
def immParticleLaw (χ : Measure X) (n : ℕ) : Measure (Option X × ℝ × ℝ) :=
  (immSpatialOptLaw χ n).prod (unitUniformMeasure.prod unitUniformMeasure)

/-- Definitional unfolding of `immParticleLaw`. -/
theorem immParticleLaw_def (χ : Measure X) (n : ℕ) :
    immParticleLaw χ n =
      (immSpatialOptLaw χ n).prod (unitUniformMeasure.prod unitUniformMeasure) := by rfl

/-- `immParticleLaw χ n` is a probability measure if `χ` is finite on compacts. -/
instance instIsProbabilityMeasureImmParticleLaw (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (n : ℕ) : IsProbabilityMeasure (immParticleLaw χ n) := by
  rw [immParticleLaw_def]; infer_instance

/-- Law of the Poisson count and i.i.d. immigrant particle stream in block `(n, j)`. -/
def immBlockLaw (χ : Measure X) (nj : ℕ × ℕ) : Measure (ℕ × (ℕ → Option X × ℝ × ℝ)) :=
  (poissonMeasure (χ (shellSet X nj.1)).toNNReal).prod
    (Measure.infinitePi fun _ ↦ immParticleLaw χ nj.1)

/-- Definitional unfolding of `immBlockLaw`. -/
theorem immBlockLaw_def (χ : Measure X) (nj : ℕ × ℕ) :
    immBlockLaw χ nj = (poissonMeasure (χ (shellSet X nj.1)).toNNReal).prod
      (Measure.infinitePi fun _ ↦ immParticleLaw χ nj.1) := by rfl

/-- `immBlockLaw χ nj` is a probability measure if `χ` is finite on compacts. -/
instance instIsProbabilityMeasureImmBlockLaw (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (nj : ℕ × ℕ) : IsProbabilityMeasure (immBlockLaw χ nj) := by
  rw [immBlockLaw_def]; infer_instance

/-- Joint probability measure on `AgePopOmega V σ`. -/
def agePopMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq) (χ : Measure X)
    (μ₀ : Measure (MarkedConfig V σ)) : Measure (AgePopOmega V σ) :=
  μ₀.prod (survivalSampleMeasure.prod (Measure.infinitePi (immBlockLaw χ)))

/-- Definitional unfolding of `agePopMeasure`. -/
theorem agePopMeasure_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (χ : Measure X)
    (μ₀ : Measure (MarkedConfig V σ)) : agePopMeasure V σ χ μ₀ =
      μ₀.prod (survivalSampleMeasure.prod (Measure.infinitePi (immBlockLaw χ))) := by rfl

/-- `agePopMeasure V σ χ μ₀` is a probability measure when `χ` is finite on compacts and
`μ₀` is a probability measure. -/
instance instIsProbabilityMeasureAgePopMeasure (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (μ₀ : Measure (MarkedConfig V σ))
    [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (agePopMeasure V σ χ μ₀) := by
  rw [agePopMeasure_def]; infer_instance

end ProbabilitySpace

/-! ### Explicit right-continuous population process -/

section PopulationProcess

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private noncomputable def shellIndex (x : X) : ℕ := (exists_unique_shellSet x).choose

omit [MeasurableSpace X] [BorelSpace X] in
private lemma eq_shellIndex_of_mem_shellSet {x : X} {n : ℕ} (hx : x ∈ shellSet X n) :
    n = shellIndex x := (exists_unique_shellSet x).choose_spec.2 n hx

private lemma multiset_filterMap_elim_sum {ι α : Type*} (s : Multiset ι) (f : ι → Option α)
    (h : α → ℝ) : ((s.filterMap f).map h).sum = (s.map fun i ↦ (f i).elim 0 h).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.filterMap_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_cons, Multiset.sum_cons, ih]; cases f a <;> simp

private lemma multiset_filterMap_eq_zero {α β : Type*} (s : Multiset α) (f : α → Option β) :
    s.filterMap f = 0 ↔ ∀ a ∈ s, f a = none := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.filterMap_cons]; cases hfa : f a <;> simp [ih, hfa]

private lemma multiset_map_finsetSum_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → ℝ) : (((∑ j ∈ s, f j).map g).sum) = ∑ j ∈ s, ((f j).map g).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

private lemma mem_shellSet_and_ages_of_kthParticle_eq_some {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} {n k : ℕ} {γ : MarkedConfig V σ} {p : X × ℝ≥0}
    (hk : kthParticle V σ n k γ = some p) : p.1 ∈ shellSet X n ∧ p.2 ∈ (γ.marks p.1).ages := by
  classical
  have hmem := Finset.mem_range.mpr ((kthParticle_isSome V σ n k γ).mp (hk ▸ rfl))
  have hle : ∀ (g : X → ℝ≥0 → ℝ), (∀ x α, 0 ≤ g x α) →
      (kthParticle V σ n k γ).elim 0 (fun q ↦ g q.1 q.2) ≤
        ∑ y ∈ (γ.locallyFinite ((CompactExhaustion.choice X).isCompact n)).toFinset,
          (shellSet X n).indicator (fun z ↦ ((γ.marks z).ages.map (g z)).sum) y := fun g hg ↦
    (sum_kthParticle_shellSet V σ n γ g) ▸ Finset.single_le_sum (f := fun i ↦
      (kthParticle V σ n i γ).elim 0 fun q ↦ g q.1 q.2) (fun i _ ↦ by
        cases kthParticle V σ n i γ with | none => rfl | some q => exact hg q.1 q.2) hmem
  refine ⟨by_contra fun hnot ↦ ?_, by_contra fun hnot ↦ ?_⟩
  · let f₁ : X → ℝ≥0 → ℝ := fun y _ ↦ if y ∈ shellSet X n then 0 else 1
    have h1 := hle f₁ fun _ _ ↦ by dsimp only [f₁]; split_ifs <;> norm_num
    rw [hk, Option.elim_some, show f₁ p.1 p.2 = 1 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      Finset.sum_eq_zero fun y _ ↦ by by_cases hy : y ∈ shellSet X n <;> simp [f₁, hy]] at h1
    linarith
  · let f₂ : X → ℝ≥0 → ℝ := fun y α ↦ if y = p.1 ∧ α = p.2 then 1 else 0
    have h2 := hle f₂ fun _ _ ↦ by dsimp only [f₂]; split_ifs <;> norm_num
    rw [hk, Option.elim_some, show f₂ p.1 p.2 = 1 from ite_eq_left_iff.mpr fun h ↦
        absurd ⟨rfl, rfl⟩ h, Finset.sum_eq_zero fun y _ ↦ by
      by_cases hy : y ∈ shellSet X n
      · rw [Set.indicator_of_mem hy]; refine Multiset.sum_eq_zero fun r hr ↦ ?_
        rcases Multiset.mem_map.mp hr with ⟨α, hα, rfl⟩
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ h.2 ▸ hα) hnot
      · simp [hy]] at h2
    linarith

private noncomputable def initSurvAges {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) (n : ℕ) (x : X) : Multiset ℝ≥0 :=
  (Finset.range (shellCard V σ n ω.1)).val.filterMap fun k ↦
    (kthParticle V σ n k ω.1).bind fun p ↦ by
      classical
      exact if p.1 = x ∧ unitOpenClamp (ω.2.1 (n, k)) < survivalFactor m t p.1 p.2
        then some (p.2 + t) else none

private noncomputable def immBlockSurvAges {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) (n j : ℕ) (x : X) : Multiset ℝ≥0 :=
  (Finset.range (ω.2.2 (n, j)).1).val.filterMap fun k ↦
    let p := (ω.2.2 (n, j)).2 k
    p.1.bind fun y ↦ let τ := immBirthTime j p.2.1; by
      classical
      exact if y = x ∧ y ∈ shellSet X n ∧ τ ≤ t ∧
          unitOpenClamp p.2.2 < survivalFactor m (t - τ) y 0 then some (t - τ) else none

private noncomputable def immSumTerm {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) (g : X → ℝ≥0 → ℝ) (n j k : ℕ) : ℝ :=
  let p := (ω.2.2 (n, j)).2 k
  p.1.elim 0 fun y ↦ let τ := immBirthTime j p.2.1; by
    classical
    exact if y ∈ shellSet X n ∧ τ ≤ t ∧ unitOpenClamp p.2.2 < survivalFactor m (t - τ) y 0
      then g y (t - τ) else 0

omit [MeasurableSpace X] [BorelSpace X] in
private lemma immBlockSurvAges_eq_zero_of_le {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (m : X → ℝ≥0 → ℝ) {t : ℝ≥0} (ω : AgePopOmega V σ) (n : ℕ) {j : ℕ}
    (hj : ⌊(t : ℝ)⌋₊ + 1 ≤ j) (x : X) : immBlockSurvAges m t ω n j x = 0 := by
  classical
  refine (multiset_filterMap_eq_zero _ _).mpr fun k _ ↦ ?_
  dsimp only; cases ((ω.2.2 (n, j)).2 k).1 with
  | none => rfl
  | some y =>
    rw [Option.bind_some]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.2.1 (not_immBirthTime_le_of_floor_succ_le hj _)

/-- Explicit right-continuous age-structured population process `agePopProcess V σ m t ω` on
`AgePopOmega V σ`, combining surviving initial particles and surviving Poisson immigrants. -/
def agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq) (m : X → ℝ≥0 → ℝ)
    (t : ℝ≥0) (ω : AgePopOmega V σ) : MarkedConfig V σ where
  marks x := let n₀ := shellIndex x
    ⟨initSurvAges m t ω n₀ x +
      ∑ j ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1), immBlockSurvAges m t ω n₀ j x⟩
  locallyFinite K hK := by
    classical
    obtain ⟨N, hKN⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact hK
    refine ((ω.1.locallyFinite hK).toFinset ∪ (Finset.range (N + 1)).biUnion fun n ↦
      (Finset.range (⌊(t : ℝ)⌋₊ + 1)).biUnion fun j ↦ (Finset.range (ω.2.2 (n, j)).1).biUnion
        fun k ↦ ((ω.2.2 (n, j)).2 k).1.elim ∅ singleton).finite_toSet.subset
      fun x ⟨hxK, hne⟩ ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_biUnion,
      Finset.mem_range]
    rcases add_ne_zero.mp (fun h0 ↦ hne (MarkSpace.ext h0)) with h_init | h_imm
    · obtain ⟨_, hα⟩ := Multiset.exists_mem_of_ne_zero h_init
      rw [initSurvAges, Multiset.mem_filterMap] at hα; obtain ⟨k, _, hk⟩ := hα
      cases hkp : kthParticle V σ (shellIndex x) k ω.1 with
      | none => rw [hkp, Option.bind_none] at hk; cases hk
      | some p =>
        rw [hkp, Option.bind_some] at hk; split_ifs at hk with hc
        have hp := (mem_shellSet_and_ages_of_kthParticle_eq_some hkp).2; rw [hc.1] at hp
        exact Or.inl ⟨hxK, fun h0 ↦ by
          rw [h0, MarkSpace.ages_empty] at hp; exact Multiset.notMem_zero _ hp⟩
    · obtain ⟨j, hj, hjb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_imm
      obtain ⟨_, hα⟩ := Multiset.exists_mem_of_ne_zero hjb
      rw [immBlockSurvAges, Multiset.mem_filterMap] at hα; obtain ⟨k, hk, hkb⟩ := hα
      dsimp only at hkb; cases hp1 : ((ω.2.2 (shellIndex x, j)).2 k).1 with
      | none => rw [hp1, Option.bind_none] at hkb; cases hkb
      | some y =>
        rw [hp1, Option.bind_some] at hkb; split_ifs at hkb with hc
        have hxN : x ∈ ⋃ n ∈ Finset.range (N + 1), shellSet X n := by
          rw [biUnion_range_shellSet]; exact hKN hxK
        obtain ⟨_, hn', hxn'⟩ := Set.mem_iUnion₂.mp hxN
        exact Or.inr ⟨shellIndex x,
          Finset.mem_range.mp ((eq_shellIndex_of_mem_shellSet hxn') ▸ hn'),
          j, Finset.mem_range.mp hj, k, Finset.mem_range.mp (Finset.mem_val.mp hk),
          by rw [hp1, Option.elim_some, Finset.mem_singleton, hc.1]⟩

private lemma ages_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) (x : X) :
    ((agePopProcess V σ m t ω).marks x).ages =
      initSurvAges m t ω (shellIndex x) x +
        ∑ j ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1), immBlockSurvAges m t ω (shellIndex x) j x := rfl

/-- Age multiset of `agePopProcess V σ m t ω` at a site `x ∈ shellSet X n`. -/
theorem agePopProcess_marks_ages_of_mem_shellSet (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) {x : X} {n : ℕ}
    (hx : x ∈ shellSet X n) :
    ((agePopProcess V σ m t ω).marks x).ages =
      ((Finset.range (shellCard V σ n ω.1)).val.filterMap fun k ↦
        (kthParticle V σ n k ω.1).bind fun p ↦ by
          classical
          exact if p.1 = x ∧ unitOpenClamp (ω.2.1 (n, k)) < survivalFactor m t p.1 p.2
            then some (p.2 + t) else none) +
      ∑ j ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1),
        ((Finset.range (ω.2.2 (n, j)).1).val.filterMap fun k ↦
          let p := (ω.2.2 (n, j)).2 k
          p.1.bind fun y ↦ let τ := immBirthTime j p.2.1; by
            classical
            exact if y = x ∧ y ∈ shellSet X n ∧ τ ≤ t ∧
                unitOpenClamp p.2.2 < survivalFactor m (t - τ) y 0
              then some (t - τ) else none) := by
  rw [ages_agePopProcess, ← eq_shellIndex_of_mem_shellSet hx]; rfl

omit [MeasurableSpace X] [BorelSpace X] in
private lemma sum_shellIndex_eq {S : Finset X} {N : ℕ}
    (hS : ∀ x ∈ S, shellIndex x ∈ Finset.range (N + 1)) (F : ℕ → X → ℝ)
    (hF : ∀ n x, n ≠ shellIndex x → F n x = 0) :
    (∑ x ∈ S, F (shellIndex x) x) = ∑ n ∈ Finset.range (N + 1), ∑ x ∈ S, F n x := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  exact (Finset.sum_eq_single (shellIndex x) (fun n _ hne ↦ hF n x hne)
    (fun h ↦ absurd (hS x hx) h)).symm

omit [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
  [BorelSpace X] in
private lemma sum_elim_ite_some {S : Finset X} (g : X → ℝ≥0 → ℝ) (y : X) (a : ℝ≥0)
    (P : Prop) [Decidable P] [∀ x, Decidable (y = x ∧ P)] (hy : P → y ∈ S) :
    (∑ x ∈ S, (if y = x ∧ P then some a else none).elim 0 (g x)) = if P then g y a else 0 := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hP h, Finset.sum_eq_single y
      (fun x _ hxy ↦ by simp only [hxy.symm, false_and, ↓reduceIte, Option.elim_none])
      (fun h ↦ absurd (hy hP) h)]
    simp only [true_and, hP, ↓reduceIte, Option.elim_some]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP]
    exact Finset.sum_eq_zero fun x _ ↦ by simp only [hP, and_false, ↓reduceIte, Option.elim_none]

/-- Finite shell-and-block evaluation of `markedSum (agePopProcess V σ m t ω) g` for `g`
vanishing outside `K ⊆ CompactExhaustion.choice X N` and `J ≥ ⌊(t : ℝ)⌋₊ + 1`. -/
theorem markedSum_agePopProcess_of_le (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) {g : X → ℝ≥0 → ℝ}
    {K : Set X} {N J : ℕ} (hKN : K ⊆ CompactExhaustion.choice X N)
    (hJ : ⌊(t : ℝ)⌋₊ + 1 ≤ J) (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    markedSum (agePopProcess V σ m t ω) g =
      (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (shellCard V σ n ω.1),
        (kthParticle V σ n k ω.1).elim 0 fun p ↦ by
          classical
          exact if unitOpenClamp (ω.2.1 (n, k)) < survivalFactor m t p.1 p.2
            then g p.1 (p.2 + t) else 0) +
      ∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (ω.2.2 (n, j)).1,
        let p := (ω.2.2 (n, j)).2 k
        p.1.elim 0 fun y ↦ let τ := immBirthTime j p.2.1; by
          classical
          exact if y ∈ shellSet X n ∧ τ ≤ t ∧
              unitOpenClamp p.2.2 < survivalFactor m (t - τ) y 0
            then g y (t - τ) else 0 := by
  classical
  let KN := CompactExhaustion.choice X N
  have hKN_cpt : IsCompact KN := (CompactExhaustion.choice X).isCompact N
  let γ := agePopProcess V σ m t ω
  let S_imm : Finset X := (Finset.range (N + 1)).biUnion fun n ↦ (Finset.range J).biUnion fun j ↦
    (Finset.range (ω.2.2 (n, j)).1).biUnion fun k ↦ ((ω.2.2 (n, j)).2 k).1.elim ∅ singleton
  let S : Finset X := (γ.locallyFinite hKN_cpt).toFinset ∪ (ω.1.locallyFinite hKN_cpt).toFinset ∪
    (S_imm.filter fun x ↦ x ∈ KN)
  have hS_KN : ∀ x ∈ S, x ∈ KN := fun x hx ↦ by
    simp only [S, Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    rcases hx with (h | h) | h <;> first | exact h.1 | exact h.2
  have hS_idx : ∀ x ∈ S, shellIndex x ∈ Finset.range (N + 1) := fun x hx ↦ by
    have hxKN : x ∈ ⋃ n ∈ Finset.range (N + 1), shellSet X n := by
      rw [biUnion_range_shellSet]; exact hS_KN x hx
    obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp hxKN; exact (eq_shellIndex_of_mem_shellSet hxn) ▸ hn
  rw [markedSum_eq_sum_of_support_subset_compact γ hKN_cpt (fun x hx ↦ hg x (fun h ↦ hx (hKN h))),
    Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left) fun x hx hnot ↦ by
      have h0 : γ.marks x = ∅ := by_contra fun hne ↦
        hnot ((Set.Finite.mem_toFinset _).mpr ⟨hS_KN x hx, hne⟩)
      rw [h0, MarkSpace.ages_empty, Multiset.map_zero, Multiset.sum_zero]]
  simp_rw [show ∀ x, γ.marks x = (agePopProcess V σ m t ω).marks x from fun _ ↦ rfl,
    ages_agePopProcess, Multiset.map_add, Multiset.sum_add, Finset.sum_add_distrib]
  congr 1
  · rw [sum_shellIndex_eq hS_idx (fun n x ↦ ((initSurvAges m t ω n x).map (g x)).sum)
      fun n x hn ↦ Multiset.sum_eq_zero fun r hr ↦ by
        rcases Multiset.mem_map.mp hr with ⟨_, hα, rfl⟩
        rw [initSurvAges, Multiset.mem_filterMap] at hα; obtain ⟨k, _, hk⟩ := hα
        cases hkp : kthParticle V σ n k ω.1 with
        | none => rw [hkp, Option.bind_none] at hk; cases hk
        | some p =>
          rw [hkp, Option.bind_some] at hk; split_ifs at hk with hc
          exact absurd (eq_shellIndex_of_mem_shellSet
            (hc.1 ▸ (mem_shellSet_and_ages_of_kthParticle_eq_some hkp).1)) hn]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp_rw [initSurvAges, multiset_filterMap_elim_sum, ← Finset.sum_eq_multiset_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases hkp : kthParticle V σ n k ω.1 with
    | none => simp only [Option.bind_none, Option.elim_none, Finset.sum_const_zero]
    | some p =>
      dsimp only [Option.bind_some, Option.elim_some]
      refine sum_elim_ite_some g p.1 (p.2 + t) _ fun _ ↦ ?_
      have hm := mem_shellSet_and_ages_of_kthParticle_eq_some hkp
      exact Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr
        ⟨(CompactExhaustion.choice X).subset (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
          (shellSet_subset n hm.1), fun h0 ↦ by
            rw [h0, MarkSpace.ages_empty] at hm; exact Multiset.notMem_zero _ hm.2⟩))
  · have hrange_J : ∀ n x, (∑ j ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1),
          ((immBlockSurvAges m t ω n j x).map (g x)).sum) =
        ∑ j ∈ Finset.range J, ((immBlockSurvAges m t ω n j x).map (g x)).sum := fun n x ↦
      Finset.sum_subset (Finset.range_mono hJ) fun j _ hj ↦ by
        rw [immBlockSurvAges_eq_zero_of_le m ω n (not_lt.mp (Finset.mem_range.not.mp hj)) x,
          Multiset.map_zero, Multiset.sum_zero]
    simp_rw [multiset_map_finsetSum_sum, hrange_J]
    rw [sum_shellIndex_eq hS_idx
      (fun n x ↦ ∑ j ∈ Finset.range J, ((immBlockSurvAges m t ω n j x).map (g x)).sum)
      fun n x hn ↦ Finset.sum_eq_zero fun j _ ↦ Multiset.sum_eq_zero fun r hr ↦ by
        rcases Multiset.mem_map.mp hr with ⟨_, hα, rfl⟩
        rw [immBlockSurvAges, Multiset.mem_filterMap] at hα; obtain ⟨k, _, hk⟩ := hα
        dsimp only at hk; cases hp1 : ((ω.2.2 (n, j)).2 k).1 with
        | none => rw [hp1, Option.bind_none] at hk; cases hk
        | some y =>
          rw [hp1, Option.bind_some] at hk; split_ifs at hk with hc
          exact absurd (eq_shellIndex_of_mem_shellSet (hc.1 ▸ hc.2.1)) hn]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp_rw [immBlockSurvAges, multiset_filterMap_elim_sum, ← Finset.sum_eq_multiset_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    cases hp1 : ((ω.2.2 (n, j)).2 k).1 with
    | none => simp only [Option.bind_none, Option.elim_none, Finset.sum_const_zero]
    | some y =>
      dsimp only [Option.bind_some, Option.elim_some]
      exact sum_elim_ite_some g y _ _ fun hc ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr
          ⟨k, hk, by rw [hp1, Option.elim_some, Finset.mem_singleton]⟩⟩⟩,
          (CompactExhaustion.choice X).subset (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
            (shellSet_subset n hc.1)⟩)

/-- Exact finite shell-and-block evaluation of `markedSum (agePopProcess V σ m t ω) g` at the
natural block cap `⌊(t : ℝ)⌋₊ + 1`. -/
theorem markedSum_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : AgePopOmega V σ) {g : X → ℝ≥0 → ℝ}
    {K : Set X} {N : ℕ} (hKN : K ⊆ CompactExhaustion.choice X N)
    (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    markedSum (agePopProcess V σ m t ω) g =
      (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (shellCard V σ n ω.1),
        (kthParticle V σ n k ω.1).elim 0 fun p ↦ by
          classical
          exact if unitOpenClamp (ω.2.1 (n, k)) < survivalFactor m t p.1 p.2
            then g p.1 (p.2 + t) else 0) +
      ∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1),
        ∑ k ∈ Finset.range (ω.2.2 (n, j)).1,
          let p := (ω.2.2 (n, j)).2 k
          p.1.elim 0 fun y ↦ let τ := immBirthTime j p.2.1; by
            classical
            exact if y ∈ shellSet X n ∧ τ ≤ t ∧
                unitOpenClamp p.2.2 < survivalFactor m (t - τ) y 0
              then g y (t - τ) else 0 :=
  markedSum_agePopProcess_of_le V σ m t ω hKN le_rfl hg

/-- At `t = 0`, `agePopProcess V σ m 0 ω` recovers `ω.1` for every `ω`. -/
@[simp, grind =] theorem agePopProcess_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (ω : AgePopOmega V σ) : agePopProcess V σ m 0 ω = ω.1 := by
  classical
  refine MarkedConfig.ext (funext fun x ↦ MarkSpace.ext (eq_of_sum_markTestW_eq σ fun k n ↦ ?_))
  let g : X → ℝ≥0 → ℝ := fun y α ↦ if y = x then markTestW σ k n α else 0
  have heval : ∀ γ : MarkedConfig V σ,
      markedSum γ g = ((γ.marks x).ages.map (markTestW σ k n)).sum := fun γ ↦ by
    rw [markedSum_def, tsum_eq_single x fun y hy ↦ by simp [g, hy]]; simp [g]
  obtain ⟨N, hKN⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact
    (isCompact_singleton (x := x))
  have hg : ∀ y ∉ ({x} : Set X), ∀ α, g y α = 0 :=
    fun y hy _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy
  rw [← heval, ← heval, markedSum_agePopProcess V σ m 0 ω hKN hg,
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_,
    add_zero, sum_kthParticle_eq V σ ω.1 hKN hg]
  · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    cases kthParticle V σ n i ω.1 with
    | none => rfl
    | some p =>
      have hlt1 := (survivalFactor_zero m p.1 p.2).symm ▸ unitOpenClamp_lt_one (ω.2.1 (n, i))
      rw [Option.elim_some, Option.elim_some, ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h,
        add_zero]
  · dsimp only; cases ((ω.2.2 _).2 i).1 with
    | none => rfl
    | some y =>
      dsimp only [Option.elim_some]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd (immBirthTime_pos j _) (not_lt.mpr hc.2.1)

private abbrev wt3 (p : ℕ+ × ℕ+ × ℕ+) : ℝ :=
  (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma markedConfigDist_lt_of_finset {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {γ γ' : MarkedConfig V σ} {G : Finset (ℕ+ × ℕ+ × ℕ+)} {ε : ℝ} (hε : 0 < ε)
    (hG : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3 p.1) < ε / 2)
    (hpart : ∀ p ∈ G, markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' ≤ ε / 2) : dist γ γ' < ε := by
  rw [markedConfig_dist_def, markedConfigDist_def]
  have hpart0 : ∀ s k n, 0 ≤ markedConfigDistPart V σ s k n γ γ' :=
    fun s k n ↦ by rw [markedConfigDistPart_def]; exact abs_nonneg _
  let F : ℕ+ × ℕ+ × ℕ+ → ℝ := fun p ↦ wt3 p * (markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' /
    (1 + markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ'))
  have hsplit : ∑ p ∈ G, F p + ∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, F p.1 = ∑' p, F p :=
    (summable_markedConfigDist V σ γ γ').sum_add_tsum_compl (s := G)
  have hhead : ∑ p ∈ G, F p ≤ ε / 2 := (Finset.sum_le_sum (g := fun p ↦ wt3 p * (ε / 2))
    fun p hp ↦ mul_le_mul_of_nonneg_left ((div_le_self (hpart0 _ _ _)
      (by linarith [hpart0 p.1 p.2.1 p.2.2])).trans (hpart p hp)) (by positivity)).trans (by
    rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (half_pos hε).le
      ((summable_two_zpow_neg_triple.sum_le_tsum G fun _ _ ↦ by positivity).trans_eq
        tsum_two_zpow_neg_triple))
  have htail : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, F p.1) < ε / 2 :=
    (Summable.tsum_le_tsum (fun p ↦ mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
      (by linarith [hpart0 p.1.1 p.1.2.1 p.1.2.2]) (add_nonneg zero_le_one (hpart0 _ _ _))))
      ((summable_markedConfigDist V σ γ γ').subtype _)
      (summable_two_zpow_neg_triple.subtype _)).trans_lt hG
  change ∑' p, F p < ε; linarith

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma tendsto_indicator_survival_nhdsWithin {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) (u : ℝ) (x : X) (α t₀ : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ if u < survivalFactor m t x α then φ t else 0)
      (𝓝[≥] t₀) (𝓝 (if u < survivalFactor m t₀ x α then φ t₀ else 0)) := by
  have hcont : Continuous fun t : ℝ≥0 ↦ survivalFactor m t x α := by
    simp_rw [survivalFactor_def]
    exact Real.continuous_exp.comp (continuous_const.sub ((continuous_cumHazard hm).comp
      (continuous_const.prodMk (continuous_const.add continuous_id))))
  have hanti : Antitone fun t : ℝ≥0 ↦ survivalFactor m t x α := fun t₁ t₂ hle ↦ by
    obtain ⟨d, rfl⟩ := exists_add_of_le hle
    dsimp only; rw [add_comm t₁ d, ← survivalFactor_add m d t₁ x α]
    exact mul_le_of_le_one_right (survivalFactor_pos m t₁ x α).le
      (survivalFactor_le_one hm d x (α + t₁))
  by_cases hlt : u < survivalFactor m t₀ x α
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (nhdsWithin_le_nhds ((hcont.tendsto t₀).eventually
        (isOpen_Ioi.mem_nhds hlt))) fun t ht ↦ (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)
  · refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t₀ ≤ t)
    simp [not_lt.mpr ((hanti ht).trans (not_lt.mp hlt)), hlt]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tendsto_immSumTerm_nhdsWithin {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (ω : AgePopOmega V σ) {g : X → ℝ≥0 → ℝ}
    (hg_cont : ∀ y, Continuous fun r : ℝ≥0 ↦ g y r) (n j i : ℕ) (t₀ : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ immSumTerm m t ω g n j i) (𝓝[≥] t₀)
      (𝓝 (immSumTerm m t₀ ω g n j i)) := by
  classical
  dsimp only [immSumTerm]; cases ((ω.2.2 (n, j)).2 i).1 with
  | none => exact tendsto_const_nhds
  | some y =>
    dsimp only [Option.elim_some]
    let τ := immBirthTime j ((ω.2.2 (n, j)).2 i).2.1
    let u := unitOpenClamp ((ω.2.2 (n, j)).2 i).2.2
    by_cases hy : y ∈ shellSet X n
    · by_cases hτ : t₀ < τ
      · refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ)] with t (ht : t < τ)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le_of_gt ht),
          ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_le_of_gt hτ)]
      · have hτ_le : τ ≤ t₀ := not_lt.mp hτ
        have h_ite : ∀ t, τ ≤ t → (if u < survivalFactor m (t - τ) y 0 then g y (t - τ) else 0) =
            (if y ∈ shellSet X n ∧ τ ≤ t ∧ u < survivalFactor m (t - τ) y 0
             then g y (t - τ) else 0) := fun t ht ↦ by simp [hy, ht]
        have hcomp := (tendsto_indicator_survival_nhdsWithin hm (hg_cont y) u y 0 (t₀ - τ)).comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨(continuous_id.sub continuous_const).continuousWithinAt.tendsto,
             Eventually.mono self_mem_nhdsWithin fun _ ht ↦ tsub_le_tsub_right ht τ⟩)
        rw [h_ite t₀ hτ_le] at hcomp
        exact hcomp.congr' (Eventually.mono self_mem_nhdsWithin fun t (ht : t₀ ≤ t) ↦
          h_ite t (hτ_le.trans ht))
    · simp [hy]

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma compoundTestG_eq_zero_of_notMem (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (s k n' : ℕ+) {x : X} (hx : x ∉ tsupport (V s)) (α : ℝ≥0) :
    compoundTestG V.toSpatialTestSeq σ s k n' x α = 0 := by
  rw [compoundTestG_def, show V s x = 0 from by_contra fun h ↦ hx (subset_tsupport (V s) h),
    zero_mul]

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_compoundTestG (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (s k n' : ℕ+) :
    Continuous fun p : X × ℝ≥0 ↦ compoundTestG V.toSpatialTestSeq σ s k n' p.1 p.2 := by
  simp_rw [compoundTestG_def]
  exact ((V.continuous_seq s).comp continuous_fst).mul
    ((isContAgeDiff_markTestW σ k n').continuous.comp
      (continuous_ofNNReal_compactAge.comp continuous_snd))

private lemma tendsto_markedSum_compoundTestG_nhdsWithin (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (ω : AgePopOmega V σ)
    (s k n' : ℕ+) (t₀ : ℝ≥0) : Tendsto (fun t : ℝ≥0 ↦
        markedSum (agePopProcess V σ m t ω) (compoundTestG V.toSpatialTestSeq σ s k n'))
      (𝓝[≥] t₀)
      (𝓝 (markedSum (agePopProcess V σ m t₀ ω) (compoundTestG V.toSpatialTestSeq σ s k n'))) := by
  let g := compoundTestG V.toSpatialTestSeq σ s k n'
  obtain ⟨N, hKN⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact
    (V.hasCompactSupport_seq s)
  have hev_eq : ∀ᶠ t in 𝓝[≥] t₀, markedSum (agePopProcess V σ m t ω) g =
      (∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (shellCard V σ n ω.1),
        (kthParticle V σ n i ω.1).elim 0 fun p ↦ by
          classical
          exact if unitOpenClamp (ω.2.1 (n, i)) < survivalFactor m t p.1 p.2
            then g p.1 (p.2 + t) else 0) +
      ∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (⌊(t₀ : ℝ) + 1⌋₊ + 1),
        ∑ i ∈ Finset.range (ω.2.2 (n, j)).1, immSumTerm m t ω g n j i :=
    Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t₀ zero_lt_one)))
      fun t ht ↦ markedSum_agePopProcess_of_le V σ m t ω hKN (Nat.succ_le_succ (Nat.floor_mono
        (show (t : ℝ) ≤ (t₀ : ℝ) + 1 by exact_mod_cast ht.le)))
        fun _ hx ↦ compoundTestG_eq_zero_of_notMem V σ s k n' hx
  rw [tendsto_congr' hev_eq, markedSum_agePopProcess_of_le V σ m t₀ ω hKN
    (Nat.succ_le_succ (Nat.floor_mono (le_add_of_nonneg_right zero_le_one)))
    fun _ hx ↦ compoundTestG_eq_zero_of_notMem V σ s k n' hx]
  have hg_cont : ∀ (y : X) (α : ℝ≥0), Continuous fun r : ℝ≥0 ↦ g y (α + r) := fun y α ↦
    (continuous_compoundTestG V σ s k n').comp
      (continuous_const.prodMk (continuous_const.add continuous_id))
  refine Tendsto.add (tendsto_finsetSum _ fun n _ ↦ tendsto_finsetSum _ fun i _ ↦ ?_)
    (tendsto_finsetSum _ fun n _ ↦ tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦
      tendsto_immSumTerm_nhdsWithin hm ω (fun y ↦ by simpa using hg_cont y 0) n j i t₀)
  cases kthParticle V σ n i ω.1 with
  | none => simp
  | some p =>
    dsimp only [Option.elim_some]
    exact tendsto_indicator_survival_nhdsWithin hm (hg_cont p.1 p.2)
      (unitOpenClamp (ω.2.1 (n, i))) p.1 p.2 t₀

/-- Under `IsDepartureRate m`, every sample path `t ↦ agePopProcess V σ m t ω` is everywhere
right-continuous in `MarkedConfig V σ`. -/
theorem isRightContinuous_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (ω : AgePopOmega V σ) :
    IsRightContinuous fun t ↦ agePopProcess V σ m t ω := by
  intro t₀; rw [continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG⟩ := eventually_atTop.mp ((tendsto_order.mp summable_two_zpow_neg_triple.hasSum).1
    (1 - ε / 2) (by rw [tsum_two_zpow_neg_triple]; linarith))
  have hsplit := summable_two_zpow_neg_triple.sum_add_tsum_compl (s := G)
  rw [tsum_two_zpow_neg_triple] at hsplit
  change ∑ p ∈ G, wt3 p + (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3 p.1) = 1 at hsplit
  have hG_tail : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3 p.1) < ε / 2 := by
    have hG' : 1 - ε / 2 < ∑ p ∈ G, wt3 p := hG G le_rfl; linarith
  refine ((eventually_all_finset G).mpr fun q _ ↦ ?_).mono fun t ht ↦
    markedConfigDist_lt_of_finset hε hG_tail ht
  filter_upwards [(Metric.tendsto_nhds.mp (tendsto_markedSum_compoundTestG_nhdsWithin V σ hm ω
    q.1 q.2.1 q.2.2 t₀)) (ε / 2) (half_pos hε)] with t ht
  rw [markedConfigDistPart_def]; exact (Real.dist_eq _ _ ▸ ht).le

end PopulationProcess

/-! ### Filtration, progressive measurability, and integral measurability -/

section FiltrationAndProgressive

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private lemma measurable_option_elim_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {b : β → γ} (hb : Measurable b) {f : α × β → γ} (hf : Measurable f) :
    Measurable fun p : Option α × β ↦ p.1.elim (b p.2) (fun a ↦ f (a, p.2)) := fun s hs ↦ by
  have hpre : (fun p : Option α × β ↦ p.1.elim (b p.2) (fun a ↦ f (a, p.2))) ⁻¹' s =
      ({none} ×ˢ (b ⁻¹' s)) ∪ ((Prod.map (some : α → Option α) id) '' (f ⁻¹' s)) := by
    ext ⟨ox, z⟩; cases ox <;> simp [Prod.map]
  exact hpre ▸ (Option.measurableSet_none.prod (hb hs)).union
    ((Option.measurableEmbedding_some.prodMap MeasurableEmbedding.id).measurableSet_image.mpr
      (hf hs))

omit [PolishSpace X] [LocallyCompactSpace X] in
private lemma measurable_survivalFactor_prod {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) :
    Measurable fun p : ℝ≥0 × X × ℝ≥0 ↦ survivalFactor m p.1 p.2.1 p.2.2 := by
  have hM := (continuous_cumHazard hm).measurable; simp_rw [survivalFactor_def]
  exact Real.continuous_exp.measurable.comp ((hM.comp measurable_snd).sub
    (hM.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add measurable_fst))))

/-- Measurability of `agePopProcess V σ m t : AgePopOmega V σ → MarkedConfig V σ` at each fixed
time `t : ℝ≥0`. -/
@[fun_prop] theorem measurable_agePopProcess_eval (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0) :
    Measurable (agePopProcess V σ m t) := by
  classical
  rw [measurable_markedConfig_iff]; intro s k n'
  let g : X → ℝ≥0 → ℝ := compoundTestG V.toSpatialTestSeq σ s k n'
  obtain ⟨N, hKN⟩ := (CompactExhaustion.choice X).exists_superset_of_isCompact
    (V.hasCompactSupport_seq s)
  rw [show (fun ω : AgePopOmega V σ ↦ markedSum (agePopProcess V σ m t ω) g) = fun ω ↦
      (∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (shellCard V σ n ω.1),
        (kthParticle V σ n i ω.1).elim 0 fun p ↦ if unitOpenClamp (ω.2.1 (n, i)) <
          survivalFactor m t p.1 p.2 then g p.1 (p.2 + t) else 0) +
      ∑ n ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (⌊(t : ℝ)⌋₊ + 1),
        ∑ i ∈ Finset.range (ω.2.2 (n, j)).1, immSumTerm m t ω g n j i from
    funext fun ω ↦ markedSum_agePopProcess V σ m t ω hKN
      fun _ hx ↦ compoundTestG_eq_zero_of_notMem V σ s k n' hx]
  have hg_meas := (continuous_compoundTestG V σ s k n').measurable
  have hsurv_meas := measurable_survivalFactor_prod hm
  refine Measurable.add (Finset.measurable_sum _ fun n _ ↦ measurable_of_tendsto_metrizable
    (fun M ↦ Finset.measurable_sum (Finset.range M) fun i _ ↦ measurable_kthParticle_elim_prod
      measurable_const (Measurable.ite (measurableSet_lt (measurable_unitOpenClamp.comp
        ((measurable_pi_apply (n, i)).comp (measurable_fst.comp
          (measurable_snd.comp measurable_fst))))
        (hsurv_meas.comp (measurable_const.prodMk measurable_snd)))
        (hg_meas.comp ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).add measurable_const)))
        measurable_const) measurable_fst n i)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := shellCard V σ n ω.1)
      fun M hM ↦ (Finset.sum_subset (Finset.range_mono hM) fun i _ hi ↦ by
        simp [(kthParticle_eq_none_iff V σ n i ω.1).mpr
          (not_lt.mp (Finset.mem_range.not.mp hi))]).symm))
    (Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
  let termImm : ℕ → AgePopOmega V σ → ℝ := fun i ω ↦
    if i < (ω.2.2 (n, j)).1 then immSumTerm m t ω g n j i else 0
  have hτ : Measurable fun q : X × ℝ × ℝ ↦ immBirthTime j q.2.1 :=
    (measurable_immBirthTime j).comp (measurable_fst.comp measurable_snd)
  have h_inner : Measurable fun p : Option X × ℝ × ℝ ↦ p.1.elim (0 : ℝ) fun y ↦
      if y ∈ shellSet X n ∧ immBirthTime j p.2.1 ≤ t ∧
          unitOpenClamp p.2.2 < survivalFactor m (t - immBirthTime j p.2.1) y 0
      then g y (t - immBirthTime j p.2.1) else 0 :=
    measurable_option_elim_prod measurable_const (Measurable.ite
      (((measurableSet_shellSet n).preimage measurable_fst).inter ((measurableSet_le hτ
        measurable_const).inter (measurableSet_lt (measurable_unitOpenClamp.comp
          (measurable_snd.comp measurable_snd)) (hsurv_meas.comp ((measurable_const.sub hτ).prodMk
            (measurable_fst.prodMk measurable_const))))))
      (hg_meas.comp (measurable_fst.prodMk ((measurable_const (a := t)).sub hτ)))
      (measurable_const (a := (0 : ℝ))))
  have hblk : Measurable fun ω : AgePopOmega V σ ↦ ω.2.2 (n, j) :=
    (measurable_pi_apply (n, j)).comp (measurable_snd.comp measurable_snd)
  exact measurable_of_tendsto_metrizable (f := fun M ω ↦ ∑ i ∈ Finset.range M, termImm i ω)
    (fun M ↦ Finset.measurable_sum (Finset.range M) fun i _ ↦ Measurable.ite
      (measurableSet_lt measurable_const (measurable_fst.comp hblk))
      (h_inner.comp ((measurable_pi_apply i).comp (measurable_snd.comp hblk))) measurable_const)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := (ω.2.2 (n, j)).1)
      fun M hM ↦ by
        rw [← Finset.sum_subset (Finset.range_mono hM) fun i _ hi ↦ by
          simp [termImm, Finset.mem_range.not.mp hi]]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [termImm, Finset.mem_range.mp hi])

/-- Natural filtration of `agePopProcess V σ m` on `AgePopOmega V σ`. -/
def agePopFiltration (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (AgePopOmega V σ)) :=
  Filtration.natural (agePopProcess V σ m) fun t ↦
    (measurable_agePopProcess_eval V σ hm t).stronglyMeasurable

/-- Definitional unfolding of `agePopFiltration`. -/
theorem agePopFiltration_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) : agePopFiltration V σ hm = Filtration.natural (agePopProcess V σ m)
      fun t ↦ (measurable_agePopProcess_eval V σ hm t).stronglyMeasurable := by rfl

/-- `agePopProcess V σ m` is adapted to `agePopFiltration V σ hm`. -/
theorem adapted_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) : Adapted (agePopFiltration V σ hm) (agePopProcess V σ m) :=
  (Filtration.stronglyAdapted_natural (m := inferInstance) (u := agePopProcess V σ m) _).adapted

/-- `agePopProcess V σ m` is progressively measurable wrt `agePopFiltration V σ hm`. -/
theorem isProgressive_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) :
    IsProgressive (agePopFiltration V σ hm) (agePopProcess V σ m) :=
  (adapted_agePopProcess V σ hm).isProgressive_of_isRightContinuous
    (isRightContinuous_agePopProcess V σ hm)

/-- Joint Borel measurability of `Function.uncurry (agePopProcess V σ m)`. -/
theorem measurable_uncurry_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) :
    Measurable (Function.uncurry (agePopProcess V σ m)) :=
  (isProgressive_agePopProcess V σ hm).measurable

private lemma measurable_integral_of_isProgressive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → E}
    (hu : IsProgressive ℱ u) (t : ℝ≥0) (G : BoundedBorelMap E ℝ) :
    Measurable[ℱ t] (fun ω ↦ ∫ r in (0 : ℝ)..(t : ℝ), G (u (Real.toNNReal r) ω)) := by
  let F : ℝ → Ω → ℝ := fun r ω ↦ G (u (min (Real.toNNReal r) t) ω)
  have hF_meas : Measurable[MeasurableSpace.prod inferInstance (ℱ t)] (uncurry F) :=
    (G.measurable.comp (((ℱ.measurable_progressive_iff (f := Function.uncurry u)).mpr hu).comp
      (ℱ.measurable_inclusion_progressive t))).comp
      ((((((measurable_real_toNNReal.comp measurable_id).min measurable_const).subtype_mk
        (h := fun r ↦ min_le_right _ _)).comp measurable_fst)).prodMk measurable_snd)
  rw [← show (fun ω ↦ ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), F r ω) =
      fun ω ↦ ∫ r in (0 : ℝ)..(t : ℝ), G (u (Real.toNNReal r) ω) from funext fun ω ↦ by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp only [F]; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]]
  exact (@MeasureTheory.StronglyMeasurable.integral_prod_left ℝ Ω ℝ inferInstance (ℱ t)
    (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) _ _ _ F
    (@Measurable.stronglyMeasurable (ℝ × Ω) ℝ _ (MeasurableSpace.prod inferInstance (ℱ t))
      _ _ _ _ _ hF_meas)).measurable

/-- Time integrals `ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (agePopProcess V σ m (Real.toNNReal u) ω)`
of bounded Borel observables are `agePopFiltration V σ hm t`-measurable. -/
theorem measurable_integral_agePopProcess (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (t : ℝ≥0)
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    Measurable[agePopFiltration V σ hm t]
      (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (agePopProcess V σ m (Real.toNNReal u) ω)) :=
  measurable_integral_of_isProgressive (isProgressive_agePopProcess V σ hm) t G

end FiltrationAndProgressive

end

end Papers.arxiv_2112_04992
