module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
import TauCeti.Probability.Process.Poisson.Characterization
import TauCeti.Probability.Process.Poisson.Simplicity

/-!
# Marked Poisson Jump Measures and Compensated Integral Strong Laws

This module develops the marked Poisson random measure infrastructure used by the Lévy-jump
COVID-19 SIRS system (`arXiv:2112.14876`, Section 4):

1. **Canonical realization and time projection**: `isPoissonRandomMeasure_poissonLaw`,
   `isPoissonRandomMeasure_timeProj`, and `ae_eq_zero_of_univ_eq_zero`.
2. **Simple jump-measure structure**: `IsSimpleJumpMeasure`, proving almost-sure simplicity
   (`IsPoissonRandomMeasure.ae_isSimpleJumpMeasure`) and stability under temporal restriction
   (`IsSimpleJumpMeasure.restrict_fst`).
3. **Jump times, counts, and measurable marks**: `jumpTimeNN`, `jumpTime`, `jumpCount`, `jumpMark`,
   strict monotonicity of finite jump times, unboundedness of jump times, and the finite Dirac-sum
   decomposition `IsSimpleJumpMeasure.restrict_Ioc_eq_sum_dirac` /
   `IsSimpleJumpMeasure.integral_Ioc_eq_finset_sum`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Canonical Poisson Law and Temporal Projection -/

section CanonicalPoisson

/-- The canonical configuration law `Λ.poissonLaw` defines a Poisson random measure with
intensity `Λ` on `(Measure X, Λ.poissonLaw, id)`. -/
theorem isPoissonRandomMeasure_poissonLaw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw Λ hf

/-- Projecting a marked Poisson random measure on `ℝ≥0 × Z` with finite mark intensity `ν` onto
time yields a homogeneous Poisson random measure on `ℝ≥0` with rate `(ν univ).toNNReal`. -/
theorem isPoissonRandomMeasure_timeProj {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z} [IsFiniteMeasure ν]
    (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) :
    IsPoissonRandomMeasure P (fun ω ↦ (Prm ω).map Prod.fst)
      (((ν Set.univ).toNNReal : ℝ≥0∞) • nnvolume) := by
  have hmap : (nnvolume.prod ν).map Prod.fst = ((ν Set.univ).toNNReal : ℝ≥0∞) • nnvolume := by
    rw [Measure.map_fst_prod, ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]
  exact hmap ▸ hPrm.map measurable_fst

/-- Any Poisson random measure whose intensity assigns zero mass to `Set.univ` vanishes almost
surely. -/
theorem ae_eq_zero_of_univ_eq_zero {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Prm : Ω → Measure X} {Λ : Measure X}
    (h : IsPoissonRandomMeasure P Prm Λ) (hΛ : Λ Set.univ = 0) :
    ∀ᵐ ω ∂P, Prm ω = 0 := by
  have hlaw := h.hasLaw MeasurableSet.univ (by simp [hΛ])
  simp only [hΛ, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.map_dirac] at hlaw
  have hmem : ∀ᵐ ω ∂P, Prm ω Set.univ = 0 := by
    rw [← ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0), hlaw.map_eq]
    simp
  filter_upwards [hmem] with ω hω
  exact Measure.measure_univ_eq_zero.mp hω

end CanonicalPoisson

/-! ### 2. Simple Marked Jump Measures -/

section SimpleJumpMeasure

variable {Z : Type*} [MeasurableSpace Z]

/-- A marked counting measure `μ` on `ℝ≥0 × Z` is a simple jump measure if it has no mass at
time `0`, has locally finite integer-valued time projection with singleton masses at most `1`,
and is itself integer-valued. -/
@[expose]
def IsSimpleJumpMeasure (μ : Measure (ℝ≥0 × Z)) : Prop :=
  μ ({0} ×ˢ Set.univ) = 0 ∧
    IsLocallyFiniteMeasure (μ.map Prod.fst) ∧
    (μ.map Prod.fst).IsIntegerValued ∧
    (∀ t : ℝ≥0, (μ.map Prod.fst) {t} ≤ 1) ∧
    μ.IsIntegerValued

/-- Defining equation for `IsSimpleJumpMeasure`. -/
theorem isSimpleJumpMeasure_def (μ : Measure (ℝ≥0 × Z)) :
    IsSimpleJumpMeasure μ =
      (μ ({0} ×ˢ Set.univ) = 0 ∧
        IsLocallyFiniteMeasure (μ.map Prod.fst) ∧
        (μ.map Prod.fst).IsIntegerValued ∧
        (∀ t : ℝ≥0, (μ.map Prod.fst) {t} ≤ 1) ∧
        μ.IsIntegerValued) := rfl

@[simp, grind =]
theorem isSimpleJumpMeasure_iff {μ : Measure (ℝ≥0 × Z)} :
    IsSimpleJumpMeasure μ ↔
      μ ({0} ×ˢ Set.univ) = 0 ∧
        IsLocallyFiniteMeasure (μ.map Prod.fst) ∧
        (μ.map Prod.fst).IsIntegerValued ∧
        (∀ t : ℝ≥0, (μ.map Prod.fst) {t} ≤ 1) ∧
        μ.IsIntegerValued := Iff.rfl

private lemma map_fst_restrict_prod_univ (μ : Measure (ℝ≥0 × Z)) {S : Set ℝ≥0}
    (hS : MeasurableSet S) :
    (μ.restrict (S ×ˢ Set.univ)).map Prod.fst = (μ.map Prod.fst).restrict S := by
  ext B hB
  rw [Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB),
    Measure.restrict_apply hB,
    Measure.map_apply measurable_fst (hB.inter hS)]
  congr 1
  ext p
  simp [Set.mem_prod]

/-- Restricting a simple jump measure to `S ×ˢ Set.univ` (for measurable `S : Set ℝ≥0`) yields
a simple jump measure. -/
theorem IsSimpleJumpMeasure.restrict_fst {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ)
    {S : Set ℝ≥0} (hS : MeasurableSet S) :
    IsSimpleJumpMeasure (μ.restrict (S ×ˢ Set.univ)) := by
  rw [isSimpleJumpMeasure_iff, map_fst_restrict_prod_univ μ hS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm ((Measure.restrict_le_self _).trans_eq hμ.1) bot_le
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨U, hxU, hU⟩ := hμ.2.1.1 x
    exact ⟨U, hxU, (Measure.restrict_le_self _).trans_lt hU⟩
  · exact hμ.2.2.1.restrict
  · intro t
    exact (Measure.restrict_le_self _).trans (hμ.2.2.2.1 t)
  · exact hμ.2.2.2.2.restrict

/-- Almost every realization of a marked Poisson random measure on `ℝ≥0 × Z` with finite mark
intensity `ν` is a simple jump measure (assuming `StandardBorelSpace Z`). -/
theorem IsPoissonRandomMeasure.ae_isSimpleJumpMeasure {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Z] {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
    [IsFiniteMeasure ν] (hPrm : IsPoissonRandomMeasure P Prm (nnvolume.prod ν)) :
    ∀ᵐ ω ∂P, IsSimpleJumpMeasure (Prm ω) := by
  have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
  let τ : Ω → Measure ℝ≥0 := fun ω ↦ (Prm ω).map Prod.fst
  let r : ℝ≥0 := (ν Set.univ).toNNReal
  have hτ : IsPoissonRandomMeasure P τ ((r : ℝ≥0∞) • nnvolume) :=
    isPoissonRandomMeasure_timeProj hPrm
  have h0 : ∀ᵐ ω ∂P, Prm ω ({0} ×ˢ Set.univ) = 0 := by
    have hzero : (nnvolume.prod ν) ({0} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, show nnvolume ({0} : Set ℝ≥0) = 0 from by simp, zero_mul]
    have hlaw := hPrm.hasLaw ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)
      (by simp [hzero])
    simp only [hzero, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.map_dirac] at hlaw
    rw [← ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0), hlaw.map_eq]
    simp
  have : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hlf : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (τ ω) :=
    hτ.ae_isLocallyFiniteMeasure
  have hint1 : ∀ᵐ ω ∂P, (τ ω).IsIntegerValued :=
    hτ.ae_isIntegerValued
  have hint2 : ∀ᵐ ω ∂P, (Prm ω).IsIntegerValued :=
    hPrm.ae_isIntegerValued
  let N : ℝ≥0 → Ω → ℕ := fun t ω ↦ ⌊(τ ω (Ioc 0 t)).toNNReal⌋₊
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω ↦ by simp [N]
  have hmono : ∀ᵐ ω ∂P, Monotone (fun t ↦ N t ω) :=
    hτ.ae_monotone_nat_count
  have hstat : ∀ s h, IdentDistrib (fun ω ↦ N (s + h) ω - N s ω)
      (fun ω ↦ N h ω - N 0 ω) P P := by
    intro s h
    have heq : (fun ω ↦ N h ω - N 0 ω) = N h := by
      funext ω; simp [hN0 ω]
    rw [heq]
    exact identDistrib_sub_of_hasLaw_poissonMeasure
      (fun a b hab ↦ hτ.hasLaw_nat_count_sub_smul_nnvolume hab)
      (fun t ↦ by simpa using hτ.hasLaw_nat_count_Ioc_smul_nnvolume 0 t) s h
  have hsmall : (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ N h ω - N 0 ω}) =o[𝓝[>] 0]
      (fun h ↦ (h : ℝ)) := by
    have hlim := (tendsto_small_time_of_hasLaw_poissonMeasure (P := P) (N := N) r
      (fun t ↦ by simpa using hτ.hasLaw_nat_count_Ioc_smul_nnvolume 0 t)).2
    have heq_fn : (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ N h ω - N 0 ω}) =
        (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ N h ω}) := by
      funext h; simp [hN0]
    rw [heq_fn, Asymptotics.isLittleO_iff_tendsto']
    · simpa [div_eq_mul_inv] using hlim
    · filter_upwards [self_mem_nhdsWithin] with h hh hzero
      exact absurd hzero (NNReal.coe_ne_zero.mpr (ne_of_gt hh))
  have hsimp : ∀ᵐ ω ∂P, ∀ t > (0 : ℝ≥0), ∃ s < t, N t ω ≤ N s ω + 1 :=
    ae_count_le_add_one_of_small_time hmono hstat hsmall
  filter_upwards [h0, hlf, hint1, hint2, hsimp] with ω hω0 hωlf hωint1 hωint2 hωsimp
  refine isSimpleJumpMeasure_iff.mpr ⟨hω0, hωlf, hωint1, ?_, hωint2⟩
  intro t
  have hτ0 : τ ω {0} = 0 := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton 0),
      show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by ext p; simp]
    exact hω0
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht0 | ht
  · dsimp only [τ] at hτ0
    rw [← ht0, hτ0]
    exact zero_le
  · obtain ⟨s, hst, hNs⟩ := hωsimp t ht
    have hIoc_s_fin : τ ω (Ioc 0 s) < ∞ :=
      (measure_mono Ioc_subset_Iic_self).trans_lt (measure_Iic_lt_top (μ := τ ω))
    have hIoc_t_fin : τ ω (Ioc 0 t) < ∞ :=
      (measure_mono Ioc_subset_Iic_self).trans_lt (measure_Iic_lt_top (μ := τ ω))
    obtain ⟨ks, hks⟩ := hωint1.exists_eq_natCast measurableSet_Ioc hIoc_s_fin
    obtain ⟨kt, hkt⟩ := hωint1.exists_eq_natCast measurableSet_Ioc hIoc_t_fin
    have hNs_eq : N s ω = ks := by simp [N, hks]
    have hNt_eq : N t ω = kt := by simp [N, hkt]
    have hsplit : τ ω (Ioc 0 s) + τ ω (Ioc s t) = τ ω (Ioc 0 t) := by
      rw [← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc zero_le hst.le]
    have hst_val : τ ω (Ioc s t) = ((kt - ks : ℕ) : ℝ≥0∞) := by
      have hle_k : ks ≤ kt := by
        have hle_m : τ ω (Ioc 0 s) ≤ τ ω (Ioc 0 t) :=
          measure_mono (Ioc_subset_Ioc_right hst.le)
        rw [hks, hkt] at hle_m
        exact_mod_cast hle_m
      rw [hks, hkt] at hsplit
      have h1 : (ks : ℝ≥0∞) + τ ω (Ioc s t) = (ks : ℝ≥0∞) + ((kt - ks : ℕ) : ℝ≥0∞) := by
        rw [hsplit, ← Nat.cast_add, Nat.add_sub_of_le hle_k]
      exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top ks)).mp h1
    have hsub_le : kt - ks ≤ 1 := by
      rw [hNs_eq, hNt_eq] at hNs
      omega
    calc
      τ ω {t} ≤ τ ω (Ioc s t) :=
        measure_mono (singleton_subset_iff.mpr ⟨hst, le_rfl⟩)
      _ = ((kt - ks : ℕ) : ℝ≥0∞) := hst_val
      _ ≤ 1 := by exact_mod_cast hsub_le

end SimpleJumpMeasure

/-! ### 3. Jump Times, Counts, Marks, and Finite-Sum Decomposition -/

section JumpExtraction

variable {Z : Type*} [MeasurableSpace Z]

/-- The `k`-th jump time of `μ : Measure (ℝ≥0 × Z)` in `ℝ≥0∞` (or `∞` if fewer than `k + 1`
jumps occur). -/
@[expose]
def jumpTimeNN (μ : Measure (ℝ≥0 × Z)) (k : ℕ) : ℝ≥0∞ :=
  (μ.map Prod.fst).occurrenceTime k

/-- Defining equation for `jumpTimeNN`. -/
theorem jumpTimeNN_def (μ : Measure (ℝ≥0 × Z)) (k : ℕ) :
    jumpTimeNN μ k = (μ.map Prod.fst).occurrenceTime k := rfl

@[fun_prop]
theorem measurable_jumpTimeNN (k : ℕ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ jumpTimeNN μ k) :=
  (Measure.measurable_occurrenceTime k).comp (Measure.measurable_map Prod.fst measurable_fst)

/-- Real-valued `k`-th jump time `(jumpTimeNN μ k).toReal`. -/
@[expose]
def jumpTime (μ : Measure (ℝ≥0 × Z)) (k : ℕ) : ℝ :=
  (jumpTimeNN μ k).toReal

/-- Defining equation for `jumpTime`. -/
theorem jumpTime_def (μ : Measure (ℝ≥0 × Z)) (k : ℕ) :
    jumpTime μ k = (jumpTimeNN μ k).toReal := rfl

@[fun_prop]
theorem measurable_jumpTime (k : ℕ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ jumpTime μ k) :=
  ENNReal.measurable_toReal.comp (measurable_jumpTimeNN k)

/-- Number of jumps of `μ` occurring in `[0, T]` (`T : ℝ≥0`). -/
@[expose]
def jumpCount (μ : Measure (ℝ≥0 × Z)) (T : ℝ≥0) : ℕ :=
  ⌊((μ.map Prod.fst) (Iic T)).toNNReal⌋₊

/-- Defining equation for `jumpCount`. -/
theorem jumpCount_def (μ : Measure (ℝ≥0 × Z)) (T : ℝ≥0) :
    jumpCount μ T = ⌊((μ.map Prod.fst) (Iic T)).toNNReal⌋₊ := rfl

@[fun_prop]
theorem measurable_jumpCount (T : ℝ≥0) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ jumpCount μ T) :=
  Nat.measurable_floor.comp
    (((Measure.measurable_coe measurableSet_Iic).comp
      (Measure.measurable_map Prod.fst measurable_fst)).ennreal_toNNReal)

private def dyadicMarkVal [StandardBorelSpace Z]
    (μ : Measure (ℝ≥0 × Z)) (k m : ℕ) : ℝ :=
  let h : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
  let eZ : Z → ℝ := embeddingReal Z
  ∑ j ∈ Finset.range ((m + 1) * 2 ^ m),
    let a : ℝ≥0 := (j : ℝ≥0) * h
    let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * h
    @ite _ ((a : ℝ≥0∞) < jumpTimeNN μ k ∧ jumpTimeNN μ k ≤ (b : ℝ≥0∞))
      (Classical.propDecidable _)
      (min Real.pi
        (@ite _ (μ (Ioc a b ×ˢ Set.univ) < ⊤) (Classical.propDecidable _)
          (∫⁻ p in Ioc a b ×ˢ Set.univ,
            ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2) ∂μ).toReal
          0))
      0

private lemma measurable_dyadicMarkVal [StandardBorelSpace Z] (k m : ℕ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ dyadicMarkVal μ k m) := by
  classical
  let h : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
  let eZ : Z → ℝ := embeddingReal Z
  have heZ : MeasurableEmbedding eZ := measurableEmbedding_embeddingReal Z
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  let a : ℝ≥0 := (j : ℝ≥0) * h
  let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) * h
  have hS : MeasurableSet (Ioc a b ×ˢ Set.univ : Set (ℝ≥0 × Z)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hcond : MeasurableSet {μ : Measure (ℝ≥0 × Z) |
      (a : ℝ≥0∞) < jumpTimeNN μ k ∧ jumpTimeNN μ k ≤ (b : ℝ≥0∞)} :=
    (measurableSet_lt measurable_const (measurable_jumpTimeNN k)).inter
      (measurableSet_le (measurable_jumpTimeNN k) measurable_const)
  have hfin : MeasurableSet {μ : Measure (ℝ≥0 × Z) | μ (Ioc a b ×ˢ Set.univ) < ⊤} :=
    measurableSet_lt (Measure.measurable_coe hS) measurable_const
  have hg : Measurable (fun p : ℝ≥0 × Z ↦ ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2)) :=
    ((Real.continuous_arctan.measurable.comp (heZ.measurable.comp measurable_snd)).add
      measurable_const).ennreal_ofReal
  have hint : Measurable (fun μ : Measure (ℝ≥0 × Z) ↦
      (∫⁻ p in Ioc a b ×ˢ Set.univ,
        ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2) ∂μ).toReal) := by
    have hrw : (fun μ : Measure (ℝ≥0 × Z) ↦
        (∫⁻ p in Ioc a b ×ˢ Set.univ,
          ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2) ∂μ).toReal) =
        fun μ ↦ (∫⁻ p, (Ioc a b ×ˢ Set.univ).indicator
          (fun p ↦ ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2)) p ∂μ).toReal := by
      funext μ; rw [lintegral_indicator hS]
    rw [hrw]
    exact (Measure.measurable_lintegral (hg.indicator hS)).ennreal_toReal
  have hval : Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ min Real.pi
      (@ite _ (μ (Ioc a b ×ˢ Set.univ) < ⊤) (Classical.propDecidable _)
        (∫⁻ p in Ioc a b ×ˢ Set.univ,
          ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2) ∂μ).toReal
        0)) :=
    measurable_const.min (hint.ite hfin measurable_const)
  exact hval.ite hcond measurable_const

/-- Measurable extraction of the `k`-th jump mark in `Option Z` (`none` if `jumpTimeNN μ k = ∞`
or `Z` is empty). -/
def jumpMark [StandardBorelSpace Z] (μ : Measure (ℝ≥0 × Z)) (k : ℕ) : Option Z :=
  @dite _ (Nonempty Z) (Classical.propDecidable _)
    (fun _ ↦ @ite _ (jumpTimeNN μ k < ∞) (Classical.propDecidable _)
      (some ((measurableEmbedding_embeddingReal Z).invFun
        (Real.tan (liminf (fun m ↦ dyadicMarkVal μ k m) atTop - Real.pi / 2))))
      none)
    (fun _ ↦ none)

private lemma measurable_real_tan : Measurable Real.tan := by
  have h : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

@[fun_prop]
theorem measurable_jumpMark [StandardBorelSpace Z] (k : ℕ) :
    Measurable (fun μ : Measure (ℝ≥0 × Z) ↦ jumpMark μ k) := by
  by_cases hZ : Nonempty Z
  · have hlim : Measurable (fun μ : Measure (ℝ≥0 × Z) ↦
        liminf (fun m ↦ dyadicMarkVal μ k m) atTop) :=
      Measurable.liminf (fun m ↦ measurable_dyadicMarkVal k m)
    have heZ := measurableEmbedding_embeddingReal Z
    have hsome : Measurable (fun μ : Measure (ℝ≥0 × Z) ↦
        some (heZ.invFun (Real.tan
          (liminf (fun m ↦ dyadicMarkVal μ k m) atTop - Real.pi / 2)))) :=
      Option.measurable_some.comp (heZ.measurable_invFun.comp
        (measurable_real_tan.comp (hlim.sub measurable_const)))
    have hfin : MeasurableSet {μ : Measure (ℝ≥0 × Z) | jumpTimeNN μ k < ∞} :=
      measurableSet_lt (measurable_jumpTimeNN k) measurable_const
    have heq : (fun μ : Measure (ℝ≥0 × Z) ↦ jumpMark μ k) =
        fun μ ↦ @ite _ (jumpTimeNN μ k < ∞) (Classical.propDecidable _)
          (some (heZ.invFun (Real.tan
            (liminf (fun m ↦ dyadicMarkVal μ k m) atTop - Real.pi / 2))))
          none := by
      funext μ
      unfold jumpMark
      split_ifs <;> rfl
    rw [heq]
    exact hsome.ite hfin measurable_const
  · have heq : (fun μ : Measure (ℝ≥0 × Z) ↦ jumpMark μ k) = fun _ ↦ none := by
      funext μ
      unfold jumpMark
      split_ifs; rfl
    rw [heq]
    exact measurable_const

/-- On a simple jump measure, `(jumpCount μ T : ℝ≥0∞)` equals the time-projected measure of
`Iic T`. -/
theorem IsSimpleJumpMeasure.jumpCount_eq_self {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) (T : ℝ≥0) :
    (jumpCount μ T : ℝ≥0∞) = (μ.map Prod.fst) (Iic T) := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  obtain ⟨n, hn⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Iic
    (measure_Iic_lt_top (μ := μ.map Prod.fst))
  rw [jumpCount_def, hn]
  simp

/-- The `k`-th jump occurs at or before `T` iff `k < jumpCount μ T`. -/
theorem IsSimpleJumpMeasure.jumpTimeNN_le_iff {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) (k : ℕ) (T : ℝ≥0) :
    jumpTimeNN μ k ≤ T ↔ k < jumpCount μ T := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  rw [jumpTimeNN_def, Measure.occurrenceTime_le_iff, ← hμ.jumpCount_eq_self T]
  exact_mod_cast Nat.succ_le_iff

/-- If `jumpCount μ T ≤ k`, the `k`-th jump occurs strictly after `T`. -/
theorem IsSimpleJumpMeasure.lt_jumpTimeNN_of_jumpCount_le {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) {T : ℝ≥0} {k : ℕ} (hk : jumpCount μ T ≤ k) :
    (T : ℝ≥0∞) < jumpTimeNN μ k := by
  by_contra! hle
  exact absurd ((hμ.jumpTimeNN_le_iff k T).mp hle) (not_lt.mpr hk)

/-- The jump times of a simple jump measure diverge to `⊤`. -/
theorem IsSimpleJumpMeasure.tendsto_jumpTimeNN_top {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) : Tendsto (jumpTimeNN μ) atTop (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro T
  refine eventually_atTop.mpr ⟨jumpCount μ T, fun k hk ↦ ?_⟩
  exact hμ.lt_jumpTimeNN_of_jumpCount_le hk

/-- A simple jump measure has `jumpCount μ 0 = 0`. -/
theorem IsSimpleJumpMeasure.jumpCount_zero {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) : jumpCount μ 0 = 0 := by
  have h0 : (μ.map Prod.fst) (Iic 0) = 0 := by
    rw [show Iic (0 : ℝ≥0) = {0} by ext t; simp]
    rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
    simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
      ext p; simp] using hμ.1
  have hc := hμ.jumpCount_eq_self 0
  rw [h0] at hc
  exact_mod_cast hc

/-- Every jump time of a simple jump measure is strictly positive. -/
theorem IsSimpleJumpMeasure.jumpTimeNN_pos {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) (k : ℕ) : 0 < jumpTimeNN μ k := by
  by_contra! hle
  have h0 : jumpTimeNN μ k ≤ (0 : ℝ≥0) := by simpa using hle
  rw [hμ.jumpTimeNN_le_iff k 0, hμ.jumpCount_zero] at h0
  exact Nat.not_lt_zero k h0

private lemma Iio_eq_iUnion_Iic_sub {t : ℝ≥0} (ht : 0 < t) :
    ∃ s : ℕ → ℝ≥0, Monotone s ∧ (∀ n, s n < t) ∧ ⋃ n : ℕ, Iic (s n) = Iio t := by
  let s : ℕ → ℝ≥0 := fun n ↦ t - t / ((n : ℝ≥0) + 2)
  refine ⟨s, fun m n hmn ↦ ?_, fun n ↦ ?_, ?_⟩
  · exact tsub_le_tsub_left (div_le_div_of_nonneg_left ht.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)) t
  · exact tsub_lt_self ht (div_pos ht (by positivity))
  · ext x
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hxn⟩; exact hxn.trans_lt (tsub_lt_self ht (div_pos ht (by positivity)))
    · intro hxt
      have hxt_r : (0 : ℝ) < (t : ℝ) - (x : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hxt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hxt_r (ht : 0 < (t : ℝ)))
      refine ⟨n, ?_⟩
      have hdiv : (t : ℝ) / ((n : ℝ) + 2) ≤ (t : ℝ) - x := by
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : (t : ℝ) / ((n : ℝ) + 2) < (t : ℝ) / ((n : ℝ) + 1) := by
          gcongr; linarith
        have h2 : (t : ℝ) / ((n : ℝ) + 1) < (t : ℝ) - x := by
          calc
            (t : ℝ) / ((n : ℝ) + 1) = (t : ℝ) * (1 / ((n : ℝ) + 1)) := by ring
            _ < (t : ℝ) * (((t : ℝ) - x) / (t : ℝ)) :=
              mul_lt_mul_of_pos_left hn (ht : 0 < (t : ℝ))
            _ = (t : ℝ) - x := mul_div_cancel₀ _ (NNReal.coe_pos.mpr ht).ne'
        exact (h1.trans h2).le
      rw [← NNReal.coe_le_coe]
      change (x : ℝ) ≤ (t - t / ((n : ℝ≥0) + 2) : ℝ≥0)
      rw [NNReal.coe_sub (div_le_self ht.le (by norm_cast; omega)), NNReal.coe_div]
      push_cast
      linarith

/-- Time-projected measure of `Iio t`, `{t}`, and `Iic t` at the `k`-th finite jump time. -/
theorem IsSimpleJumpMeasure.map_fst_Iio_jumpTimeNN {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) {k : ℕ} (hk : jumpTimeNN μ k < ∞) :
    let t : ℝ≥0 := (jumpTimeNN μ k).toNNReal
    (μ.map Prod.fst) (Iio t) = k ∧ (μ.map Prod.fst) {t} = 1 ∧
      (μ.map Prod.fst) (Iic t) = k + 1 := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  intro t
  have ht_eq : (t : ℝ≥0∞) = jumpTimeNN μ k := ENNReal.coe_toNNReal hk.ne
  have ht_pos : 0 < t := by
    have h0 : (0 : ℝ≥0∞) < t := ht_eq ▸ hμ.jumpTimeNN_pos k
    exact_mod_cast h0
  obtain ⟨s, hs_mono, hs_lt, hs_union⟩ := Iio_eq_iUnion_Iic_sub ht_pos
  have hs_le (n : ℕ) : (μ.map Prod.fst) (Iic (s n)) ≤ k := by
    have hfin : (μ.map Prod.fst) (Iic (s n)) < ∞ := measure_Iic_lt_top
    obtain ⟨m, hm⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Iic hfin
    have hnot : ¬ (k + 1 : ℝ≥0∞) ≤ (μ.map Prod.fst) (Iic (s n)) := by
      intro hle
      have hocc : jumpTimeNN μ k ≤ s n :=
        (Measure.occurrenceTime_le_iff (μ.map Prod.fst) k (s n)).mpr hle
      rw [← ht_eq] at hocc
      exact (hs_lt n).not_ge (by exact_mod_cast hocc)
    rw [hm] at hnot ⊢
    have hlt_nat : m < k + 1 := by exact_mod_cast lt_of_not_ge hnot
    exact_mod_cast Nat.le_of_lt_succ hlt_nat
  have hIio_le : (μ.map Prod.fst) (Iio t) ≤ k := by
    rw [← hs_union, (Monotone.measure_iUnion fun m n hmn ↦ Iic_subset_Iic.mpr (hs_mono hmn))]
    exact iSup_le hs_le
  have hsplit : (μ.map Prod.fst) (Iio t) + (μ.map Prod.fst) {t} =
      (μ.map Prod.fst) (Iic t) := by
    rw [← measure_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [mem_singleton_iff] at hx2; subst hx2; exact hx1.false)
      (measurableSet_singleton t), Iio_union_right]
  have hIic_ge : (k + 1 : ℝ≥0∞) ≤ (μ.map Prod.fst) (Iic t) :=
    (Measure.occurrenceTime_le_iff (μ.map Prod.fst) k t).mp ht_eq.ge
  have hsing_le : (μ.map Prod.fst) {t} ≤ 1 := hμ.2.2.2.1 t
  have hIic_le : (μ.map Prod.fst) (Iic t) ≤ k + 1 := by
    rw [← hsplit]
    exact add_le_add hIio_le hsing_le
  have hIic_eq : (μ.map Prod.fst) (Iic t) = k + 1 := le_antisymm hIic_le hIic_ge
  have hIio_eq : (μ.map Prod.fst) (Iio t) = k := by
    refine le_antisymm hIio_le ?_
    have h1 : (k + 1 : ℝ≥0∞) ≤ (μ.map Prod.fst) (Iio t) + 1 := by
      calc
        (k + 1 : ℝ≥0∞) = (μ.map Prod.fst) (Iic t) := hIic_eq.symm
        _ = (μ.map Prod.fst) (Iio t) + (μ.map Prod.fst) {t} := hsplit.symm
        _ ≤ (μ.map Prod.fst) (Iio t) + 1 := add_le_add le_rfl hsing_le
    have hsub := tsub_le_iff_right.mpr h1
    rwa [ENNReal.add_sub_cancel_right (by simp)] at hsub
  have hsing_eq : (μ.map Prod.fst) {t} = 1 := by
    rw [hIio_eq, hIic_eq] at hsplit
    exact (ENNReal.add_right_inj (by simp : (k : ℝ≥0∞) ≠ ∞)).mp hsplit
  exact ⟨hIio_eq, hsing_eq, hIic_eq⟩

/-- Strict monotonicity of successive finite jump times on a simple jump measure. -/
theorem IsSimpleJumpMeasure.jumpTimeNN_strictMono {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) {k : ℕ} (hk : jumpTimeNN μ (k + 1) < ∞) :
    jumpTimeNN μ k < jumpTimeNN μ (k + 1) := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  let t : ℝ≥0 := (jumpTimeNN μ (k + 1)).toNNReal
  have ht_eq : (t : ℝ≥0∞) = jumpTimeNN μ (k + 1) := ENNReal.coe_toNNReal hk.ne
  have ht_pos : 0 < t := by
    have h0 : (0 : ℝ≥0∞) < t := ht_eq ▸ hμ.jumpTimeNN_pos (k + 1)
    exact_mod_cast h0
  have hIio_eq := (hμ.map_fst_Iio_jumpTimeNN hk).1
  obtain ⟨s, hs_mono, hs_lt, hs_union⟩ := Iio_eq_iUnion_Iic_sub ht_pos
  have hex : ∃ n, (k + 1 : ℝ≥0∞) ≤ (μ.map Prod.fst) (Iic (s n)) := by
    by_contra! hlt
    have hle_k (n : ℕ) : (μ.map Prod.fst) (Iic (s n)) ≤ k := by
      obtain ⟨m, hm⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Iic
        (measure_Iic_lt_top (μ := μ.map Prod.fst))
      have hlt_n := hlt n
      rw [hm] at hlt_n ⊢
      have hm_lt : m < k + 1 := by exact_mod_cast hlt_n
      exact_mod_cast Nat.le_of_lt_succ hm_lt
    have hsup : (μ.map Prod.fst) (Iio t) ≤ k := by
      rw [← hs_union, Monotone.measure_iUnion fun m n hmn ↦ Iic_subset_Iic.mpr (hs_mono hmn)]
      exact iSup_le hle_k
    rw [hIio_eq] at hsup
    push_cast at hsup
    have hk_lt : (k : ℝ≥0∞) < k + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact_mod_cast Nat.lt_succ_self k
    exact hk_lt.not_ge hsup
  obtain ⟨n, hn⟩ := hex
  have hle : jumpTimeNN μ k ≤ s n :=
    (Measure.occurrenceTime_le_iff (μ.map Prod.fst) k (s n)).mpr hn
  exact hle.trans_lt (ht_eq ▸ (by exact_mod_cast hs_lt n))

private lemma exists_unique_dirac_of_singleton_fst_eq_one [StandardBorelSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {t : ℝ≥0}
    (ht : (μ.map Prod.fst) {t} = 1) :
    ∃ u : Z, μ.restrict ({t} ×ˢ Set.univ) = Measure.dirac (t, u) := by
  let μt : Measure (ℝ≥0 × Z) := μ.restrict ({t} ×ˢ Set.univ)
  have hμt_univ : μt Set.univ = 1 := by
    rw [Measure.restrict_apply_univ,
      show ({t} ×ˢ Set.univ : Set (ℝ≥0 × Z)) = Prod.fst ⁻¹' {t} by ext p; simp,
      ← Measure.map_apply measurable_fst (measurableSet_singleton t), ht]
  have : IsFiniteMeasure μt := ⟨by simp [hμt_univ]⟩
  have hμt_int : μt.IsIntegerValued := hμ.2.2.2.2.restrict
  have hpos_nonempty : μt.positiveSingletons.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hat : μt.atomicPart = 0 := by
      rw [Measure.atomicPart_def, h_empty, Measure.restrict_empty]
    have hzero : μt = 0 := by rw [← hμt_int.atomicPart_eq_self, hat]
    simp [hzero] at hμt_univ
  obtain ⟨p₀, hp₀⟩ := hpos_nonempty
  have hp₀_one : 1 ≤ μt {p₀} := hμt_int.one_le_apply (by simpa using hp₀)
  have hdir_le : Measure.dirac p₀ ≤ μt := by
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    by_cases hp : p₀ ∈ A
    · rw [Measure.dirac_apply_of_mem hp]
      exact hp₀_one.trans (measure_mono (singleton_subset_iff.mpr hp))
    · simp [Measure.dirac_apply, hp]
  have hdir_eq : Measure.dirac p₀ = μt :=
    Measure.eq_of_le_of_measure_univ_eq hdir_le (by simp [hμt_univ])
  have hp₀_mem : p₀ ∈ ({t} ×ˢ Set.univ : Set (ℝ≥0 × Z)) := by
    by_contra hnot
    have h0 : μt {p₀} = 0 := by
      simp [μt, Measure.restrict_apply (measurableSet_singleton p₀),
        Set.singleton_inter_eq_empty.mpr hnot]
    rw [h0] at hp₀_one
    norm_num at hp₀_one
  refine ⟨p₀.2, ?_⟩
  change μt = Measure.dirac (t, p₀.2)
  rw [← hdir_eq, show p₀ = (t, p₀.2) from Prod.ext (by simpa using hp₀_mem) rfl]

/-- Whenever the `k`-th jump time is finite, `jumpMark μ k` recovers the unique mark `u` of the
restricted Dirac atom `Measure.dirac ((jumpTimeNN μ k).toNNReal, u)`. -/
theorem IsSimpleJumpMeasure.jumpMark_eq_some [StandardBorelSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {k : ℕ}
    (hk : jumpTimeNN μ k < ∞) :
    ∃ u : Z, jumpMark μ k = some u ∧
      μ.restrict ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ) = Measure.dirac
        ((jumpTimeNN μ k).toNNReal, u) := by
  have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
  let t : ℝ≥0 := (jumpTimeNN μ k).toNNReal
  have ht_eq : (t : ℝ≥0∞) = jumpTimeNN μ k := ENNReal.coe_toNNReal hk.ne
  have ht_pos : 0 < t := by
    have h0 : (0 : ℝ≥0∞) < t := ht_eq ▸ hμ.jumpTimeNN_pos k
    exact_mod_cast h0
  obtain ⟨hIio_eq, hsing_eq, hIic_eq⟩ := hμ.map_fst_Iio_jumpTimeNN hk
  obtain ⟨u, hu⟩ := exists_unique_dirac_of_singleton_fst_eq_one hμ hsing_eq
  have : Nonempty Z := ⟨u⟩
  refine ⟨u, ?_, hu⟩
  obtain ⟨s_seq, hs_mono, hs_lt, hs_union⟩ := Iio_eq_iUnion_Iic_sub ht_pos
  have hex_below : ∃ s₀ < t, (μ.map Prod.fst) (Iic s₀) = k := by
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨t / 2, half_lt_self ht_pos, le_antisymm ?_ (by simp)⟩
      exact (measure_mono (Iic_subset_Iio.mpr (half_lt_self ht_pos))).trans_eq hIio_eq
    · by_contra! hne
      have hle_all (n : ℕ) : (μ.map Prod.fst) (Iic (s_seq n)) ≤ ((k - 1 : ℕ) : ℝ≥0∞) := by
        have hle_io : (μ.map Prod.fst) (Iic (s_seq n)) ≤ k :=
          (measure_mono (Iic_subset_Iio.mpr (hs_lt n))).trans_eq hIio_eq
        have hlt_k : (μ.map Prod.fst) (Iic (s_seq n)) < k :=
          lt_of_le_of_ne hle_io (hne (s_seq n) (hs_lt n))
        obtain ⟨m, hm⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Iic
          (measure_Iic_lt_top (μ := μ.map Prod.fst))
        rw [hm] at hlt_k ⊢
        have hm_lt : m < k := by exact_mod_cast hlt_k
        exact_mod_cast Nat.le_sub_one_of_lt hm_lt
      have hsup : (μ.map Prod.fst) (Iio t) ≤ ((k - 1 : ℕ) : ℝ≥0∞) := by
        rw [← hs_union, Monotone.measure_iUnion fun m n hmn ↦ Iic_subset_Iic.mpr (hs_mono hmn)]
        exact iSup_le hle_all
      rw [hIio_eq] at hsup
      have hk_lt : ((k - 1 : ℕ) : ℝ≥0∞) < k := by
        exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
      exact hk_lt.not_ge hsup
  obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := hex_below
  have hIoo_zero : (μ.map Prod.fst) (Ioo s₀ t) = 0 := by
    have hdisj : Disjoint (Iic s₀) (Ioo s₀ t) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ hx2.1.not_ge hx1
    have hunion : Iic s₀ ∪ Ioo s₀ t = Iio t := by
      ext x; simp only [mem_union, mem_Iic, mem_Ioo, mem_Iio]; constructor
      · rintro (h | h); exacts [h.trans_lt hs₀_lt, h.2]
      · intro hx; exact (le_or_gt x s₀).imp id fun hx' ↦ ⟨hx', hx⟩
    have hadd : (μ.map Prod.fst) (Iic s₀) + (μ.map Prod.fst) (Ioo s₀ t) =
        (μ.map Prod.fst) (Iio t) := by
      rw [← measure_union hdisj measurableSet_Ioo, hunion]
    rw [hs₀_eq, hIio_eq] at hadd
    exact (ENNReal.add_right_inj (by simp : (k : ℝ≥0∞) ≠ ∞)).mp
      (hadd.trans (add_zero _).symm)
  have hex_above : ∃ s₁ > t, (μ.map Prod.fst) (Iic s₁) = k + 1 := by
    let u_seq : ℕ → ℝ≥0 := fun n ↦ t + ((n : ℝ≥0) + 1)⁻¹
    have hu_anti : Antitone (fun n ↦ Iic (u_seq n)) := fun m n hmn ↦ by
      refine Iic_subset_Iic.mpr (add_le_add_right ?_ t)
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hu_inter : (⋂ n : ℕ, Iic (u_seq n)) = Iic t := by
      ext x
      simp only [mem_iInter, mem_Iic]
      refine ⟨fun h ↦ ?_, fun h n ↦ h.trans le_self_add⟩
      have htend_u : Tendsto (fun n : ℕ ↦ (u_seq n : ℝ)) atTop (𝓝 (t : ℝ)) := by
        simpa [u_seq] using tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      exact NNReal.coe_le_coe.mp (ge_of_tendsto htend_u
        (Eventually.of_forall fun n ↦ NNReal.coe_le_coe.mpr (h n)))
    have htend : Tendsto (fun n ↦ (μ.map Prod.fst) (Iic (u_seq n))) atTop
        (𝓝 ((μ.map Prod.fst) (Iic t))) := by
      rw [← hu_inter]
      exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet) hu_anti
        ⟨0, (measure_Iic_lt_top (μ := μ.map Prod.fst)).ne⟩
    rw [hIic_eq] at htend
    have hlt2 : (k + 1 : ℝ≥0∞) < k + 2 := by
      rw [show (k + 1 : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
        show (k + 2 : ℝ≥0∞) = ((k + 2 : ℕ) : ℝ≥0∞) by push_cast; rfl]
      exact_mod_cast (by omega : k + 1 < k + 2)
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hlt2))
    have hn₁_lt := hn₁ n₁ le_rfl
    have hge : (k + 1 : ℝ≥0∞) ≤ (μ.map Prod.fst) (Iic (u_seq n₁)) :=
      hIic_eq ▸ measure_mono (Iic_subset_Iic.mpr le_self_add)
    obtain ⟨m, hm⟩ := hμ.2.2.1.exists_eq_natCast measurableSet_Iic
      (measure_Iic_lt_top (μ := μ.map Prod.fst))
    rw [hm] at hge hn₁_lt
    have hm_ge : k + 1 ≤ m := by exact_mod_cast hge
    have hm_lt : m < k + 2 := by
      rw [show (k + 2 : ℝ≥0∞) = ((k + 2 : ℕ) : ℝ≥0∞) by push_cast; rfl] at hn₁_lt
      exact_mod_cast hn₁_lt
    refine ⟨u_seq n₁, lt_add_of_pos_right t (by positivity), ?_⟩
    rw [hm]
    exact_mod_cast (by omega : m = k + 1)
  obtain ⟨s₁, hs₁_gt, hs₁_eq⟩ := hex_above
  have hIoc_zero : (μ.map Prod.fst) (Ioc t s₁) = 0 := by
    have hdisj : Disjoint (Iic t) (Ioc t s₁) := Iic_disjoint_Ioc le_rfl
    have hunion : Iic t ∪ Ioc t s₁ = Iic s₁ := Iic_union_Ioc_eq_Iic hs₁_gt.le
    have hadd : (μ.map Prod.fst) (Iic t) + (μ.map Prod.fst) (Ioc t s₁) =
        (μ.map Prod.fst) (Iic s₁) := by
      rw [← measure_union hdisj measurableSet_Ioc, hunion]
    rw [hIic_eq, hs₁_eq] at hadd
    exact (ENNReal.add_right_inj (by simp : (k + 1 : ℝ≥0∞) ≠ ∞)).mp
      (hadd.trans (add_zero _).symm)
  have hIoo_right_zero : (μ.map Prod.fst) (Ioo t s₁) = 0 :=
    le_antisymm ((measure_mono Ioo_subset_Ioc_self).trans_eq hIoc_zero) bot_le
  have hIoo_one : (μ.map Prod.fst) (Ioo s₀ s₁) = 1 := by
    have hunion : Ioo s₀ t ∪ ({t} ∪ Ioo t s₁) = Ioo s₀ s₁ := by
      ext x; simp only [mem_union, mem_Ioo, mem_singleton_iff]; constructor
      · rintro (h | rfl | h)
        · exact ⟨h.1, h.2.trans hs₁_gt⟩
        · exact ⟨hs₀_lt, hs₁_gt⟩
        · exact ⟨hs₀_lt.trans h.1, h.2⟩
      · rintro ⟨hx0, hx1⟩
        rcases lt_trichotomy x t with hlt | rfl | hgt
        · exact Or.inl ⟨hx0, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, hx1⟩)
    rw [← hunion, measure_union (Set.disjoint_left.mpr fun x hx h1 ↦ by
      rcases h1 with rfl | h1
      · exact hx.2.ne rfl
      · exact hx.2.asymm h1.1) (by measurability),
      measure_union (Set.disjoint_left.mpr fun x hx h1 ↦ by
        simp only [mem_singleton_iff] at hx; subst hx; exact lt_irrefl _ h1.1) measurableSet_Ioo,
      hIoo_zero, hsing_eq, hIoo_right_zero, zero_add, add_zero]
  let eZ := embeddingReal Z
  have heZ := measurableEmbedding_embeddingReal Z
  have hev : ∀ᶠ m in atTop,
      dyadicMarkVal μ k m = Real.arctan (eZ u) + Real.pi / 2 := by
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge t
    have htend_pow : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0)⁻¹ ^ m : ℝ≥0)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    let gap : ℝ≥0 := min (t - s₀) (s₁ - t)
    have hgap_pos : 0 < gap := lt_min (tsub_pos_of_lt hs₀_lt) (tsub_pos_of_lt hs₁_gt)
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (htend_pow.eventually (Iio_mem_nhds hgap_pos))
    refine eventually_atTop.mpr ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm
    have hm2 : M₂ ≤ m := (le_max_right _ _).trans hm
    let h : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ m
    have hh_pos : 0 < h := by positivity
    have hh_lt : h < gap := hM₂ m hm2
    have ht_le_m : t ≤ ((m + 1 : ℕ) : ℝ≥0) :=
      hM₁.trans (Nat.cast_le.mpr (hm1.trans (Nat.le_succ m)))
    have hsplit_t : ∃ j₀ ∈ Finset.range ((m + 1) * 2 ^ m),
        (j₀ : ℝ≥0) * h < t ∧ t ≤ ((j₀ + 1 : ℕ) : ℝ≥0) * h := by
      let q : ℕ := Nat.ceil (t / h)
      have hq_pos : 0 < q := Nat.ceil_pos.mpr (div_pos ht_pos hh_pos)
      let j₀ : ℕ := q - 1
      have hj₀_succ : j₀ + 1 = q := Nat.sub_add_cancel hq_pos
      have hj₀_lt : j₀ < (m + 1) * 2 ^ m := by
        have hth : t / h ≤ ((m + 1) * 2 ^ m : ℕ) := by
          rw [div_le_iff₀ hh_pos]
          calc
            t ≤ ((m + 1 : ℕ) : ℝ≥0) := ht_le_m
            _ = (((m + 1) * 2 ^ m : ℕ) : ℝ≥0) * h := by
              simp only [h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
              field_simp
        have hq_le : q ≤ (m + 1) * 2 ^ m := Nat.ceil_le.mpr hth
        omega
      refine ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_, ?_⟩
      · have hlt : (j₀ : ℝ≥0) < t / h := by
          by_contra! hle
          have := Nat.ceil_le.mpr hle
          omega
        exact (lt_div_iff₀ hh_pos).mp hlt
      · rw [hj₀_succ]
        exact (div_le_iff₀ hh_pos).mp (Nat.le_ceil _)
    obtain ⟨j₀, hj₀_mem, ha₀, hb₀⟩ := hsplit_t
    dsimp only [dyadicMarkVal]
    rw [Finset.sum_eq_single j₀]
    · let a : ℝ≥0 := (j₀ : ℝ≥0) * h
      let b : ℝ≥0 := ((j₀ + 1 : ℕ) : ℝ≥0) * h
      have hcond : (a : ℝ≥0∞) < jumpTimeNN μ k ∧ jumpTimeNN μ k ≤ (b : ℝ≥0∞) := by
        rw [← ht_eq]
        exact ⟨by exact_mod_cast ha₀, by exact_mod_cast hb₀⟩
      have hab_sub : Ioc a b ⊆ Ioo s₀ s₁ := by
        intro x hx
        have hle_a : s₀ < a := by
          have ha_ge : t - h ≤ a := tsub_le_iff_right.mpr (by
            calc
              t ≤ b := hb₀
              _ = a + h := by dsimp only [a, b]; push_cast; ring)
          have hgap1 : h < t - s₀ := hh_lt.trans_le (min_le_left _ _)
          have hs₀_sub : s₀ < t - h := lt_tsub_iff_left.mpr (by
            rw [← NNReal.coe_lt_coe, NNReal.coe_add]
            rw [← NNReal.coe_lt_coe, NNReal.coe_sub hs₀_lt.le] at hgap1
            linarith)
          exact hs₀_sub.trans_le ha_ge
        have hlt_b : b < s₁ := by
          have hb_le : b ≤ t + h := by
            calc
              b = a + h := by dsimp only [a, b]; push_cast; ring
              _ ≤ t + h := add_le_add ha₀.le le_rfl
          have hgap2 : h < s₁ - t := hh_lt.trans_le (min_le_right _ _)
          have h1 : t + h < s₁ := by
            rw [← NNReal.coe_lt_coe, NNReal.coe_add]
            rw [← NNReal.coe_lt_coe, NNReal.coe_sub hs₁_gt.le] at hgap2
            linarith
          exact hb_le.trans_lt h1
        exact ⟨hle_a.trans hx.1, hx.2.trans_lt hlt_b⟩
      have hdir_eq : μ.restrict (Ioc a b ×ˢ Set.univ) = Measure.dirac (t, u) := by
        have hle : Measure.dirac (t, u) ≤ μ.restrict (Ioc a b ×ˢ Set.univ) := by
          rw [← hu]
          exact Measure.restrict_mono
            (Set.prod_mono (singleton_subset_iff.mpr (mem_Ioc.mpr ⟨ha₀, hb₀⟩)) Subset.rfl) le_rfl
        have huniv : (μ.restrict (Ioc a b ×ˢ Set.univ)) Set.univ = 1 := by
          rw [Measure.restrict_apply_univ,
            show (Ioc a b ×ˢ Set.univ : Set (ℝ≥0 × Z)) = Prod.fst ⁻¹' Ioc a b by ext p; simp,
            ← Measure.map_apply measurable_fst measurableSet_Ioc]
          refine le_antisymm ?_ ?_
          · exact (measure_mono hab_sub).trans_eq hIoo_one
          · exact hsing_eq ▸ measure_mono (singleton_subset_iff.mpr (mem_Ioc.mpr ⟨ha₀, hb₀⟩))
        exact (Measure.eq_of_le_of_measure_univ_eq hle (by simp [huniv])).symm
      have hfin_ab : μ (Ioc a b ×ˢ Set.univ) < ⊤ := by
        have h_eq := congrArg (fun ν : Measure (ℝ≥0 × Z) ↦ ν Set.univ) hdir_eq
        simp only [Measure.restrict_apply_univ, Measure.dirac_apply' _ MeasurableSet.univ,
          mem_univ, indicator_of_mem, Pi.one_apply] at h_eq
        simp [h_eq]
      have hcond' : (((j₀ : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ m) : ℝ≥0) : ℝ≥0∞) < jumpTimeNN μ k ∧
          jumpTimeNN μ k ≤ ((((j₀ + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ m) : ℝ≥0) : ℝ≥0∞) := hcond
      have hfin_ab' : μ (Ioc ((j₀ : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ m))
          (((j₀ + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ m)) ×ˢ Set.univ) < ⊤ := hfin_ab
      simp only [hcond', hfin_ab', ↓reduceIte]
      have hset_int : ∫⁻ p in Ioc a b ×ˢ Set.univ,
          ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2) ∂μ =
          ENNReal.ofReal (Real.arctan (eZ u) + Real.pi / 2) := by
        rw [hdir_eq, lintegral_dirac' _ (by fun_prop)]
      change min Real.pi (∫⁻ p in Ioc a b ×ˢ Set.univ,
          ENNReal.ofReal (Real.arctan (eZ p.2) + Real.pi / 2) ∂μ).toReal = _
      rw [hset_int, ENNReal.toReal_ofReal (by
        linarith [Real.neg_pi_div_two_lt_arctan (eZ u)]),
        min_eq_right (by linarith [Real.arctan_lt_pi_div_two (eZ u)])]
    · intro j hj hne
      have hnot : ¬ ((((j : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ m) : ℝ≥0) : ℝ≥0∞) < jumpTimeNN μ k ∧
          jumpTimeNN μ k ≤ ((((j + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹ ^ m) : ℝ≥0) : ℝ≥0∞)) := by
        intro hcond
        rw [← ht_eq] at hcond
        have h1' : (j : ℝ≥0) * h < t := by exact_mod_cast hcond.1
        have h2' : t ≤ ((j + 1 : ℕ) : ℝ≥0) * h := by exact_mod_cast hcond.2
        rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
        · have hj_le : ((j + 1 : ℕ) : ℝ≥0) ≤ j₀ := by exact_mod_cast hj_lt
          have hle_r := mul_le_mul_of_nonneg_right hj_le hh_pos.le
          exact absurd ((h2'.trans hle_r).trans_lt ha₀) (lt_irrefl t)
        · exact hne rfl
        · have hj₀_le : ((j₀ + 1 : ℕ) : ℝ≥0) ≤ j := by exact_mod_cast hj_gt
          have hle_r := mul_le_mul_of_nonneg_right hj₀_le hh_pos.le
          exact absurd ((hb₀.trans hle_r).trans_lt h1') (lt_irrefl t)
      simp only [hnot, ↓reduceIte]
    · intro hnot; exact False.elim (hnot hj₀_mem)
  have hlim : liminf (fun m ↦ dyadicMarkVal μ k m) atTop = Real.arctan (eZ u) + Real.pi / 2 :=
    Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hZ_ne : Nonempty Z := ⟨u⟩
  unfold jumpMark
  simp only [hZ_ne, ↓reduceDIte, hk, ↓reduceIte, hlim, add_sub_cancel_right, Real.tan_arctan]
  exact congrArg some (heZ.leftInverse_invFun u)

/-- Causality of `jumpCount` under temporal restriction to `(0, T]`. -/
theorem IsSimpleJumpMeasure.jumpCount_restrict_Ioc {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) (T : ℝ≥0) :
    jumpCount (μ.restrict (Ioc 0 T ×ˢ Set.univ)) T = jumpCount μ T := by
  rw [jumpCount_def, jumpCount_def, map_fst_restrict_prod_univ μ measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Iic,
    show Iic T ∩ Ioc 0 T = Ioc 0 T by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]; exact fun h ↦ h.2]
  have hIic_eq : (μ.map Prod.fst) (Ioc 0 T) = (μ.map Prod.fst) (Iic T) := by
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Ioc 0 T) := by
      rw [Set.disjoint_singleton_left]; simp
    have hunion : ({0} : Set ℝ≥0) ∪ Ioc 0 T = Iic T := by
      ext t; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro (rfl | h); exacts [zero_le, h.2]
      · intro h; exact (eq_or_lt_of_le (zero_le : 0 ≤ t)).imp Eq.symm fun ht ↦ ⟨ht, h⟩
    have h0 : (μ.map Prod.fst) {0} = 0 := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
      simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
        ext p; simp] using hμ.1
    rw [← hunion, measure_union hdisj measurableSet_Ioc, h0, zero_add]
  rw [hIic_eq]

/-- Causality of `jumpTimeNN` for all jumps at or before `T`. -/
theorem IsSimpleJumpMeasure.jumpTimeNN_restrict_Ioc {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) {T : ℝ≥0} {k : ℕ} (hk : jumpTimeNN μ k ≤ T) :
    jumpTimeNN (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k = jumpTimeNN μ k := by
  have hres := hμ.restrict_fst (S := Ioc 0 T) measurableSet_Ioc
  have hfin : jumpTimeNN μ k ≤ T := hk
  have hle_meas : μ.restrict (Ioc 0 T ×ˢ Set.univ) ≤ μ := Measure.restrict_le_self
  have hge : jumpTimeNN μ k ≤ jumpTimeNN (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k :=
    Measure.occurrenceTime_antitone (Measure.map_mono hle_meas measurable_fst) k
  refine le_antisymm ?_ hge
  let s : ℝ≥0 := (jumpTimeNN μ k).toNNReal
  have hs_eq : (s : ℝ≥0∞) = jumpTimeNN μ k := ENNReal.coe_toNNReal (hfin.trans_lt (by simp)).ne
  have hs_le_T : s ≤ T := by exact_mod_cast (hs_eq ▸ hfin : (s : ℝ≥0∞) ≤ T)
  have hIic_eq : (k + 1 : ℝ≥0∞) ≤
      ((μ.restrict (Ioc 0 T ×ˢ Set.univ)).map Prod.fst) (Iic s) := by
    rw [map_fst_restrict_prod_univ μ measurableSet_Ioc, Measure.restrict_apply measurableSet_Iic,
      show Iic s ∩ Ioc 0 T = Ioc 0 s by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs_le_T⟩⟩]
    have h0 : (μ.map Prod.fst) {0} = 0 := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
      simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
        ext p; simp] using hμ.1
    have hunion : ({0} : Set ℝ≥0) ∪ Ioc 0 s = Iic s := by
      ext x; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro (rfl | h); exacts [zero_le, h.2]
      · intro h; exact (eq_or_lt_of_le (zero_le : 0 ≤ x)).imp Eq.symm fun hx ↦ ⟨hx, h⟩
    have hIoc_eq : (μ.map Prod.fst) (Ioc 0 s) = (μ.map Prod.fst) (Iic s) := by
      have := measure_union (μ := μ.map Prod.fst) (s₁ := {0}) (s₂ := Ioc 0 s)
        (by rw [Set.disjoint_singleton_left]; simp) measurableSet_Ioc
      rw [hunion, h0, zero_add] at this
      exact this.symm
    rw [hIoc_eq]
    exact (hμ.map_fst_Iio_jumpTimeNN (hfin.trans_lt (by simp))).2.2.ge
  have hocc : jumpTimeNN (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k ≤ s := by
    have : IsLocallyFiniteMeasure ((μ.restrict (Ioc 0 T ×ˢ Set.univ)).map Prod.fst) := hres.2.1
    rw [jumpTimeNN_def, Measure.occurrenceTime_le_iff]
    exact hIic_eq
  exact hs_eq ▸ hocc

/-- Causality of `jumpMark` for all jumps at or before `T`. -/
theorem IsSimpleJumpMeasure.jumpMark_restrict_Ioc [StandardBorelSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {T : ℝ≥0} {k : ℕ}
    (hk : jumpTimeNN μ k ≤ T) :
    jumpMark (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k = jumpMark μ k := by
  have hres := hμ.restrict_fst (S := Ioc 0 T) measurableSet_Ioc
  have hk_lt : jumpTimeNN μ k < ∞ := hk.trans_lt (by simp)
  have ht_eq := hμ.jumpTimeNN_restrict_Ioc hk
  have hk_lt' : jumpTimeNN (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k < ∞ := ht_eq ▸ hk_lt
  obtain ⟨u, hu, hdir⟩ := hμ.jumpMark_eq_some hk_lt
  obtain ⟨u', hu', hdir'⟩ := hres.jumpMark_eq_some hk_lt'
  let t : ℝ≥0 := (jumpTimeNN μ k).toNNReal
  have ht_pos : 0 < t := by
    have : (0 : ℝ≥0∞) < t := (ENNReal.coe_toNNReal hk_lt.ne) ▸ hμ.jumpTimeNN_pos k
    exact_mod_cast this
  have ht_le : t ≤ T := by exact_mod_cast ((ENNReal.coe_toNNReal hk_lt.ne) ▸ hk : (t : ℝ≥0∞) ≤ T)
  have ht_eq_nn : (jumpTimeNN (μ.restrict (Ioc 0 T ×ˢ Set.univ)) k).toNNReal = t := by
    simp [t, ht_eq]
  rw [ht_eq_nn, Measure.restrict_restrict ((measurableSet_singleton t).prod MeasurableSet.univ),
    Set.prod_inter_prod, Set.univ_inter,
    show ({t} ∩ Ioc 0 T : Set ℝ≥0) = {t} by simp [ht_pos, ht_le],
    hdir] at hdir'
  have heq_dir : Measure.dirac (t, u) = Measure.dirac (t, u') := hdir'
  have hu_eq : u = u' := by
    have hmem := congrArg (fun ν : Measure (ℝ≥0 × Z) ↦ ν {(t, u)}) heq_dir
    rw [Measure.dirac_apply_of_mem (mem_singleton _)] at hmem
    by_contra hne
    have hnot : ((t, u') : ℝ≥0 × Z) ∉ ({(t, u)} : Set (ℝ≥0 × Z)) := by
      simp [Prod.ext_iff, Ne.symm hne]
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hnot] at hmem
  rw [hu, hu', hu_eq]

/-- Finite Dirac-sum decomposition of a simple jump measure on `Ioc 0 T ×ˢ Set.univ`. -/
theorem IsSimpleJumpMeasure.restrict_Ioc_eq_sum_dirac [StandardBorelSpace Z]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (T : ℝ≥0) :
    μ.restrict (Ioc 0 T ×ˢ Set.univ) =
      ∑ k ∈ Finset.range (jumpCount μ T),
        (jumpMark μ k).elim 0 (fun u ↦ Measure.dirac ((jumpTimeNN μ k).toNNReal, u)) := by
  let N := jumpCount μ T
  have hterm (k : ℕ) (hk : k ∈ Finset.range N) :
      (jumpMark μ k).elim 0 (fun u ↦ Measure.dirac ((jumpTimeNN μ k).toNNReal, u)) =
        μ.restrict ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ) := by
    have hk_le : jumpTimeNN μ k ≤ T := (hμ.jumpTimeNN_le_iff k T).mpr (Finset.mem_range.mp hk)
    obtain ⟨u, hu, hdir⟩ := hμ.jumpMark_eq_some (hk_le.trans_lt (by simp))
    simp [hu, hdir]
  have hsum_eq :
      (∑ k ∈ Finset.range N,
        (jumpMark μ k).elim 0 (fun u ↦ Measure.dirac ((jumpTimeNN μ k).toNNReal, u))) =
      ∑ k ∈ Finset.range N, μ.restrict ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ) :=
    Finset.sum_congr rfl hterm
  rw [hsum_eq]
  have hinj : ∀ j k, j < k → k < N →
      (jumpTimeNN μ j).toNNReal < (jumpTimeNN μ k).toNNReal := by
    intro j k hjk hkN
    have hk_fin : jumpTimeNN μ k < ∞ :=
      ((hμ.jumpTimeNN_le_iff k T).mpr hkN).trans_lt (by simp)
    have hlt_nn : jumpTimeNN μ j < jumpTimeNN μ k := by
      induction k with
      | zero => omega
      | succ k ih =>
        have hstep := hμ.jumpTimeNN_strictMono hk_fin
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj | rfl
        · have hk'_fin : jumpTimeNN μ k < ∞ :=
            ((hμ.jumpTimeNN_le_iff k T).mpr (Nat.lt_of_succ_lt hkN)).trans_lt (by simp)
          exact (ih hj (Nat.lt_of_succ_lt hkN) hk'_fin).trans hstep
        · exact hstep
    exact (ENNReal.toNNReal_lt_toNNReal (hlt_nn.trans hk_fin).ne hk_fin.ne).mpr hlt_nn
  have hdisj : PairwiseDisjoint (Finset.range N : Set ℕ)
      (fun k ↦ ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ : Set (ℝ≥0 × Z))) := by
    intro j hj k hk hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨t, u⟩ ⟨h1, -⟩ ⟨h2, -⟩
    simp only [mem_singleton_iff] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hinj j k hlt (Finset.mem_range.mp hk)).ne (h1.symm.trans h2)
    · exact (hinj k j hgt (Finset.mem_range.mp hj)).ne (h2.symm.trans h1)
  have hsub (k : ℕ) (hk : k ∈ Finset.range N) :
      ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ : Set (ℝ≥0 × Z)) ⊆ Ioc 0 T ×ˢ Set.univ := by
    refine Set.prod_mono (singleton_subset_iff.mpr ⟨?_, ?_⟩) Subset.rfl
    · have hk_fin : jumpTimeNN μ k < ∞ :=
        ((hμ.jumpTimeNN_le_iff k T).mpr (Finset.mem_range.mp hk)).trans_lt (by simp)
      have : (0 : ℝ≥0∞) < ((jumpTimeNN μ k).toNNReal : ℝ≥0∞) := by
        rw [ENNReal.coe_toNNReal hk_fin.ne]; exact hμ.jumpTimeNN_pos k
      exact_mod_cast this
    · have hk_le : jumpTimeNN μ k ≤ T :=
        (hμ.jumpTimeNN_le_iff k T).mpr (Finset.mem_range.mp hk)
      have hk_fin : jumpTimeNN μ k < ∞ := hk_le.trans_lt (by simp)
      exact_mod_cast ((ENNReal.coe_toNNReal hk_fin.ne).symm ▸ hk_le :
        ((jumpTimeNN μ k).toNNReal : ℝ≥0∞) ≤ T)
  have hsum_restrict :
      (∑ k ∈ Finset.range N, μ.restrict ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ)) =
        μ.restrict (⋃ k ∈ Finset.range N, ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ)) := by
    rw [Measure.restrict_biUnion_finset hdisj
      (fun _ ↦ (measurableSet_singleton _).prod MeasurableSet.univ), ← Measure.sum_coe_finset]
  rw [hsum_restrict]
  have hle_res :
      μ.restrict (⋃ k ∈ Finset.range N, ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ)) ≤
        μ.restrict (Ioc 0 T ×ˢ Set.univ) :=
    Measure.restrict_mono (Set.iUnion₂_subset hsub) le_rfl
  have huniv_lhs :
      (μ.restrict (⋃ k ∈ Finset.range N, ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ)))
        Set.univ = N := by
    rw [← hsum_restrict]
    simp only [sum_apply]
    have heach (k : ℕ) (hk : k ∈ Finset.range N) :
        (μ.restrict ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ)) Set.univ = 1 := by
      have hk_fin : jumpTimeNN μ k < ∞ :=
        ((hμ.jumpTimeNN_le_iff k T).mpr (Finset.mem_range.mp hk)).trans_lt (by simp)
      rw [Measure.restrict_apply_univ,
        show ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ : Set (ℝ≥0 × Z)) =
          Prod.fst ⁻¹' {(jumpTimeNN μ k).toNNReal} by ext p; simp,
        ← Measure.map_apply measurable_fst (measurableSet_singleton _)]
      exact (hμ.map_fst_Iio_jumpTimeNN hk_fin).2.1
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have huniv_rhs : (μ.restrict (Ioc 0 T ×ˢ Set.univ)) Set.univ = N := by
    rw [Measure.restrict_apply_univ,
      show (Ioc 0 T ×ˢ Set.univ : Set (ℝ≥0 × Z)) = Prod.fst ⁻¹' Ioc 0 T by ext p; simp,
      ← Measure.map_apply measurable_fst measurableSet_Ioc]
    have h0 : (μ.map Prod.fst) {0} = 0 := by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
      simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
        ext p; simp] using hμ.1
    have hunion : ({0} : Set ℝ≥0) ∪ Ioc 0 T = Iic T := by
      ext t; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro (rfl | h); exacts [zero_le, h.2]
      · intro h; exact (eq_or_lt_of_le (zero_le : 0 ≤ t)).imp Eq.symm fun ht ↦ ⟨ht, h⟩
    have hIoc_eq : (μ.map Prod.fst) (Ioc 0 T) = (μ.map Prod.fst) (Iic T) := by
      have := measure_union (μ := μ.map Prod.fst) (s₁ := {0}) (s₂ := Ioc 0 T)
        (by rw [Set.disjoint_singleton_left]; simp) measurableSet_Ioc
      rw [hunion, h0, zero_add] at this
      exact this.symm
    rw [hIoc_eq, hμ.jumpCount_eq_self T]
  have : IsFiniteMeasure
      (μ.restrict (⋃ k ∈ Finset.range N, ({(jumpTimeNN μ k).toNNReal} ×ˢ Set.univ))) :=
    ⟨huniv_lhs ▸ ENNReal.natCast_lt_top N⟩
  exact (Measure.eq_of_le_of_measure_univ_eq hle_res (huniv_lhs.trans huniv_rhs.symm)).symm

/-- Integrability and finite-sum evaluation on `Ioc 0 T ×ˢ Set.univ` for any function against a
simple jump measure. -/
theorem IsSimpleJumpMeasure.integral_Ioc_eq_finset_sum [StandardBorelSpace Z]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) (T : ℝ≥0) (f : ℝ≥0 × Z → E) :
    IntegrableOn f (Ioc 0 T ×ˢ Set.univ) μ ∧
      ∫ p in Ioc 0 T ×ˢ Set.univ, f p ∂μ =
        ∑ k ∈ Finset.range (jumpCount μ T),
          Option.elim (jumpMark μ k) (0 : E)
            (fun u ↦ f ((jumpTimeNN μ k).toNNReal, u)) := by
  have hdec := hμ.restrict_Ioc_eq_sum_dirac T
  have hint_term (k : ℕ) :
      Integrable f
        ((jumpMark μ k).elim 0 (fun u ↦ Measure.dirac ((jumpTimeNN μ k).toNNReal, u))) := by
    cases jumpMark μ k with
    | none => simp
    | some u =>
      simp only [Option.elim_some]
      exact integrable_dirac eNorm_lt_top
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, hdec]
    exact integrable_finsetSum_measure.mpr fun k _ ↦ hint_term k
  · rw [hdec, integral_finsetSum_measure fun k _ ↦ hint_term k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases jumpMark μ k with
    | none => simp
    | some u =>
      simp only [Option.elim_some, integral_dirac]

end JumpExtraction

end Papers.arxiv_2112_14876
