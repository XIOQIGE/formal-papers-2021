module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.EndOfStudyTheorems
public import Papers.arxiv_2106_12677.OptimalARTExamples

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Independence.Conditional

/-!
# Non-Rank-Preserving Longitudinal Coarse SNMM Witness (`K = 1`)

Construction under standard Lean axioms of an explicit, finite-probability (`128`-point uniform)
longitudinal causal system `sysW` with `K = 1` (visits `0, 1, 2`, two treatment times `m = 0, 1`)
and its end-of-study restriction `sysW.toEndOfStudy`, verifying joint non-vacuity of all standing
and optimal-estimation hypotheses of Judith J. Lok (`arXiv:2106.12677`):

1. Treatment `A_0` causally shifts the time-varying covariate `L_1`, which confounds `A_1`
   (`p_0 ∈ {1/4, 3/4}`, `p_1 ∈ {1/4, 3/4}`).
2. Rank preservation fails strictly everywhere (`Y_2^{(m)} - Y_2^{(∅)} ≠ γ_m^2` for all `ω`),
   yet `IsConsistent`, `IsNoUnmeasuredConfounding`, `IsCorrectSNMMModel`,
   `IsCorrectPropensityModel`, and `IsHomoscedastic` all hold simultaneously.
3. Exact conditional covariance matrices `Γ^0 = [[1, 1], [1, 2]]` and `Γ^1 = [[1]]` are
   uniformly positive definite, and `sysW.toEndOfStudy` inherits all end-of-study hypotheses.
   Feature-vector API includes `ϕW_def`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. Finite Uniform Fiber Conditional Expectations -/

section FiniteUniformTools

/-- Uniform probability measure `(Fintype.card Ω)⁻¹ • Measure.count` on a finite space. -/
def uniformFinMeasure (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  ((Fintype.card Ω : ℝ≥0∞))⁻¹ • Measure.count

lemma isProbabilityMeasure_uniformFinMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] : IsProbabilityMeasure (uniformFinMeasure Ω) := by
  constructor
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  have h0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htop : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simpa using ENNReal.inv_mul_cancel h0 htop

lemma integral_uniformFinMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (f : Ω → ℝ) :
    ∫ ω, f ω ∂(uniformFinMeasure Ω) = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  rw [uniformFinMeasure, integral_smul_measure, integral_count, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma setIntegral_uniformFinMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (E : Set Ω) [DecidablePred (· ∈ E)] (f : Ω → ℝ) :
    ∫ ω in E, f ω ∂(uniformFinMeasure Ω) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, if ω ∈ E then f ω else 0 := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := E)), integral_uniformFinMeasure]
  congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ω ∈ E <;> simp [h]

lemma ae_iff_forall_uniformFinMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Set Ω} {f g : Ω → ℝ} :
    f =ᵐ[(uniformFinMeasure Ω).restrict E] g ↔ ∀ ω ∈ E, f ω = g ω := by
  constructor
  · intro hae ω hω
    by_contra hne
    have h0 : (uniformFinMeasure Ω).restrict E {ω} = 0 :=
      measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_singleton_iff] at hx; subst hx; exact hne) hae
    rw [Measure.restrict_apply (MeasurableSet.singleton ω), Set.singleton_inter_of_mem hω,
      uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one] at h0
    exact (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) h0
  · intro h
    exact ae_restrict_of_forall_mem (MeasurableSet.of_discrete (s := E)) h

/-- Explicit fiber average on `E` conditioned on `φ : Ω → α`. -/
def fiberAvgOn {Ω α : Type*} [Fintype Ω] (E : Set Ω) (φ : Ω → α) (f : Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then f ω' else 0) /
    (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then (1 : ℝ) else 0)

lemma fiberAvgOn_eq_sum_filter {Ω α : Type*} [Fintype Ω] (E : Set Ω) (φ : Ω → α)
    (f : Ω → ℝ) (ω : Ω) [DecidablePred (· ∈ E)] [DecidablePred (fun ω' ↦ φ ω' = φ ω)] :
    fiberAvgOn E φ f ω =
      (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then f ω' else 0) /
        (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then (1 : ℝ) else 0) := by
  classical
  simp only [fiberAvgOn]
  congr 1 <;> refine Finset.sum_congr rfl fun ω' _ ↦ by
    by_cases h : ω' ∈ E ∧ φ ω' = φ ω <;> simp [h]

private lemma fiberAvgOn_add {Ω α : Type*} [Fintype Ω] (E : Set Ω) (φ : Ω → α)
    (f₁ f₂ : Ω → ℝ) (ω : Ω) :
    fiberAvgOn E φ (fun ω' ↦ f₁ ω' + f₂ ω') ω =
      fiberAvgOn E φ f₁ ω + fiberAvgOn E φ f₂ ω := by
  simp only [fiberAvgOn, ← add_div]; congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω' _ ↦ by split_ifs <;> ring

private lemma fiberAvgOn_sub {Ω α : Type*} [Fintype Ω] (E : Set Ω) (φ : Ω → α)
    (f₁ f₂ : Ω → ℝ) (ω : Ω) :
    fiberAvgOn E φ (fun ω' ↦ f₁ ω' - f₂ ω') ω =
      fiberAvgOn E φ f₁ ω - fiberAvgOn E φ f₂ ω := by
  simp only [fiberAvgOn, ← sub_div]; congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω' _ ↦ by split_ifs <;> ring

private lemma fiberAvgOn_const {Ω α : Type*} [Fintype Ω] (E : Set Ω) (φ : Ω → α)
    (c : ℝ) {ω : Ω} (hω : ω ∈ E) :
    fiberAvgOn E φ (fun _ ↦ c) ω = c := by
  classical
  rw [fiberAvgOn_eq_sum_filter]
  have hnum : (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then c else 0) =
      c * ∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω' _ ↦ by split_ifs <;> ring
  have hden0 : (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then (1 : ℝ) else 0) ≠ 0 := by
    have hpos : 0 < ∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = φ ω then (1 : ℝ) else 0 :=
      Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num) ⟨ω, Finset.mem_univ _, by simp [hω]⟩
    exact hpos.ne'
  rw [hnum, mul_div_cancel_right₀ _ hden0]

lemma condExpOn_comap_eq_fiberAvgOn {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (E : Set Ω) (φ : Ω → α) (f : Ω → ℝ) :
    ((uniformFinMeasure Ω).restrict E)[f | MeasurableSpace.comap φ inferInstance]
      =ᵐ[(uniformFinMeasure Ω).restrict E] fiberAvgOn E φ f := by
  classical
  let P := uniformFinMeasure Ω
  let μ := P.restrict E
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformFinMeasure Ω
  have : IsFiniteMeasure μ := inferInstance
  let g : α → ℝ := fun a ↦
    (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then f ω' else 0) /
      (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then (1 : ℝ) else 0)
  have hg_meas : Measurable g := by
    have hfn : g = fun a ↦ ∑ b ∈ Finset.univ.image φ, if a = b then g b else 0 := by
      ext a
      by_cases ha : a ∈ Finset.univ.image φ
      · rw [Finset.sum_eq_single a (fun b _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd ha h)]
        simp
      · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [show a ≠ b from fun heq ↦ ha (heq ▸ hb)]]
        dsimp only [g]
        have hsum0 : (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then f ω' else 0) = 0 :=
          Finset.sum_eq_zero fun ω' _ ↦ by
            simp only [ite_eq_right_iff, and_imp]
            intro _ hφ; exact absurd (hφ ▸ Finset.mem_image_of_mem φ (Finset.mem_univ ω')) ha
        rw [hsum0, zero_div]
    rw [hfn]
    exact Finset.measurable_sum _ fun b _ ↦
      Measurable.ite (measurableSet_singleton b) measurable_const measurable_const
  have hcomp : fiberAvgOn E φ f = g ∘ φ := rfl
  have hmeas_g : Measurable[MeasurableSpace.comap φ inferInstance] (fiberAvgOn E φ f) := by
    rw [hcomp]; exact hg_meas.comp (Measurable.of_comap_le le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Measurable.comap_le (Measurable.of_discrete))
    (Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
    hmeas_g.aestronglyMeasurable).symm
  rintro s ⟨U, _, rfl⟩ _
  change ∫ ω in φ ⁻¹' U, fiberAvgOn E φ f ω ∂(P.restrict E) =
    ∫ ω in φ ⁻¹' U, f ω ∂(P.restrict E)
  rw [Measure.restrict_restrict (MeasurableSet.of_discrete (s := φ ⁻¹' U))]
  have hL : ∫ ω in φ ⁻¹' U ∩ E, g (φ ω) ∂P =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ a ∈ Finset.univ.image φ,
        if a ∈ U then (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then g a else 0) else 0 := by
    rw [setIntegral_uniformFinMeasure]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image φ)
      (fun ω _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ ω)) _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with haU
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      by_cases hφ : φ ω' = a <;> by_cases hE : ω' ∈ E <;> simp [hφ, hE, haU]
    · rw [Finset.sum_filter]; exact Finset.sum_eq_zero fun ω' _ ↦ by
        by_cases hφ : φ ω' = a <;> by_cases hE : ω' ∈ E <;> simp [hφ, hE, haU]
  have hR : ∫ ω in φ ⁻¹' U ∩ E, f ω ∂P =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ a ∈ Finset.univ.image φ,
        if a ∈ U then (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then f ω' else 0) else 0 := by
    rw [setIntegral_uniformFinMeasure]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image φ)
      (fun ω _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ ω)) _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with haU
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      by_cases hφ : φ ω' = a <;> by_cases hE : ω' ∈ E <;> simp [hφ, hE, haU]
    · rw [Finset.sum_filter]; exact Finset.sum_eq_zero fun ω' _ ↦ by
        by_cases hφ : φ ω' = a <;> by_cases hE : ω' ∈ E <;> simp [hφ, hE, haU]
  change ∫ ω in φ ⁻¹' U ∩ E, g (φ ω) ∂P = ∫ ω in φ ⁻¹' U ∩ E, f ω ∂P
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with haU
  · have hconst : ∑ ω' : Ω, (if ω' ∈ E ∧ φ ω' = a then g a else 0) =
        ((Finset.univ.filter (fun ω' ↦ ω' ∈ E ∧ φ ω' = a)).card : ℝ) * g a := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    by_cases hcard : (Finset.univ.filter (fun ω' ↦ ω' ∈ E ∧ φ ω' = a)).card = 0
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      have h0 : ∑ ω' : Ω, (if ω' ∈ E ∧ φ ω' = a then f ω' else 0) = 0 :=
        Finset.sum_eq_zero fun ω' hω' ↦ by simp [hcard hω']
      have hcard0 : (Finset.univ.filter (fun ω' ↦ ω' ∈ E ∧ φ ω' = a)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hcard)
      rw [h0, hcard0, Nat.cast_zero, zero_mul]
    · have hcard_eq : ((Finset.univ.filter (fun ω' ↦ ω' ∈ E ∧ φ ω' = a)).card : ℝ) =
          ∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : (∑ ω' : Ω, if ω' ∈ E ∧ φ ω' = a then (1 : ℝ) else 0) ≠ 0 := by
        rw [← hcard_eq]; exact Nat.cast_ne_zero.mpr hcard
      rw [hcard_eq]
      dsimp only [g]
      exact mul_div_cancel₀ _ hne
  · rfl

lemma condExp_comap_eq_fiberAvg {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (φ : Ω → α) (f : Ω → ℝ) :
    (uniformFinMeasure Ω)[f | MeasurableSpace.comap φ inferInstance]
      =ᵐ[uniformFinMeasure Ω] fiberAvgOn Set.univ φ f := by
  simpa only [Measure.restrict_univ] using condExpOn_comap_eq_fiberAvgOn Set.univ φ f

lemma comap_pair_bool {Ω X : Type*} [MeasurableSpace X] (f : Ω → X) (b : Ω → Bool) :
    MeasurableSpace.comap (fun ω ↦ (f ω, b ω)) inferInstance =
      MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap b inferInstance := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro s ⟨S, hS, rfl⟩
    have hT : MeasurableSet[MeasurableSpace.comap f inferInstance]
        (f ⁻¹' ((fun x ↦ (x, true)) ⁻¹' S)) :=
      ⟨_, (measurable_id.prodMk measurable_const) hS, rfl⟩
    have hF : MeasurableSet[MeasurableSpace.comap f inferInstance]
        (f ⁻¹' ((fun x ↦ (x, false)) ⁻¹' S)) :=
      ⟨_, (measurable_id.prodMk measurable_const) hS, rfl⟩
    have hbT : MeasurableSet[MeasurableSpace.comap b inferInstance] {ω | b ω = true} :=
      ⟨{true}, trivial, rfl⟩
    have hbF : MeasurableSet[MeasurableSpace.comap b inferInstance] {ω | b ω = false} :=
      ⟨{false}, trivial, rfl⟩
    have heq : (fun ω ↦ (f ω, b ω)) ⁻¹' S =
        (f ⁻¹' ((fun x ↦ (x, true)) ⁻¹' S) ∩ {ω | b ω = true}) ∪
          (f ⁻¹' ((fun x ↦ (x, false)) ⁻¹' S) ∩ {ω | b ω = false}) := by
      ext ω; cases h : b ω <;> simp [h]
    rw [heq]
    have hsupL : MeasurableSpace.comap f inferInstance ≤
        MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap b inferInstance := le_sup_left
    have hsupR : MeasurableSpace.comap b inferInstance ≤
        MeasurableSpace.comap f inferInstance ⊔ MeasurableSpace.comap b inferInstance :=
      le_sup_right
    exact ((hsupL _ hT).inter (hsupR _ hbT)).union ((hsupL _ hF).inter (hsupR _ hbF))
  · rw [show f = Prod.fst ∘ (fun ω ↦ (f ω, b ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · rw [show b = Prod.snd ∘ (fun ω ↦ (f ω, b ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le

end FiniteUniformTools

/-! ### 2. Explicit `K = 1` Non-Rank-Preserving Longitudinal Coarse SNMM -/

section WitnessProcessDef

/-- Finite sample space `Bool × Fin 4 × Fin 4 × Bool × Bool` (`128` atoms) for `sysW`. -/
abbrev ΩW := Bool × Fin 4 × Fin 4 × Bool × Bool

/-- Uniform `128`-point probability measure on `ΩW`. -/
def PW : Measure ΩW := uniformFinMeasure ΩW

lemma PW_def : PW = uniformFinMeasure ΩW := rfl

instance : IsProbabilityMeasure PW := isProbabilityMeasure_uniformFinMeasure ΩW

/-- Symmetric Rademacher sign `{true ↦ 1, false ↦ -1}`. -/
def rademacher (b : Bool) : ℝ := if b then 1 else -1

lemma rademacher_def (b : Bool) : rademacher b = if b then 1 else -1 := rfl

@[simp] lemma rademacher_sq (b : Bool) : rademacher b ^ 2 = 1 := by
  cases b <;> norm_num [rademacher]

private lemma sum_rademacher : ∑ b : Bool, rademacher b = 0 := by
  rw [Fintype.sum_bool]; norm_num [rademacher]

/-- Time-0 treatment rule (`3/4` if `L_0 = 1`, `1/4` if `L_0 = 0`). -/
def a0Fn (l₀ : Bool) (r₀ : Fin 4) : Bool :=
  if l₀ then decide (r₀.1 < 3) else decide (r₀.1 < 1)

lemma a0Fn_def (l₀ : Bool) (r₀ : Fin 4) :
    a0Fn l₀ r₀ = if l₀ then decide (r₀.1 < 3) else decide (r₀.1 < 1) := rfl

/-- Time-1 initiation hazard on `A_0 = 0` (`3/4` if `e₁ = true`, `1/4` if `e₁ = false`). -/
def a1Step (e₁ : Bool) (r₁ : Fin 4) : Bool :=
  if e₁ then decide (r₁.1 < 3) else decide (r₁.1 < 1)

lemma a1Step_def (e₁ : Bool) (r₁ : Fin 4) :
    a1Step e₁ r₁ = if e₁ then decide (r₁.1 < 3) else decide (r₁.1 < 1) := rfl

/-- Monotone time-1 treatment indicator `A_1 = A_0 ∨ a1Step`. -/
def a1Fn (l₀ : Bool) (r₀ r₁ : Fin 4) (e₁ : Bool) : Bool :=
  a0Fn l₀ r₀ || a1Step e₁ r₁

lemma a1Fn_def (l₀ : Bool) (r₀ r₁ : Fin 4) (e₁ : Bool) :
    a1Fn l₀ r₀ r₁ e₁ = (a0Fn l₀ r₀ || a1Step e₁ r₁) := rfl

private lemma sum_omegaW (f : ΩW → ℝ) :
    ∑ ω : ΩW, f ω = ∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ e₂ : Bool,
      f (l₀, r₀, r₁, e₁, e₂) := by
  simp only [Fintype.sum_prod_type]

/-- Explicit `K = 1` longitudinal `CoarseSNMMProcess` with treatment-confounder feedback (`A_0`
affects `L_1`, `L_1` confounds `A_1`) and strict failure of rank preservation. -/
def sysW : CoarseSNMMProcess 1 ΩW ℝ where
  L k ω := match k with
    | 0 => if ω.1 then 1 else 0
    | 1 => if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 + 2 else rademacher ω.2.2.2.1
    | 2 => if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 4
           else if a1Step ω.2.2.2.1 ω.2.2.1 then rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 3
           else rademacher ω.2.2.2.1 + rademacher ω.2.2.2.2
    | _ + 3 => 0
  outcomeOfCov := id
  A k ω := match k with
    | 0 => a0Fn ω.1 ω.2.1
    | _ + 1 => a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1
  L0 k ω := match k with
    | 0 => if ω.1 then 1 else 0
    | 1 => rademacher ω.2.2.2.1
    | 2 => rademacher ω.2.2.2.1 + rademacher ω.2.2.2.2
    | _ + 3 => 0
  Y0 k ω := match k with
    | 0 => if ω.1 then 1 else 0
    | 1 => rademacher ω.2.2.2.1
    | 2 => rademacher ω.2.2.2.1 + rademacher ω.2.2.2.2
    | _ + 3 => 0
  Ym m k ω := match m, k with
    | 0, 0 => if ω.1 then 1 else 0
    | 0, 1 => rademacher ω.2.2.2.1 + 2
    | 0, 2 => rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 4
    | 1, 0 => if ω.1 then 1 else 0
    | 1, 1 => rademacher ω.2.2.2.1
    | 1, 2 => rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 3
    | _, _ => 0
  measurable_L _ := Measurable.of_discrete
  measurable_outcomeOfCov := measurable_id
  measurable_A _ := Measurable.of_discrete
  measurable_L0 _ := Measurable.of_discrete
  measurable_Y0 _ := Measurable.of_discrete
  measurable_Ym _ _ := Measurable.of_discrete
  monotone_A k hk ω ha := by
    interval_cases k
    change a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true
    change a0Fn ω.1 ω.2.1 = true at ha
    simp [a1Fn, ha]

lemma sysW_L_zero (ω : ΩW) : sysW.L 0 ω = if ω.1 then 1 else 0 := rfl

lemma sysW_L_one (ω : ΩW) :
    sysW.L 1 ω = if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 + 2 else rademacher ω.2.2.2.1 :=
  rfl

lemma sysW_A_zero (ω : ΩW) : sysW.A 0 ω = a0Fn ω.1 ω.2.1 := rfl

lemma sysW_A_succ (k : ℕ) (ω : ΩW) :
    sysW.A (k + 1) ω = a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 := rfl

lemma sysW_Y_eq (k : ℕ) (ω : ΩW) : sysW.Y k ω = sysW.L k ω := rfl

lemma sysW_histL_apply (m : ℕ) (ω : ΩW) (j : Fin (m + 1)) :
    sysW.histL m ω j = sysW.L j ω := rfl

lemma sysW_sigmaL_eq (m : ℕ) :
    sysW.sigmaL m = MeasurableSpace.comap (sysW.histL m) inferInstance := rfl

lemma sysW_sigmaL0_eq (m : ℕ) :
    sysW.sigmaL0 m = MeasurableSpace.comap (sysW.histL0 m) inferInstance := rfl

/-- 2-parameter linear treatment-effect features `ϕW m k _ = (k - m, m * (k - m))`. -/
def ϕW (m k : ℕ) (_hl : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![((k - m : ℕ) : ℝ), (m : ℝ) * ((k - m : ℕ) : ℝ)]

lemma ϕW_def (m k : ℕ) (hl : Fin (m + 1) → ℝ) :
    ϕW m k hl = toLp 2 ![((k - m : ℕ) : ℝ), (m : ℝ) * ((k - m : ℕ) : ℝ)] := rfl

/-- True structural parameter `ψ_* = (2, 1)`. -/
def ψWStar : EuclideanSpace ℝ (Fin 2) := toLp 2 ![2, 1]

/-- True propensity model `pModW 0 (l_0) ∈ {1/4, 3/4}`, `pModW 1 (l_0, l_1) ∈ {1/4, 3/4}`. -/
def pModW (m : ℕ) (hl : Fin (m + 1) → ℝ) : ℝ :=
  match m with
  | 0 => if 0 < hl 0 then 3 / 4 else 1 / 4
  | 1 => if 0 < hl ⟨1, by omega⟩ then 3 / 4 else 1 / 4
  | _ + 2 => 1 / 2

lemma pModW_zero (hl : Fin 1 → ℝ) : pModW 0 hl = if 0 < hl 0 then 3 / 4 else 1 / 4 := rfl

lemma pModW_one (hl : Fin 2 → ℝ) :
    pModW 1 hl = if 0 < hl ⟨1, by omega⟩ then 3 / 4 else 1 / 4 := rfl

lemma pModW_add_two (m : ℕ) (hl : Fin (m + 3) → ℝ) : pModW (m + 2) hl = 1 / 2 := rfl

lemma pModW_def (m : ℕ) (hl : Fin (m + 1) → ℝ) :
    pModW m hl = match m with
      | 0 => if 0 < hl 0 then 3 / 4 else 1 / 4
      | 1 => if 0 < hl ⟨1, by omega⟩ then 3 / 4 else 1 / 4
      | _ + 2 => 1 / 2 := rfl

lemma sysW_initTime_eq_zero_iff (ω : ΩW) :
    sysW.initTime ω = 0 ↔ a0Fn ω.1 ω.2.1 = true := by
  have h := sysW.initTime_eq_iff_overlineAZero_and_A (m := 0) (by omega) (ω := ω)
  simpa [CoarseSNMMProcess.overlineAZero_iff_A, sysW] using h

lemma sysW_initTime_eq_one_iff (ω : ΩW) :
    sysW.initTime ω = 1 ↔ a0Fn ω.1 ω.2.1 = false ∧ a1Step ω.2.2.2.1 ω.2.2.1 = true := by
  have h := sysW.initTime_eq_iff_overlineAZero_and_A (m := 1) (by omega) (ω := ω)
  rw [h, CoarseSNMMProcess.overlineAZero_iff_A]
  constructor
  · rintro ⟨h0, h1⟩
    have ha0 : a0Fn ω.1 ω.2.1 = false := h0 0 (by omega)
    change a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true at h1
    simp only [a1Fn, ha0, Bool.false_or] at h1
    exact ⟨ha0, h1⟩
  · rintro ⟨ha0, ha1⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · interval_cases j; exact ha0
    · change a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true
      simp [a1Fn, ha0, ha1]

lemma sysW_initTime_ge_two_iff (ω : ΩW) :
    2 ≤ sysW.initTime ω ↔ a0Fn ω.1 ω.2.1 = false ∧ a1Step ω.2.2.2.1 ω.2.2.1 = false := by
  rw [← sysW.mem_overlineAZero_iff_le_initTime (m := 2) (by omega),
    CoarseSNMMProcess.overlineAZero_iff_A]
  constructor
  · intro h
    have ha0 : a0Fn ω.1 ω.2.1 = false := h 0 (by omega)
    have ha1 : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = false := h 1 (by omega)
    simp only [a1Fn, ha0, Bool.false_or] at ha1
    exact ⟨ha0, ha1⟩
  · rintro ⟨ha0, ha1⟩ j hj
    interval_cases j
    · exact ha0
    · change a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = false
      simp [a1Fn, ha0, ha1]

lemma sysW_overlineAZero_one_iff (ω : ΩW) :
    ω ∈ sysW.overlineAZero 1 ↔ a0Fn ω.1 ω.2.1 = false := by
  rw [CoarseSNMMProcess.overlineAZero_iff_A]
  exact ⟨fun h ↦ h 0 (by omega), fun h j hj ↦ by interval_cases j; exact h⟩

lemma sysW_consistent : IsConsistent sysW := by
  rw [isConsistent_iff]
  refine ⟨fun k hk ω hkT ↦ ?_, fun m hm k hk ω hmT ↦ ?_⟩
  · interval_cases k
    · refine ⟨by rw [sysW_Y_eq]; simp [sysW], fun j hj ↦ ?_⟩
      interval_cases j; rfl
    · have ha0 : a0Fn ω.1 ω.2.1 = false :=
        (sysW_overlineAZero_one_iff ω).mp
          ((sysW.mem_overlineAZero_iff_le_initTime (by omega)).mpr hkT)
      refine ⟨by rw [sysW_Y_eq]; simp [sysW, ha0], fun j hj ↦ ?_⟩
      interval_cases j <;> simp [sysW, ha0]
    · obtain ⟨ha0, ha1⟩ := (sysW_initTime_ge_two_iff ω).mp hkT
      refine ⟨by rw [sysW_Y_eq]; simp [sysW, ha0, ha1], fun j hj ↦ ?_⟩
      interval_cases j <;> simp [sysW, ha0, ha1]
  · interval_cases m <;> interval_cases k
    · rw [sysW_Y_eq]; simp [sysW]
    · have ha0 := (sysW_initTime_eq_zero_iff ω).mp hmT
      rw [sysW_Y_eq]; simp [sysW, ha0]
    · have ha0 := (sysW_initTime_eq_zero_iff ω).mp hmT
      rw [sysW_Y_eq]; simp [sysW, ha0]
    · rw [sysW_Y_eq]; simp [sysW]
    · obtain ⟨ha0, _⟩ := (sysW_initTime_eq_one_iff ω).mp hmT
      rw [sysW_Y_eq]; simp [sysW, ha0]
    · obtain ⟨ha0, ha1⟩ := (sysW_initTime_eq_one_iff ω).mp hmT
      rw [sysW_Y_eq]; simp [sysW, ha0, ha1]

lemma sysW_not_rankPreserving :
    (∀ ω : ΩW, sysW.Ym 0 2 ω - sysW.Y0 2 ω ≠ linearGamma ϕW ψWStar 0 2 (sysW.histL0 0 ω)) ∧
    (∀ ω : ΩW, sysW.Ym 1 2 ω - sysW.Y0 2 ω ≠ linearGamma ϕW ψWStar 1 2 (sysW.histL0 1 ω)) := by
  have hg02 : ∀ ω, linearGamma ϕW ψWStar 0 2 (sysW.histL0 0 ω) = 4 := fun ω ↦ by
    simp [linearGamma_apply, ϕW, ψWStar, PiLp.inner_apply]; norm_num
  have hg12 : ∀ ω, linearGamma ϕW ψWStar 1 2 (sysW.histL0 1 ω) = 3 := fun ω ↦ by
    simp [linearGamma_apply, ϕW, ψWStar, PiLp.inner_apply]; norm_num
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [hg02]; dsimp only [sysW]
    cases ω.2.2.2.2 <;> cases ω.2.2.2.1 <;> norm_num [rademacher]
  · rw [hg12]; dsimp only [sysW]
    cases ω.2.2.2.2 <;> cases ω.2.2.2.1 <;> norm_num [rademacher]

lemma sysW_gamma_eval (m k : ℕ) (hl : Fin (m + 1) → ℝ) :
    linearGamma ϕW ψWStar m k hl =
      ((k - m : ℕ) : ℝ) * (2 + (m : ℝ)) := by
  simp only [linearGamma_apply, ϕW, ψWStar, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end WitnessProcessDef

/-! ### 3. Conditional Expectations, NUC, Correct Models, and Homoscedasticity for `sysW` -/

section WitnessProperties

private lemma sysW_sigmaG_zero :
    sysW.sigmaG 0 = MeasurableSpace.comap (sysW.histL 0) inferInstance := by
  have hb : sysW.sigmaABefore 0 = ⊥ :=
    le_antisymm (iSup₂_le fun _ hj ↦ absurd (Finset.mem_range.mp hj) (Nat.not_lt_zero _)) bot_le
  rw [CoarseSNMMProcess.sigmaG_def, hb, sup_bot_eq]; rfl

private lemma sysW_sigmaH_zero :
    sysW.sigmaH 0 = MeasurableSpace.comap (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω)) inferInstance := by
  rw [sysW.sigmaH_eq_comap_A_sup_sigmaG 0, sysW_sigmaG_zero, sup_comm, ← comap_pair_bool]

private lemma sysW_sigmaG_one :
    sysW.sigmaG 1 = MeasurableSpace.comap (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω)) inferInstance := by
  have hab : sysW.sigmaABefore 1 = MeasurableSpace.comap (sysW.A 0) inferInstance := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
      (le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl)
    have hj0 : j = 0 := by simpa using Finset.mem_range.mp hj
    subst hj0; exact le_rfl
  rw [CoarseSNMMProcess.sigmaG_def, hab, comap_pair_bool]; rfl

private lemma sysW_sigmaH_one :
    sysW.sigmaH 1 =
      MeasurableSpace.comap (fun ω ↦ ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω)) inferInstance := by
  rw [sysW.sigmaH_eq_comap_A_sup_sigmaG 1, sysW_sigmaG_one, sup_comm, ← comap_pair_bool]

private lemma histL0_zero_eq_iff (ω ω' : ΩW) :
    sysW.histL 0 ω' = sysW.histL 0 ω ↔ ω'.1 = ω.1 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    change (if ω'.1 then (1 : ℝ) else 0) = if ω.1 then 1 else 0 at h0
    by_cases h1 : ω.1 <;> by_cases h2 : ω'.1 <;> simp [h1, h2] at h0 ⊢
  · intro h; ext j; fin_cases j; simp only [sysW_histL_apply, sysW_L_zero, h]

private lemma histL_zero_indep_e2 (l₀ : Bool) (r₀ r₁ : Fin 4) (e₁ e₂ b : Bool) :
    sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 0 (l₀, r₀, r₁, e₁, b) := by
  ext j; fin_cases j; rfl

private lemma histL_zero_indep_e1_e2 (l₀ : Bool) (r₀ r₁ : Fin 4) (e₁ e₂ b₁ b₂ : Bool) :
    sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 0 (l₀, r₀, r₁, b₁, b₂) := by
  ext j; fin_cases j; rfl

private lemma histL_one_indep_e2 (l₀ : Bool) (r₀ r₁ : Fin 4) (e₁ e₂ b : Bool) :
    sysW.histL 1 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 1 (l₀, r₀, r₁, e₁, b) := by
  ext j; fin_cases j <;> rfl

private lemma histL_one_and_A0_eq_iff (ω ω' : ΩW) :
    (sysW.histL 1 ω', sysW.A 0 ω') = (sysW.histL 1 ω, sysW.A 0 ω) ↔
      ω'.1 = ω.1 ∧ a0Fn ω'.1 ω'.2.1 = a0Fn ω.1 ω.2.1 ∧ ω'.2.2.2.1 = ω.2.2.2.1 := by
  constructor
  · intro h
    obtain ⟨hL, hA⟩ := Prod.ext_iff.mp h
    have h0 := congrFun hL 0
    have h1 := congrFun hL 1
    change a0Fn ω'.1 ω'.2.1 = a0Fn ω.1 ω.2.1 at hA
    change (if ω'.1 then (1 : ℝ) else 0) = if ω.1 then 1 else 0 at h0
    have hl0 : ω'.1 = ω.1 := by by_cases h1' : ω.1 <;> by_cases h2' : ω'.1 <;>
      simp [h1', h2'] at h0 ⊢
    change (if a0Fn ω'.1 ω'.2.1 then rademacher ω'.2.2.2.1 + 2 else rademacher ω'.2.2.2.1) =
      if a0Fn ω.1 ω.2.1 then rademacher ω.2.2.2.1 + 2 else rademacher ω.2.2.2.1 at h1
    rw [hA] at h1
    have he1 : ω'.2.2.2.1 = ω.2.2.2.1 := by
      cases ha : a0Fn ω.1 ω.2.1 <;> cases hb : ω.2.2.2.1 <;> cases hc : ω'.2.2.2.1 <;>
        simp [ha, hb, hc, rademacher] at h1 ⊢ <;> linarith
    exact ⟨hl0, hA, he1⟩
  · rintro ⟨hl0, hA, he1⟩
    refine Prod.ext ?_ hA
    ext j; fin_cases j
    · dsimp only; simp only [sysW_histL_apply, sysW_L_zero, hl0]
    · dsimp only; simp only [sysW_histL_apply, sysW_L_one, hA, he1]

private lemma e2_fiber_avg_zero {α : Type*} (φ : ΩW → α)
    (hφ_indep_e2 : ∀ l₀ r₀ r₁ e₁ e₂, φ (l₀, r₀, r₁, e₁, e₂) = φ (l₀, r₀, r₁, e₁, true))
    (E : Set ΩW)
    (hE_indep_e2 : ∀ l₀ r₀ r₁ e₁ e₂, (l₀, r₀, r₁, e₁, e₂) ∈ E ↔ (l₀, r₀, r₁, e₁, true) ∈ E)
    (g : ΩW → ℝ) (hg_indep_e2 : ∀ l₀ r₀ r₁ e₁ e₂, g (l₀, r₀, r₁, e₁, e₂) = g (l₀, r₀, r₁, e₁, true))
    {ω : ΩW} (_hω : ω ∈ E) :
    fiberAvgOn E φ (fun ω' ↦ g ω' * rademacher ω'.2.2.2.2) ω = 0 := by
  classical
  rw [fiberAvgOn_eq_sum_filter]
  have hnum : ∑ ω' : ΩW,
      (if ω' ∈ E ∧ φ ω' = φ ω then g ω' * rademacher ω'.2.2.2.2 else 0) = 0 := by
    rw [sum_omegaW]
    refine Finset.sum_eq_zero fun l₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦
      Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun e₁ _ ↦ ?_
    rw [Fintype.sum_bool]
    have hEf := hE_indep_e2 l₀ r₀ r₁ e₁ false
    have hφf := hφ_indep_e2 l₀ r₀ r₁ e₁ false
    have hgf := hg_indep_e2 l₀ r₀ r₁ e₁ false
    by_cases hcond : (l₀, r₀, r₁, e₁, true) ∈ E ∧ φ (l₀, r₀, r₁, e₁, true) = φ ω
    · have hcondF : (l₀, r₀, r₁, e₁, false) ∈ E ∧ φ (l₀, r₀, r₁, e₁, false) = φ ω :=
        ⟨hEf.mpr hcond.1, hφf.trans hcond.2⟩
      rw [ite_eq_left hcond, ite_eq_left hcondF, hgf]
      simp [rademacher]
    · have hcondF : ¬((l₀, r₀, r₁, e₁, false) ∈ E ∧ φ (l₀, r₀, r₁, e₁, false) = φ ω) :=
        fun ⟨h1, h2⟩ ↦ hcond ⟨hEf.mp h1, hφf.symm.trans h2⟩
      rw [ite_eq_right hcond, ite_eq_right hcondF, add_zero]
  rw [hnum, zero_div]

private lemma e1_e2_fiber_pullout {α : Type*} (φ : ΩW → α)
    (hφ : ∀ l₀ r₀ r₁ e₁ e₂, φ (l₀, r₀, r₁, e₁, e₂) = φ (l₀, r₀, r₁, false, false))
    (f : Bool → Bool → ℝ) (ω : ΩW) :
    fiberAvgOn Set.univ φ (fun ω' ↦ f ω'.2.2.2.1 ω'.2.2.2.2) ω =
      (∑ e₁ : Bool, ∑ e₂ : Bool, f e₁ e₂) / 4 := by
  classical
  rw [fiberAvgOn_eq_sum_filter]
  have hc : ∀ (h : Bool → Bool → ℝ),
      (∑ ω' : ΩW, if ω' ∈ Set.univ ∧ φ ω' = φ ω then h ω'.2.2.2.1 ω'.2.2.2.2 else 0) =
      (∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4,
        if φ (l₀, r₀, r₁, false, false) = φ ω then (1 : ℝ) else 0) *
      (∑ e₁ : Bool, ∑ e₂ : Bool, h e₁ e₂) := fun h ↦ by
    rw [sum_omegaW]
    simp_rw [Set.mem_univ, true_and, hφ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ ?_
    split_ifs with hcond <;> simp
  rw [hc f, hc (fun _ _ ↦ (1 : ℝ))]
  have hden0 : (∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4,
      if φ (l₀, r₀, r₁, false, false) = φ ω then (1 : ℝ) else 0) ≠ 0 := by
    have hpos : 0 < ∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4,
        if φ (l₀, r₀, r₁, false, false) = φ ω then (1 : ℝ) else 0 := by
      refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
        ⟨ω.1, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          by split_ifs <;> norm_num) ⟨ω.2.1, Finset.mem_univ _,
            Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
              ⟨ω.2.2.1, Finset.mem_univ _, by
                have heq : φ (ω.1, ω.2.1, ω.2.2.1, false, false) = φ ω := by
                  rw [← hφ ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2]
                simp [heq]⟩⟩⟩
    exact hpos.ne'
  rw [mul_div_mul_left _ _ hden0]
  have h4 : (∑ _e₁ : Bool, ∑ _e₂ : Bool, (1 : ℝ)) = 4 := by norm_num
  rw [h4]

private lemma e2_fiber_pullout {α : Type*} (φ : ΩW → α)
    (hφ : ∀ l₀ r₀ r₁ e₁ e₂, φ (l₀, r₀, r₁, e₁, e₂) = φ (l₀, r₀, r₁, e₁, false))
    (hφ_e1 : ∀ ω' ω : ΩW, φ ω' = φ ω → ω'.2.2.2.1 = ω.2.2.2.1)
    (f : Bool → Bool → ℝ) (ω : ΩW) :
    fiberAvgOn Set.univ φ (fun ω' ↦ f ω'.2.2.2.1 ω'.2.2.2.2) ω =
      (∑ e₂ : Bool, f ω.2.2.2.1 e₂) / 2 := by
  classical
  rw [fiberAvgOn_eq_sum_filter]
  have hc : ∀ (h : Bool → Bool → ℝ),
      (∑ ω' : ΩW, if ω' ∈ Set.univ ∧ φ ω' = φ ω then h ω'.2.2.2.1 ω'.2.2.2.2 else 0) =
      (∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool,
        if φ (l₀, r₀, r₁, e₁, false) = φ ω then (1 : ℝ) else 0) *
      (∑ e₂ : Bool, h ω.2.2.2.1 e₂) := fun h ↦ by
    rw [sum_omegaW]
    simp_rw [Set.mem_univ, true_and, hφ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦
      Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun e₁ _ ↦ ?_
    split_ifs with hcond
    · have he1 : e₁ = ω.2.2.2.1 :=
        hφ_e1 (l₀, r₀, r₁, e₁, false) ω
          (hcond.trans (hφ ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2).symm)
      subst he1; simp
    · simp
  rw [hc f, hc (fun _ _ ↦ (1 : ℝ))]
  have hden0 : (∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool,
      if φ (l₀, r₀, r₁, e₁, false) = φ ω then (1 : ℝ) else 0) ≠ 0 := by
    have hpos : 0 < ∑ l₀ : Bool, ∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool,
        if φ (l₀, r₀, r₁, e₁, false) = φ ω then (1 : ℝ) else 0 := by
      refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
        ⟨ω.1, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) ⟨ω.2.1, Finset.mem_univ _,
            Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
              ⟨ω.2.2.1, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
                ⟨ω.2.2.2.1, Finset.mem_univ _, by
                  have heq : φ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, false) = φ ω := by
                    rw [← hφ ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2]
                  simp [heq]⟩⟩⟩⟩
    exact hpos.ne'
  rw [mul_div_mul_left _ _ hden0]
  have h2 : (∑ _e₂ : Bool, (1 : ℝ)) = 2 := by norm_num
  rw [h2]

lemma sysW_nuc : IsNoUnmeasuredConfounding sysW PW := by
  classical
  rw [isNoUnmeasuredConfounding_iff]
  intro m hm k hmk hk
  interval_cases m
  · refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (sysW.measurable_A 0).comap_le (sysW.sigmaG_le 0) (sysW.measurable_Y0 k).comap_le
      fun H hH ↦ ?_
    rcases hH with ⟨U, _, rfl⟩
    let hInd : ΩW → ℝ := ((sysW.Y0 k) ⁻¹' U).indicator (fun _ ↦ (1 : ℝ))
    let f0 : Bool → Bool → ℝ :=
      if k = 1 then fun e₁ _ ↦ if rademacher e₁ ∈ U then 1 else 0
      else fun e₁ e₂ ↦ if rademacher e₁ + rademacher e₂ ∈ U then 1 else 0
    have hk12 : k = 1 ∨ k = 2 := by omega
    have hInd_eq : hInd = fun ω' ↦ f0 ω'.2.2.2.1 ω'.2.2.2.2 := by
      ext ω'
      rcases hk12 with rfl | rfl <;>
        simp [hInd, f0, sysW, Set.indicator, Set.mem_preimage]
    rw [sysW_sigmaG_zero]
    rw [show MeasurableSpace.comap (sysW.A 0) inferInstance ⊔
        MeasurableSpace.comap (sysW.histL 0) inferInstance = sysW.sigmaH 0 from by
      rw [← sysW_sigmaG_zero, ← sysW.sigmaH_eq_comap_A_sup_sigmaG 0]]
    rw [sysW_sigmaH_zero]
    refine (condExp_comap_eq_fiberAvg (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω)) hInd).trans ?_
    refine EventuallyEq.trans ?_ (condExp_comap_eq_fiberAvg (sysW.histL 0) hInd).symm
    refine Eventually.of_forall fun ω ↦ ?_
    rw [hInd_eq]
    rw [e1_e2_fiber_pullout (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_zero_indep_e1_e2 l₀ r₀ r₁ e₁ e₂ false false) rfl)
      f0 ω,
      e1_e2_fiber_pullout (sysW.histL 0)
        (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e1_e2 l₀ r₀ r₁ e₁ e₂ false false) f0 ω]
  · have hk2 : k = 2 := by omega
    subst hk2
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (sysW.measurable_A 1).comap_le (sysW.sigmaG_le 1) (sysW.measurable_Y0 2).comap_le
      fun H hH ↦ ?_
    rcases hH with ⟨U, _, rfl⟩
    let hInd : ΩW → ℝ := ((sysW.Y0 2) ⁻¹' U).indicator (fun _ ↦ (1 : ℝ))
    let f0 : Bool → Bool → ℝ := fun e₁ e₂ ↦ if rademacher e₁ + rademacher e₂ ∈ U then 1 else 0
    have hInd_eq : hInd = fun ω' ↦ f0 ω'.2.2.2.1 ω'.2.2.2.2 := by
      ext ω'; simp [hInd, f0, sysW, Set.indicator, Set.mem_preimage]
    rw [show MeasurableSpace.comap (sysW.A 1) inferInstance ⊔ sysW.sigmaG 1 = sysW.sigmaH 1 from
      (sysW.sigmaH_eq_comap_A_sup_sigmaG 1).symm]
    rw [sysW_sigmaH_one, sysW_sigmaG_one]
    refine (condExp_comap_eq_fiberAvg (fun ω ↦ ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω))
      hInd).trans ?_
    refine EventuallyEq.trans ?_ (condExp_comap_eq_fiberAvg (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω))
      hInd).symm
    refine Eventually.of_forall fun ω ↦ ?_
    rw [hInd_eq]
    rw [e2_fiber_pullout (fun ω ↦ ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (Prod.ext (histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ false) rfl) rfl)
      (fun ω' ω h ↦ ((histL_one_and_A0_eq_iff ω ω').mp (Prod.ext_iff.mp h).1).2.2) f0 ω,
      e2_fiber_pullout (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ false) rfl)
      (fun ω' ω h ↦ ((histL_one_and_A0_eq_iff ω ω').mp h).2.2) f0 ω]

lemma sysW_correctSNMM : IsCorrectSNMMModel sysW PW (linearGamma ϕW) ψWStar := by
  classical
  intro m hm k hmk hk
  rw [coarseSNMMCondExp_def, condExpOn_def, sysW_sigmaL0_eq]
  dsimp only [PW]
  refine EventuallyEq.trans ?_
    (condExpOn_comap_eq_fiberAvgOn (sysW.initTimeEq m) (sysW.histL0 m) _).symm
  refine ae_restrict_of_forall_mem (MeasurableSet.of_discrete) fun ω hω ↦ ?_
  dsimp only; rw [sysW_gamma_eval]
  interval_cases m <;> interval_cases k
  · have hdiff : (fun ω' : ΩW ↦ sysW.Ym 0 1 ω' - sysW.Y0 1 ω') = fun _ ↦ (2 : ℝ) :=
      funext fun ω' ↦ by simp [sysW]
    rw [hdiff, fiberAvgOn_const _ _ _ hω]; norm_num
  · have hdiff : (fun ω' : ΩW ↦ sysW.Ym 0 2 ω' - sysW.Y0 2 ω') =
        fun ω' ↦ (4 : ℝ) - 2 * rademacher ω'.2.2.2.2 :=
      funext fun ω' ↦ by simp [sysW]; ring
    rw [hdiff, fiberAvgOn_sub, fiberAvgOn_const _ _ _ hω,
      e2_fiber_avg_zero (sysW.histL0 0) (fun _ _ _ _ _ ↦ by ext j; fin_cases j; rfl)
        (sysW.initTimeEq 0) (fun l₀ r₀ r₁ e₁ e₂ ↦ by simp [sysW_initTime_eq_zero_iff])
        (fun _ ↦ (2 : ℝ)) (fun _ _ _ _ _ ↦ rfl) hω, sub_zero]
    norm_num
  · have hdiff : (fun ω' : ΩW ↦ sysW.Ym 1 2 ω' - sysW.Y0 2 ω') =
        fun ω' ↦ (3 : ℝ) - 2 * rademacher ω'.2.2.2.2 :=
      funext fun ω' ↦ by simp [sysW]; ring
    rw [hdiff, fiberAvgOn_sub, fiberAvgOn_const _ _ _ hω,
      e2_fiber_avg_zero (sysW.histL0 1) (fun _ _ _ _ _ ↦ by ext j; fin_cases j <;> rfl)
        (sysW.initTimeEq 1) (fun l₀ r₀ r₁ e₁ e₂ ↦ by simp [sysW_initTime_eq_one_iff])
        (fun _ ↦ (2 : ℝ)) (fun _ _ _ _ _ ↦ rfl) hω, sub_zero]
    norm_num

lemma sysW_propensity_eq (m : ℕ) (hm : m ≤ 1) :
    propensityCondExp sysW PW m =ᵐ[PW.restrict (sysW.overlineAZero m)]
      fun ω ↦ pModW m (sysW.histL m ω) := by
  classical
  rw [propensityCondExp_def, condExpOn_def, sysW_sigmaL_eq]
  refine (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero m) (sysW.histL m) _).trans ?_
  refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ω hω ↦ ?_
  rw [fiberAvgOn_eq_sum_filter]
  interval_cases m
  · have hmem : ∀ ω' : ΩW, ω' ∈ sysW.overlineAZero 0 := fun _ j hj ↦ absurd hj (Nat.not_lt_zero j)
    have hsplit : ∀ (h : Bool → Fin 4 → ℝ),
        (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 0 ∧ sysW.histL 0 ω' = sysW.histL 0 ω
          then h ω'.1 ω'.2.1 else 0) =
        (∑ r₀ : Fin 4, h ω.1 r₀) * 16 := fun h ↦ by
      rw [sum_omegaW]
      have hl : ∀ l₀ : Bool, (∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ e₂ : Bool,
          if (l₀, r₀, r₁, e₁, e₂) ∈ sysW.overlineAZero 0 ∧
              sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) = sysW.histL 0 ω
          then h l₀ r₀ else 0) = if l₀ = ω.1 then (∑ r₀ : Fin 4, h ω.1 r₀) * 16 else 0 :=
        fun l₀ ↦ by
          by_cases hl0 : l₀ = ω.1
          · subst hl0
            have hcond : ∀ r₀ r₁ e₁ e₂, (ω.1, r₀, r₁, e₁, e₂) ∈ sysW.overlineAZero 0 ∧
                sysW.histL 0 (ω.1, r₀, r₁, e₁, e₂) = sysW.histL 0 ω := fun r₀ r₁ e₁ e₂ ↦
              ⟨hmem _, (histL0_zero_eq_iff ω (ω.1, r₀, r₁, e₁, e₂)).mpr rfl⟩
            simp only [hcond, and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₀ _ ↦ by ring
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hl0]
            refine Finset.sum_eq_zero fun r₀ _ ↦ Finset.sum_eq_zero fun r₁ _ ↦
              Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
            have hne : sysW.histL 0 (l₀, r₀, r₁, e₁, e₂) ≠ sysW.histL 0 ω :=
              fun heq ↦ hl0 ((histL0_zero_eq_iff ω (l₀, r₀, r₁, e₁, e₂)).mp heq)
            simp [hne]
      simp_rw [hl]; rw [Finset.sum_eq_single ω.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    have hA0_eq : ∀ ω' : ΩW, sysW.A 0 ω' = a0Fn ω'.1 ω'.2.1 := fun _ ↦ rfl
    simp_rw [hA0_eq]
    rw [hsplit (fun l₀ r₀ ↦ boolInd (a0Fn l₀ r₀)), hsplit (fun _ _ ↦ 1),
      mul_div_mul_right _ _ (by norm_num)]
    cases h0 : ω.1
    · have hsum : ∑ r₀ : Fin 4, boolInd (a0Fn false r₀) = 1 := by
        rw [Fin.sum_univ_four]; simp [a0Fn, boolInd_def]
      rw [hsum]; simp [pModW_zero, sysW_histL_apply, sysW_L_zero, h0]
    · have hsum : ∑ r₀ : Fin 4, boolInd (a0Fn true r₀) = 3 := by
        rw [Fin.sum_univ_four]; simp [a0Fn, boolInd_def]; norm_num
      rw [hsum]; simp [pModW_zero, sysW_histL_apply, sysW_L_zero, h0]
  · have ha0_ω : a0Fn ω.1 ω.2.1 = false := (sysW_overlineAZero_one_iff ω).mp hω
    have heq_hist : ∀ ω' : ΩW,
        (ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω) ↔
        (ω'.1 = ω.1 ∧ a0Fn ω'.1 ω'.2.1 = false ∧ ω'.2.2.2.1 = ω.2.2.2.1) := fun ω' ↦ by
      rw [sysW_overlineAZero_one_iff]
      constructor
      · rintro ⟨ha0', hL⟩
        have hpair : (sysW.histL 1 ω', sysW.A 0 ω') = (sysW.histL 1 ω, sysW.A 0 ω) :=
          Prod.ext hL (ha0'.trans ha0_ω.symm)
        have hiff := (histL_one_and_A0_eq_iff ω ω').mp hpair
        exact ⟨hiff.1, ha0', hiff.2.2⟩
      · rintro ⟨hl0, ha0', he1⟩
        refine ⟨ha0', (Prod.ext_iff.mp ((histL_one_and_A0_eq_iff ω ω').mpr
          ⟨hl0, ha0'.trans ha0_ω.symm, he1⟩)).1⟩
    have hsplit : ∀ (h : Bool → Fin 4 → ℝ),
        (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
          then h ω'.2.2.2.1 ω'.2.2.1 else 0) =
        ((∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2) *
          (∑ r₁ : Fin 4, h ω.2.2.2.1 r₁) := fun h ↦ by
      simp_rw [heq_hist]
      rw [sum_omegaW]
      have hl : ∀ l₀ : Bool, (∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ e₂ : Bool,
          if l₀ = ω.1 ∧ a0Fn l₀ r₀ = false ∧ e₁ = ω.2.2.2.1 then h e₁ r₁ else 0) =
          if l₀ = ω.1 then ((∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2) *
            (∑ r₁ : Fin 4, h ω.2.2.2.1 r₁) else 0 := fun l₀ ↦ by
        by_cases hl0 : l₀ = ω.1
        · subst hl0; simp only [↓reduceIte, true_and]
          calc ∑ r₀ : Fin 4, ∑ r₁ : Fin 4, ∑ e₁ : Bool, ∑ e₂ : Bool,
                (if a0Fn ω.1 r₀ = false ∧ e₁ = ω.2.2.2.1 then h e₁ r₁ else 0)
              = ∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then
                  ∑ r₁ : Fin 4, ∑ _e₂ : Bool, h ω.2.2.2.1 r₁ else 0 :=
                Finset.sum_congr rfl fun r₀ _ ↦ by
                  by_cases hr0 : a0Fn ω.1 r₀ = false
                  · simp only [hr0, true_and, ↓reduceIte]
                    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
                    simp only [Fintype.sum_bool]
                    cases ω.2.2.2.1 <;> simp
                  · simp [hr0]
            _ = (∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) *
                  ((∑ r₁ : Fin 4, h ω.2.2.2.1 r₁) * 2) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
                split_ifs with hr0
                · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
                    Nat.cast_ofNat, one_mul]
                  rw [← Finset.mul_sum]; ring
                · simp
            _ = ((∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2) *
                  (∑ r₁ : Fin 4, h ω.2.2.2.1 r₁) := by ring
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hl0]
          refine Finset.sum_eq_zero fun r₀ _ ↦ Finset.sum_eq_zero fun r₁ _ ↦
            Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ by simp [hl0]
      simp_rw [hl]; rw [Finset.sum_eq_single ω.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp
    have hA1_eq : ∀ ω' : ΩW, ω' ∈ sysW.overlineAZero 1 →
        boolInd (sysW.A 1 ω') = boolInd (a1Step ω'.2.2.2.1 ω'.2.2.1) := fun ω' hω' ↦ by
      have ha0' := (sysW_overlineAZero_one_iff ω').mp hω'
      change boolInd (a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1) = _
      simp [a1Fn, ha0']
    have hnum_eq : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
        then boolInd (sysW.A 1 ω') else 0) =
        ∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧ sysW.histL 1 ω' = sysW.histL 1 ω
        then boolInd (a1Step ω'.2.2.2.1 ω'.2.2.1) else 0 :=
      Finset.sum_congr rfl fun ω' _ ↦ by
        split_ifs with h
        · exact hA1_eq ω' h.1
        · rfl
    have hc_pos : 0 < (∑ r₀ : Fin 4, if a0Fn ω.1 r₀ = false then (1 : ℝ) else 0) * 2 := by
      refine mul_pos ?_ (by norm_num)
      exact Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
        ⟨ω.2.1, Finset.mem_univ _, by simp [ha0_ω]⟩
    rw [hnum_eq, hsplit (fun e₁ r₁ ↦ boolInd (a1Step e₁ r₁)), hsplit (fun _ _ ↦ 1),
      mul_div_mul_left _ _ hc_pos.ne']
    have h4 : (∑ _r₁ : Fin 4, (1 : ℝ)) = 4 := by norm_num
    rw [h4]
    cases he1 : ω.2.2.2.1
    · have hsum : ∑ r₁ : Fin 4, boolInd (a1Step false r₁) = 1 := by
        rw [Fin.sum_univ_four]; simp [a1Step, boolInd_def]
      rw [hsum]; simp [pModW_one, sysW_histL_apply, sysW_L_one, ha0_ω, he1, rademacher_def]
    · have hsum : ∑ r₁ : Fin 4, boolInd (a1Step true r₁) = 3 := by
        rw [Fin.sum_univ_four]; simp [a1Step, boolInd_def]; norm_num
      rw [hsum]; simp [pModW_one, sysW_histL_apply, sysW_L_one, ha0_ω, he1, rademacher_def]

lemma sysW_correctPropensity : IsCorrectPropensityModel sysW PW pModW :=
  fun m hm ↦ (sysW_propensity_eq m hm).symm

lemma sysW_propensity_lt_one (m : ℕ) (hm : m ≤ 1) :
    ∀ᵐ ω ∂(PW.restrict (sysW.overlineAZero m)), propensityCondExp sysW PW m ω < 1 := by
  filter_upwards [sysW_propensity_eq m hm] with ω hω
  rw [hω]; interval_cases m <;> dsimp only [pModW] <;> split_ifs <;> norm_num

private lemma sysW_mimickingH_eval :
    (∀ ω : ΩW, mimickingHParam sysW (linearGamma ϕW) ψWStar 1 ω = rademacher ω.2.2.2.1) ∧
    (∀ ω : ΩW, mimickingHParam sysW (linearGamma ϕW) ψWStar 2 ω =
      rademacher ω.2.2.2.1 +
        (if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -rademacher ω.2.2.2.2
         else rademacher ω.2.2.2.2)) := by
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_⟩
  · rw [mimickingHParam_def, mimickingH_eq_sum sysW _ (by omega),
      Finset.sum_range_succ, Finset.sum_range_one]
    by_cases ha0 : a0Fn ω.1 ω.2.1 = true
    · have hT0 := (sysW_initTime_eq_zero_iff ω).mpr ha0
      rw [ite_eq_left ⟨hT0, by omega⟩, ite_eq_right (by omega), add_zero]
      rw [show sysW.Y 1 ω = rademacher ω.2.2.2.1 + 2 by
        rw [sysW_Y_eq]; simp [sysW, ha0], sysW_gamma_eval]
      norm_num
    · have ha0f := Bool.eq_false_iff.mpr ha0
      have h1T : 1 ≤ sysW.initTime ω :=
        (sysW.mem_overlineAZero_iff_le_initTime (m := 1) (by omega)).mp
          ((sysW_overlineAZero_one_iff ω).mpr ha0f)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, sub_zero]
      rw [sysW_Y_eq]; simp [sysW, ha0f]
  · rw [mimickingHParam_def, mimickingH_eq_sum sysW _ (by omega),
      Finset.sum_range_succ, Finset.sum_range_one]
    by_cases ha0 : a0Fn ω.1 ω.2.1 = true
    · have hT0 := (sysW_initTime_eq_zero_iff ω).mpr ha0
      rw [ite_eq_left ⟨hT0, by omega⟩, ite_eq_right (by omega), add_zero]
      rw [show sysW.Y 2 ω = rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 4 by
        rw [sysW_Y_eq]; simp [sysW, ha0], sysW_gamma_eval]
      have ha1t : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true := by simp [a1Fn, ha0]
      rw [ite_eq_left ha1t]; norm_num; ring
    · have ha0f := Bool.eq_false_iff.mpr ha0
      by_cases ha1 : a1Step ω.2.2.2.1 ω.2.2.1 = true
      · have hT1 := (sysW_initTime_eq_one_iff ω).mpr ⟨ha0f, ha1⟩
        rw [ite_eq_right (by omega), ite_eq_left ⟨hT1, by omega⟩, zero_add]
        rw [show sysW.Y 2 ω = rademacher ω.2.2.2.1 - rademacher ω.2.2.2.2 + 3 by
          rw [sysW_Y_eq]; simp [sysW, ha0f, ha1], sysW_gamma_eval]
        have ha1t : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = true := by simp [a1Fn, ha0f, ha1]
        rw [ite_eq_left ha1t]; norm_num; ring
      · have ha1f := Bool.eq_false_iff.mpr ha1
        have hT2 := (sysW_initTime_ge_two_iff ω).mpr ⟨ha0f, ha1f⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, sub_zero]
        have ha1fn : a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 = false := by simp [a1Fn, ha0f, ha1f]
        rw [show sysW.Y 2 ω = rademacher ω.2.2.2.1 + rademacher ω.2.2.2.2 by
          rw [sysW_Y_eq]; simp [sysW, ha0f, ha1f],
          ite_eq_right (fun hy ↦ absurd (hy ▸ ha1fn) (by decide))]

private lemma sysW_e2_condExp_const {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (φ : ΩW → α)
    (hφ : ∀ l₀ r₀ r₁ e₁ e₂, φ (l₀, r₀, r₁, e₁, e₂) = φ (l₀, r₀, r₁, e₁, true))
    (E : Set ΩW)
    (hE : ∀ l₀ r₀ r₁ e₁ e₂, (l₀, r₀, r₁, e₁, e₂) ∈ E ↔ (l₀, r₀, r₁, e₁, true) ∈ E)
    (g : ΩW → ℝ) (hg : ∀ l₀ r₀ r₁ e₁ e₂, g (l₀, r₀, r₁, e₁, e₂) = g (l₀, r₀, r₁, e₁, true))
    (c : ℝ) (f : ΩW → ℝ) (hf : ∀ ω, f ω = c + g ω * rademacher ω.2.2.2.2) :
    (PW.restrict E)[f | MeasurableSpace.comap φ inferInstance] =ᵐ[PW.restrict E] fun _ ↦ c := by
  classical
  refine (condExpOn_comap_eq_fiberAvgOn E φ f).trans ?_
  refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ω hω ↦ ?_
  rw [show f = fun ω' ↦ c + g ω' * rademacher ω'.2.2.2.2 from funext hf,
    fiberAvgOn_add, fiberAvgOn_const _ _ _ hω, e2_fiber_avg_zero φ hφ E hE g hg hω, add_zero]

lemma sysW_homoscedastic_and_condCov :
    IsHomoscedastic sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) ∧
    (∀ ω : ΩW, condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 0 1 1 ω = 1) ∧
    (∀ ω : ΩW, condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 0 1 2 ω = 1) ∧
    (∀ ω : ΩW, condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 0 2 1 ω = 1) ∧
    (∀ ω : ΩW, condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 0 2 2 ω = 2) ∧
    (∀ ω ∈ sysW.overlineAZero 1,
      condCovH sysW PW (mimickingHParam sysW (linearGamma ϕW) ψWStar) 1 2 2 ω = 1) := by
  classical
  let H := mimickingHParam sysW (linearGamma ϕW) ψWStar
  have hH_lp : ∀ k ≤ 2, MemLp (H k) 2 PW := fun _ _ ↦ MemLp.of_discrete
  have hY0_int : ∀ k ≤ 2, Integrable (sysW.Y0 k) PW := fun _ _ ↦ Integrable.of_finite
  have hYm_int : ∀ m k, m < k → k ≤ 2 → Integrable (sysW.Ym m k) PW :=
    fun _ _ _ _ ↦ Integrable.of_finite
  have hH1_val := sysW_mimickingH_eval.1
  have hH2_val := sysW_mimickingH_eval.2
  have hH11 : ∀ ω : ΩW, H 1 ω * H 1 ω = 1 := fun ω ↦ by
    dsimp only [H]; rw [hH1_val ω, ← sq, rademacher_sq]
  have hH12 : ∀ ω : ΩW, H 1 ω * H 2 ω = 1 +
      (if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -rademacher ω.2.2.2.1 else rademacher ω.2.2.2.1) *
        rademacher ω.2.2.2.2 := fun ω ↦ by
    dsimp only [H]; rw [hH1_val ω, hH2_val ω]
    split_ifs <;> [nlinarith [rademacher_sq ω.2.2.2.1]; nlinarith [rademacher_sq ω.2.2.2.1]]
  have hH22 : ∀ ω : ΩW, H 2 ω * H 2 ω = 2 +
      (if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
       else 2 * rademacher ω.2.2.2.1) * rademacher ω.2.2.2.2 := fun ω ↦ by
    dsimp only [H]; rw [hH2_val ω]
    split_ifs <;>
      [nlinarith [rademacher_sq ω.2.2.2.1, rademacher_sq ω.2.2.2.2];
       nlinarith [rademacher_sq ω.2.2.2.1, rademacher_sq ω.2.2.2.2]]
  have hce0_11 : ∀ {α : Type} [MeasurableSpace α]
      (φ : ΩW → α), (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 1 ω * H 1 ω |
        MeasurableSpace.comap φ inferInstance] =ᵐ[PW.restrict (sysW.overlineAZero 0)] 1 :=
    fun φ ↦ by
      rw [show (fun ω ↦ H 1 ω * H 1 ω) = 1 from funext hH11]
      exact EventuallyEq.of_eq (condExp_const (Measurable.comap_le Measurable.of_discrete) 1)
  have h12_H0 : (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 1 ω * H 2 ω | sysW.sigmaH 0]
      =ᵐ[PW.restrict (sysW.overlineAZero 0)] fun _ ↦ 1 := by
    rw [sysW_sigmaH_zero]
    exact sysW_e2_condExp_const (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl)
      (sysW.overlineAZero 0)
      (fun _ _ _ _ _ ↦ iff_of_true (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)))
      (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -rademacher ω.2.2.2.1
        else rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 1 _ hH12
  have h12_G0 : (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 1 ω * H 2 ω | sysW.sigmaG 0]
      =ᵐ[PW.restrict (sysW.overlineAZero 0)] fun _ ↦ 1 := by
    rw [sysW_sigmaG_zero]
    exact sysW_e2_condExp_const (sysW.histL 0)
      (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true) (sysW.overlineAZero 0)
      (fun _ _ _ _ _ ↦ iff_of_true (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)))
      (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -rademacher ω.2.2.2.1
        else rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 1 _ hH12
  have h22_H0 : (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 2 ω * H 2 ω | sysW.sigmaH 0]
      =ᵐ[PW.restrict (sysW.overlineAZero 0)] fun _ ↦ 2 := by
    rw [sysW_sigmaH_zero]
    exact sysW_e2_condExp_const (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl)
      (sysW.overlineAZero 0)
      (fun _ _ _ _ _ ↦ iff_of_true (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)))
      (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
        else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hH22
  have h22_G0 : (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 2 ω * H 2 ω | sysW.sigmaG 0]
      =ᵐ[PW.restrict (sysW.overlineAZero 0)] fun _ ↦ 2 := by
    rw [sysW_sigmaG_zero]
    exact sysW_e2_condExp_const (sysW.histL 0)
      (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true) (sysW.overlineAZero 0)
      (fun _ _ _ _ _ ↦ iff_of_true (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
        (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)))
      (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
        else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hH22
  have h22_H1 : (PW.restrict (sysW.overlineAZero 1))[fun ω ↦ H 2 ω * H 2 ω | sysW.sigmaH 1]
      =ᵐ[PW.restrict (sysW.overlineAZero 1)] fun _ ↦ 2 := by
    rw [sysW_sigmaH_one]
    exact sysW_e2_condExp_const (fun ω ↦ ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (Prod.ext (histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl) rfl)
      (sysW.overlineAZero 1) (fun _ _ _ _ _ ↦ by simp only [sysW_overlineAZero_one_iff])
      (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
        else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hH22
  have h22_G1 : (PW.restrict (sysW.overlineAZero 1))[fun ω ↦ H 2 ω * H 2 ω | sysW.sigmaG 1]
      =ᵐ[PW.restrict (sysW.overlineAZero 1)] fun _ ↦ 2 := by
    rw [sysW_sigmaG_one]
    exact sysW_e2_condExp_const (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl)
      (sysW.overlineAZero 1) (fun _ _ _ _ _ ↦ by simp only [sysW_overlineAZero_one_iff])
      (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
        else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hH22
  have hHH : IsHomoscedastic sysW PW H := by
    rw [isHomoscedastic_iff_condExp_mul_eq sysW sysW_consistent sysW_nuc sysW_correctSNMM
      (fun m _ k ↦ by change Measurable fun hl ↦ ⟪ψWStar, ϕW m k hl⟫_ℝ
                      simp only [ϕW]; exact measurable_const)
      hY0_int hYm_int hH_lp]
    intro m hm k hmk hk s hms hs
    interval_cases m <;> interval_cases k <;> interval_cases s
    · rw [sysW_sigmaH_zero, sysW_sigmaG_zero]
      exact (hce0_11 _).trans (hce0_11 _).symm
    · exact h12_H0.trans h12_G0.symm
    · have hcomm : (fun ω ↦ H 2 ω * H 1 ω) = fun ω ↦ H 1 ω * H 2 ω :=
        funext fun ω ↦ mul_comm _ _
      rw [hcomm]; exact h12_H0.trans h12_G0.symm
    · exact h22_H0.trans h22_G0.symm
    · exact h22_H1.trans h22_G1.symm
  have hE0_1 : (PW.restrict (sysW.overlineAZero 0))[H 1 | sysW.sigmaG 0]
      =ᵐ[PW.restrict (sysW.overlineAZero 0)] 0 := by
    rw [sysW_sigmaG_zero]
    refine (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 0) (sysW.histL 0) (H 1)).trans ?_
    refine Eventually.of_forall fun ω ↦ ?_
    have huniv : sysW.overlineAZero 0 = Set.univ :=
      Set.eq_univ_of_forall fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
    rw [huniv, show H 1 = fun ω' ↦ rademacher ω'.2.2.2.1 from funext hH1_val]
    have he : fiberAvgOn Set.univ (sysW.histL 0) (fun ω' ↦ rademacher ω'.2.2.2.1) ω =
        (∑ e₁ : Bool, ∑ _e₂ : Bool, rademacher e₁) / 4 :=
      e1_e2_fiber_pullout (sysW.histL 0)
        (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e1_e2 l₀ r₀ r₁ e₁ e₂ false false)
        (fun e₁ _ ↦ rademacher e₁) ω
    have hs : ∑ e₁ : Bool, ∑ _e₂ : Bool, rademacher e₁ = 0 := by
      simp [rademacher]
    rw [he, hs, zero_div]; rfl
  have hE0_2 : (PW.restrict (sysW.overlineAZero 0))[H 2 | sysW.sigmaG 0]
      =ᵐ[PW.restrict (sysW.overlineAZero 0)] 0 := by
    rw [sysW_sigmaG_zero]
    refine (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 0) (sysW.histL 0) (H 2)).trans ?_
    have huniv : sysW.overlineAZero 0 = Set.univ :=
      Set.eq_univ_of_forall fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _)
    refine Eventually.of_forall fun ω ↦ ?_
    rw [huniv, show H 2 = fun ω' ↦ H 1 ω' +
        (if a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1 then (-1 : ℝ) else 1) * rademacher ω'.2.2.2.2 from
      funext fun ω' ↦ by dsimp only [H]; rw [hH1_val ω', hH2_val ω']; split_ifs <;> ring,
      fiberAvgOn_add]
    have h1_z : fiberAvgOn Set.univ (sysW.histL 0) (H 1) ω = 0 := by
      rw [show H 1 = fun ω' ↦ rademacher ω'.2.2.2.1 from funext hH1_val]
      have he : fiberAvgOn Set.univ (sysW.histL 0) (fun ω' ↦ rademacher ω'.2.2.2.1) ω =
          (∑ e₁ : Bool, ∑ _e₂ : Bool, rademacher e₁) / 4 :=
        e1_e2_fiber_pullout (sysW.histL 0)
          (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e1_e2 l₀ r₀ r₁ e₁ e₂ false false)
          (fun e₁ _ ↦ rademacher e₁) ω
      have hs : ∑ e₁ : Bool, ∑ _e₂ : Bool, rademacher e₁ = 0 := by
        simp [rademacher]
      rw [he, hs, zero_div]
    rw [h1_z, zero_add]
    exact e2_fiber_avg_zero (sysW.histL 0)
      (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true) Set.univ
      (fun _ _ _ _ _ ↦ Iff.rfl)
      (fun ω' ↦ if a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1 then (-1 : ℝ) else 1)
      (fun _ _ _ _ _ ↦ rfl) (Set.mem_univ ω)
  have hE1_2 : (PW.restrict (sysW.overlineAZero 1))[H 2 | sysW.sigmaG 1]
      =ᵐ[PW.restrict (sysW.overlineAZero 1)] fun ω ↦ rademacher ω.2.2.2.1 := by
    rw [sysW_sigmaG_one]
    refine (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero 1)
      (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω)) (H 2)).trans ?_
    refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ω hω ↦ ?_
    rw [show H 2 = fun ω' ↦ rademacher ω'.2.2.2.1 +
        (if a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1 then (-1 : ℝ) else 1) * rademacher ω'.2.2.2.2 from
      funext fun ω' ↦ by dsimp only [H]; rw [hH2_val ω']; split_ifs <;> ring, fiberAvgOn_add]
    have he1_eq : fiberAvgOn (sysW.overlineAZero 1) (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω))
        (fun ω' ↦ rademacher ω'.2.2.2.1) ω = rademacher ω.2.2.2.1 := by
      rw [fiberAvgOn_eq_sum_filter]
      have hnum : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧
          (sysW.histL 1 ω', sysW.A 0 ω') = (sysW.histL 1 ω, sysW.A 0 ω)
          then rademacher ω'.2.2.2.1 else 0) =
          rademacher ω.2.2.2.1 * ∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧
            (sysW.histL 1 ω', sysW.A 0 ω') = (sysW.histL 1 ω, sysW.A 0 ω)
          then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        split_ifs with h
        · rw [((histL_one_and_A0_eq_iff ω ω').mp h.2).2.2]; ring
        · ring
      have hden0 : (∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧
          (sysW.histL 1 ω', sysW.A 0 ω') = (sysW.histL 1 ω, sysW.A 0 ω)
          then (1 : ℝ) else 0) ≠ 0 := by
        have hpos : 0 < ∑ ω' : ΩW, if ω' ∈ sysW.overlineAZero 1 ∧
            (sysW.histL 1 ω', sysW.A 0 ω') = (sysW.histL 1 ω, sysW.A 0 ω)
            then (1 : ℝ) else 0 :=
          Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
            ⟨ω, Finset.mem_univ _, by simp [hω]⟩
        exact hpos.ne'
      rw [hnum, mul_div_cancel_right₀ _ hden0]
    rw [he1_eq, e2_fiber_avg_zero (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω))
      (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl)
      (sysW.overlineAZero 1) (fun _ _ _ _ _ ↦ by simp only [sysW_overlineAZero_one_iff])
      (fun ω' ↦ if a1Fn ω'.1 ω'.2.1 ω'.2.2.1 ω'.2.2.2.1 then (-1 : ℝ) else 1)
      (fun _ _ _ _ _ ↦ rfl) hω, add_zero]
  have hcov0 : ∀ (k s : ℕ), 0 < k → k ≤ 2 → 0 < s → s ≤ 2 →
      condCovH sysW PW H 0 k s =ᵐ[PW.restrict (sysW.overlineAZero 0)]
        (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H k ω * H s ω | sysW.sigmaG 0] -
        (PW.restrict (sysW.overlineAZero 0))[H k | sysW.sigmaG 0] *
        (PW.restrict (sysW.overlineAZero 0))[H s | sysW.sigmaG 0] := fun k s hk1 hk2 hs1 hs2 ↦ by
    refine (condCovH_ae_eq_condCov_sigmaG sysW ((hH_lp _ hk2).restrict _)
      ((hH_lp _ hs2).restrict _)).trans ?_
    exact condCov_ae_eq_condExp_mul_sub_mul_condExp (sysW.sigmaG_le 0)
      ((hH_lp _ hk2).restrict _) ((hH_lp _ hs2).restrict _)
  have hcov0_11 : condCovH sysW PW H 0 1 1 =ᵐ[PW.restrict (sysW.overlineAZero 0)] 1 := by
    filter_upwards [hcov0 1 1 (by omega) (by omega) (by omega) (by omega),
      hce0_11 (sysW.histL 0), hE0_1] with ω hc hm1 h1
    change _ = (PW.restrict (sysW.overlineAZero 0))[H 1 * H 1 | sysW.sigmaG 0] ω - _ at hc
    rw [← sysW_sigmaG_zero] at hm1
    change (PW.restrict (sysW.overlineAZero 0))[H 1 * H 1 | sysW.sigmaG 0] ω = 1 at hm1
    simp only [Pi.mul_apply] at hc
    rw [hc, hm1, h1]; norm_num
  have hcov0_12 : condCovH sysW PW H 0 1 2 =ᵐ[PW.restrict (sysW.overlineAZero 0)] 1 := by
    filter_upwards [hcov0 1 2 (by omega) (by omega) (by omega) (by omega),
      h12_G0, hE0_1, hE0_2] with ω hc hm12 h1 h2
    simp only [Pi.sub_apply, Pi.mul_apply] at hc
    change condCovH sysW PW H 0 1 2 ω =
      (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 1 ω * H 2 ω | sysW.sigmaG 0] ω - _ at hc
    rw [hc, hm12, h1, h2]; norm_num
  have hcov0_22 : condCovH sysW PW H 0 2 2 =ᵐ[PW.restrict (sysW.overlineAZero 0)] 2 := by
    filter_upwards [hcov0 2 2 (by omega) (by omega) (by omega) (by omega),
      h22_G0, hE0_2] with ω hc hm22 h2
    simp only [Pi.sub_apply, Pi.mul_apply] at hc
    change condCovH sysW PW H 0 2 2 ω =
      (PW.restrict (sysW.overlineAZero 0))[fun ω ↦ H 2 ω * H 2 ω | sysW.sigmaG 0] ω - _ at hc
    rw [hc, hm22, h2]; norm_num
  have hcov1_22 : condCovH sysW PW H 1 2 2 =ᵐ[PW.restrict (sysW.overlineAZero 1)] 1 := by
    have hcov1 := (condCovH_ae_eq_condCov_sigmaG sysW (m := 1) ((hH_lp 2 le_rfl).restrict _)
      ((hH_lp 2 le_rfl).restrict _)).trans
      (condCov_ae_eq_condExp_mul_sub_mul_condExp (sysW.sigmaG_le 1)
        ((hH_lp 2 le_rfl).restrict _) ((hH_lp 2 le_rfl).restrict _))
    filter_upwards [hcov1, h22_G1, hE1_2] with ω hc hm22 h2
    simp only [Pi.sub_apply, Pi.mul_apply] at hc
    change condCovH sysW PW H 1 2 2 ω =
      (PW.restrict (sysW.overlineAZero 1))[fun ω ↦ H 2 ω * H 2 ω | sysW.sigmaG 1] ω - _ at hc
    rw [hc, hm22, h2, ← sq, rademacher_sq]; norm_num
  have h011 := ae_iff_forall_uniformFinMeasure.mp hcov0_11
  have h012 := ae_iff_forall_uniformFinMeasure.mp hcov0_12
  have h022 := ae_iff_forall_uniformFinMeasure.mp hcov0_22
  have h122 := ae_iff_forall_uniformFinMeasure.mp hcov1_22
  refine ⟨hHH, fun ω ↦ h011 ω (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)),
    fun ω ↦ h012 ω (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)),
    fun ω ↦ ?_,
    fun ω ↦ h022 ω (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)),
    fun ω hω ↦ h122 ω hω⟩
  rw [condCovH_def, condCov_comm, ← condCovH_def]
  exact h012 ω (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))

lemma sysW_gammaCovMatrix_posDef :
    ∀ m ≤ 1, ∃ ε > 0, ∀ᵐ ω ∂(PW.restrict (sysW.overlineAZero m)),
      ∀ v : Fin (2 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sysW PW
        (mimickingHParam sysW (linearGamma ϕW) ψWStar) m (sysW.histL m ω) *ᵥ v := by
  intro m hm
  have hc := sysW_homoscedastic_and_condCov
  interval_cases m
  · refine ⟨(1 / 4 : ℝ), by norm_num, Eventually.of_forall fun ω v ↦ ?_⟩
    have hmat : gammaCovMatrix sysW PW
        (mimickingHParam sysW (linearGamma ϕW) ψWStar) 0 (sysW.histL 0 ω) = !![1, 1; 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gammaCovMatrix_eq_condCovH, hc.2.1 ω, hc.2.2.1 ω, hc.2.2.2.1 ω, hc.2.2.2.2.1 ω]
    rw [hmat]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    nlinarith [sq_nonneg (v 0 + 2 * v (Fin.succ 0)), sq_nonneg (v (Fin.succ 0))]
  · refine ⟨(1 : ℝ), by norm_num,
        ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ω hω v ↦ ?_⟩
    have hmat : gammaCovMatrix sysW PW
        (mimickingHParam sysW (linearGamma ϕW) ψWStar) 1 (sysW.histL 1 ω) = !![1] := by
      ext i j; fin_cases i; fin_cases j
      simp [gammaCovMatrix_eq_condCovH, hc.2.2.2.2.2 ω hω]
    rw [hmat]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply,
      Matrix.cons_val_zero]
    linarith

lemma sysW_toEndOfStudy_hypotheses :
    IsConsistentYend sysW.toEndOfStudy ∧
    IsNoUnmeasuredConfoundingYend sysW.toEndOfStudy PW ∧
    IsCorrectSNMMModelYend sysW.toEndOfStudy PW
      (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar ∧
    IsCorrectPropensityModelYend sysW.toEndOfStudy PW pModW ∧
    IsHomoscedasticYend sysW.toEndOfStudy PW
      (mimickingHYendParam sysW.toEndOfStudy (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar) := by
  refine ⟨sysW_consistent.toEndOfStudy, sysW_nuc.toEndOfStudy, sysW_correctSNMM.toEndOfStudy,
    sysW_correctPropensity.toEndOfStudy, ?_⟩
  rw [isHomoscedasticYend_iff_condExp_sq_eq sysW.toEndOfStudy sysW_consistent.toEndOfStudy
    sysW_nuc.toEndOfStudy sysW_correctSNMM.toEndOfStudy
    (fun m _ ↦ by change Measurable fun hl ↦ ⟪ψWStar, ϕW m 2 hl⟫_ℝ
                  simp only [ϕW]; exact measurable_const)
    Integrable.of_finite (fun _ _ ↦ Integrable.of_finite) MemLp.of_discrete]
  intro m hm
  have hH2 := sysW_mimickingH_eval.2
  have hsq : ∀ ω : ΩW, mimickingHYendParam sysW.toEndOfStudy
      (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar ω ^ 2 = 2 +
      (if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
       else 2 * rademacher ω.2.2.2.1) * rademacher ω.2.2.2.2 := fun ω ↦ by
    change mimickingHParam sysW (linearGamma ϕW) ψWStar 2 ω ^ 2 = _
    rw [hH2 ω]
    split_ifs <;>
      [nlinarith [rademacher_sq ω.2.2.2.1, rademacher_sq ω.2.2.2.2];
       nlinarith [rademacher_sq ω.2.2.2.1, rademacher_sq ω.2.2.2.2]]
  interval_cases m
  · have hL : (PW.restrict (sysW.toEndOfStudy.overlineAZero 0))[
        fun ω ↦ mimickingHYendParam sysW.toEndOfStudy
          (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar ω ^ 2 |
        sysW.toEndOfStudy.sigmaL 0 ⊔
          MeasurableSpace.comap (sysW.toEndOfStudy.A 0) inferInstance]
        =ᵐ[PW.restrict (sysW.toEndOfStudy.overlineAZero 0)] fun _ ↦ 2 := by
      rw [show sysW.toEndOfStudy.sigmaL 0 ⊔
          MeasurableSpace.comap (sysW.toEndOfStudy.A 0) inferInstance =
          MeasurableSpace.comap (fun ω ↦ (sysW.toEndOfStudy.histL 0 ω, sysW.toEndOfStudy.A 0 ω))
            inferInstance from (comap_pair_bool _ _).symm]
      exact sysW_e2_condExp_const _
        (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl)
        (sysW.toEndOfStudy.overlineAZero 0)
        (fun _ _ _ _ _ ↦ iff_of_true (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
          (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)))
        (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
          else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hsq
    have hR : (PW.restrict (sysW.toEndOfStudy.overlineAZero 0))[
        fun ω ↦ mimickingHYendParam sysW.toEndOfStudy
          (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar ω ^ 2 |
        sysW.toEndOfStudy.sigmaL 0]
        =ᵐ[PW.restrict (sysW.toEndOfStudy.overlineAZero 0)] fun _ ↦ 2 :=
      sysW_e2_condExp_const (sysW.toEndOfStudy.histL 0)
        (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_zero_indep_e2 l₀ r₀ r₁ e₁ e₂ true)
        (sysW.toEndOfStudy.overlineAZero 0)
        (fun _ _ _ _ _ ↦ iff_of_true (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
          (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)))
        (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
          else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hsq
    exact hL.trans hR.symm
  · have hmem : ∀ ω : ΩW, ω ∈ sysW.toEndOfStudy.overlineAZero 1 ↔ a0Fn ω.1 ω.2.1 = false :=
      sysW_overlineAZero_one_iff
    have hL : (PW.restrict (sysW.toEndOfStudy.overlineAZero 1))[
        fun ω ↦ mimickingHYendParam sysW.toEndOfStudy
          (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar ω ^ 2 |
        sysW.toEndOfStudy.sigmaL 1 ⊔
          MeasurableSpace.comap (sysW.toEndOfStudy.A 1) inferInstance]
        =ᵐ[PW.restrict (sysW.toEndOfStudy.overlineAZero 1)] fun _ ↦ 2 := by
      rw [show sysW.toEndOfStudy.sigmaL 1 ⊔
          MeasurableSpace.comap (sysW.toEndOfStudy.A 1) inferInstance =
          MeasurableSpace.comap (fun ω ↦ (sysW.toEndOfStudy.histL 1 ω, sysW.toEndOfStudy.A 1 ω))
            inferInstance from (comap_pair_bool _ _).symm]
      exact sysW_e2_condExp_const _
        (fun l₀ r₀ r₁ e₁ e₂ ↦ Prod.ext (histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ true) rfl)
        (sysW.toEndOfStudy.overlineAZero 1) (fun _ _ _ _ _ ↦ by simp only [hmem])
        (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
          else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hsq
    have hR : (PW.restrict (sysW.toEndOfStudy.overlineAZero 1))[
        fun ω ↦ mimickingHYendParam sysW.toEndOfStudy
          (fun ψ m hl ↦ linearGamma ϕW ψ m 2 hl) ψWStar ω ^ 2 |
        sysW.toEndOfStudy.sigmaL 1]
        =ᵐ[PW.restrict (sysW.toEndOfStudy.overlineAZero 1)] fun _ ↦ 2 :=
      sysW_e2_condExp_const (sysW.toEndOfStudy.histL 1)
        (fun l₀ r₀ r₁ e₁ e₂ ↦ histL_one_indep_e2 l₀ r₀ r₁ e₁ e₂ true)
        (sysW.toEndOfStudy.overlineAZero 1) (fun _ _ _ _ _ ↦ by simp only [hmem])
        (fun ω ↦ if a1Fn ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 then -2 * rademacher ω.2.2.2.1
          else 2 * rademacher ω.2.2.2.1) (fun _ _ _ _ _ ↦ rfl) 2 _ hsq
    exact hL.trans hR.symm

end WitnessProperties

end Papers.arxiv_2106_12677

end
