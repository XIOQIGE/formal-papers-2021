module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2104_10837.ContinuumOperator
public import Papers.arxiv_2104_10837.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Bernstein

/-!
# Sample Space, Bernoulli Labels, and Moment Concentration Helpers

Product sample space `SampleSpace d N` on $\Omega \times \mathrm{Bool}$, local ball density and
count observables, and reusable Bernstein / kernel-moment concentration helpers for
`arXiv:2104.10837v1` (Appendix A).

## Main declarations

* `Papers.arxiv_2104_10837.bernoulliMeasure`,
  `Papers.arxiv_2104_10837.isProbabilityMeasure_bernoulliMeasure`:
  Bernoulli label distribution on `Bool`.
* `Papers.arxiv_2104_10837.SampleSpace`, `Papers.arxiv_2104_10837.sampleMeasure`,
  `Papers.arxiv_2104_10837.isProbabilityMeasure_sampleMeasure`,
  `Papers.arxiv_2104_10837.samplePoints`, `Papers.arxiv_2104_10837.sampleLabels`:
  product sample space, law, point projections, and labeled index finset.
* `Papers.arxiv_2104_10837.ballDensityVolume`, `Papers.arxiv_2104_10837.ballSubsetCount`:
  continuum local density-weighted ball volume and empirical neighbor counts.
* `Papers.arxiv_2104_10837.exists_badSet_abs_sum_sub_le`,
  `Papers.arxiv_2104_10837.exists_goodSet_moment_const`,
  `Papers.arxiv_2104_10837.exists_goodSet_kernel_weight`:
  uniform-in-node Bernstein concentration tools across i.i.d. geometric graph samples.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.10837v1`), Appendix A
(`\label{Appendix:proof}`): probabilistic setup and Bernstein moment concentration machinery.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Product Sample Space, Bernoulli Measure, and Ball Counts -/

section SampleSpaceSection

/-- Bernoulli probability measure on `Bool` assigning probability `α` to `true` and `1 - α` to
`false`. -/
def bernoulliMeasure (α : ℝ) : MeasureTheory.Measure Bool :=
  ENNReal.ofReal α • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - α) • MeasureTheory.Measure.dirac false

lemma bernoulliMeasure_def (α : ℝ) :
    bernoulliMeasure α =
      ENNReal.ofReal α • MeasureTheory.Measure.dirac true +
        ENNReal.ofReal (1 - α) • MeasureTheory.Measure.dirac false := rfl

@[simp, grind =]
lemma bernoulliMeasure_singleton_true (α : ℝ) :
    bernoulliMeasure α {true} = ENNReal.ofReal α := by
  simp [bernoulliMeasure_def]

@[simp, grind =]
lemma bernoulliMeasure_singleton_false (α : ℝ) :
    bernoulliMeasure α {false} = ENNReal.ofReal (1 - α) := by
  simp [bernoulliMeasure_def]

lemma bernoulliMeasure_real_singleton_true {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliMeasure α).real {true} = α := by
  rw [measureReal_def, bernoulliMeasure_singleton_true, ENNReal.toReal_ofReal hα.1]

theorem isProbabilityMeasure_bernoulliMeasure {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (bernoulliMeasure α) := by
  refine ⟨?_⟩
  have h1 : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
  rw [h1, measure_union hdisj (MeasurableSet.of_discrete), bernoulliMeasure_singleton_true,
    bernoulliMeasure_singleton_false, ← ENNReal.ofReal_add hα.1 (sub_nonneg.mpr hα.2)]
  simp

/-- Product sample space of $N$ feature-label pairs in $\mathbb{R}^d \times \mathrm{Bool}$. -/
abbrev SampleSpace (d N : ℕ) : Type := Fin N → EuclideanSpace ℝ (Fin d) × Bool

/-- Product probability measure on `SampleSpace d N` drawing i.i.d. feature vectors from `μ`
and independent label indicators from `bernoulliMeasure α`. -/
def sampleMeasure {d : ℕ} (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (N : ℕ) : MeasureTheory.Measure (SampleSpace d N) :=
  MeasureTheory.Measure.pi fun _ : Fin N ↦ μ.prod (bernoulliMeasure α)

lemma sampleMeasure_def {d : ℕ} (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (N : ℕ) :
    sampleMeasure μ α N =
      MeasureTheory.Measure.pi fun _ : Fin N ↦ μ.prod (bernoulliMeasure α) := rfl

theorem isProbabilityMeasure_sampleMeasure {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    MeasureTheory.IsProbabilityMeasure (sampleMeasure μ α N) := by
  have : MeasureTheory.IsProbabilityMeasure (bernoulliMeasure α) :=
    isProbabilityMeasure_bernoulliMeasure hα
  rw [sampleMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Feature vectors extracted from a sample `ω : SampleSpace d N`. -/
def samplePoints {d N : ℕ} (ω : SampleSpace d N) : Fin N → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (ω i).1

lemma samplePoints_def {d N : ℕ} (ω : SampleSpace d N) :
    samplePoints ω = fun i ↦ (ω i).1 := rfl

@[simp, grind =]
lemma samplePoints_apply {d N : ℕ} (ω : SampleSpace d N) (i : Fin N) :
    samplePoints ω i = (ω i).1 := rfl

/-- Labeled index finset extracted from a sample `ω : SampleSpace d N`. -/
def sampleLabels {d N : ℕ} (ω : SampleSpace d N) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ (ω i).2 = true

lemma sampleLabels_def {d N : ℕ} (ω : SampleSpace d N) :
    sampleLabels ω = Finset.univ.filter fun i ↦ (ω i).2 = true := rfl

@[simp, grind =]
lemma mem_sampleLabels {d N : ℕ} (ω : SampleSpace d N) (i : Fin N) :
    i ∈ sampleLabels ω ↔ (ω i).2 = true := by
  simp [sampleLabels_def]

/-- Local density-weighted ball volume $C_\tau(x) = \rho(x)\,\mathrm{Vol}(B(x,\tau)\cap\Omega)$.
-/
def ballDensityVolume {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ x * MeasureTheory.volume.real (Metric.ball x τ ∩ Ω)

lemma ballDensityVolume_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballDensityVolume Ω ρ τ x = ρ x * MeasureTheory.volume.real (Metric.ball x τ ∩ Ω) := rfl

@[simp, grind =]
lemma ballDensityVolume_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballDensityVolume Ω ρ τ x = ρ x * MeasureTheory.volume.real (Metric.ball x τ ∩ Ω) := rfl

/-- Number of indices $j \in A$ with $\mathrm{dist}(x_i, x_j) \le \tau$. -/
def ballSubsetCount {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Finset (Fin N)) (τ : ℝ) (i : Fin N) : ℕ :=
  (A.filter fun j ↦ dist (x i) (x j) ≤ τ).card

lemma ballSubsetCount_def {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Finset (Fin N)) (τ : ℝ) (i : Fin N) :
    ballSubsetCount x A τ i = (A.filter fun j ↦ dist (x i) (x j) ≤ τ).card := rfl

@[simp, grind =]
lemma ballSubsetCount_apply {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (A : Finset (Fin N)) (τ : ℝ) (i : Fin N) :
    ballSubsetCount x A τ i = (A.filter fun j ↦ dist (x i) (x j) ≤ τ).card := rfl

end SampleSpaceSection

/-! ### 2. Measurability, Conditioning, and General Bernstein Helper -/


section Helpers

lemma measurable_samplePoints_apply {d N : ℕ} (i : Fin N) :
    Measurable fun ω : SampleSpace d N ↦ samplePoints ω i :=
  continuous_fst.measurable.comp (measurable_pi_apply i)

lemma measurable_samplePoints {d N : ℕ} :
    Measurable (samplePoints (d := d) (N := N)) :=
  measurable_pi_iff.mpr measurable_samplePoints_apply

lemma measurePreserving_samplePoints {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (samplePoints (d := d) (N := N)) (sampleMeasure μ α N)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  have : IsProbabilityMeasure (bernoulliMeasure α) := isProbabilityMeasure_bernoulliMeasure hα
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_fst

lemma ae_samplePoints_mem {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    [IsProbabilityMeasure (densityMeasure Ω ρ)] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(sampleMeasure (densityMeasure Ω ρ) α N), ∀ i : Fin N, samplePoints ω i ∈ Ω := by
  have : IsProbabilityMeasure (bernoulliMeasure α) := isProbabilityMeasure_bernoulliMeasure hα
  rw [ae_all_iff]
  intro i
  have hmp_eval := MeasureTheory.measurePreserving_eval
    (fun _ : Fin N ↦ (densityMeasure Ω ρ).prod (bernoulliMeasure α)) i
  have hmp : MeasurePreserving (fun ω : SampleSpace d N ↦ samplePoints ω i)
      (sampleMeasure (densityMeasure Ω ρ) α N) (densityMeasure Ω ρ) :=
    measurePreserving_fst.comp hmp_eval
  exact hmp.quasiMeasurePreserving.ae (ae_mem_of_densityMeasure hΩ.measurableSet ρ)

lemma ae_sampleLabels_empty_of_zero {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(sampleMeasure μ 0 N), sampleLabels ω = ∅ := by
  have : IsProbabilityMeasure (bernoulliMeasure 0) :=
    isProbabilityMeasure_bernoulliMeasure ⟨le_rfl, zero_le_one⟩
  have hfalse : ∀ i : Fin N, ∀ᵐ ω ∂(sampleMeasure μ 0 N), (ω i).2 ≠ true := fun i ↦ by
    have hmp_eval := MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ μ.prod (bernoulliMeasure 0)) i
    have hmp : MeasurePreserving (fun ω : SampleSpace d N ↦ (ω i).2)
        (sampleMeasure μ 0 N) (bernoulliMeasure 0) :=
      measurePreserving_snd.comp hmp_eval
    refine hmp.quasiMeasurePreserving.ae (p := fun b : Bool ↦ b ≠ true) ?_
    rw [ae_iff]
    simp
  rw [← ae_all_iff] at hfalse
  filter_upwards [hfalse] with ω hω
  ext i
  simp [hω i]

lemma ae_sampleLabels_univ_of_one {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(sampleMeasure μ 1 N), sampleLabels ω = Finset.univ := by
  have : IsProbabilityMeasure (bernoulliMeasure 1) :=
    isProbabilityMeasure_bernoulliMeasure ⟨zero_le_one, le_rfl⟩
  have htrue : ∀ i : Fin N, ∀ᵐ ω ∂(sampleMeasure μ 1 N), (ω i).2 = true := fun i ↦ by
    have hmp_eval := MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ μ.prod (bernoulliMeasure 1)) i
    have hmp : MeasurePreserving (fun ω : SampleSpace d N ↦ (ω i).2)
        (sampleMeasure μ 1 N) (bernoulliMeasure 1) :=
      measurePreserving_snd.comp hmp_eval
    refine hmp.quasiMeasurePreserving.ae (p := fun b : Bool ↦ b = true) ?_
    rw [ae_iff]
    have hset : {b : Bool | ¬ b = true} = {false} := by ext b; cases b <;> simp
    rw [hset, bernoulliMeasure_singleton_false]
    simp
  rw [← ae_all_iff] at htrue
  filter_upwards [htrue] with ω hω
  ext i
  simp [hω i]

lemma measurable_indicator_of_continuousOn {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) :
    Measurable (Ω.indicator f) := by
  classical
  have hpc : Ω.indicator f = Ω.piecewise f 0 := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hpc]
  exact hf.measurable_piecewise continuous_zero.continuousOn hΩ

lemma integral_densityMeasure_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y ∂(densityMeasure Ω ρ) = ∫ y in Ω, f y * ρ y := by
  have hind_meas : Measurable (Ω.indicator ρ) :=
    measurable_indicator_of_continuousOn hΩ.measurableSet hρ.contDiffOn.continuousOn
  have hdens : ∫ y, f y ∂(densityMeasure Ω ρ) = ∫ y, (Ω.indicator ρ y) * f y := by
    rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (f := fun y ↦ ENNReal.ofReal (Ω.indicator ρ y))
      (ENNReal.measurable_ofReal.comp hind_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ Ω.indicator ρ y := Set.indicator_nonneg (fun _ hy ↦ hρ.nonneg hy) y
    simp [smul_eq_mul, ENNReal.toReal_ofReal hnn]
  rw [hdens, ← integral_indicator hΩ.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ Ω
  · simp [hy, mul_comm]
  · simp [hy]

lemma integral_sub_integral_sq_le {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {X : α → ℝ}
    (hX_meas : Measurable X) {M : ℝ} (hX_bd : ∀ x, |X x| ≤ M) :
    ∫ x, (X x - ∫ y, X y ∂Q) ^ 2 ∂Q ≤ ∫ x, X x ^ 2 ∂Q := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure Q
  let m : ℝ := ∫ y, X y ∂Q
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hX_bd x₀)
  have hX_int : Integrable X Q :=
    Integrable.of_mem_Icc (-M) M hX_meas.aemeasurable
      (ae_of_all _ fun x ↦ abs_le.mp (hX_bd x))
  have hX2_int : Integrable (fun x ↦ X x ^ 2) Q :=
    Integrable.of_mem_Icc 0 (M ^ 2) (hX_meas.pow_const 2).aemeasurable
      (ae_of_all _ fun x ↦ ⟨sq_nonneg _,
        (sq_le_sq₀ (abs_nonneg _) hM0).mpr (hX_bd x) |>.trans_eq' (sq_abs (X x))⟩)
  have h2m_int : Integrable (fun x ↦ 2 * m * X x) Q := hX_int.const_mul (2 * m)
  have hsq : (fun x ↦ (X x - m) ^ 2) = fun x ↦ (X x ^ 2 - 2 * m * X x) + m ^ 2 := by
    ext x; ring
  rw [hsq, integral_add (f := fun x ↦ X x ^ 2 - 2 * m * X x) (g := fun _ ↦ m ^ 2)
      (hX2_int.sub h2m_int) (integrable_const _),
    integral_sub (f := fun x ↦ X x ^ 2) (g := fun x ↦ 2 * m * X x) hX2_int h2m_int,
    integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change ∫ x, X x ^ 2 ∂Q - 2 * m * m + m ^ 2 ≤ ∫ x, X x ^ 2 ∂Q
  nlinarith [sq_nonneg m]

private lemma measureReal_pi_abs_sum_sub_ge_le {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure Bool) [IsProbabilityMeasure ν]
    (i₀ : Fin N)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × Bool) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    {t : EuclideanSpace ℝ (Fin d) → ℝ} (ht_meas : Measurable t)
    {B V D q : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hq : 0 ≤ q)
    (hbd : ∀ x₀ ∈ S, ∀ z, |g x₀ z - ∫ w, g x₀ w ∂(μ.prod ν)| ≤ B)
    (hvar : ∀ x₀ ∈ S, ∫ z, (g x₀ z - ∫ w, g x₀ w ∂(μ.prod ν)) ^ 2 ∂(μ.prod ν) ≤ V)
    (hdiag : ∀ x₀ ∈ S, ∀ b₀ : Bool, |g x₀ (x₀, b₀) - ∫ w, g x₀ w ∂(μ.prod ν)| ≤ D)
    (ht_lo : ∀ x₀ ∈ S, 2 * D ≤ t x₀)
    (hq_bd : ∀ x₀ ∈ S, q ≤ (t x₀ / 2) ^ 2 / (2 * ((N : ℝ) * V + B * (t x₀ / 2) / 3))) :
    (Measure.pi fun _ : Fin N ↦ μ.prod ν).real
      {ω | (ω i₀).1 ∈ S ∧
        t (ω i₀).1 ≤ |∑ j : Fin N, (g (ω i₀).1 (ω j) - ∫ w, g (ω i₀).1 w ∂(μ.prod ν))|} ≤
      2 * Real.exp (-q) := by
  let P : Measure (SampleSpace d N) := Measure.pi fun _ : Fin N ↦ μ.prod ν
  let Q : Measure ({j : Fin N // j ≠ i₀} → EuclideanSpace ℝ (Fin d) × Bool) :=
    Measure.pi fun _ : {j : Fin N // j ≠ i₀} ↦ μ.prod ν
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x₀ ↦ ∫ w, g x₀ w ∂(μ.prod ν)
  have hm_meas : Measurable m := hg_meas.stronglyMeasurable.integral_prod_right.measurable
  have hdiag_meas : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Bool) ×
      ({j : Fin N // j ≠ i₀} → EuclideanSpace ℝ (Fin d) × Bool) ↦ p.1.1 :=
    continuous_fst.measurable.comp measurable_fst
  have hsum_split_meas : Measurable fun p : (EuclideanSpace ℝ (Fin d) × Bool) ×
      ({j : Fin N // j ≠ i₀} → EuclideanSpace ℝ (Fin d) × Bool) ↦
      |∑ j : {j : Fin N // j ≠ i₀}, (g p.1.1 (p.2 j) - m p.1.1)| := by
    refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact (hg_meas.comp (hdiag_meas.prodMk ((measurable_pi_apply j).comp measurable_snd))).sub
      (hm_meas.comp hdiag_meas)
  let B_split : Set ((EuclideanSpace ℝ (Fin d) × Bool) ×
      ({j : Fin N // j ≠ i₀} → EuclideanSpace ℝ (Fin d) × Bool)) :=
    {p | p.1.1 ∈ S ∧ t p.1.1 / 2 ≤ |∑ j : {j : Fin N // j ≠ i₀}, (g p.1.1 (p.2 j) - m p.1.1)|}
  have hB_split_meas : MeasurableSet B_split :=
    (hS_meas.preimage hdiag_meas).inter
      (measurableSet_le ((ht_meas.comp hdiag_meas).div_const 2) hsum_split_meas)
  let B_bad : Set (SampleSpace d N) :=
    (Equiv.piSplitAt i₀ fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d) × Bool) ⁻¹' B_split
  have hsub : {ω : SampleSpace d N | (ω i₀).1 ∈ S ∧
      t (ω i₀).1 ≤ |∑ j : Fin N, (g (ω i₀).1 (ω j) - m (ω i₀).1)|} ⊆ B_bad := by
    intro ω ⟨hx₀, hge⟩
    refine ⟨hx₀, ?_⟩
    have hsplit_sum : ∑ j : Fin N, (g (ω i₀).1 (ω j) - m (ω i₀).1) =
        (g (ω i₀).1 (ω i₀) - m (ω i₀).1) +
          ∑ j : {j : Fin N // j ≠ i₀}, (g (ω i₀).1 (ω j.1) - m (ω i₀).1) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g (ω i₀).1 (ω j) - m (ω i₀).1)
        (Finset.mem_univ i₀)]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ ⟨j, fun h ↦ by simp_all⟩)
        (fun j _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have htri := abs_add_le (g (ω i₀).1 (ω i₀) - m (ω i₀).1)
      (∑ j : {j : Fin N // j ≠ i₀}, (g (ω i₀).1 (ω j.1) - m (ω i₀).1))
    have hdiag_bd := hdiag (ω i₀).1 hx₀ (ω i₀).2
    have h2d := ht_lo (ω i₀).1 hx₀
    change t (ω i₀).1 / 2 ≤ |∑ j : {j : Fin N // j ≠ i₀}, (g (ω i₀).1 (ω j.1) - m (ω i₀).1)|
    rw [← hsplit_sum] at htri
    linarith
  have hmp := TauCeti.measurePreserving_piSplitAt
    (fun _ : Fin N ↦ μ.prod ν) i₀
  have hPB : P B_bad = ((μ.prod ν).prod Q) B_split :=
    hmp.measure_preimage hB_split_meas.nullMeasurableSet
  have hle_enn : P B_bad ≤ ENNReal.ofReal (2 * Real.exp (-q)) := by
    rw [hPB, Measure.prod_apply hB_split_meas]
    calc ∫⁻ p, Q (Prod.mk p ⁻¹' B_split) ∂(μ.prod ν)
        ≤ ∫⁻ _p, ENNReal.ofReal (2 * Real.exp (-q)) ∂(μ.prod ν) := by
          refine lintegral_mono fun p ↦ ?_
          rcases p with ⟨x₀, b₀⟩
          by_cases hx₀ : x₀ ∈ S
          · have hslice : Prod.mk (x₀, b₀) ⁻¹' B_split =
                {ω' : {j : Fin N // j ≠ i₀} → EuclideanSpace ℝ (Fin d) × Bool |
                  t x₀ / 2 ≤ |∑ j : {j : Fin N // j ≠ i₀}, (g x₀ (ω' j) - m x₀)|} := by
              ext ω'; simp [B_split, hx₀]
            rw [hslice, ← ofReal_measureReal (μ := Q)]
            have : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
            have hX_meas : ∀ j : {j : Fin N // j ≠ i₀},
                Measurable fun ω' : {j : Fin N // j ≠ i₀} → EuclideanSpace ℝ (Fin d) × Bool ↦
                  g x₀ (ω' j) - m x₀ := fun j ↦
              (hg_meas.comp (measurable_const.prodMk (measurable_pi_apply j))).sub measurable_const
            have hindep : iIndepFun (fun (j : {j : Fin N // j ≠ i₀}) ω' ↦ g x₀ (ω' j) - m x₀) Q :=
              iIndepFun_pi (μ := fun _ ↦ μ.prod ν) (X := fun _ z ↦ g x₀ z - m x₀)
                fun _ ↦ ((hg_meas.comp (measurable_const.prodMk measurable_id)).sub
                  measurable_const).aemeasurable
            have hgf_int : Integrable (fun z ↦ g x₀ z) (μ.prod ν) := by
              refine Integrable.of_mem_Icc (m x₀ - B) (m x₀ + B)
                (hg_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
                (ae_of_all _ fun z ↦ ?_)
              have hz := abs_le.mp (hbd x₀ hx₀ z)
              exact ⟨by linarith, by linarith⟩
            have h1_meas : Measurable fun z ↦ g x₀ z - m x₀ :=
              (hg_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const
            have hmean : ∀ j : {j : Fin N // j ≠ i₀},
                ∫ ω', (g x₀ (ω' j) - m x₀) ∂Q = 0 := fun j ↦ by
              have hev := MeasureTheory.measurePreserving_eval
                (fun _ : {j : Fin N // j ≠ i₀} ↦ μ.prod ν) j
              have hcomp : ∫ ω', (g x₀ (ω' j) - m x₀) ∂Q = ∫ z, (g x₀ z - m x₀) ∂(μ.prod ν) := by
                have hm := integral_map (φ := fun ω' : {j : Fin N // j ≠ i₀} →
                  EuclideanSpace ℝ (Fin d) × Bool ↦ ω' j) (μ := Q)
                  (measurable_pi_apply j).aemeasurable h1_meas.aestronglyMeasurable
                change _ = ∫ ω', (g x₀ (ω' j) - m x₀) ∂Q at hm
                rw [show Measure.map (fun ω' : {j : Fin N // j ≠ i₀} →
                  EuclideanSpace ℝ (Fin d) × Bool ↦ ω' j) Q = μ.prod ν from hev.map_eq] at hm
                exact hm.symm
              rw [hcomp, integral_sub hgf_int (integrable_const _), integral_const,
                probReal_univ, smul_eq_mul, one_mul, sub_self]
            have hvar_sum : ∑ j : {j : Fin N // j ≠ i₀},
                ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q ≤ (N : ℝ) * V := by
              have hterm : ∀ j : {j : Fin N // j ≠ i₀},
                  ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q ≤ V := fun j ↦ by
                have hev := MeasureTheory.measurePreserving_eval
                  (fun _ : {j : Fin N // j ≠ i₀} ↦ μ.prod ν) j
                have hcomp : ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q =
                    ∫ z, (g x₀ z - m x₀) ^ 2 ∂(μ.prod ν) := by
                  have hm := integral_map (φ := fun ω' : {j : Fin N // j ≠ i₀} →
                    EuclideanSpace ℝ (Fin d) × Bool ↦ ω' j) (μ := Q)
                    (measurable_pi_apply j).aemeasurable (h1_meas.pow_const 2).aestronglyMeasurable
                  change _ = ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q at hm
                  rw [show Measure.map (fun ω' : {j : Fin N // j ≠ i₀} →
                    EuclideanSpace ℝ (Fin d) × Bool ↦ ω' j) Q = μ.prod ν from hev.map_eq] at hm
                  exact hm.symm
                rw [hcomp]
                exact hvar x₀ hx₀
              have hcard_le : (Fintype.card {j : Fin N // j ≠ i₀} : ℝ) ≤ N := by
                exact_mod_cast (Fintype.card_subtype_le (fun j : Fin N ↦ j ≠ i₀)).trans_eq
                  (Fintype.card_fin N)
              calc ∑ j : {j : Fin N // j ≠ i₀}, ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q
                  ≤ ∑ _j : {j : Fin N // j ≠ i₀}, V := Finset.sum_le_sum fun j _ ↦ hterm j
                _ = (Fintype.card {j : Fin N // j ≠ i₀} : ℝ) * V := by simp
                _ ≤ (N : ℝ) * V := mul_le_mul_of_nonneg_right hcard_le hV
            have ht0 : 0 ≤ t x₀ / 2 := by
              have hD0 : 0 ≤ D := (abs_nonneg _).trans (hdiag x₀ hx₀ true)
              linarith [ht_lo x₀ hx₀]
            rcases ht0.eq_or_lt with ht_eq | ht_pos
            · have hq0 : q ≤ 0 := by
                have h := hq_bd x₀ hx₀
                rw [← ht_eq, zero_pow two_ne_zero, zero_div] at h
                exact h
              have hq_zero : q = 0 := le_antisymm hq0 hq
              rw [hq_zero, neg_zero, Real.exp_zero, mul_one]
              exact ENNReal.ofReal_le_ofReal ((measureReal_mono (Set.subset_univ _)
                (measure_ne_top Q _)).trans_eq probReal_univ |>.trans (by norm_num))
            · have hbern := hindep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ)
                (fun j _ ↦ (hX_meas j).aemeasurable) (fun j _ ↦ hmean j)
                (fun j _ ↦ ae_of_all _ fun ω' ↦ hbd x₀ hx₀ (ω' j)) ht0
              have hexp_le : -(t x₀ / 2) ^ 2 /
                  (2 * ((∑ j : {j : Fin N // j ≠ i₀},
                    ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q) + B * (t x₀ / 2) / 3)) ≤ -q := by
                rw [neg_div, neg_le_neg_iff]
                refine (hq_bd x₀ hx₀).trans ?_
                have hsum_nn : 0 ≤ ∑ j : {j : Fin N // j ≠ i₀},
                    ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q :=
                  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
                have hden_pos : 0 < 2 * ((∑ j : {j : Fin N // j ≠ i₀},
                    ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q) + B * (t x₀ / 2) / 3) := by positivity
                have hden_le : 2 * ((∑ j : {j : Fin N // j ≠ i₀},
                    ∫ ω', (g x₀ (ω' j) - m x₀) ^ 2 ∂Q) + B * (t x₀ / 2) / 3) ≤
                    2 * ((N : ℝ) * V + B * (t x₀ / 2) / 3) := by linarith
                exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
              exact ENNReal.ofReal_le_ofReal (hbern.trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr hexp_le) (by norm_num)))
          · have hslice : Prod.mk (x₀, b₀) ⁻¹' B_split = ∅ := by
              ext ω'; simp [B_split, hx₀]
            rw [hslice, measure_empty]
            exact bot_le
      _ = ENNReal.ofReal (2 * Real.exp (-q)) := by
          rw [lintegral_const, measure_univ, mul_one]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

lemma exists_badSet_abs_sum_sub_le {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure Bool) [IsProbabilityMeasure ν]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × Bool) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    {t : EuclideanSpace ℝ (Fin d) → ℝ} (ht_meas : Measurable t)
    {B V D q : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hq : 0 ≤ q)
    (hbd : ∀ x₀ ∈ S, ∀ z, |g x₀ z - ∫ w, g x₀ w ∂(μ.prod ν)| ≤ B)
    (hvar : ∀ x₀ ∈ S, ∫ z, (g x₀ z - ∫ w, g x₀ w ∂(μ.prod ν)) ^ 2 ∂(μ.prod ν) ≤ V)
    (hdiag : ∀ x₀ ∈ S, ∀ b₀ : Bool, |g x₀ (x₀, b₀) - ∫ w, g x₀ w ∂(μ.prod ν)| ≤ D)
    (ht_lo : ∀ x₀ ∈ S, 2 * D ≤ t x₀)
    (hq_bd : ∀ x₀ ∈ S, q ≤ (t x₀ / 2) ^ 2 / (2 * ((N : ℝ) * V + B * (t x₀ / 2) / 3))) :
    ∃ E_bad : Set (SampleSpace d N), MeasurableSet E_bad ∧
      (Measure.pi fun _ : Fin N ↦ μ.prod ν).real E_bad ≤ 2 * (N : ℝ) * Real.exp (-q) ∧
      ∀ ω ∉ E_bad, ∀ i : Fin N, (ω i).1 ∈ S →
        |∑ j : Fin N, (g (ω i).1 (ω j) - ∫ w, g (ω i).1 w ∂(μ.prod ν))| < t (ω i).1 := by
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x₀ ↦ ∫ w, g x₀ w ∂(μ.prod ν)
  have hm_meas : Measurable m := hg_meas.stronglyMeasurable.integral_prod_right.measurable
  let E_i : Fin N → Set (SampleSpace d N) := fun i₀ ↦
    {ω | (ω i₀).1 ∈ S ∧ t (ω i₀).1 ≤ |∑ j : Fin N, (g (ω i₀).1 (ω j) - m (ω i₀).1)|}
  have hE_meas : ∀ i₀ : Fin N, MeasurableSet (E_i i₀) := fun i₀ ↦ by
    have hx₀ : Measurable fun ω : SampleSpace d N ↦ (ω i₀).1 :=
      continuous_fst.measurable.comp (measurable_pi_apply i₀)
    have hsum : Measurable fun ω : SampleSpace d N ↦
        |∑ j : Fin N, (g (ω i₀).1 (ω j) - m (ω i₀).1)| :=
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦
        (hg_meas.comp (hx₀.prodMk (measurable_pi_apply j))).sub (hm_meas.comp hx₀))
    exact (hS_meas.preimage hx₀).inter (measurableSet_le (ht_meas.comp hx₀) hsum)
  refine ⟨⋃ i₀ : Fin N, E_i i₀, MeasurableSet.iUnion hE_meas, ?_, fun ω hω i hi ↦ ?_⟩
  · calc (Measure.pi fun _ : Fin N ↦ μ.prod ν).real (⋃ i₀ : Fin N, E_i i₀)
        ≤ ∑ i₀ : Fin N, (Measure.pi fun _ : Fin N ↦ μ.prod ν).real (E_i i₀) :=
          measureReal_iUnion_fintype_le E_i
      _ ≤ ∑ _i₀ : Fin N, 2 * Real.exp (-q) := Finset.sum_le_sum fun i₀ _ ↦
          measureReal_pi_abs_sum_sub_ge_le μ ν i₀ hS_meas hg_meas ht_meas hB hV hq
            hbd hvar hdiag ht_lo hq_bd
      _ = 2 * (N : ℝ) * Real.exp (-q) := by simp; ring
  · by_contra hge
    push Not at hge
    exact hω (Set.mem_iUnion.mpr ⟨i, hi, hge⟩)

lemma ae_event_to_measureReal_ge {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {E_bad E_full E_target : Set α}
    (hbad_meas : MeasurableSet E_bad) (hfull_ae : ∀ᵐ ω ∂P, ω ∈ E_full)
    (hsub : E_full ∩ E_badᶜ ⊆ E_target) {p_bad : ℝ} (hp : P.real E_bad ≤ p_bad) :
    P.real E_target ≥ 1 - p_bad := by
  have hcompl : P.real E_badᶜ = 1 - P.real E_bad := by
    rw [measureReal_compl hbad_meas, probReal_univ]
  have hinter : P.real (E_full ∩ E_badᶜ) = P.real E_badᶜ := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hfull_ae] with ω hω
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  linarith [measureReal_mono hsub (measure_ne_top P _)]

end Helpers

lemma ballSubsetCount_sampleLabels_eq_sum {d N : ℕ} (ω : SampleSpace d N)
    (τ : ℝ) (i : Fin N) :
    ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) =
      ∑ j : Fin N, if (ω j).2 = true ∧ dist (ω i).1 (ω j).1 ≤ τ then (1 : ℝ) else 0 := by
  rw [ballSubsetCount_def, Finset.card_filter, sampleLabels_def, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (ω j).2 = true <;> by_cases hd : dist (ω i).1 (ω j).1 ≤ τ <;> simp [hj, hd]

lemma ballSubsetCount_univ_eq_sum {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (i : Fin N) :
    ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) =
      ∑ j : Fin N, if dist (x i) (x j) ≤ τ then (1 : ℝ) else 0 := by
  rw [ballSubsetCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hd : dist (x i) (x j) ≤ τ <;> simp [hd]


lemma measurable_ballSubsetCount_sampleLabels {d N : ℕ} (τ : ℝ) (i : Fin N) :
    Measurable fun ω : SampleSpace d N ↦
      ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) := by
  simp_rw [ballSubsetCount_sampleLabels_eq_sum]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hs : MeasurableSet {ω : SampleSpace d N | (ω j).2 = true ∧ dist (ω i).1 (ω j).1 ≤ τ} :=
    ((measurableSet_singleton true).preimage (measurable_snd.comp (measurable_pi_apply j))).inter
      (isClosed_le ((continuous_fst.comp (continuous_apply i)).dist
        (continuous_fst.comp (continuous_apply j))) continuous_const).measurableSet
  rw [show (fun ω : SampleSpace d N ↦ if (ω j).2 = true ∧ dist (ω i).1 (ω j).1 ≤ τ then (1 : ℝ)
      else 0) = {ω | (ω j).2 = true ∧ dist (ω i).1 (ω j).1 ≤ τ}.indicator (fun _ ↦ 1) from by
    ext ω; by_cases h : (ω j).2 = true ∧ dist (ω i).1 (ω j).1 ≤ τ <;> simp [h]]
  exact measurable_const.indicator hs

lemma measurableSet_ballSubsetCount_sampleLabels_bounds {d N : ℕ} (τ lo hi : ℝ) :
    MeasurableSet {ω : SampleSpace d N | ∀ i : Fin N,
      lo ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ∧
      ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤ hi} := by
  rw [show {ω : SampleSpace d N | _} = ⋂ i : Fin N,
      ({ω | lo ≤ ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ)} ∩
      {ω | ((ballSubsetCount (samplePoints ω) (sampleLabels ω) τ i : ℕ) : ℝ) ≤ hi}) from by
    ext ω; simp]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_le measurable_const (measurable_ballSubsetCount_sampleLabels τ i)).inter
      (measurableSet_le (measurable_ballSubsetCount_sampleLabels τ i) measurable_const)

lemma measurable_ballSubsetCount_univ {d N : ℕ} (τ : ℝ) (i : Fin N) :
    Measurable fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) := by
  simp_rw [ballSubsetCount_univ_eq_sum]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hs : MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) | dist (x i) (x j) ≤ τ} :=
    (isClosed_le ((continuous_apply i).dist (continuous_apply j)) continuous_const).measurableSet
  rw [show (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ if dist (x i) (x j) ≤ τ then (1 : ℝ)
      else 0) = {x | dist (x i) (x j) ≤ τ}.indicator (fun _ ↦ 1) from by
    ext x; by_cases h : dist (x i) (x j) ≤ τ <;> simp [h]]
  exact measurable_const.indicator hs

lemma measurableSet_ballSubsetCount_univ_bounds {d N : ℕ} (τ lo hi : ℝ) :
    MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ i : Fin N,
      lo ≤ ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ∧
      ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ≤ hi} := by
  rw [show {x : Fin N → EuclideanSpace ℝ (Fin d) | _} = ⋂ i : Fin N,
      ({x | lo ≤ ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ)} ∩
      {x | ((ballSubsetCount x Finset.univ τ i : ℕ) : ℝ) ≤ hi}) from by ext x; simp]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_le measurable_const (measurable_ballSubsetCount_univ τ i)).inter
      (measurableSet_le (measurable_ballSubsetCount_univ τ i) measurable_const)

lemma thickening_one_isBounded {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) : Bornology.IsBounded (Metric.thickening 1 Ω) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R + 1)).subset ?_
  intro x hx
  rw [Metric.thickening_eq_biUnion_ball, Set.mem_iUnion₂] at hx
  rcases hx with ⟨y, hyΩ, hxy⟩
  rw [Metric.mem_ball] at hxy ⊢
  have hy0 : dist y 0 < R := hR hyΩ
  exact (dist_triangle x y 0).trans_lt (by linarith)

lemma subset_thickening_one {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Ω ⊆ Metric.thickening 1 Ω := fun x hx ↦ by
  rw [Metric.thickening_eq_biUnion_ball]
  exact Set.mem_biUnion hx (Metric.mem_ball_self zero_lt_one)

lemma c3Norm_mono {d : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    (hΩS : Ω ⊆ S) (hΩ_ne : Ω.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsC3OnClosure S φ) :
    IsC3OnClosure Ω φ ∧ c3Norm Ω φ ≤ c3Norm S φ := by
  obtain ⟨U, hU_open, hSU, hφU⟩ := hφ
  have hcl : closure Ω ⊆ closure S := closure_mono hΩS
  have hφΩ : IsC3OnClosure Ω φ := ⟨U, hU_open, hcl.trans hSU, hφU⟩
  refine ⟨hφΩ, ?_⟩
  rw [c3Norm_def, c3Norm_def]
  refine Finset.sum_le_sum fun k hk ↦ csSup_le (hΩ_ne.closure.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hbdd : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k φ y‖) '' closure S) :=
    ⟨c3Norm S φ, by
      rintro _ ⟨y, hy, rfl⟩
      exact norm_iteratedFDeriv_le_c3Norm hS_bdd ⟨U, hU_open, hSU, hφU⟩
        (by have := Finset.mem_range.mp hk; omega) hy⟩
  exact le_csSup hbdd ⟨x, hcl hx, rfl⟩

lemma abs_sub_le_c3Norm_of_segment {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_bdd : Bornology.IsBounded S) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsC3OnClosure S φ)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ closure S) :
    |φ y - φ x| ≤ c3Norm S φ * ‖y - x‖ := by
  obtain ⟨U, hU_open, hSU, hφU⟩ := hφ
  simpa using abs_sub_le_of_fderiv_bound hU_open (hφU.of_le (by norm_num))
    (fun t ht ↦ hSU (hseg t ht))
    (fun t ht ↦ norm_fderiv_le_c3Norm hS_bdd ⟨U, hU_open, hSU, hφU⟩ (hseg t ht))

lemma exists_goodSet_inter {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {E₁ E₂ : Set α} (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂)
    {p₁ p₂ : ℝ} (hp₁ : P.real E₁ ≥ 1 - p₁) (hp₂ : P.real E₂ ≥ 1 - p₂) :
    MeasurableSet (E₁ ∩ E₂) ∧ P.real (E₁ ∩ E₂) ≥ 1 - (p₁ + p₂) := by
  refine ⟨h₁.inter h₂, ?_⟩
  have hc₁ : P.real E₁ᶜ ≤ p₁ := by rw [measureReal_compl h₁, probReal_univ]; linarith
  have hc₂ : P.real E₂ᶜ ≤ p₂ := by rw [measureReal_compl h₂, probReal_univ]; linarith
  have hunion : P.real (E₁ ∩ E₂)ᶜ ≤ p₁ + p₂ := by
    rw [Set.compl_inter]; exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (add_le_add hc₁ hc₂)
  rw [measureReal_compl (h₁.inter h₂), probReal_univ] at hunion; linarith

lemma exists_goodSet_iInter {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : Measure α} [IsProbabilityMeasure P] {E : ι → Set α}
    (hE : ∀ k, MeasurableSet (E k)) {p : ℝ} (hp : ∀ k, P.real (E k) ≥ 1 - p) :
    MeasurableSet (⋂ k, E k) ∧ P.real (⋂ k, E k) ≥ 1 - (Fintype.card ι : ℝ) * p := by
  refine ⟨MeasurableSet.iInter hE, ?_⟩
  have hcompl : P.real (⋂ k, E k)ᶜ ≤ (Fintype.card ι : ℝ) * p := by
    rw [Set.compl_iInter]
    calc P.real (⋃ k, (E k)ᶜ) ≤ ∑ k : ι, P.real (E k)ᶜ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : ι, p := Finset.sum_le_sum fun k _ ↦ by
          rw [measureReal_compl (hE k), probReal_univ]; linarith [hp k]
      _ = (Fintype.card ι : ℝ) * p := by simp
  rw [measureReal_compl (MeasurableSet.iInter hE), probReal_univ] at hcompl; linarith

lemma exists_goodSet_moment_const {d N : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_meas : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × Bool) → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    {α ε β B V t_val M₀ c_exp : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hB : 0 < B) (hV : 0 ≤ V) (hc_exp : 0 < c_exp) (_hM₀ : 0 ≤ M₀)
    (hbd : ∀ x₀ ∈ S, ∀ z, |g x₀ z - ∫ w, g x₀ w ∂(μ.prod (bernoulliMeasure α))| ≤ B)
    (hvar : ∀ x₀ ∈ S,
      ∫ z, (g x₀ z - ∫ w, g x₀ w ∂(μ.prod (bernoulliMeasure α))) ^ 2
        ∂(μ.prod (bernoulliMeasure α)) ≤ V)
    (ht_lo : M₀ ≤ (N : ℝ) * Real.sqrt β * ε ^ d → 2 * B ≤ t_val)
    (hq_bd : M₀ ≤ (N : ℝ) * Real.sqrt β * ε ^ d →
      c_exp * (N : ℝ) * β * ε ^ d ≤
        (t_val / 2) ^ 2 / (2 * ((N : ℝ) * V + B * (t_val / 2) / 3))) :
    ∃ E_good : Set (SampleSpace d N), MeasurableSet E_good ∧
      (sampleMeasure μ α N).real E_good ≥
        1 - max 2 (Real.exp (c_exp * M₀)) * N * Real.exp (-c_exp * N * β * ε ^ d) ∧
      ∀ ω ∈ E_good, ∀ i : Fin N, (ω i).1 ∈ S →
        |∑ j : Fin N, (g (ω i).1 (ω j) -
          ∫ w, g (ω i).1 w ∂(μ.prod (bernoulliMeasure α)))| ≤ t_val := by
  let C := max 2 (Real.exp (c_exp * M₀))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have : IsProbabilityMeasure (bernoulliMeasure α) := isProbabilityMeasure_bernoulliMeasure hα
  have : IsProbabilityMeasure (sampleMeasure μ α N) := isProbabilityMeasure_sampleMeasure μ hα N
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨Set.univ, MeasurableSet.univ, by simp [probReal_univ], fun _ _ i _ ↦ i.elim0⟩
  by_cases hsmall : (N : ℝ) * Real.sqrt β * ε ^ d < M₀
  · have hβ_le_sqrt : β ≤ Real.sqrt β := by
      simpa [Real.sqrt_sq hβ_pos.le] using Real.sqrt_le_sqrt
        (by nlinarith [hβ_pos, hβ_le] : β ^ 2 ≤ β)
    have hNβ_lt : (N : ℝ) * β * ε ^ d < M₀ :=
      ((by gcongr : (N : ℝ) * β * ε ^ d ≤ (N : ℝ) * Real.sqrt β * ε ^ d)).trans_lt hsmall
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
    have hexp_ge : Real.exp (-c_exp * M₀) ≤ Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1_le : 1 ≤ C * (N : ℝ) * Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) :=
      calc (1 : ℝ) = Real.exp (c_exp * M₀) * Real.exp (-c_exp * M₀) := by rw [← Real.exp_add]; simp
        _ ≤ C * Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) :=
            mul_le_mul (le_max_right _ _) hexp_ge (Real.exp_pos _).le hC.le
        _ ≤ C * (N : ℝ) * Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) := by
            nlinarith [mul_nonneg hC.le (Real.exp_pos (-(c_exp * (N : ℝ) * β * ε ^ d))).le]
    dsimp only [C] at h1_le
    exact ⟨∅, MeasurableSet.empty, by simp; linarith, fun _ h ↦ h.elim⟩
  push Not at hsmall
  let q : ℝ := c_exp * (N : ℝ) * β * ε ^ d
  obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := exists_badSet_abs_sum_sub_le μ (bernoulliMeasure α)
    hS_meas hg_meas measurable_const hB hV (by positivity) hbd hvar
    (fun x₀ hx₀ b₀ ↦ hbd x₀ hx₀ (x₀, b₀)) (fun _ _ ↦ ht_lo hsmall) (fun _ _ ↦ hq_bd hsmall)
  refine ⟨E_badᶜ, hE_meas.compl, ?_, fun ω hω i hi ↦ (hE_good ω hω i hi).le⟩
  have hcompl : (sampleMeasure μ α N).real E_badᶜ = 1 - (sampleMeasure μ α N).real E_bad := by
    rw [measureReal_compl hE_meas, probReal_univ]
  change (sampleMeasure μ α N).real E_bad ≤
      2 * (N : ℝ) * Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) at hE_prob
  have hC2 : (2 : ℝ) * (N : ℝ) * Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) ≤
      C * (N : ℝ) * Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) := by
    have hle : (2 : ℝ) ≤ C := le_max_left _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg N))
      (Real.exp_pos _).le
  have hexp_eq : Real.exp (-(c_exp * (N : ℝ) * β * ε ^ d)) =
      Real.exp (-c_exp * (N : ℝ) * β * ε ^ d) := by ring_nf
  rw [hexp_eq] at hE_prob hC2
  dsimp only [C] at hC2; rw [hcompl]; linarith [hE_prob, hC2]

lemma abs_integral_kernel_w_mul_rho_le {d : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {M_ρ ε W : ℝ}
    (hρ_bd : ∀ y ∈ Ω, |ρ y| ≤ M_ρ) (hε : 0 < ε) (hW : 0 ≤ W)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hw_bd : ∀ x₀ y, ‖x₀ - y‖ < 2 * ε → |w x₀ y| ≤ W) (x₀ : EuclideanSpace ℝ (Fin d)) :
    |∫ y in Ω, (ε ^ d)⁻¹ * η (‖x₀ - y‖ / ε) * w x₀ y * ρ y| ≤
      η 0 * W * M_ρ * 2 ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  let B₂ := Metric.ball x₀ (2 * ε)
  let G : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (ε ^ d)⁻¹ * η (‖x₀ - y‖ / ε) * w x₀ y * ρ y
  have hΩ_eq : ∫ y in Ω, G y = ∫ y in Ω ∩ B₂, G y := by
    rw [← integral_indicator hΩ.measurableSet,
      ← integral_indicator (hΩ.measurableSet.inter measurableSet_ball)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyΩ : y ∈ Ω <;> by_cases hyB : y ∈ B₂
    · simp [B₂, hyΩ, hyB]
    · have hge : 2 ≤ ‖x₀ - y‖ / ε := (le_div_iff₀ hε).mpr (by
        simpa [B₂, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hyB)
      simp [B₂, G, hyΩ, hyB, hη.eta_eq_zero_of_ge_two hge]
    · simp [hyΩ]
    · simp [hyΩ]
  have hM0 : 0 ≤ M_ρ := by obtain ⟨y, hy⟩ := hΩ.nonempty; exact (abs_nonneg _).trans (hρ_bd y hy)
  have hη0 : 0 ≤ η 0 := hη.eta_nonneg le_rfl
  let C_pt := (ε ^ d)⁻¹ * (η 0 * W * M_ρ)
  have hC_pt0 : 0 ≤ C_pt := by positivity
  have hG_bd : ∀ y ∈ Ω ∩ B₂, ‖G y‖ ≤ C_pt := fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d)),
      abs_of_nonneg (hη.eta_nonneg (div_nonneg (norm_nonneg _) hε.le))]
    have hy_norm : ‖x₀ - y‖ < 2 * ε := by
      simpa [B₂, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
    have hker := hη.eta_le_eta_zero (div_nonneg (norm_nonneg (x₀ - y)) hε.le)
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hε.le d))
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hker (hw_bd x₀ y hy_norm) (abs_nonneg _) hη0) (hρ_bd y hy.1)
      (abs_nonneg _) (by positivity)
  have hvol_B₂ : (volume : Measure (EuclideanSpace ℝ (Fin d))).real B₂ =
      (2 * ε) ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x₀ (by linarith),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) _), measureReal_def]
  have hvol_mono : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Ω ∩ B₂) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real B₂ :=
    measureReal_mono Set.inter_subset_right Metric.isBounded_ball.measure_lt_top.ne
  rw [hΩ_eq]
  calc |∫ y in Ω ∩ B₂, G y|
      ≤ C_pt * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Ω ∩ B₂) := by
        simpa [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const
          (Metric.isBounded_ball.subset Set.inter_subset_right).measure_lt_top hG_bd
    _ ≤ C_pt * (volume : Measure (EuclideanSpace ℝ (Fin d))).real B₂ :=
        mul_le_mul_of_nonneg_left hvol_mono hC_pt0
    _ = η 0 * W * M_ρ * 2 ^ d *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
        rw [hvol_B₂, mul_pow]; dsimp [C_pt]; field_simp [pow_ne_zero d hε.ne']

lemma exists_goodSet_kernel_weight {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsAdmissibleDensity Ω ρ)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) [IsProbabilityMeasure (densityMeasure Ω ρ)]
    {M_ρ : ℝ} (hρ_abs : ∀ y ∈ Ω, |ρ y| ≤ M_ρ) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : Measurable (Function.uncurry w))
    (p : ℕ) {W_c V_c ε β : ℝ} (hW_c : 0 ≤ W_c) (hV_c : 0 < V_c)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hw_bd : ∀ x₀ y, ‖x₀ - y‖ < 2 * ε → |w x₀ y| ≤ W_c * ε ^ p)
    (hvar_int : ∀ x₀ ∈ S, ∫ y in Ω, ((ε ^ d)⁻¹ * η (‖x₀ - y‖ / ε) * w x₀ y) ^ 2 * ρ y ≤
      V_c * ε ^ (2 * p) * (ε ^ d)⁻¹) :
    let vol2 := η 0 * M_ρ * 2 ^ d *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)
    let B_c := η 0 * W_c + W_c * vol2 + 1
    let c_exp := 1 / (8 * (V_c + B_c / 6))
    ∃ E_good : Set (SampleSpace d N), MeasurableSet E_good ∧
      (sampleMeasure (densityMeasure Ω ρ) β N).real E_good ≥
        1 - max 2 (Real.exp (c_exp * (2 * B_c))) * N * Real.exp (-c_exp * N * β * ε ^ d) ∧
      ∀ ω ∈ E_good, ∀ i : Fin N, (ω i).1 ∈ S →
        |∑ j : Fin N, (ε ^ d)⁻¹ * η (‖(ω i).1 - (ω j).1‖ / ε) * w (ω i).1 (ω j).1 -
          (N : ℝ) * ∫ y in Ω, (ε ^ d)⁻¹ * η (‖(ω i).1 - y‖ / ε) * w (ω i).1 y * ρ y| ≤
          (N : ℝ) * ε ^ p * Real.sqrt β := by
  intro vol2 B_c c_exp
  have hη0 : 0 ≤ η 0 := hη.eta_nonneg le_rfl
  have hM_ρ : 0 ≤ M_ρ := by obtain ⟨y, hy⟩ := hΩ.nonempty; exact (abs_nonneg _).trans (hρ_abs y hy)
  have hvol2 : 0 ≤ vol2 := by positivity
  have hB_c : 0 < B_c := by positivity
  have hc_exp : 0 < c_exp := by positivity
  have hsqrtβ_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ_le
  have hinv_eps : 1 ≤ (ε ^ d)⁻¹ :=
    (one_le_inv₀ (pow_pos hε_pos d)).mpr (pow_le_one₀ hε_pos.le hε_le)
  let μ := densityMeasure Ω ρ
  let ν := bernoulliMeasure β
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨hβ_pos.le, hβ_le⟩
  have : IsProbabilityMeasure ν := isProbabilityMeasure_bernoulliMeasure hβ_Icc
  let g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × Bool) → ℝ :=
    fun x₀ z ↦ (ε ^ d)⁻¹ * η (‖x₀ - z.1‖ / ε) * w x₀ z.1
  have hg_meas : Measurable (Function.uncurry g) := by
    have hsub : Measurable fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × Bool) ↦
        p.1 - p.2.1 := (continuous_fst.sub (continuous_fst.comp continuous_snd)).measurable
    have hw_c : Measurable fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × Bool) ↦
        w p.1 p.2.1 := hw_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact (measurable_const.mul ((hη.measurable_eta_norm_div hε_pos).comp hsub)).mul hw_c
  have hg_pt : ∀ x₀ z, |g x₀ z| ≤ η 0 * W_c * ε ^ p * (ε ^ d)⁻¹ := fun x₀ z ↦ by
    by_cases hdist : ‖x₀ - z.1‖ < 2 * ε
    · rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε_pos.le d)),
        abs_of_nonneg (hη.eta_nonneg (div_nonneg (norm_nonneg _) hε_pos.le))]
      have hker := hη.eta_le_eta_zero (div_nonneg (norm_nonneg (x₀ - z.1)) hε_pos.le)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hker (inv_nonneg.mpr (pow_nonneg hε_pos.le d)))
        (hw_bd x₀ z.1 hdist) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · have hge : 2 ≤ ‖x₀ - z.1‖ / ε := (le_div_iff₀ hε_pos).mpr (not_lt.mp hdist)
      dsimp [g]; rw [hη.eta_eq_zero_of_ge_two hge, mul_zero, zero_mul, abs_zero]
      positivity
  have hm_eq : ∀ x₀, ∫ z, g x₀ z ∂(μ.prod ν) =
      ∫ y in Ω, (ε ^ d)⁻¹ * η (‖x₀ - y‖ / ε) * w x₀ y * ρ y := fun x₀ ↦ by
    have hg_int : Integrable (g x₀) (μ.prod ν) :=
      Integrable.of_mem_Icc (-(η 0 * W_c * ε ^ p * (ε ^ d)⁻¹)) (η 0 * W_c * ε ^ p * (ε ^ d)⁻¹)
        (hg_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (ae_of_all _ fun z ↦ abs_le.mp (hg_pt x₀ z))
    rw [show ∫ z, g x₀ z ∂(μ.prod ν) = ∫ z : EuclideanSpace ℝ (Fin d) × Bool, g x₀ z ∂(μ.prod ν)
      from rfl, integral_prod _ hg_int]
    dsimp [g]; simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact integral_densityMeasure_eq hΩ hρ _
  have hm_bd : ∀ x₀, |∫ z, g x₀ z ∂(μ.prod ν)| ≤ W_c * vol2 * ε ^ p := fun x₀ ↦ by
    rw [hm_eq x₀]
    exact (abs_integral_kernel_w_mul_rho_le hη hΩ hρ_abs hε_pos (by positivity) w hw_bd x₀).trans_eq
      (by dsimp [vol2]; ring)
  let B := B_c * ε ^ p * (ε ^ d)⁻¹
  let V := V_c * ε ^ (2 * p) * (ε ^ d)⁻¹
  have hbd : ∀ x₀ ∈ S, ∀ z, |g x₀ z - ∫ w', g x₀ w' ∂(μ.prod ν)| ≤ B := fun x₀ _ z ↦
    (abs_sub _ _).trans (by
      have h1 := hg_pt x₀ z
      have h2 : |∫ w', g x₀ w' ∂(μ.prod ν)| ≤ W_c * vol2 * ε ^ p * (ε ^ d)⁻¹ :=
        (hm_bd x₀).trans (le_mul_of_one_le_right (by positivity) hinv_eps)
      have h3 : (0 : ℝ) ≤ 1 * ε ^ p * (ε ^ d)⁻¹ := by positivity
      dsimp [B, B_c]; linarith)
  have hvar : ∀ x₀ ∈ S, ∫ z, (g x₀ z - ∫ w', g x₀ w' ∂(μ.prod ν)) ^ 2 ∂(μ.prod ν) ≤ V :=
    fun x₀ hx₀ ↦ by
      have hg_m : Measurable (g x₀) :=
        (measurable_const.mul ((hη.measurable_eta_norm_div hε_pos).comp
          (continuous_const.sub continuous_fst).measurable)).mul
          (hw_meas.comp (measurable_const.prodMk measurable_fst))
      have hsub_le := integral_sub_integral_sq_le (Q := μ.prod ν)
        (M := η 0 * W_c * ε ^ p * (ε ^ d)⁻¹) hg_m (hg_pt x₀)
      have hsq : ∫ z, g x₀ z ^ 2 ∂(μ.prod ν) =
          ∫ y in Ω, ((ε ^ d)⁻¹ * η (‖x₀ - y‖ / ε) * w x₀ y) ^ 2 * ρ y := by
        have hg2_int : Integrable (fun z ↦ g x₀ z ^ 2) (μ.prod ν) :=
          Integrable.of_mem_Icc 0 ((η 0 * W_c * ε ^ p * (ε ^ d)⁻¹) ^ 2)
            (hg_m.pow_const 2).aemeasurable
            (ae_of_all _ fun z ↦ ⟨sq_nonneg _, (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
              (hg_pt x₀ z) |>.trans_eq' (sq_abs _)⟩)
        rw [show ∫ z, g x₀ z ^ 2 ∂(μ.prod ν) =
          ∫ z : EuclideanSpace ℝ (Fin d) × Bool, g x₀ z ^ 2 ∂(μ.prod ν) from rfl,
          integral_prod _ hg2_int]
        dsimp [g]; simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact integral_densityMeasure_eq hΩ hρ _
      rw [hsq] at hsub_le
      exact hsub_le.trans (hvar_int x₀ hx₀)
  obtain ⟨E_good, hE_meas, hE_prob, hE_good⟩ := exists_goodSet_moment_const μ hS_meas hg_meas
    hβ_Icc hε_pos hβ_pos hβ_le (by positivity) (by positivity) hc_exp (M₀ := 2 * B_c)
    (by positivity) hbd hvar
    (fun hsm ↦ by
      calc 2 * B = (2 * B_c) * ε ^ p * (ε ^ d)⁻¹ := by dsimp [B]; ring
        _ ≤ ((N : ℝ) * Real.sqrt β * ε ^ d) * ε ^ p * (ε ^ d)⁻¹ := by gcongr
        _ = (N : ℝ) * ε ^ p * Real.sqrt β := by field_simp [pow_ne_zero d hε_pos.ne'])
    (fun hsm ↦ by
      have hN_pos_r : (0 : ℝ) < N := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp at hsm; linarith
        · exact Nat.cast_pos.mpr hN
      have hden_pos : 0 < 2 * ((N : ℝ) * V + B * (((N : ℝ) * ε ^ p * Real.sqrt β) / 2) / 3) := by
        positivity
      have hden_le : 2 * ((N : ℝ) * V + B * (((N : ℝ) * ε ^ p * Real.sqrt β) / 2) / 3) ≤
          2 * (V_c + B_c / 6) * (N : ℝ) * ε ^ (2 * p) * (ε ^ d)⁻¹ := by
        have hB_le : B * ((N : ℝ) * ε ^ p * Real.sqrt β / 2) / 3 ≤
            B * ((N : ℝ) * ε ^ p * 1 / 2) / 3 := by gcongr
        have hBeq : B * ((N : ℝ) * ε ^ p * 1 / 2) / 3 =
            (B_c / 6) * (N : ℝ) * ε ^ (2 * p) * (ε ^ d)⁻¹ := by
          dsimp [B]; rw [two_mul, pow_add]; ring
        dsimp [V]; linarith [hB_le, hBeq]
      calc c_exp * (N : ℝ) * β * ε ^ d
          = ((N : ℝ) * ε ^ p * Real.sqrt β / 2) ^ 2 /
              (2 * (V_c + B_c / 6) * (N : ℝ) * ε ^ (2 * p) * (ε ^ d)⁻¹) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hβ_pos.le, ← pow_mul, mul_comm p 2]
            dsimp [c_exp]
            field_simp [pow_ne_zero d hε_pos.ne', pow_ne_zero (2 * p) hε_pos.ne']
            ring
        _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le)
  refine ⟨E_good, hE_meas, hE_prob, fun ω hω i hi ↦ ?_⟩
  have h := hE_good ω hω i hi
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm_eq] at h
  exact h

end Papers.arxiv_2104_10837
