module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.PathLaw.ProcessShift

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic Mean Stationarity, Sample-Path Ergodicity, and Joint State-Noise Averages

This module formalizes the stochastic stability notions of stationarity, asymptotic mean
stationarity (AMS), ergodicity, and AMS ergodicity on one-sided path spaces $\mathbb{N} \to \alpha$
under the left shift `TauCeti.Probability.shift`, together with the pointwise ergodic theorem,
sample-path Cesàro indicator convergence for AMS ergodic measures and processes, the bounded
orthogonal strong law of large numbers, and joint state-noise occupation averages for controlled
stochastic systems driven by independent noise (`arXiv:2109.01968v1`).

## Main declarations

- `IsStationaryMeasure`: shift invariance of a measure on $\mathbb{N} \to \alpha$,
  characterized via `MeasurePreserving (TauCeti.Probability.shift α)` in
  `isStationaryMeasure_iff_measurePreserving`.
- `HasAsymptoticMean`, `IsAMSMeasure`: asymptotic mean stationarity with asymptotic mean
  probability measure $Q$, uniqueness (`HasAsymptoticMean.unique`), stationarity of the asymptotic
  mean (`HasAsymptoticMean.isStationaryMeasure`), and invariant-set agreement
  (`HasAsymptoticMean.measure_eq_of_preimage_eq`,
  `HasAsymptoticMean.measureReal_eq_of_preimage_eq`).
- `coordMarginal`: single-coordinate projection $Q \mapsto Q \circ \pi_0^{-1}$, with
  time-invariance `IsStationaryMeasure.map_eval_eq_coordMarginal`.
- `IsErgodicMeasure`, `IsAMSErgodicWith`, `IsAMSErgodic`: shift ergodicity and AMS ergodicity on
  path space, bridged to `Ergodic (TauCeti.Probability.shift α)` in
  `isErgodicMeasure_iff_ergodic`.
- `pointwise_ergodic_theorem`: Birkhoff pointwise ergodic theorem for real-valued integrable
  observables on probability spaces.
- `ams_ergodic_indicator_tendsto`, `ams_ergodic_process_indicator_ae`: full-measure sample-path
  convergence of Cesàro indicator averages under AMS ergodicity.
- `tendsto_cesaro_of_orthogonal_bounded`: strong law of large numbers for bounded centered
  pairwise-orthogonal sequences.
- `joint_state_noise_indicator_tendsto`: almost-sure convergence of joint state-noise indicator
  time averages to the product measure $(\mathrm{coordMarginal}\,Q)(B) \cdot \nu(V)$.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`):

- Section I-B, Definition 1 (`\label{stochstabilitydef}`, lines 152–165):
  `IsStationaryMeasure`, `HasAsymptoticMean`, `IsAMSMeasure`, `coordMarginal`,
  `IsErgodicMeasure`, `IsAMSErgodicWith`, `IsAMSErgodic`,
  `HasAsymptoticMean.isStationaryMeasure`, `IsStationaryMeasure.map_eval_eq_coordMarginal`.
- Section I-B, Pointwise Ergodic Theorem and Eq. `\label{spce}` (lines 167–180):
  `pointwise_ergodic_theorem`, `HasAsymptoticMean.measure_eq_of_preimage_eq`,
  `ams_ergodic_indicator_tendsto`, `ams_ergodic_process_indicator_ae`.
- Section IV-A, Proof of Lemma 1, Eq. `\label{ergodicbehaviour}`
  (lines 350–358): `tendsto_cesaro_of_orthogonal_bounded`, `joint_state_noise_indicator_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2109_01968

/-! ### Telescoping and Cesàro shift helpers -/

section CesaroHelpers

private lemma sum_range_shift_sub (f : ℕ → ℝ) (T : ℕ) :
    (∑ k ∈ Finset.range T, f (k + 1)) - ∑ k ∈ Finset.range T, f k = f T - f 0 := by
  have h1 : ∑ k ∈ Finset.range (T + 1), f k = f 0 + ∑ k ∈ Finset.range T, f (k + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have h2 : ∑ k ∈ Finset.range (T + 1), f k = (∑ k ∈ Finset.range T, f k) + f T :=
    Finset.sum_range_succ f T
  linarith

private lemma tendsto_cesaro_shift_sub_zero {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ k, |f k - f 0| ≤ C) :
    Tendsto
      (fun T : ℕ ↦
        (T : ℝ)⁻¹ * (∑ k ∈ Finset.range T, f (k + 1)) -
          (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f k)
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [comp_apply, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
  refine squeeze_zero_norm (fun T ↦ ?_) hzero
  have hdiff :
      (T : ℝ)⁻¹ * (∑ k ∈ Finset.range T, f (k + 1)) -
          (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f k =
        (T : ℝ)⁻¹ * (f T - f 0) := by
    rw [← mul_sub, sum_range_shift_sub]
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hf T) (by positivity)

private lemma tendsto_cesaro_const (c : ℝ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, c) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hT0]

end CesaroHelpers

/-! ### Stationarity, asymptotic mean stationarity, and ergodicity on path space -/

section PathStability

variable {α : Type*} [MeasurableSpace α]

/-- A measure $\mu$ on one-sided path space $\mathbb{N} \to \alpha$ is stationary if it is
invariant under preimages of the left shift `TauCeti.Probability.shift`. -/
def IsStationaryMeasure (μ : Measure (ℕ → α)) : Prop :=
  ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A → μ ((TauCeti.Probability.shift α) ⁻¹' A) = μ A

lemma isStationaryMeasure_def (μ : Measure (ℕ → α)) :
    IsStationaryMeasure μ =
      ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A → μ ((TauCeti.Probability.shift α) ⁻¹' A) = μ A :=
  rfl

@[simp, grind =]
lemma isStationaryMeasure_iff (μ : Measure (ℕ → α)) :
    IsStationaryMeasure μ ↔
      ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A → μ ((TauCeti.Probability.shift α) ⁻¹' A) = μ A :=
  Iff.rfl

/-- Shift stationarity of $\mu$ on $\mathbb{N} \to \alpha$ is equivalent to
`MeasurePreserving (TauCeti.Probability.shift α) μ μ`. -/
theorem isStationaryMeasure_iff_measurePreserving (μ : Measure (ℕ → α)) :
    IsStationaryMeasure μ ↔ MeasurePreserving (TauCeti.Probability.shift α) μ μ := by
  constructor
  · intro h
    refine ⟨TauCeti.Probability.measurable_shift, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply TauCeti.Probability.measurable_shift hA]
    exact h hA
  · intro h A hA
    exact h.measure_preimage hA.nullMeasurableSet

/-- A measure $\mu$ on $\mathbb{N} \to \alpha$ has asymptotic mean $Q$ if $Q$ is a probability
measure and for every measurable set $A \subseteq \mathbb{N} \to \alpha$, the Cesàro shift averages
$\frac{1}{T}\sum_{k=0}^{T-1} \mu(\theta^{-k}(A))$ converge to $Q(A)$. -/
def HasAsymptoticMean (μ Q : Measure (ℕ → α)) : Prop :=
  IsProbabilityMeasure Q ∧
    ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A →
      Tendsto
        (fun T : ℕ ↦
          (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, μ.real ((TauCeti.Probability.shift α)^[k] ⁻¹' A))
        atTop (𝓝 (Q.real A))

lemma hasAsymptoticMean_def (μ Q : Measure (ℕ → α)) :
    HasAsymptoticMean μ Q =
      (IsProbabilityMeasure Q ∧
        ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A →
          Tendsto
            (fun T : ℕ ↦
              (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, μ.real ((TauCeti.Probability.shift α)^[k] ⁻¹' A))
            atTop (𝓝 (Q.real A))) :=
  rfl

@[simp, grind =]
lemma hasAsymptoticMean_iff (μ Q : Measure (ℕ → α)) :
    HasAsymptoticMean μ Q ↔
      IsProbabilityMeasure Q ∧
        ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A →
          Tendsto
            (fun T : ℕ ↦
              (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, μ.real ((TauCeti.Probability.shift α)^[k] ⁻¹' A))
            atTop (𝓝 (Q.real A)) :=
  Iff.rfl

/-- A measure $\mu$ on $\mathbb{N} \to \alpha$ is asymptotically mean stationary (AMS) if it admits
an asymptotic mean probability measure $Q$. -/
def IsAMSMeasure (μ : Measure (ℕ → α)) : Prop :=
  ∃ Q, HasAsymptoticMean μ Q

lemma isAMSMeasure_def (μ : Measure (ℕ → α)) :
    IsAMSMeasure μ = ∃ Q, HasAsymptoticMean μ Q :=
  rfl

@[simp, grind =]
lemma isAMSMeasure_iff (μ : Measure (ℕ → α)) :
    IsAMSMeasure μ ↔ ∃ Q, HasAsymptoticMean μ Q :=
  Iff.rfl

/-- The asymptotic mean $Q$ in `HasAsymptoticMean μ Q` is a probability measure. -/
theorem HasAsymptoticMean.isProbabilityMeasure {μ Q : Measure (ℕ → α)}
    (h : HasAsymptoticMean μ Q) : IsProbabilityMeasure Q :=
  h.1

/-- Any measure possessing an asymptotic mean is asymptotically mean stationary. -/
theorem HasAsymptoticMean.isAMSMeasure {μ Q : Measure (ℕ → α)}
    (h : HasAsymptoticMean μ Q) : IsAMSMeasure μ :=
  ⟨Q, h⟩

/-- Uniqueness of the asymptotic mean of a path-space measure $\mu$. -/
theorem HasAsymptoticMean.unique {μ Q₁ Q₂ : Measure (ℕ → α)}
    (h₁ : HasAsymptoticMean μ Q₁) (h₂ : HasAsymptoticMean μ Q₂) : Q₁ = Q₂ := by
  have _ : IsProbabilityMeasure Q₁ := h₁.1
  have _ : IsProbabilityMeasure Q₂ := h₂.1
  refine Measure.ext fun A hA ↦ ?_
  have hreal : Q₁.real A = Q₂.real A := tendsto_nhds_unique (h₁.2 hA) (h₂.2 hA)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q₁ A) (measure_ne_top Q₂ A)).mp hreal

/-- The asymptotic mean $Q$ of any finite path-space measure $\mu$ is stationary under the left
shift. -/
theorem HasAsymptoticMean.isStationaryMeasure {μ Q : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : HasAsymptoticMean μ Q) : IsStationaryMeasure Q := by
  have _ : IsProbabilityMeasure Q := h.1
  intro A hA
  have hA_shift : MeasurableSet ((TauCeti.Probability.shift α) ⁻¹' A) :=
    hA.preimage TauCeti.Probability.measurable_shift
  let f : ℕ → ℝ := fun k ↦ μ.real ((TauCeti.Probability.shift α)^[k] ⁻¹' A)
  have hf_succ :
      ∀ k, μ.real ((TauCeti.Probability.shift α)^[k] ⁻¹' ((TauCeti.Probability.shift α) ⁻¹' A)) =
        f (k + 1) := by
    intro k
    have hpre :
        (TauCeti.Probability.shift α)^[k] ⁻¹' ((TauCeti.Probability.shift α) ⁻¹' A) =
          (TauCeti.Probability.shift α)^[k + 1] ⁻¹' A := by
      rw [← preimage_comp, ← iterate_succ' (TauCeti.Probability.shift α) k]
    simp only [f, hpre]
  have hlim_shift :
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f (k + 1))
        atTop (𝓝 (Q.real ((TauCeti.Probability.shift α) ⁻¹' A))) := by
    simpa only [hf_succ] using h.2 hA_shift
  have hlim_orig :
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f k)
        atTop (𝓝 (Q.real A)) :=
    h.2 hA
  have hbdd : ∀ k, |f k - f 0| ≤ μ.real univ := by
    intro k
    have hk0 : 0 ≤ f k := measureReal_nonneg
    have hku : f k ≤ μ.real univ := measureReal_mono (subset_univ _)
    have h00 : 0 ≤ f 0 := measureReal_nonneg
    have h0u : f 0 ≤ μ.real univ := measureReal_mono (subset_univ _)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsub := hlim_shift.sub hlim_orig
  have hzero := tendsto_cesaro_shift_sub_zero hbdd
  have heq_real : Q.real ((TauCeti.Probability.shift α) ⁻¹' A) = Q.real A :=
    sub_eq_zero.mp (tendsto_nhds_unique hsub hzero)
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top Q ((TauCeti.Probability.shift α) ⁻¹' A)) (measure_ne_top Q A)).mp heq_real

/-- The left shift is measure-preserving with respect to the asymptotic mean $Q$ of a finite
measure $\mu$. -/
theorem HasAsymptoticMean.measurePreserving_shift {μ Q : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : HasAsymptoticMean μ Q) : MeasurePreserving (TauCeti.Probability.shift α) Q Q :=
  (isStationaryMeasure_iff_measurePreserving Q).mp h.isStationaryMeasure

/-- Every stationary probability measure on $\mathbb{N} \to \alpha$ is its own asymptotic mean. -/
theorem HasAsymptoticMean.of_isStationaryMeasure {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (h : IsStationaryMeasure μ) : HasAsymptoticMean μ μ := by
  refine ⟨inferInstance, fun A hA ↦ ?_⟩
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
    (isStationaryMeasure_iff_measurePreserving μ).mp h
  have hconst : ∀ k, μ.real ((TauCeti.Probability.shift α)^[k] ⁻¹' A) = μ.real A := by
    intro k
    simp only [measureReal_def, (hmp.iterate k).measure_preimage hA.nullMeasurableSet]
  simpa only [hconst] using tendsto_cesaro_const (μ.real A)

private lemma measureReal_eq_of_preimage_eq_aux {μ Q : Measure (ℕ → α)}
    (h : HasAsymptoticMean μ Q) {A : Set (ℕ → α)} (hA : MeasurableSet A)
    (hinv : (TauCeti.Probability.shift α) ⁻¹' A = A) :
    μ.real A = Q.real A := by
  have hiter : ∀ k, (TauCeti.Probability.shift α)^[k] ⁻¹' A = A :=
    fun k ↦ IsFixedPt.preimage_iterate hinv k
  have hlim :
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ _k ∈ Finset.range T, μ.real A)
        atTop (𝓝 (Q.real A)) := by
    simpa only [hiter] using h.2 hA
  exact tendsto_nhds_unique (tendsto_cesaro_const (μ.real A)) hlim

/-- **Invariant-set agreement (measure form)**: a probability measure $\mu$ and its asymptotic mean
$Q$ assign equal measure to every measurable strictly shift-invariant event
$\theta^{-1}(A) = A$. -/
theorem HasAsymptoticMean.measure_eq_of_preimage_eq {μ Q : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (h : HasAsymptoticMean μ Q) {A : Set (ℕ → α)}
    (hA : MeasurableSet A) (hinv : (TauCeti.Probability.shift α) ⁻¹' A = A) :
    μ A = Q A := by
  have _ : IsProbabilityMeasure Q := h.1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top Q A)).mp
    (measureReal_eq_of_preimage_eq_aux h hA hinv)

/-- **Invariant-set agreement (real-valued form)**: a probability measure $\mu$ and its asymptotic
mean $Q$ assign equal real-valued measure to every measurable strictly shift-invariant event
$\theta^{-1}(A) = A$. -/
theorem HasAsymptoticMean.measureReal_eq_of_preimage_eq {μ Q : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (h : HasAsymptoticMean μ Q) {A : Set (ℕ → α)}
    (hA : MeasurableSet A) (hinv : (TauCeti.Probability.shift α) ⁻¹' A = A) :
    μ.real A = Q.real A := by
  simp only [measureReal_def, h.measure_eq_of_preimage_eq hA hinv]

/-- Single-coordinate marginal $Q \circ \pi_0^{-1}$ on $\alpha$ of a path-space measure $Q$ on
$\mathbb{N} \to \alpha$. -/
noncomputable def coordMarginal (Q : Measure (ℕ → α)) : Measure α :=
  Q.map (fun x ↦ x 0)

lemma coordMarginal_def (Q : Measure (ℕ → α)) :
    coordMarginal Q = Q.map (fun x ↦ x 0) :=
  rfl

@[simp, grind =]
lemma coordMarginal_apply (Q : Measure (ℕ → α)) {B : Set α} (hB : MeasurableSet B) :
    coordMarginal Q B = Q {x : ℕ → α | x 0 ∈ B} := by
  rw [coordMarginal_def, Measure.map_apply (measurable_pi_apply 0) hB]
  rfl

@[simp, grind =]
lemma measureReal_coordMarginal_apply (Q : Measure (ℕ → α)) {B : Set α} (hB : MeasurableSet B) :
    (coordMarginal Q).real B = Q.real {x : ℕ → α | x 0 ∈ B} := by
  simp only [measureReal_def, coordMarginal_apply Q hB]

/-- The single-coordinate marginal of a probability measure on path space is a probability
measure. -/
instance instIsProbabilityMeasureCoordMarginal (Q : Measure (ℕ → α)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (coordMarginal Q) := by
  rw [coordMarginal_def]
  infer_instance

/-- For a stationary measure $Q$ on $\mathbb{N} \to \alpha$, the $k$-th coordinate marginal
$Q \circ \pi_k^{-1}$ coincides with `coordMarginal Q` for every $k \in \mathbb{N}$. -/
theorem IsStationaryMeasure.map_eval_eq_coordMarginal {Q : Measure (ℕ → α)}
    (hQ : IsStationaryMeasure Q) (k : ℕ) :
    Q.map (fun x ↦ x k) = coordMarginal Q := by
  have hmp : MeasurePreserving (TauCeti.Probability.shift α) Q Q :=
    (isStationaryMeasure_iff_measurePreserving Q).mp hQ
  have hcomp :
      (fun x : ℕ → α ↦ x k) = (fun x : ℕ → α ↦ x 0) ∘ (TauCeti.Probability.shift α)^[k] := by
    funext x
    simp only [comp_apply, TauCeti.Probability.shift_iterate_apply, Nat.zero_add]
  rw [hcomp,
    ← Measure.map_map (measurable_pi_apply 0) (TauCeti.Probability.measurable_shift_iterate k),
    (hmp.iterate k).map_eq, coordMarginal_def]

/-- A measure $\mu$ on $\mathbb{N} \to \alpha$ is ergodic if it is shift-stationary and every
measurable strictly shift-invariant set $\theta^{-1}(A) = A$ has measure $0$ or $1$. -/
def IsErgodicMeasure (μ : Measure (ℕ → α)) : Prop :=
  IsStationaryMeasure μ ∧
    ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A →
      (TauCeti.Probability.shift α) ⁻¹' A = A → μ A = 0 ∨ μ A = 1

lemma isErgodicMeasure_def (μ : Measure (ℕ → α)) :
    IsErgodicMeasure μ =
      (IsStationaryMeasure μ ∧
        ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A →
          (TauCeti.Probability.shift α) ⁻¹' A = A → μ A = 0 ∨ μ A = 1) :=
  rfl

@[simp, grind =]
lemma isErgodicMeasure_iff (μ : Measure (ℕ → α)) :
    IsErgodicMeasure μ ↔
      IsStationaryMeasure μ ∧
        ∀ ⦃A : Set (ℕ → α)⦄, MeasurableSet A →
          (TauCeti.Probability.shift α) ⁻¹' A = A → μ A = 0 ∨ μ A = 1 :=
  Iff.rfl

/-- For a probability measure $\mu$ on $\mathbb{N} \to \alpha$, `IsErgodicMeasure` is equivalent
to `Ergodic (TauCeti.Probability.shift α) μ`. -/
theorem isErgodicMeasure_iff_ergodic {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ] :
    IsErgodicMeasure μ ↔ Ergodic (TauCeti.Probability.shift α) μ := by
  constructor
  · intro h
    have hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ :=
      (isStationaryMeasure_iff_measurePreserving μ).mp h.1
    refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff']
    rcases h.2 hA hinv with h0 | h1
    · exact Or.inl (ae_eq_empty.mpr h0)
    · have hc : μ Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr h1
      exact Or.inr (ae_eq_univ.mpr hc)
  · intro h
    refine ⟨(isStationaryMeasure_iff_measurePreserving μ).mpr h.toMeasurePreserving,
      fun A hA hinv ↦ h.prob_eq_zero_or_one hA.nullMeasurableSet (by rw [hinv])⟩

/-- A measure $\mu$ on $\mathbb{N} \to \alpha$ is AMS ergodic with asymptotic mean $Q$ if $Q$ is the
asymptotic mean of $\mu$ and $Q$ is shift-ergodic. -/
def IsAMSErgodicWith (μ Q : Measure (ℕ → α)) : Prop :=
  HasAsymptoticMean μ Q ∧ IsErgodicMeasure Q

lemma isAMSErgodicWith_def (μ Q : Measure (ℕ → α)) :
    IsAMSErgodicWith μ Q = (HasAsymptoticMean μ Q ∧ IsErgodicMeasure Q) :=
  rfl

@[simp, grind =]
lemma isAMSErgodicWith_iff (μ Q : Measure (ℕ → α)) :
    IsAMSErgodicWith μ Q ↔ HasAsymptoticMean μ Q ∧ IsErgodicMeasure Q :=
  Iff.rfl

/-- A measure $\mu$ on $\mathbb{N} \to \alpha$ is AMS ergodic if it admits an ergodic asymptotic
mean $Q$. -/
def IsAMSErgodic (μ : Measure (ℕ → α)) : Prop :=
  ∃ Q, IsAMSErgodicWith μ Q

lemma isAMSErgodic_def (μ : Measure (ℕ → α)) :
    IsAMSErgodic μ = ∃ Q, IsAMSErgodicWith μ Q :=
  rfl

@[simp, grind =]
lemma isAMSErgodic_iff (μ : Measure (ℕ → α)) :
    IsAMSErgodic μ ↔ ∃ Q, IsAMSErgodicWith μ Q :=
  Iff.rfl

/-- Any measure satisfying `IsAMSErgodicWith μ Q` is AMS ergodic. -/
theorem IsAMSErgodicWith.isAMSErgodic {μ Q : Measure (ℕ → α)} (h : IsAMSErgodicWith μ Q) :
    IsAMSErgodic μ :=
  ⟨Q, h⟩

/-- Any AMS ergodic measure is asymptotically mean stationary. -/
theorem IsAMSErgodic.isAMSMeasure {μ : Measure (ℕ → α)} (h : IsAMSErgodic μ) :
    IsAMSMeasure μ :=
  let ⟨Q, hQ⟩ := h
  ⟨Q, hQ.1⟩

/-- Every shift-ergodic probability measure on $\mathbb{N} \to \alpha$ is AMS ergodic with itself
as asymptotic mean. -/
theorem IsAMSErgodicWith.of_ergodic {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (h : Ergodic (TauCeti.Probability.shift α) μ) : IsAMSErgodicWith μ μ := by
  have herg : IsErgodicMeasure μ := isErgodicMeasure_iff_ergodic.mpr h
  exact ⟨HasAsymptoticMean.of_isStationaryMeasure herg.1, herg⟩

end PathStability

/-! ### Pointwise ergodic theorem and sample-path AMS indicator convergence -/

section SamplePathErgodic

/-- **Pointwise Ergodic Theorem**: for an ergodic transformation $T : \Omega \to \Omega$ of a
probability space $(\Omega, \mathcal{F}, P)$ and an integrable real-valued observable
$g : \Omega \to \mathbb{R}$, the Cesàro time averages $\frac{1}{n}\sum_{k=0}^{n-1} g(T^k \omega)$
converge $P$-almost surely to $\int_\Omega g\,\mathrm{d}P$. -/
theorem pointwise_ergodic_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P) {g : Ω → ℝ}
    (hg : Integrable g P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] ω))
        atTop (𝓝 (∫ x, g x ∂P)) := by
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul] using
    hT.ae_tendsto_bochner_birkhoffAverage_integral hg

private lemma measurableSet_cesaro_indicator_tendsto {α : Type*} [MeasurableSpace α]
    {B : Set α} (hB : MeasurableSet B) (c : ℝ) :
    MeasurableSet
      {x : ℕ → α |
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (x k))
          atTop (𝓝 c)} := by
  refine measurableSet_tendsto (𝓝 c) fun T ↦ ?_
  refine measurable_const.mul (Finset.measurable_sum (Finset.range T) fun k _ ↦ ?_)
  exact (measurable_const.indicator hB).comp (measurable_pi_apply k)

private lemma preimage_shift_cesaro_indicator_tendsto {α : Type*} (B : Set α) (c : ℝ) :
    (TauCeti.Probability.shift α) ⁻¹'
        {x : ℕ → α |
          Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (x k))
            atTop (𝓝 c)} =
      {x : ℕ → α |
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (x k))
          atTop (𝓝 c)} := by
  ext x
  let f : ℕ → ℝ := fun k ↦ B.indicator (1 : α → ℝ) (x k)
  have hf_bdd : ∀ k, |f k - f 0| ≤ 1 := by
    intro k
    have hk0 : 0 ≤ f k := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hk1 : f k ≤ 1 := indicator_le_self' (fun _ _ ↦ zero_le_one) _
    have h00 : 0 ≤ f 0 := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h01 : f 0 ≤ 1 := indicator_le_self' (fun _ _ ↦ zero_le_one) _
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hdiff :
      Tendsto
        (fun T : ℕ ↦
          (T : ℝ)⁻¹ * (∑ k ∈ Finset.range T, f (k + 1)) -
            (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f k)
        atTop (𝓝 0) :=
    tendsto_cesaro_shift_sub_zero hf_bdd
  simp only [mem_preimage, mem_ofPred_eq, TauCeti.Probability.shift_apply]
  change Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f (k + 1)) atTop (𝓝 c) ↔
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f k) atTop (𝓝 c)
  constructor
  · intro hshift
    have hsub := hshift.sub hdiff
    rw [sub_zero] at hsub
    exact hsub.congr fun T ↦ by ring
  · intro horig
    have hadd := horig.add hdiff
    rw [add_zero] at hadd
    exact hadd.congr fun T ↦ by ring

/-- **Sample-path Cesàro convergence for AMS ergodic path measures**: if a probability measure
$\mu$ on $\mathbb{N} \to \alpha$ is AMS ergodic with asymptotic mean $Q$, then for every measurable
set $B \subseteq \alpha$, the set of paths whose empirical occupation frequency in $B$ converges to
$(\mathrm{coordMarginal}\,Q)(B)$ has $\mu$-measure $1$. -/
theorem ams_ergodic_indicator_tendsto {α : Type*} [MeasurableSpace α]
    {μ Q : Measure (ℕ → α)} [IsProbabilityMeasure μ] (hμ : IsAMSErgodicWith μ Q)
    {B : Set α} (hB : MeasurableSet B) :
    μ {x : ℕ → α |
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (x k))
        atTop (𝓝 ((coordMarginal Q).real B))} = 1 := by
  have _ : IsProbabilityMeasure Q := hμ.1.1
  have herg : Ergodic (TauCeti.Probability.shift α) Q := isErgodicMeasure_iff_ergodic.mp hμ.2
  let c : ℝ := (coordMarginal Q).real B
  let S : Set (ℕ → α) :=
    {x : ℕ → α |
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (x k))
        atTop (𝓝 c)}
  have hS_meas : MeasurableSet S := measurableSet_cesaro_indicator_tendsto hB c
  have hS_inv : (TauCeti.Probability.shift α) ⁻¹' S = S :=
    preimage_shift_cesaro_indicator_tendsto B c
  let A₀ : Set (ℕ → α) := {x : ℕ → α | x 0 ∈ B}
  have hA₀_meas : MeasurableSet A₀ := hB.preimage (measurable_pi_apply 0)
  let g : (ℕ → α) → ℝ := A₀.indicator (1 : (ℕ → α) → ℝ)
  have hg_int : Integrable g Q := (integrable_const (1 : ℝ)).indicator hA₀_meas
  have hg_int_eq : ∫ x, g x ∂Q = c := by
    rw [integral_indicator_one hA₀_meas]
    exact (measureReal_coordMarginal_apply Q hB).symm
  have hg_iter : ∀ (x : ℕ → α) (k : ℕ),
      g ((TauCeti.Probability.shift α)^[k] x) = B.indicator (1 : α → ℝ) (x k) := by
    intro x k
    classical
    simp only [g, A₀, indicator_apply, mem_ofPred_eq, TauCeti.Probability.shift_iterate_apply,
      Nat.zero_add, Pi.one_apply]
  have hQ_ae : ∀ᵐ x ∂Q, x ∈ S := by
    filter_upwards [pointwise_ergodic_theorem herg hg_int] with x hx
    rw [hg_int_eq] at hx
    simpa only [S, mem_ofPred_eq, hg_iter] using hx
  have hQ_one : Q S = 1 := (mem_ae_iff_prob_eq_one hS_meas).mp hQ_ae
  rw [hμ.1.measure_eq_of_preimage_eq hS_meas hS_inv]
  exact hQ_one

/-- **Sample-path Cesàro convergence for AMS ergodic stochastic processes**: if $X : \mathbb{N} \to
\Omega \to \alpha$ is a measurable process on a probability space $(\Omega, \mathcal{F}, P)$ whose
path law is AMS ergodic with asymptotic mean $Q$, then for every measurable set
$B \subseteq \alpha$, $\frac{1}{T}\sum_{k=0}^{T-1} \mathbf{1}_B(X_k(\omega)) \to
(\mathrm{coordMarginal}\,Q)(B)$ holds $P$-almost surely. -/
theorem ams_ergodic_process_indicator_ae {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hX : ∀ t, Measurable (X t))
    {Q : Measure (ℕ → α)} (hAMS : IsAMSErgodicWith (TauCeti.Probability.pathLaw P X) Q)
    {B : Set α} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (X k ω))
        atTop (𝓝 ((coordMarginal Q).real B)) := by
  let Φ : Ω → (ℕ → α) := fun ω k ↦ X k ω
  have hΦ : Measurable Φ := Measurable.of_eval hX
  have _ : IsProbabilityMeasure (TauCeti.Probability.pathLaw P X) := by
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  let S : Set (ℕ → α) :=
    {x : ℕ → α |
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, B.indicator (1 : α → ℝ) (x k))
        atTop (𝓝 ((coordMarginal Q).real B))}
  have hS_meas : MeasurableSet S :=
    measurableSet_cesaro_indicator_tendsto hB ((coordMarginal Q).real B)
  have hpath : TauCeti.Probability.pathLaw P X S = 1 :=
    ams_ergodic_indicator_tendsto hAMS hB
  rw [TauCeti.Probability.pathLaw_def, Measure.map_apply hΦ hS_meas] at hpath
  exact (mem_ae_iff_prob_eq_one (hS_meas.preimage hΦ)).mpr hpath

end SamplePathErgodic

/-! ### Bounded orthogonal strong law and joint state-noise ergodic averages -/

section OrthogonalSLLN

private lemma integral_sq_sum_le_of_orthogonal_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ → Ω → ℝ}
    (hd_meas : ∀ t, Measurable (d t))
    (hd_bdd : ∀ t ω, |d t ω| ≤ 1)
    (hd_orth : ∀ s t, s < t → ∫ ω, d s ω * d t ω ∂P = 0) :
    ∀ n : ℕ, ∫ ω, (∑ t ∈ Finset.range n, d t ω) ^ 2 ∂P ≤ (n : ℝ) := by
  have hd_memLp : ∀ t, MemLp (d t) 2 P := fun t ↦
    MemLp.of_bound (hd_meas t).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd t ω)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range n, d t ω
    have hS_memLp : MemLp S 2 P := memLp_finsetSum (Finset.range n) fun t _ ↦ hd_memLp t
    have hSn_int : Integrable (fun ω ↦ (S ω) ^ 2) P := hS_memLp.integrable_sq
    have hdn_int : Integrable (fun ω ↦ (d n ω) ^ 2) P := (hd_memLp n).integrable_sq
    have hcross_int : Integrable (fun ω ↦ S ω * d n ω) P :=
      hS_memLp.integrable_mul (hd_memLp n)
    have hcross_zero : ∫ ω, S ω * d n ω ∂P = 0 := by
      have hexp : (fun ω ↦ S ω * d n ω) = fun ω ↦ ∑ s ∈ Finset.range n, d s ω * d n ω := by
        funext ω
        exact Finset.sum_mul (Finset.range n) (fun s ↦ d s ω) (d n ω)
      rw [hexp, integral_finsetSum (Finset.range n) (f := fun s ω ↦ d s ω * d n ω) fun s _ ↦
        (hd_memLp s).integrable_mul (hd_memLp n)]
      exact Finset.sum_eq_zero fun s hs ↦ hd_orth s n (Finset.mem_range.mp hs)
    have hdn_le : ∫ ω, (d n ω) ^ 2 ∂P ≤ 1 := by
      calc ∫ ω, (d n ω) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
            refine integral_mono hdn_int (integrable_const 1) fun ω ↦ ?_
            rw [← sq_abs, sq]
            simpa only [one_mul] using
              mul_le_mul (hd_bdd n ω) (hd_bdd n ω) (abs_nonneg _) zero_le_one
        _ = 1 := by simp
    calc ∫ ω, (∑ t ∈ Finset.range (n + 1), d t ω) ^ 2 ∂P
        = ∫ ω, (((S ω) ^ 2 + 2 * (S ω * d n ω)) + (d n ω) ^ 2) ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [Finset.sum_range_succ]
            ring
      _ = ∫ ω, ((S ω) ^ 2 + 2 * (S ω * d n ω)) ∂P + ∫ ω, (d n ω) ^ 2 ∂P :=
            integral_add (hSn_int.add (hcross_int.const_mul 2)) hdn_int
      _ = (∫ ω, (S ω) ^ 2 ∂P + 2 * ∫ ω, S ω * d n ω ∂P) + ∫ ω, (d n ω) ^ 2 ∂P := by
            rw [integral_add hSn_int (hcross_int.const_mul 2), integral_const_mul]
      _ ≤ (n : ℝ) + 1 := by
            rw [hcross_zero, mul_zero, add_zero]
            exact add_le_add ih hdn_le
      _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma tendsto_cesaro_of_tendsto_sq_of_bounded {u : ℕ → ℝ}
    (hu_bdd : ∀ t, |u t| ≤ 1)
    (hsq : Tendsto (fun m : ℕ ↦ ((m ^ 2 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (m ^ 2), u t)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t) atTop (𝓝 0) := by
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun T hT ↦ Nat.le_sqrt.mpr hT⟩
  have hrem_zero : Tendsto (fun T : ℕ ↦ (2 : ℝ) * (Nat.sqrt T : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [comp_apply, mul_zero] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hsqrt_atTop).const_mul
        (2 : ℝ)
  have hsq_norm :
      Tendsto
        (fun T : ℕ ↦
          |(((Nat.sqrt T ^ 2 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (Nat.sqrt T ^ 2), u t)|)
        atTop (𝓝 0) := by
    simpa only [comp_apply, abs_zero] using (hsq.comp hsqrt_atTop).abs
  have hmaj :
      Tendsto
        (fun T : ℕ ↦
          (2 : ℝ) * (Nat.sqrt T : ℝ)⁻¹ +
            |(((Nat.sqrt T ^ 2 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (Nat.sqrt T ^ 2), u t)|)
        atTop (𝓝 0) := by
    simpa only [add_zero] using hrem_zero.add hsq_norm
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with T hT
  let m : ℕ := Nat.sqrt T
  have hm_pos : 1 ≤ m := Nat.sqrt_pos.mpr (by omega)
  have hm_mul : m * m ≤ T := Nat.sqrt_le T
  have hm_le : m ^ 2 ≤ T := by simpa only [sq] using hm_mul
  have hT_mul : T < (m + 1) * (m + 1) := Nat.lt_succ_sqrt T
  have hsucc_expand : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  let r : ℕ := T - m ^ 2
  have hTr : m ^ 2 + r = T := Nat.add_sub_of_le hm_le
  have hTr_mul : m * m + r = T := by simpa only [sq] using hTr
  have hr_le : r ≤ 2 * m := by omega
  have htail :
      |∑ t ∈ Finset.range T, u t - ∑ t ∈ Finset.range (m ^ 2), u t| ≤ 2 * (m : ℝ) := by
    have hsplit :
        ∑ t ∈ Finset.range T, u t - ∑ t ∈ Finset.range (m ^ 2), u t =
          ∑ i ∈ Finset.range r, u (m ^ 2 + i) := by
      rw [← hTr, Finset.sum_range_add]
      ring
    rw [hsplit]
    calc |∑ i ∈ Finset.range r, u (m ^ 2 + i)|
        ≤ ∑ i ∈ Finset.range r, |u (m ^ 2 + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hu_bdd (m ^ 2 + i)
      _ = (r : ℝ) := by simp
      _ ≤ 2 * (m : ℝ) := by exact_mod_cast hr_le
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hm_pos
  have hinv_le : (T : ℝ)⁻¹ ≤ ((m ^ 2 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ hm2_pos (by exact_mod_cast hm_le)
  have hdecomp :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t =
        (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, u t - ∑ t ∈ Finset.range (m ^ 2), u t) +
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range (m ^ 2), u t := by
    ring
  rw [Real.norm_eq_abs, hdecomp]
  calc |(T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, u t - ∑ t ∈ Finset.range (m ^ 2), u t) +
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.range (m ^ 2), u t|
      ≤ |(T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, u t - ∑ t ∈ Finset.range (m ^ 2), u t)| +
          |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range (m ^ 2), u t| := abs_add_le _ _
    _ = (T : ℝ)⁻¹ * |∑ t ∈ Finset.range T, u t - ∑ t ∈ Finset.range (m ^ 2), u t| +
          (T : ℝ)⁻¹ * |∑ t ∈ Finset.range (m ^ 2), u t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((m ^ 2 : ℕ) : ℝ)⁻¹ * (2 * (m : ℝ)) +
          ((m ^ 2 : ℕ) : ℝ)⁻¹ * |∑ t ∈ Finset.range (m ^ 2), u t| := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hinv_le htail (abs_nonneg _) (inv_nonneg.mpr hm2_pos.le)
        · exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    _ = (2 : ℝ) * (m : ℝ)⁻¹ + |(((m ^ 2 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (m ^ 2), u t)| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm2_pos.le)]
        congr 1
        rw [Nat.cast_pow]
        field_simp [hm_cast_pos.ne']

/-- **Bounded Orthogonal Strong Law of Large Numbers**: on a probability space
$(\Omega, \mathcal{F}, P)$, if $(d_t)_{t \in \mathbb{N}}$ is a sequence of measurable random
variables satisfying $|d_t(\omega)| \le 1$, $\int_\Omega d_t\,\mathrm{d}P = 0$, and
$\int_\Omega d_s d_t\,\mathrm{d}P = 0$ whenever $s < t$, then
$\frac{1}{T}\sum_{t=0}^{T-1} d_t(\omega) \to 0$ holds $P$-almost surely. -/
theorem tendsto_cesaro_of_orthogonal_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ → Ω → ℝ}
    (hd_meas : ∀ t, Measurable (d t))
    (hd_bdd : ∀ t ω, |d t ω| ≤ 1)
    (hd_zero : ∀ t, ∫ ω, d t ω ∂P = 0)
    (hd_orth : ∀ s t, s < t → ∫ ω, d s ω * d t ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t ω) atTop (𝓝 0) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ t ∈ Finset.range n, d t ω
  have hd_memLp : ∀ t, MemLp (d t) 2 P := fun t ↦
    MemLp.of_bound (hd_meas t).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd t ω)
  have hS_memLp : ∀ n, MemLp (S n) 2 P := fun n ↦
    memLp_finsetSum (Finset.range n) fun t _ ↦ hd_memLp t
  have hS_zero : ∀ n, P[S n] = 0 := by
    intro n
    simp only [S]
    rw [integral_finsetSum (Finset.range n) fun t _ ↦ (hd_memLp t).integrable one_le_two]
    exact Finset.sum_eq_zero fun t _ ↦ hd_zero t
  have hS_var : ∀ n, variance (S n) P ≤ (n : ℝ) := by
    intro n
    exact (variance_le_expectation_sq (hS_memLp n).aestronglyMeasurable).trans
      (integral_sq_sum_le_of_orthogonal_bounded hd_meas hd_bdd hd_orth n)
  have hbc : ∀ k : ℕ,
      ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
        |(((m ^ 2 : ℕ) : ℝ)⁻¹ * S (m ^ 2) ω)| < ((k + 1 : ℕ) : ℝ)⁻¹ := by
    intro k
    let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun m ↦
      if m = 0 then ∅ else {ω : Ω | ε ≤ |(((m ^ 2 : ℕ) : ℝ)⁻¹ * S (m ^ 2) ω)|}
    have hE_le : ∀ m : ℕ, P (E m) ≤ ENNReal.ofReal (ε⁻¹ ^ 2 * ((m : ℝ) ^ 2)⁻¹) := by
      intro m
      by_cases hm : m = 0
      · simp [E, hm]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have hm2_pos : (0 : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hm_pos
        have hm_cast_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hset :
            E m = {ω : Ω | ε * ((m ^ 2 : ℕ) : ℝ) ≤ |S (m ^ 2) ω - P[S (m ^ 2)]|} := by
          simp only [E, hm, ↓reduceIte, hS_zero (m ^ 2), sub_zero]
          ext ω
          simp only [mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr hm2_pos)]
          constructor
          · intro h
            calc ε * ((m ^ 2 : ℕ) : ℝ)
                ≤ (((m ^ 2 : ℕ) : ℝ)⁻¹ * |S (m ^ 2) ω|) * ((m ^ 2 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right h hm2_pos.le
              _ = |S (m ^ 2) ω| := by field_simp [hm2_pos.ne']
          · intro h
            calc ε = ((m ^ 2 : ℕ) : ℝ)⁻¹ * (ε * ((m ^ 2 : ℕ) : ℝ)) := by field_simp [hm2_pos.ne']
              _ ≤ ((m ^ 2 : ℕ) : ℝ)⁻¹ * |S (m ^ 2) ω| :=
                  mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm2_pos.le)
        rw [hset]
        calc P {ω : Ω | ε * ((m ^ 2 : ℕ) : ℝ) ≤ |S (m ^ 2) ω - P[S (m ^ 2)]|}
            ≤ ENNReal.ofReal (variance (S (m ^ 2)) P / (ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2) :=
              meas_ge_le_variance_div_sq (hS_memLp (m ^ 2)) (mul_pos hε hm2_pos)
          _ ≤ ENNReal.ofReal (((m ^ 2 : ℕ) : ℝ) / (ε * ((m ^ 2 : ℕ) : ℝ)) ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              exact div_le_div_of_nonneg_right (hS_var (m ^ 2)) (sq_nonneg _)
          _ = ENNReal.ofReal (ε⁻¹ ^ 2 * ((m : ℝ) ^ 2)⁻¹) := by
              congr 1
              rw [Nat.cast_pow]
              field_simp [hε.ne', hm_cast_ne]
    have hsum_real : Summable (fun m : ℕ ↦ ε⁻¹ ^ 2 * ((m : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (ε⁻¹ ^ 2)
    have hsum_ne_top : (∑' m : ℕ, P (E m)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    filter_upwards [hω, eventually_ne_atTop 0] with m hm hm0
    simp only [E, hm0, ↓reduceIte, mem_ofPred_eq, not_le] at hm
    exact hm
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  refine tendsto_cesaro_of_tendsto_sq_of_bounded (fun t ↦ hd_bdd t ω) ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ < δ := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN m hm).trans hk_inv

/-- **Joint State-Noise Sample-Path Ergodic Theorem**: on a probability space
$(\Omega, \mathcal{F}, P)$, let $X : \mathbb{N} \to \Omega \to \alpha$ be a measurable state
process whose path law is AMS ergodic with asymptotic mean $Q$, and let
$w : \mathbb{N} \to \Omega \to W$ be a measurable noise process with common marginal law $\nu$
such that at each step $t$, $w_t$ is independent of $((X_s, w_s)_{s < t}, X_t)$. Then for any
measurable sets $B \subseteq \alpha$ and $V \subseteq W$,
$\frac{1}{T}\sum_{t=0}^{T-1} \mathbf{1}_B(X_t(\omega))\mathbf{1}_V(w_t(\omega)) \to
(\mathrm{coordMarginal}\,Q)(B) \cdot \nu(V)$ holds $P$-almost surely. -/
theorem joint_state_noise_indicator_tendsto {Ω α W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace W] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure W} [IsProbabilityMeasure ν] {X : ℕ → Ω → α} {w : ℕ → Ω → W}
    (hX : ∀ t, Measurable (X t)) (hw : ∀ t, Measurable (w t))
    {Q : Measure (ℕ → α)} (hAMS : IsAMSErgodicWith (TauCeti.Probability.pathLaw P X) Q)
    (hν : ∀ t, Measure.map (w t) P = ν)
    (hind : ∀ t, IndepFun (fun ω ↦ (fun s : Fin t ↦ (X s ω, w s ω), X t ω)) (w t) P)
    {B : Set α} (hB : MeasurableSet B) {V : Set W} (hV : MeasurableSet V) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun T : ℕ ↦
          (T : ℝ)⁻¹ *
            ∑ t ∈ Finset.range T,
              B.indicator (1 : α → ℝ) (X t ω) * V.indicator (1 : W → ℝ) (w t ω))
        atTop (𝓝 ((coordMarginal Q).real B * ν.real V)) := by
  let ψ : W → ℝ := fun y ↦ V.indicator (1 : W → ℝ) y - ν.real V
  have hψ_meas : Measurable ψ := (measurable_const.indicator hV).sub measurable_const
  let d : ℕ → Ω → ℝ := fun t ω ↦ B.indicator (1 : α → ℝ) (X t ω) * ψ (w t ω)
  have hd_meas : ∀ t, Measurable (d t) := fun t ↦
    ((measurable_const.indicator hB).comp (hX t)).mul (hψ_meas.comp (hw t))
  have hν_nonneg : 0 ≤ ν.real V := measureReal_nonneg
  have hν_le_one : ν.real V ≤ 1 := by
    calc ν.real V ≤ ν.real univ := measureReal_mono (subset_univ V)
      _ = 1 := probReal_univ
  have hd_bdd : ∀ t ω, |d t ω| ≤ 1 := by
    intro t ω
    have hB0 : 0 ≤ B.indicator (1 : α → ℝ) (X t ω) :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hB1 : B.indicator (1 : α → ℝ) (X t ω) ≤ 1 :=
      indicator_le_self' (fun _ _ ↦ zero_le_one) _
    have hψ_bdd : |ψ (w t ω)| ≤ 1 := by
      have hV0 : 0 ≤ V.indicator (1 : W → ℝ) (w t ω) :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hV1 : V.indicator (1 : W → ℝ) (w t ω) ≤ 1 :=
        indicator_le_self' (fun _ _ ↦ zero_le_one) _
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg hB0]
    calc B.indicator (1 : α → ℝ) (X t ω) * |ψ (w t ω)|
        ≤ 1 * 1 := mul_le_mul hB1 hψ_bdd (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hψ_int_zero : ∀ t, ∫ ω, ψ (w t ω) ∂P = 0 := by
    intro t
    have hpre_meas : MeasurableSet ((w t) ⁻¹' V) := hV.preimage (hw t)
    have hind_eq : (fun ω ↦ V.indicator (1 : W → ℝ) (w t ω)) = ((w t) ⁻¹' V).indicator 1 :=
      rfl
    have hpre_real : P.real ((w t) ⁻¹' V) = ν.real V := by
      rw [← hν t, measureReal_def, measureReal_def, Measure.map_apply (hw t) hV]
    simp only [ψ]
    rw [integral_sub ((integrable_const (1 : ℝ)).indicator hpre_meas |>.congr
        (Eventually.of_forall fun ω ↦ (congrFun hind_eq ω).symm))
        (integrable_const (ν.real V)),
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hind_eq ω),
      integral_indicator_one hpre_meas, hpre_real, integral_const, probReal_univ, one_smul,
      sub_self]
  have hd_zero : ∀ t, ∫ ω, d t ω ∂P = 0 := by
    intro t
    let Z : Ω → (Fin t → α × W) × α := fun ω ↦ (fun s : Fin t ↦ (X s ω, w s ω), X t ω)
    let φ : ((Fin t → α × W) × α) → ℝ := fun z ↦ B.indicator (1 : α → ℝ) z.2
    have hφ_meas : Measurable φ := (measurable_const.indicator hB).comp measurable_snd
    have hind_φψ : IndepFun (φ ∘ Z) (ψ ∘ w t) P := (hind t).comp hφ_meas hψ_meas
    have hZ_meas : Measurable Z :=
      (Measurable.of_eval fun s : Fin t ↦ (hX s.val).prodMk (hw s.val)).prodMk (hX t)
    have hmul := hind_φψ.integral_fun_mul_eq_mul_integral
      (hφ_meas.comp hZ_meas).aestronglyMeasurable (hψ_meas.comp (hw t)).aestronglyMeasurable
    change ∫ ω, (φ ∘ Z) ω * (ψ ∘ w t) ω ∂P = 0
    rw [hmul]
    change P[φ ∘ Z] * ∫ ω, ψ (w t ω) ∂P = 0
    rw [hψ_int_zero t, mul_zero]
  have hd_orth : ∀ s t, s < t → ∫ ω, d s ω * d t ω ∂P = 0 := by
    intro s t hst
    let s' : Fin t := ⟨s, hst⟩
    let Z : Ω → (Fin t → α × W) × α := fun ω ↦ (fun r : Fin t ↦ (X r ω, w r ω), X t ω)
    let Φ : ((Fin t → α × W) × α) → ℝ := fun z ↦
      (B.indicator (1 : α → ℝ) (z.1 s').1 * ψ (z.1 s').2) * B.indicator (1 : α → ℝ) z.2
    have hcoord : Measurable (fun z : (Fin t → α × W) × α ↦ z.1 s') :=
      (measurable_pi_apply s').comp measurable_fst
    have hΦ_meas : Measurable Φ :=
      (((measurable_const.indicator hB).comp (measurable_fst.comp hcoord)).mul
        (hψ_meas.comp (measurable_snd.comp hcoord))).mul
        ((measurable_const.indicator hB).comp measurable_snd)
    have hind_Φψ : IndepFun (Φ ∘ Z) (ψ ∘ w t) P := (hind t).comp hΦ_meas hψ_meas
    have hZ_meas : Measurable Z :=
      (Measurable.of_eval fun r : Fin t ↦ (hX r.val).prodMk (hw r.val)).prodMk (hX t)
    have hpt : (fun ω ↦ d s ω * d t ω) = fun ω ↦ (Φ ∘ Z) ω * (ψ ∘ w t) ω := by
      funext ω
      simp only [d, Z, Φ, s', comp_apply]
      ring
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hpt ω),
      hind_Φψ.integral_fun_mul_eq_mul_integral
        (hΦ_meas.comp hZ_meas).aestronglyMeasurable (hψ_meas.comp (hw t)).aestronglyMeasurable]
    change P[Φ ∘ Z] * ∫ ω, ψ (w t ω) ∂P = 0
    rw [hψ_int_zero t, mul_zero]
  filter_upwards [tendsto_cesaro_of_orthogonal_bounded hd_meas hd_bdd hd_zero hd_orth,
    ams_ergodic_process_indicator_ae hX hAMS hB] with ω hd_lim hX_lim
  have hcomb :
      Tendsto
        (fun T : ℕ ↦
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t ω) +
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.indicator (1 : α → ℝ) (X t ω)) * ν.real V)
        atTop (𝓝 (0 + (coordMarginal Q).real B * ν.real V)) :=
    hd_lim.add (hX_lim.mul_const (ν.real V))
  rw [zero_add] at hcomb
  refine hcomb.congr fun T ↦ ?_
  have hsum :
      (∑ t ∈ Finset.range T, d t ω) +
          (∑ t ∈ Finset.range T, B.indicator (1 : α → ℝ) (X t ω)) * ν.real V =
        ∑ t ∈ Finset.range T,
          B.indicator (1 : α → ℝ) (X t ω) * V.indicator (1 : W → ℝ) (w t ω) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [d, ψ]
    ring
  calc ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, d t ω) +
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.indicator (1 : α → ℝ) (X t ω)) * ν.real V
      = (T : ℝ)⁻¹ *
          ((∑ t ∈ Finset.range T, d t ω) +
            (∑ t ∈ Finset.range T, B.indicator (1 : α → ℝ) (X t ω)) * ν.real V) := by ring
    _ = (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.range T,
            B.indicator (1 : α → ℝ) (X t ω) * V.indicator (1 : W → ℝ) (w t ω) := by
        rw [hsum]

end OrthogonalSLLN

end Papers.arxiv_2109_01968
