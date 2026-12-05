module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, "Recursive Construction of
   a Nash Equilibrium in a Two-Player Nonzero-Sum Stopping Game with Asymmetric Information",
   arXiv:2112.06527, https://arxiv.org/abs/2112.06527, DOI: https://doi.org/10.1137/21m1465044.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.FamilyEssInf
public import PaperLib.Probability.OptimalStopping.SnellEnvelope
public import Mathlib.Probability.ConditionalProbability

import TauCeti.Probability.Process.StoppedValue

/-!
# Asymmetric-Information Stopping Game Definitions and Essential Supremum API

This module sets up the discrete-time finite-horizon two-player nonzero-sum stopping game with
asymmetric information from Section 2 of `arXiv:2112.06527`
(`main.tex`), together with a dual essential-supremum wrapper over
`MeasureTheory.familyEssInf`.

## Main declarations

* `Papers.arxiv_2112_06527.IsClassD`: $\mathbb{F}$-adapted processes satisfying
  $E[\max_{0 \le t \le T} |S_t|] < \infty$ (`isClassD_iff_integrable`).
* `Papers.arxiv_2112_06527.IsGameStoppingTime`: stopping times $\tau$ with
  $P(t \le \tau \le T) = 1$, plus `clampStoppingTime` bridging to
  `ProbabilityTheory.IsAdmissibleStoppingTime`.
* `Papers.arxiv_2112_06527.payoff1`, `Papers.arxiv_2112_06527.payoff2`,
  `Papers.arxiv_2112_06527.expectedUtility1` ($J_1$),
  `Papers.arxiv_2112_06527.expectedUtility2` ($J_2$), and
  `Papers.arxiv_2112_06527.IsNashEquilibrium`.
* `Papers.arxiv_2112_06527.enlargedFiltration`: the enlarged filtration $\mathbb{G}^\tau$.
* `Papers.arxiv_2112_06527.IsFamilyEssSup`, `Papers.arxiv_2112_06527.familyEssSup`:
  essential supremum of an arbitrary family of measurable functions via
  `MeasureTheory.familyEssInf`.

## Source correspondence

* `sec: description` (`main.tex:112-149`): `IsClassD`, `IsGameStoppingTime`, `payoff1`, `payoff2`,
  `expectedUtility1`, `expectedUtility2`, `IsNashEquilibrium`.
* `subsec: best-response` (`main.tex:157-162`): `enlargedFiltration`, `familyEssSup`.

## Formalization Notes

None in the definitions themselves.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2112_06527

section ClassD

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- An $\mathbb{R}$-valued process `S : ℕ → Ω → ℝ` belongs to class $\mathcal{D}$ on horizon
`T` with respect to filtration `ℱ` and measure `P` if `S` is strongly adapted to `ℱ` and
$\max_{0 \le t \le T} |S_t|$ is `P`-integrable. -/
def IsClassD (P : Measure Ω) (ℱ : Filtration ℕ m0) (T : ℕ) (S : ℕ → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ S ∧
    Integrable (fun ω ↦ (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
      (fun t ↦ |S t ω|)) P

/-- Definitional unfolding of `IsClassD`. -/
lemma isClassD_def (P : Measure Ω) (ℱ : Filtration ℕ m0) (T : ℕ) (S : ℕ → Ω → ℝ) :
    IsClassD P ℱ T S = (StronglyAdapted ℱ S ∧
      Integrable (fun ω ↦ (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun t ↦ |S t ω|)) P) := by
  simp only [IsClassD]

private lemma aestronglyMeasurable_finset_sup' {α : Type*} {P : Measure Ω}
    (s : Finset α) (hs : s.Nonempty) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a) P) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) P := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfn : (fun ω ↦ (insert a t).sup' hs (fun b ↦ f b ω)) =
          fun ω ↦ max (f a ω) (t.sup' ht (fun b ↦ f b ω)) := by
        ext ω
        exact Finset.sup'_insert ht (fun b ↦ f b ω)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a t)).sup
        (ih ht fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Characterization of `IsClassD` as strong adaptedness together with `P`-integrability of `S t`
for every date `t ≤ T`. -/
@[simp, grind =]
theorem isClassD_iff_integrable {P : Measure Ω} {ℱ : Filtration ℕ m0} {T : ℕ}
    {S : ℕ → Ω → ℝ} :
    IsClassD P ℱ T S ↔ StronglyAdapted ℱ S ∧ ∀ t ≤ T, Integrable (S t) P := by
  rw [isClassD_def]
  constructor
  · rintro ⟨hS_ad, hS_sup⟩
    refine ⟨hS_ad, fun t ht ↦ ?_⟩
    have hsm : AEStronglyMeasurable (S t) P := ((hS_ad t).mono (ℱ.le t)).aestronglyMeasurable
    refine hS_sup.mono hsm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_trans (abs_nonneg (S t ω))
      (Finset.le_sup' (fun k ↦ |S k ω|) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))))]
    exact Finset.le_sup' (fun k ↦ |S k ω|) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  · rintro ⟨hS_ad, hS_int⟩
    refine ⟨hS_ad, ?_⟩
    have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range (T + 1), |S t ω|) P := by
      have h0 : Integrable (∑ t ∈ Finset.range (T + 1), fun ω ↦ |S t ω|) P :=
        integrable_finsetSum' (Finset.range (T + 1)) fun t ht ↦
          (hS_int t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).abs
      exact h0.congr (ae_of_all P fun ω ↦ Finset.sum_apply ω (Finset.range (T + 1)) _)
    have hsup_meas : AEStronglyMeasurable
        (fun ω ↦ (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
          (fun t ↦ |S t ω|)) P :=
      aestronglyMeasurable_finset_sup' _ Finset.nonempty_range_add_one _ fun t _ ↦ by
        simpa only [Real.norm_eq_abs] using
          (((hS_ad t).mono (ℱ.le t)).norm).aestronglyMeasurable
    refine hsum_int.mono hsup_meas (ae_of_all P fun ω ↦ ?_)
    have hnn : 0 ≤ (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun t ↦ |S t ω|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun t ↦ |S t ω|) (Finset.mem_range.mpr (Nat.zero_lt_succ T)))
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg
      (Finset.sum_nonneg fun t _ ↦ abs_nonneg (S t ω))]
    refine Finset.sup'_le _ _ fun t ht ↦ ?_
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (S k ω)) ht

/-- A process in class $\mathcal{D}$ is strongly adapted to its filtration. -/
theorem IsClassD.stronglyAdapted {P : Measure Ω} {ℱ : Filtration ℕ m0} {T : ℕ}
    {S : ℕ → Ω → ℝ} (hS : IsClassD P ℱ T S) : StronglyAdapted ℱ S :=
  (isClassD_iff_integrable.mp hS).1

/-- Every time slice `S t` (`t ≤ T`) of a class-$\mathcal{D}$ process is `P`-integrable. -/
theorem IsClassD.integrable {P : Measure Ω} {ℱ : Filtration ℕ m0} {T : ℕ}
    {S : ℕ → Ω → ℝ} (hS : IsClassD P ℱ T S) {t : ℕ} (ht : t ≤ T) : Integrable (S t) P :=
  (isClassD_iff_integrable.mp hS).2 t ht

/-- Monotonicity of class $\mathcal{D}$ under enlarging the filtration. -/
theorem IsClassD.mono_filtration {P : Measure Ω} {𝒢 ℱ : Filtration ℕ m0} {T : ℕ}
    {S : ℕ → Ω → ℝ} (hS : IsClassD P 𝒢 T S) (h𝒢ℱ : 𝒢 ≤ ℱ) : IsClassD P ℱ T S :=
  isClassD_iff_integrable.mpr
    ⟨fun t ↦ (hS.stronglyAdapted t).mono (h𝒢ℱ t), fun _ ht ↦ hS.integrable ht⟩

/-- Adding a real constant preserves class $\mathcal{D}$ on finite measure spaces. -/
theorem IsClassD.add_const {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {T : ℕ}
    {S : ℕ → Ω → ℝ} (hS : IsClassD P ℱ T S) (c : ℝ) :
    IsClassD P ℱ T (fun t ω ↦ S t ω + c) := by
  rw [isClassD_iff_integrable]
  exact ⟨fun t ↦ (hS.stronglyAdapted t).add_const c,
    fun t ht ↦ (hS.integrable ht).add (integrable_const c)⟩

end ClassD

section StoppingTimes

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- An `ℱ`-stopping time `τ : Ω → WithTop ℕ` belonging to $\mathcal{T}_t(\mathbb{F})$, i.e.,
satisfying $P(t \le \tau \le T) = 1$. -/
def IsGameStoppingTime (P : Measure Ω) (ℱ : Filtration ℕ m0) (t T : ℕ)
    (τ : Ω → WithTop ℕ) : Prop :=
  IsStoppingTime ℱ τ ∧ ∀ᵐ ω ∂P, (t : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ (T : WithTop ℕ)

/-- Definitional unfolding of `IsGameStoppingTime`. -/
lemma isGameStoppingTime_def (P : Measure Ω) (ℱ : Filtration ℕ m0) (t T : ℕ)
    (τ : Ω → WithTop ℕ) :
    IsGameStoppingTime P ℱ t T τ =
      (IsStoppingTime ℱ τ ∧ ∀ᵐ ω ∂P, (t : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ (T : WithTop ℕ)) := by
  simp only [IsGameStoppingTime]

/-- Equivalence characterizing `IsGameStoppingTime`. -/
@[simp, grind =]
theorem isGameStoppingTime_iff {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {τ : Ω → WithTop ℕ} :
    IsGameStoppingTime P ℱ t T τ ↔
      IsStoppingTime ℱ τ ∧ ∀ᵐ ω ∂P, (t : WithTop ℕ) ≤ τ ω ∧ τ ω ≤ (T : WithTop ℕ) := by
  simp only [IsGameStoppingTime]

/-- Extract the underlying filtration stopping-time property from `IsGameStoppingTime`. -/
theorem IsGameStoppingTime.isStoppingTime {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ) : IsStoppingTime ℱ τ :=
  (isGameStoppingTime_iff.mp hτ).1

/-- Almost everywhere lower bound `t ≤ τ` for `τ ∈ 𝒯_t(ℱ)`. -/
theorem IsGameStoppingTime.ae_ge {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ) :
    ∀ᵐ ω ∂P, (t : WithTop ℕ) ≤ τ ω :=
  (isGameStoppingTime_iff.mp hτ).2.mono fun _ h ↦ h.1

/-- Almost everywhere upper bound `τ ≤ T` for `τ ∈ 𝒯_t(ℱ)`. -/
theorem IsGameStoppingTime.ae_le {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ) :
    ∀ᵐ ω ∂P, τ ω ≤ (T : WithTop ℕ) :=
  (isGameStoppingTime_iff.mp hτ).2.mono fun _ h ↦ h.2

/-- Monotonicity of `IsGameStoppingTime` under enlarging the filtration. -/
theorem IsGameStoppingTime.mono_filtration {P : Measure Ω} {𝒢 ℱ : Filtration ℕ m0}
    {t T : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P 𝒢 t T τ) (h𝒢ℱ : 𝒢 ≤ ℱ) :
    IsGameStoppingTime P ℱ t T τ :=
  isGameStoppingTime_iff.mpr ⟨fun i ↦ h𝒢ℱ i _ (hτ.isStoppingTime i),
    (isGameStoppingTime_iff.mp hτ).2⟩

/-- Decreasing the start time enlarges the set of game stopping times. -/
theorem IsGameStoppingTime.mono_start {P : Measure Ω} {ℱ : Filtration ℕ m0}
    {s t T : ℕ} (hst : s ≤ t) {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ) :
    IsGameStoppingTime P ℱ s T τ :=
  isGameStoppingTime_iff.mpr ⟨hτ.isStoppingTime,
    (isGameStoppingTime_iff.mp hτ).2.mono fun _ h ↦ ⟨(WithTop.coe_le_coe.mpr hst).trans h.1, h.2⟩⟩

/-- A deterministic constant `k ∈ [t, T]` belongs to `𝒯_t(ℱ)`. -/
theorem isGameStoppingTime_const (P : Measure Ω) (ℱ : Filtration ℕ m0) {t k T : ℕ}
    (htk : t ≤ k) (hkT : k ≤ T) :
    IsGameStoppingTime P ℱ t T (fun _ ↦ (k : WithTop ℕ)) :=
  isGameStoppingTime_iff.mpr ⟨isStoppingTime_const ℱ k, ae_of_all P fun _ ↦
    ⟨WithTop.coe_le_coe.mpr htk, WithTop.coe_le_coe.mpr hkT⟩⟩

/-- Pointwise minimum of two game stopping times is a game stopping time. -/
theorem IsGameStoppingTime.min {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {τ σ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ)
    (hσ : IsGameStoppingTime P ℱ t T σ) :
    IsGameStoppingTime P ℱ t T (fun ω ↦ min (τ ω) (σ ω)) :=
  isGameStoppingTime_iff.mpr ⟨hτ.isStoppingTime.min hσ.isStoppingTime,
    ((isGameStoppingTime_iff.mp hτ).2.and (isGameStoppingTime_iff.mp hσ).2).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨le_min h1.1 h2.1, min_le_of_left_le h1.2⟩⟩

/-- Every pointwise admissible stopping time in `[t, T]` is a game stopping time. -/
theorem isGameStoppingTime_of_isAdmissibleStoppingTime {P : Measure Ω} {ℱ : Filtration ℕ m0}
    {t T : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsAdmissibleStoppingTime ℱ t T τ) :
    IsGameStoppingTime P ℱ t T τ :=
  isGameStoppingTime_iff.mpr ⟨hτ.1, ae_of_all P fun ω ↦ ⟨hτ.2.1 ω, hτ.2.2 ω⟩⟩

/-- Clamps a stopping time pointwise to `[t, T]`. -/
def clampStoppingTime (t T : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : WithTop ℕ :=
  min (max (τ ω) (t : WithTop ℕ)) (T : WithTop ℕ)

/-- Definitional unfolding of `clampStoppingTime`. -/
theorem clampStoppingTime_def (t T : ℕ) (τ : Ω → WithTop ℕ) :
    clampStoppingTime t T τ = fun ω ↦ min (max (τ ω) (t : WithTop ℕ)) (T : WithTop ℕ) := by
  ext ω; simp only [clampStoppingTime]

@[simp, grind =]
theorem clampStoppingTime_apply (t T : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    clampStoppingTime t T τ ω = min (max (τ ω) (t : WithTop ℕ)) (T : WithTop ℕ) := by
  simp only [clampStoppingTime]

/-- Clamping any `ℱ`-stopping time yields an admissible stopping time on `[t, T]`. -/
theorem isAdmissibleStoppingTime_clampStoppingTime {ℱ : Filtration ℕ m0} {t T : ℕ}
    (htT : t ≤ T) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsAdmissibleStoppingTime ℱ t T (clampStoppingTime t T τ) := by
  rw [clampStoppingTime_def]
  refine ⟨(hτ.max (isStoppingTime_const ℱ t)).min (isStoppingTime_const ℱ T), fun ω ↦ ?_,
    fun ω ↦ min_le_right _ _⟩
  exact le_min (le_max_right _ _) (WithTop.coe_le_coe.mpr htT)

/-- A game stopping time agrees `P`-almost everywhere with its clamped version. -/
theorem clampStoppingTime_ae_eq {P : Measure Ω} {ℱ : Filtration ℕ m0} {t T : ℕ}
    {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ) :
    clampStoppingTime t T τ =ᵐ[P] τ := by
  filter_upwards [(isGameStoppingTime_iff.mp hτ).2] with ω ⟨h1, h2⟩
  rw [clampStoppingTime_apply, max_eq_left h1, min_eq_left h2]

/-- A game stopping time wrt `P` remains a game stopping time wrt the conditioned measure
`P[|s]`. -/
theorem IsGameStoppingTime.ae_eq_measure_cond {P : Measure Ω} {ℱ : Filtration ℕ m0}
    {t T : ℕ} {τ : Ω → WithTop ℕ} (hτ : IsGameStoppingTime P ℱ t T τ) (s : Set Ω) :
    IsGameStoppingTime (P[|s]) ℱ t T τ :=
  isGameStoppingTime_iff.mpr ⟨hτ.isStoppingTime, by
    rw [ProbabilityTheory.cond]
    exact Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _)
      (ae_restrict_of_ae (isGameStoppingTime_iff.mp hτ).2)⟩

end StoppingTimes

section PayoffsAndGame

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Pathwise payoff of Player 1: $X^1_\tau \mathbf{1}_{\{\tau \le \nu\}} +
Y^1_\nu \mathbf{1}_{\{\tau > \nu\}}$. -/
noncomputable def payoff1 (X1 Y1 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  if τ ω ≤ ν ω then stoppedValue X1 τ ω else stoppedValue Y1 ν ω

/-- Definitional unfolding of `payoff1`. -/
lemma payoff1_def (X1 Y1 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) :
    payoff1 X1 Y1 τ ν =
      fun ω ↦ if τ ω ≤ ν ω then stoppedValue X1 τ ω else stoppedValue Y1 ν ω := by
  ext ω; simp only [payoff1]

@[simp, grind =]
theorem payoff1_apply (X1 Y1 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) (ω : Ω) :
    payoff1 X1 Y1 τ ν ω = if τ ω ≤ ν ω then stoppedValue X1 τ ω else stoppedValue Y1 ν ω := by
  simp only [payoff1]

/-- Pathwise payoff of Player 2: $X^2_\nu \mathbf{1}_{\{\nu < \tau\}} +
Y^2_\tau \mathbf{1}_{\{\tau \le \nu\}}$. -/
noncomputable def payoff2 (X2 Y2 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  if ν ω < τ ω then stoppedValue X2 ν ω else stoppedValue Y2 τ ω

/-- Definitional unfolding of `payoff2`. -/
lemma payoff2_def (X2 Y2 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) :
    payoff2 X2 Y2 τ ν =
      fun ω ↦ if ν ω < τ ω then stoppedValue X2 ν ω else stoppedValue Y2 τ ω := by
  ext ω; simp only [payoff2]

@[simp, grind =]
theorem payoff2_apply (X2 Y2 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) (ω : Ω) :
    payoff2 X2 Y2 τ ν ω = if ν ω < τ ω then stoppedValue X2 ν ω else stoppedValue Y2 τ ω := by
  simp only [payoff2]

/-- Expected utility $J_1(\tau, \nu)$ of Player 1. -/
noncomputable def expectedUtility1 (P : Measure Ω) (X1 Y1 : ℕ → Ω → ℝ)
    (τ ν : Ω → WithTop ℕ) : ℝ :=
  ∫ ω, payoff1 X1 Y1 τ ν ω ∂P

/-- Definitional unfolding of `expectedUtility1`. -/
lemma expectedUtility1_def (P : Measure Ω) (X1 Y1 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) :
    expectedUtility1 P X1 Y1 τ ν = ∫ ω, payoff1 X1 Y1 τ ν ω ∂P := by
  simp only [expectedUtility1]

/-- Expected utility $J_2(\tau, \nu)$ of Player 2. -/
noncomputable def expectedUtility2 (P : Measure Ω) (X2 Y2 : ℕ → Ω → ℝ)
    (τ ν : Ω → WithTop ℕ) : ℝ :=
  ∫ ω, payoff2 X2 Y2 τ ν ω ∂P

/-- Definitional unfolding of `expectedUtility2`. -/
lemma expectedUtility2_def (P : Measure Ω) (X2 Y2 : ℕ → Ω → ℝ) (τ ν : Ω → WithTop ℕ) :
    expectedUtility2 P X2 Y2 τ ν = ∫ ω, payoff2 X2 Y2 τ ν ω ∂P := by
  simp only [expectedUtility2]

/-- Pure-strategy Nash equilibrium in the two-player stopping game $\Gamma$. -/
def IsNashEquilibrium (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) (τs νs : Ω → WithTop ℕ) : Prop :=
  IsGameStoppingTime P ℱ 0 T τs ∧ IsGameStoppingTime P 𝒢 0 T νs ∧
    (∀ τ, IsGameStoppingTime P ℱ 0 T τ →
      expectedUtility1 P X1 Y1 τ νs ≤ expectedUtility1 P X1 Y1 τs νs) ∧
    (∀ ν, IsGameStoppingTime P 𝒢 0 T ν →
      expectedUtility2 P X2 Y2 τs ν ≤ expectedUtility2 P X2 Y2 τs νs)

/-- Definitional unfolding of `IsNashEquilibrium`. -/
lemma isNashEquilibrium_def (P : Measure Ω) (ℱ 𝒢 : Filtration ℕ m0) (T : ℕ)
    (X1 Y1 X2 Y2 : ℕ → Ω → ℝ) (τs νs : Ω → WithTop ℕ) :
    IsNashEquilibrium P ℱ 𝒢 T X1 Y1 X2 Y2 τs νs =
      (IsGameStoppingTime P ℱ 0 T τs ∧ IsGameStoppingTime P 𝒢 0 T νs ∧
        (∀ τ, IsGameStoppingTime P ℱ 0 T τ →
          expectedUtility1 P X1 Y1 τ νs ≤ expectedUtility1 P X1 Y1 τs νs) ∧
        (∀ ν, IsGameStoppingTime P 𝒢 0 T ν →
          expectedUtility2 P X2 Y2 τs ν ≤ expectedUtility2 P X2 Y2 τs νs)) := by
  simp only [IsNashEquilibrium]

/-- Equivalence characterizing `IsNashEquilibrium`. -/
@[simp, grind =]
theorem isNashEquilibrium_iff {P : Measure Ω} {ℱ 𝒢 : Filtration ℕ m0} {T : ℕ}
    {X1 Y1 X2 Y2 : ℕ → Ω → ℝ} {τs νs : Ω → WithTop ℕ} :
    IsNashEquilibrium P ℱ 𝒢 T X1 Y1 X2 Y2 τs νs ↔
      IsGameStoppingTime P ℱ 0 T τs ∧ IsGameStoppingTime P 𝒢 0 T νs ∧
        (∀ τ, IsGameStoppingTime P ℱ 0 T τ →
          expectedUtility1 P X1 Y1 τ νs ≤ expectedUtility1 P X1 Y1 τs νs) ∧
        (∀ ν, IsGameStoppingTime P 𝒢 0 T ν →
          expectedUtility2 P X2 Y2 τs ν ≤ expectedUtility2 P X2 Y2 τs νs) := by
  simp only [IsNashEquilibrium]

/-- Pathwise Player-1 payoff respects `P`-almost-everywhere equality of stopping times. -/
theorem payoff1_congr_ae {P : Measure Ω} {X1 Y1 : ℕ → Ω → ℝ}
    {τ₁ τ₂ ν₁ ν₂ : Ω → WithTop ℕ} (hτ : τ₁ =ᵐ[P] τ₂) (hν : ν₁ =ᵐ[P] ν₂) :
    payoff1 X1 Y1 τ₁ ν₁ =ᵐ[P] payoff1 X1 Y1 τ₂ ν₂ := by
  filter_upwards [hτ, hν] with ω h1 h2
  simp only [payoff1_apply, stoppedValue, h1, h2]

/-- Pathwise Player-2 payoff respects `P`-almost-everywhere equality of stopping times. -/
theorem payoff2_congr_ae {P : Measure Ω} {X2 Y2 : ℕ → Ω → ℝ}
    {τ₁ τ₂ ν₁ ν₂ : Ω → WithTop ℕ} (hτ : τ₁ =ᵐ[P] τ₂) (hν : ν₁ =ᵐ[P] ν₂) :
    payoff2 X2 Y2 τ₁ ν₁ =ᵐ[P] payoff2 X2 Y2 τ₂ ν₂ := by
  filter_upwards [hτ, hν] with ω h1 h2
  simp only [payoff2_apply, stoppedValue, h1, h2]

/-- Expected utility `J₁` respects `P`-almost-everywhere equality of stopping times. -/
theorem expectedUtility1_congr_ae {P : Measure Ω} {X1 Y1 : ℕ → Ω → ℝ}
    {τ₁ τ₂ ν₁ ν₂ : Ω → WithTop ℕ} (hτ : τ₁ =ᵐ[P] τ₂) (hν : ν₁ =ᵐ[P] ν₂) :
    expectedUtility1 P X1 Y1 τ₁ ν₁ = expectedUtility1 P X1 Y1 τ₂ ν₂ := by
  rw [expectedUtility1_def, expectedUtility1_def]
  exact integral_congr_ae (payoff1_congr_ae hτ hν)

/-- Expected utility `J₂` respects `P`-almost-everywhere equality of stopping times. -/
theorem expectedUtility2_congr_ae {P : Measure Ω} {X2 Y2 : ℕ → Ω → ℝ}
    {τ₁ τ₂ ν₁ ν₂ : Ω → WithTop ℕ} (hτ : τ₁ =ᵐ[P] τ₂) (hν : ν₁ =ᵐ[P] ν₂) :
    expectedUtility2 P X2 Y2 τ₁ ν₁ = expectedUtility2 P X2 Y2 τ₂ ν₂ := by
  rw [expectedUtility2_def, expectedUtility2_def]
  exact integral_congr_ae (payoff2_congr_ae hτ hν)

/-- Stopped value of a class-$\mathcal{D}$ process at any game stopping time is integrable. -/
theorem stoppedValue_integrable_of_isGameStoppingTime {P : Measure Ω} {ℱ₁ ℱ₂ : Filtration ℕ m0}
    {t T : ℕ} {S : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    (hS : IsClassD P ℱ₁ T S) (hτ : IsGameStoppingTime P ℱ₂ t T τ) :
    Integrable (stoppedValue S τ) P := by
  by_cases htT : t ≤ T
  · have hclamp : clampStoppingTime t T τ =ᵐ[P] τ := clampStoppingTime_ae_eq hτ
    have hadm : IsAdmissibleStoppingTime ℱ₂ t T (clampStoppingTime t T τ) :=
      isAdmissibleStoppingTime_clampStoppingTime htT hτ.isStoppingTime
    have hint_clamp : Integrable (stoppedValue S (clampStoppingTime t T τ)) P :=
      integrable_stoppedValue_of_isAdmissibleStoppingTime hadm fun k hk ↦ hS.integrable hk
    refine hint_clamp.congr (hclamp.mono fun ω hω ↦ ?_)
    simp only [stoppedValue, hω]
  · have hnull : ∀ᵐ _ ∂P, False := (isGameStoppingTime_iff.mp hτ).2.mono fun _ ⟨h1, h2⟩ ↦
      htT (WithTop.coe_le_coe.mp (h1.trans h2))
    have hP0 : P = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.compl_empty]
      exact ae_iff.mp (hnull.mono fun _ h ↦ h)
    subst hP0
    exact integrable_zero_measure

/-- Player-1 payoff is `P`-integrable for class-$\mathcal{D}$ processes and game stopping
times. -/
theorem integrable_payoff1 {P : Measure Ω} {ℱ₁ ℱ₂ ℱ₃ : Filtration ℕ m0}
    {t₁ t₂ T : ℕ} {X1 Y1 : ℕ → Ω → ℝ} {τ ν : Ω → WithTop ℕ}
    (hX1 : IsClassD P ℱ₁ T X1) (hY1 : IsClassD P ℱ₁ T Y1)
    (hτ : IsGameStoppingTime P ℱ₂ t₁ T τ) (hν : IsGameStoppingTime P ℱ₃ t₂ T ν) :
    Integrable (payoff1 X1 Y1 τ ν) P := by
  have hS_meas : MeasurableSet {ω : Ω | τ ω ≤ ν ω} :=
    measurableSet_le hτ.isStoppingTime.measurable' hν.isStoppingTime.measurable'
  have h_eq : payoff1 X1 Y1 τ ν =
      {ω : Ω | τ ω ≤ ν ω}.indicator (stoppedValue X1 τ) +
      {ω : Ω | τ ω ≤ ν ω}ᶜ.indicator (stoppedValue Y1 ν) := by
    ext ω
    by_cases h : τ ω ≤ ν ω <;> simp [payoff1_apply, h]
  rw [h_eq]
  exact ((stoppedValue_integrable_of_isGameStoppingTime hX1 hτ).indicator hS_meas).add
    ((stoppedValue_integrable_of_isGameStoppingTime hY1 hν).indicator hS_meas.compl)

/-- Player-2 payoff is `P`-integrable for class-$\mathcal{D}$ processes and game stopping
times. -/
theorem integrable_payoff2 {P : Measure Ω} {ℱ₁ ℱ₂ ℱ₃ : Filtration ℕ m0}
    {t₁ t₂ T : ℕ} {X2 Y2 : ℕ → Ω → ℝ} {τ ν : Ω → WithTop ℕ}
    (hX2 : IsClassD P ℱ₁ T X2) (hY2 : IsClassD P ℱ₁ T Y2)
    (hτ : IsGameStoppingTime P ℱ₂ t₁ T τ) (hν : IsGameStoppingTime P ℱ₃ t₂ T ν) :
    Integrable (payoff2 X2 Y2 τ ν) P := by
  have hS_meas : MeasurableSet {ω : Ω | ν ω < τ ω} :=
    measurableSet_lt hν.isStoppingTime.measurable' hτ.isStoppingTime.measurable'
  have h_eq : payoff2 X2 Y2 τ ν =
      {ω : Ω | ν ω < τ ω}.indicator (stoppedValue X2 ν) +
      {ω : Ω | ν ω < τ ω}ᶜ.indicator (stoppedValue Y2 τ) := by
    ext ω
    by_cases h : ν ω < τ ω <;> simp [payoff2_apply, h]
  rw [h_eq]
  exact ((stoppedValue_integrable_of_isGameStoppingTime hX2 hν).indicator hS_meas).add
    ((stoppedValue_integrable_of_isGameStoppingTime hY2 hτ).indicator hS_meas.compl)

end PayoffsAndGame

section EnlargedFiltration

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- The enlarged filtration $\mathbb{G}^\tau$ obtained by adjoining the stopping indicators
$\mathbf{1}_{\{\tau \le s\}}$ ($0 \le s \le t$) to $\mathcal{G}_t$ at each date `t`. -/
def enlargedFiltration (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) : Filtration ℕ m0 where
  seq t := 𝒢 t ⊔ MeasurableSpace.generateFrom
    {A : Set Ω | ∃ s ≤ t, A = {ω | τ ω ≤ (s : WithTop ℕ)}}
  mono' t₁ t₂ ht := by
    refine sup_le ((𝒢.mono ht).trans le_sup_left) ?_
    refine (MeasurableSpace.generateFrom_mono ?_).trans le_sup_right
    rintro A ⟨s, hs, rfl⟩
    exact ⟨s, hs.trans ht, rfl⟩
  le' t := by
    refine sup_le (𝒢.le t) (MeasurableSpace.generateFrom_le ?_)
    rintro A ⟨s, _, rfl⟩
    exact hτ s

/-- Definitional unfolding of `enlargedFiltration`. -/
theorem enlargedFiltration_def (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) (t : ℕ) :
    enlargedFiltration 𝒢 τ hτ t =
      𝒢 t ⊔ MeasurableSpace.generateFrom
        {A : Set Ω | ∃ s ≤ t, A = {ω | τ ω ≤ (s : WithTop ℕ)}} := by
  simp only [enlargedFiltration]

/-- The base filtration $\mathbb{G}$ is coarser than $\mathbb{G}^\tau$. -/
theorem le_enlargedFiltration (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) :
    𝒢 ≤ enlargedFiltration 𝒢 τ hτ := fun t ↦ by
  rw [enlargedFiltration_def]
  exact le_sup_left

/-- If $\mathbb{G} \le \mathbb{F}$ and $\tau$ is an $\mathbb{F}$-stopping time, then
$\mathbb{G}^\tau \le \mathbb{F}$. -/
theorem enlargedFiltration_le {𝒢 ℱ : Filtration ℕ m0} (h𝒢ℱ : 𝒢 ≤ ℱ) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) :
    enlargedFiltration 𝒢 τ (fun s ↦ ℱ.le s _ (hτ s)) ≤ ℱ := by
  intro t
  rw [enlargedFiltration_def]
  refine sup_le (h𝒢ℱ t) (MeasurableSpace.generateFrom_le ?_)
  rintro A ⟨s, hs, rfl⟩
  exact ℱ.mono hs _ (hτ s)

/-- `τ` is a stopping time with respect to `enlargedFiltration 𝒢 τ hτ`. -/
theorem isStoppingTime_enlargedFiltration (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) :
    IsStoppingTime (enlargedFiltration 𝒢 τ hτ) τ := fun t ↦ by
  rw [enlargedFiltration_def]
  exact (le_sup_right : _ ≤ 𝒢 t ⊔ _) _
    (MeasurableSpace.measurableSet_generateFrom ⟨t, le_rfl, rfl⟩)

/-- For `s ≤ t`, `{ω | τ ω ≤ s}` is measurable in $\mathcal{G}_t^\tau$. -/
theorem measurableSet_enlargedFiltration_le (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) {s t : ℕ} (hst : s ≤ t) :
    MeasurableSet[enlargedFiltration 𝒢 τ hτ t] {ω | τ ω ≤ (s : WithTop ℕ)} := by
  rw [enlargedFiltration_def]
  exact (le_sup_right : _ ≤ 𝒢 t ⊔ _) _
    (MeasurableSpace.measurableSet_generateFrom ⟨s, hst, rfl⟩)

/-- For `s ≤ t`, `{ω | τ ω = s}` is measurable in $\mathcal{G}_t^\tau$. -/
theorem measurableSet_enlargedFiltration_eq (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) {s t : ℕ} (hst : s ≤ t) :
    MeasurableSet[enlargedFiltration 𝒢 τ hτ t] {ω | τ ω = (s : WithTop ℕ)} :=
  (enlargedFiltration 𝒢 τ hτ).mono hst _
    ((isStoppingTime_enlargedFiltration 𝒢 τ hτ).measurableSet_eq s)

/-- `{ω | t < τ ω}` is measurable in $\mathcal{G}_t^\tau$. -/
theorem measurableSet_enlargedFiltration_gt (𝒢 : Filtration ℕ m0) (τ : Ω → WithTop ℕ)
    (hτ : ∀ s : ℕ, MeasurableSet[m0] {ω | τ ω ≤ (s : WithTop ℕ)}) (t : ℕ) :
    MeasurableSet[enlargedFiltration 𝒢 τ hτ t] {ω | (t : WithTop ℕ) < τ ω} :=
  (isStoppingTime_enlargedFiltration 𝒢 τ hτ).measurableSet_gt t

end EnlargedFiltration

section FamilyEssSup

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Predicate stating that `Y : Ω → ℝ` is a `μ`-essential supremum of `𝒰 : Set (Ω → ℝ)`. -/
def IsFamilyEssSup (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (Y : Ω → ℝ) : Prop :=
  AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
    ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z

/-- Definitional unfolding of `IsFamilyEssSup`. -/
lemma isFamilyEssSup_def (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (Y : Ω → ℝ) :
    IsFamilyEssSup μ 𝒰 Y =
      (AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
        ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z) := by
  simp only [IsFamilyEssSup]

/-- Equivalence characterizing `IsFamilyEssSup`. -/
@[simp, grind =]
theorem isFamilyEssSup_iff {μ : Measure Ω} {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ} :
    IsFamilyEssSup μ 𝒰 Y ↔
      AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
        ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z := by
  simp only [IsFamilyEssSup]

/-- Duality between `IsFamilyEssSup` and `IsFamilyEssInf` under negation. -/
theorem isFamilyEssSup_iff_isFamilyEssInf_neg {μ : Measure Ω} {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ} :
    IsFamilyEssSup μ 𝒰 Y ↔ IsFamilyEssInf μ ((fun U ω ↦ -U ω) '' 𝒰) (fun ω ↦ -Y ω) := by
  rw [isFamilyEssSup_iff, isFamilyEssInf_iff]
  constructor
  · rintro ⟨hYm, hUle, hmin⟩
    refine ⟨hYm.neg, ?_, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact (hUle U hU).mono fun _ h ↦ neg_le_neg h
    · intro Z hZm hZU
      have h1 : Y ≤ᵐ[μ] fun ω ↦ -Z ω := by
        refine hmin (fun ω ↦ -Z ω) hZm.neg fun U hU ↦ ?_
        filter_upwards [hZU _ ⟨U, hU, rfl⟩] with ω hω
        exact le_neg.mp hω
      exact h1.mono fun _ h ↦ le_neg.mp h
  · rintro ⟨hYm, hle, hmax⟩
    have hY_eq : Y = fun ω ↦ -(-Y ω) := by ext ω; ring
    refine ⟨hY_eq ▸ hYm.neg, fun U hU ↦ ?_, fun Z hZm hUZ ↦ ?_⟩
    · exact (hle _ ⟨U, hU, rfl⟩).mono fun _ h ↦ neg_le_neg_iff.mp h
    · have h1 : (fun ω ↦ -Z ω) ≤ᵐ[μ] (fun ω ↦ -Y ω) := by
        refine hmax (fun ω ↦ -Z ω) hZm.neg ?_
        rintro _ ⟨U, hU, rfl⟩
        exact (hUZ U hU).mono fun _ h ↦ neg_le_neg h
      exact h1.mono fun _ h ↦ neg_le_neg_iff.mp h

/-- Canonical real-valued essential supremum of `𝒰 : Set (Ω → ℝ)` on `(Ω, μ)`, defined by
`-familyEssInf μ ((fun U ω ↦ -U ω) '' 𝒰)`. -/
noncomputable def familyEssSup (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (ω : Ω) : ℝ :=
  -familyEssInf μ ((fun U ω ↦ -U ω) '' 𝒰) ω

/-- Definitional unfolding of `familyEssSup`. -/
theorem familyEssSup_def (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) :
    familyEssSup μ 𝒰 = fun ω ↦ -familyEssInf μ ((fun U ω ↦ -U ω) '' 𝒰) ω := by
  ext ω; simp only [familyEssSup]

@[fun_prop]
theorem measurable_familyEssSup (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) :
    Measurable (familyEssSup μ 𝒰) := by
  rw [familyEssSup_def]
  exact (measurable_familyEssInf μ _).neg

/-- `familyEssSup μ 𝒰` realizes the `μ`-essential supremum of a nonempty measurable family
with an a.e. measurable upper bound `M`. -/
theorem isFamilyEssSup_familyEssSup {μ : Measure Ω} [SigmaFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hM : ∃ M : Ω → ℝ, AEMeasurable M μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] M) :
    IsFamilyEssSup μ 𝒰 (familyEssSup μ 𝒰) := by
  rw [isFamilyEssSup_iff_isFamilyEssInf_neg]
  have hneg_eq : (fun ω ↦ -familyEssSup μ 𝒰 ω) =
      familyEssInf μ ((fun U ω ↦ -U ω) '' 𝒰) := by
    ext ω; rw [familyEssSup_def]; ring
  rw [hneg_eq]
  obtain ⟨M, hMm, hMU⟩ := hM
  refine isFamilyEssInf_familyEssInf (Set.Nonempty.image _ h𝒰_ne) ?_ ?_
  · rintro _ ⟨U, hU, rfl⟩; exact (h𝒰_meas U hU).neg
  · refine ⟨fun ω ↦ -M ω, hMm.neg, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact (hMU U hU).mono fun _ h ↦ neg_le_neg h

/-- Any two `μ`-essential suprema of `𝒰` agree `μ`-almost everywhere. -/
theorem IsFamilyEssSup.ae_eq {μ : Measure Ω} {𝒰 : Set (Ω → ℝ)} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsFamilyEssSup μ 𝒰 Y₁) (h₂ : IsFamilyEssSup μ 𝒰 Y₂) : Y₁ =ᵐ[μ] Y₂ := by
  rw [isFamilyEssSup_iff] at h₁ h₂
  exact (h₁.2.2 Y₂ h₂.1 h₂.2.1).antisymm (h₂.2.2 Y₁ h₁.1 h₁.2.1)

/-- `IsFamilyEssSup` is invariant under `μ`-almost-everywhere equality. -/
theorem IsFamilyEssSup.congr_ae {μ : Measure Ω} {𝒰 : Set (Ω → ℝ)} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsFamilyEssSup μ 𝒰 Y₁) (h₁₂ : Y₁ =ᵐ[μ] Y₂) : IsFamilyEssSup μ 𝒰 Y₂ := by
  rw [isFamilyEssSup_iff] at h₁ ⊢
  exact ⟨h₁.1.congr h₁₂, fun U hU ↦ (h₁.2.1 U hU).trans h₁₂.le,
    fun Z hZ hUZ ↦ h₁₂.symm.le.trans (h₁.2.2 Z hZ hUZ)⟩

/-- `m`-measurable essential supremum on a trimmed sub-$\sigma$-field `m ≤ m0`. -/
theorem isFamilyEssSup_trim {m : MeasurableSpace Ω} {μ : Measure[m0] Ω} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hM : ∃ M : Ω → ℝ, AEMeasurable[m] M (μ.trim hm) ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] M) :
    Measurable[m] (familyEssSup (μ.trim hm) 𝒰) ∧
      (∀ U ∈ 𝒰, U ≤ᵐ[μ] familyEssSup (μ.trim hm) 𝒰) ∧
      ∀ Z : Ω → ℝ, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) →
        familyEssSup (μ.trim hm) 𝒰 ≤ᵐ[μ] Z := by
  obtain ⟨M, hMm, hMU⟩ := hM
  have hneg_meas : ∀ V ∈ (fun U ω ↦ -U ω) '' 𝒰, AEMeasurable[m] V (μ.trim hm) := by
    rintro _ ⟨U, hU, rfl⟩; exact (h𝒰_meas U hU).neg
  have hL : ∃ L : Ω → ℝ, AEMeasurable[m] L (μ.trim hm) ∧
      ∀ V ∈ (fun U ω ↦ -U ω) '' 𝒰, L ≤ᵐ[μ] V := by
    refine ⟨fun ω ↦ -M ω, hMm.neg, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    exact (hMU U hU).mono fun _ h ↦ neg_le_neg h
  have hinf := isFamilyEssInf_trim hm (Set.Nonempty.image _ h𝒰_ne) hneg_meas hL
  refine ⟨?_, fun U hU ↦ ?_, fun Z hZ hUZ ↦ ?_⟩
  · rw [familyEssSup_def]; exact hinf.1.neg
  · refine (hinf.2.1 _ ⟨U, hU, rfl⟩).mono fun ω hω ↦ ?_
    dsimp only at hω
    rw [familyEssSup_def]
    exact le_neg_of_le_neg hω
  · have hneg_Z : ∀ V ∈ (fun U ω ↦ -U ω) '' 𝒰, (fun ω ↦ -Z ω) ≤ᵐ[μ] V := by
      rintro _ ⟨U, hU, rfl⟩
      exact (hUZ U hU).mono fun _ h ↦ neg_le_neg h
    refine (hinf.2.2 (fun ω ↦ -Z ω) hZ.neg hneg_Z).mono fun ω hω ↦ ?_
    dsimp only at hω
    rw [familyEssSup_def]
    exact neg_le_of_neg_le hω

/-- `familyEssSup` on a trimmed sub-$\sigma$-field respects `μ`-a.e. equivalence of families. -/
theorem familyEssSup_trim_congr_ae {m : MeasurableSpace Ω} {μ : Measure[m0] Ω} (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] {𝒰₁ 𝒰₂ : Set (Ω → ℝ)} (h𝒰₁_ne : 𝒰₁.Nonempty)
    (h𝒰₂_ne : 𝒰₂.Nonempty)
    (h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable[m] U (μ.trim hm))
    (h𝒰₂_meas : ∀ V ∈ 𝒰₂, AEMeasurable[m] V (μ.trim hm))
    (hM₁ : ∃ M : Ω → ℝ, AEMeasurable[m] M (μ.trim hm) ∧ ∀ U ∈ 𝒰₁, U ≤ᵐ[μ] M)
    (h₁₂ : ∀ U ∈ 𝒰₁, ∃ V ∈ 𝒰₂, U =ᵐ[μ] V)
    (h₂₁ : ∀ V ∈ 𝒰₂, ∃ U ∈ 𝒰₁, V =ᵐ[μ] U) :
    familyEssSup (μ.trim hm) 𝒰₁ =ᵐ[μ] familyEssSup (μ.trim hm) 𝒰₂ := by
  obtain ⟨M, hMm, hMU⟩ := hM₁
  have hM₂ : ∃ M : Ω → ℝ, AEMeasurable[m] M (μ.trim hm) ∧ ∀ V ∈ 𝒰₂, V ≤ᵐ[μ] M := by
    refine ⟨M, hMm, fun V hV ↦ ?_⟩
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact hVU.le.trans (hMU U hU)
  have h1 := isFamilyEssSup_trim hm h𝒰₁_ne h𝒰₁_meas ⟨M, hMm, hMU⟩
  have h2 := isFamilyEssSup_trim hm h𝒰₂_ne h𝒰₂_meas hM₂
  refine EventuallyLE.antisymm ?_ ?_
  · refine h1.2.2 _ h2.1.aemeasurable fun U hU ↦ ?_
    obtain ⟨V, hV, hUV⟩ := h₁₂ U hU
    exact hUV.le.trans (h2.2.1 V hV)
  · refine h2.2.2 _ h1.1.aemeasurable fun V hV ↦ ?_
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact hVU.le.trans (h1.2.1 U hU)

end FamilyEssSup

end Papers.arxiv_2112_06527
