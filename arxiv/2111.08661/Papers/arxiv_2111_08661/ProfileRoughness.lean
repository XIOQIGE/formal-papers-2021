module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gutjahr, Sina Hale, Karsten Keller,
   Philipp Blum, Steffen Winter, "Quantification of fracture roughness by change probabilities
   and Hurst exponents", arXiv:2111.08661 (v1), https://arxiv.org/abs/2111.08661, DOI:
   https://doi.org/10.1007/s11004-021-09985-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2111_08661.HurstAsymptotics
public import Papers.arxiv_2111_08661.RoughnessEstimation

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Ordinal Change Patterns, Scale-Dependent Witnesses, and Directional Profile Estimators

Formalization in Lean under standard Lean axioms of Section 2 ordinal triple-pattern combinatorics,
continuous-delay step-increment pattern stationarity, the degenerate-increment arcsine
counterexample, a scale-dependent non-fBm Theorem 1 witness refuting non-integer pattern
stationarity, and Section 3 directional profile counts, pooled estimators, and `\tau_{\max}` from
`arXiv:2111.08661v1`.

## Main declarations

- **Ordinal patterns**: `IsChangePerm`, `isChangePerm_def`, `isChangePerm_iff`, `IsMonotonePerm`,
  `isMonotonePerm_def`, `isMonotonePerm_iff`, `card_perm_fin_three`,
  `isChangePerm_iff_not_isMonotonePerm`, `card_filter_isMonotonePerm`, `card_filter_isChangePerm`,
  `changeProbAt_eq_sum_strict_patterns`, `changeProb_eq_sum_strict_patterns`.
- **Stationarity & sharpness**: `changeProbAt_eq_changeProb_of_cov_stationary_stepIncrement`,
  `exists_zeroMean_gaussianProcess_arcsin_counterexample`,
  `exists_nonFbm_gaussianProcess_thm1_witness`.
- **Directional profiles & `\tau_{\max}`**: `profileNumChanges`, `profileNumChanges_def`,
  `profileNumChanges_apply`, `profileNumChanges_of_lt`, `profileNumChanges_le`,
  `profileNumChanges_comp_strictMono`, `natCast_profileNumChanges_eq_sum_changeIndicatorAt`,
  `natCast_profileNumChanges_eq_mul_changeProbEst`, `pooledChangeProbEst`,
  `pooledChangeProbEst_def`, `pooledChangeProbEst_apply`, `pooledChangeProbEst_nonneg`,
  `pooledChangeProbEst_le_one`, `pooledChangeProbEst_comp_strictMono`,
  `integral_pooledChangeProbEst`, `pooledHurstDelayEst`, `pooledHurstDelayEst_def`,
  `pooledHurstDelayEst_apply`, `pooledHurstDelayEst_comp_strictMono`,
  `pooledHurstDelayEst_le_one`, `exists_shortProfile_signedDenom_counterexample`,
  `maxDelayPixels`, `maxDelayPixels_def`, `maxDelayPixels_apply`, `maxDelayPixels_pos`,
  `maxDelayPixels_mono`, `maxDelayPixels_eq_of_pow_four_lt_le`, `maxDelayPixels_bolu_scale`,
  `maxDelayPixels_schwentesius_scale`, `disjoint_patternInterval`.

## Source correspondence

- `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`):
  Section 2 (`\label{fig:ordinalPatterns}`, lines 195–223), Section 2.1 (`\label{eq:stat}`,
  `\label{eq:Gaussian-formula}`, lines 240–252), Section 2.3 (`\label{thm:1}`), and Section 3
  (`\label{sec:algorithm}`, `\label{eq:numChanges}`, `\label{eq:hatH}`, `\label{eq:tauMax}`,
  lines 533–588; Fig. 7, lines 730–739).
- **Formalization notes**: (1) `\eqref{eq:Gaussian-formula}` omits positive increment variances
  (`exists_zeroMean_gaussianProcess_arcsin_counterexample`); (2) `(A2)`–`(A3)` yield
  `\eqref{eq:stat}` at integer delays `n : ℕ` only (`exists_nonFbm_gaussianProcess_thm1_witness`);
  (3) the unguarded line 541 denominator `∑ (m i - 2 τ + 1)` can turn negative on short profiles
  `m i < 2 τ` (`exists_shortProfile_signedDenom_counterexample`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_08661

/-! ### Ordinal change patterns of triples -/

section OrdinalPatterns

/-- A permutation `σ : Equiv.Perm (Fin 3)` is a **change pattern** if `σ 1` is strictly largest or
strictly smallest among `(σ 0, σ 1, σ 2)`. -/
def IsChangePerm (σ : Equiv.Perm (Fin 3)) : Prop :=
  (σ 0 < σ 1 ∧ σ 2 < σ 1) ∨ (σ 1 < σ 0 ∧ σ 1 < σ 2)

/-- Definitional expansion of `IsChangePerm`. -/
theorem isChangePerm_def :
    IsChangePerm = fun σ : Equiv.Perm (Fin 3) ↦
      (σ 0 < σ 1 ∧ σ 2 < σ 1) ∨ (σ 1 < σ 0 ∧ σ 1 < σ 2) := rfl

/-- Pointwise characterization of `IsChangePerm`. -/
@[simp, grind =]
theorem isChangePerm_iff (σ : Equiv.Perm (Fin 3)) :
    IsChangePerm σ ↔ (σ 0 < σ 1 ∧ σ 2 < σ 1) ∨ (σ 1 < σ 0 ∧ σ 1 < σ 2) := Iff.rfl

instance instDecidablePredIsChangePerm : DecidablePred IsChangePerm :=
  fun σ ↦ inferInstanceAs (Decidable ((σ 0 < σ 1 ∧ σ 2 < σ 1) ∨ (σ 1 < σ 0 ∧ σ 1 < σ 2)))

/-- A permutation `σ : Equiv.Perm (Fin 3)` is a **monotone pattern** if `σ 1` lies strictly between
`σ 0` and `σ 2`. -/
def IsMonotonePerm (σ : Equiv.Perm (Fin 3)) : Prop :=
  (σ 0 < σ 1 ∧ σ 1 < σ 2) ∨ (σ 2 < σ 1 ∧ σ 1 < σ 0)

/-- Definitional expansion of `IsMonotonePerm`. -/
theorem isMonotonePerm_def :
    IsMonotonePerm = fun σ : Equiv.Perm (Fin 3) ↦
      (σ 0 < σ 1 ∧ σ 1 < σ 2) ∨ (σ 2 < σ 1 ∧ σ 1 < σ 0) := rfl

/-- Pointwise characterization of `IsMonotonePerm`. -/
@[simp, grind =]
theorem isMonotonePerm_iff (σ : Equiv.Perm (Fin 3)) :
    IsMonotonePerm σ ↔ (σ 0 < σ 1 ∧ σ 1 < σ 2) ∨ (σ 2 < σ 1 ∧ σ 1 < σ 0) := Iff.rfl

instance instDecidablePredIsMonotonePerm : DecidablePred IsMonotonePerm :=
  fun σ ↦ inferInstanceAs (Decidable ((σ 0 < σ 1 ∧ σ 1 < σ 2) ∨ (σ 2 < σ 1 ∧ σ 1 < σ 0)))

/-- There are `3! = 6` possible strict orderings of three consecutive profile values. -/
theorem card_perm_fin_three : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  simp [Fintype.card_perm, Nat.factorial]

/-- Every permutation of `Fin 3` is either a change pattern or a monotone pattern, never both. -/
theorem isChangePerm_iff_not_isMonotonePerm (σ : Equiv.Perm (Fin 3)) :
    IsChangePerm σ ↔ ¬ IsMonotonePerm σ := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rw [isChangePerm_iff, isMonotonePerm_iff]
  rcases lt_or_gt_of_ne h01 with h01 | h10 <;> rcases lt_or_gt_of_ne h12 with h12 | h21
  · exact ⟨fun h ↦
        (h.elim (fun ⟨_, h⟩ ↦ not_lt_of_gt h12 h) (fun ⟨h, _⟩ ↦ not_lt_of_gt h01 h)).elim,
      fun h ↦ absurd (Or.inl ⟨h01, h12⟩) h⟩
  · exact ⟨fun _ hm ↦ hm.elim (fun ⟨_, h⟩ ↦ not_lt_of_gt h21 h) (fun ⟨_, h⟩ ↦ not_lt_of_gt h01 h),
      fun _ ↦ Or.inl ⟨h01, h21⟩⟩
  · exact ⟨fun _ hm ↦ hm.elim (fun ⟨h, _⟩ ↦ not_lt_of_gt h10 h) (fun ⟨h, _⟩ ↦ not_lt_of_gt h12 h),
      fun _ ↦ Or.inr ⟨h10, h12⟩⟩
  · exact ⟨fun h ↦
        (h.elim (fun ⟨h, _⟩ ↦ not_lt_of_gt h10 h) (fun ⟨_, h⟩ ↦ not_lt_of_gt h21 h)).elim,
      fun h ↦ absurd (Or.inr ⟨h21, h10⟩) h⟩

/-- Exactly `2` of the `6` permutations of `Fin 3` are monotone patterns (`1` and `swap 0 2`). -/
theorem card_filter_isMonotonePerm : (Finset.univ.filter IsMonotonePerm).card = 2 := by
  have hset : Finset.univ.filter IsMonotonePerm = {1, Equiv.swap (0 : Fin 3) 2} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, isMonotonePerm_iff]
    constructor
    · rintro (⟨h01, h12⟩ | ⟨h21, h10⟩)
      · left; apply Equiv.ext; intro i
        have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
        have : (σ 0 : ℕ) < (σ 1 : ℕ) := h01; have : (σ 1 : ℕ) < (σ 2 : ℕ) := h12
        have h0 : σ 0 = 0 := Fin.ext (by omega)
        have h1 : σ 1 = 1 := Fin.ext (by omega)
        have h2 : σ 2 = 2 := Fin.ext (by omega)
        fin_cases i <;> first | exact h0 | exact h1 | exact h2
      · right; apply Equiv.ext; intro i
        have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
        have : (σ 2 : ℕ) < (σ 1 : ℕ) := h21; have : (σ 1 : ℕ) < (σ 0 : ℕ) := h10
        have h0 : σ 0 = 2 := Fin.ext (by omega)
        have h1 : σ 1 = 1 := Fin.ext (by omega)
        have h2 : σ 2 = 0 := Fin.ext (by omega)
        fin_cases i
        · exact h0.trans (by decide : (2 : Fin 3) = Equiv.swap 0 2 0)
        · exact h1.trans (by decide : (1 : Fin 3) = Equiv.swap 0 2 1)
        · exact h2.trans (by decide : (0 : Fin 3) = Equiv.swap 0 2 2)
    · rintro (rfl | rfl) <;> decide
  rw [hset, Finset.card_pair]
  intro heq
  exact absurd (congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) heq) (by decide)

/-- Exactly `4` of the `6` permutations of `Fin 3` are change patterns. -/
theorem card_filter_isChangePerm : (Finset.univ.filter IsChangePerm).card = 4 := by
  have hcompl : Finset.univ.filter IsChangePerm =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ ¬ IsMonotonePerm σ) :=
    Finset.filter_congr fun σ _ ↦ isChangePerm_iff_not_isMonotonePerm σ
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) IsMonotonePerm
  rw [Finset.card_univ, card_perm_fin_three, card_filter_isMonotonePerm, ← hcompl] at hsum
  omega

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Measure-theoretic decomposition of `changeProbAt` into the `4` strict ordinal change patterns
when `P` is finite, the three coordinates are `P`-a.e. measurable, and pairwise ties among `X t`,
`X (t + τ)`, and `X (t + 2 * τ)` are `P`-null. -/
theorem changeProbAt_eq_sum_strict_patterns
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] {t τ : ℝ≥0}
    (h1 : AEMeasurable (X t) P) (h2 : AEMeasurable (X (t + τ)) P)
    (h3 : AEMeasurable (X (t + 2 * τ)) P)
    (ht12 : P {ω | X t ω = X (t + τ) ω} = 0) (ht23 : P {ω | X (t + τ) ω = X (t + 2 * τ) ω} = 0)
    (ht13 : P {ω | X t ω = X (t + 2 * τ) ω} = 0) :
    changeProbAt X P t τ =
      P.real {ω | X t ω < X (t + 2 * τ) ω ∧ X (t + 2 * τ) ω < X (t + τ) ω} +
        P.real {ω | X (t + 2 * τ) ω < X t ω ∧ X t ω < X (t + τ) ω} +
        P.real {ω | X (t + τ) ω < X t ω ∧ X t ω < X (t + 2 * τ) ω} +
        P.real {ω | X (t + τ) ω < X (t + 2 * τ) ω ∧ X (t + 2 * τ) ω < X t ω} := by
  let E₁ : Set Ω := {ω | X t ω < X (t + 2 * τ) ω ∧ X (t + 2 * τ) ω < X (t + τ) ω}
  let E₂ : Set Ω := {ω | X (t + 2 * τ) ω < X t ω ∧ X t ω < X (t + τ) ω}
  let E₃ : Set Ω := {ω | X (t + τ) ω < X t ω ∧ X t ω < X (t + 2 * τ) ω}
  let E₄ : Set Ω := {ω | X (t + τ) ω < X (t + 2 * τ) ω ∧ X (t + 2 * τ) ω < X t ω}
  have hE₂ : NullMeasurableSet E₂ P :=
    ((h3.prodMk h1).nullMeasurable (measurableSet_lt measurable_fst measurable_snd)).inter
      ((h1.prodMk h2).nullMeasurable (measurableSet_lt measurable_fst measurable_snd))
  have hE₄ : NullMeasurableSet E₄ P :=
    ((h2.prodMk h3).nullMeasurable (measurableSet_lt measurable_fst measurable_snd)).inter
      ((h3.prodMk h1).nullMeasurable (measurableSet_lt measurable_fst measurable_snd))
  have hd12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ ha hb ↦ lt_asymm ha.1 hb.1
  have hd34 : Disjoint E₃ E₄ := Set.disjoint_left.mpr fun _ ha hb ↦ lt_asymm ha.2 hb.2
  have hA : ({ω | X t ω < X (t + τ) ω ∧ X (t + 2 * τ) ω ≤ X (t + τ) ω} : Set Ω) =ᵐ[P] E₁ ∪ E₂ := by
    refine ae_eq_set.mpr ⟨measure_mono_null (fun ω ⟨⟨h01, h21⟩, hnot⟩ ↦ ?_)
        (measure_union_null ht23 ht13), measure_mono_null (fun ω ⟨hu, hnot⟩ ↦ ?_) measure_empty⟩
    · rcases lt_or_eq_of_le h21 with hlt | heq
      · rcases lt_trichotomy (X t ω) (X (t + 2 * τ) ω) with h | h | h
        · exact absurd (Or.inl ⟨h, hlt⟩) hnot
        · exact Or.inr h
        · exact absurd (Or.inr ⟨h, h01⟩) hnot
      · exact Or.inl heq.symm
    · rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnot ⟨ha.trans hb, hb.le⟩
      · exact hnot ⟨hb, (ha.trans hb).le⟩
  have hB : ({ω | X (t + τ) ω ≤ X t ω ∧ X (t + τ) ω < X (t + 2 * τ) ω} : Set Ω) =ᵐ[P] E₃ ∪ E₄ := by
    refine ae_eq_set.mpr ⟨measure_mono_null (fun ω ⟨⟨h10, h12⟩, hnot⟩ ↦ ?_)
        (measure_union_null ht12 ht13), measure_mono_null (fun ω ⟨hu, hnot⟩ ↦ ?_) measure_empty⟩
    · rcases lt_or_eq_of_le h10 with hlt | heq
      · rcases lt_trichotomy (X t ω) (X (t + 2 * τ) ω) with h | h | h
        · exact absurd (Or.inl ⟨hlt, h⟩) hnot
        · exact Or.inr h
        · exact absurd (Or.inr ⟨h12, h⟩) hnot
      · exact Or.inl heq.symm
    · rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hnot ⟨ha.le, ha.trans hb⟩
      · exact hnot ⟨(ha.trans hb).le, ha⟩
  rw [changeProbAt_apply, measureReal_congr hA, measureReal_congr hB,
    measureReal_union₀ hE₂ hd12.aedisjoint (measure_ne_top P _) (measure_ne_top P _),
    measureReal_union₀ hE₄ hd34.aedisjoint (measure_ne_top P _) (measure_ne_top P _)]
  ring

/-- Base-location (`t = 0`) decomposition of `changeProb` into the `4` strict ordinal change
patterns when pairwise ties among `X 0`, `X τ`, and `X (2 * τ)` are `P`-null. -/
theorem changeProb_eq_sum_strict_patterns
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] {τ : ℝ≥0}
    (h0 : AEMeasurable (X 0) P) (h1 : AEMeasurable (X τ) P) (h2 : AEMeasurable (X (2 * τ)) P)
    (ht01 : P {ω | X 0 ω = X τ ω} = 0) (ht12 : P {ω | X τ ω = X (2 * τ) ω} = 0)
    (ht02 : P {ω | X 0 ω = X (2 * τ) ω} = 0) :
    changeProb X P τ =
      P.real {ω | X 0 ω < X (2 * τ) ω ∧ X (2 * τ) ω < X τ ω} +
        P.real {ω | X (2 * τ) ω < X 0 ω ∧ X 0 ω < X τ ω} +
        P.real {ω | X τ ω < X 0 ω ∧ X 0 ω < X (2 * τ) ω} +
        P.real {ω | X τ ω < X (2 * τ) ω ∧ X (2 * τ) ω < X 0 ω} := by
  rw [← changeProbAt_zero_left]
  simpa only [zero_add] using
    changeProbAt_eq_sum_strict_patterns X P (t := 0) (τ := τ) h0 (by simpa using h1)
      (by simpa using h2) (by simpa using ht01) (by simpa using ht12) (by simpa using ht02)

end OrdinalPatterns

/-! ### Continuous-delay pattern stationarity and degenerate-increment counterexample -/

section StepStationarityAndCounterexample

private lemma sqrt_half_eq_sin_pi_div_four : √(1 / 2 : ℝ) = Real.sin (Real.pi / 4) := by
  rw [Real.sin_pi_div_four, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp; rw [Real.sq_sqrt zero_le_two]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma hasGaussianLaw_two_increments_prod
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (a₀ a₁ a₂ : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ (X a₁ ω - X a₀ ω, X a₂ ω - X a₁ ω)) P := by
  classical
  let I : Finset ℝ≥0 := {a₀, a₁, a₂}
  let p (x : ℝ≥0) (hx : x ∈ I) : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) ⟨x, hx⟩
  let L : (I → ℝ) →L[ℝ] (ℝ × ℝ) :=
    (p a₁ (by simp [I]) - p a₀ (by simp [I])).prod (p a₂ (by simp [I]) - p a₁ (by simp [I]))
  exact ((hgp.hasGaussianLaw I).map_fun L).congr (.of_forall fun _ ↦ rfl)

/-- **Continuous-delay pattern-occurrence stationarity**: for any zero-mean Gaussian process `X`
and any real delay `τ : ℝ≥0`, if the two consecutive step-`τ` increments at `t` match the
variances and covariance at `0`, then `changeProbAt X P t τ = changeProb X P τ`. -/
theorem changeProbAt_eq_changeProb_of_cov_stationary_stepIncrement
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P)
    (hmean : ∀ s : ℝ≥0, ∫ ω, X s ω ∂P = 0) {t τ : ℝ≥0}
    (hvar1 : Var[X (t + τ) - X t; P] = Var[X τ - X 0; P])
    (hvar2 : Var[X (t + 2 * τ) - X (t + τ); P] = Var[X (2 * τ) - X τ; P])
    (hcov : cov[X (t + τ) - X t, X (t + 2 * τ) - X (t + τ); P] =
      cov[X τ - X 0, X (2 * τ) - X τ; P]) :
    changeProbAt X P t τ = changeProb X P τ := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let U₁ : Ω → ℝ := X (t + τ) - X t; let U₂ : Ω → ℝ := X (t + 2 * τ) - X (t + τ)
  let V₁ : Ω → ℝ := X τ - X 0; let V₂ : Ω → ℝ := X (2 * τ) - X τ
  have hU : HasGaussianLaw (fun ω ↦ (U₁ ω, U₂ ω)) P :=
    hasGaussianLaw_two_increments_prod hgp t (t + τ) (t + 2 * τ)
  have hV : HasGaussianLaw (fun ω ↦ (V₁ ω, V₂ ω)) P :=
    hasGaussianLaw_two_increments_prod hgp 0 τ (2 * τ)
  have hU₁ : MemLp U₁ 2 P := hgp.hasGaussianLaw_sub.memLp_two
  have hU₂ : MemLp U₂ 2 P := hgp.hasGaussianLaw_sub.memLp_two
  have hV₁ : MemLp V₁ 2 P := hgp.hasGaussianLaw_sub.memLp_two
  have hV₂ : MemLp V₂ 2 P := hgp.hasGaussianLaw_sub.memLp_two
  have hm : ∀ a b : ℝ≥0, ∫ ω, (X a - X b) ω ∂P = 0 := fun a b ↦ by
    change ∫ ω, (X a ω - X b ω) ∂P = 0
    rw [integral_sub (hgp.hasGaussianLaw_eval a).integrable
      (hgp.hasGaussianLaw_eval b).integrable, hmean a, hmean b, sub_zero]
  refine changeProbAt_eq_changeProb_of_identDistrib_increments
    ⟨hU.aemeasurable, hV.aemeasurable, Measure.ext_of_charFunDual (funext fun L ↦ ?_)⟩
  change charFunDual (P.map (fun ω ↦ (U₁ ω, U₂ ω))) L =
    charFunDual (P.map (fun ω ↦ (V₁ ω, V₂ ω))) L
  rw [hU.charFunDual_map_eq_fun L, hV.charFunDual_map_eq_fun L]
  have hL : ∀ x y : ℝ, L (x, y) = L (1, 0) * x + L (0, 1) * y := fun x y ↦ by
    have hpair : (x, y) = x • (1, (0 : ℝ)) + y • ((0 : ℝ), 1) := by ext <;> simp
    conv_lhs => rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hint : ∀ {A B : Ω → ℝ}, MemLp A 2 P → MemLp B 2 P →
      ∫ ω, A ω ∂P = 0 → ∫ ω, B ω ∂P = 0 → ∫ ω, (L (1, 0) * A ω + L (0, 1) * B ω) ∂P = 0 :=
    fun hA hB hmA hmB ↦ by
      rw [integral_add ((hA.integrable one_le_two).const_mul _)
        ((hB.integrable one_le_two).const_mul _), integral_const_mul, integral_const_mul, hmA, hmB]
      ring
  rw [show (fun ω ↦ L (U₁ ω, U₂ ω)) = fun ω ↦ L (1, 0) * U₁ ω + L (0, 1) * U₂ ω from
      funext fun ω ↦ hL _ _,
    show (fun ω ↦ L (V₁ ω, V₂ ω)) = fun ω ↦ L (1, 0) * V₁ ω + L (0, 1) * V₂ ω from
      funext fun ω ↦ hL _ _,
    hint hU₁ hU₂ (hm _ _) (hm _ _), hint hV₁ hV₂ (hm _ _) (hm _ _),
    variance_fun_add (hU₁.const_mul _) (hU₂.const_mul _),
    variance_fun_add (hV₁.const_mul _) (hV₂.const_mul _),
    variance_const_mul, variance_const_mul, variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right, hvar1, hvar2, hcov]

/-- **Sharpness counterexample for increment-variance positivity in the Gaussian arcsine formula**:
on `(ℝ, gaussianReal 0 1)`, the constant centered Gaussian process `X t ω = ω` has unit marginal
variance at every `t`, zero increment variance, and `changeProb X P τ = 0`, whereas the arcsine
expression with zero-variance increment denominator evaluates to `1 / 2` for every `τ > 0`. -/
theorem exists_zeroMean_gaussianProcess_arcsin_counterexample :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → ℝ → ℝ),
      IsGaussianProcess X P ∧
      (∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0) ∧
      (∀ t : ℝ≥0, Var[X t; P] = 1) ∧
      ∀ τ : ℝ≥0, 0 < τ →
        Var[X τ - X 0; P] = 0 ∧
        changeProb X P τ = 0 ∧
        changeProb X P τ ≠
          1 - (2 / Real.pi) *
            Real.arcsin √(cov[X τ - X 0, X (2 * τ) - X τ; P] /
              (2 * √(Var[X τ - X 0; P] * Var[X (2 * τ) - X τ; P])) + 1 / 2) := by
  let P : Measure ℝ := gaussianReal 0 1
  let X : ℝ≥0 → ℝ → ℝ := fun _ ω ↦ ω
  have hgp : IsGaussianProcess X P := ⟨fun I ↦
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun
      (ContinuousLinearMap.pi fun _ : I ↦ ContinuousLinearMap.id ℝ ℝ)⟩
  have hsub : ∀ a b : ℝ≥0, X a - X b = (0 : ℝ → ℝ) := fun _ _ ↦ by ext ω; simp [X]
  refine ⟨P, inferInstance, X, hgp, fun _ ↦ integral_id_gaussianReal, fun _ ↦ by
    change Var[id; gaussianReal 0 1] = 1; simp [variance_id_gaussianReal], fun τ _ ↦ ?_⟩
  have hcp : changeProb X P τ = 0 := by simp [changeProb_apply, X]
  refine ⟨by rw [hsub τ 0, variance_zero], hcp, ?_⟩
  rw [hcp, hsub τ 0, variance_zero, covariance_zero_left, zero_mul, Real.sqrt_zero,
    mul_zero, div_zero, zero_add, sqrt_half_eq_sin_pi_div_four,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    show 1 - (2 / Real.pi) * (Real.pi / 4) = 1 / 2 by field_simp [Real.pi_ne_zero]; ring]
  norm_num

end StepStationarityAndCounterexample

/-! ### Non-fBm scale-dependent Gaussian process inhabiting Theorem 1 -/

section ScaleDependentThm1Witness

private lemma rpow_three_halves_quarter : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (2 : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma rpow_three_halves_half : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = √2 / 4 := by
  have h2 : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  rw [h2, Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp; rw [Real.sq_sqrt zero_le_two]; ring

private lemma sqrt_two_bounds : 1 < √2 ∧ √2 < 2 :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma isGaussianProcess_fbm_add_sin_prod
    {B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ} {P₀ : Measure (ℝ≥0 → ℝ)}
    (hB : IsGaussianProcess B P₀) :
    IsGaussianProcess
      (fun (t : ℝ≥0) (p : (ℝ≥0 → ℝ) × ℝ) ↦ B t p.1 + Real.sin (2 * Real.pi * (t : ℝ)) * p.2)
      (P₀.prod (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure P₀ := hB.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  let f : (ℝ≥0 → ℝ) → (I → ℝ) := fun ω i ↦ B i.1 ω
  have hf : HasGaussianLaw f P₀ := hB.hasGaussianLaw I
  have : IsGaussian (P₀.map f) := hf.isGaussian_map
  have hmap : (P₀.prod (gaussianReal 0 1)).map (Prod.map f id) =
      (P₀.map f).prod (gaussianReal 0 1) := by
    rw [← Measure.map_prod_map_of_aemeasurable P₀ (gaussianReal 0 1)
      hf.aemeasurable aemeasurable_id, Measure.map_id]
  have hpair : HasGaussianLaw (Prod.map f (id : ℝ → ℝ)) (P₀.prod (gaussianReal 0 1)) := by
    have : IsGaussian ((P₀.prod (gaussianReal 0 1)).map (Prod.map f id)) := by
      rw [hmap]; infer_instance
    exact IsGaussian.hasGaussianLaw
      ((hf.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable)
  let L : (I → ℝ) × ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (I → ℝ) ℝ) +
      (Real.sin (2 * Real.pi * (i.1 : ℝ))) • ContinuousLinearMap.snd ℝ (I → ℝ) ℝ
  exact (hpair.map_fun L).congr (.of_forall fun _ ↦ rfl)

private lemma changeProb_gt_half_of_cov_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess W P) (hmean : ∀ t : ℝ≥0, ∫ ω, W t ω ∂P = 0) {τ : ℝ≥0}
    (hv1 : 0 < Var[W τ - W 0; P]) (hv2 : 0 < Var[W (2 * τ) - W τ; P])
    (hcov_neg : cov[W τ - W 0, W (2 * τ) - W τ; P] < 0) :
    1 / 2 < changeProb W P τ := by
  rw [changeProb_eq_arcsin_of_isGaussianProcess hgp hmean hv1 hv2]
  set q := cov[W τ - W 0, W (2 * τ) - W τ; P] /
    (2 * √(Var[W τ - W 0; P] * Var[W (2 * τ) - W τ; P])) + 1 / 2
  have hq_lt : q < 1 / 2 := by
    dsimp [q]; linarith [div_neg_of_neg_of_pos hcov_neg
      (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hv1 hv2)))]
  have hsqrt_lt : √q < √(1 / 2 : ℝ) := by
    by_cases hq0 : 0 ≤ q
    · exact Real.sqrt_lt_sqrt hq0 hq_lt
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hq0)]; exact Real.sqrt_pos.mpr (by norm_num)
  have harcsin : Real.arcsin √q < Real.pi / 4 := by
    calc Real.arcsin √q < Real.arcsin √(1 / 2 : ℝ) := Real.arcsin_lt_arcsin
          (by linarith [Real.sqrt_nonneg q]) hsqrt_lt
          (by rw [sqrt_half_eq_sin_pi_div_four]; exact Real.sin_le_one _)
      _ = Real.pi / 4 := by rw [sqrt_half_eq_sin_pi_div_four,
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hmul := mul_lt_mul_of_pos_left harcsin (div_pos two_pos Real.pi_pos)
  rw [show (2 / Real.pi) * (Real.pi / 4) = 1 / 2 by field_simp [Real.pi_ne_zero]; ring] at hmul
  linarith

private lemma changeProb_lt_half_of_cov_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess W P) (hmean : ∀ t : ℝ≥0, ∫ ω, W t ω ∂P = 0) {τ : ℝ≥0}
    (hv1 : 0 < Var[W τ - W 0; P]) (hv2 : 0 < Var[W (2 * τ) - W τ; P])
    (hcov_pos : 0 < cov[W τ - W 0, W (2 * τ) - W τ; P])
    (hcov_le : cov[W τ - W 0, W (2 * τ) - W τ; P] ≤
      √(Var[W τ - W 0; P] * Var[W (2 * τ) - W τ; P])) :
    changeProb W P τ < 1 / 2 := by
  rw [changeProb_eq_arcsin_of_isGaussianProcess hgp hmean hv1 hv2]
  set d := √(Var[W τ - W 0; P] * Var[W (2 * τ) - W τ; P])
  have hd : 0 < d := Real.sqrt_pos.mpr (mul_pos hv1 hv2)
  set q := cov[W τ - W 0, W (2 * τ) - W τ; P] / (2 * d) + 1 / 2
  have hq_gt : 1 / 2 < q := by dsimp [q]; linarith [div_pos hcov_pos (mul_pos two_pos hd)]
  have hq_le : q ≤ 1 := by
    have : cov[W τ - W 0, W (2 * τ) - W τ; P] / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos two_pos hd) two_pos]; linarith
    dsimp [q]; linarith
  have harcsin : Real.pi / 4 < Real.arcsin √q := by
    calc Real.pi / 4 = Real.arcsin √(1 / 2 : ℝ) := by rw [sqrt_half_eq_sin_pi_div_four,
          Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      _ < Real.arcsin √q := Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)])
          (Real.sqrt_lt_sqrt (by norm_num) hq_gt) (by simpa using Real.sqrt_le_sqrt hq_le)
  have hmul := mul_lt_mul_of_pos_left harcsin (div_pos two_pos Real.pi_pos)
  rw [show (2 / Real.pi) * (Real.pi / 4) = 1 / 2 by field_simp [Real.pi_ne_zero]; ring] at hmul
  linarith

private lemma fbm_add_sin_mean_zero
    {B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ} {P₀ : Measure (ℝ≥0 → ℝ)}
    (hB : IsFractionalBrownianMotion (3 / 4) B P₀) (t : ℝ≥0) :
    ∫ p : (ℝ≥0 → ℝ) × ℝ, (B t p.1 + Real.sin (2 * Real.pi * (t : ℝ)) * p.2)
      ∂(P₀.prod (gaussianReal 0 1)) = 0 := by
  have : IsProbabilityMeasure P₀ := hB.isProbabilityMeasure
  let Q : Measure ((ℝ≥0 → ℝ) × ℝ) := P₀.prod (gaussianReal 0 1)
  have hmp₁ : MeasurePreserving Prod.fst Q P₀ := measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd Q (gaussianReal 0 1) := measurePreserving_snd
  have h1 : Integrable (B t ∘ Prod.fst) Q :=
    hmp₁.integrable_comp_of_integrable (hB.integrable_eval t)
  have h2 : Integrable (fun p : (ℝ≥0 → ℝ) × ℝ ↦ Real.sin (2 * Real.pi * (t : ℝ)) * p.2) Q :=
    (hmp₂.integrable_comp_of_integrable
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable).const_mul _
  have hi1 : ∫ p, B t p.1 ∂Q = ∫ ω, B t ω ∂P₀ := by
    have hm : AEStronglyMeasurable (B t) (Q.map Prod.fst) := by
      rw [hmp₁.map_eq]; exact (hB.aemeasurable t).aestronglyMeasurable
    simpa only [hmp₁.map_eq] using (integral_map measurable_fst.aemeasurable hm).symm
  have hi2 : ∫ p : (ℝ≥0 → ℝ) × ℝ, p.2 ∂Q = ∫ z, z ∂(gaussianReal 0 1) := by
    simpa only [hmp₂.map_eq, id_eq] using
      (integral_map (μ := Q) (f := (id : ℝ → ℝ)) measurable_snd.aemeasurable
        measurable_id.aestronglyMeasurable).symm
  change ∫ p, ((B t ∘ Prod.fst) p + Real.sin (2 * Real.pi * (t : ℝ)) * p.2) ∂Q = 0
  rw [integral_add h1 h2, integral_const_mul, Function.comp_def, hi1, hi2,
    hB.integral_eval t, integral_id_gaussianReal]; ring

private lemma fbm_add_sin_cov_add
    {P₀ : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P₀]
    {f₁ f₂ : (ℝ≥0 → ℝ) → ℝ} (c₁ c₂ : ℝ) (hf₁ : MemLp f₁ 2 P₀) (hf₂ : MemLp f₂ 2 P₀) :
    cov[fun p : (ℝ≥0 → ℝ) × ℝ ↦ f₁ p.1 + c₁ * p.2,
        fun p : (ℝ≥0 → ℝ) × ℝ ↦ f₂ p.1 + c₂ * p.2; P₀.prod (gaussianReal 0 1)] =
      cov[f₁, f₂; P₀] + c₁ * c₂ := by
  let Q : Measure ((ℝ≥0 → ℝ) × ℝ) := P₀.prod (gaussianReal 0 1)
  have hmp₁ : MeasurePreserving Prod.fst Q P₀ := measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd Q (gaussianReal 0 1) := measurePreserving_snd
  have hmf₁ : MemLp (f₁ ∘ Prod.fst) 2 Q := hf₁.comp_measurePreserving hmp₁
  have hmf₂ : MemLp (f₂ ∘ Prod.fst) 2 Q := hf₂.comp_measurePreserving hmp₁
  have hmz : MemLp (Prod.snd : (ℝ≥0 → ℝ) × ℝ → ℝ) 2 Q :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).memLp_two.comp_measurePreserving hmp₂
  have hc_f : cov[f₁ ∘ Prod.fst, f₂ ∘ Prod.fst; Q] = cov[f₁, f₂; P₀] := by
    have h := covariance_map (μ := Q) (Z := Prod.fst) (X := f₁) (Y := f₂)
      (by rw [hmp₁.map_eq]; exact hf₁.aestronglyMeasurable)
      (by rw [hmp₁.map_eq]; exact hf₂.aestronglyMeasurable) measurable_fst.aemeasurable
    rw [hmp₁.map_eq] at h; exact h.symm
  have hc_z : cov[Prod.snd, Prod.snd; Q] = 1 := by
    have h := covariance_map (μ := Q) (Z := Prod.snd) (X := (id : ℝ → ℝ)) (Y := id)
      (by rw [hmp₂.map_eq]; exact measurable_id.aestronglyMeasurable)
      (by rw [hmp₂.map_eq]; exact measurable_id.aestronglyMeasurable) measurable_snd.aemeasurable
    rw [hmp₂.map_eq, covariance_self measurable_id.aemeasurable] at h
    simpa [variance_id_gaussianReal] using h.symm
  have hz1 : cov[f₁ ∘ Prod.fst, Prod.snd; Q] = 0 :=
    (indepFun_prod₀ hf₁.aemeasurable aemeasurable_id).covariance_eq_zero hmf₁ hmz
  have hz2 : cov[f₂ ∘ Prod.fst, Prod.snd; Q] = 0 :=
    (indepFun_prod₀ hf₂.aemeasurable aemeasurable_id).covariance_eq_zero hmf₂ hmz
  change cov[(f₁ ∘ Prod.fst) + c₁ • Prod.snd, (f₂ ∘ Prod.fst) + c₂ • Prod.snd; Q] = _
  rw [covariance_add_left hmf₁ (hmz.const_smul c₁) (hmf₂.add (hmz.const_smul c₂)),
    covariance_add_right hmf₁ hmf₂ (hmz.const_smul c₂),
    covariance_add_right (hmz.const_smul c₁) hmf₂ (hmz.const_smul c₂),
    covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right,
    hz1, covariance_comm Prod.snd, hz2, hc_f, hc_z]
  ring

private lemma fbm_three_quarters_quarter_cov
    {B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ} {P₀ : Measure (ℝ≥0 → ℝ)}
    (hB : IsFractionalBrownianMotion (3 / 4) B P₀) (a : ℝ≥0) :
    cov[B (a + 1 / 4) - B a, B (a + 1 / 2) - B (a + 1 / 4); P₀] = (√2 - 1) / 8 := by
  rw [covariance_sub_sub_of_isFractionalBrownianMotion hB a (a + 1 / 4) (a + 1 / 4) (a + 1 / 2)]
  push_cast
  rw [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, sub_self, abs_zero,
    Real.zero_rpow (by norm_num),
    show (a : ℝ) - ((a : ℝ) + 1 / 2) = -(1 / 2) by ring, abs_neg, abs_of_nonneg (by norm_num),
    show (a : ℝ) - ((a : ℝ) + 1 / 4) = -(1 / 4) by ring, abs_neg, abs_of_nonneg (by norm_num),
    show (a : ℝ) + 1 / 4 - ((a : ℝ) + 1 / 2) = -(1 / 4) by ring, abs_neg,
    abs_of_nonneg (by norm_num), rpow_three_halves_half, rpow_three_halves_quarter]
  ring

/-- **Non-fBm scale-dependent Gaussian process with classical Hurst exponent `3 / 4` and
non-stationary quarter-step change probabilities**: perturbing an everywhere-continuous fractional
Brownian motion `B` at Hurst exponent `H = 3 / 4` by an independent `1`-periodic Gaussian sinusoid
`sin(2 π t) * Z` (`Z ~ N(0, 1)`) yields an everywhere-continuous centered Gaussian process `X` on
`(ℝ≥0 → ℝ) × ℝ` with `X 0 =ᵐ[Q] 0`, covariance-stationary unit increments, positive marginal
variances at positive times, `incrAutocorr X Q τ / τ ^ (2 * (3 / 4) - 2) → 3 / 8`, and
`HasHurstExponent X Q (3 / 4)` sandwiched between `liminf` and `limsup` of `hurstDelay X Q`, yet
`¬ IsFractionalBrownianMotion (3 / 4) X Q`, `hurstDelay X Q (1 / 4) ≠ 3 / 4`, and
`changeProbAt X Q (1 / 8) (1 / 4) ≠ changeProb X Q (1 / 4)`. -/
theorem exists_nonFbm_gaussianProcess_thm1_witness :
    ∃ (Q : Measure ((ℝ≥0 → ℝ) × ℝ)) (_ : IsProbabilityMeasure Q)
      (X : ℝ≥0 → (ℝ≥0 → ℝ) × ℝ → ℝ),
      IsGaussianProcess X Q ∧
      (∀ p, Continuous (X · p)) ∧
      X 0 =ᵐ[Q] 0 ∧
      (∀ t : ℝ≥0, ∫ p, X t p ∂Q = 0) ∧
      (∀ τ t₁ t₂ : ℝ≥0,
        cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; Q] =
          cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; Q]) ∧
      (∀ t : ℝ≥0, 0 < t → 0 < Var[X t; Q]) ∧
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X Q τ / (τ : ℝ) ^ (2 * (3 / 4 : ℝ) - 2))
        atTop (𝓝 (3 / 8 : ℝ)) ∧
      HasHurstExponent X Q (3 / 4) ∧
      Filter.liminf (fun τ : ℝ≥0 ↦ (hurstDelay X Q τ : EReal)) atTop ≤ ((3 / 4 : ℝ) : EReal) ∧
      ((3 / 4 : ℝ) : EReal) ≤ Filter.limsup (fun τ : ℝ≥0 ↦ (hurstDelay X Q τ : EReal)) atTop ∧
      ¬ IsFractionalBrownianMotion (3 / 4) X Q ∧
      hurstDelay X Q (1 / 4) ≠ 3 / 4 ∧
      changeProbAt X Q (1 / 8) (1 / 4) ≠ changeProb X Q (1 / 4) := by
  obtain ⟨P₀, hP₀, B, hB, hB_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 3 / 4) (by norm_num) (by norm_num)
  let Q : Measure ((ℝ≥0 → ℝ) × ℝ) := P₀.prod (gaussianReal 0 1)
  let s : ℝ≥0 → ℝ := fun t ↦ Real.sin (2 * Real.pi * (t : ℝ))
  let X : ℝ≥0 → (ℝ≥0 → ℝ) × ℝ → ℝ := fun t p ↦ B t p.1 + s t * p.2
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 0 := by simp [s]
  have hs_per : ∀ t : ℝ≥0, s (t + 1) = s t := fun t ↦ by
    dsimp [s]; rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hgp : IsGaussianProcess X Q := isGaussianProcess_fbm_add_sin_prod hB.isGaussianProcess
  have hcont : ∀ p, Continuous (X · p) := fun p ↦ (hB_cont p.1).add
    ((Real.continuous_sin.comp (continuous_const.mul NNReal.continuous_coe)).mul continuous_const)
  have hmp₁ : MeasurePreserving Prod.fst Q P₀ := measurePreserving_fst
  have hX0 : X 0 =ᵐ[Q] 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (hB.eval_zero_ae_eq_zero (by norm_num))] with p hp
    simpa only [X, hs0, zero_mul, add_zero, Function.comp_apply, Pi.zero_apply] using hp
  have hmean : ∀ t : ℝ≥0, ∫ p, X t p ∂Q = 0 := fun t ↦ fbm_add_sin_mean_zero hB t
  have hcov_sub : ∀ a b c d : ℝ≥0, cov[X b - X a, X d - X c; Q] =
      cov[B b - B a, B d - B c; P₀] + (s b - s a) * (s d - s c) := fun a b c d ↦ by
    rw [show X b - X a = fun p ↦ (B b - B a) p.1 + (s b - s a) * p.2 by ext p; simp [X]; ring,
      show X d - X c = fun p ↦ (B d - B c) p.1 + (s d - s c) * p.2 by ext p; simp [X]; ring]
    exact fbm_add_sin_cov_add _ _ hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two
      hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  have hvar_X : ∀ t : ℝ≥0, Var[X t; Q] = (t : ℝ) ^ (3 / 2 : ℝ) + s t ^ 2 := fun t ↦ by
    rw [← covariance_self (hgp.aemeasurable t)]
    have hc := fbm_add_sin_cov_add (s t) (s t)
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [covariance_self (hB.aemeasurable t), hB.variance_eval (by norm_num) t] at hc
    simpa [X, show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, sq] using hc
  have hvar_pos : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; Q] := fun t ht ↦ by
    rw [hvar_X t]
    linarith [Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) (3 / 2 : ℝ), sq_nonneg (s t)]
  have hvar_sub : ∀ a b : ℝ≥0,
      Var[X b - X a; Q] = |(b : ℝ) - (a : ℝ)| ^ (3 / 2 : ℝ) + (s b - s a) ^ 2 := fun a b ↦ by
    rw [← covariance_self hgp.hasGaussianLaw_sub.aemeasurable, hcov_sub a b a b,
      covariance_self hB.isGaussianProcess.hasGaussianLaw_sub.aemeasurable,
      variance_sub_of_isFractionalBrownianMotion hB (by norm_num) a b,
      show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, sq]
  have hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; Q] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; Q] := fun τ t₁ t₂ ↦ by
    rw [hcov_sub, hcov_sub, hs_per, hs_per, hs_per, hs_per]
    simpa using covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hB τ t₁ t₂
  have hac_eq : ∀ τ : ℝ≥0, incrAutocorr X Q τ = incrAutocorr B P₀ τ := fun τ ↦ by
    rw [incrAutocorr_apply, incrAutocorr_apply, hvar_X 1, hs1, NNReal.coe_one, Real.one_rpow,
      sq, mul_zero, add_zero, hB.variance_eval (by norm_num) 1, NNReal.coe_one, Real.one_rpow,
      div_one, div_one]
    have hunit : X (τ + 1) - X τ = (B (τ + 1) - B τ) ∘ Prod.fst := by ext p; simp [X, hs_per τ]
    have hX1 : X 1 = B 1 ∘ Prod.fst := by ext p; simp [X, hs1]
    rw [hunit, hX1]
    have h := covariance_map (μ := Q) (Z := Prod.fst) (X := B (τ + 1) - B τ) (Y := B 1)
      (by rw [hmp₁.map_eq]
          exact hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two.aestronglyMeasurable)
      (by rw [hmp₁.map_eq]; exact (hB.aemeasurable 1).aestronglyMeasurable)
      measurable_fst.aemeasurable
    rw [hmp₁.map_eq] at h; exact h.symm
  have ha5 : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X Q τ / (τ : ℝ) ^ (2 * (3 / 4 : ℝ) - 2))
      atTop (𝓝 (3 / 8 : ℝ)) := by
    have hB_lim := tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion hB (by norm_num)
    rw [show (3 / 4 : ℝ) * (2 * (3 / 4 : ℝ) - 1) = 3 / 8 by norm_num] at hB_lim
    simpa only [hac_eq] using hB_lim
  obtain ⟨hHurst, hliminf, hlimsup, _⟩ := hurstExponent_and_hurstDelay_bounds hgp hX0 hmean hstat
    hvar_pos (H := 3 / 4) (by norm_num) ⟨3 / 8, by norm_num, ha5⟩
  have hsq : s (1 / 4) = 1 := by
    dsimp [s]; rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsh : s (1 / 2) = 0 := by
    dsimp [s]; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hs18 : s (1 / 8) = √2 / 2 := by
    dsimp [s]; rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hs38 : s (3 / 8) = √2 / 2 := by
    dsimp [s]
    rw [show 2 * Real.pi * (3 / 8 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hs58 : s (5 / 8) = -(√2 / 2) := by
    dsimp [s]
    rw [show 2 * Real.pi * (5 / 8 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
  have hnot_fbm : ¬ IsFractionalBrownianMotion (3 / 4) X Q := fun hfbm ↦ by
    have hv := hfbm.variance_eval (by norm_num) (1 / 4)
    rw [hvar_X (1 / 4), hsq, show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num] at hv; linarith
  have h2q : (2 : ℝ≥0) * (1 / 4 : ℝ≥0) = 1 / 2 := by ext; norm_num
  have hvar_q : Var[X (1 / 4); Q] = 9 / 8 := by
    rw [hvar_X (1 / 4), hsq]; push_cast; rw [rpow_three_halves_quarter]; norm_num
  have hvar_h : Var[X (1 / 2); Q] = √2 / 4 := by
    rw [hvar_X (1 / 2), hsh]; push_cast; rw [rpow_three_halves_half]; norm_num
  have hvar_q2 : Var[X (2 * (1 / 4)) - X (1 / 4); Q] = 9 / 8 := by
    rw [h2q, hvar_sub (1 / 4) (1 / 2), hsh, hsq]; push_cast
    rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, abs_of_nonneg (by norm_num),
      rpow_three_halves_quarter]; norm_num
  have hhd_ne : hurstDelay X Q (1 / 4) ≠ 3 / 4 := by
    rw [hurstDelay_eq_half_logb_variance_ratio hgp hX0 hmean (by linarith)
      (by linarith) (by rw [h2q, hvar_h]; positivity), h2q, hvar_h, hvar_q]
    have hlog := Real.logb_neg one_lt_two (by positivity)
      (show (√2 / 4) / (9 / 8 : ℝ) < 1 by linarith [sqrt_two_bounds.2])
    linarith
  have hcp0_gt : 1 / 2 < changeProb X Q (1 / 4) := by
    have hv1 : Var[X (1 / 4) - X 0; Q] = 9 / 8 := by
      rw [hvar_sub 0 (1 / 4), hsq, hs0]; push_cast
      rw [sub_zero, abs_of_nonneg (by norm_num), rpow_three_halves_quarter]; norm_num
    have hcov0 : cov[X (1 / 4) - X 0, X (2 * (1 / 4)) - X (1 / 4); Q] = (√2 - 9) / 8 := by
      have hB0 := fbm_three_quarters_quarter_cov hB 0
      simp only [zero_add] at hB0
      rw [h2q, hcov_sub 0 (1 / 4) (1 / 4) (1 / 2), hB0, hs0, hsq, hsh]; ring
    exact changeProb_gt_half_of_cov_neg hgp hmean (by linarith) (by linarith)
      (by linarith [sqrt_two_bounds.2])
  have hcp1_lt : changeProbAt X Q (1 / 8) (1 / 4) < 1 / 2 := by
    let W : ℝ≥0 → (ℝ≥0 → ℝ) × ℝ → ℝ := X ∘ (1 / 8 + ·)
    have ha1 : (1 / 8 : ℝ≥0) + 1 / 4 = 3 / 8 := by ext; norm_num
    have ha2 : (1 / 8 : ℝ≥0) + 2 * (1 / 4 : ℝ≥0) = 5 / 8 := by ext; norm_num
    have ha2' : (1 / 8 : ℝ≥0) + 1 / 2 = 5 / 8 := by ext; norm_num
    have hv1 : Var[W (1 / 4) - W 0; Q] = 1 / 8 := by
      change Var[X (1 / 8 + 1 / 4) - X (1 / 8 + 0); Q] = 1 / 8
      rw [ha1, add_zero, hvar_sub (1 / 8) (3 / 8), hs38, hs18]; push_cast
      rw [show (3 / 8 : ℝ) - 1 / 8 = 1 / 4 by norm_num, abs_of_nonneg (by norm_num),
        rpow_three_halves_quarter]; norm_num
    have hv2 : Var[W (2 * (1 / 4)) - W (1 / 4); Q] = 17 / 8 := by
      change Var[X (1 / 8 + 2 * (1 / 4)) - X (1 / 8 + 1 / 4); Q] = 17 / 8
      rw [ha2, ha1, hvar_sub (3 / 8) (5 / 8), hs58, hs38]; push_cast
      rw [show (5 / 8 : ℝ) - 3 / 8 = 1 / 4 by norm_num, abs_of_nonneg (by norm_num),
        rpow_three_halves_quarter, show (-(√2 / 2) - √2 / 2) ^ 2 = (√2) ^ 2 by ring,
        Real.sq_sqrt zero_le_two]; norm_num
    have hcov1 : cov[W (1 / 4) - W 0, W (2 * (1 / 4)) - W (1 / 4); Q] = (√2 - 1) / 8 := by
      change cov[X (1 / 8 + 1 / 4) - X (1 / 8 + 0),
        X (1 / 8 + 2 * (1 / 4)) - X (1 / 8 + 1 / 4); Q] = (√2 - 1) / 8
      rw [ha1, ha2, add_zero, hcov_sub (1 / 8) (3 / 8) (3 / 8) (5 / 8), ← ha1, ← ha2',
        fbm_three_quarters_quarter_cov hB (1 / 8), ha1, ha2', hs18, hs38, hs58]; ring
    have hcov_le : cov[W (1 / 4) - W 0, W (2 * (1 / 4)) - W (1 / 4); Q] ≤
        √(Var[W (1 / 4) - W 0; Q] * Var[W (2 * (1 / 4)) - W (1 / 4); Q]) := by
      rw [hcov1, hv1, hv2]
      calc (√2 - 1) / 8 ≤ 1 / 8 := by linarith [sqrt_two_bounds.2]
        _ = √((1 / 8 : ℝ) * (1 / 8)) := by rw [← sq, Real.sqrt_sq (by norm_num)]
        _ ≤ √((1 / 8 : ℝ) * (17 / 8)) := Real.sqrt_le_sqrt (by norm_num)
    rw [show changeProbAt X Q (1 / 8) (1 / 4) = changeProb W Q (1 / 4) by
      simp [changeProbAt_apply, changeProb_apply, W]]
    exact changeProb_lt_half_of_cov_pos (hgp.comp_right (1 / 8 + ·)) (fun t ↦ hmean (1 / 8 + t))
      (by linarith) (by linarith) (by linarith [sqrt_two_bounds.1]) hcov_le
  exact ⟨Q, inferInstance, X, hgp, hcont, hX0, hmean, hstat, hvar_pos, ha5,
    hHurst, hliminf, hlimsup, hnot_fbm, hhd_ne, ne_of_lt (hcp1_lt.trans hcp0_gt)⟩

end ScaleDependentThm1Witness

/-! ### Directional profile change counts, pooled estimators, and maximal delay -/

section DirectionalProfiles

/-- Number of delay-`τ` change patterns in a discrete 1D profile `(x 0, ..., x m)` of length
`m + 1`; equals `0` when `m < 2 * τ`. -/
noncomputable def profileNumChanges (x : ℕ → ℝ) (m τ : ℕ) : ℕ :=
  if m < 2 * τ then 0
  else ∑ j ∈ Finset.range (m + 1 - 2 * τ),
    if (x j < x (j + τ) ∧ x (j + 2 * τ) ≤ x (j + τ)) ∨
        (x (j + τ) ≤ x j ∧ x (j + τ) < x (j + 2 * τ)) then 1 else 0

/-- Definitional expansion of `profileNumChanges`. -/
theorem profileNumChanges_def :
    profileNumChanges = fun (x : ℕ → ℝ) (m τ : ℕ) ↦
      if m < 2 * τ then 0
      else ∑ j ∈ Finset.range (m + 1 - 2 * τ),
        if (x j < x (j + τ) ∧ x (j + 2 * τ) ≤ x (j + τ)) ∨
            (x (j + τ) ≤ x j ∧ x (j + τ) < x (j + 2 * τ)) then 1 else 0 := rfl

/-- Pointwise evaluation formula for `profileNumChanges`. -/
@[grind =]
theorem profileNumChanges_apply (x : ℕ → ℝ) (m τ : ℕ) :
    profileNumChanges x m τ =
      if m < 2 * τ then 0
      else ∑ j ∈ Finset.range (m + 1 - 2 * τ),
        if (x j < x (j + τ) ∧ x (j + 2 * τ) ≤ x (j + τ)) ∨
            (x (j + τ) ≤ x j ∧ x (j + τ) < x (j + 2 * τ)) then 1 else 0 := rfl

/-- Short profiles with `m < 2 * τ` contribute `0` change patterns. -/
theorem profileNumChanges_of_lt (x : ℕ → ℝ) {m τ : ℕ} (h : m < 2 * τ) :
    profileNumChanges x m τ = 0 := by rw [profileNumChanges_apply, ite_eq_left h]

/-- `profileNumChanges` never exceeds the number of valid triples in the profile. -/
theorem profileNumChanges_le (x : ℕ → ℝ) (m τ : ℕ) :
    profileNumChanges x m τ ≤ if 2 * τ ≤ m then m + 1 - 2 * τ else 0 := by
  by_cases h : 2 * τ ≤ m
  · rw [ite_eq_left h, profileNumChanges_apply, ite_eq_right (not_lt.mpr h)]
    exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)
  · rw [ite_eq_right h, profileNumChanges_of_lt x (lt_of_not_ge h)]

/-- Invariance of `profileNumChanges` under strictly increasing transformations. -/
@[simp]
theorem profileNumChanges_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x : ℕ → ℝ) (m τ : ℕ) :
    profileNumChanges (fun j ↦ φ (x j)) m τ = profileNumChanges x m τ := by
  simp only [profileNumChanges_apply, hφ.lt_iff_lt, hφ.le_iff_le]

private lemma natCast_profileNumChanges_eq_sum_changeIndicatorAt_of_le
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {m τ : ℕ} (h : 2 * τ ≤ m) (ω : Ω) :
    (profileNumChanges (fun j ↦ X (j : ℝ≥0) ω) m τ : ℝ) =
      ∑ t ∈ Finset.range (m + 1 - 2 * τ), changeIndicatorAt X (t : ℝ≥0) (τ : ℝ≥0) ω := by
  rw [profileNumChanges_apply, ite_eq_right (not_lt.mpr h), Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [changeIndicatorAt_apply, show ((j + τ : ℕ) : ℝ≥0) = (j : ℝ≥0) + (τ : ℝ≥0) by push_cast; rfl,
    show ((j + 2 * τ : ℕ) : ℝ≥0) = (j : ℝ≥0) + 2 * (τ : ℝ≥0) by push_cast; rfl]
  by_cases h1 : X (j : ℝ≥0) ω < X ((j : ℝ≥0) + (τ : ℝ≥0)) ω ∧
      X ((j : ℝ≥0) + 2 * (τ : ℝ≥0)) ω ≤ X ((j : ℝ≥0) + (τ : ℝ≥0)) ω
  · have h2 : ¬ (X ((j : ℝ≥0) + (τ : ℝ≥0)) ω ≤ X (j : ℝ≥0) ω ∧
        X ((j : ℝ≥0) + (τ : ℝ≥0)) ω < X ((j : ℝ≥0) + 2 * (τ : ℝ≥0)) ω) :=
      fun h2 ↦ not_le_of_gt h1.1 h2.1
    rw [ite_eq_left (Or.inl h1), Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
      Nat.cast_one, add_zero]
  · by_cases h2 : X ((j : ℝ≥0) + (τ : ℝ≥0)) ω ≤ X (j : ℝ≥0) ω ∧
        X ((j : ℝ≥0) + (τ : ℝ≥0)) ω < X ((j : ℝ≥0) + 2 * (τ : ℝ≥0)) ω
    · rw [ite_eq_left (Or.inr h2), Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        Nat.cast_one, zero_add]
    · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Nat.cast_zero, add_zero]

/-- Exact bridge between `profileNumChanges` on length `N + 2 * τ + 1` and the sum of
`changeIndicatorAt` over `t ∈ {0, ..., N}`. -/
theorem natCast_profileNumChanges_eq_sum_changeIndicatorAt
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (N τ : ℕ) (ω : Ω) :
    (profileNumChanges (fun j ↦ X (j : ℝ≥0) ω) (N + 2 * τ) τ : ℝ) =
      ∑ t ∈ Finset.range (N + 1), changeIndicatorAt X (t : ℝ≥0) (τ : ℝ≥0) ω := by
  simpa [show N + 2 * τ + 1 - 2 * τ = N + 1 by omega] using
    natCast_profileNumChanges_eq_sum_changeIndicatorAt_of_le X (m := N + 2 * τ)
      (Nat.le_add_left (2 * τ) N) ω

/-- Exact bridge between `profileNumChanges` and `changeProbEst` for `1 ≤ N`. -/
theorem natCast_profileNumChanges_eq_mul_changeProbEst
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {N : ℕ} (hN : 1 ≤ N) (τ : ℕ) (ω : Ω) :
    (profileNumChanges (fun j ↦ X (j : ℝ≥0) ω) (N + 2 * τ) τ : ℝ) =
      (N : ℝ) * changeProbEst X N (τ : ℝ≥0) ω := by
  rw [natCast_profileNumChanges_eq_sum_changeIndicatorAt, changeProbEst_apply, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- Pooled directional change-probability estimator `\widehat{p}_\phi(\tau)` across `k` parallel
1D profiles, normalizing by the total count of valid delay-`τ` triples (`2 * τ ≤ m i`). -/
noncomputable def pooledChangeProbEst {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) : ℝ :=
  (∑ i : Fin k, (profileNumChanges (x i) (m i) τ : ℝ)) /
    ∑ i : Fin k, ((if 2 * τ ≤ m i then m i + 1 - 2 * τ else 0 : ℕ) : ℝ)

/-- Definitional expansion of `pooledChangeProbEst`. -/
theorem pooledChangeProbEst_def {k : ℕ} :
    pooledChangeProbEst (k := k) = fun x m τ ↦
      (∑ i : Fin k, (profileNumChanges (x i) (m i) τ : ℝ)) /
        ∑ i : Fin k, ((if 2 * τ ≤ m i then m i + 1 - 2 * τ else 0 : ℕ) : ℝ) := rfl

/-- Pointwise evaluation formula for `pooledChangeProbEst`. -/
@[grind =]
theorem pooledChangeProbEst_apply {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    pooledChangeProbEst x m τ =
      (∑ i : Fin k, (profileNumChanges (x i) (m i) τ : ℝ)) /
        ∑ i : Fin k, ((if 2 * τ ≤ m i then m i + 1 - 2 * τ else 0 : ℕ) : ℝ) := rfl

/-- `pooledChangeProbEst` is always nonnegative. -/
theorem pooledChangeProbEst_nonneg {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    0 ≤ pooledChangeProbEst x m τ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- `pooledChangeProbEst` never exceeds `1`. -/
theorem pooledChangeProbEst_le_one {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    pooledChangeProbEst x m τ ≤ 1 := by
  rw [pooledChangeProbEst_apply]
  set D : ℝ := ∑ i : Fin k, ((if 2 * τ ≤ m i then m i + 1 - 2 * τ else 0 : ℕ) : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases hD.eq_or_lt with hD0 | hD_pos
  · rw [← hD0, div_zero]; exact zero_le_one
  · exact (div_le_one hD_pos).mpr (Finset.sum_le_sum fun i _ ↦
      Nat.cast_le.mpr (profileNumChanges_le (x i) (m i) τ))

/-- Invariance of `pooledChangeProbEst` under strictly increasing transformations. -/
@[simp]
theorem pooledChangeProbEst_comp_strictMono {k : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    pooledChangeProbEst (fun i j ↦ φ (x i j)) m τ = pooledChangeProbEst x m τ := by
  simp only [pooledChangeProbEst_apply, profileNumChanges_comp_strictMono hφ]

/-- **Exact finite-sample unbiasedness of `pooledChangeProbEst`**: whenever at least one profile
contains a valid delay-`τ` triple (`∃ i, 2 * τ ≤ m i`) and every profile has constant shifted change
probability `p` at delay `τ`, `∫ ω, pooledChangeProbEst (fun i j ↦ X i j ω) m τ ∂P = p`. -/
theorem integral_pooledChangeProbEst
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {k : ℕ} {X : Fin k → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] {m : Fin k → ℕ} {τ : ℕ} {p : ℝ}
    (hX : ∀ (i : Fin k) (t : ℝ≥0), AEMeasurable (X i t) P)
    (hm : ∃ i : Fin k, 2 * τ ≤ m i)
    (hpat : ∀ (i : Fin k) (j : ℕ), changeProbAt (X i) P (j : ℝ≥0) (τ : ℝ≥0) = p) :
    ∫ ω, pooledChangeProbEst (fun i j ↦ X i (j : ℝ≥0) ω) m τ ∂P = p := by
  let w : Fin k → ℝ := fun i ↦ ((if 2 * τ ≤ m i then m i + 1 - 2 * τ else 0 : ℕ) : ℝ)
  have hD_pos : 0 < ∑ i : Fin k, w i := by
    obtain ⟨i₀, hi₀⟩ := hm
    have hw : 0 < w i₀ := by dsimp [w]; rw [ite_eq_left hi₀]; exact Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le hw (Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.mem_univ i₀))
  have hterm : ∀ i : Fin k,
      Integrable (fun ω ↦ (profileNumChanges (fun j ↦ X i (j : ℝ≥0) ω) (m i) τ : ℝ)) P ∧
      ∫ ω, (profileNumChanges (fun j ↦ X i (j : ℝ≥0) ω) (m i) τ : ℝ) ∂P = w i * p := fun i ↦ by
    by_cases hi : 2 * τ ≤ m i
    · have hfun : (fun ω ↦ (profileNumChanges (fun j ↦ X i (j : ℝ≥0) ω) (m i) τ : ℝ)) =
          fun ω ↦ ∑ j ∈ Finset.range (m i + 1 - 2 * τ),
            changeIndicatorAt (X i) (j : ℝ≥0) (τ : ℝ≥0) ω :=
        funext fun ω ↦ natCast_profileNumChanges_eq_sum_changeIndicatorAt_of_le (X i) hi ω
      rw [hfun]
      refine ⟨integrable_finsetSum _ fun j _ ↦
        integrable_changeIndicatorAt (hX i _) (hX i _) (hX i _), ?_⟩
      rw [integral_finsetSum _ fun j _ ↦ integrable_changeIndicatorAt (hX i _) (hX i _) (hX i _)]
      dsimp [w]; rw [ite_eq_left hi]
      calc ∑ j ∈ Finset.range (m i + 1 - 2 * τ),
              ∫ ω, changeIndicatorAt (X i) (j : ℝ≥0) (τ : ℝ≥0) ω ∂P
          = ∑ _j ∈ Finset.range (m i + 1 - 2 * τ), p := Finset.sum_congr rfl fun j _ ↦ by
              rw [integral_changeIndicatorAt (hX i _) (hX i _) (hX i _), hpat i j]
        _ = ((m i + 1 - 2 * τ : ℕ) : ℝ) * p := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · have hfun : (fun ω ↦ (profileNumChanges (fun j ↦ X i (j : ℝ≥0) ω) (m i) τ : ℝ)) =
          fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ by simp [profileNumChanges_of_lt _ (lt_of_not_ge hi)]
      rw [hfun]; dsimp [w]; rw [ite_eq_right hi, Nat.cast_zero, zero_mul]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  simp_rw [pooledChangeProbEst_apply]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ (hterm i).1]
  simp_rw [fun i ↦ (hterm i).2]
  rw [← Finset.sum_mul, mul_div_cancel_left₀ p hD_pos.ne']

/-- Pooled directional Hurst-exponent estimator `h(pooledChangeProbEst x m τ)`. -/
noncomputable def pooledHurstDelayEst {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) : ℝ :=
  hurstTransform (pooledChangeProbEst x m τ)

/-- Definitional expansion of `pooledHurstDelayEst`. -/
theorem pooledHurstDelayEst_def {k : ℕ} :
    pooledHurstDelayEst (k := k) = fun x m τ ↦ hurstTransform (pooledChangeProbEst x m τ) := rfl

/-- Pointwise evaluation formula for `pooledHurstDelayEst`. -/
@[grind =]
theorem pooledHurstDelayEst_apply {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    pooledHurstDelayEst x m τ = hurstTransform (pooledChangeProbEst x m τ) := rfl

/-- Invariance of `pooledHurstDelayEst` under strictly increasing transformations. -/
@[simp]
theorem pooledHurstDelayEst_comp_strictMono {k : ℕ} {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    pooledHurstDelayEst (fun i j ↦ φ (x i j)) m τ = pooledHurstDelayEst x m τ := by
  simp only [pooledHurstDelayEst_apply, pooledChangeProbEst_comp_strictMono hφ]

/-- `pooledHurstDelayEst` is always at most `1`. -/
theorem pooledHurstDelayEst_le_one {k : ℕ} (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ) (τ : ℕ) :
    pooledHurstDelayEst x m τ ≤ 1 :=
  hurstTransform_le_one ⟨pooledChangeProbEst_nonneg x m τ, pooledChangeProbEst_le_one x m τ⟩

/-- **Short-profile signed-denominator counterexample**: summing the unclamped signed terms
`m i - 2 * τ + 1` across `k = 2` profiles with `τ = 2`, `m 0 = 4`, and a short profile `m 1 = 0`
yields denominator `-2 < 0` and ratio `-1 / 2 < 0` outside `[0, 1]`, whereas `pooledChangeProbEst`
equals `1`. -/
theorem exists_shortProfile_signedDenom_counterexample :
    ∃ (k τ : ℕ) (x : Fin k → ℕ → ℝ) (m : Fin k → ℕ),
      (∃ i : Fin k, 2 * τ ≤ m i) ∧
      (∃ i : Fin k, m i < 2 * τ) ∧
      (∑ i : Fin k, ((m i : ℝ) - 2 * (τ : ℝ) + 1)) < 0 ∧
      (∑ i : Fin k, (profileNumChanges (x i) (m i) τ : ℝ)) /
        (∑ i : Fin k, ((m i : ℝ) - 2 * (τ : ℝ) + 1)) < 0 ∧
      pooledChangeProbEst x m τ = 1 := by
  let x : Fin 2 → ℕ → ℝ := fun _ j ↦ if j = 2 then 1 else 0
  let m : Fin 2 → ℕ := ![4, 0]
  have hn0 : profileNumChanges (x 0) 4 2 = 1 := by
    rw [profileNumChanges_apply, ite_eq_right (by decide), show 4 + 1 - 2 * 2 = 1 by decide,
      Finset.sum_range_one]
    simp [x]
  have hn1 : profileNumChanges (x 1) 0 2 = 0 := profileNumChanges_of_lt _ (by decide)
  have hnum : (∑ i : Fin 2, (profileNumChanges (x i) (m i) 2 : ℝ)) = 1 := by
    rw [Fin.sum_univ_two]; simp [m, hn0, hn1]
  have hden : (∑ i : Fin 2, ((m i : ℝ) - 2 * ((2 : ℕ) : ℝ) + 1)) = -2 := by
    rw [Fin.sum_univ_two]; norm_num [m]
  have hpooled : pooledChangeProbEst x m 2 = 1 := by
    rw [pooledChangeProbEst_apply, hnum, Fin.sum_univ_two]; norm_num [m]
  refine ⟨2, 2, x, m, ⟨0, by simp [m]⟩, ⟨1, by simp [m]⟩, ?_, ?_, hpooled⟩
  · rw [hden]; norm_num
  · rw [hnum, hden]; norm_num

/-- Maximal integer pixel delay `⌈(wX * wY) ^ (1 / 4)⌉₊` for a rectangular grid of pixel
dimensions `wX × wY`. -/
noncomputable def maxDelayPixels (wX wY : ℕ) : ℕ :=
  Nat.ceil (((wX * wY : ℕ) : ℝ) ^ (1 / 4 : ℝ))

/-- Definitional expansion of `maxDelayPixels`. -/
theorem maxDelayPixels_def :
    maxDelayPixels = fun wX wY : ℕ ↦ Nat.ceil (((wX * wY : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := rfl

/-- Pointwise evaluation formula for `maxDelayPixels`. -/
@[grind =]
theorem maxDelayPixels_apply (wX wY : ℕ) :
    maxDelayPixels wX wY = Nat.ceil (((wX * wY : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := rfl

/-- For every non-degenerate pixel grid (`1 ≤ wX`, `1 ≤ wY`), `0 < maxDelayPixels wX wY`. -/
theorem maxDelayPixels_pos {wX wY : ℕ} (hX : 1 ≤ wX) (hY : 1 ≤ wY) :
    0 < maxDelayPixels wX wY := by
  rw [maxDelayPixels_apply, Nat.ceil_pos]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.mul_pos hX hY)) _

/-- Monotonicity of `maxDelayPixels` in both pixel dimensions. -/
theorem maxDelayPixels_mono {wX₁ wX₂ wY₁ wY₂ : ℕ} (hX : wX₁ ≤ wX₂) (hY : wY₁ ≤ wY₂) :
    maxDelayPixels wX₁ wY₁ ≤ maxDelayPixels wX₂ wY₂ :=
  Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.mul_le_mul hX hY)) (by norm_num))

/-- Exact fourth-power bracket characterization of `maxDelayPixels`. -/
theorem maxDelayPixels_eq_of_pow_four_lt_le {wX wY n : ℕ}
    (hlo : n ^ 4 < wX * wY) (hhi : wX * wY ≤ (n + 1) ^ 4) :
    maxDelayPixels wX wY = n + 1 := by
  rw [maxDelayPixels_apply]
  have hlo' : ((n : ℝ) ^ (4 : ℝ)) < ((wX * wY : ℕ) : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hlo
  have hhi' : ((wX * wY : ℕ) : ℝ) ≤ ((n + 1 : ℝ) ^ (4 : ℝ)) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hhi
  have hlt : (n : ℝ) < ((wX * wY : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) hlo' (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_mul (Nat.cast_nonneg n), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h
  have hle : ((wX * wY : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (n + 1 : ℝ) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hhi' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n + 1),
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hle)) (Nat.lt_ceil.mpr hlt)

/-- Evaluation of `maxDelayPixels` on a `2800 × 2800` pixel grid (`53`). -/
theorem maxDelayPixels_bolu_scale : maxDelayPixels 2800 2800 = 53 :=
  maxDelayPixels_eq_of_pow_four_lt_le (n := 52) (by norm_num) (by norm_num)

/-- Evaluation of `maxDelayPixels` on a `2333 × 800` pixel grid (`37`). -/
theorem maxDelayPixels_schwentesius_scale : maxDelayPixels 2333 800 = 37 :=
  maxDelayPixels_eq_of_pow_four_lt_le (n := 36) (by norm_num) (by norm_num)

/-- Distinct blocks `[r₁(2τ + 1), r₁(2τ + 1) + 2τ]` and `[r₂(2τ + 1), r₂(2τ + 1) + 2τ]` are
disjoint non-overlapping pattern intervals whenever `r₁ ≠ r₂`. -/
theorem disjoint_patternInterval {τ r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (Finset.Icc (r₁ * (2 * τ + 1)) (r₁ * (2 * τ + 1) + 2 * τ))
      (Finset.Icc (r₂ * (2 * τ + 1)) (r₂ * (2 * τ + 1) + 2 * τ)) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [Finset.mem_Icc] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Nat.mul_le_mul_right (2 * τ + 1) (show r₁ + 1 ≤ r₂ from hlt); nlinarith
  · have := Nat.mul_le_mul_right (2 * τ + 1) (show r₂ + 1 ≤ r₁ from hgt); nlinarith

end DirectionalProfiles

end Papers.arxiv_2111_08661
