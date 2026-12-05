module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Raj, Francis Bach, "Convergence of
   Uncertainty Sampling for Active Learning", arXiv:2110.15784 (v1),
   https://arxiv.org/abs/2110.15784. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15784.BinaryUpdates
public import Papers.arxiv_2110_15784.MultiClassUpdates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Infinite-Product Active-Learning Stream Engine

This module constructs generic i.i.d. data and Bernoulli-coin active-learning product spaces via
`MeasureTheory.Measure.infinitePi`, proving independence, identical distribution, discrete test
evaluations, and conditional expectation identities for coin-threshold query indicators used by
the joint non-vacuity witnesses and errata counterexamples for Raj and Bach (2021),
*Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`).

## Main declarations

- `Papers.arxiv_2110_15784.coinMeasure`, `Papers.arxiv_2110_15784.streamMeasure`:
  uniform `[0, 1]` coin measure and `Measure.infinitePi` stream-and-test probability measure.
- `Papers.arxiv_2110_15784.streamIter`, `Papers.arxiv_2110_15784.streamZ`:
  generic active-learning state recursion and Bernoulli query indicators realizing conditional
  query probabilities via uniform coin thresholds.
- `Papers.arxiv_2110_15784.indepFun_streamIter_step`,
  `Papers.arxiv_2110_15784.indepFun_streamIter_test`,
  `Papers.arxiv_2110_15784.indepFun_averagedIterate_streamIter_test`,
  `Papers.arxiv_2110_15784.identDistrib_streamSample`,
  `Papers.arxiv_2110_15784.condExp_streamZ_binary`,
  `Papers.arxiv_2110_15784.condExp_streamZ_multiClass`: independence, distributional
  invariance, and conditional query probability identities.
- `Papers.arxiv_2110_15784.streamMeasure_real_test`,
  `Papers.arxiv_2110_15784.streamMeasure_integral_test`,
  `Papers.arxiv_2110_15784.integral_streamMeasure_coin_indicator_le`,
  `Papers.arxiv_2110_15784.integral_streamMeasure_atom_coin`: discrete test-atom and
  coin-indicator expectation identities.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section StreamEngine

/-- Uniform `[0, 1]` probability measure realizing conditional Bernoulli coin flips. -/
noncomputable def coinMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `coinMeasure`. -/
theorem coinMeasure_def :
    coinMeasure = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
  unfold coinMeasure
  rfl

/-- `coinMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCoinMeasure : IsProbabilityMeasure coinMeasure :=
  ⟨by simp [coinMeasure_def, Real.volume_Icc]⟩

/-- Integrating the threshold indicator `u ≤ p` against `coinMeasure` yields `p` for
`p ∈ [0, 1]`. -/
theorem integral_coin_indicator_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u, (if u ≤ p then (1 : ℝ) else 0) ∂coinMeasure = p := by
  have hmeas : MeasurableSet {u : ℝ | u ≤ p} := measurableSet_le measurable_id measurable_const
  have hind : (fun u : ℝ => if u ≤ p then (1 : ℝ) else 0) =
      fun u => Set.indicator {u : ℝ | u ≤ p} 1 u := by
    ext u
    simp [Set.indicator_apply]
  rw [hind, integral_indicator_one hmeas, Measure.real_def, coinMeasure_def,
    Measure.restrict_apply hmeas]
  have hinter : {u : ℝ | u ≤ p} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) p := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hup, h0, _⟩
      exact ⟨h0, hup⟩
    · rintro ⟨h0, hup⟩
      exact ⟨hup, h0, le_trans hup hp1⟩
  rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hp0), sub_zero]

/-- Coordinate index type for the infinite active-learning stream (`none` for the test sample,
`some (t, false)` for round-`t` sample, `some (t, true)` for round-`t` Bernoulli coin). -/
abbrev StreamIdx : Type := Option (ℕ × Bool)

/-- Infinite product sample space carrying `m`-atom discrete data and `[0, 1]` coin flips. -/
abbrev StreamSpace (m : ℕ) : Type := StreamIdx → Fin m × ℝ

/-- Single-coordinate probability measure on `Fin m × ℝ`. -/
noncomputable def coinCoordMeasure {m : ℕ} (pAtom : PMF (Fin m)) : Measure (Fin m × ℝ) :=
  pAtom.toMeasure.prod coinMeasure

/-- `coinCoordMeasure pAtom` is a probability measure. -/
instance instIsProbabilityMeasureCoinCoordMeasure {m : ℕ} (pAtom : PMF (Fin m)) :
    IsProbabilityMeasure (coinCoordMeasure pAtom) := by
  unfold coinCoordMeasure
  infer_instance

/-- Infinite product probability measure on `StreamSpace m`. -/
noncomputable def streamMeasure {m : ℕ} (pAtom : PMF (Fin m)) : Measure (StreamSpace m) :=
  Measure.infinitePi (fun _ : StreamIdx => coinCoordMeasure pAtom)

/-- `streamMeasure pAtom` is a probability measure. -/
instance instIsProbabilityMeasureStreamMeasure {m : ℕ} (pAtom : PMF (Fin m)) :
    IsProbabilityMeasure (streamMeasure pAtom) := by
  unfold streamMeasure
  infer_instance

/-- Finset of all stream coordinates strictly before round `t`. -/
def streamPastFinset (t : ℕ) : Finset StreamIdx :=
  ((Finset.range t) ×ˢ (Finset.univ : Finset Bool)).image some

/-- Finset of past coordinates together with the round-`t` data coordinate `some (t, false)`. -/
def streamDataFinset (t : ℕ) : Finset StreamIdx :=
  insert (some (t, false)) (streamPastFinset t)

/-- `none` is never in `streamPastFinset t`. -/
theorem none_notMem_streamPastFinset (t : ℕ) : none ∉ streamPastFinset t := by
  simp [streamPastFinset]

/-- `some (t, false)` is never in `streamPastFinset t`. -/
theorem some_false_notMem_streamPastFinset (t : ℕ) :
    some (t, false) ∉ streamPastFinset t := by
  simp [streamPastFinset]

/-- `some (t, true)` is never in `streamDataFinset t`. -/
theorem some_true_notMem_streamDataFinset (t : ℕ) :
    some (t, true) ∉ streamDataFinset t := by
  simp [streamDataFinset, streamPastFinset]

private lemma streamPastFinset_subset_succ (t : ℕ) :
    streamPastFinset t ⊆ streamPastFinset (t + 1) := by
  intro idx hidx
  rw [streamPastFinset, Finset.mem_image] at hidx ⊢
  rcases hidx with ⟨⟨s, b⟩, hsb, rfl⟩
  rw [Finset.mem_product, Finset.mem_range] at hsb
  refine ⟨(s, b), ?_, rfl⟩
  rw [Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_lt hsb.1, Finset.mem_univ _⟩

private lemma some_false_mem_streamPastFinset_succ (t : ℕ) :
    some (t, false) ∈ streamPastFinset (t + 1) := by
  simp [streamPastFinset]

private lemma some_true_mem_streamPastFinset_succ (t : ℕ) :
    some (t, true) ∈ streamPastFinset (t + 1) := by
  simp [streamPastFinset]

/-- Round-`t` stream feature extracted from discrete atom `ω (some (t, false))`. -/
def streamSampleX {m : ℕ} {E : Type*} (xAtom : Fin m → E) (t : ℕ) (ω : StreamSpace m) : E :=
  xAtom (ω (some (t, false))).1

/-- Pointwise evaluation of `streamSampleX`. -/
@[simp]
theorem streamSampleX_apply {m : ℕ} {E : Type*} (xAtom : Fin m → E) (t : ℕ)
    (ω : StreamSpace m) :
    streamSampleX xAtom t ω = xAtom (ω (some (t, false))).1 := by unfold streamSampleX; rfl

/-- Round-`t` stream label extracted from discrete atom `ω (some (t, false))`. -/
def streamSampleY {m : ℕ} {Label : Type*} (yAtom : Fin m → Label) (t : ℕ)
    (ω : StreamSpace m) : Label :=
  yAtom (ω (some (t, false))).1

/-- Pointwise evaluation of `streamSampleY`. -/
@[simp]
theorem streamSampleY_apply {m : ℕ} {Label : Type*} (yAtom : Fin m → Label) (t : ℕ)
    (ω : StreamSpace m) :
    streamSampleY yAtom t ω = yAtom (ω (some (t, false))).1 := by unfold streamSampleY; rfl

/-- Held-out test feature extracted from coordinate `none`. -/
def streamTestX {m : ℕ} {E : Type*} (xAtom : Fin m → E) (ω : StreamSpace m) : E :=
  xAtom (ω none).1

/-- Pointwise evaluation of `streamTestX`. -/
@[simp]
theorem streamTestX_apply {m : ℕ} {E : Type*} (xAtom : Fin m → E) (ω : StreamSpace m) :
    streamTestX xAtom ω = xAtom (ω none).1 := by unfold streamTestX; rfl

/-- Held-out test label extracted from coordinate `none`. -/
def streamTestY {m : ℕ} {Label : Type*} (yAtom : Fin m → Label) (ω : StreamSpace m) : Label :=
  yAtom (ω none).1

/-- Pointwise evaluation of `streamTestY`. -/
@[simp]
theorem streamTestY_apply {m : ℕ} {Label : Type*} (yAtom : Fin m → Label) (ω : StreamSpace m) :
    streamTestY yAtom ω = yAtom (ω none).1 := by unfold streamTestY; rfl

/-- Generic state recursion driven by `streamSampleX`, `streamSampleY`, and coin-threshold query
indicators. -/
noncomputable def streamIter {m : ℕ} {H E Label : Type*}
    (step : H → E → Label → ℝ → H) (probFn : H → E → ℝ) (θ₁ : H)
    (xAtom : Fin m → E) (yAtom : Fin m → Label) : ℕ → StreamSpace m → H
  | 0, _ => θ₁
  | t + 1, ω =>
      let θt := streamIter step probFn θ₁ xAtom yAtom t ω
      let xt := streamSampleX xAtom t ω
      let yt := streamSampleY yAtom t ω
      let zt := if (ω (some (t, true))).2 ≤ probFn θt xt then (1 : ℝ) else 0
      step θt xt yt zt

/-- Definitional base case of `streamIter`. -/
@[simp]
theorem streamIter_zero {m : ℕ} {H E Label : Type*}
    (step : H → E → Label → ℝ → H) (probFn : H → E → ℝ) (θ₁ : H)
    (xAtom : Fin m → E) (yAtom : Fin m → Label) (ω : StreamSpace m) :
    streamIter step probFn θ₁ xAtom yAtom 0 ω = θ₁ := by unfold streamIter; rfl

/-- Bernoulli query indicator `z_t` realized by thresholding the uniform coin coordinate
`(ω (some (t, true))).2` against `probFn (streamIter ... t ω) (streamSampleX xAtom t ω)`. -/
noncomputable def streamZ {m : ℕ} {H E Label : Type*}
    (step : H → E → Label → ℝ → H) (probFn : H → E → ℝ) (θ₁ : H)
    (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) (ω : StreamSpace m) : ℝ :=
  if (ω (some (t, true))).2 ≤
      probFn (streamIter step probFn θ₁ xAtom yAtom t ω) (streamSampleX xAtom t ω) then
    1
  else 0

/-- Definitional formula for `streamZ`. -/
theorem streamZ_def {m : ℕ} {H E Label : Type*}
    (step : H → E → Label → ℝ → H) (probFn : H → E → ℝ) (θ₁ : H)
    (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) (ω : StreamSpace m) :
    streamZ step probFn θ₁ xAtom yAtom t ω =
      if (ω (some (t, true))).2 ≤
          probFn (streamIter step probFn θ₁ xAtom yAtom t ω) (streamSampleX xAtom t ω) then
        1
      else 0 := by unfold streamZ; rfl

/-- Recursive step of `streamIter` expressed using `streamZ`. -/
@[simp]
theorem streamIter_succ {m : ℕ} {H E Label : Type*}
    (step : H → E → Label → ℝ → H) (probFn : H → E → ℝ) (θ₁ : H)
    (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) (ω : StreamSpace m) :
    streamIter step probFn θ₁ xAtom yAtom (t + 1) ω =
      step (streamIter step probFn θ₁ xAtom yAtom t ω)
        (streamSampleX xAtom t ω) (streamSampleY yAtom t ω)
        (streamZ step probFn θ₁ xAtom yAtom t ω) := by
  conv_lhs => unfold streamIter
  rfl

/-- `streamZ` takes values strictly in `{0, 1}`. -/
theorem streamZ_bin {m : ℕ} {H E Label : Type*}
    (step : H → E → Label → ℝ → H) (probFn : H → E → ℝ) (θ₁ : H)
    (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) (ω : StreamSpace m) :
    streamZ step probFn θ₁ xAtom yAtom t ω = 0 ∨
      streamZ step probFn θ₁ xAtom yAtom t ω = 1 := by
  unfold streamZ
  split_ifs <;> simp

/-- Every `streamIter` iterate factors measurably through `streamPastFinset t`. -/
theorem streamIter_factors_past {m : ℕ} {H E Label : Type*}
    [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Label]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ)
    (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) :
    ∃ g : (streamPastFinset t → Fin m × ℝ) → H,
      Measurable g ∧ streamIter step probFn θ₁ xAtom yAtom t = fun ω => g (fun i => ω i.1) := by
  induction t with
  | zero =>
      refine ⟨fun _ => θ₁, measurable_const, ?_⟩
      ext ω
      simp
  | succ t ih =>
      rcases ih with ⟨g, hg_meas, hg_eq⟩
      let r : (streamPastFinset (t + 1) → Fin m × ℝ) → (streamPastFinset t → Fin m × ℝ) :=
        fun v i => v ⟨i.1, streamPastFinset_subset_succ t i.2⟩
      have hr : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply _
      have hx_atom : Measurable xAtom := measurable_of_countable xAtom
      have hy_atom : Measurable yAtom := measurable_of_countable yAtom
      let p_f : (streamPastFinset (t + 1) → Fin m × ℝ) → Fin m × ℝ :=
        fun v => v ⟨some (t, false), some_false_mem_streamPastFinset_succ t⟩
      let p_t : (streamPastFinset (t + 1) → Fin m × ℝ) → Fin m × ℝ :=
        fun v => v ⟨some (t, true), some_true_mem_streamPastFinset_succ t⟩
      have hp_f : Measurable p_f := measurable_pi_apply _
      have hp_t : Measurable p_t := measurable_pi_apply _
      let g' : (streamPastFinset (t + 1) → Fin m × ℝ) → H := fun v =>
        let θt := g (r v)
        let xt := xAtom (p_f v).1
        let yt := yAtom (p_f v).1
        let zt := if (p_t v).2 ≤ probFn θt xt then (1 : ℝ) else 0
        step θt xt yt zt
      refine ⟨g', ?_, ?_⟩
      · have hθ_v : Measurable (fun v => g (r v)) := hg_meas.comp hr
        have hx_v : Measurable (fun v => xAtom (p_f v).1) := hx_atom.comp (measurable_fst.comp hp_f)
        have hy_v : Measurable (fun v => yAtom (p_f v).1) := hy_atom.comp (measurable_fst.comp hp_f)
        have hpr_v : Measurable (fun v => probFn (g (r v)) (xAtom (p_f v).1)) :=
          hprob.comp (hθ_v.prodMk hx_v)
        have hu_v : Measurable (fun v => (p_t v).2) := measurable_snd.comp hp_t
        have hcond : MeasurableSet
            {v : streamPastFinset (t + 1) → Fin m × ℝ |
              (p_t v).2 ≤ probFn (g (r v)) (xAtom (p_f v).1)} :=
          measurableSet_le hu_v hpr_v
        have hz_v : Measurable (fun v =>
            if (p_t v).2 ≤ probFn (g (r v)) (xAtom (p_f v).1) then (1 : ℝ) else 0) :=
          Measurable.ite hcond measurable_const measurable_const
        exact hstep.comp (hθ_v.prodMk (hx_v.prodMk (hy_v.prodMk hz_v)))
      · ext ω
        rw [streamIter_succ]
        have hθ_eq : streamIter step probFn θ₁ xAtom yAtom t ω =
            g (r fun i => ω i.1) := by
          rw [hg_eq]
        dsimp only [g']
        rw [← hθ_eq]
        rfl

/-- Measurability of `streamSampleX`. -/
theorem measurable_streamSampleX {m : ℕ} {E : Type*} [MeasurableSpace E]
    (xAtom : Fin m → E) (t : ℕ) : Measurable (streamSampleX xAtom t) :=
  (measurable_of_countable xAtom).comp (measurable_fst.comp (measurable_pi_apply _))

/-- Measurability of `streamSampleY`. -/
theorem measurable_streamSampleY {m : ℕ} {Label : Type*} [MeasurableSpace Label]
    (yAtom : Fin m → Label) (t : ℕ) : Measurable (streamSampleY yAtom t) :=
  (measurable_of_countable yAtom).comp (measurable_fst.comp (measurable_pi_apply _))

/-- Measurability of `streamTestX`. -/
theorem measurable_streamTestX {m : ℕ} {E : Type*} [MeasurableSpace E]
    (xAtom : Fin m → E) : Measurable (streamTestX xAtom) :=
  (measurable_of_countable xAtom).comp (measurable_fst.comp (measurable_pi_apply _))

/-- Measurability of `streamTestY`. -/
theorem measurable_streamTestY {m : ℕ} {Label : Type*} [MeasurableSpace Label]
    (yAtom : Fin m → Label) : Measurable (streamTestY yAtom) :=
  (measurable_of_countable yAtom).comp (measurable_fst.comp (measurable_pi_apply _))

/-- Measurability of `streamIter`. -/
theorem measurable_streamIter {m : ℕ} {H E Label : Type*}
    [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Label]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ)
    (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) :
    Measurable (streamIter step probFn θ₁ xAtom yAtom t) := by
  obtain ⟨g, hg_meas, hg_eq⟩ :=
    streamIter_factors_past step hstep probFn hprob θ₁ xAtom yAtom t
  rw [hg_eq]
  exact hg_meas.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)

/-- Measurability of `streamZ`. -/
theorem measurable_streamZ {m : ℕ} {H E Label : Type*}
    [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Label]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ)
    (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) :
    Measurable (streamZ step probFn θ₁ xAtom yAtom t) := by
  have hθ := measurable_streamIter step hstep probFn hprob θ₁ xAtom yAtom t
  have hx := measurable_streamSampleX xAtom t
  have hpr := hprob.comp (hθ.prodMk hx)
  have hu : Measurable (fun ω : StreamSpace m => (ω (some (t, true))).2) :=
    measurable_snd.comp (measurable_pi_apply _)
  have hset : MeasurableSet
      {ω : StreamSpace m |
        (ω (some (t, true))).2 ≤
          probFn (streamIter step probFn θ₁ xAtom yAtom t ω) (streamSampleX xAtom t ω)} :=
    measurableSet_le hu hpr
  exact Measurable.ite hset measurable_const measurable_const

private lemma indepFun_stream_past_coord {m : ℕ} (pAtom : PMF (Fin m))
    (S : Finset StreamIdx) (j : StreamIdx) (hj : j ∉ S) :
    (fun (ω : StreamSpace m) (i : S) => ω i.1) ⟂ᵢ[streamMeasure pAtom] (fun ω => ω j) := by
  have hi : iIndepFun (fun (idx : StreamIdx) (ω : StreamSpace m) => ω idx)
      (streamMeasure pAtom) := by
    unfold streamMeasure
    exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hfin := hi.indepFun_finset S {j} (Finset.disjoint_singleton_right.mpr hj)
    (fun _ => measurable_pi_apply _)
  let proj : (({j} : Finset StreamIdx) → Fin m × ℝ) → Fin m × ℝ :=
    fun v => v ⟨j, Finset.mem_singleton_self j⟩
  have hproj : Measurable proj := measurable_pi_apply _
  exact hfin.comp measurable_id hproj

/-- `streamIter ... t` is independent of the round-`t` sample `(streamSampleX, streamSampleY)`. -/
theorem indepFun_streamIter_step {m : ℕ} (pAtom : PMF (Fin m))
    {H E Label : Type*} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Label]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ)
    (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) :
    streamIter step probFn θ₁ xAtom yAtom t ⟂ᵢ[streamMeasure pAtom]
      (fun ω => (streamSampleX xAtom t ω, streamSampleY yAtom t ω)) := by
  obtain ⟨g, hg_meas, hg_eq⟩ :=
    streamIter_factors_past step hstep probFn hprob θ₁ xAtom yAtom t
  have hind := indepFun_stream_past_coord pAtom (streamPastFinset t) (some (t, false))
    (some_false_notMem_streamPastFinset t)
  let pairAtom : Fin m × ℝ → E × Label := fun p => (xAtom p.1, yAtom p.1)
  have hpair : Measurable pairAtom :=
    ((measurable_of_countable xAtom).comp measurable_fst).prodMk
      ((measurable_of_countable yAtom).comp measurable_fst)
  rw [hg_eq]
  exact hind.comp hg_meas hpair

/-- `streamIter ... t` is independent of the test sample `(streamTestX, streamTestY)`. -/
theorem indepFun_streamIter_test {m : ℕ} (pAtom : PMF (Fin m))
    {H E Label : Type*} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Label]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ)
    (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) :
    streamIter step probFn θ₁ xAtom yAtom t ⟂ᵢ[streamMeasure pAtom]
      (fun ω => (streamTestX xAtom ω, streamTestY yAtom ω)) := by
  obtain ⟨g, hg_meas, hg_eq⟩ :=
    streamIter_factors_past step hstep probFn hprob θ₁ xAtom yAtom t
  have hind := indepFun_stream_past_coord pAtom (streamPastFinset t) none
    (none_notMem_streamPastFinset t)
  let pairAtom : Fin m × ℝ → E × Label := fun p => (xAtom p.1, yAtom p.1)
  have hpair : Measurable pairAtom :=
    ((measurable_of_countable xAtom).comp measurable_fst).prodMk
      ((measurable_of_countable yAtom).comp measurable_fst)
  rw [hg_eq]
  exact hind.comp hg_meas hpair

private lemma streamPastFinset_mono {t n : ℕ} (h : t ≤ n) :
    streamPastFinset t ⊆ streamPastFinset n := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (streamPastFinset_subset_succ _)

/-- The `n`-step Cesàro average `averagedIterate (streamIter ...) n` depends only on coordinates in
`streamPastFinset n` and is therefore independent of `(streamTestX, streamTestY)` under
`streamMeasure`. -/
theorem indepFun_averagedIterate_streamIter_test {m : ℕ} (pAtom : PMF (Fin m))
    {H E Label : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace E] [MeasurableSpace Label]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ) (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (n : ℕ) :
    averagedIterate (streamIter step probFn θ₁ xAtom yAtom) n ⟂ᵢ[streamMeasure pAtom]
      (fun ω => (streamTestX xAtom ω, streamTestY yAtom ω)) := by
  have hfac : ∀ t : ℕ, ∃ g : (streamPastFinset t → Fin m × ℝ) → H,
      Measurable g ∧ streamIter step probFn θ₁ xAtom yAtom t = fun ω => g (fun i => ω i.1) :=
    fun t => streamIter_factors_past step hstep probFn hprob θ₁ xAtom yAtom t
  choose g hg_meas hg_eq using hfac
  let restr : ∀ t : ℕ, t ≤ n → (streamPastFinset n → Fin m × ℝ) →
      (streamPastFinset t → Fin m × ℝ) :=
    fun t ht v i => v ⟨i.1, streamPastFinset_mono ht i.2⟩
  have hrestr : ∀ t (ht : t ≤ n), Measurable (restr t ht) := fun t ht =>
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  let term : ℕ → (streamPastFinset n → Fin m × ℝ) → H := fun t v =>
    if h : t ≤ n then g t (restr t h v) else 0
  have hterm_meas : ∀ t, Measurable (term t) := fun t => by
    by_cases h : t ≤ n
    · have hfn : term t = fun v => g t (restr t h v) := by
        ext v
        simp [term, h]
      rw [hfn]
      exact (hg_meas t).comp (hrestr t h)
    · have hfn : term t = fun _ => 0 := by
        ext v
        simp [term, h]
      rw [hfn]
      exact measurable_const
  let G : (streamPastFinset n → Fin m × ℝ) → H := fun v =>
    (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, term t v
  have hG_meas : Measurable G :=
    (Finset.measurable_sum (Finset.range n) fun t _ => hterm_meas t).const_smul (1 / (n : ℝ))
  have hG_eq : averagedIterate (streamIter step probFn θ₁ xAtom yAtom) n =
      fun ω => G (fun i => ω i.1) := by
    ext ω
    rw [averagedIterate_apply]
    dsimp only [G]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htle : t ≤ n := (Finset.mem_range.mp ht).le
    rw [hg_eq t]
    simp [term, htle, restr]
  have hpast_none := indepFun_stream_past_coord pAtom (streamPastFinset n) none
    (none_notMem_streamPastFinset n)
  let pairAtom : Fin m × ℝ → E × Label := fun p => (xAtom p.1, yAtom p.1)
  have hpair : Measurable pairAtom :=
    ((measurable_of_countable xAtom).comp measurable_fst).prodMk
      ((measurable_of_countable yAtom).comp measurable_fst)
  rw [hG_eq]
  exact hpast_none.comp hG_meas hpair

/-- Round-`t` training sample and test sample are identically distributed under `streamMeasure`. -/
theorem identDistrib_streamSample {m : ℕ} (pAtom : PMF (Fin m))
    {E Label : Type*} [MeasurableSpace E] [MeasurableSpace Label]
    (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ) :
    IdentDistrib (fun ω => (streamSampleX xAtom t ω, streamSampleY yAtom t ω))
      (fun ω => (streamTestX xAtom ω, streamTestY yAtom ω))
      (streamMeasure pAtom) (streamMeasure pAtom) := by
  have hm_pair : Measurable (fun p : Fin m × ℝ => (xAtom p.1, yAtom p.1)) :=
    ((measurable_of_countable xAtom).comp measurable_fst).prodMk
      ((measurable_of_countable yAtom).comp measurable_fst)
  have hm_step : Measurable (fun ω : StreamSpace m =>
      (streamSampleX xAtom t ω, streamSampleY yAtom t ω)) :=
    (measurable_streamSampleX xAtom t).prodMk (measurable_streamSampleY yAtom t)
  have hm_test : Measurable (fun ω : StreamSpace m =>
      (streamTestX xAtom ω, streamTestY yAtom ω)) :=
    (measurable_streamTestX xAtom).prodMk (measurable_streamTestY yAtom)
  refine ⟨hm_step.aemeasurable, hm_test.aemeasurable, ?_⟩
  have heq1 : (fun ω : StreamSpace m => (streamSampleX xAtom t ω, streamSampleY yAtom t ω)) =
      (fun p : Fin m × ℝ => (xAtom p.1, yAtom p.1)) ∘ (fun ω => ω (some (t, false))) := rfl
  have heq2 : (fun ω : StreamSpace m => (streamTestX xAtom ω, streamTestY yAtom ω)) =
      (fun p : Fin m × ℝ => (xAtom p.1, yAtom p.1)) ∘ (fun ω => ω none) := rfl
  rw [heq1, heq2, ← Measure.map_map hm_pair (measurable_pi_apply _),
    ← Measure.map_map hm_pair (measurable_pi_apply _)]
  unfold streamMeasure
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma streamMeasure_map_snd_eval {m : ℕ} (pAtom : PMF (Fin m)) (j : StreamIdx) :
    (streamMeasure pAtom).map (fun ω : StreamSpace m => (ω j).2) = coinMeasure := by
  have hcomp : (fun ω : StreamSpace m => (ω j).2) =
      Prod.snd ∘ (fun ω : StreamSpace m => ω j) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply j)]
  have hcoord : (streamMeasure pAtom).map (fun ω => ω j) = coinCoordMeasure pAtom := by
    unfold streamMeasure
    exact Measure.infinitePi_map_eval _ j
  rw [hcoord, coinCoordMeasure, Measure.map_snd_prod, measure_univ, one_smul]

private lemma streamMeasure_map_fst_eval {m : ℕ} (pAtom : PMF (Fin m)) (j : StreamIdx) :
    (streamMeasure pAtom).map (fun ω : StreamSpace m => (ω j).1) = pAtom.toMeasure := by
  have hcomp : (fun ω : StreamSpace m => (ω j).1) =
      Prod.fst ∘ (fun ω : StreamSpace m => ω j) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply j)]
  have hcoord : (streamMeasure pAtom).map (fun ω => ω j) = coinCoordMeasure pAtom := by
    unfold streamMeasure
    exact Measure.infinitePi_map_eval _ j
  rw [hcoord, coinCoordMeasure, Measure.map_fst_prod, measure_univ, one_smul]

/-- Conditional expectation identity for thresholding a coin coordinate `j ∉ S` against an
`S`-measurable probability `prob (obs ...)`. -/
theorem condExp_coin_indicator_eq {m : ℕ} (pAtom : PMF (Fin m))
    (S : Finset StreamIdx) (j : StreamIdx) (hj : j ∉ S)
    {α : Type*} [MeasurableSpace α]
    (obs : (S → Fin m × ℝ) → α) (hobs : Measurable obs)
    (prob : α → ℝ) (hprob_meas : Measurable prob)
    (hprob_01 : ∀ a, 0 ≤ prob a ∧ prob a ≤ 1) :
    (streamMeasure pAtom)[fun ω : StreamSpace m =>
        if (ω j).2 ≤ prob (obs fun i => ω i.1) then (1 : ℝ) else 0 |
      MeasurableSpace.comap (fun ω : StreamSpace m => obs fun i => ω i.1) inferInstance] =ᵐ[
        streamMeasure pAtom]
      fun ω => prob (obs fun i => ω i.1) := by
  let P := streamMeasure pAtom
  let φ : StreamSpace m → (S → Fin m × ℝ) := fun ω i => ω i.1
  let ψ : StreamSpace m → ℝ := fun ω => (ω j).2
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have hψ : Measurable ψ := measurable_snd.comp (measurable_pi_apply j)
  have hm : MeasurableSpace.comap (fun ω => obs (φ ω)) inferInstance ≤ MeasurableSpace.pi :=
    (hobs.comp hφ).comap_le
  have hSigma : SigmaFinite (P.trim hm) :=
    (⟨by rw [MeasureTheory.trim_measurableSet_eq hm MeasurableSet.univ]
         exact measure_lt_top P _⟩ : IsFiniteMeasure (P.trim hm)).toSigmaFinite
  let Z : StreamSpace m → ℝ := fun ω => if ψ ω ≤ prob (obs (φ ω)) then 1 else 0
  let G : StreamSpace m → ℝ := fun ω => prob (obs (φ ω))
  have hZ_meas : Measurable Z :=
    Measurable.ite (measurableSet_le hψ (hprob_meas.comp (hobs.comp hφ)))
      measurable_const measurable_const
  have hG_meas : Measurable G := hprob_meas.comp (hobs.comp hφ)
  have hZ_int : Integrable Z P := by
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable 1 (ae_of_all P fun ω => ?_)
    dsimp [Z]
    split_ifs <;> norm_num
  have hG_int : Integrable G P := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all P fun ω => ?_)
    have h01 := hprob_01 (obs (φ ω))
    rw [Real.norm_of_nonneg h01.1]
    exact h01.2
  have hG_sm :
      AEStronglyMeasurable[MeasurableSpace.comap (fun ω => obs (φ ω)) inferInstance] G P :=
    (hprob_meas.comp
      (comap_measurable (fun ω => obs (φ ω)))).stronglyMeasurable.aestronglyMeasurable
  have h_eq : ∀ s : Set (StreamSpace m),
      MeasurableSet[MeasurableSpace.comap (fun ω => obs (φ ω)) inferInstance] s → P s < ⊤ →
      ∫ ω in s, G ω ∂P = ∫ ω in s, Z ω ∂P := by
    intro s hs _
    obtain ⟨A, hA, hs_eq⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let B : Set (S → Fin m × ℝ) := obs ⁻¹' A
    have hB : MeasurableSet B := hobs hA
    have hsB : s = φ ⁻¹' B := hs_eq.symm
    have hInd_s : MeasurableSet s := hm s hs
    have hSetInd : ∀ (val : StreamSpace m → ℝ) (ω : StreamSpace m),
        s.indicator val ω = B.indicator (fun _ => (1 : ℝ)) (φ ω) * val ω := by
      intro val ω
      by_cases hω : ω ∈ s
      · have hφω : φ ω ∈ B := by simpa [hsB] using hω
        simp [Set.indicator_of_mem hω, Set.indicator_of_mem hφω]
      · have hφω : φ ω ∉ B := by simpa [hsB] using hω
        simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hφω]
    have hG_lhs : ∫ ω in s, G ω ∂P =
        ∫ ω, B.indicator (fun _ => (1 : ℝ)) (φ ω) * prob (obs (φ ω)) ∂P := by
      rw [← integral_indicator hInd_s]
      exact integral_congr_ae (ae_of_all P fun ω => hSetInd G ω)
    have hZ_rhs : ∫ ω in s, Z ω ∂P =
        ∫ ω, B.indicator (fun _ => (1 : ℝ)) (φ ω) *
          (if ψ ω ≤ prob (obs (φ ω)) then (1 : ℝ) else 0) ∂P := by
      rw [← integral_indicator hInd_s]
      exact integral_congr_ae (ae_of_all P fun ω => hSetInd Z ω)
    have hind : φ ⟂ᵢ[P] ψ :=
      (indepFun_stream_past_coord pAtom S j hj).comp measurable_id measurable_snd
    have hmap_ψ : P.map ψ = coinMeasure := streamMeasure_map_snd_eval pAtom j
    let f₀ : (S → Fin m × ℝ) × ℝ → ℝ := fun p =>
      B.indicator (fun _ => (1 : ℝ)) p.1 * (if p.2 ≤ prob (obs p.1) then (1 : ℝ) else 0)
    have hf₀_meas : Measurable f₀ :=
      ((measurable_const.indicator hB).comp measurable_fst).mul
        (Measurable.ite
          (measurableSet_le measurable_snd (hprob_meas.comp (hobs.comp measurable_fst)))
          measurable_const measurable_const)
    have hf₀_int : Integrable f₀ ((P.map φ).prod (P.map ψ)) := by
      refine Integrable.of_bound hf₀_meas.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |B.indicator (fun _ => (1 : ℝ)) p.1| ≤ 1 := by
        by_cases hp : p.1 ∈ B <;> simp [Set.indicator, hp]
      have h2 : |(if p.2 ≤ prob (obs p.1) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hFub : ∫ ω, f₀ (φ ω, ψ ω) ∂P =
        ∫ v, B.indicator (fun _ => (1 : ℝ)) v * prob (obs v) ∂(P.map φ) := by
      rw [← integral_map (hφ.prodMk hψ).aemeasurable hf₀_meas.aestronglyMeasurable,
        hind.map_prod_eq_prod_map_map hφ.aemeasurable hψ.aemeasurable,
        integral_prod f₀ hf₀_int]
      congr 1
      ext v
      dsimp [f₀]
      rw [integral_const_mul, hmap_ψ]
      have h01 := hprob_01 (obs v)
      rw [integral_coin_indicator_le h01.1 h01.2]
    let g₀ : (S → Fin m × ℝ) → ℝ := fun v => B.indicator (fun _ => (1 : ℝ)) v * prob (obs v)
    have hg₀_meas : Measurable g₀ :=
      (measurable_const.indicator hB).mul (hprob_meas.comp hobs)
    have hPull : ∫ v, g₀ v ∂(P.map φ) = ∫ ω, g₀ (φ ω) ∂P :=
      integral_map hφ.aemeasurable hg₀_meas.aestronglyMeasurable
    rw [hG_lhs, hZ_rhs]
    exact (hFub.trans hPull).symm
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
    (fun s _ _ => hG_int.integrableOn) h_eq hG_sm).symm

/-- Exact discrete `Measure.real` evaluation on the `none` test atom under `streamMeasure`. -/
theorem streamMeasure_real_test {m : ℕ} (pAtom : PMF (Fin m)) (Q : Fin m → Prop) :
    (streamMeasure pAtom).real {ω | Q (ω none).1} =
      ∑ i : Fin m, Set.indicator {j | Q j} (fun j => (pAtom j).toReal) i := by
  have hS : MeasurableSet {i : Fin m | Q i} := (Set.toFinite {i : Fin m | Q i}).measurableSet
  have hpre : {ω : StreamSpace m | Q (ω none).1} =
      (fun ω => (ω none).1) ⁻¹' {i : Fin m | Q i} := rfl
  have hm : Measurable (fun ω : StreamSpace m => (ω none).1) :=
    measurable_fst.comp (measurable_pi_apply none)
  have hmap : (streamMeasure pAtom).map (fun ω => (ω none).1) = pAtom.toMeasure :=
    streamMeasure_map_fst_eval pAtom none
  rw [Measure.real_def, hpre, ← Measure.map_apply hm hS, hmap, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun i _ => by
      by_cases hi : i ∈ {j : Fin m | Q j}
      · simp [Set.indicator_of_mem hi, PMF.apply_ne_top]
      · simp [Set.indicator_of_notMem hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ {j : Fin m | Q j}
  · simp [Set.indicator_of_mem hi]
  · simp [Set.indicator_of_notMem hi]

/-- Exact discrete expectation formula on the `none` test atom under `streamMeasure`. -/
theorem streamMeasure_integral_test {m : ℕ} (pAtom : PMF (Fin m)) (f : Fin m → ℝ) :
    ∫ ω, f (ω none).1 ∂(streamMeasure pAtom) = ∑ i : Fin m, (pAtom i).toReal * f i := by
  let proj : StreamSpace m → Fin m := fun ω => (ω none).1
  have hm : Measurable proj := measurable_fst.comp (measurable_pi_apply none)
  have hf_meas : Measurable f := measurable_of_countable f
  have hmap : (streamMeasure pAtom).map proj = pAtom.toMeasure :=
    streamMeasure_map_fst_eval pAtom none
  rw [← integral_map hm.aemeasurable hf_meas.aestronglyMeasurable, hmap,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    smul_eq_mul]

/-- Exact coin-threshold expectation at a single stream coordinate `j` under `streamMeasure`. -/
theorem integral_streamMeasure_coin_indicator_le {m : ℕ} (pAtom : PMF (Fin m)) (j : StreamIdx)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω : StreamSpace m, (if (ω j).2 ≤ p then (1 : ℝ) else 0) ∂(streamMeasure pAtom) = p := by
  let ψ : StreamSpace m → ℝ := fun ω => (ω j).2
  have hψ : Measurable ψ := measurable_snd.comp (measurable_pi_apply j)
  let f : ℝ → ℝ := fun u => if u ≤ p then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const
  rw [← integral_map hψ.aemeasurable hf.aestronglyMeasurable, streamMeasure_map_snd_eval pAtom j]
  exact integral_coin_indicator_le hp0 hp1

/-- Joint atom-and-coin expectation at two distinct coordinates `j1 ≠ j2` under `streamMeasure`. -/
theorem integral_streamMeasure_atom_coin {m : ℕ} (pAtom : PMF (Fin m)) (j1 j2 : StreamIdx)
    (hne : j1 ≠ j2) (f : Fin m → ℝ) (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∫ ω : StreamSpace m,
        (if (ω j2).2 ≤ p (ω j1).1 then f (ω j1).1 else 0) ∂(streamMeasure pAtom) =
      ∑ i : Fin m, (pAtom i).toReal * (p i * f i) := by
  let P := streamMeasure pAtom
  let X₁ : StreamSpace m → Fin m := fun ω => (ω j1).1
  let X₂ : StreamSpace m → ℝ := fun ω => (ω j2).2
  have hX₁ : Measurable X₁ := measurable_fst.comp (measurable_pi_apply j1)
  have hX₂ : Measurable X₂ := measurable_snd.comp (measurable_pi_apply j2)
  have hi : iIndepFun (fun (idx : StreamIdx) (ω : StreamSpace m) => ω idx) P := by
    unfold P streamMeasure
    exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hind : X₁ ⟂ᵢ[P] X₂ :=
    (hi.indepFun hne).comp measurable_fst measurable_snd
  let g : Fin m × ℝ → ℝ := fun q => if q.2 ≤ p q.1 then f q.1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite
      (measurableSet_le measurable_snd ((measurable_of_countable p).comp measurable_fst))
      ((measurable_of_countable f).comp measurable_fst) measurable_const
  have hg_int : Integrable g ((P.map X₁).prod (P.map X₂)) := by
    let M : ℝ := ∑ i : Fin m, |f i|
    refine Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ fun q => ?_)
    dsimp [g]
    split_ifs
    · exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ q.1)
    · simpa [M] using Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  rw [show (fun ω : StreamSpace m => if (ω j2).2 ≤ p (ω j1).1 then f (ω j1).1 else 0) =
      fun ω => g (X₁ ω, X₂ ω) by rfl,
    ← integral_map (hX₁.prodMk hX₂).aemeasurable hg_meas.aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable,
    integral_prod g hg_int, streamMeasure_map_fst_eval pAtom j1,
    streamMeasure_map_snd_eval pAtom j2]
  have hinner : (fun i : Fin m => ∫ u, g (i, u) ∂coinMeasure) = fun i => p i * f i := by
    ext i
    have hite : (fun u : ℝ => g (i, u)) = fun u => (if u ≤ p i then (1 : ℝ) else 0) * f i := by
      ext u
      dsimp [g]
      split_ifs <;> simp
    rw [hite, integral_mul_const, integral_coin_indicator_le (hp i).1 (hp i).2]
  rw [hinner, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
    smul_eq_mul]

private lemma condExp_streamZ_gen {m : ℕ} (pAtom : PMF (Fin m))
    {H E Label α : Type*} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Label]
    [MeasurableSpace α]
    (step : H → E → Label → ℝ → H)
    (hstep : Measurable (fun q : H × E × Label × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    (probFn : H → E → ℝ) (hprob : Measurable (fun q : H × E => probFn q.1 q.2))
    (hprob_01 : ∀ θ x, 0 ≤ probFn θ x ∧ probFn θ x ≤ 1)
    (θ₁ : H) (xAtom : Fin m → E) (yAtom : Fin m → Label) (t : ℕ)
    (pack : H → E → Label → α)
    (hpack : Measurable (fun q : H × E × Label => pack q.1 q.2.1 q.2.2))
    (extractθ : α → H) (hextractθ : Measurable extractθ)
    (hθ_ext : ∀ θ x y, extractθ (pack θ x y) = θ)
    (extractX : α → E) (hextractX : Measurable extractX)
    (hx_ext : ∀ θ x y, extractX (pack θ x y) = x) :
    (streamMeasure pAtom)[streamZ step probFn θ₁ xAtom yAtom t |
      MeasurableSpace.comap
        (fun ω => pack (streamIter step probFn θ₁ xAtom yAtom t ω)
          (streamSampleX xAtom t ω) (streamSampleY yAtom t ω))
        inferInstance] =ᵐ[streamMeasure pAtom]
      fun ω => probFn (streamIter step probFn θ₁ xAtom yAtom t ω) (streamSampleX xAtom t ω) := by
  obtain ⟨g, hg_meas, hg_eq⟩ :=
    streamIter_factors_past step hstep probFn hprob θ₁ xAtom yAtom t
  let rPast : (streamDataFinset t → Fin m × ℝ) → (streamPastFinset t → Fin m × ℝ) :=
    fun v i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩
  have hrPast : Measurable rPast := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  let qCur : (streamDataFinset t → Fin m × ℝ) → Fin m × ℝ :=
    fun v => v ⟨some (t, false), Finset.mem_insert_self _ _⟩
  have hqCur : Measurable qCur := measurable_pi_apply _
  let obs : (streamDataFinset t → Fin m × ℝ) → α :=
    fun v => pack (g (rPast v)) (xAtom (qCur v).1) (yAtom (qCur v).1)
  have hobs : Measurable obs :=
    hpack.comp ((hg_meas.comp hrPast).prodMk
      (((measurable_of_countable xAtom).comp (measurable_fst.comp hqCur)).prodMk
        ((measurable_of_countable yAtom).comp (measurable_fst.comp hqCur))))
  have hobs_eq : (fun ω : StreamSpace m =>
      pack (streamIter step probFn θ₁ xAtom yAtom t ω)
        (streamSampleX xAtom t ω) (streamSampleY yAtom t ω)) =
      fun ω => obs (fun i => ω i.1) := by
    ext ω
    have hθ_w : streamIter step probFn θ₁ xAtom yAtom t ω =
        g (rPast fun i => ω i.1) := by
      rw [hg_eq]
    dsimp only [obs]
    rw [hθ_w]
    rfl
  let probObs : α → ℝ := fun a => probFn (extractθ a) (extractX a)
  have hprobObs_meas : Measurable probObs := hprob.comp (hextractθ.prodMk hextractX)
  have hprobObs_01 : ∀ a, 0 ≤ probObs a ∧ probObs a ≤ 1 := fun a =>
    hprob_01 (extractθ a) (extractX a)
  have hres := condExp_coin_indicator_eq pAtom (streamDataFinset t) (some (t, true))
    (some_true_notMem_streamDataFinset t) obs hobs probObs hprobObs_meas hprobObs_01
  have hleft_eq : (fun ω : StreamSpace m =>
      if (ω (some (t, true))).2 ≤ probObs (obs fun i => ω i.1) then (1 : ℝ) else 0) =
      streamZ step probFn θ₁ xAtom yAtom t := by
    ext ω
    have hval : probObs (obs fun i => ω i.1) =
        probFn (streamIter step probFn θ₁ xAtom yAtom t ω) (streamSampleX xAtom t ω) := by
      dsimp only [probObs]
      rw [← congr_fun hobs_eq ω, hθ_ext, hx_ext]
    simp only [hval, streamZ_def]
  rw [← hobs_eq, hleft_eq] at hres
  refine hres.trans (ae_of_all _ fun ω => ?_)
  dsimp only [probObs]
  rw [← congr_fun hobs_eq ω, hθ_ext, hx_ext]

/-- Binary conditional expectation `P[z t | comap (θ t, x t, y t)] =ᵐ p(θ t, x t)` under
`streamMeasure`. -/
theorem condExp_streamZ_binary {m : ℕ} (pAtom : PMF (Fin m)) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (step : E → E → ℝ → ℝ → E)
    (hstep : Measurable (fun q : E × E × ℝ × ℝ => step q.1 q.2.1 q.2.2.1 q.2.2.2))
    {μ : ℝ} (hμ : 0 ≤ μ) (θ₁ : E) (xAtom : Fin m → E) (yAtom : Fin m → ℝ) (t : ℕ) :
    (streamMeasure pAtom)[streamZ step (binarySamplingProb μ) θ₁ xAtom yAtom t |
      MeasurableSpace.comap
        (fun ω => (streamIter step (binarySamplingProb μ) θ₁ xAtom yAtom t ω,
          streamSampleX xAtom t ω, streamSampleY yAtom t ω))
        inferInstance] =ᵐ[streamMeasure pAtom]
      fun ω => binarySamplingProb μ
        (streamIter step (binarySamplingProb μ) θ₁ xAtom yAtom t ω)
        (streamSampleX xAtom t ω) :=
  condExp_streamZ_gen pAtom step hstep (binarySamplingProb μ)
    (measurable_binarySamplingProb hμ)
    (fun θ x => ⟨(binarySamplingProb_pos hμ θ x).le, binarySamplingProb_le_one hμ θ x⟩)
    θ₁ xAtom yAtom t (fun θ x y => (θ, x, y)) measurable_id
    Prod.fst measurable_fst (fun _ _ _ => rfl)
    (fun q => q.2.1) (measurable_fst.comp measurable_snd) (fun _ _ _ => rfl)

/-- Multi-class conditional expectation `P[z t | comap (x t, y t, θ t)] =ᵐ p(θ t, x t)` under
`streamMeasure`. -/
theorem condExp_streamZ_multiClass {m k : ℕ} (hk : 2 ≤ k) [NeZero k] (pAtom : PMF (Fin m))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (step : MultiClassWeight k E → E → Fin k → ℝ → MultiClassWeight k E)
    (hstep : Measurable (fun q : MultiClassWeight k E × E × Fin k × ℝ =>
      step q.1 q.2.1 q.2.2.1 q.2.2.2))
    {μ : ℝ} (hμ : 0 ≤ μ) (θ₁ : MultiClassWeight k E)
    (xAtom : Fin m → E) (yAtom : Fin m → Fin k) (t : ℕ) :
    (streamMeasure pAtom)[streamZ step (multiClassSamplingProb hk μ) θ₁ xAtom yAtom t |
      MeasurableSpace.comap
        (fun ω => (streamSampleX xAtom t ω, streamSampleY yAtom t ω,
          streamIter step (multiClassSamplingProb hk μ) θ₁ xAtom yAtom t ω))
        inferInstance] =ᵐ[streamMeasure pAtom]
      fun ω => multiClassSamplingProb hk μ
        (streamIter step (multiClassSamplingProb hk μ) θ₁ xAtom yAtom t ω)
        (streamSampleX xAtom t ω) :=
  condExp_streamZ_gen pAtom step hstep (multiClassSamplingProb hk μ)
    (measurable_multiClassSamplingProb_prod hk hμ)
    (fun θ x => ⟨(multiClassSamplingProb_pos hk hμ θ x).le,
      multiClassSamplingProb_le_one hk hμ θ x⟩)
    θ₁ xAtom yAtom t (fun θ x y => (x, y, θ))
    (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
    (fun q => q.2.2) (measurable_snd.comp measurable_snd) (fun _ _ _ => rfl)
    Prod.fst measurable_fst (fun _ _ _ => rfl)

end StreamEngine

end Papers.arxiv_2110_15784
