module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Milne, Étienne Bilocq, Adrian
   Nachman, "Trust the Critics: Generatorless and Multipurpose WGANs with Initial Convergence
   Guarantees", arXiv:2111.15099 (v1), https://arxiv.org/abs/2111.15099. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.KantorovichPotential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import PaperLib.MeasureTheory.OptimalTransport.TransportRays.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Foundations of Trust the Critics (TTC)

This module formalizes the foundational definitions and structural lemmas for the Trust the Critics
(TTC) algorithm of Milne, Bilocq, and Nachman (`arXiv:2111.15099v1`), proved in Lean with standard
axioms:

1. **TTC forward and inverse step maps**: `ttcStepMap` and `ttcInvMap`, extending gradient steps
   to the whole space by the identity on points where the potential is not differentiable,
   together with their algebraic simplification (`ttcStepMap_eq_sub`, `ttcInvMap_eq_add`),
   measurability, and pointwise left-inverse identity `ttcInvMap_ttcStepMap_eq_self`.
2. **Minimal transport length**: `minTransportLength`, formalizing the essential infimum
   `sSup {l | μ {x ∈ Ω | dist x (T x) < l} = 0}`, with boundedness, nonnegativity, almost
   everywhere lower bound, a.e. congruence, and the bound `minTransportLength_le_wassersteinEDist`
   by `(TauCeti.wassersteinEDist 1 μ ν).toReal`.
3. **Iterated generator maps and TTC sequences**: `ttcIterMap`, the sequence predicate
   `IsTTCSequence` with adaptive step size `θ * (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal`,
   pushforward representation `IsTTCSequence.map_ttcIterMap_eq`, preservation of probability and
   finite-first-moment properties, and coherent recursive construction `ttcMeasureSeq` /
   `ttcPotentialSeq` witnessing `exists_isTTCSequence`.
4. **Transport direction and uniqueness of potential gradients**: complementary-slackness
   characterization `ae_sub_eq_dist_of_isKantorovichOptimalTransportMap`, alignment of `-∇ u₀`
   with the transport ray direction (`ae_gradient_eq_transportDirection`,
   `ae_neg_gradient_eq_transportDirection`), and almost-everywhere uniqueness of critic gradients
   and step pushforwards whenever `0 < minTransportLength Ω μ T₀`
   (`ae_gradient_eq_of_minTransportLength_pos`, `map_ttcStepMap_eq_of_minTransportLength_pos`).
5. **Non-vacuity witnesses on `ℝ`**: concrete instantiations for `Measure.dirac 0` vs
   `Measure.dirac 1` and for Lebesgue-restricted intervals.

## Main declarations

- `Papers.arxiv_2111_15099.ttcStepMap`, `Papers.arxiv_2111_15099.ttcInvMap`,
  `Papers.arxiv_2111_15099.ttcStepMap_eq_sub`, `Papers.arxiv_2111_15099.ttcInvMap_eq_add`,
  `Papers.arxiv_2111_15099.measurable_ttcStepMap`,
  `Papers.arxiv_2111_15099.measurable_ttcInvMap`,
  `Papers.arxiv_2111_15099.ttcInvMap_ttcStepMap_eq_self`.
- `Papers.arxiv_2111_15099.minTransportLength`,
  `Papers.arxiv_2111_15099.bddAbove_minTransportLength_set`,
  `Papers.arxiv_2111_15099.ae_minTransportLength_le_dist_of_ae_mem`,
  `Papers.arxiv_2111_15099.minTransportLength_le_wassersteinEDist`.
- `Papers.arxiv_2111_15099.ttcIterMap`, `Papers.arxiv_2111_15099.IsTTCSequence`,
  `Papers.arxiv_2111_15099.IsTTCSequence.map_ttcIterMap_eq`,
  `Papers.arxiv_2111_15099.ttcMeasureSeq`, `Papers.arxiv_2111_15099.ttcPotentialSeq`,
  `Papers.arxiv_2111_15099.isTTCSequence_ttcMeasureSeq`,
  `Papers.arxiv_2111_15099.exists_isTTCSequence`,
  `Papers.arxiv_2111_15099.hasFiniteMoment_one_of_isCompact_ae_mem`.
- `Papers.arxiv_2111_15099.ae_sub_eq_dist_of_isKantorovichOptimalTransportMap`,
  `Papers.arxiv_2111_15099.ae_gradient_eq_transportDirection`,
  `Papers.arxiv_2111_15099.ae_neg_gradient_eq_transportDirection`,
  `Papers.arxiv_2111_15099.ae_gradient_eq_of_minTransportLength_pos`,
  `Papers.arxiv_2111_15099.map_ttcStepMap_eq_of_minTransportLength_pos`.

## Source correspondence

- `TTC.tex` (`arXiv:2111.15099v1`):
  - : `ttcStepMap`, `ttcStepMap_eq_sub`, `measurable_ttcStepMap`.
  - : `ttcInvMap`, `ttcInvMap_eq_add`, `ttcInvMap_ttcStepMap_eq_self`.
  - Definition 1 (`TTC.tex:324-330`): `minTransportLength`, `bddAbove_minTransportLength_set`,
    `ae_minTransportLength_le_dist_of_ae_mem`, `minTransportLength_le_wassersteinEDist`.
  - , , :
    `ttcIterMap`, `IsTTCSequence`, `IsTTCSequence.map_ttcIterMap_eq`,
    `ttcMeasureSeq`, `ttcPotentialSeq`, `exists_isTTCSequence`.
  - : `ae_sub_eq_dist_of_isKantorovichOptimalTransportMap`,
    `ae_gradient_eq_transportDirection`, `ae_neg_gradient_eq_transportDirection`.
  - : `ae_gradient_eq_of_minTransportLength_pos`,
    `map_ttcStepMap_eq_of_minTransportLength_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Gradient ENNReal NNReal

namespace Papers.arxiv_2111_15099

/-! ### 1. Step maps -/

section StepMaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Forward TTC gradient descent step map associated with a potential `u` and step size `η`,
extended by the identity wherever `u` is not differentiable. -/
def ttcStepMap (u : E → ℝ) (η : ℝ) (x : E) : E :=
  have := Classical.propDecidable (DifferentiableAt ℝ u x)
  if DifferentiableAt ℝ u x then x - η • ∇ u x else x

/-- Equational unfolding of `ttcStepMap`. -/
theorem ttcStepMap_def (u : E → ℝ) (η : ℝ) (x : E) :
    ttcStepMap u η x =
      (have := Classical.propDecidable (DifferentiableAt ℝ u x)
      if DifferentiableAt ℝ u x then x - η • ∇ u x else x) :=
  rfl

/-- Unconditionally, `ttcStepMap u η x = x - η • ∇ u x`, since `∇ u x = 0` wherever `u` is not
differentiable. -/
@[simp, grind =]
theorem ttcStepMap_eq_sub (u : E → ℝ) (η : ℝ) (x : E) :
    ttcStepMap u η x = x - η • ∇ u x := by
  by_cases h : DifferentiableAt ℝ u x
  · simp [ttcStepMap, h]
  · have hgrad : ∇ u x = 0 := by
      rw [gradient, fderiv_zero_of_not_differentiableAt h, map_zero]
    simp [ttcStepMap, h, hgrad]

/-- At zero step size, `ttcStepMap` is the identity at every point. -/
theorem ttcStepMap_zero (u : E → ℝ) (x : E) : ttcStepMap u 0 x = x := by
  simp

/-- Inverse TTC gradient ascent map associated with a potential `u` and step size `η`, extended by
the identity wherever `u` is not differentiable. -/
def ttcInvMap (u : E → ℝ) (η : ℝ) (x : E) : E :=
  have := Classical.propDecidable (DifferentiableAt ℝ u x)
  if DifferentiableAt ℝ u x then x + η • ∇ u x else x

/-- Equational unfolding of `ttcInvMap`. -/
theorem ttcInvMap_def (u : E → ℝ) (η : ℝ) (x : E) :
    ttcInvMap u η x =
      (have := Classical.propDecidable (DifferentiableAt ℝ u x)
      if DifferentiableAt ℝ u x then x + η • ∇ u x else x) :=
  rfl

/-- Unconditionally, `ttcInvMap u η x = x + η • ∇ u x`, since `∇ u x = 0` wherever `u` is not
differentiable. -/
@[simp, grind =]
theorem ttcInvMap_eq_add (u : E → ℝ) (η : ℝ) (x : E) :
    ttcInvMap u η x = x + η • ∇ u x := by
  by_cases h : DifferentiableAt ℝ u x
  · simp [ttcInvMap, h]
  · have hgrad : ∇ u x = 0 := by
      rw [gradient, fderiv_zero_of_not_differentiableAt h, map_zero]
    simp [ttcInvMap, h, hgrad]

/-- The inverse TTC map with step `η` coincides pointwise with the forward TTC map with step
`-η`. -/
theorem ttcInvMap_eq_ttcStepMap_neg (u : E → ℝ) (η : ℝ) (x : E) :
    ttcInvMap u η x = ttcStepMap u (-η) x := by
  simp [sub_eq_add_neg]

/-- At zero step size, `ttcInvMap` is the identity at every point. -/
theorem ttcInvMap_zero (u : E → ℝ) (x : E) : ttcInvMap u 0 x = x := by
  simp

/-- Whenever `∇ u` is unchanged by the forward gradient step at `x`, `ttcInvMap u η` acts as a
left inverse to `ttcStepMap u η` at `x`. -/
theorem ttcInvMap_ttcStepMap_eq_self {u : E → ℝ} {η : ℝ} {x : E}
    (hgrad : ∇ u (x - η • ∇ u x) = ∇ u x) :
    ttcInvMap u η (ttcStepMap u η x) = x := by
  simp [hgrad]

end StepMaps

section StepMapsMeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The forward TTC step map `ttcStepMap u η` is Borel measurable for any function `u` and step
size `η`. -/
@[fun_prop]
theorem measurable_ttcStepMap (u : E → ℝ) (η : ℝ) : Measurable (ttcStepMap u η) := by
  have hfun : ttcStepMap u η = fun x ↦ x - η • ∇ u x := funext (ttcStepMap_eq_sub u η)
  rw [hfun]
  fun_prop

/-- The inverse TTC step map `ttcInvMap u η` is Borel measurable for any function `u` and step size
`η`. -/
@[fun_prop]
theorem measurable_ttcInvMap (u : E → ℝ) (η : ℝ) : Measurable (ttcInvMap u η) := by
  have hfun : ttcInvMap u η = fun x ↦ x + η • ∇ u x := funext (ttcInvMap_eq_add u η)
  rw [hfun]
  fun_prop

end StepMapsMeasurable

/-! ### 2. Minimal transport length -/

section MinTransportLength

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Minimal transportation length of a map `T` on a domain `Ω` with respect to a measure `μ`,
defined as the `μ`-essential infimum `sSup {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0}`. -/
def minTransportLength (Ω : Set E) (μ : Measure E) (T : E → E) : ℝ :=
  sSup {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0}

/-- Equational unfolding of `minTransportLength`. -/
theorem minTransportLength_def (Ω : Set E) (μ : Measure E) (T : E → E) :
    minTransportLength Ω μ T = sSup {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0} :=
  rfl

/-- Zero always belongs to the defining upper-level set of `minTransportLength`, because distances
are nonnegative. -/
theorem zero_mem_minTransportLength_set (Ω : Set E) (μ : Measure E) (T : E → E) :
    (0 : ℝ) ∈ {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0} := by
  have hempty : {x ∈ Ω | dist x (T x) < 0} = ∅ := by
    ext x
    simp [not_lt_of_ge (dist_nonneg (x := x) (y := T x))]
  simp [hempty]

/-- Whenever `μ Ω ≠ 0`, the defining set `{l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0}` is bounded
above. -/
theorem bddAbove_minTransportLength_set {Ω : Set E} {μ : Measure E} {T : E → E}
    (hμΩ : μ Ω ≠ 0) :
    BddAbove {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0} := by
  have hcov : Ω = ⋃ n : ℕ, {x ∈ Ω | dist x (T x) < (n : ℝ)} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x (T x))
      exact ⟨n, hx, hn⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  have hnot : ¬ ∀ n : ℕ, μ {x ∈ Ω | dist x (T x) < (n : ℝ)} = 0 := by
    intro hall
    apply hμΩ
    rw [hcov]
    exact measure_iUnion_null hall
  push Not at hnot
  obtain ⟨N, hN⟩ := hnot
  refine ⟨(N : ℝ), fun l hl ↦ ?_⟩
  by_contra hlt
  have hgt : (N : ℝ) < l := lt_of_not_ge hlt
  have hsub : {x ∈ Ω | dist x (T x) < (N : ℝ)} ⊆ {x ∈ Ω | dist x (T x) < l} :=
    fun x hx ↦ ⟨hx.1, hx.2.trans hgt⟩
  exact hN (measure_mono_null hsub hl)

/-- The minimal transport length is always nonnegative. -/
theorem nonneg_minTransportLength (Ω : Set E) (μ : Measure E) (T : E → E) :
    0 ≤ minTransportLength Ω μ T := by
  by_cases hμΩ : μ Ω = 0
  · have huniv : {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0} = Set.univ := by
      ext l
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact measure_mono_null (fun _ hx ↦ hx.1) hμΩ
    rw [minTransportLength_def, huniv, Real.sSup_univ]
  · exact le_csSup (bddAbove_minTransportLength_set hμΩ)
      (zero_mem_minTransportLength_set Ω μ T)

/-- Any threshold `l` whose strict sublevel set `{x ∈ Ω | dist x (T x) < l}` is `μ`-null lies at
most `minTransportLength Ω μ T`, provided `μ Ω ≠ 0`. -/
theorem le_minTransportLength {Ω : Set E} {μ : Measure E} {T : E → E} {l : ℝ}
    (hμΩ : μ Ω ≠ 0) (hl : μ {x ∈ Ω | dist x (T x) < l} = 0) :
    l ≤ minTransportLength Ω μ T :=
  le_csSup (bddAbove_minTransportLength_set hμΩ) hl

/-- For every `l < minTransportLength Ω μ T`, the set `{x ∈ Ω | dist x (T x) < l}` has `μ`-measure
zero. -/
theorem measure_lt_eq_zero_of_lt_minTransportLength {Ω : Set E} {μ : Measure E} {T : E → E}
    {l : ℝ} (hl : l < minTransportLength Ω μ T) :
    μ {x ∈ Ω | dist x (T x) < l} = 0 := by
  by_cases hB : BddAbove {r : ℝ | μ {x ∈ Ω | dist x (T x) < r} = 0}
  · obtain ⟨r, hr, hlr⟩ := (lt_csSup_iff hB ⟨0, zero_mem_minTransportLength_set Ω μ T⟩).1 hl
    have hsub : {x ∈ Ω | dist x (T x) < l} ⊆ {x ∈ Ω | dist x (T x) < r} :=
      fun x hx ↦ ⟨hx.1, hx.2.trans hlr⟩
    exact measure_mono_null hsub hr
  · have hzero : minTransportLength Ω μ T = 0 := Real.sSup_of_not_bddAbove hB
    rw [hzero] at hl
    have hempty : {x ∈ Ω | dist x (T x) < l} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact hl.le.trans dist_nonneg
    simp [hempty]

/-- If `Ω` has full `μ`-measure, then `minTransportLength Ω μ T ≤ dist x (T x)` holds
`μ`-almost everywhere. -/
theorem ae_minTransportLength_le_dist_of_ae_mem {Ω : Set E} {μ : Measure E} {T : E → E}
    (hμΩ : μ Ωᶜ = 0) :
    ∀ᵐ x ∂μ, minTransportLength Ω μ T ≤ dist x (T x) := by
  let L : ℝ := minTransportLength Ω μ T
  have hsub_null : μ {x ∈ Ω | dist x (T x) < L} = 0 := by
    have hcov : {x ∈ Ω | dist x (T x) < L} =
        ⋃ n : ℕ, {x ∈ Ω | dist x (T x) < L - 1 / ((n : ℝ) + 1)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hxΩ, hxlt⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxlt)
        exact ⟨n, hxΩ, by linarith⟩
      · rintro ⟨n, hxΩ, hxlt⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hxΩ, by linarith⟩
    rw [hcov]
    refine measure_iUnion_null fun n ↦ measure_lt_eq_zero_of_lt_minTransportLength ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hbad : μ {x | ¬ L ≤ dist x (T x)} = 0 := by
    have hsub : {x | ¬ L ≤ dist x (T x)} ⊆ Ωᶜ ∪ {x ∈ Ω | dist x (T x) < L} := by
      intro x hx
      simp only [mem_ofPred_eq, not_le] at hx
      by_cases hxΩ : x ∈ Ω
      · exact Or.inr ⟨hxΩ, hx⟩
      · exact Or.inl hxΩ
    exact measure_mono_null hsub (measure_union_null hμΩ hsub_null)
  exact ae_iff.2 hbad

/-- Two maps agreeing `μ`-almost everywhere have the same minimal transport length. -/
theorem minTransportLength_congr_ae {Ω : Set E} {μ : Measure E} {T S : E → E}
    (hTS : T =ᵐ[μ] S) :
    minTransportLength Ω μ T = minTransportLength Ω μ S := by
  have hset : {l : ℝ | μ {x ∈ Ω | dist x (T x) < l} = 0} =
      {l : ℝ | μ {x ∈ Ω | dist x (S x) < l} = 0} := by
    ext l
    have hdiff : μ {x | T x ≠ S x} = 0 := ae_iff.1 hTS
    have hle1 : μ {x ∈ Ω | dist x (T x) < l} ≤ μ {x ∈ Ω | dist x (S x) < l} := by
      have hsub : {x ∈ Ω | dist x (T x) < l} ⊆
          {x ∈ Ω | dist x (S x) < l} ∪ {x | T x ≠ S x} := by
        intro x hx
        by_cases hxy : T x = S x
        · exact Or.inl ⟨hx.1, hxy ▸ hx.2⟩
        · exact Or.inr hxy
      calc μ {x ∈ Ω | dist x (T x) < l}
          ≤ μ ({x ∈ Ω | dist x (S x) < l} ∪ {x | T x ≠ S x}) := measure_mono hsub
        _ ≤ μ {x ∈ Ω | dist x (S x) < l} + μ {x | T x ≠ S x} := measure_union_le _ _
        _ = μ {x ∈ Ω | dist x (S x) < l} := by rw [hdiff, add_zero]
    have hle2 : μ {x ∈ Ω | dist x (S x) < l} ≤ μ {x ∈ Ω | dist x (T x) < l} := by
      have hsub : {x ∈ Ω | dist x (S x) < l} ⊆
          {x ∈ Ω | dist x (T x) < l} ∪ {x | T x ≠ S x} := by
        intro x hx
        by_cases hxy : T x = S x
        · exact Or.inl ⟨hx.1, hxy.symm ▸ hx.2⟩
        · exact Or.inr hxy
      calc μ {x ∈ Ω | dist x (S x) < l}
          ≤ μ ({x ∈ Ω | dist x (T x) < l} ∪ {x | T x ≠ S x}) := measure_mono hsub
        _ ≤ μ {x ∈ Ω | dist x (T x) < l} + μ {x | T x ≠ S x} := measure_union_le _ _
        _ = μ {x ∈ Ω | dist x (T x) < l} := by rw [hdiff, add_zero]
    have heq : μ {x ∈ Ω | dist x (T x) < l} = μ {x ∈ Ω | dist x (S x) < l} :=
      le_antisymm hle1 hle2
    simp [heq]
  simp only [minTransportLength_def, hset]

/-- The minimal transport length of an optimal transport map `T` from `μ` to `ν` is at most
`(TauCeti.wassersteinEDist 1 μ ν).toReal` when both marginals have finite first moments. -/
theorem minTransportLength_le_wassersteinEDist [OpensMeasurableSpace E]
    [SecondCountableTopology E] {Ω : Set E} {μ ν : Measure E} [IsProbabilityMeasure μ]
    {T : E → E} (hμΩ : μ Ωᶜ = 0) (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (hν_mom : TauCeti.HasFiniteMoment 1 ν)
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T) :
    minTransportLength Ω μ T ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have : IsProbabilityMeasure ν := by
    rw [← hT.map_eq]
    infer_instance
  have hW_ne_top : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ_mom).1 hν_mom
  refine (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).1 ?_
  have hae : ∀ᵐ x ∂μ, minTransportLength Ω μ T ≤ dist x (T x) :=
    ae_minTransportLength_le_dist_of_ae_mem hμΩ
  have hae_edist : ∀ᵐ x ∂μ, ENNReal.ofReal (minTransportLength Ω μ T) ≤ edist x (T x) := by
    filter_upwards [hae] with x hx
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hx
  have hlint_le : ENNReal.ofReal (minTransportLength Ω μ T) ≤ ∫⁻ x, edist x (T x) ∂μ := by
    calc ENNReal.ofReal (minTransportLength Ω μ T)
        = ∫⁻ _, ENNReal.ofReal (minTransportLength Ω μ T) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x, edist x (T x) ∂μ := lintegral_mono_ae hae_edist
  calc ENNReal.ofReal (minTransportLength Ω μ T)
      ≤ ∫⁻ x, edist x (T x) ∂μ := hlint_le
    _ = TauCeti.transportMapCost (fun z : E × E ↦ edist z.1 z.2) μ T :=
        (TauCeti.transportMapCost_def (c := fun z : E × E ↦ edist z.1 z.2) (μ := μ) (T := T)).symm
    _ = TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2) μ ν := hT.transportMapCost_eq
    _ = TauCeti.wassersteinEDist 1 μ ν :=
        (TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist μ ν).symm

end MinTransportLength

/-! ### 3. Iterative generator map and TTC sequences -/

section IterMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Composition of the first `n` TTC forward gradient descent steps `(I - η_{n-1} ∇ u_{n-1}) ∘ ...
∘ (I - η_0 ∇ u_0)`. -/
def ttcIterMap (useq : ℕ → E → ℝ) (ηseq : ℕ → ℝ) : ℕ → E → E
  | 0 => id
  | n + 1 => ttcStepMap (useq n) (ηseq n) ∘ ttcIterMap useq ηseq n

/-- At index `0`, `ttcIterMap` is the identity map. -/
@[simp]
theorem ttcIterMap_zero (useq : ℕ → E → ℝ) (ηseq : ℕ → ℝ) :
    ttcIterMap useq ηseq 0 = id :=
  rfl

/-- Successive step relation for `ttcIterMap`. -/
@[simp]
theorem ttcIterMap_succ (useq : ℕ → E → ℝ) (ηseq : ℕ → ℝ) (n : ℕ) :
    ttcIterMap useq ηseq (n + 1) =
      ttcStepMap (useq n) (ηseq n) ∘ ttcIterMap useq ηseq n :=
  rfl

/-- For every `n`, `ttcIterMap useq ηseq n` is Borel measurable. -/
@[fun_prop]
theorem measurable_ttcIterMap [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (useq : ℕ → E → ℝ) (ηseq : ℕ → ℝ) (n : ℕ) :
    Measurable (ttcIterMap useq ηseq n) := by
  induction n with
  | zero => simp [measurable_id]
  | succ n ih => exact (measurable_ttcStepMap _ _).comp ih

end IterMap

section TTCSequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- A pair `(μseq, useq)` is a *TTC sequence* starting from `μ₀` toward `ν` with step factor `θ` if
`μseq 0 = μ₀`, each `useq n` is a `1`-Wasserstein Kantorovich potential from `μseq n` to `ν`, and
`μseq (n + 1)` is the pushforward of `μseq n` under `ttcStepMap (useq n) (θ * W₁(μseq n, ν))`. -/
def IsTTCSequence (μ₀ ν : Measure E) (θ : ℝ) (μseq : ℕ → Measure E)
    (useq : ℕ → E → ℝ) : Prop :=
  μseq 0 = μ₀ ∧
    ∀ n, IsOneWassersteinKantorovichPotential (μseq n) ν (useq n) ∧
      μseq (n + 1) =
        (μseq n).map
          (ttcStepMap (useq n) (θ * (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal))

/-- Equational unfolding of `IsTTCSequence`. -/
theorem isTTCSequence_def (μ₀ ν : Measure E) (θ : ℝ) (μseq : ℕ → Measure E)
    (useq : ℕ → E → ℝ) :
    IsTTCSequence μ₀ ν θ μseq useq =
      (μseq 0 = μ₀ ∧
        ∀ n, IsOneWassersteinKantorovichPotential (μseq n) ν (useq n) ∧
          μseq (n + 1) =
            (μseq n).map
              (ttcStepMap (useq n) (θ * (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal))) :=
  rfl

/-- Characterization of `IsTTCSequence`. -/
@[simp, grind =]
theorem isTTCSequence_iff {μ₀ ν : Measure E} {θ : ℝ} {μseq : ℕ → Measure E}
    {useq : ℕ → E → ℝ} :
    IsTTCSequence μ₀ ν θ μseq useq ↔
      μseq 0 = μ₀ ∧
        ∀ n, IsOneWassersteinKantorovichPotential (μseq n) ν (useq n) ∧
          μseq (n + 1) =
            (μseq n).map
              (ttcStepMap (useq n) (θ * (TauCeti.wassersteinEDist 1 (μseq n) ν).toReal)) :=
  Iff.rfl

private lemma hasFiniteMoment_one_map_ttcStepMap [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    {u : E → ℝ} (hu : LipschitzWith 1 u) (η : ℝ) :
    TauCeti.HasFiniteMoment 1 (μ.map (ttcStepMap u η)) := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
  have hmeas : Measurable (ttcStepMap u η) := measurable_ttcStepMap u η
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hmeas.aemeasurable x₀]
  have hconst : MemLp (fun _ : E ↦ ENNReal.ofReal |η|) 1 μ :=
    memLp_const_eNorm ENNReal.ofReal_ne_top
  refine (hconst.add hx₀).of_le_eNorm (measurable_edist_left.comp hmeas).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hgrad_le : ‖∇ u x‖ ≤ 1 := by
    simpa using norm_gradient_apply_le_of_lipschitzWith hu x
  have hstep_dist : dist (ttcStepMap u η x) x ≤ |η| := by
    rw [ttcStepMap_eq_sub, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs]
    calc |η| * ‖∇ u x‖ ≤ |η| * 1 := mul_le_mul_of_nonneg_left hgrad_le (abs_nonneg η)
      _ = |η| := mul_one _
  have hdist : dist (ttcStepMap u η x) x₀ ≤ |η| + dist x₀ x := by
    calc dist (ttcStepMap u η x) x₀
        ≤ dist (ttcStepMap u η x) x + dist x x₀ := dist_triangle _ _ _
      _ ≤ |η| + dist x₀ x := by rw [dist_comm x x₀]; exact add_le_add hstep_dist le_rfl
  simpa only [eNorm_eq_self, Pi.add_apply, edist_dist] using
    (ENNReal.ofReal_le_ofReal hdist).trans ENNReal.ofReal_add_le

/-- The `n`-th measure in a TTC sequence is the pushforward of `μ₀` along the `n`-step iterated
TTC generator map `ttcIterMap`. -/
theorem IsTTCSequence.map_ttcIterMap_eq [BorelSpace E] [SecondCountableTopology E]
    {μ₀ ν : Measure E} {θ : ℝ} {μseq : ℕ → Measure E} {useq : ℕ → E → ℝ}
    (h : IsTTCSequence μ₀ ν θ μseq useq) (n : ℕ) :
    μ₀.map
        (ttcIterMap useq (fun k ↦ θ * (TauCeti.wassersteinEDist 1 (μseq k) ν).toReal) n) =
      μseq n := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    rw [ttcIterMap_succ,
      ← Measure.map_map (measurable_ttcStepMap _ _) (measurable_ttcIterMap _ _ _), ih,
      (h.2 n).2]

/-- Every iterate in a TTC sequence starting from a probability measure is a probability measure.
-/
theorem IsTTCSequence.isProbabilityMeasure
    {μ₀ ν : Measure E} [IsProbabilityMeasure μ₀] {θ : ℝ} {μseq : ℕ → Measure E}
    {useq : ℕ → E → ℝ} (h : IsTTCSequence μ₀ ν θ μseq useq) (n : ℕ) :
    IsProbabilityMeasure (μseq n) := by
  induction n with
  | zero =>
    rw [h.1]
    infer_instance
  | succ n ih =>
    rw [(h.2 n).2]
    infer_instance

/-- Every iterate in a TTC sequence starting from a finite measure with finite first moment has
finite first moment. -/
theorem IsTTCSequence.hasFiniteMoment_one [BorelSpace E] [SecondCountableTopology E]
    {μ₀ ν : Measure E} [IsFiniteMeasure μ₀] {θ : ℝ} {μseq : ℕ → Measure E}
    {useq : ℕ → E → ℝ} (h : IsTTCSequence μ₀ ν θ μseq useq)
    (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀) (n : ℕ) :
    TauCeti.HasFiniteMoment 1 (μseq n) := by
  have hfin : ∀ k, IsFiniteMeasure (μseq k) := by
    intro k
    induction k with
    | zero => rw [h.1]; infer_instance
    | succ k ih => rw [(h.2 k).2]; infer_instance
  induction n with
  | zero => simpa [h.1] using hμ₀
  | succ n ih =>
    rw [(h.2 n).2]
    have := hfin n
    exact hasFiniteMoment_one_map_ttcStepMap ih (h.2 n).1.1 _

section Construction

variable [BorelSpace E] [SecondCountableTopology E]

private def ttcStateSeq (μ₀ ν : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (θ : ℝ) (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀) (hν : TauCeti.HasFiniteMoment 1 ν) :
    ℕ → { μ : Measure E // IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ }
  | 0 => ⟨μ₀, inferInstance, hμ₀⟩
  | n + 1 =>
    let s := ttcStateSeq μ₀ ν θ hμ₀ hν n
    let u :=
      let := s.2.1
      Classical.choose (exists_isOneWassersteinKantorovichPotential s.2.2 hν)
    let η := θ * (TauCeti.wassersteinEDist 1 s.1 ν).toReal
    ⟨s.1.map (ttcStepMap u η),
      by
        have := s.2.1
        infer_instance,
      by
        have := s.2.1
        have hu :=
          (Classical.choose_spec (exists_isOneWassersteinKantorovichPotential s.2.2 hν)).1
        exact hasFiniteMoment_one_map_ttcStepMap s.2.2 hu.1 η⟩

/-- Canonical recursively constructed TTC measure sequence starting from `μ₀` toward `ν` with step
factor `θ`. -/
@[no_expose]
def ttcMeasureSeq (μ₀ ν : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (θ : ℝ) (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀) (hν : TauCeti.HasFiniteMoment 1 ν)
    (n : ℕ) : Measure E :=
  (ttcStateSeq μ₀ ν θ hμ₀ hν n).1

/-- Canonical `1`-Wasserstein Kantorovich potential sequence coherently paired with
`ttcMeasureSeq`. -/
@[no_expose]
def ttcPotentialSeq (μ₀ ν : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    (θ : ℝ) (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀) (hν : TauCeti.HasFiniteMoment 1 ν)
    (n : ℕ) : E → ℝ :=
  let s := ttcStateSeq μ₀ ν θ hμ₀ hν n
  let := s.2.1
  Classical.choose (exists_isOneWassersteinKantorovichPotential s.2.2 hν)

/-- The canonical pair `(ttcMeasureSeq, ttcPotentialSeq)` satisfies `IsTTCSequence`. -/
theorem isTTCSequence_ttcMeasureSeq (μ₀ ν : Measure E) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν] (θ : ℝ) (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀)
    (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsTTCSequence μ₀ ν θ (ttcMeasureSeq μ₀ ν θ hμ₀ hν) (ttcPotentialSeq μ₀ ν θ hμ₀ hν) := by
  refine ⟨rfl, fun n ↦ ?_⟩
  let s := ttcStateSeq μ₀ ν θ hμ₀ hν n
  have := s.2.1
  have hu := (Classical.choose_spec (exists_isOneWassersteinKantorovichPotential s.2.2 hν)).1
  exact ⟨hu, rfl⟩

/-- **Existence of TTC sequences**: on a separable Hilbert space, any pair of probability measures
with finite first moments admits a TTC sequence for every step factor `θ`. -/
theorem exists_isTTCSequence (μ₀ ν : Measure E) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν] (θ : ℝ) (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀)
    (hν : TauCeti.HasFiniteMoment 1 ν) :
    ∃ μseq useq, IsTTCSequence μ₀ ν θ μseq useq :=
  ⟨ttcMeasureSeq μ₀ ν θ hμ₀ hν, ttcPotentialSeq μ₀ ν θ hμ₀ hν,
    isTTCSequence_ttcMeasureSeq μ₀ ν θ hμ₀ hν⟩

end Construction

end TTCSequence

/-- A probability measure concentrated on a compact set in a pseudometric space has finite first
moment. -/
theorem hasFiniteMoment_one_of_isCompact_ae_mem {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Set E} {μ : Measure E}
    [IsProbabilityMeasure μ] (hΩ : IsCompact Ω) (hμΩ : μ Ωᶜ = 0) :
    TauCeti.HasFiniteMoment 1 μ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hae : ∀ᵐ y ∂μ, y ∈ Ω := ae_iff.2 hμΩ
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΩ.isBounded hae

/-! ### 4. Transport direction and uniqueness of potential gradients -/

section TransportDirection

/-- **Complementary slackness along an optimal transport map**: for a `1`-Wasserstein Kantorovich
potential `u₀` and optimal transport map `T₀` between finite-first-moment probability measures,
`u₀ x - u₀ (T₀ x) = dist x (T₀ x)` holds `μ`-almost everywhere. -/
theorem ae_sub_eq_dist_of_isKantorovichOptimalTransportMap {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (hν_mom : TauCeti.HasFiniteMoment 1 ν) {u₀ : E → ℝ} {T₀ : E → E}
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀) :
    ∀ᵐ x ∂μ, u₀ x - u₀ (T₀ x) = dist x (T₀ x) := by
  have : IsProbabilityMeasure ν := by
    rw [← hT.map_eq]
    infer_instance
  have hopt : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2)
      (TauCeti.graphPlan T₀ μ) μ ν :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
      measurable_edist.aemeasurable).1 hT
  have hgraph : ∀ᵐ z ∂TauCeti.graphPlan T₀ μ, u₀ z.1 - u₀ z.2 = dist z.1 z.2 :=
    ((isOneWassersteinKantorovichPotential_iff_ae_eq_dist hμ_mom hν_mom hopt).1 hu₀).2
  exact TauCeti.ae_of_ae_graphPlan hT.aemeasurable hgraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gradient alignment with transport rays**: if `μ ≪ volume`, `u₀` is a `1`-Wasserstein
Kantorovich potential, and `T₀` is an optimal transport map from `μ` to `ν`, then `μ`-almost
everywhere `x ≠ T₀ x → ∇ u₀ x = (‖x - T₀ x‖)⁻¹ • (x - T₀ x)`. -/
theorem ae_gradient_eq_transportDirection {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ volume) (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (hν_mom : TauCeti.HasFiniteMoment 1 ν) {u₀ : E → ℝ} {T₀ : E → E}
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀) :
    ∀ᵐ x ∂μ, x ≠ T₀ x → ∇ u₀ x = (‖x - T₀ x‖)⁻¹ • (x - T₀ x) := by
  have hdiff_vol : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ u₀ x :=
    hu₀.1.ae_differentiableAt
  have hdiff_μ : ∀ᵐ x ∂μ, DifferentiableAt ℝ u₀ x := hμ_ac.ae_le hdiff_vol
  have hsat : ∀ᵐ x ∂μ, u₀ x - u₀ (T₀ x) = dist x (T₀ x) :=
    ae_sub_eq_dist_of_isKantorovichOptimalTransportMap hμ_mom hν_mom hu₀ hT
  filter_upwards [hdiff_μ, hsat] with x hx_diff hx_sat hne
  exact gradient_eq_of_mem_segment_of_differentiableAt hu₀.1 hne hx_sat
    (left_mem_segment ℝ x (T₀ x)) hx_diff

/-- Negative-gradient form of `ae_gradient_eq_transportDirection`: `μ`-almost everywhere,
`x ≠ T₀ x → -∇ u₀ x = (‖T₀ x - x‖)⁻¹ • (T₀ x - x)`. -/
theorem ae_neg_gradient_eq_transportDirection {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ volume) (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (hν_mom : TauCeti.HasFiniteMoment 1 ν) {u₀ : E → ℝ} {T₀ : E → E}
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀) :
    ∀ᵐ x ∂μ, x ≠ T₀ x → -∇ u₀ x = (‖T₀ x - x‖)⁻¹ • (T₀ x - x) := by
  filter_upwards [ae_gradient_eq_transportDirection hμ_ac hμ_mom hν_mom hu₀ hT] with x hx hne
  rw [hx hne, ← smul_neg, neg_sub, norm_sub_rev]

/-- **Almost-everywhere uniqueness of potential gradients**: if `μ ≪ volume` is concentrated on
`Ω` and `0 < minTransportLength Ω μ T₀` for an optimal transport map `T₀`, then any two
`1`-Wasserstein Kantorovich potentials `u₀` and `u₁` for `(μ, ν)` have equal gradients `μ`-almost
everywhere. -/
theorem ae_gradient_eq_of_minTransportLength_pos {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ volume) (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (hν_mom : TauCeti.HasFiniteMoment 1 ν) {Ω : Set E} (hμΩ : μ Ωᶜ = 0) {T₀ : E → E}
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hℓ : 0 < minTransportLength Ω μ T₀) {u₀ u₁ : E → ℝ}
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hu₁ : IsOneWassersteinKantorovichPotential μ ν u₁) :
    ∀ᵐ x ∂μ, ∇ u₀ x = ∇ u₁ x := by
  have hne : ∀ᵐ x ∂μ, x ≠ T₀ x := by
    filter_upwards [ae_minTransportLength_le_dist_of_ae_mem hμΩ] with x hx
    exact dist_pos.1 (hℓ.trans_le hx)
  have hg₀ := ae_gradient_eq_transportDirection hμ_ac hμ_mom hν_mom hu₀ hT
  have hg₁ := ae_gradient_eq_transportDirection hμ_ac hμ_mom hν_mom hu₁ hT
  filter_upwards [hne, hg₀, hg₁] with x hne_x h0 h1
  rw [h0 hne_x, h1 hne_x]

/-- Independence of the one-step TTC pushforward measure from the choice of `1`-Wasserstein
Kantorovich potential whenever `μ ≪ volume`, `μ Ωᶜ = 0`, and `0 < minTransportLength Ω μ T₀`. -/
theorem map_ttcStepMap_eq_of_minTransportLength_pos {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ_ac : μ ≪ volume) (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    (hν_mom : TauCeti.HasFiniteMoment 1 ν) {Ω : Set E} (hμΩ : μ Ωᶜ = 0) {T₀ : E → E}
    (hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2) μ ν T₀)
    (hℓ : 0 < minTransportLength Ω μ T₀) {u₀ u₁ : E → ℝ}
    (hu₀ : IsOneWassersteinKantorovichPotential μ ν u₀)
    (hu₁ : IsOneWassersteinKantorovichPotential μ ν u₁) (η : ℝ) :
    μ.map (ttcStepMap u₁ η) = μ.map (ttcStepMap u₀ η) := by
  have hgrad := ae_gradient_eq_of_minTransportLength_pos hμ_ac hμ_mom hν_mom hμΩ hT hℓ hu₀ hu₁
  refine Measure.map_congr ?_
  filter_upwards [hgrad] with x hx
  simp only [ttcStepMap_eq_sub, hx]

end TransportDirection

/-! ### 5. Concrete non-vacuity witnesses on `ℝ` -/

section NonVacuity

private lemma gradient_neg_id_real (x : ℝ) : ∇ (fun y : ℝ ↦ -y) x = -1 := by
  rw [gradient_eq_deriv']
  exact (hasDerivAt_neg x).deriv

/-- Concrete TTC sequence on `ℝ` from `Measure.dirac 0` to `Measure.dirac 1` for `θ ∈ [0, 1]`,
with constant potential `u x = -x` and exact geometric Wasserstein-1 decay `(1 - θ) ^ n`. -/
theorem isTTCSequence_dirac_zero_dirac_one {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsTTCSequence (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) θ
        (fun n ↦ Measure.dirac (1 - (1 - θ) ^ n)) (fun _ x ↦ -x) ∧
      ∀ n, (TauCeti.wassersteinEDist 1
        (Measure.dirac (1 - (1 - θ) ^ n)) (Measure.dirac (1 : ℝ))).toReal = (1 - θ) ^ n := by
  have hpow_nn : ∀ n : ℕ, 0 ≤ (1 - θ) ^ n := fun n ↦ pow_nonneg (sub_nonneg.2 hθ.2) n
  have hW : ∀ n : ℕ,
      (TauCeti.wassersteinEDist 1
        (Measure.dirac (1 - (1 - θ) ^ n)) (Measure.dirac (1 : ℝ))).toReal = (1 - θ) ^ n := by
    intro n
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq,
      ENNReal.toReal_ofReal (abs_nonneg _), show 1 - (1 - θ) ^ n - 1 = -((1 - θ) ^ n) by ring,
      abs_neg, abs_of_nonneg (hpow_nn n)]
  refine ⟨⟨by simp, fun n ↦ ⟨⟨LipschitzWith.id.neg, ?_⟩, ?_⟩⟩, hW⟩
  · rw [hW n, integral_dirac, integral_dirac]
    ring
  · have hmeas : Measurable (ttcStepMap (fun x : ℝ ↦ -x)
        (θ * (TauCeti.wassersteinEDist 1
          (Measure.dirac (1 - (1 - θ) ^ n)) (Measure.dirac (1 : ℝ))).toReal)) :=
      measurable_ttcStepMap _ _
    have hpt : 1 - (1 - θ) ^ n - θ * (1 - θ) ^ n * (-1) = 1 - (1 - θ) ^ (n + 1) := by ring
    rw [Measure.map_dirac' hmeas, ttcStepMap_eq_sub, gradient_neg_id_real, hW n, smul_eq_mul, hpt]

/-- Explicit non-vacuity benchmark on `ℝ` between `Measure.dirac 0` and `Measure.dirac 1` at
`θ = 1 / 2`, checking `ttcStepMap`, `ttcInvMap`, `minTransportLength`, optimal map optimality, and
`IsTTCSequence`. -/
theorem dirac_zero_dirac_one_ttc_witness :
    ttcStepMap (fun x : ℝ ↦ -x) (1 / 2) 0 = (1 / 2 : ℝ) ∧
      ttcInvMap (fun x : ℝ ↦ -x) (1 / 2) (1 / 2 : ℝ) = 0 ∧
      minTransportLength (Icc (0 : ℝ) 1) (Measure.dirac (0 : ℝ)) (fun _ ↦ (1 : ℝ)) = 1 ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2)
        (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) (fun _ ↦ (1 : ℝ)) ∧
      IsTTCSequence (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) (1 / 2)
        (fun n ↦ Measure.dirac (1 - (1 / 2 : ℝ) ^ n)) (fun _ x ↦ -x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ttcStepMap_eq_sub, gradient_neg_id_real]
  · simp [ttcInvMap_eq_add, gradient_neg_id_real]
  · have hset :
        {l : ℝ | Measure.dirac (0 : ℝ) {x ∈ Icc (0 : ℝ) 1 | dist x (1 : ℝ) < l} = 0} =
          Iic (1 : ℝ) := by
      ext l
      simp only [mem_ofPred_eq, mem_Iic]
      by_cases hl : l ≤ 1
      · simp [hl]
      · simp [hl]
    rw [minTransportLength_def, hset, csSup_Iic]
  · exact TauCeti.isKantorovichOptimalTransportMap_dirac_dirac measurable_edist 0 1
  · have hseq := (isTTCSequence_dirac_zero_dirac_one
      (θ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩).1
    have hsub : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    simpa only [hsub] using hseq

/-- Non-vacuity witness on `ℝ` for absolutely continuous measures `μ ≪ volume` with strictly
positive minimal transport length: translating `volume.restrict (Icc 0 1)` onto
`volume.restrict (Icc 2 3)` via `x ↦ x + 2` satisfies all hypotheses of
`ae_gradient_eq_transportDirection` and `ae_gradient_eq_of_minTransportLength_pos`. -/
theorem lebesgue_Icc_transport_direction_witness :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (2 : ℝ) 3)
    let T₀ : ℝ → ℝ := fun x ↦ x + 2
    let u₀ : ℝ → ℝ := fun x ↦ -x
    IsProbabilityMeasure μ ∧ μ ≪ volume ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      TauCeti.HasFiniteMoment 1 μ ∧ TauCeti.HasFiniteMoment 1 ν ∧
      IsOneWassersteinKantorovichPotential μ ν u₀ ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ ν T₀ ∧
      0 < minTransportLength (Icc (0 : ℝ) 1) μ T₀ := by
  intro μ ν T₀ u₀
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Icc]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Real.volume_Icc]
    norm_num
  have hμ_ac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hμ_supp : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [show μ (Icc (0 : ℝ) 1)ᶜ = volume ((Icc (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1) from
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hν_supp : ν (Icc (2 : ℝ) 3)ᶜ = 0 := by
    rw [show ν (Icc (2 : ℝ) 3)ᶜ = volume ((Icc (2 : ℝ) 3)ᶜ ∩ Icc (2 : ℝ) 3) from
      Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
    hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hμ_supp
  have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
    hasFiniteMoment_one_of_isCompact_ae_mem isCompact_Icc hν_supp
  have hT₀m : Measurable T₀ := measurable_id.add_const 2
  have hT_law : ProbabilityTheory.HasLaw T₀ ν μ := by
    refine ⟨hT₀m.aemeasurable, ?_⟩
    have he_map : (volume : Measure ℝ).map T₀ = volume := map_add_right_eq_self volume 2
    ext s hs
    rw [Measure.map_apply hT₀m hs, Measure.restrict_apply (hT₀m hs), Measure.restrict_apply hs]
    have hpre : T₀ ⁻¹' s ∩ Icc (0 : ℝ) 1 = T₀ ⁻¹' (s ∩ Icc (2 : ℝ) 3) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Icc, T₀]
      constructor
      · rintro ⟨hxs, hx0, hx1⟩
        exact ⟨hxs, by linarith, by linarith⟩
      · rintro ⟨hxs, hx2, hx3⟩
        exact ⟨hxs, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply hT₀m (hs.inter measurableSet_Icc), he_map]
  have hsub : ∀ᵐ z ∂TauCeti.graphPlan T₀ μ, u₀ z.1 - u₀ z.2 = dist z.1 z.2 := by
    filter_upwards [TauCeti.ae_snd_eq_graphPlan hT_law.aemeasurable] with z hz
    simp only [u₀, T₀] at hz ⊢
    rw [hz, Real.dist_eq, show z.1 - (z.1 + 2) = -2 by ring, abs_neg]
    norm_num
  have hcoup : TauCeti.IsCoupling (TauCeti.graphPlan T₀ μ) μ ν :=
    TauCeti.isCoupling_graphPlan hT_law
  obtain ⟨hopt, hu₀⟩ :=
    hcoup.isOptimalCoupling_edist_of_ae_sub_eq_dist hμ_mom hν_mom LipschitzWith.id.neg hsub
  have hT : TauCeti.IsKantorovichOptimalTransportMap (fun z : ℝ × ℝ ↦ edist z.1 z.2) μ ν T₀ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT_law
      measurable_edist.aemeasurable).2 hopt
  have hlen : 0 < minTransportLength (Icc (0 : ℝ) 1) μ T₀ := by
    have hμΩ : μ (Icc (0 : ℝ) 1) ≠ 0 := by
      rw [show μ (Icc (0 : ℝ) 1) = 1 by simp [μ, Real.volume_Icc]]
      exact one_ne_zero
    have hnull : μ {x ∈ Icc (0 : ℝ) 1 | dist x (T₀ x) < 2} = 0 := by
      have hempty : {x ∈ Icc (0 : ℝ) 1 | dist x (T₀ x) < 2} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt, T₀,
          Real.dist_eq, show x - (x + 2) = -2 by ring, abs_neg]
        intro _
        norm_num
      rw [hempty, measure_empty]
    exact lt_of_lt_of_le (by norm_num) (le_minTransportLength hμΩ hnull)
  exact ⟨hμ_prob, hμ_ac, hμ_supp, hμ_mom, hν_mom, hu₀, hT, hlen⟩

end NonVacuity

end Papers.arxiv_2111_15099
