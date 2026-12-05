module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2103_05466.Formalism
public import Papers.arxiv_2103_05466.Projections
public import Papers.arxiv_2103_05466.SpectrumBounds

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Local-Dimension Invariance, Projected Formalism, and Grassmannian Almost-Everywhere Bounds

Completion of Section 5.2 of `arXiv:2103.05466v1` under standard Lean axioms:

1. **Pointwise relative local dimensions and singularity level sets**: exact invariance of
   `relUpperDim`, `relLowerDim`, and `exactLevelSet` under orthogonal projections bi-Lipschitz
   on `jointSupport μ ν`.
2. **Repaired projected multifractal formalism**: universal nonpositive-exponent obstruction
   `one_le_mixedPackingDim_of_nonpos`, sound bi-Lipschitz projected formalism
   `mixedMultifractalFormalism_proj_of_bilipschitz`, projected Legendre conjugate invariance
   `legendreConj_proj_eq`, `mixedMultifractalFormalism_proj_eq_legendre_proj`, and a concrete
   planar witness `proj_formalism_witness_planar`.
3. **Grassmannian almost-everywhere projection results**: ball-mass domination, almost-everywhere
   non-collapse `ae_proj_apply_ne_zero_of_ne_zero`, and almost-everywhere countable injectivity
   `ae_injOn_of_countable_grassmannianMeasure`.

## Main declarations

- `relUpperDim_proj_eq`, `relLowerDim_proj_eq`, `exactLevelSet_proj_eq`
- `one_le_mixedPackingDim_of_nonpos`, `not_mixedPackingDim_lt_one_of_nonpos`,
  `mixedMultifractalFormalism_proj_of_bilipschitz`, `legendreConj_proj_eq`,
  `mixedMultifractalFormalism_proj_eq_legendre_proj`, `proj_formalism_witness_planar`
- `ae_projMeasure_ball_le_of_grassmannianMeasure`, `ae_proj_apply_ne_zero_of_ne_zero`,
  `ae_injOn_of_countable_grassmannianMeasure`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): Section 5.2 (lines 1112--1155),
  `\label{projectionresult}` and `\label{5.3}`.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Local-Dimension and Measure Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ μ.support) (hr : 0 < r) : 0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)

private lemma eventually_ball_pos_lt_one {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν (Metric.ball x r) ∧ ν (Metric.ball x r) < 1 := by
  obtain ⟨δ, hδ, hlt⟩ := hν.measure_ball_lt_one_eventually
  exact eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
    ⟨δ, hδ, fun y hy hy0 ↦ ⟨measure_ball_pos_of_mem_support hx hy0,
      hlt y hy0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy) x⟩⟩

private lemma eventually_mul_ball_rpow_le_one {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal C * (ν (Metric.ball x r)) ^ ε ≤ 1 := by
  obtain ⟨M, hM, δ, hδ, hball⟩ := hν.exists_bound_ball
  have hα : 0 < α₀ := hν.alpha_pos
  have htend : Tendsto (fun r : ℝ ↦ C * (M * (2 * r) ^ α₀) ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_const_nhds.mul tendsto_id :
          Tendsto (fun r : ℝ ↦ (2 : ℝ) * r) (𝓝 0) (𝓝 ((2 : ℝ) * 0))).mono_left
          nhdsWithin_le_nhds
    have hrpow1 : Tendsto (fun r : ℝ ↦ (2 * r) ^ α₀) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ y ^ α₀) := continuous_id.rpow_const fun _ ↦ Or.inr hα.le
      have hcomp := (hc.tendsto 0).comp h2
      change Tendsto (fun r : ℝ ↦ (2 * r) ^ α₀) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α₀)) at hcomp
      rwa [Real.zero_rpow hα.ne'] at hcomp
    have hrpow2 : Tendsto (fun r : ℝ ↦ (M * (2 * r) ^ α₀) ^ ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ y ^ ε) := continuous_id.rpow_const fun _ ↦ Or.inr hε.le
      have hmul : Tendsto (fun r : ℝ ↦ M * (2 * r) ^ α₀) (𝓝[>] 0) (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := M)).mul hrpow1
      have hcomp := (hc.tendsto 0).comp hmul
      change Tendsto (fun r : ℝ ↦ (M * (2 * r) ^ α₀) ^ ε) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ε)) at hcomp
      rwa [Real.zero_rpow hε.ne'] at hcomp
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hrpow2
  have hlt1 := htend.eventually (Iio_mem_nhds zero_lt_one)
  have hδ_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 2 * r < δ :=
    eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨δ / 2, half_pos hδ, fun y hy hy0 ↦ ⟨hy0, by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy; linarith⟩⟩
  filter_upwards [hlt1, hδ_ev] with r hC_lt ⟨hr0, h2rδ⟩
  have hν_le : ν (Metric.ball x r) ≤ ENNReal.ofReal (M * (2 * r) ^ α₀) := by
    refine (hball x r hr0 h2rδ).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul hM.le]
  calc ENNReal.ofReal C * (ν (Metric.ball x r)) ^ ε
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (M * (2 * r) ^ α₀)) ^ ε :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hν_le hε.le)
    _ = ENNReal.ofReal (C * (M * (2 * r) ^ α₀) ^ ε) := by
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos hM (Real.rpow_pos_of_pos (by positivity) _)),
          ← ENNReal.ofReal_mul hC.le]
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr hC_lt.le

private lemma tendsto_mul_nhdsWithin_Ioi {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ ↦ s * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [mul_zero] using
      (tendsto_const_nhds.mul tendsto_id :
        Tendsto (fun r : ℝ ↦ s * r) (𝓝 0) (𝓝 (s * 0))).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hs hr

private lemma relUpperDim_le_of_ball_equiv {d : ℕ}
    {μ ν μ' ν' : Measure (EuclideanSpace ℝ (Fin d))} {α₀ : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α₀) (hν' : IsQuasiAhlforsMeasure ν' α₀)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) (hx' : x' ∈ ν'.support)
    {s K₁ L₂ : ℝ} (hs : 0 < s) (hK₁ : 0 < K₁) (hL₂ : 0 < L₂)
    (hball : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal K₁ * μ (Metric.ball x (s * r)) ≤ μ' (Metric.ball x' r) ∧
      ν' (Metric.ball x' r) ≤ ENNReal.ofReal L₂ * ν (Metric.ball x (s * r)))
    {γ : ℝ} (hγ : 0 ≤ γ) (hle : relUpperDim μ ν x ≤ ENNReal.ofReal γ) :
    relUpperDim μ' ν' x' ≤ ENNReal.ofReal γ := by
  rw [relUpperDim_le_ofReal_iff hν' hx' hγ]
  intro γ' hγγ'
  let γ'' : ℝ := (γ + γ') / 2
  have hγγ'' : γ < γ'' := by dsimp [γ'']; linarith
  have hγ''γ' : γ'' < γ' := by dsimp [γ'']; linarith
  have hγ'_pos : 0 < γ' := hγ.trans_lt hγγ'
  have ht := tendsto_mul_nhdsWithin_Ioi hs
  have hev_rpow := ht.eventually ((relUpperDim_le_ofReal_iff hν hx hγ).mp hle γ'' hγγ'')
  have hsmall := ht.eventually (eventually_mul_ball_rpow_le_one hν
    (div_pos (Real.rpow_pos_of_pos hL₂ γ') hK₁) (sub_pos.mpr hγ''γ') x)
  have hpos1 := ht.eventually (eventually_ball_pos_lt_one hν hx)
  filter_upwards [hball, hev_rpow, hsmall, hpos1] with
    r ⟨hμ_lo, hν'_hi⟩ hcmp htiny ⟨hν0, hν1⟩
  have hν_top : ν (Metric.ball x (s * r)) ≠ ⊤ := (hν1.trans ENNReal.one_lt_top).ne
  have hsplit : (ν (Metric.ball x (s * r))) ^ γ' =
      (ν (Metric.ball x (s * r))) ^ (γ' - γ'') * (ν (Metric.ball x (s * r))) ^ γ'' := by
    conv_lhs => rw [show γ' = (γ' - γ'') + γ'' by ring]
    exact ENNReal.rpow_add (γ' - γ'') γ'' hν0.ne' hν_top
  have hpow : (ν' (Metric.ball x' r)) ^ γ' ≤
      ENNReal.ofReal (L₂ ^ γ') * (ν (Metric.ball x (s * r))) ^ γ' := by
    calc (ν' (Metric.ball x' r)) ^ γ'
        ≤ (ENNReal.ofReal L₂ * ν (Metric.ball x (s * r))) ^ γ' :=
          ENNReal.rpow_le_rpow hν'_hi hγ'_pos.le
      _ = ENNReal.ofReal (L₂ ^ γ') * (ν (Metric.ball x (s * r))) ^ γ' := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hγ'_pos.le, ENNReal.ofReal_rpow_of_pos hL₂]
  have hcoeff_le : ENNReal.ofReal (L₂ ^ γ') * (ν (Metric.ball x (s * r))) ^ (γ' - γ'') ≤
      ENNReal.ofReal K₁ := by
    have hmul := mul_le_mul' (le_rfl : ENNReal.ofReal K₁ ≤ _) htiny
    rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hK₁.le,
      mul_div_cancel₀ _ hK₁.ne'] at hmul
    exact hmul
  calc (ν' (Metric.ball x' r)) ^ γ'
      ≤ ENNReal.ofReal (L₂ ^ γ') *
          ((ν (Metric.ball x (s * r))) ^ (γ' - γ'') *
            (ν (Metric.ball x (s * r))) ^ γ'') := by
        rwa [← hsplit]
    _ = (ENNReal.ofReal (L₂ ^ γ') * (ν (Metric.ball x (s * r))) ^ (γ' - γ'')) *
          (ν (Metric.ball x (s * r))) ^ γ'' := by ring
    _ ≤ ENNReal.ofReal K₁ * μ (Metric.ball x (s * r)) := mul_le_mul' hcoeff_le hcmp
    _ ≤ μ' (Metric.ball x' r) := hμ_lo

private lemma le_relLowerDim_of_ball_equiv {d : ℕ}
    {μ ν μ' ν' : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] {α₀ : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α₀) (hν' : IsQuasiAhlforsMeasure ν' α₀)
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) (hx' : x' ∈ ν'.support)
    {s K₂ L₁ : ℝ} (hs : 0 < s) (hK₂ : 0 < K₂) (hL₁ : 0 < L₁)
    (hball : ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ' (Metric.ball x' r) ≤ ENNReal.ofReal K₂ * μ (Metric.ball x (s * r)) ∧
      ENNReal.ofReal L₁ * ν (Metric.ball x (s * r)) ≤ ν' (Metric.ball x' r))
    {γ : ℝ} (hγ : 0 ≤ γ) (hle : ENNReal.ofReal γ ≤ relLowerDim μ ν x) :
    ENNReal.ofReal γ ≤ relLowerDim μ' ν' x' := by
  rw [ofReal_le_relLowerDim_iff hν' hx' hγ]
  intro γ' hγ'γ
  rcases lt_or_ge γ' 0 with hneg | hnn
  · filter_upwards [eventually_ball_pos_lt_one hν' hx'] with r ⟨_, h1⟩
    have hpow : (1 : ℝ≥0∞) ≤ (ν' (Metric.ball x' r)) ^ γ' := by
      simpa [ENNReal.rpow_neg] using
        ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h1.le (neg_nonneg.mpr hneg.le))
    exact (prob_le_one : μ' _ ≤ 1).trans hpow
  · let γ'' : ℝ := (γ' + γ) / 2
    have hγ'γ'' : γ' < γ'' := by dsimp [γ'']; linarith
    have hγ''γ : γ'' < γ := by dsimp [γ'']; linarith
    have ht := tendsto_mul_nhdsWithin_Ioi hs
    have hev_rpow := ht.eventually ((ofReal_le_relLowerDim_iff hν hx hγ).mp hle γ'' hγ''γ)
    have hsmall := ht.eventually (eventually_mul_ball_rpow_le_one hν
      (div_pos hK₂ (Real.rpow_pos_of_pos hL₁ γ')) (sub_pos.mpr hγ'γ'') x)
    have hpos1 := ht.eventually (eventually_ball_pos_lt_one hν hx)
    filter_upwards [hball, hev_rpow, hsmall, hpos1] with
      r ⟨hμ'_hi, hν_lo⟩ hcmp htiny ⟨hν0, hν1⟩
    have hν_top : ν (Metric.ball x (s * r)) ≠ ⊤ := (hν1.trans ENNReal.one_lt_top).ne
    have hsplit : (ν (Metric.ball x (s * r))) ^ γ'' =
        (ν (Metric.ball x (s * r))) ^ (γ'' - γ') * (ν (Metric.ball x (s * r))) ^ γ' := by
      conv_lhs => rw [show γ'' = (γ'' - γ') + γ' by ring]
      exact ENNReal.rpow_add (γ'' - γ') γ' hν0.ne' hν_top
    have hcoeff_le : ENNReal.ofReal K₂ * (ν (Metric.ball x (s * r))) ^ (γ'' - γ') ≤
        ENNReal.ofReal (L₁ ^ γ') := by
      have hL_pos : 0 < L₁ ^ γ' := Real.rpow_pos_of_pos hL₁ γ'
      have hmul := mul_le_mul' (le_rfl : ENNReal.ofReal (L₁ ^ γ') ≤ _) htiny
      rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hL_pos.le,
        mul_div_cancel₀ _ hL_pos.ne'] at hmul
      exact hmul
    have hpow : ENNReal.ofReal (L₁ ^ γ') * (ν (Metric.ball x (s * r))) ^ γ' ≤
        (ν' (Metric.ball x' r)) ^ γ' := by
      calc ENNReal.ofReal (L₁ ^ γ') * (ν (Metric.ball x (s * r))) ^ γ'
          = (ENNReal.ofReal L₁ * ν (Metric.ball x (s * r))) ^ γ' := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hnn, ENNReal.ofReal_rpow_of_pos hL₁]
        _ ≤ (ν' (Metric.ball x' r)) ^ γ' := ENNReal.rpow_le_rpow hν_lo hnn
    calc μ' (Metric.ball x' r)
        ≤ ENNReal.ofReal K₂ * μ (Metric.ball x (s * r)) := hμ'_hi
      _ ≤ ENNReal.ofReal K₂ * (ν (Metric.ball x (s * r))) ^ γ'' := mul_le_mul' le_rfl hcmp
      _ = (ENNReal.ofReal K₂ * (ν (Metric.ball x (s * r))) ^ (γ'' - γ')) *
            (ν (Metric.ball x (s * r))) ^ γ' := by rw [hsplit]; ring
      _ ≤ ENNReal.ofReal (L₁ ^ γ') * (ν (Metric.ball x (s * r))) ^ γ' :=
        mul_le_mul' hcoeff_le le_rfl
      _ ≤ (ν' (Metric.ball x' r)) ^ γ' := hpow

private lemma ennreal_eq_of_le_ofReal_iff {a b : ℝ≥0∞}
    (h : ∀ γ : ℝ, 0 ≤ γ → (a ≤ ENNReal.ofReal γ ↔ b ≤ ENNReal.ofReal γ)) : a = b := by
  have hle : ∀ x y : ℝ≥0∞, (∀ γ : ℝ, 0 ≤ γ → (y ≤ ENNReal.ofReal γ → x ≤ ENNReal.ofReal γ)) →
      x ≤ y := fun x y himp ↦ by
    rcases eq_or_ne y ⊤ with rfl | hy
    · exact le_top
    · rw [← ENNReal.ofReal_toReal hy]
      exact himp y.toReal ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hy])
  exact le_antisymm (hle a b fun γ hγ ↦ (h γ hγ).mpr) (hle b a fun γ hγ ↦ (h γ hγ).mp)

private lemma ennreal_eq_of_ofReal_le_iff {a b : ℝ≥0∞}
    (h : ∀ γ : ℝ, 0 ≤ γ → (ENNReal.ofReal γ ≤ a ↔ ENNReal.ofReal γ ≤ b)) : a = b := by
  have hle : ∀ x y : ℝ≥0∞, (∀ γ : ℝ, 0 ≤ γ → (ENNReal.ofReal γ ≤ x → ENNReal.ofReal γ ≤ y)) →
      x ≤ y := fun x y himp ↦ by
    rcases eq_or_ne x ⊤ with rfl | hx
    · by_contra hlt; push Not at hlt
      have hy_top : y ≠ ⊤ := hlt.ne_top
      have h1 := himp (y.toReal + 1) (by positivity) le_top
      rw [← ENNReal.ofReal_toReal hy_top, ENNReal.ofReal_le_ofReal_iff (by positivity),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at h1
      linarith
    · rw [← ENNReal.ofReal_toReal hx]
      exact himp x.toReal ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hx])
  exact le_antisymm (hle a b fun γ hγ ↦ (h γ hγ).mp) (hle b a fun γ hγ ↦ (h γ hγ).mpr)

private lemma mixedBallWeight_const_support_eq' {d k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (q : EuclideanSpace ℝ (Fin k)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support)
    {r : ℝ} (hr : 0 < r) :
    mixedBallWeight (fun _ : Fin k ↦ ν) ν q (1 - ∑ j : Fin k, q.ofLp j) x r =
      ν (Metric.ball x r) := by
  have hν0 : ν (Metric.ball x r) ≠ 0 := (measure_ball_pos_of_mem_support hx hr).ne'
  have hνtop : ν (Metric.ball x r) ≠ ⊤ := (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  have hprod : (∏ j : Fin k, (ν (Metric.ball x r)) ^ (q.ofLp j)) =
      (ν (Metric.ball x r)) ^ (∑ j : Fin k, q.ofLp j) := by
    classical
    suffices ∀ s : Finset (Fin k),
        (∏ j ∈ s, (ν (Metric.ball x r)) ^ (q.ofLp j)) =
          (ν (Metric.ball x r)) ^ (∑ j ∈ s, q.ofLp j) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.rpow_add _ _ hν0 hνtop]
  rw [mixedBallWeight_def, hprod, ← ENNReal.rpow_add _ _ hν0 hνtop, add_sub_cancel,
    ENNReal.rpow_one]

private lemma one_le_mixedHausdorffMeasure_const_support' {d k : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (q : EuclideanSpace ℝ (Fin k)) :
    1 ≤ mixedHausdorffMeasure (fun _ : Fin k ↦ ν) ν q (1 - ∑ j : Fin k, q.ofLp j) ν.support := by
  have hsup1 : ν ν.support = 1 := by
    have hsplit : ν = ν.restrict ν.support + ν.restrict ν.supportᶜ :=
      (Measure.restrict_add_restrict_compl Measure.isClosed_support.measurableSet).symm
    have huniv : ν ν.support + ν ν.supportᶜ = 1 := by
      have h1 : ν univ = 1 := measure_univ
      conv_lhs at h1 => rw [hsplit]
      simpa using h1
    rwa [Measure.measure_compl_support, add_zero] at huniv
  have hpre : 1 ≤ mixedHausdorffPre (fun _ : Fin k ↦ ν) ν q
      (1 - ∑ j : Fin k, q.ofLp j) ν.support := by
    refine le_trans (le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_)
      (mixedHausdorffPreAux_le_mixedHausdorffPre _ ν q _ zero_lt_one ν.support)
    have : Countable ↥S := S.to_countable
    have hcov : ν.support ⊆ ⋃ i : ↥S, Metric.ball (x i.1) (r i.1) := fun z hz ↦
      let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hc.2 hz); mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
    calc (1 : ℝ≥0∞) = ν ν.support := hsup1.symm
      _ ≤ ν (⋃ i : ↥S, Metric.ball (x i.1) (r i.1)) := measure_mono hcov
      _ ≤ ∑' i : ↥S, ν (Metric.ball (x i.1) (r i.1)) := measure_iUnion_le _
      _ = ∑' i : ↥S, mixedBallWeight (fun _ : Fin k ↦ ν) ν q (1 - ∑ j : Fin k, q.ofLp j)
            (x i.1) (r i.1) :=
          tsum_congr fun i ↦
            (mixedBallWeight_const_support_eq' ν q (hc.1 i.1 i.2).1 (hc.1 i.1 i.2).2.1).symm
  exact hpre.trans (mixedHausdorffPre_le_mixedHausdorffMeasure _ ν q _ ν.support)

/-! ### Pointwise Relative Local-Dimension and Level-Set Invariance -/

section LocalDimInvariance

/-- Invariance of `relUpperDim` under projections bi-Lipschitz on `jointSupport μ ν`. -/
theorem relUpperDim_proj_eq {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {α₀ : ℝ} (hν_qa : IsQuasiAhlforsMeasure ν α₀)
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ commonSupport μ ν) (j : Fin k) :
    relUpperDim (projMeasure P (μ j)) (projMeasure P ν) (P x) = relUpperDim (μ j) ν x := by
  have hν_sub : ν.support ⊆ jointSupport μ ν := fun _ h ↦ Or.inr h
  have hμ_sub : (μ j).support ⊆ jointSupport μ ν :=
    fun _ h ↦ Or.inl (mem_vectorSupport_iff.mpr ⟨j, h⟩)
  have hνP_qa : IsQuasiAhlforsMeasure (projMeasure P ν) α₀ :=
    isQuasiAhlforsMeasure_projMeasure_of_bilipschitz P hν_qa hc
      fun a ha b hb ↦ hbilip a (Or.inr ha) b (Or.inr hb)
  have hx_sup := mem_commonSupport_iff.mp hx
  have hxPν : P x ∈ (projMeasure P ν).support := by
    rw [support_projMeasure_eq_image_support_of_bilipschitz P ν hc
      fun a ha b hb ↦ hbilip a (Or.inr ha) b (Or.inr hb)]
    exact mem_image_of_mem P hx_sup.2
  obtain ⟨_, L₂, δ₁, _, hL₂, hδ₁, hν_bd1⟩ :=
    projMeasure_ball_equiv_of_isDoublingMeasure hP hν_dbl hν_sub hc zero_lt_one hbilip
  obtain ⟨L₁, _, δ₂, hL₁, _, hδ₂, hν_bdc⟩ :=
    projMeasure_ball_equiv_of_isDoublingMeasure hP hν_dbl hν_sub hc hc hbilip
  have mk_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ := fun δ hδ ↦
    eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun r hr hr0 ↦ ⟨hr0, by rwa [Real.dist_eq, sub_zero, abs_of_pos hr0] at hr⟩⟩
  have hev_fwd : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal 1 * μ j (Metric.ball x (1 * r)) ≤
        projMeasure P (μ j) (Metric.ball (P x) r) ∧
      projMeasure P ν (Metric.ball (P x) r) ≤
        ENNReal.ofReal L₂ * ν (Metric.ball x (1 * r)) := by
    filter_upwards [mk_ev δ₁ hδ₁] with r ⟨hr0, hrδ⟩
    refine ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_one, one_mul, one_mul]
      exact measure_ball_le_projMeasure_ball hP (μ j) x r
    · rw [one_mul]
      simpa only [one_mul] using (hν_bd1 x hx_sup.2 r hr0 hrδ).2
  have hev_bwd : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal 1 * projMeasure P (μ j) (Metric.ball (P x) (c * r)) ≤
        μ j (Metric.ball x r) ∧
      ν (Metric.ball x r) ≤
        ENNReal.ofReal L₁⁻¹ * projMeasure P ν (Metric.ball (P x) (c * r)) := by
    filter_upwards [mk_ev δ₂ hδ₂] with r ⟨hr0, hrδ⟩
    refine ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_one, one_mul]
      exact projMeasure_ball_le_of_bilipschitz P (μ j) hμ_sub hc hbilip
        (hμ_sub (hx_sup.1 j)) r
    · calc ν (Metric.ball x r)
          = ENNReal.ofReal L₁⁻¹ * (ENNReal.ofReal L₁ * ν (Metric.ball x r)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL₁.le),
              inv_mul_cancel₀ hL₁.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal L₁⁻¹ * projMeasure P ν (Metric.ball (P x) (c * r)) :=
            mul_le_mul' le_rfl (hν_bdc x hx_sup.2 r hr0 hrδ).1
  refine ennreal_eq_of_le_ofReal_iff fun γ hγ ↦ ⟨?_, ?_⟩
  · exact relUpperDim_le_of_ball_equiv hνP_qa hν_qa hxPν hx_sup.2 hc zero_lt_one
      (inv_pos.mpr hL₁) hev_bwd hγ
  · exact relUpperDim_le_of_ball_equiv hν_qa hνP_qa hx_sup.2 hxPν zero_lt_one zero_lt_one
      hL₂ hev_fwd hγ

/-- Invariance of `relLowerDim` under projections bi-Lipschitz on `jointSupport μ ν`. -/
theorem relLowerDim_proj_eq {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν_qa : IsQuasiAhlforsMeasure ν α₀)
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ commonSupport μ ν) (j : Fin k) :
    relLowerDim (projMeasure P (μ j)) (projMeasure P ν) (P x) = relLowerDim (μ j) ν x := by
  have hν_sub : ν.support ⊆ jointSupport μ ν := fun _ h ↦ Or.inr h
  have hμ_sub : (μ j).support ⊆ jointSupport μ ν :=
    fun _ h ↦ Or.inl (mem_vectorSupport_iff.mpr ⟨j, h⟩)
  have hνP_qa : IsQuasiAhlforsMeasure (projMeasure P ν) α₀ :=
    isQuasiAhlforsMeasure_projMeasure_of_bilipschitz P hν_qa hc
      fun a ha b hb ↦ hbilip a (Or.inr ha) b (Or.inr hb)
  have hx_sup := mem_commonSupport_iff.mp hx
  have hxPν : P x ∈ (projMeasure P ν).support := by
    rw [support_projMeasure_eq_image_support_of_bilipschitz P ν hc
      fun a ha b hb ↦ hbilip a (Or.inr ha) b (Or.inr hb)]
    exact mem_image_of_mem P hx_sup.2
  obtain ⟨_, L₂, δ₁, _, hL₂, hδ₁, hν_bd1⟩ :=
    projMeasure_ball_equiv_of_isDoublingMeasure hP hν_dbl hν_sub hc zero_lt_one hbilip
  obtain ⟨L₁, _, δ₂, hL₁, _, hδ₂, hν_bdc⟩ :=
    projMeasure_ball_equiv_of_isDoublingMeasure hP hν_dbl hν_sub hc hc hbilip
  have mk_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ := fun δ hδ ↦
    eventually_nhdsWithin_iff.mpr <| Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun r hr hr0 ↦ ⟨hr0, by rwa [Real.dist_eq, sub_zero, abs_of_pos hr0] at hr⟩⟩
  have hev_fwd : ∀ᶠ r : ℝ in 𝓝[>] 0,
      projMeasure P (μ j) (Metric.ball (P x) r) ≤
        ENNReal.ofReal 1 * μ j (Metric.ball x (c⁻¹ * r)) ∧
      ENNReal.ofReal L₁ * ν (Metric.ball x (c⁻¹ * r)) ≤
        projMeasure P ν (Metric.ball (P x) r) := by
    filter_upwards [(tendsto_mul_nhdsWithin_Ioi (inv_pos.mpr hc)).eventually
      (mk_ev δ₂ hδ₂)] with r ⟨hcr0, hcrδ⟩
    refine ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_one, one_mul]
      conv_lhs => rw [← mul_inv_cancel_left₀ hc.ne' r]
      exact projMeasure_ball_le_of_bilipschitz P (μ j) hμ_sub hc hbilip
        (hμ_sub (hx_sup.1 j)) (c⁻¹ * r)
    · have h1 := (hν_bdc x hx_sup.2 (c⁻¹ * r) hcr0 hcrδ).1
      rwa [mul_inv_cancel_left₀ hc.ne' r] at h1
  have hev_bwd : ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ j (Metric.ball x r) ≤
        ENNReal.ofReal 1 * projMeasure P (μ j) (Metric.ball (P x) (1 * r)) ∧
      ENNReal.ofReal L₂⁻¹ * projMeasure P ν (Metric.ball (P x) (1 * r)) ≤
        ν (Metric.ball x r) := by
    filter_upwards [mk_ev δ₁ hδ₁] with r ⟨hr0, hrδ⟩
    refine ⟨?_, ?_⟩
    · rw [ENNReal.ofReal_one, one_mul, one_mul]
      exact measure_ball_le_projMeasure_ball hP (μ j) x r
    · calc ENNReal.ofReal L₂⁻¹ * projMeasure P ν (Metric.ball (P x) (1 * r))
          ≤ ENNReal.ofReal L₂⁻¹ * (ENNReal.ofReal L₂ * ν (Metric.ball x r)) :=
            mul_le_mul' le_rfl (hν_bd1 x hx_sup.2 r hr0 hrδ).2
        _ = ν (Metric.ball x r) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL₂.le),
              inv_mul_cancel₀ hL₂.ne', ENNReal.ofReal_one, one_mul]
  refine ennreal_eq_of_ofReal_le_iff fun γ hγ ↦ ⟨?_, ?_⟩
  · exact le_relLowerDim_of_ball_equiv hνP_qa hν_qa hxPν hx_sup.2 zero_lt_one zero_lt_one
      (inv_pos.mpr hL₂) hev_bwd hγ
  · exact le_relLowerDim_of_ball_equiv hν_qa hνP_qa hx_sup.2 hxPν (inv_pos.mpr hc) zero_lt_one
      hL₁ hev_fwd hγ

/-- Exact level-set image identity
$E_{\xi_P}(\gamma) = P(E_\xi(\gamma))$ under projections bi-Lipschitz on `jointSupport μ ν`. -/
theorem exactLevelSet_proj_eq {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν_qa : IsQuasiAhlforsMeasure ν α₀)
    (hν_dbl : IsDoublingMeasure ν) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    (γ : EuclideanSpace ℝ (Fin k)) :
    exactLevelSet (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) γ =
      P '' exactLevelSet μ ν γ := by
  have hcs := commonSupport_projMeasure_eq_image_of_bilipschitz P μ ν hc hbilip
  ext y; constructor
  · intro hy
    obtain ⟨hy_cs, hdim⟩ := mem_exactLevelSet_iff.mp hy
    rw [hcs] at hy_cs
    obtain ⟨x, hx_cs, rfl⟩ := hy_cs
    refine ⟨x, mem_exactLevelSet_iff.mpr ⟨hx_cs, fun j ↦ ?_⟩, rfl⟩
    rw [← relLowerDim_proj_eq hP μ ν hν_qa hν_dbl hc hbilip hx_cs j,
      ← relUpperDim_proj_eq hP μ ν hν_qa hν_dbl hc hbilip hx_cs j]
    exact hdim j
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx_cs, hdim⟩ := mem_exactLevelSet_iff.mp hx
    refine mem_exactLevelSet_iff.mpr ⟨hcs ▸ mem_image_of_mem P hx_cs, fun j ↦ ?_⟩
    rw [relLowerDim_proj_eq hP μ ν hν_qa hν_dbl hc hbilip hx_cs j,
      relUpperDim_proj_eq hP μ ν hν_qa hν_dbl hc hbilip hx_cs j]
    exact hdim j

end LocalDimInvariance

/-! ### Repaired Theorem 5.2 and Grassmannian Almost-Everywhere Results -/

section ProjectedFormalismAndGrassmannian

/-- Nonpositive-exponent lower bound: whenever $q \le 0$ coordinatewise and $\nu$ is a
quasi-Ahlfors probability measure, $1 \le B_\xi(q)$ holds on `jointSupport μ ν`. -/
theorem one_le_mixedPackingDim_of_nonpos {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0) :
    (1 : EReal) ≤ mixedPackingDim μ ν q (jointSupport μ ν) := by
  calc (1 : EReal) = mixedPackingDim μ ν 0 ν.support := (mixedPackingDim_zero_support μ ν hν).symm
    _ ≤ mixedPackingDim μ ν 0 (jointSupport μ ν) :=
        mixedPackingDim_mono_set μ ν 0 fun _ hx ↦ Or.inr hx
    _ ≤ mixedPackingDim μ ν q (jointSupport μ ν) :=
        mixedPackingDim_anti_q μ ν hq (jointSupport μ ν)

/-- Corollary of `one_le_mixedPackingDim_of_nonpos`: $B_\xi(q) < 1$ is unsatisfiable for
$q \le 0$. -/
theorem not_mixedPackingDim_lt_one_of_nonpos {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν : IsQuasiAhlforsMeasure ν α₀)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ j, q.ofLp j ≤ 0) :
    ¬ (mixedPackingDim μ ν q (jointSupport μ ν) < 1) :=
  fun hlt ↦ hlt.not_ge (one_le_mixedPackingDim_of_nonpos μ ν hν hq)

/-- **Repaired projected mixed multifractal formalism**: if
$P \in \mathrm{Gr}_m(\mathbb{R}^d)$ is bi-Lipschitz on `jointSupport μ ν`,
`vectorSupport μ ⊆ ν.support`, $\nu$ is doubling and quasi-Ahlfors, and $(H_1), (H_3)$ hold at
$q$, then both the projected and unprojected formalism dimensions equal
$B_\xi^*(-\nabla B_\xi(q))$. -/
theorem mixedMultifractalFormalism_proj_of_bilipschitz {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν_qa : IsQuasiAhlforsMeasure ν α₀)
    (hν_dbl : IsDoublingMeasure ν) (hsub : vectorSupport μ ⊆ ν.support)
    {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    (hpos : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν)) :
    let μ_P := fun j ↦ projMeasure P (μ j)
    let ν_P := projMeasure P ν
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    nuHausdorffDim ν_P (exactLevelSet μ_P ν_P α) = nuPackingDim ν_P (exactLevelSet μ_P ν_P α) ∧
    nuPackingDim ν_P (exactLevelSet μ_P ν_P α) = nuHausdorffDim ν (exactLevelSet μ ν α) ∧
    nuHausdorffDim ν (exactLevelSet μ ν α) = nuPackingDim ν (exactLevelSet μ ν α) ∧
    nuPackingDim ν (exactLevelSet μ ν α) =
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α := by
  intro μ_P ν_P α
  have hν_bilip : ∀ x ∈ ν.support, ∀ y ∈ ν.support, c * dist x y ≤ dist (P x) (P y) :=
    fun x hx y hy ↦ hbilip x (Or.inr hx) y (Or.inr hy)
  have hform := mixedMultifractalFormalism_of_subset_support μ ν hν_qa hsub hfin hdif hpos
  have hexact_eq : exactLevelSet μ_P ν_P α = P '' exactLevelSet μ ν α :=
    exactLevelSet_proj_eq hP μ ν hν_qa hν_dbl hc hbilip α
  have hexact_sub : exactLevelSet μ ν α ⊆ ν.support := fun x hx ↦
    (mem_commonSupport_iff.mp (mem_exactLevelSet_iff.mp hx).1).2
  have hH_inv : nuHausdorffDim ν_P (exactLevelSet μ_P ν_P α) =
      nuHausdorffDim ν (exactLevelSet μ ν α) := by
    rw [hexact_eq]; exact nuHausdorffDim_proj_eq hP ν hν_dbl hc hν_bilip hexact_sub
  have hP_inv : nuPackingDim ν_P (exactLevelSet μ_P ν_P α) =
      nuPackingDim ν (exactLevelSet μ ν α) := by
    rw [hexact_eq]; exact nuPackingDim_proj_eq hP ν hν_dbl hc hν_bilip hexact_sub
  exact ⟨hH_inv.trans (hform.1.symm.trans hP_inv.symm), hP_inv.trans hform.1, hform.1.symm,
    hform.1.trans hform.2⟩

/-- Invariance of the Legendre conjugate `legendreConj` of `mixedPackingDim` under orthogonal
projections bi-Lipschitz on `jointSupport μ ν` for $E \subseteq \mathrm{commonSupport}(\mu, \nu)$.
-/
theorem legendreConj_proj_eq {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ_dbl : ∀ j, IsDoublingMeasure (μ j)) (hν_dbl : IsDoublingMeasure ν)
    {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : E ⊆ commonSupport μ ν)
    (α : EuclideanSpace ℝ (Fin k)) :
    legendreConj
      (fun p ↦ mixedPackingDim (fun j ↦ projMeasure P (μ j)) (projMeasure P ν) p (P '' E)) α =
      legendreConj (fun p ↦ mixedPackingDim μ ν p E) α := by
  simp only [legendreConj_def]
  congr 1; funext p
  rw [mixedPackingDim_proj_eq hP μ ν hμ_dbl hν_dbl hc hbilip p hE]

/-- Repaired projected mixed multifractal formalism expressed directly via the projected Legendre
conjugate $B_{\xi_P}^*(-\nabla B_\xi(q))$ when $P \in \mathrm{Gr}_m(\mathbb{R}^d)$ is
bi-Lipschitz on `jointSupport μ ν`. -/
theorem mixedMultifractalFormalism_proj_eq_legendre_proj {d k m : ℕ}
    {P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure ν] {α₀ : ℝ} (hν_qa : IsQuasiAhlforsMeasure ν α₀)
    (hμ_dbl : ∀ j, IsDoublingMeasure (μ j)) (hν_dbl : IsDoublingMeasure ν)
    (hsup : ∀ j, (μ j).support = ν.support) {c : ℝ} (hc : 0 < c)
    (hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, c * dist x y ≤ dist (P x) (P y))
    {q : EuclideanSpace ℝ (Fin k)}
    (hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥)
    (hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q)
    (hpos : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν)) :
    let μ_P := fun j ↦ projMeasure P (μ j)
    let ν_P := projMeasure P ν
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    nuHausdorffDim ν_P (exactLevelSet μ_P ν_P α) =
      legendreConj (fun p ↦ mixedPackingDim μ_P ν_P p (jointSupport μ_P ν_P)) α ∧
    nuPackingDim ν_P (exactLevelSet μ_P ν_P α) =
      legendreConj (fun p ↦ mixedPackingDim μ_P ν_P p (jointSupport μ_P ν_P)) α := by
  intro μ_P ν_P α
  have hform :=
    mixedMultifractalFormalism_proj_of_bilipschitz hP μ ν hν_qa hν_dbl
      (fun x hx ↦ let ⟨j, hj⟩ := mem_vectorSupport_iff.mp hx; (hsup j) ▸ hj) hc hbilip hfin
      hdif hpos
  have hcs_sub : jointSupport μ ν ⊆ commonSupport μ ν := by
    intro x hx
    simp only [mem_commonSupport_iff, mem_jointSupport_iff, mem_vectorSupport_iff] at hx ⊢
    rcases hx with ⟨j, hxj⟩ | hxν
    · have hxν : x ∈ ν.support := (hsup j) ▸ hxj
      exact ⟨fun i ↦ (hsup i).symm ▸ hxν, hxν⟩
    · exact ⟨fun i ↦ (hsup i).symm ▸ hxν, hxν⟩
  have hleg_eq :
      legendreConj (fun p ↦ mixedPackingDim μ_P ν_P p (jointSupport μ_P ν_P)) α =
        legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α := by
    rw [jointSupport_projMeasure_eq_image_of_bilipschitz P μ ν hc hbilip]
    exact legendreConj_proj_eq hP μ ν hμ_dbl hν_dbl hc hbilip hcs_sub α
  have hP_leg : nuPackingDim ν_P (exactLevelSet μ_P ν_P α) =
      legendreConj (fun p ↦ mixedPackingDim μ_P ν_P p (jointSupport μ_P ν_P)) α :=
    (hform.2.1.trans (hform.2.2.1.trans hform.2.2.2)).trans hleg_eq.symm
  exact ⟨hform.1.trans hP_leg, hP_leg⟩

/-- Concrete planar benchmark witness for `mixedMultifractalFormalism_proj_of_bilipschitz`:
Lebesgue measure on $[-1/2, 1/2]$ embedded on the $x$-axis in $\mathbb{R}^2$ and projected
bi-Lipschitzly ($c = 1$) along `planarHorizontalProj`. -/
theorem proj_formalism_witness_planar (k : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    let emb : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x ↦ x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        map_add' := fun x y ↦ by simp [add_smul]
        map_smul' := fun r x ↦ by simp [smul_smul]
        norm_map' := fun x ↦ by
          change ‖x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = ‖x‖
          have h1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ =
              1 := by simp
          rw [norm_smul, Real.norm_eq_abs, h1, mul_one, EuclideanSpace.norm_eq]
          simp [Real.sqrt_sq_eq_abs] }
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := ν₀.map emb.toContinuousLinearMap
    let μ : Fin k → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ν
    let P := MeasureTheory.planarHorizontalProj
    let μ_P := fun j ↦ projMeasure P (μ j)
    let ν_P := projMeasure P ν
    let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
    IsAhlforsMeasure ν 1 ∧ IsDoublingMeasure ν ∧
      P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν, 1 * dist x y ≤ dist (P x) (P y)) ∧
      nuHausdorffDim ν_P (exactLevelSet μ_P ν_P α) = 1 ∧
      nuPackingDim ν_P (exactLevelSet μ_P ν_P α) = 1 ∧
      legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α = 1 := by
  let emb : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by simp [smul_smul]
      norm_map' := fun x ↦ by
        change ‖x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = ‖x‖
        have h1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ =
            1 := by simp
        rw [norm_smul, Real.norm_eq_abs, h1, mul_one, EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs] }
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := ν₀.map emb.toContinuousLinearMap
  let μ : Fin k → Measure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ ν
  let P := MeasureTheory.planarHorizontalProj
  let μ_P := fun j ↦ projMeasure P (μ j)
  let ν_P := projMeasure P ν
  let α := -gradient (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q
  have hprob_ν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl_ν₀ : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      emb.toContinuousLinearMap.continuous.measurable.aemeasurable).mpr inferInstance
  have hsup_sub : ν.support ⊆ Set.range emb := by
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y.ofLp 1
    have hrange : Set.range emb = f ⁻¹' {0} := by
      ext y; simp only [mem_range, mem_preimage, mem_singleton_iff, f]
      constructor
      · rintro ⟨x, rfl⟩
        change (x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0
        simp
      · intro hy
        refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ y.ofLp 0), ?_⟩
        apply WithLp.ofLp_injective 2; ext i
        change (y.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp i = y.ofLp i
        fin_cases i <;> simp [hy]
    have hcl : IsClosed (Set.range emb) := by
      rw [hrange]; exact isClosed_singleton.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
    intro y hy; by_contra hnot
    have h0 : ν (Set.range emb)ᶜ = 0 := by
      change ν₀.map emb (Set.range emb)ᶜ = 0
      rw [Measure.map_apply emb.continuous.measurable hcl.isOpen_compl.measurableSet]
      simp
    exact ((Measure.mem_support_iff_forall y).mp hy _ (hcl.isOpen_compl.mem_nhds hnot)).ne' h0
  have hahl_ν : IsAhlforsMeasure ν 1 := by
    have hqa : IsQuasiAhlforsMeasure ν 1 := by
      obtain ⟨_, M₀, hM₀, δ₀, hδ₀, hbd₀⟩ := hahl_ν₀.1
      refine ⟨zero_lt_one, M₀, hM₀, δ₀, hδ₀, fun U hU ↦ ?_⟩
      have hdiam_pre : Metric.ediam (emb ⁻¹' closure U) ≤ Metric.ediam U := by
        rw [← Metric.ediam_closure (s := U)]
        exact Metric.ediam_le fun x hx y hy ↦
          (emb.edist_map x y) ▸ Metric.edist_le_ediam_of_mem hx hy
      have hmap : ν (closure U) = ν₀ (emb ⁻¹' closure U) := by
        change ν₀.map emb (closure U) = _
        exact Measure.map_apply emb.continuous.measurable isClosed_closure.measurableSet
      calc ν U ≤ ν (closure U) := measure_mono subset_closure
        _ = ν₀ (emb ⁻¹' closure U) := hmap
        _ ≤ ENNReal.ofReal M₀ * (Metric.ediam (emb ⁻¹' closure U)) ^ (1 : ℝ) :=
            hbd₀ _ (hdiam_pre.trans_lt hU)
        _ ≤ ENNReal.ofReal M₀ * (Metric.ediam U) ^ (1 : ℝ) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hdiam_pre zero_le_one)
    obtain ⟨_, c₀, hc₀, δ₀, hδ₀, hlow₀⟩ := hahl_ν₀
    refine ⟨hqa, c₀, hc₀, δ₀, hδ₀, fun y hy r hr hrδ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsup_sub hy
    have hxν₀ : x ∈ ν₀.support := by
      rw [Measure.mem_support_iff_forall]
      intro U hUx
      obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hUx
      obtain ⟨ε, hε, hball_V⟩ := Metric.isOpen_iff.mp hVopen x hxV
      have hball_pos : 0 < ν (Metric.ball (emb x) ε) :=
        (Measure.mem_support_iff_forall (emb x)).mp hy _ (Metric.ball_mem_nhds _ hε)
      have hmap_ball : ν (Metric.ball (emb x) ε) = ν₀ (Metric.ball x ε) := by
        change ν₀.map emb (Metric.ball (emb x) ε) = _
        rw [Measure.map_apply emb.continuous.measurable measurableSet_ball]
        congr 1; ext z; simp only [mem_preimage, Metric.mem_ball]; rw [emb.dist_map]
      exact pos_iff_ne_zero.mpr fun hU0 ↦
        hball_pos.ne' (hmap_ball ▸ measure_mono_null (hball_V.trans hVU) hU0)
    have hpre_ball : emb ⁻¹' Metric.ball (emb x) r = Metric.ball x r := by
      ext z; simp only [mem_preimage, Metric.mem_ball]; rw [emb.dist_map]
    have hmap : ν (Metric.ball (emb x) r) = ν₀ (Metric.ball x r) := by
      change ν₀.map emb (Metric.ball (emb x) r) = _
      rw [Measure.map_apply emb.continuous.measurable measurableSet_ball, hpre_ball]
    exact hmap ▸ hlow₀ x hxν₀ r hr hrδ
  have hν_dbl : IsDoublingMeasure ν := hahl_ν.isDoublingMeasure
  have hP_mem : P ∈ MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 :=
    MeasureTheory.planarHorizontalProj_mem_projectionGrassmannian
  have hP_emb : ∀ x, P (emb x) = emb x := fun x ↦ by
    change MeasureTheory.planarHorizontalProj (emb x) = emb x
    rw [← MeasureTheory.stdCoordProj_two_one_eq_planarHorizontalProj]
    apply WithLp.ofLp_injective 2; ext i
    rw [MeasureTheory.stdCoordProj_apply_ofLp]
    fin_cases i
    · simp
    · change (0 : ℝ) = (x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1
      simp
  have hjoint : jointSupport μ ν = ν.support := by
    ext x; simp [μ, jointSupport_def, vectorSupport_eq_iUnion]
  have hbilip : ∀ x ∈ jointSupport μ ν, ∀ y ∈ jointSupport μ ν,
      1 * dist x y ≤ dist (P x) (P y) := fun x hx y hy ↦ by
    obtain ⟨ax, rfl⟩ := hsup_sub (hjoint ▸ hx)
    obtain ⟨ay, rfl⟩ := hsup_sub (hjoint ▸ hy)
    rw [hP_emb ax, hP_emb ay, one_mul]
  have hdim_eq : ∀ p : EuclideanSpace ℝ (Fin k),
      mixedPackingDim μ ν p (jointSupport μ ν) = ((1 - ∑ j : Fin k, p.ofLp j : ℝ) : EReal) :=
    fun p ↦ by rw [hjoint]; exact mixedPackingDim_const_support ν hahl_ν.1 p
  have htoReal : ∀ p : EuclideanSpace ℝ (Fin k),
      (mixedPackingDim μ ν p (jointSupport μ ν)).toReal = 1 - ∑ j : Fin k, p.ofLp j :=
    fun p ↦ by rw [hdim_eq p, EReal.toReal_coe]
  let g₀ : EuclideanSpace ℝ (Fin k) := -∑ j : Fin k, EuclideanSpace.single j (1 : ℝ)
  have hgrad : HasGradientAt (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) g₀ q := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : EuclideanSpace ℝ (Fin k) ↦
        (mixedPackingDim μ ν (q + h) (jointSupport μ ν)).toReal -
          (mixedPackingDim μ ν q (jointSupport μ ν)).toReal - inner ℝ g₀ h) = 0 := by
      funext h; rw [htoReal (q + h), htoReal q]
      have hinner : inner ℝ g₀ h = -∑ j : Fin k, h.ofLp j := by
        rw [show g₀ = -∑ j : Fin k, EuclideanSpace.single j (1 : ℝ) from rfl, inner_neg_left,
          sum_inner]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.inner_single_left]; simp
      rw [hinner]; simp [Finset.sum_add_distrib]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  have hfin : ∀ᶠ p in 𝓝 q,
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊤ ∧
      mixedPackingDim μ ν p (jointSupport μ ν) ≠ ⊥ :=
    Eventually.of_forall fun p ↦ by rw [hdim_eq p]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hdif : DifferentiableAt ℝ
      (fun p ↦ (mixedPackingDim μ ν p (jointSupport μ ν)).toReal) q := hgrad.differentiableAt
  have hpos : 0 < mixedHausdorffMeasure μ ν q
      (mixedPackingDim μ ν q (jointSupport μ ν)).toReal (jointSupport μ ν) := by
    rw [htoReal q, hjoint]
    exact zero_lt_one.trans_le (one_le_mixedHausdorffMeasure_const_support' ν q)
  have hform := mixedMultifractalFormalism_proj_of_bilipschitz hP_mem μ ν hahl_ν.1 hν_dbl
    (fun _ hx ↦ let ⟨_, hj⟩ := mem_vectorSupport_iff.mp hx; hj) zero_lt_one hbilip hfin hdif
    hpos
  have hα_eq : α = ∑ j : Fin k, EuclideanSpace.single j (1 : ℝ) := by
    dsimp [α]; rw [hgrad.gradient, neg_neg]
  have hexact_eq : exactLevelSet μ ν α = ν.support := by
    ext x; simp only [mem_exactLevelSet_iff, mem_commonSupport_iff, hα_eq]
    refine ⟨fun ⟨⟨_, hxν⟩, _⟩ ↦ hxν, fun hxν ↦ ⟨⟨fun _ ↦ hxν, hxν⟩, fun j ↦ ?_⟩⟩
    have hj_eq : (∑ i : Fin k, EuclideanSpace.single i (1 : ℝ)).ofLp j = 1 := by
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hj_eq, ENNReal.ofReal_one]
    exact ⟨relLowerDim_self hahl_ν.1 hxν, relUpperDim_self hahl_ν.1 hxν⟩
  have hnuH : nuHausdorffDim ν (exactLevelSet μ ν α) = 1 := by
    rw [hexact_eq, nuHausdorffDim_support ν hahl_ν.1]
  have hH_P : nuHausdorffDim ν_P (exactLevelSet μ_P ν_P α) = 1 :=
    hform.1.trans (hform.2.1.trans hnuH)
  have hP_P : nuPackingDim ν_P (exactLevelSet μ_P ν_P α) = 1 :=
    hform.2.1.trans hnuH
  have hleg : legendreConj (fun p ↦ mixedPackingDim μ ν p (jointSupport μ ν)) α = 1 :=
    (hform.1.trans (hform.2.1.trans (hform.2.2.1.trans hform.2.2.2))).symm.trans hH_P
  exact ⟨hahl_ν, hν_dbl, hP_mem, hbilip, hH_P, hP_P, hleg⟩

/-- `grassmannianMeasure`-almost everywhere, orthogonal projections dominate unprojected ball
masses ($\mu(B(x, r)) \le (P_\# \mu)(B(P x, r))$). -/
theorem ae_projMeasure_ball_le_of_grassmannianMeasure (d m : ℕ) (hm : m ≤ d) :
    ∀ᵐ P ∂MeasureTheory.grassmannianMeasure d m hm,
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        μ (Metric.ball x r) ≤ projMeasure P.1 μ (Metric.ball (P.1 x) r) :=
  Eventually.of_forall fun P μ x r ↦ measure_ball_le_projMeasure_ball P.2 μ x r

/-- For $0 < m \le d$ and any nonzero vector $v \ne 0$ in $\mathbb{R}^d$,
`grassmannianMeasure`-almost every projection $P \in \mathrm{Gr}_m(\mathbb{R}^d)$ satisfies
$P v \ne 0$. -/
theorem ae_proj_apply_ne_zero_of_ne_zero {d m : ℕ} (hm_pos : 0 < m) (hm : m ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ∀ᵐ P ∂MeasureTheory.grassmannianMeasure d m hm, P.1 v ≠ 0 := by
  classical
  let j₀ : Fin m := ⟨0, hm_pos⟩
  have hι : ∃ i₀ : Fin d, v.ofLp i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv (WithLp.ofLp_injective 2 (funext h0))
  obtain ⟨i₀, hi₀⟩ := hι
  let P_v : MvPolynomial (Fin d × Fin m) ℝ :=
    ∑ i : Fin d, MvPolynomial.C (v.ofLp i) * MvPolynomial.X (i, j₀)
  let x₀ : Fin d × Fin m → ℝ := fun p ↦ if p = (i₀, j₀) then 1 else 0
  have hP_ne : P_v ≠ 0 := fun h0 ↦ by
    have hev0 : MvPolynomial.eval x₀ P_v = 0 := by rw [h0, map_zero]
    have hev : MvPolynomial.eval x₀ P_v = v.ofLp i₀ := by
      simp only [P_v, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, x₀]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi_ne
        have hneq : (i, j₀) ≠ (i₀, j₀) := fun h ↦ hi_ne (Prod.mk.inj h).1
        by_cases h : (i, j₀) = (i₀, j₀)
        · exact (hneq h).elim
        · simp [h]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    exact hi₀ (hev.symm.trans hev0)
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hae_pi :
      ∀ᵐ f ∂(Measure.pi fun _ : Fin d × Fin m ↦ ProbabilityTheory.gaussianReal 0 1),
        MvPolynomial.eval f P_v ≠ 0 :=
    compl_mem_ae_iff.mpr (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P_v hP_ne)
  let toMat : (Fin d × Fin m → ℝ) → Matrix (Fin d) (Fin m) ℝ :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hmeas_mat : Measurable toMat :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  let S_G : Set (Matrix (Fin d) (Fin m) ℝ) := {G | ∑ i : Fin d, v.ofLp i * G i j₀ ≠ 0}
  have hmeas_SG : MeasurableSet S_G :=
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply j₀).comp (measurable_pi_apply i)))
      (measurableSet_singleton 0).compl
  have hae_G : ∀ᵐ G ∂MeasureTheory.stdGaussianMatrixMeasure d m,
      ∑ i : Fin d, v.ofLp i * G i j₀ ≠ 0 := by
    rw [MeasureTheory.stdGaussianMatrixMeasure_def, ae_map_iff hmeas_mat.aemeasurable hmeas_SG]
    filter_upwards [hae_pi] with f hf
    simpa only [P_v, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, toMat,
      Matrix.of_apply, S_G, Set.mem_ofPred_eq] using hf
  let S_P : Set (MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m) :=
    {P | P.1 v ≠ 0}
  have hcont_P : Continuous
      (fun P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m ↦ P.1 v) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).continuous.comp
      continuous_subtype_val
  have hmeas_SP : MeasurableSet S_P := (isClosed_singleton.preimage hcont_P).measurableSet.compl
  rw [← MeasureTheory.map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure d m hm,
    ae_map_iff (MeasureTheory.measurable_rangeProjOrStd d m hm).aemeasurable hmeas_SP]
  filter_upwards [MeasureTheory.ae_finrank_range_stdGaussianMatrixMeasure d m hm, hae_G] with
    G hrank hsum hzero
  change (MeasureTheory.rangeProjOrStd d m hm G).1 v = 0 at hzero
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.range ((EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)
  rw [MeasureTheory.coe_rangeProjOrStd_of_finrank_eq hm hrank] at hzero
  let col₀ : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (G.mulVec (Pi.single j₀ (1 : ℝ)))
  have hcol_mem : col₀ ∈ K := ⟨Pi.single j₀ 1, rfl⟩
  have hproj_col : K.starProjection col₀ = col₀ :=
    Submodule.starProjection_eq_self_iff.mpr hcol_mem
  have hinner0 : inner ℝ v col₀ = 0 := by
    calc inner ℝ v col₀ = inner ℝ v (K.starProjection col₀) := by rw [hproj_col]
      _ = inner ℝ (K.starProjection v) col₀ := by
          rw [← ContinuousLinearMap.adjoint_inner_left,
            (isSelfAdjoint_starProjection K).adjoint_eq]
      _ = 0 := by rw [hzero, inner_zero_left]
  have hinner_eq : inner ℝ v col₀ = ∑ i : Fin d, v.ofLp i * G i j₀ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [col₀, mul_comm]
  exact hsum (hinner_eq.symm.trans hinner0)

/-- For $0 < m \le d$ and any countable set $S \subseteq \mathbb{R}^d$,
`grassmannianMeasure`-almost every projection $P \in \mathrm{Gr}_m(\mathbb{R}^d)$ is injective on
$S$. -/
theorem ae_injOn_of_countable_grassmannianMeasure {d m : ℕ} (hm_pos : 0 < m) (hm : m ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Countable) :
    ∀ᵐ P ∂MeasureTheory.grassmannianMeasure d m hm, Set.InjOn P.1 S := by
  have : Countable ↥S := hS.to_subtype
  have hae : ∀ p : {p : ↥S × ↥S // p.1.1 ≠ p.2.1},
      ∀ᵐ P ∂MeasureTheory.grassmannianMeasure d m hm, P.1 (p.1.1.1 - p.1.2.1) ≠ 0 := fun p ↦
    ae_proj_apply_ne_zero_of_ne_zero hm_pos hm (sub_ne_zero.mpr p.2)
  filter_upwards [ae_all_iff.mpr hae] with P hP x hx y hy hxy
  by_contra hne
  exact hP ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩ (by rw [map_sub, hxy, sub_self])

end ProjectedFormalismAndGrassmannian

end Papers.arxiv_2103_05466
