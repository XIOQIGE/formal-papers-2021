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

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Stochastic Process, Telescoping Convergence, and Ball Metric Projection

Measure-theoretic conditional expectation, independence, Jensen inequality, telescoping sum
bounds, Cesàro iterate averaging, and Euclidean closed-ball projection (`Optimization.metricProj`)
for active-learning stochastic gradient recursions over a real inner product space `H` and
probability space `(Ω, mΩ, P)`, following Anant Raj and Francis Bach,
*Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`).

## Main declarations

- `Papers.arxiv_2110_15784.averagedIterate`: Cesàro average of the first `n` iterates.
- `Papers.arxiv_2110_15784.averagedIterate_apply`,
  `Papers.arxiv_2110_15784.averagedIterate_zero`,
  `Papers.arxiv_2110_15784.averagedIterate_succ`,
  `Papers.arxiv_2110_15784.norm_averagedIterate_le`: algebraic properties and running-average
  recurrence of `averagedIterate`.
- `Papers.arxiv_2110_15784.measurable_averagedIterate`: measurability of `averagedIterate`.
- `Papers.arxiv_2110_15784.norm_metricProj_closedBall_le`,
  `Papers.arxiv_2110_15784.norm_metricProj_closedBall_sub_le`,
  `Papers.arxiv_2110_15784.norm_metricProj_closedBall_sub_sq_le`,
  `Papers.arxiv_2110_15784.measurable_metricProj_closedBall`,
  `Papers.arxiv_2110_15784.metricProj_closedBall_eq`: closed-ball specialization of
  `Optimization.metricProj`.
- `Papers.arxiv_2110_15784.condExp_bernoulli_affine_integral`: expectation identity for an
  affine function of a conditionally Bernoulli query indicator.
- `Papers.arxiv_2110_15784.integrable_indep_identDistrib`,
  `Papers.arxiv_2110_15784.integral_indep_identDistrib_eq`,
  `Papers.arxiv_2110_15784.integral_indep_le`: Fubini and i.i.d. independence expectation lemmas.
- `Papers.arxiv_2110_15784.jensen_averagedIterate_integral_le`,
  `Papers.arxiv_2110_15784.telescoping_averaged_loss_bound`: Jensen and non-asymptotic $O(1/n)$
  telescoping convergence bounds.
-/

public section

namespace Papers.arxiv_2110_15784

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section AveragedIterate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*}

/-- Cesàro average `(1 / n) • ∑ t < n, θ t ω` of the first `n` iterates. -/
noncomputable def averagedIterate (θ : ℕ → Ω → H) (n : ℕ) (ω : Ω) : H :=
  (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, θ t ω

/-- Definitional unfolding of `averagedIterate`. -/
theorem averagedIterate_def (θ : ℕ → Ω → H) :
    averagedIterate θ = fun (n : ℕ) ω => (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, θ t ω := by
  unfold averagedIterate
  rfl

/-- Pointwise evaluation of `averagedIterate`. -/
@[simp]
theorem averagedIterate_apply (θ : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    averagedIterate θ n ω = (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, θ t ω := by
  unfold averagedIterate
  rfl

/-- Base case `n = 0` of `averagedIterate`. -/
theorem averagedIterate_zero (θ : ℕ → Ω → H) (ω : Ω) : averagedIterate θ 0 ω = 0 := by
  simp [averagedIterate_apply]

/-- Online running-average recurrence expressing the `(n + 1)`-st Cesàro average in terms of the
`n`-th average and the `n`-th iterate. -/
theorem averagedIterate_succ (θ : ℕ → Ω → H) (n : ℕ) (ω : Ω) :
    averagedIterate θ (n + 1) ω =
      (1 - 1 / ((n + 1 : ℕ) : ℝ)) • averagedIterate θ n ω +
        (1 / ((n + 1 : ℕ) : ℝ)) • θ n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [averagedIterate_apply]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [averagedIterate_apply, Finset.sum_range_succ, smul_add, smul_smul]
    have hcoeff : (1 - 1 / ((n + 1 : ℕ) : ℝ)) * (1 / (n : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hcoeff]

/-- Any sequence pointwise bounded by `B` has Cesàro average bounded by `B`. -/
theorem norm_averagedIterate_le {B : ℝ} (hB : 0 ≤ B)
    (θ : ℕ → Ω → H) (hθ : ∀ t ω, ‖θ t ω‖ ≤ B) (n : ℕ) (ω : Ω) :
    ‖averagedIterate θ n ω‖ ≤ B := by
  rw [averagedIterate_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hB]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / (n : ℝ)) * ‖∑ t ∈ Finset.range n, θ t ω‖
        ≤ (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ‖θ t ω‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (n : ℝ)) * ∑ _t ∈ Finset.range n, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hθ t ω) (by positivity)
      _ = B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp

end AveragedIterate

section ClosedBallProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The centered closed ball `Metric.closedBall (0 : H) B` is nonempty when `0 ≤ B`. -/
theorem closedBall_zero_nonempty {B : ℝ} (hB : 0 ≤ B) :
    (Metric.closedBall (0 : H) B).Nonempty :=
  ⟨0, by simp [hB]⟩

/-- Metric projection onto `Metric.closedBall (0 : H) B` has norm at most `B` when `0 ≤ B`. -/
theorem norm_metricProj_closedBall_le {B : ℝ} (hB : 0 ≤ B) (u : H) :
    ‖Optimization.metricProj (Metric.closedBall (0 : H) B) u‖ ≤ B := by
  have hmem := Optimization.metricProj_mem (closedBall_zero_nonempty (H := H) hB)
    Metric.isClosed_closedBall (convex_closedBall (0 : H) B) u
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Non-expansiveness of `Optimization.metricProj (Metric.closedBall (0 : H) B)` relative to any
point `v` with `‖v‖ ≤ B`. -/
theorem norm_metricProj_closedBall_sub_le {B : ℝ} (u : H) {v : H} (hv : ‖v‖ ≤ B) :
    ‖Optimization.metricProj (Metric.closedBall (0 : H) B) u - v‖ ≤ ‖u - v‖ := by
  have h1 :=
    (Optimization.lipschitzWith_one_metricProj (Metric.closedBall (0 : H) B)).dist_le_mul u v
  have hv_mem : v ∈ Metric.closedBall (0 : H) B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  rw [Optimization.metricProj_eq_self hv_mem] at h1
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  exact h1

/-- Squared non-expansiveness of `Optimization.metricProj (Metric.closedBall (0 : H) B)` relative
to any `v` with `‖v‖ ≤ B`. -/
theorem norm_metricProj_closedBall_sub_sq_le {B : ℝ} (u : H) {v : H} (hv : ‖v‖ ≤ B) :
    ‖Optimization.metricProj (Metric.closedBall (0 : H) B) u - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_metricProj_closedBall_sub_le u hv)

/-- Borel measurability of `Optimization.metricProj (Metric.closedBall (0 : H) B)`. -/
theorem measurable_metricProj_closedBall [MeasurableSpace H] [BorelSpace H] (B : ℝ) :
    Measurable (Optimization.metricProj (Metric.closedBall (0 : H) B)) :=
  (Optimization.continuous_metricProj (Metric.closedBall (0 : H) B)).measurable

/-- Explicit closed-form formula for `Optimization.metricProj (Metric.closedBall (0 : H) B) u`
when `0 ≤ B`. -/
theorem metricProj_closedBall_eq {B : ℝ} (hB : 0 ≤ B) (u : H) :
    Optimization.metricProj (Metric.closedBall (0 : H) B) u =
      if ‖u‖ ≤ B then u else (B / ‖u‖) • u := by
  by_cases hu : ‖u‖ ≤ B
  · have humem : u ∈ Metric.closedBall (0 : H) B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    simp [hu, humem]
  · simp only [hu, ↓reduceIte]
    have hlt : B < ‖u‖ := lt_of_not_ge hu
    have hpos : 0 < ‖u‖ := lt_of_le_of_lt hB hlt
    set p : H := (B / ‖u‖) • u
    have hp_norm : ‖p‖ = B := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hB hpos.le), div_mul_cancel₀ B hpos.ne']
    have hp_mem : p ∈ Metric.closedBall (0 : H) B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hp_norm.le
    refine ((Optimization.eq_metricProj_iff (closedBall_zero_nonempty (H := H) hB)
      Metric.isClosed_closedBall (convex_closedBall (0 : H) B)).mpr ⟨hp_mem, fun y hy => ?_⟩).symm
    have hy_norm : ‖y‖ ≤ B := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hcoeff : 0 ≤ 1 - B / ‖u‖ := sub_nonneg.mpr ((div_le_one hpos).mpr hlt.le)
    have hsub : u - p = (1 - B / ‖u‖) • u := by
      simp [p, sub_smul]
    have hinner_yp : ⟪u, y - p⟫_ℝ ≤ 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hy_cs : ⟪u, y⟫_ℝ ≤ ‖u‖ * B :=
        (real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_left hy_norm hpos.le)
      have hp_eq : (B / ‖u‖) * ‖u‖ ^ 2 = ‖u‖ * B := by
        field_simp [hpos.ne']
      linarith
    rw [hsub, inner_smul_left, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hinner_yp

end ClosedBallProjection

section Measurability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Measurability of the Cesàro averaged iterate `averagedIterate θ n`. -/
theorem measurable_averagedIterate (θ : ℕ → Ω → H) (n : ℕ) (hθ : ∀ t, Measurable (θ t)) :
    Measurable (averagedIterate θ n) := by
  have hsum : Measurable (fun ω => ∑ t ∈ Finset.range n, θ t ω) :=
    Finset.measurable_sum (Finset.range n) (fun t _ => hθ t)
  exact hsum.const_smul (1 / (n : ℝ))

end Measurability

section CondExp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Expectation identity for an affine function `a + b * z` of a conditionally Bernoulli
indicator `z` whose conditional expectation given `m` is `p`. -/
theorem condExp_bernoulli_affine_integral
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (a b p z : Ω → ℝ)
    (ha : StronglyMeasurable[m] a) (hb : StronglyMeasurable[m] b)
    (hp : StronglyMeasurable[m] p)
    (haInt : Integrable a P) (hbInt : Integrable (fun ω => |b ω|) P)
    (hz_meas : Measurable[mΩ] z)
    (hz_ae : ∀ᵐ ω ∂P, z ω = 0 ∨ z ω = 1)
    (hz_cond : P[z | m] =ᵐ[P] p) :
    ∫ ω, (a ω + b ω * z ω) ∂P = ∫ ω, (a ω + b ω * p ω) ∂P := by
  have hz_bound : ∀ᵐ ω ∂P, ‖z ω‖ ≤ (1 : ℝ) := by
    filter_upwards [hz_ae] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hzInt : Integrable z P :=
    Integrable.of_bound hz_meas.aestronglyMeasurable 1 hz_bound
  have hz_nonneg : (0 : Ω → ℝ) ≤ᵐ[P] z := by
    filter_upwards [hz_ae] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hp_nonneg : (0 : Ω → ℝ) ≤ᵐ[P] p :=
    (condExp_nonneg hz_nonneg).trans_eq hz_cond
  have hz_le_one : z ≤ᵐ[P] (fun _ => (1 : ℝ)) := by
    filter_upwards [hz_ae] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hp_le_one : p ≤ᵐ[P] (fun _ => (1 : ℝ)) := by
    have hmono : P[z | m] ≤ᵐ[P] P[fun _ => (1 : ℝ) | m] :=
      condExp_mono hzInt (integrable_const (1 : ℝ)) hz_le_one
    rw [condExp_const hm (1 : ℝ)] at hmono
    exact hz_cond.symm.trans_le hmono
  have hbzInt : Integrable (fun ω => b ω * z ω) P := by
    refine hbInt.mono' ((hb.mono hm).mul hz_meas.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [hz_ae] with ω hω
    rcases hω with h0 | h1 <;> simp [*]
  have hbpInt : Integrable (fun ω => b ω * p ω) P := by
    refine hbInt.mono' ((hb.mono hm).mul (hp.mono hm)).aestronglyMeasurable ?_
    filter_upwards [hp_nonneg, hp_le_one] with ω h0 h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg (b ω)) h1
  have hA : P[a | m] = a := condExp_of_stronglyMeasurable hm ha haInt
  have hBP : P[fun ω => b ω * p ω | m] = fun ω => b ω * p ω :=
    condExp_of_stronglyMeasurable hm (hb.mul hp) hbpInt
  have hAdd_z : P[fun ω => a ω + b ω * z ω | m] =ᵐ[P] P[a | m] + P[fun ω => b ω * z ω | m] :=
    condExp_add haInt hbzInt m
  have hAdd_p : P[fun ω => a ω + b ω * p ω | m] =ᵐ[P] P[a | m] + P[fun ω => b ω * p ω | m] :=
    condExp_add haInt hbpInt m
  have hPull : P[fun ω => b ω * z ω | m] =ᵐ[P] fun ω => b ω * P[z | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hb hbzInt hzInt
  calc
    ∫ ω, (a ω + b ω * z ω) ∂P
      = ∫ ω, P[fun ω => a ω + b ω * z ω | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, P[fun ω => a ω + b ω * p ω | m] ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hAdd_z, hAdd_p, hPull, hz_cond] with ω h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, hA, hBP, h3, h4]
    _ = ∫ ω, (a ω + b ω * p ω) ∂P := integral_condExp hm

end CondExp

section Independence

variable {H : Type*} [MeasurableSpace H]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private theorem identDistrib_pair_comp
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : Ω → H) (W₁ W₂ : Ω → Sample)
    (hθ : Measurable θ) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hInd₁ : θ ⟂ᵢ[P] W₁) (hInd₂ : θ ⟂ᵢ[P] W₂)
    (hIdent : IdentDistrib W₁ W₂ P P)
    (L : H → Sample → ℝ)
    (hL_meas : Measurable (fun q : H × Sample => L q.1 q.2)) :
    IdentDistrib (fun ω => L (θ ω) (W₁ ω)) (fun ω => L (θ ω) (W₂ ω)) P P := by
  have hPair : IdentDistrib (fun ω => (θ ω, W₁ ω)) (fun ω => (θ ω, W₂ ω)) P P :=
    { aemeasurable_fst := (hθ.prodMk hW₁).aemeasurable
      aemeasurable_snd := (hθ.prodMk hW₂).aemeasurable
      map_eq := by
        rw [hInd₁.map_prod_eq_prod_map_map hθ.aemeasurable hW₁.aemeasurable,
          hInd₂.map_prod_eq_prod_map_map hθ.aemeasurable hW₂.aemeasurable,
          hIdent.map_eq] }
  exact hPair.comp hL_meas

/-- Integrability invariance when replacing `W₁` by an identically distributed sample `W₂`,
both independent of `θ`. -/
theorem integrable_indep_identDistrib
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : Ω → H) (W₁ W₂ : Ω → Sample)
    (hθ : Measurable θ) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hInd₁ : θ ⟂ᵢ[P] W₁) (hInd₂ : θ ⟂ᵢ[P] W₂)
    (hIdent : IdentDistrib W₁ W₂ P P)
    (L : H → Sample → ℝ)
    (hL_meas : Measurable (fun q : H × Sample => L q.1 q.2))
    (hL_int : Integrable (fun ω => L (θ ω) (W₁ ω)) P) :
    Integrable (fun ω => L (θ ω) (W₂ ω)) P :=
  (identDistrib_pair_comp P θ W₁ W₂ hθ hW₁ hW₂ hInd₁ hInd₂ hIdent L hL_meas).integrable_snd hL_int

/-- Expectation invariance when replacing `W₁` by an identically distributed sample `W₂`,
both independent of `θ`. -/
theorem integral_indep_identDistrib_eq
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : Ω → H) (W₁ W₂ : Ω → Sample)
    (hθ : Measurable θ) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hInd₁ : θ ⟂ᵢ[P] W₁) (hInd₂ : θ ⟂ᵢ[P] W₂)
    (hIdent : IdentDistrib W₁ W₂ P P)
    (L : H → Sample → ℝ)
    (hL_meas : Measurable (fun q : H × Sample => L q.1 q.2))
    (hL_int : Integrable (fun ω => L (θ ω) (W₁ ω)) P) :
    ∫ ω, L (θ ω) (W₁ ω) ∂P = ∫ ω, L (θ ω) (W₂ ω) ∂P := by
  have hIdentL := identDistrib_pair_comp P θ W₁ W₂ hθ hW₁ hW₂ hInd₁ hInd₂ hIdent L hL_meas
  have hL₂_int : Integrable (fun ω => L (θ ω) (W₂ ω)) P := hIdentL.integrable_snd hL_int
  have hPos : ∫⁻ ω, ENNReal.ofReal (L (θ ω) (W₁ ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (L (θ ω) (W₂ ω)) ∂P :=
    (hIdentL.comp ENNReal.measurable_ofReal).lintegral_eq
  have hNeg : ∫⁻ ω, ENNReal.ofReal (-L (θ ω) (W₁ ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (-L (θ ω) (W₂ ω)) ∂P :=
    (hIdentL.comp (ENNReal.measurable_ofReal.comp measurable_neg)).lintegral_eq
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hL_int,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hL₂_int, hPos, hNeg]

private theorem integral_indep_eq_and_integrable_outer
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : Ω → H) (W : Ω → Sample)
    (hθ : Measurable θ) (hW : Measurable W)
    (hInd : θ ⟂ᵢ[P] W)
    (F : H → Sample → ℝ)
    (hF_meas : Measurable (fun q : H × Sample => F q.1 q.2))
    (hF_int : Integrable (fun ω => F (θ ω) (W ω)) P) :
    (∫ ω, F (θ ω) (W ω) ∂P = ∫ u, (∫ ω, F u (W ω) ∂P) ∂(P.map θ)) ∧
      Integrable (fun u => ∫ ω, F u (W ω) ∂P) (P.map θ) := by
  let f : H × Sample → ℝ := fun q => F q.1 q.2
  have hF_sm : StronglyMeasurable f := hF_meas.stronglyMeasurable
  have hφ : AEMeasurable (fun ω => (θ ω, W ω)) P := (hθ.prodMk hW).aemeasurable
  have hf_map_int : Integrable f (P.map (fun ω => (θ ω, W ω))) :=
    (integrable_map_measure hF_sm.aestronglyMeasurable hφ).mpr hF_int
  rw [hInd.map_prod_eq_prod_map_map hθ.aemeasurable hW.aemeasurable] at hf_map_int
  have h_inner : ∀ u : H, ∫ s, F u s ∂(P.map W) = ∫ ω, F u (W ω) ∂P := by
    intro u
    have hu_sm : StronglyMeasurable (fun s => F u s) :=
      (hF_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    exact integral_map hW.aemeasurable hu_sm.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [← integral_map hφ hF_sm.aestronglyMeasurable,
      hInd.map_prod_eq_prod_map_map hθ.aemeasurable hW.aemeasurable,
      integral_prod f hf_map_int]
    simp_rw [f, h_inner]
  · simpa [f, h_inner] using hf_map_int.integral_prod_left

private theorem integral_affine_loss_eq
    (L : Ω → ℝ) (hL : Integrable L P) (C A err : ℝ) :
    ∫ ω, (C - A * L ω + err) ∂P = C - A * (∫ ω, L ω ∂P) + err := by
  have h1 : ∫ ω, (C - A * L ω + err) ∂P =
      (∫ ω, (C - A * L ω) ∂P) + ∫ _ω, err ∂P :=
    integral_add ((integrable_const C).sub (hL.const_mul A)) (integrable_const err)
  have h2 : ∫ ω, (C - A * L ω) ∂P = (∫ _ω, C ∂P) - ∫ ω, A * L ω ∂P :=
    integral_sub (integrable_const C) (hL.const_mul A)
  rw [h1, h2, integral_const_mul, integral_const, integral_const]
  simp

/-- Fubini expectation inequality when `θ` is independent of `W` and supported almost surely
on `S`, lifting a pointwise-in-`u ∈ S` conditional bound to the joint expectation. -/
theorem integral_indep_le
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : Ω → H) (W : Ω → Sample)
    (hθ : Measurable θ) (hW : Measurable W)
    (hInd : θ ⟂ᵢ[P] W)
    (S : Set H) (hS_meas : MeasurableSet S) (hθS : ∀ᵐ ω ∂P, θ ω ∈ S)
    (Φ L : H → Sample → ℝ)
    (hΦ_meas : Measurable (fun q : H × Sample => Φ q.1 q.2))
    (hL_meas : Measurable (fun q : H × Sample => L q.1 q.2))
    (hΦ_int : Integrable (fun ω => Φ (θ ω) (W ω)) P)
    (hL_int : Integrable (fun ω => L (θ ω) (W ω)) P)
    (hW_int : ∀ u ∈ S, Integrable (fun ω => Φ u (W ω)) P ∧
      Integrable (fun ω => L u (W ω)) P)
    {C A err : ℝ}
    (hStep : ∀ u ∈ S,
      ∫ ω, Φ u (W ω) ∂P ≤ C - A * (∫ ω, L u (W ω) ∂P) + err) :
    ∫ ω, Φ (θ ω) (W ω) ∂P ≤ C - A * (∫ ω, L (θ ω) (W ω) ∂P) + err := by
  let Ψ : H → Sample → ℝ := fun u s => C - A * L u s + err
  have hΨ_meas : Measurable (fun q : H × Sample => Ψ q.1 q.2) :=
    (measurable_const.sub (measurable_const.mul hL_meas)).add measurable_const
  have hΨ_int : Integrable (fun ω => Ψ (θ ω) (W ω)) P :=
    ((integrable_const C).sub (hL_int.const_mul A)).add (integrable_const err)
  obtain ⟨hΦ_eq, hΦ_outer⟩ :=
    integral_indep_eq_and_integrable_outer P θ W hθ hW hInd Φ hΦ_meas hΦ_int
  obtain ⟨hΨ_eq, hΨ_outer⟩ :=
    integral_indep_eq_and_integrable_outer P θ W hθ hW hInd Ψ hΨ_meas hΨ_int
  have huS : ∀ᵐ u ∂(P.map θ), u ∈ S :=
    (ae_map_iff hθ.aemeasurable hS_meas).mpr hθS
  have hAe_le : ∀ᵐ u ∂(P.map θ),
      ∫ ω, Φ u (W ω) ∂P ≤ ∫ ω, Ψ u (W ω) ∂P := by
    filter_upwards [huS] with u hu
    exact (hStep u hu).trans_eq
      (integral_affine_loss_eq P (fun ω => L u (W ω)) (hW_int u hu).2 C A err).symm
  have hOuter_le : ∫ ω, Φ (θ ω) (W ω) ∂P ≤ ∫ ω, Ψ (θ ω) (W ω) ∂P := by
    rw [hΦ_eq, hΨ_eq]
    exact integral_mono_ae hΦ_outer hΨ_outer hAe_le
  exact hOuter_le.trans_eq
    (integral_affine_loss_eq P (fun ω => L (θ ω) (W ω)) hL_int C A err)

end Independence

section Jensen

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)

/-- Jensen's inequality for the expected convex loss of the Cesàro averaged iterate
`averagedIterate θ n`. -/
theorem jensen_averagedIterate_integral_le
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : ℕ → Ω → H) (W : Ω → Sample)
    (hθ : ∀ t, Measurable (θ t)) (hW : Measurable W)
    (loss : H → Sample → ℝ)
    (hLoss_meas : Measurable (fun q : H × Sample => loss q.1 q.2))
    (hLoss_conv : ∀ s : Sample, ConvexOn ℝ Set.univ (fun u : H => loss u s))
    (n : ℕ) (hn : 0 < n)
    (hInt_avg : Integrable (fun ω => loss (averagedIterate θ n ω) (W ω)) P)
    (hInt_step : ∀ t < n, Integrable (fun ω => loss (θ t ω) (W ω)) P) :
    ∫ ω, loss (averagedIterate θ n ω) (W ω) ∂P ≤
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ∫ ω, loss (θ t ω) (W ω) ∂P := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hPointwise : ∀ ω : Ω,
      loss (averagedIterate θ n ω) (W ω) ≤
        ∑ t ∈ Finset.range n, (1 / (n : ℝ)) * loss (θ t ω) (W ω) := by
    intro ω
    have hw_nonneg : ∀ t ∈ Finset.range n, (0 : ℝ) ≤ 1 / (n : ℝ) :=
      fun _ _ => by positivity
    have hw_sum : ∑ _t ∈ Finset.range n, (1 / (n : ℝ)) = 1 := by
      simp [mul_inv_cancel₀ hn_ne]
    have hMem : ∀ t ∈ Finset.range n, θ t ω ∈ (Set.univ : Set H) :=
      fun _ _ => Set.mem_univ _
    have hJens := (hLoss_conv (W ω)).map_sum_le hw_nonneg hw_sum hMem
    simpa [averagedIterate_apply, ← Finset.smul_sum, smul_eq_mul] using hJens
  have hStepMeas : ∀ t, Measurable (fun ω => (1 / (n : ℝ)) * loss (θ t ω) (W ω)) :=
    fun t => measurable_const.mul (hLoss_meas.comp ((hθ t).prodMk hW))
  have hTermInt : ∀ t ∈ Finset.range n,
      Integrable (fun ω => (1 / (n : ℝ)) * loss (θ t ω) (W ω)) P :=
    fun t ht => ⟨(hStepMeas t).stronglyMeasurable.aestronglyMeasurable,
      ((hInt_step t (Finset.mem_range.mp ht)).const_mul (1 / (n : ℝ))).hasFiniteIntegral⟩
  have hSumInt : Integrable
      (fun ω => ∑ t ∈ Finset.range n, (1 / (n : ℝ)) * loss (θ t ω) (W ω)) P :=
    integrable_finsetSum (Finset.range n) hTermInt
  refine (integral_mono hInt_avg hSumInt hPointwise).trans_eq ?_
  rw [integral_finsetSum (Finset.range n) hTermInt]
  simp_rw [integral_const_mul, ← Finset.mul_sum]

end Jensen

section Telescoping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Telescoping convergence bound for the expected loss of `averagedIterate θ n` on an
independent test sample `WTest` from a one-step expected Lyapunov drift inequality. -/
theorem telescoping_averaged_loss_bound
    {Sample : Type*} [MeasurableSpace Sample]
    (θ : ℕ → Ω → H) (W : ℕ → Ω → Sample) (WTest : Ω → Sample)
    (hθ : ∀ t, Measurable (θ t))
    (hW : ∀ t, Measurable (W t)) (hWTest : Measurable WTest)
    (hInd_step : ∀ t, θ t ⟂ᵢ[P] W t)
    (hInd_test : ∀ t, θ t ⟂ᵢ[P] WTest)
    (hIdent : ∀ t, IdentDistrib (W t) WTest P P)
    (loss : H → Sample → ℝ)
    (hLoss_meas : Measurable (fun q : H × Sample => loss q.1 q.2))
    (hLoss_conv : ∀ s : Sample, ConvexOn ℝ Set.univ (fun u : H => loss u s))
    (n : ℕ) (hn : 0 < n)
    (hInt_avg : Integrable (fun ω => loss (averagedIterate θ n ω) (WTest ω)) P)
    (hInt_step : ∀ t < n, Integrable (fun ω => loss (θ t ω) (W t ω)) P)
    (D : ℕ → ℝ) (hD_nonneg : 0 ≤ D n)
    {A err : ℝ} (hA : 0 < A)
    (hRec : ∀ t < n, D (t + 1) ≤ D t - A * (∫ ω, loss (θ t ω) (W t ω) ∂P) + err) :
    ∫ ω, loss (averagedIterate θ n ω) (WTest ω) ∂P ≤
      D 0 / (A * n) + err / A := by
  have hInt_test_step : ∀ t < n, Integrable (fun ω => loss (θ t ω) (WTest ω)) P :=
    fun t ht => integrable_indep_identDistrib P (θ t) (W t) WTest
      (hθ t) (hW t) hWTest (hInd_step t) (hInd_test t) (hIdent t) loss hLoss_meas
      (hInt_step t ht)
  have hJensen := jensen_averagedIterate_integral_le P θ WTest hθ hWTest loss hLoss_meas
    hLoss_conv n hn hInt_avg hInt_test_step
  have hEq_step : ∀ t ∈ Finset.range n,
      ∫ ω, loss (θ t ω) (WTest ω) ∂P = ∫ ω, loss (θ t ω) (W t ω) ∂P := by
    intro t ht
    exact (integral_indep_identDistrib_eq P (θ t) (W t) WTest
      (hθ t) (hW t) hWTest (hInd_step t) (hInd_test t) (hIdent t) loss hLoss_meas
      (hInt_step t (Finset.mem_range.mp ht))).symm
  rw [Finset.sum_congr rfl hEq_step] at hJensen
  have hSum_le : ∑ t ∈ Finset.range n, A * (∫ ω, loss (θ t ω) (W t ω) ∂P) ≤
      ∑ t ∈ Finset.range n, (D t - D (t + 1) + err) := by
    refine Finset.sum_le_sum ?_
    intro t ht
    linarith [hRec t (Finset.mem_range.mp ht)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' D n,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSum_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hAn_pos : 0 < A * (n : ℝ) := mul_pos hA hn_pos
  have hMul_le : A * ∑ t ∈ Finset.range n, ∫ ω, loss (θ t ω) (W t ω) ∂P ≤
      D 0 + (n : ℝ) * err := by
    linarith
  have hDiv_le :
      (A * ∑ t ∈ Finset.range n, ∫ ω, loss (θ t ω) (W t ω) ∂P) / (A * (n : ℝ)) ≤
        (D 0 + (n : ℝ) * err) / (A * (n : ℝ)) :=
    div_le_div_of_nonneg_right hMul_le hAn_pos.le
  have hL_eq :
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, ∫ ω, loss (θ t ω) (W t ω) ∂P =
        (A * ∑ t ∈ Finset.range n, ∫ ω, loss (θ t ω) (W t ω) ∂P) / (A * (n : ℝ)) := by
    field_simp
  have hR_eq : (D 0 + (n : ℝ) * err) / (A * (n : ℝ)) = D 0 / (A * (n : ℝ)) + err / A := by
    field_simp
  linarith

end Telescoping

end Papers.arxiv_2110_15784
