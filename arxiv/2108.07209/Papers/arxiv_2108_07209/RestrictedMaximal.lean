module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07209.FractionalPoincare
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# Restricted Noncentred Maximal Function and Weak-Type Bounds

This module formalizes the restricted noncentred maximal function $M_B^* u$ and Lemma 3.3
(`\label{l.max}`) of Bartłomiej Dyda, Juha Lehrbäck, and Antti V. Vähäkangas, *Fractional
Poincaré and localized Hardy inequalities on metric spaces* (`arXiv:2108.07209`, Section 3,
lines 919–936), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07209.ballUncenteredMaximalFunction` (`_def`, `_apply`,
  `setLAverage_le_ballUncenteredMaximalFunction`,
  `mul_setLAverage_le_ballUncenteredMaximalFunction`, `ballUncenteredMaximalFunction_le`,
  `lt_ballUncenteredMaximalFunction_iff`,
  `ballUncenteredMaximalFunction_le_uncenteredMaximalFunction_indicator`).
* `lowerSemicontinuous_ballUncenteredMaximalFunction`,
  `lowerSemicontinuousOn_ballUncenteredMaximalFunction`,
  `IsOpenBallDoublingWith.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le`,
  `IsOpenBallDoublingWith.tendsto_mul_measure_lt_ballUncenteredMaximal_of_ne_top`,
  `IsOpenBallDoublingWith.tendsto_mul_measure_lt_ballUncenteredMaximal`.

## Source correspondence

* `main.tex`, Section 3 (`\label{s.sobo}`, lines 919–936):
  * Restricted noncentred maximal function $M_B^* u$ (lines 920–925):
    `ballUncenteredMaximalFunction`.
  * Lemma 3.3 (`\label{l.max}`, lines 928–936):
    `lowerSemicontinuousOn_ballUncenteredMaximalFunction`,
    `IsOpenBallDoublingWith.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le`,
    `IsOpenBallDoublingWith.tendsto_mul_measure_lt_ballUncenteredMaximal`.

## Formalization Notes

None.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

section RestrictedMaximalFunction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Noncentred maximal function $M_B^* u(x)$ restricted to open balls contained in `B`
(`main.tex`, lines 922–925). -/
@[expose] noncomputable def ballUncenteredMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (c : X) (ρ : ℝ) (_ : 0 < ρ) (_ : x ∈ ball c ρ) (_ : ball c ρ ⊆ B),
    ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ

/-- Definitional unfolding of `Papers.arxiv_2108_07209.ballUncenteredMaximalFunction`. -/
theorem ballUncenteredMaximalFunction_def {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) :
    ballUncenteredMaximalFunction μ B u = fun x ↦
      ⨆ (c : X) (ρ : ℝ) (_ : 0 < ρ) (_ : x ∈ ball c ρ) (_ : ball c ρ ⊆ B),
        ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ := rfl

/-- Evaluation formula for `Papers.arxiv_2108_07209.ballUncenteredMaximalFunction`. -/
@[simp, grind =]
theorem ballUncenteredMaximalFunction_apply {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) (x : X) :
    ballUncenteredMaximalFunction μ B u x =
      ⨆ (c : X) (ρ : ℝ) (_ : 0 < ρ) (_ : x ∈ ball c ρ) (_ : ball c ρ ⊆ B),
        ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ := rfl

/-- The lower average over any open ball `Metric.ball c ρ ⊆ B` (`0 < ρ`) containing `x` is at most
`ballUncenteredMaximalFunction μ B u x`. -/
theorem setLAverage_le_ballUncenteredMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) {c x : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ ball c ρ) (hsub : ball c ρ ⊆ B) :
    ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ ≤ ballUncenteredMaximalFunction μ B u x :=
  le_iSup₂_of_le c ρ (le_iSup₂_of_le hρ hx (le_iSup (fun _ : ball c ρ ⊆ B ↦ _) hsub))

/-- Measure-weighted form of `setLAverage_le_ballUncenteredMaximalFunction`. -/
theorem mul_setLAverage_le_ballUncenteredMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) {c x : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : x ∈ ball c ρ) (hsub : ball c ρ ⊆ B) :
    μ (ball c ρ) * ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ ≤
      μ (ball c ρ) * ballUncenteredMaximalFunction μ B u x :=
  mul_le_mul_right (setLAverage_le_ballUncenteredMaximalFunction μ B u hρ hx hsub) _

/-- Any upper bound on averages over open subballs of `B` containing `x` bounds
`ballUncenteredMaximalFunction μ B u x`. -/
theorem ballUncenteredMaximalFunction_le {F : Type*} [ENorm F]
    {μ : Measure X} {B : Set X} {u : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ (c : X) {ρ : ℝ}, 0 < ρ → x ∈ ball c ρ → ball c ρ ⊆ B →
      ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ ≤ a) :
    ballUncenteredMaximalFunction μ B u x ≤ a :=
  iSup₂_le fun c _ ↦ iSup₂_le fun hρ hx ↦ iSup_le (h c hρ hx)

/-- Strict lower-bound characterization for `ballUncenteredMaximalFunction`. -/
theorem lt_ballUncenteredMaximalFunction_iff {F : Type*} [ENorm F]
    {μ : Measure X} {B : Set X} {u : X → F} {x : X} {t : ℝ≥0∞} :
    t < ballUncenteredMaximalFunction μ B u x ↔
      ∃ (c : X) (ρ : ℝ), 0 < ρ ∧ x ∈ ball c ρ ∧ ball c ρ ⊆ B ∧
        t < ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ := by
  simp only [ballUncenteredMaximalFunction_apply, lt_iSup_iff, exists_prop]

/-- Pointwise domination of `ballUncenteredMaximalFunction μ B u` by the global uncentred maximal
function of the zero-extension `B.indicator u`. -/
theorem ballUncenteredMaximalFunction_le_uncenteredMaximalFunction_indicator
    [OpensMeasurableSpace X] {F : Type*} [Zero F] [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) (x : X) :
    ballUncenteredMaximalFunction μ B u x ≤
      TauCeti.uncenteredMaximalFunction μ (B.indicator u) x := by
  refine ballUncenteredMaximalFunction_le fun c {_} _ hx hsub ↦ ?_
  rw [setLAverage_congr_fun isOpen_ball.measurableSet fun y hy ↦
    congrArg (‖·‖ₑ) (indicator_of_mem (hsub hy) u).symm]
  exact TauCeti.setLAverage_le_uncenteredMaximalFunction μ (B.indicator u) hx

/-- Lower semicontinuity of `ballUncenteredMaximalFunction μ B u` on `X` (`\label{l.max}`). -/
theorem lowerSemicontinuous_ballUncenteredMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) :
    LowerSemicontinuous (ballUncenteredMaximalFunction μ B u) := by
  intro x t ht
  obtain ⟨c, ρ, hρ, hx, hsub, hlt⟩ := lt_ballUncenteredMaximalFunction_iff.mp ht
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  exact hlt.trans_le (setLAverage_le_ballUncenteredMaximalFunction μ B u hρ hz hsub)

/-- Lower semicontinuity of `ballUncenteredMaximalFunction μ B u` on `B` (`\label{l.max}`). -/
theorem lowerSemicontinuousOn_ballUncenteredMaximalFunction {F : Type*} [ENorm F]
    (μ : Measure X) (B : Set X) (u : X → F) :
    LowerSemicontinuousOn (ballUncenteredMaximalFunction μ B u) B :=
  (lowerSemicontinuous_ballUncenteredMaximalFunction μ B u).lowerSemicontinuousOn B

/-- Weak-type `(1, 1)` level-set estimate for `ballUncenteredMaximalFunction` on an open ball
`B = Metric.ball x₀ r` (`\label{l.max}`, first inequality). -/
theorem IsOpenBallDoublingWith.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le
    [OpensMeasurableSpace X] {F : Type*} [ENorm F] {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (x₀ : X) {r tau : ℝ} (hr : 0 < r) (_htau : 0 < tau)
    (u : X → F) :
    ENNReal.ofReal tau *
        μ {x ∈ ball x₀ r | ENNReal.ofReal tau < ballUncenteredMaximalFunction μ (ball x₀ r) u x} ≤
      (c_D : ℝ≥0∞) ^ 3 *
        ∫⁻ x in {x ∈ ball x₀ r |
          ENNReal.ofReal tau < ballUncenteredMaximalFunction μ (ball x₀ r) u x}, ‖u x‖ₑ ∂μ := by
  classical
  let B : Set X := ball x₀ r
  let E : Set X := {x ∈ B | ENNReal.ofReal tau < ballUncenteredMaximalFunction μ B u x}
  have hex : ∀ x : X, ∃ (c : X) (ρ : ℝ), x ∈ E →
      0 < ρ ∧ ρ ≤ 2 * r ∧ x ∈ ball c ρ ∧ ball c ρ ⊆ E ∧
      ENNReal.ofReal tau < ⨍⁻ y in ball c ρ, ‖u y‖ₑ ∂μ := fun x ↦ by
    by_cases hxE : x ∈ E
    · obtain ⟨c, ρ₀, hρ₀, hxc, hsubB, hlt⟩ := lt_ballUncenteredMaximalFunction_iff.mp hxE.2
      let ρ : ℝ := min ρ₀ (2 * r); have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
      have hball_eq : ball c ρ = ball c ρ₀ := by
        ext z; simp only [mem_ball, ρ, lt_min_iff]; refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        have hcB : dist c x₀ < r := mem_ball.mp (hsubB (mem_ball_self hρ₀))
        have hzB : dist z x₀ < r := mem_ball.mp (hsubB h)
        linarith [dist_triangle_right z c x₀]
      have hsubE : ball c ρ ⊆ E := fun z hz ↦ by
        have hz₀ : z ∈ ball c ρ₀ := hball_eq ▸ hz
        refine ⟨hsubB hz₀, hlt.trans_le ?_⟩
        rw [← hball_eq] at hz₀ ⊢
        exact setLAverage_le_ballUncenteredMaximalFunction μ B u hρ hz₀ (hball_eq ▸ hsubB)
      exact ⟨c, ρ, fun _ ↦ ⟨hρ, min_le_right _ _, hball_eq ▸ hxc, hsubE, hball_eq ▸ hlt⟩⟩
    · exact ⟨x₀, r, fun h ↦ absurd h hxE⟩
  choose c_fn ρ_fn hspec using hex
  obtain ⟨u_set, hu_sub, hudisj, hucov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball E c_fn ρ_fn (2 * r)
      (fun x hx ↦ (hspec x hx).2.1) 5 (by norm_num)
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : TopologicalSpace.SeparableSpace X := IsOpenBallDoubling.toSeparableSpace μ
  have : Countable u_set := (hudisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun a ha ↦ nonempty_ball.mpr (hspec a (hu_sub ha)).1)).to_subtype
  have hcov_sub : E ⊆ ⋃ a : u_set, ball (c_fn a) (5 * ρ_fn a) := fun x hx ↦ by
    obtain ⟨a, ha, hsub_a⟩ := hucov x hx
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hsub_a (hspec x hx).2.2.1⟩
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun a : u_set ↦ ball (c_fn a) (ρ_fn a)) :=
    fun a b hab ↦ hudisj a.2 b.2 (Subtype.coe_injective.ne hab)
  calc ENNReal.ofReal tau * μ E
    _ ≤ ENNReal.ofReal tau * ∑' a : u_set, μ (ball (c_fn a) (5 * ρ_fn a)) := by
          gcongr; exact (measure_mono hcov_sub).trans (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal tau * ∑' a : u_set, (c_D : ℝ≥0∞) ^ 3 * μ (ball (c_fn a) (ρ_fn a)) := by
          gcongr with a
          have hρa : 0 < ρ_fn a := (hspec a (hu_sub a.2)).1
          exact (measure_mono (ball_subset_ball (by linarith))).trans
            (hD.measure_ball_two_pow_mul_le 3 (c_fn a) hρa)
    _ = (c_D : ℝ≥0∞) ^ 3 * ∑' a : u_set, ENNReal.ofReal tau * μ (ball (c_fn a) (ρ_fn a)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; ring
    _ ≤ (c_D : ℝ≥0∞) ^ 3 * ∑' a : u_set, ∫⁻ y in ball (c_fn a) (ρ_fn a), ‖u y‖ₑ ∂μ := by
          gcongr with a
          have hρa : 0 < ρ_fn a := (hspec a (hu_sub a.2)).1
          have havg := (hspec a (hu_sub a.2)).2.2.2.2; rw [setLAverage_eq] at havg
          exact ((ENNReal.lt_div_iff_mul_lt (.inl (hD.measure_ball_ne_zero (c_fn a) hρa))
            (.inl (hD.measure_ball_ne_top (c_fn a) hρa))).mp havg).le
    _ = (c_D : ℝ≥0∞) ^ 3 * ∫⁻ y in ⋃ a : u_set, ball (c_fn a) (ρ_fn a), ‖u y‖ₑ ∂μ := by
          rw [lintegral_iUnion (fun _ ↦ isOpen_ball.measurableSet) hdisj_sub]
    _ ≤ (c_D : ℝ≥0∞) ^ 3 * ∫⁻ y in E, ‖u y‖ₑ ∂μ :=
          mul_le_mul_right (lintegral_mono_set
            (iUnion_subset fun a : u_set ↦ (hspec a (hu_sub a.2)).2.2.2.1)) _

/-- High-level decay $\lim_{\tau \to \infty} \tau\,\mu(E_\tau) = 0$ (`\label{l.max}`, second
conclusion) whenever `∫⁻ y in Metric.ball x₀ r, ‖u y‖ₑ ∂μ ≠ ∞`. -/
theorem IsOpenBallDoublingWith.tendsto_mul_measure_lt_ballUncenteredMaximal_of_ne_top
    [OpensMeasurableSpace X] {F : Type*} [ENorm F] {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (x₀ : X) {r : ℝ} (hr : 0 < r) {u : X → F}
    (hfin : ∫⁻ y in ball x₀ r, ‖u y‖ₑ ∂μ ≠ ∞) :
    Tendsto (fun tau : ℝ ↦ ENNReal.ofReal tau *
        μ {x ∈ ball x₀ r | ENNReal.ofReal tau < ballUncenteredMaximalFunction μ (ball x₀ r) u x})
      atTop (𝓝 0) := by
  let B : Set X := ball x₀ r
  let E : ℝ → Set X := fun tau ↦
    {x ∈ B | ENNReal.ofReal tau < ballUncenteredMaximalFunction μ B u x}
  let I : ℝ≥0∞ := ∫⁻ y in B, ‖u y‖ₑ ∂μ
  have hE_meas : ∀ tau : ℝ, MeasurableSet (E tau) := fun tau ↦
    isOpen_ball.measurableSet.inter ((lowerSemicontinuous_iff_isOpen_preimage.mp
      (lowerSemicontinuous_ballUncenteredMaximalFunction μ B u)
        (ENNReal.ofReal tau)).measurableSet)
  have hE_anti : Antitone E := fun t₁ t₂ ht x hx ↦
    ⟨hx.1, (ENNReal.ofReal_le_ofReal ht).trans_lt hx.2⟩
  let S : ℕ → Set X := fun n ↦ E ((n : ℝ) + 1)
  have hS_anti : Antitone S := fun m n hmn ↦
    hE_anti (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hμS_tendsto : Tendsto (fun n : ℕ ↦ μ (S n)) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, μ (S n) ≤ (c_D : ℝ≥0∞) ^ 3 * I / ENNReal.ofReal ((n : ℝ) + 1) :=
      fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        refine (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hpos).ne')
          (.inl ENNReal.ofReal_ne_top)).mpr ?_
        rw [mul_comm]
        exact (hD.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le x₀ hr hpos u).trans
          (mul_le_mul_right (lintegral_mono_set fun _ hx ↦ And.left hx) _)
    have hlim : Tendsto (fun n : ℕ ↦ (c_D : ℝ≥0∞) ^ 3 * I / ENNReal.ofReal ((n : ℝ) + 1))
        atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]; intro ε hε
      have htop_const : (c_D : ℝ≥0∞) ^ 3 * I ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hfin
      have ht_den : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      filter_upwards [ht_den.eventually (lt_mem_nhds (ENNReal.div_lt_top htop_const hε.ne'))]
        with n hn
      rcases eq_or_ne ε ⊤ with rfl | hε_top
      · simp
      · exact ENNReal.div_le_of_le_mul' (((ENNReal.div_lt_iff (.inl hε.ne') (.inl hε_top)).mp
          hn).le)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) (.of_forall hbound)
  have hμ_iInter : μ (⋂ n : ℕ, S n) = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hμS_tendsto fun n ↦ measure_mono (iInter_subset S n))
  let ν : Measure X := (μ.restrict B).withDensity (fun x ↦ ‖u x‖ₑ)
  have hν_univ : ν univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hfin
  have hν_eq : ∀ {A : Set X}, MeasurableSet A → A ⊆ B → ν A = ∫⁻ x in A, ‖u x‖ₑ ∂μ :=
    fun hA hAB ↦ by rw [withDensity_apply _ hA, Measure.restrict_restrict_of_subset hAB]
  have hν_lim : Tendsto (fun n : ℕ ↦ ν (S n)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas _).nullMeasurableSet) hS_anti
      ⟨0, ne_top_of_le_ne_top hν_univ (measure_mono (subset_univ _))⟩
    have h2 : ν (⋂ n : ℕ, S n) = 0 := by
      rw [hν_eq (MeasurableSet.iInter fun n ↦ hE_meas _)
        ((iInter_subset S 0).trans fun _ hx ↦ And.left hx)]
      exact setLIntegral_measure_zero _ _ hμ_iInter
    rwa [h2] at h1
  have hint_tendsto : Tendsto (fun tau : ℝ ↦ ∫⁻ x in E tau, ‖u x‖ₑ ∂μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero] at hν_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := (hν_lim ε hε).exists
    rw [hν_eq (hE_meas _) (fun _ hx ↦ And.left hx)] at hN
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with tau htau
    exact (lintegral_mono_set (hE_anti htau)).trans hN
  have hcmul : Tendsto (fun tau : ℝ ↦ (c_D : ℝ≥0∞) ^ 3 * ∫⁻ x in E tau, ‖u x‖ₑ ∂μ)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (c_D : ℝ≥0∞) ^ 3) hint_tendsto
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcmul
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with tau htau
  exact hD.mul_measure_ball_inter_lt_ballUncenteredMaximalFunction_le x₀ hr htau u

/-- High-level decay $\lim_{\tau \to \infty} \tau\,\mu(E_\tau) = 0$ (`\label{l.max}`, second
conclusion) for an integrable function `u` on `Metric.ball x₀ r`. -/
theorem IsOpenBallDoublingWith.tendsto_mul_measure_lt_ballUncenteredMaximal
    [OpensMeasurableSpace X] {c_D : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (x₀ : X) {r : ℝ} (hr : 0 < r) {u : X → ℝ}
    (hu : IntegrableOn u (ball x₀ r) μ) :
    Tendsto (fun tau : ℝ ↦ ENNReal.ofReal tau *
        μ {x ∈ ball x₀ r | ENNReal.ofReal tau < ballUncenteredMaximalFunction μ (ball x₀ r) u x})
      atTop (𝓝 0) :=
  hD.tendsto_mul_measure_lt_ballUncenteredMaximal_of_ne_top
    x₀ hr hu.2.ne

end RestrictedMaximalFunction

end Papers.arxiv_2108_07209
