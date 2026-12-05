module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.Common
public import Papers.arxiv_2107_02683.Model

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphUpperTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Superposition of Bernoulli Random Graphs: Power-Law Tails and Truncated-Mean Transfer

Power-law tail calculus helpers, Lemma 5 (transfer of regularly varying upper tails from
`condExpCopyCount` to `singleCopyCount`), and the `α = 1` truncated-mean comparison between
`singleCopyCount` and `condExpCopyCount`, proven under standard Lean axioms.

## Main declarations

- `tendsto_rpow_mul_Ici_of_Ioi`, `tendsto_rpow_mul_sub_const_Ici`,
  `integrable_rpow_of_tendsto_rpow_mul`, `integrable_of_tendsto_rpow_mul`
- `tendsto_rpow_mul_singleCopyCount_gt`, `tendsto_rpow_mul_singleCopyCount_Ici`,
  `tendsto_rpow_mul_singleCopyCount_Iic_neg`
- `tendsto_truncatedMean_singleCopyCount_sub_condExpCopyCount_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 2.3
(Lemma `\ref{lemma_stable}` and the `α = 1` truncated-mean comparison for Theorem
`\ref{stable_limit_B}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Power-Law Tail Calculus Helpers -/

section TailCalculus

/-- Power-law tail convergence on `(y, ∞)` transfers to closed intervals `[y, ∞)`. -/
theorem tendsto_rpow_mul_Ici_of_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ] {α a : ℝ}
    (h : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Set.Ioi y)) atTop (𝓝 a)) :
    Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Set.Ici y)) atTop (𝓝 a) := by
  have hscale : ∀ c : ℝ, 0 < c →
      Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Set.Ioi (c * y))) atTop (𝓝 (a / c ^ α)) :=
    fun c hc ↦ by
      refine ((h.comp (tendsto_id.const_mul_atTop hc)).div_const (c ^ α)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      simp only [Function.comp_apply, id_eq]
      rw [Real.mul_rpow hc.le hy, mul_assoc,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc α).ne']
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [h.eventually (lt_mem_nhds hl), eventually_ge_atTop (0 : ℝ)] with y hy hy0
    exact hy.trans_le (mul_le_mul_of_nonneg_left (measureReal_mono Set.Ioi_subset_Ici_self)
      (Real.rpow_nonneg hy0 α))
  · have hC : Tendsto (fun c : ℝ ↦ a / c ^ α) (𝓝[<] 1) (𝓝 a) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ a / c ^ α) 1 :=
        continuousAt_const.div (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)) (by simp)
      simpa only [Real.one_rpow, div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨c, hcIoo, hcu⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (hC.eventually (gt_mem_nhds hu))).exists
    filter_upwards [(hscale c hcIoo.1).eventually (gt_mem_nhds hcu),
      eventually_gt_atTop (0 : ℝ)] with y hy hy0
    have hmono : μ.real (Set.Ici y) ≤ μ.real (Set.Ioi (c * y)) :=
      measureReal_mono fun _ hz ↦ lt_of_lt_of_le (mul_lt_of_lt_one_left hy0 hcIoo.2) hz
    exact (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hy0.le α)).trans_lt hy

/-- Shifting a real random variable by a constant `c` preserves its power-law right tail on
`[y, ∞)`. -/
theorem tendsto_rpow_mul_sub_const_Ici {μ : Measure ℝ} {α a : ℝ} (c : ℝ)
    (h : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Set.Ici y)) atTop (𝓝 a)) :
    Tendsto (fun y : ℝ ↦ y ^ α * (μ.map (fun x ↦ x - c)).real (Set.Ici y)) atTop (𝓝 a) := by
  have hratio : Tendsto (fun y : ℝ ↦ y / (y + c)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun y : ℝ ↦ (1 + c / y)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun y : ℝ ↦ 1 + c / y) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at h0; simpa only [inv_one] using h0.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-c))] with y hy
    have hy0 : (0 : ℝ) < y := lt_of_le_of_lt (le_max_left _ _) hy
    have hyc : (0 : ℝ) < y + c := by linarith [(le_max_right (0 : ℝ) (-c)).trans_lt hy]
    field_simp [hy0.ne', hyc.ne']
  have hpow : Tendsto (fun y : ℝ ↦ (y / (y + c)) ^ α) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hratio
  have hprod : Tendsto (fun y : ℝ ↦
      (y / (y + c)) ^ α * ((y + c) ^ α * μ.real (Set.Ici (y + c)))) atTop (𝓝 a) := by
    simpa only [one_mul, Function.comp_apply, id_eq] using
      hpow.mul (h.comp (tendsto_atTop_add_const_right atTop c tendsto_id))
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-c))] with y hy
  have hy0 : (0 : ℝ) < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hyc : (0 : ℝ) < y + c := by linarith [(le_max_right (0 : ℝ) (-c)).trans_lt hy]
  have hmap : (μ.map (fun x ↦ x - c)).real (Set.Ici y) = μ.real (Set.Ici (y + c)) := by
    rw [map_measureReal_apply (continuous_sub_right c).measurable measurableSet_Ici]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_Ici]
    constructor <;> intro hle <;> linarith
  rw [hmap, Real.div_rpow hy0.le hyc.le, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hyc α).ne']

/-- Power-law tail decay `t ^ γ * μ.real {ω | t < Y ω} → b` implies `Integrable (Y ^ p) μ` for
every `0 ≤ p < γ`. -/
theorem integrable_rpow_of_tendsto_rpow_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hYnn : 0 ≤ᵐ[μ] Y) (hYm : AEMeasurable Y μ)
    {γ b : ℝ} (htail : Tendsto (fun t : ℝ ↦ t ^ γ * μ.real {ω | t < Y ω}) atTop (𝓝 b))
    {p : ℝ} (hp0 : 0 ≤ p) (hpγ : p < γ) :
    Integrable (fun ω ↦ (Y ω) ^ p) μ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [Real.rpow_zero]; exact integrable_const 1
  · refine ⟨(hYm.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let g : ℝ → ℝ := fun t ↦ p * t ^ (p - 1)
    have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ ↦
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul p
    have hg_nn : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 ≤ g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg hp0 (Real.rpow_nonneg ht.le _)
    have heq_ae : (fun ω ↦ ‖(Y ω) ^ p‖ₑ) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..Y ω, g t) := by
      filter_upwards [hYnn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hω p)]
      congr 1; dsimp only [g]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - 1)),
        show p - 1 + 1 = p by ring, Real.zero_rpow hp_pos.ne', sub_zero,
        mul_div_cancel₀ _ hp_pos.ne']
    rw [lintegral_congr_ae heq_ae,
      lintegral_comp_eq_lintegral_meas_lt_mul μ hYnn hYm hg_int hg_nn]
    obtain ⟨R, hR⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (lt_add_one b)))
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hIoc_lt : ∫⁻ t in Set.Ioc (0 : ℝ) M, μ {ω | t < Y ω} * ENNReal.ofReal (g t) < ⊤ := by
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
        mul_le_mul' (measure_mono (Set.subset_univ _)) le_rfl) ?_
      rw [lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (hg_int M hM_pos).1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg hp0 (Real.rpow_nonneg ht.1.le _))]
      exact ENNReal.mul_lt_top (measure_lt_top μ Set.univ) ENNReal.ofReal_lt_top
    have hIoi_lt : ∫⁻ t in Set.Ioi M, μ {ω | t < Y ω} * ENNReal.ofReal (g t) < ⊤ := by
      let K : ℝ := max (b + 1) 0
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t (ht : M < t) ↦ ?_)
        ((integrableOn_Ioi_rpow_of_lt (by linarith : p - 1 - γ < -1) hM_pos).const_mul
          (K * p)).lintegral_lt_top
      have ht0 : 0 < t := hM_pos.trans ht
      have htail_t : μ.real {ω | t < Y ω} ≤ K * t ^ (-γ) := by
        have h1 := (hR t ((le_max_left R 1).trans ht.le)).le.trans (le_max_left (b + 1) 0)
        rwa [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht0 γ),
          mul_comm]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
        ← ENNReal.ofReal_mul measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc μ.real {ω | t < Y ω} * g t
          ≤ (K * t ^ (-γ)) * (p * t ^ (p - 1)) :=
            mul_le_mul_of_nonneg_right htail_t (mul_nonneg hp0 (Real.rpow_nonneg ht0.le _))
        _ = (K * p) * t ^ (p - 1 - γ) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add ht0, show -γ + (p - 1) = p - 1 - γ by ring]
    rw [← (Set.Ioc_union_Ioi_eq_Ioi hM_pos.le), lintegral_union measurableSet_Ioi
      Set.Ioc_disjoint_Ioi_same]
    exact ENNReal.add_lt_top.mpr ⟨hIoc_lt, hIoi_lt⟩

/-- A nonnegative random variable with power-law tail decay of index `γ > 1` is integrable. -/
theorem integrable_of_tendsto_rpow_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : Ω → ℝ} (hYnn : 0 ≤ᵐ[μ] Y) (hYm : AEMeasurable Y μ)
    {γ b : ℝ} (hγ : 1 < γ)
    (htail : Tendsto (fun t : ℝ ↦ t ^ γ * μ.real {ω | t < Y ω}) atTop (𝓝 b)) :
    Integrable Y μ := by
  simpa using integrable_rpow_of_tendsto_rpow_mul hYnn hYm htail zero_le_one hγ

end TailCalculus

/-! ### 2. Fiberwise Binomial Random Graph Bridge Helpers -/

section FiberBridge

private noncomputable abbrev edgeThresholdMeasure : Measure (Sym2 ℕ → ℝ) :=
  Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue

private lemma edgeSet_nonempty_of_connected {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hW3 : 3 ≤ Fintype.card W) (hconn : F.Connected) : F.edgeSet.Nonempty := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide) hW3)
  obtain ⟨u, v, huv⟩ := exists_pair_ne W
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ => exact ⟨s(u, w), (SimpleGraph.mem_edgeSet _).mpr hadj⟩

private lemma two_le_card_of_edgeSet_nonempty {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) : 2 ≤ Fintype.card W := by
  obtain ⟨e, he⟩ := hF; induction e using Sym2.ind with | _ a b =>
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, ((SimpleGraph.mem_edgeSet _).mp he).ne⟩

private lemma condExpCopyCount_nonneg {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) : 0 ≤ condExpCopyCount F X Q ω₀ := by
  rw [condExpCopyCount_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Q ω₀).2.1 _)

private lemma condExpCopyCount_le_subgraphPsi {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    condExpCopyCount F X Q ω₀ ≤ subgraphPsi F (X ω₀) (Q ω₀ : ℝ) := by
  rw [condExpCopyCount_def, SimpleGraph.subgraphPsi_def, Nat.card_eq_fintype_card]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Q ω₀).2.1 _); norm_cast
  have hpos : 0 < Nat.card (F ≃g F) := Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩,
    Finite.of_injective (fun e : F ≃g F ↦ (e : W → W)) DFunLike.coe_injective⟩
  have h1 : copyConst F * (X ω₀).choose (Fintype.card W) ≤
      (Fintype.card W).factorial * (X ω₀).choose (Fintype.card W) :=
    Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ hpos).trans_eq (copyConst_mul_card_aut F))
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow _ _)

private lemma condExpCopyCount_le_pow_card {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    condExpCopyCount F X Q ω₀ ≤ (X ω₀ : ℝ) ^ Fintype.card W := by
  refine (condExpCopyCount_le_subgraphPsi F X Q ω₀).trans ?_
  rw [SimpleGraph.subgraphPsi_def, Nat.card_eq_fintype_card]
  exact mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
    (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)

private lemma two_mul_card_le_of_condExp_gt {W Ω₀ : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {ω₀ : Ω₀}
    (hM : (copyConst F : ℝ) * ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) <
      condExpCopyCount F X Q ω₀) : 2 * Fintype.card W ≤ X ω₀ ∧ 0 < (Q ω₀ : ℝ) := by
  have he_pos : 0 < F.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hF
  have hq_pos : 0 < (Q ω₀ : ℝ) := by
    rcases eq_or_lt_of_le (Q ω₀).2.1 with hq0 | hq_pos
    · exfalso; rw [condExpCopyCount_def, ← hq0, zero_pow he_pos.ne', mul_zero] at hM
      linarith [show (0 : ℝ) ≤ (copyConst F : ℝ) *
        ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) by positivity]
    · exact hq_pos
  refine ⟨?_, hq_pos⟩; by_contra hX
  have hch := Nat.choose_le_choose (Fintype.card W) (Nat.le_of_not_ge hX)
  have hle : condExpCopyCount F X Q ω₀ ≤
      (copyConst F : ℝ) * ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) := by
    rw [condExpCopyCount_def]
    calc (copyConst F : ℝ) * ((X ω₀).choose (Fintype.card W) : ℝ) * (Q ω₀ : ℝ) ^ F.edgeSet.ncard
        ≤ (copyConst F : ℝ) * ((X ω₀).choose (Fintype.card W) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2) (by positivity)
      _ ≤ (copyConst F : ℝ) * ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) := by
          rw [mul_one]; gcongr
  linarith

private lemma two_mul_card_le_of_singleCopyCount_gt {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {ω₀ : Ω₀} (u : Sym2 ℕ → ℝ)
    (hM : (copyConst F : ℝ) * ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) <
      (singleCopyCount F X Q (ω₀, u) : ℝ)) : 2 * Fintype.card W ≤ X ω₀ := by
  by_contra hX
  have hch := Nat.choose_le_choose (Fintype.card W) (Nat.le_of_not_ge hX)
  have h1 : (singleCopyCount F X Q (ω₀, u) : ℝ) ≤
      (copyConst F : ℝ) * ((X ω₀).choose (Fintype.card W) : ℝ) := by
    rw [mul_comm]; exact_mod_cast singleCopyCount_le_choose_mul_copyConst F X Q (ω₀, u)
  linarith [h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hch) (Nat.cast_nonneg _))]

private lemma measurable_singleCopyCount_real {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    Measurable (fun ω : LayerSample Ω₀ ↦ (singleCopyCount F X Q ω : ℝ)) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)

private lemma measurable_condExp_fst {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    Measurable (fun ω : LayerSample Ω₀ ↦ condExpCopyCount F X Q ω.1) :=
  (measurable_condExpCopyCount F hXQ).comp measurable_fst

private lemma layerMeasure_real_eq_integral {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {E : Set (LayerSample Ω₀)} (hE : MeasurableSet E) :
    (layerMeasure P₀).real E = ∫ ω₀, edgeThresholdMeasure.real {u | (ω₀, u) ∈ E} ∂P₀ := by
  rw [measureReal_def, layerMeasure_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left hE).aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top edgeThresholdMeasure _)]; rfl

private lemma integrable_measureReal_fiber {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {E : Set (LayerSample Ω₀)} (hE : MeasurableSet E) :
    Integrable (fun ω₀ ↦ edgeThresholdMeasure.real {u | (ω₀, u) ∈ E}) P₀ :=
  Integrable.of_bound ((measurable_measure_prodMk_left hE).ennreal_toReal).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma layerMeasure_real_fst_preimage {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {S : Set Ω₀} (hS : MeasurableSet S) :
    (layerMeasure P₀).real {ω : LayerSample Ω₀ | ω.1 ∈ S} = P₀.real S := by
  rw [layerMeasure_def]; exact measurePreserving_fst.measureReal_preimage hS.nullMeasurableSet

private lemma measureReal_preimage_bernoulliGraphAt {x : ℕ} (q : unitInterval)
    (T : Set (SimpleGraph (Fin x))) :
    edgeThresholdMeasure.real (bernoulliGraphAt x q ⁻¹' T) = G(Fin x, q).real T := by
  rw [← map_measureReal_apply (measurable_bernoulliGraphAt x q) (Set.toFinite T).measurableSet,
    (hasLaw_bernoulliGraphAt x q).map_eq]

private lemma integral_comp_bernoulliGraphAt {x : ℕ} (q : unitInterval)
    (g : SimpleGraph (Fin x) → ℝ) :
    ∫ u, g (bernoulliGraphAt x q u) ∂edgeThresholdMeasure = ∫ G, g G ∂G(Fin x, q) := by
  rw [← (hasLaw_bernoulliGraphAt x q).map_eq, integral_map
    (hasLaw_bernoulliGraphAt x q).aemeasurable (measurable_of_countable g).aestronglyMeasurable]

private lemma copyCount_le_top_real {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    (G.copyCount F : ℝ) ≤ ((⊤ : SimpleGraph V).copyCount F : ℝ) := by
  classical
  refine Nat.cast_le.mpr ?_
  rw [copyCount_eq_card_top_subgraphs, copyCount_eq_card_top_subgraphs]
  exact Finset.card_le_card fun H hH ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    exact ⟨hH.1, hH.2.trans (by simp)⟩

private lemma memLp_copyCountReal {W : Type*} (F : SimpleGraph W)
    (x : ℕ) (q : unitInterval) :
    MemLp (fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ)) 2 G(Fin x, q) :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
    ((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ) (Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact copyCount_le_top_real G F)

private lemma integrable_singleCopyCount_fiber {W Ω₀ : Type*} [Finite W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    Integrable (fun u ↦ (singleCopyCount F X Q (ω₀, u) : ℝ)) edgeThresholdMeasure := by
  let _ : Fintype W := Fintype.ofFinite W
  simp_rw [singleCopyCount_def]
  exact Integrable.of_bound ((measurable_of_countable (fun G : SimpleGraph (Fin (X ω₀)) ↦
      (G.copyCount F : ℝ))).comp (measurable_bernoulliGraphAt (X ω₀) (Q ω₀))).aestronglyMeasurable
    (((X ω₀).choose (Fintype.card W) : ℝ) * (copyConst F : ℝ)) (Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast singleCopyCount_le_choose_mul_copyConst F X Q (ω₀, u))

private lemma integral_singleCopyCount_fiber {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) :
    ∫ u, (singleCopyCount F X Q (ω₀, u) : ℝ) ∂edgeThresholdMeasure = condExpCopyCount F X Q ω₀ := by
  simp_rw [singleCopyCount_def]
  rw [integral_comp_bernoulliGraphAt (Q ω₀) (fun G ↦ (G.copyCount F : ℝ)),
    integral_copyCount_binomialRandom_eq, condExpCopyCount_def]

private lemma binomialRandom_real_copyCount_gt_zero {W : Type*} {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (x : ℕ) {q : unitInterval} (hq0 : (q : ℝ) = 0) {r : ℝ} (hr : 0 ≤ r) :
    (G(Fin x, q)).real {G : SimpleGraph (Fin x) | r < (G.copyCount F : ℝ)} = 0 := by
  rw [show q = 0 from Subtype.ext hq0, binomialRandom_zero, measureReal_def,
    Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
  have hbot : (⊥ : SimpleGraph (Fin x)).copyCount F = 0 := by
    by_contra hne; obtain ⟨φ⟩ := SimpleGraph.copyCount_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨e, he⟩ := hF; induction e using Sym2.ind with | _ a b =>
    exact (SimpleGraph.bot_adj (φ a) (φ b)).mp (φ.toHom.map_rel ((SimpleGraph.mem_edgeSet _).mp he))
  simp [Set.indicator_of_notMem (by simp [hbot, hr] :
    (⊥ : SimpleGraph (Fin x)) ∉ {G : SimpleGraph (Fin x) | r < (G.copyCount F : ℝ)})]

private lemma fiber_chebyshev_psi_le {W Ω₀ : Type*} [Fintype W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀)
    {S : Set (Sym2 ℕ → ℝ)} {r : ℝ} (hr : 0 < r)
    (hsub : ∀ u ∈ S, r ≤ |(singleCopyCount F X Q (ω₀, u) : ℝ) - condExpCopyCount F X Q ω₀|) :
    edgeThresholdMeasure.real S ≤
      subgraphVarianceConst F * (subgraphPsi F (X ω₀) (Q ω₀ : ℝ)) ^ 2 /
        (subgraphPhi F (X ω₀) (Q ω₀ : ℝ) * r ^ 2) := by
  have hsub' : S ⊆ (bernoulliGraphAt (X ω₀) (Q ω₀)) ⁻¹' {G : SimpleGraph (Fin (X ω₀)) |
      r ≤ |(G.copyCount F : ℝ) - ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀)|} := fun u hu ↦ by
    have h := hsub u hu
    rwa [singleCopyCount_def, condExpCopyCount_def, ← integral_copyCount_binomialRandom_eq] at h
  have hch : edgeThresholdMeasure.real S ≤
      Var[fun G : SimpleGraph (Fin (X ω₀)) ↦ (G.copyCount F : ℝ); G(Fin (X ω₀), Q ω₀)] / r ^ 2 := by
    refine (measureReal_mono hsub' (measure_ne_top _ _)).trans ?_
    rw [measureReal_preimage_bernoulliGraphAt, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      (meas_ge_le_variance_div_sq (memLp_copyCountReal F (X ω₀) (Q ω₀)) hr)
  have hvar := variance_copyCount_binomialRandom_le (V := Fin (X ω₀)) hF (Q ω₀)
  rw [Fintype.card_fin] at hvar
  refine hch.trans
    ((div_le_div_of_nonneg_right (hvar.trans ?_) (sq_nonneg r)).trans_eq (div_div _ _ _))
  have hPhi_nn : 0 ≤ subgraphPhi F (X ω₀) (Q ω₀ : ℝ) := subgraphPhi_nonneg F _ (Q ω₀).2.1
  have hnum_nn : 0 ≤ subgraphVarianceConst F * (subgraphPsi F (X ω₀) (Q ω₀ : ℝ)) ^ 2 :=
    mul_nonneg (subgraphVarianceConst_nonneg F) (sq_nonneg _)
  calc subgraphVarianceConst F * (subgraphPsi F (X ω₀) (Q ω₀ : ℝ)) ^ 2 *
        (1 - (Q ω₀ : ℝ)) / subgraphPhi F (X ω₀) (Q ω₀ : ℝ)
      ≤ subgraphVarianceConst F * (subgraphPsi F (X ω₀) (Q ω₀ : ℝ)) ^ 2 * 1 /
          subgraphPhi F (X ω₀) (Q ω₀ : ℝ) := by gcongr; linarith [(Q ω₀).2.1]
    _ = subgraphVarianceConst F * (subgraphPsi F (X ω₀) (Q ω₀ : ℝ)) ^ 2 /
          subgraphPhi F (X ω₀) (Q ω₀ : ℝ) := by ring

private lemma two_div_natCard_le_one {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F.edgeSet.Nonempty) : (2 : ℝ) / (Nat.card W : ℝ) ≤ 1 := by
  let _ : Fintype W := Fintype.ofFinite W
  have hW2 := two_le_card_of_edgeSet_nonempty hF
  have hW_pos : (0 : ℝ) < (Nat.card W : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast (by omega : 0 < Fintype.card W)
  rw [div_le_one hW_pos, Nat.card_eq_fintype_card]; exact_mod_cast hW2

private lemma subgraphPhi_ge_of_psi_le_one {W : Type*} [Finite W] {F : SimpleGraph W}
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) (x : ℕ) {q : unitInterval}
    (hψ : subgraphPsi F x (q : ℝ) ≤ 1) : subgraphPsi F x (q : ℝ) ≤ subgraphPhi F x (q : ℝ) := by
  let _ : Fintype W := Fintype.ofFinite W
  have hmin := min_rpow_le_subgraphPhi_of_isDensityBalanced hbal hF x q.2.1 q.2.2
  have hle : subgraphPsi F x (q : ℝ) ≤
      (subgraphPsi F x (q : ℝ)) ^ ((2 : ℝ) / (Nat.card W : ℝ)) := by
    rcases eq_or_lt_of_le (subgraphPsi_nonneg F x q.2.1) with h0 | hpos
    · have hW0 : (Nat.card W : ℝ) ≠ 0 := by
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast (by have := two_le_card_of_edgeSet_nonempty hF; omega : Fintype.card W ≠ 0)
      rw [← h0, Real.zero_rpow (div_ne_zero two_ne_zero hW0)]
    · conv_lhs => rw [← Real.rpow_one (subgraphPsi F x (q : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_ge hpos hψ (two_div_natCard_le_one hF)
  rwa [min_eq_right hle] at hmin

private lemma subgraphPhi_ge_of_one_le_psi {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) (x : ℕ) {q : unitInterval}
    (hψ : 1 ≤ subgraphPsi F x (q : ℝ)) :
    (subgraphPsi F x (q : ℝ)) ^ ((2 : ℝ) / (Fintype.card W : ℝ)) ≤ subgraphPhi F x (q : ℝ) := by
  have hmin := min_rpow_le_subgraphPhi_of_isDensityBalanced hbal hF x q.2.1 q.2.2
  have hle : (subgraphPsi F x (q : ℝ)) ^ ((2 : ℝ) / (Nat.card W : ℝ)) ≤
      subgraphPsi F x (q : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (subgraphPsi F x (q : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le hψ (two_div_natCard_le_one hF)
  rwa [min_eq_left hle, Nat.card_eq_fintype_card] at hmin

private lemma psi_sq_div_phi_le_one {W : Type*} [Finite W] {F : SimpleGraph W}
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) (x : ℕ) {q : unitInterval}
    (hq_pos : 0 < (q : ℝ)) (hx_pos : 0 < x) (hψ : subgraphPsi F x (q : ℝ) ≤ 1) :
    (subgraphPsi F x (q : ℝ)) ^ 2 / subgraphPhi F x (q : ℝ) ≤ 1 := by
  have hΨ_pos : 0 < subgraphPsi F x (q : ℝ) := subgraphPsi_pos F hx_pos hq_pos
  calc (subgraphPsi F x (q : ℝ)) ^ 2 / subgraphPhi F x (q : ℝ)
      ≤ (subgraphPsi F x (q : ℝ)) ^ 2 / subgraphPsi F x (q : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hΨ_pos (subgraphPhi_ge_of_psi_le_one hbal hF x hψ)
    _ = subgraphPsi F x (q : ℝ) := by rw [sq, mul_div_cancel_left₀ _ hΨ_pos.ne']
    _ ≤ 1 := hψ

private lemma rpow_two_div_card_le_phi_of_one_le_psi {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) (x : ℕ) {q : unitInterval} {y : ℝ}
    (hy0 : 0 ≤ y) (hψ : 1 ≤ subgraphPsi F x (q : ℝ)) (hyψ : y ≤ subgraphPsi F x (q : ℝ)) :
    y ^ ((2 : ℝ) / (Fintype.card W : ℝ)) ≤ subgraphPhi F x (q : ℝ) :=
  (Real.rpow_le_rpow hy0 hyψ (by positivity)).trans (subgraphPhi_ge_of_one_le_psi hbal hF x hψ)

private lemma integrableOn_singleCopyCount_of_bound {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {S : Set (LayerSample Ω₀)} (hS : MeasurableSet S) (R : ℝ)
    (hbd : ∀ ω ∈ S, (singleCopyCount F X Q ω : ℝ) ≤ R) :
    IntegrableOn (fun ω : LayerSample Ω₀ ↦ (singleCopyCount F X Q ω : ℝ)) S (layerMeasure P₀) :=
  Integrable.of_bound (measurable_singleCopyCount_real F hXQ).aestronglyMeasurable R
    (by filter_upwards [ae_restrict_mem hS] with ω hω
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hbd ω hω)

private lemma measureReal_condExpCopyCount_Ioc {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {a b : ℝ} (hab : a ≤ b) :
    P₀.real {ω₀ | a < condExpCopyCount F X Q ω₀ ∧ condExpCopyCount F X Q ω₀ ≤ b} =
      P₀.real {ω₀ | a < condExpCopyCount F X Q ω₀} -
        P₀.real {ω₀ | b < condExpCopyCount F X Q ω₀} := by
  rw [show {ω₀ | a < condExpCopyCount F X Q ω₀ ∧ condExpCopyCount F X Q ω₀ ≤ b} =
      {ω₀ | a < condExpCopyCount F X Q ω₀} \ {ω₀ | b < condExpCopyCount F X Q ω₀} by
    ext ω₀; simp [not_lt], measureReal_sdiff (μ := P₀) (fun _ hω₀ ↦ hab.trans_lt hω₀)
    (s₂ := {ω₀ | b < condExpCopyCount F X Q ω₀})
    ((measurable_condExpCopyCount F hXQ) measurableSet_Ioi)]

end FiberBridge

/-! ### 3. Lemma 5: Regularly Varying Copy-Count Tail Transfer -/

section LemmaStable

private lemma tendsto_rpow_mul_lower_err_zero {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {α ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {ω : LayerSample Ω₀ |
        t < (1 - ε) * condExpCopyCount F X Q ω.1 ∧
          (singleCopyCount F X Q ω : ℝ) ≤ (1 - ε) * condExpCopyCount F X Q ω.1})
      atTop (𝓝 0) := by
  let v : ℕ := Fintype.card W; let C_v : ℝ := subgraphVarianceIntegralConst F
  have hC_pos : 0 < C_v := subgraphVarianceIntegralConst_pos hF
  let M₀ : ℝ := (copyConst F : ℝ) * ((2 * v).choose v : ℝ)
  let c₀ : ℝ := ε ^ 2 / (2 * (C_v + 2 * (v : ℝ) ^ 2)); have hc₀ : 0 < c₀ := by positivity
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have := two_le_card_of_edgeSet_nonempty hF; exact_mod_cast (by omega : 0 < v)
  have hlim_exp : Tendsto (fun t : ℝ ↦ t ^ α * Real.exp (-c₀ * t ^ ((1 : ℝ) / (v : ℝ))))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun u : ℝ ↦ u ^ (α * (v : ℝ)) * Real.exp (-c₀ * u)) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α * (v : ℝ)) c₀ hc₀
    refine (hsub.comp (tendsto_rpow_atTop (div_pos one_pos hv_pos))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul ht, show (1 : ℝ) / (v : ℝ) * (α * (v : ℝ)) = α by field_simp [hv_pos.ne']]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact mul_nonneg (Real.rpow_nonneg ht α) measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (max M₀ 1)] with t ht
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have htM : M₀ < t := lt_of_le_of_lt (le_max_left _ _) ht
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le α)
  let E : Set (LayerSample Ω₀) := {ω | t < (1 - ε) * condExpCopyCount F X Q ω.1 ∧
    (singleCopyCount F X Q ω : ℝ) ≤ (1 - ε) * condExpCopyCount F X Q ω.1}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const (measurable_const.mul (measurable_condExp_fst F hXQ))).inter
      (measurableSet_le (measurable_singleCopyCount_real F hXQ)
        (measurable_const.mul (measurable_condExp_fst F hXQ)))
  rw [layerMeasure_real_eq_integral P₀ hE_meas]
  calc ∫ ω₀, edgeThresholdMeasure.real {u | (ω₀, u) ∈ E} ∂P₀
      ≤ ∫ _ω₀ : Ω₀, Real.exp (-c₀ * t ^ ((1 : ℝ) / (v : ℝ))) ∂P₀ := by
        refine integral_mono (integrable_measureReal_fiber P₀ hE_meas) (integrable_const _)
          fun ω₀ ↦ ?_
        by_cases hcond : t < (1 - ε) * condExpCopyCount F X Q ω₀
        · have hNstar_gt : t < condExpCopyCount F X Q ω₀ := hcond.trans_le
            (mul_le_of_le_one_left (condExpCopyCount_nonneg F X Q ω₀) (by linarith))
          have h2v := two_mul_card_le_of_condExp_gt hF X Q (htM.trans hNstar_gt)
          have hset : {u : Sym2 ℕ → ℝ | (ω₀, u) ∈ E} =
              (bernoulliGraphAt (X ω₀) (Q ω₀)) ⁻¹' {G : SimpleGraph (Fin (X ω₀)) |
                (G.copyCount F : ℝ) ≤
                  (1 - ε) * ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀)} := by
            ext u; simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, singleCopyCount_def,
              integral_copyCount_binomialRandom_eq, condExpCopyCount_def]
            exact and_iff_right hcond
          rw [hset, measureReal_preimage_bernoulliGraphAt]
          refine (binomialRandom_real_copyCount_le_janson_subgraphPhi (Q ω₀) h2v.2 hF
            (by simpa [Nat.card_eq_fintype_card] using h2v.1) hε0.le).trans ?_
          rw [Real.exp_le_exp, Fintype.card_fin, Nat.card_eq_fintype_card]
          have hpsi_gt : t < subgraphPsi F (X ω₀) (Q ω₀ : ℝ) :=
            hNstar_gt.trans_le (condExpCopyCount_le_subgraphPsi _ _ _ _)
          have hPhi_ge : t ^ ((1 : ℝ) / (v : ℝ)) ≤ subgraphPhi F (X ω₀) (Q ω₀ : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le ht1.le
              (div_le_div_of_nonneg_right (by norm_num) hv_pos.le)).trans
              (rpow_two_div_card_le_phi_of_one_le_psi hbal hF (X ω₀) ht0.le
                (ht1.le.trans hpsi_gt.le) hpsi_gt.le)
          have ht_pos : 0 < t ^ ((1 : ℝ) / (v : ℝ)) := Real.rpow_pos_of_pos ht0 _
          have hX_gt : t ^ ((1 : ℝ) / (v : ℝ)) < (X ω₀ : ℝ) :=
            (Real.rpow_lt_rpow ht0.le (hNstar_gt.trans_le (condExpCopyCount_le_pow_card _ _ _ _))
              (div_pos one_pos hv_pos)).trans_eq (by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
                mul_inv_cancel₀ hv_pos.ne', Real.rpow_one])
          have hX_sub : (1 / 2 : ℝ) * t ^ ((1 : ℝ) / (v : ℝ)) < (X ω₀ : ℝ) - (v : ℝ) := by
            have : (2 * v : ℝ) ≤ (X ω₀ : ℝ) := by exact_mod_cast h2v.1
            linarith
          have hden_le : C_v / subgraphPhi F (X ω₀) (Q ω₀ : ℝ) +
              (v : ℝ) ^ 2 / ((X ω₀ : ℝ) - (v : ℝ)) ≤
              (C_v + 2 * (v : ℝ) ^ 2) / t ^ ((1 : ℝ) / (v : ℝ)) := by
            rw [add_div]
            exact add_le_add (div_le_div_of_nonneg_left hC_pos.le ht_pos hPhi_ge)
              ((div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hX_sub.le).trans_eq
                (by ring))
          have hden_pos : 0 < C_v / subgraphPhi F (X ω₀) (Q ω₀ : ℝ) +
              (v : ℝ) ^ 2 / ((X ω₀ : ℝ) - (v : ℝ)) := by
            have := lt_of_lt_of_le ht_pos hPhi_ge; have := hv_pos
            have : 0 < (X ω₀ : ℝ) - (v : ℝ) := by linarith
            positivity
          calc -ε ^ 2 / (2 * (C_v / subgraphPhi F (X ω₀) (Q ω₀ : ℝ) +
                (v : ℝ) ^ 2 / ((X ω₀ : ℝ) - (v : ℝ))))
              ≤ -ε ^ 2 / (2 * ((C_v + 2 * (v : ℝ) ^ 2) / t ^ ((1 : ℝ) / (v : ℝ)))) := by
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                  (mul_le_mul_of_nonneg_left hden_le two_pos.le)
            _ = -c₀ * t ^ ((1 : ℝ) / (v : ℝ)) := by dsimp only [c₀]; field_simp [ht_pos.ne']
        · rw [show {u : Sym2 ℕ → ℝ | (ω₀, u) ∈ E} = ∅ by ext u; simp [E, hcond], measureReal_empty]
          exact (Real.exp_pos _).le
    _ = Real.exp (-c₀ * t ^ ((1 : ℝ) / (v : ℝ))) := by rw [integral_const, probReal_univ, one_smul]

private lemma upper_err_fiber_bound {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval)
    {δ η t s : ℝ} (hη : 0 < η) (hs1 : 1 < s)
    (htM : (copyConst F : ℝ) * ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) < t)
    (q : ℕ) (ω₀ : Ω₀) :
    edgeThresholdMeasure.real {u : Sym2 ℕ → ℝ |
        t < (singleCopyCount F X Q (ω₀, u) : ℝ) ∧
          s < (singleCopyCount F X Q (ω₀, u) : ℝ) - condExpCopyCount F X Q ω₀ ∧
          η * condExpCopyCount F X Q ω₀ < s} ≤
      subgraphVarianceConst F * s ^ (-2 : ℝ) + subgraphVarianceConst F * s ^ (2 * δ - 2) +
      (subgraphMomentIntegralConst F q / η ^ (2 * q)) *
        s ^ (-2 * (q : ℝ) * δ / (Fintype.card W : ℝ)) := by
  let v : ℕ := Fintype.card W; have hs0 : 0 < s := zero_lt_one.trans hs1
  let C₁ : ℝ := subgraphVarianceConst F; let C₂ : ℝ := subgraphMomentIntegralConst F q / η ^ (2 * q)
  have hC1 : 0 ≤ C₁ := subgraphVarianceConst_nonneg F
  have hC2 : 0 ≤ C₂ := div_nonneg (subgraphMomentIntegralConst_nonneg F q) (by positivity)
  have hsum_nn : 0 ≤ C₁ * s ^ (-2 : ℝ) + C₁ * s ^ (2 * δ - 2) +
      C₂ * s ^ (-2 * (q : ℝ) * δ / (v : ℝ)) := by positivity
  let S : Set (Sym2 ℕ → ℝ) := {u | t < (singleCopyCount F X Q (ω₀, u) : ℝ) ∧
    s < (singleCopyCount F X Q (ω₀, u) : ℝ) - condExpCopyCount F X Q ω₀ ∧
    η * condExpCopyCount F X Q ω₀ < s}
  change edgeThresholdMeasure.real S ≤ _
  by_cases hX2v : 2 * v ≤ X ω₀
  · by_cases hq0 : (Q ω₀ : ℝ) = 0
    · have h0 : edgeThresholdMeasure.real S = 0 := le_antisymm
        ((measureReal_mono (s₂ := (bernoulliGraphAt (X ω₀) (Q ω₀)) ⁻¹'
          {G : SimpleGraph (Fin (X ω₀)) | t < (G.copyCount F : ℝ)})
          (fun _ (hu : _ ∈ S) ↦ hu.1) (measure_ne_top _ _)).trans_eq (by
          rw [measureReal_preimage_bernoulliGraphAt]
          exact binomialRandom_real_copyCount_gt_zero hF (X ω₀) hq0
            (lt_of_le_of_lt (by positivity) htM).le)) measureReal_nonneg
      rw [h0]; exact hsum_nn
    · have hq_pos : 0 < (Q ω₀ : ℝ) := lt_of_le_of_ne (Q ω₀).2.1 (Ne.symm hq0)
      have hX_pos : 0 < X ω₀ := by have := two_le_card_of_edgeSet_nonempty hF; omega
      let Ψ : ℝ := subgraphPsi F (X ω₀) (Q ω₀ : ℝ); let Φ : ℝ := subgraphPhi F (X ω₀) (Q ω₀ : ℝ)
      have hΨ_pos : 0 < Ψ := subgraphPsi_pos F hX_pos hq_pos
      have hch := fun (hsub : ∀ u ∈ S, s ≤ |(singleCopyCount F X Q (ω₀, u) : ℝ) -
          condExpCopyCount F X Q ω₀|) ↦ fiber_chebyshev_psi_le hF X Q ω₀ hs0 hsub
      by_cases hΨ1 : Ψ ≤ 1
      · have hle1 : edgeThresholdMeasure.real S ≤ C₁ * s ^ (-2 : ℝ) := by
          refine (hch fun u hu ↦ hu.2.1.le.trans (le_abs_self _)).trans ?_
          have hpsi_div := psi_sq_div_phi_le_one hbal hF (X ω₀) hq_pos hX_pos hΨ1
          calc C₁ * Ψ ^ 2 / (Φ * s ^ 2) = C₁ * (Ψ ^ 2 / Φ) / s ^ 2 := by ring
            _ ≤ C₁ * 1 / s ^ 2 := div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpsi_div hC1) (sq_nonneg s)
            _ = C₁ * s ^ (-2 : ℝ) := by
                rw [mul_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
                  Real.rpow_natCast, div_eq_mul_inv]
        linarith [show 0 ≤ C₁ * s ^ (2 * δ - 2) by positivity,
          show 0 ≤ C₂ * s ^ (-2 * (q : ℝ) * δ / (v : ℝ)) by positivity]
      · push Not at hΨ1
        have hPhi_ge := subgraphPhi_ge_of_one_le_psi hbal hF (X ω₀) hΨ1.le
        have hPhi1 : 1 ≤ Φ := (Real.one_le_rpow hΨ1.le (by positivity)).trans hPhi_ge
        by_cases hΨs : Ψ ≤ s ^ δ
        · have hle2 : edgeThresholdMeasure.real S ≤ C₁ * s ^ (2 * δ - 2) := by
            refine (hch fun u hu ↦ hu.2.1.le.trans (le_abs_self _)).trans ?_
            have hnum : C₁ * Ψ ^ 2 / (Φ * s ^ 2) ≤ C₁ * (s ^ δ) ^ 2 / (1 * s ^ 2) :=
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨ_pos.le hΨs 2) hC1)
                (mul_nonneg (zero_le_one.trans hPhi1) (sq_nonneg s))).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_right hPhi1 (sq_nonneg s)))
            refine hnum.trans_eq ?_
            rw [one_mul, ← Real.rpow_natCast (s ^ δ) 2, ← Real.rpow_mul hs0.le,
              ← Real.rpow_natCast s 2, div_eq_mul_inv, ← Real.rpow_neg hs0.le, mul_assoc,
              ← Real.rpow_add hs0]; congr 2; ring
          linarith [show 0 ≤ C₁ * s ^ (-2 : ℝ) by positivity,
            show 0 ≤ C₂ * s ^ (-2 * (q : ℝ) * δ / (v : ℝ)) by positivity]
        · push Not at hΨs
          by_cases hηN : η * condExpCopyCount F X Q ω₀ < s
          · have hsub : S ⊆ (bernoulliGraphAt (X ω₀) (Q ω₀)) ⁻¹'
                {G : SimpleGraph (Fin (X ω₀)) |
                  η * ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀) ≤
                    |(G.copyCount F : ℝ) -
                      ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀)|} := fun u hu ↦ by
              simp only [S, Set.mem_ofPred_eq, Set.mem_preimage,
                integral_copyCount_binomialRandom_eq, ← condExpCopyCount_def] at hu ⊢
              exact hηN.le.trans (hu.2.1.le.trans (le_abs_self _))
            have hup := binomialRandom_real_abs_copyCount_sub_integral_ge_le (V := Fin (X ω₀)) hF
              (by simpa [Nat.card_eq_fintype_card] using (by omega : Fintype.card W ≤ X ω₀))
              q (Q ω₀) (by simpa [Fintype.card_fin] using hPhi1) hη
            have hPhi_pow : s ^ (2 * (q : ℝ) * δ / (v : ℝ)) ≤
                (subgraphPhi F (Fintype.card (Fin (X ω₀))) (Q ω₀ : ℝ)) ^ q := by
              rw [Fintype.card_fin]
              have h1 : s ^ (2 * δ / (v : ℝ)) ≤ Φ := by
                have h2 := rpow_two_div_card_le_phi_of_one_le_psi hbal hF (X ω₀)
                  (Real.rpow_nonneg hs0.le _) hΨ1.le hΨs.le
                rwa [← Real.rpow_mul hs0.le, show δ * ((2 : ℝ) / (v : ℝ)) =
                  2 * δ / (v : ℝ) by ring] at h2
              exact (by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; congr 1; ring :
                s ^ (2 * (q : ℝ) * δ / (v : ℝ)) = (s ^ (2 * δ / (v : ℝ))) ^ q).trans_le
                (pow_le_pow_left₀ (Real.rpow_nonneg hs0.le _) h1 q)
            have hle3 : edgeThresholdMeasure.real S ≤
                C₂ * s ^ (-2 * (q : ℝ) * δ / (v : ℝ)) := by
              refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
              rw [measureReal_preimage_bernoulliGraphAt]; refine hup.trans ?_
              have hs_pow_pos : 0 < s ^ (2 * (q : ℝ) * δ / (v : ℝ)) := Real.rpow_pos_of_pos hs0 _
              calc subgraphMomentIntegralConst F q /
                    (η ^ (2 * q) * (subgraphPhi F (Fintype.card (Fin (X ω₀))) (Q ω₀ : ℝ)) ^ q)
                  ≤ subgraphMomentIntegralConst F q /
                      (η ^ (2 * q) * s ^ (2 * (q : ℝ) * δ / (v : ℝ))) := by
                    gcongr; exact subgraphMomentIntegralConst_nonneg F q
                _ = C₂ * s ^ (-2 * (q : ℝ) * δ / (v : ℝ)) := by
                    dsimp only [C₂]
                    rw [show -2 * (q : ℝ) * δ / (v : ℝ) = -(2 * (q : ℝ) * δ / (v : ℝ)) by ring,
                      Real.rpow_neg hs0.le, div_eq_mul_inv, mul_inv]; ring
            linarith [show 0 ≤ C₁ * s ^ (-2 : ℝ) by positivity,
              show 0 ≤ C₁ * s ^ (2 * δ - 2) by positivity]
          · rw [show S = ∅ by ext u; simp [S, hηN], measureReal_empty]; exact hsum_nn
  · have hemp : S = ∅ := by
      ext u; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hu ↦ hX2v (two_mul_card_le_of_singleCopyCount_gt F X Q u (htM.trans hu.1))
    rw [hemp, measureReal_empty]; exact hsum_nn

private lemma tendsto_rpow_mul_upper_err_zero {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {a α ε : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hε0 : 0 < ε)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {ω : LayerSample Ω₀ |
        t < (singleCopyCount F X Q ω : ℝ) ∧
          ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1})
      atTop (𝓝 0) := by
  let v : ℕ := Fintype.card W
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have := two_le_card_of_edgeSet_nonempty hF; exact_mod_cast (by omega : 0 < v)
  let M₀ : ℝ := (copyConst F : ℝ) * ((2 * v).choose v : ℝ); let δ : ℝ := (2 - α) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let q : ℕ := Nat.ceil (α * (v : ℝ) / (2 * δ)) + 1
  have hq_gt : α * (v : ℝ) / (2 * δ) < (q : ℝ) :=
    (Nat.le_ceil _).trans_lt (by dsimp only [q]; push_cast; linarith)
  have hIci_tail : Tendsto (fun y : ℝ ↦ y ^ α * P₀.real {ω₀ | y ≤ condExpCopyCount F X Q ω₀})
      atTop (𝓝 a) :=
    (tendsto_rpow_mul_Ici_of_Ioi (μ := P₀.map (condExpCopyCount F X Q)) (α := α) (a := a)
      (htail.congr fun y ↦ by
        rw [map_measureReal_apply (measurable_condExpCopyCount F hXQ) measurableSet_Ioi]
        rfl)).congr fun y ↦ by
      rw [map_measureReal_apply (measurable_condExpCopyCount F hXQ) measurableSet_Ici]; rfl
  have hE31_lim : ∀ η : ℝ, 0 < η →
      Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {ω : LayerSample Ω₀ |
          t < (singleCopyCount F X Q ω : ℝ) ∧
            ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1 ∧
            η * condExpCopyCount F X Q ω.1 < ε * t}) atTop (𝓝 0) := by
    intro η hη
    let C₁ : ℝ := subgraphVarianceConst F
    let C₂ : ℝ := subgraphMomentIntegralConst F q / η ^ (2 * q)
    let bound : ℝ → ℝ := fun t ↦
      (ε ^ (-α) * C₁) * (ε * t) ^ (α - 2) + (ε ^ (-α) * C₁) * (ε * t) ^ (α + 2 * δ - 2) +
      (ε ^ (-α) * C₂) * (ε * t) ^ (α - 2 * (q : ℝ) * δ / (v : ℝ))
    have hbd_lim : Tendsto bound atTop (𝓝 0) := by
      have hterm : ∀ {r C : ℝ}, 0 < -r →
          Tendsto (fun t : ℝ ↦ (ε ^ (-α) * C) * (ε * t) ^ r) atTop (𝓝 0) := fun {r C} hr ↦ by
        simpa only [Function.comp_apply, id_eq, mul_zero] using
          (((tendsto_rpow_neg_atTop hr).congr fun x ↦ by rw [neg_neg]).comp
            (tendsto_id.const_mul_atTop hε0)).const_mul (ε ^ (-α) * C)
      have hexp3 : 0 < -(α - 2 * (q : ℝ) * δ / (v : ℝ)) := by
        have := (div_lt_iff₀ (mul_pos two_pos hδ)).mp hq_gt
        have := (lt_div_iff₀ hv_pos).mpr (by linarith : α * (v : ℝ) < 2 * (q : ℝ) * δ); linarith
      simpa only [add_zero] using ((hterm (by linarith : 0 < -(α - 2))).add
        (hterm (by dsimp only [δ]; linarith : 0 < -(α + 2 * δ - 2)))).add (hterm hexp3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_lim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (Real.rpow_nonneg ht α) measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (max M₀ (1 / ε))] with t ht
    have htM : M₀ < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hs1 : 1 < ε * t := (mul_one_div_cancel hε0.ne').symm.trans_lt
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) ht) hε0)
    have hs0 : 0 < ε * t := zero_lt_one.trans hs1
    have ht0 : 0 < t := pos_of_mul_pos_right hs0 hε0.le
    let E₁ : Set (LayerSample Ω₀) := {ω | t < (singleCopyCount F X Q ω : ℝ) ∧
      ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1 ∧
      η * condExpCopyCount F X Q ω.1 < ε * t}
    have hE₁_m : MeasurableSet E₁ :=
      (measurableSet_lt measurable_const (measurable_singleCopyCount_real F hXQ)).inter
        ((measurableSet_lt measurable_const
            ((measurable_singleCopyCount_real F hXQ).sub (measurable_condExp_fst F hXQ))).inter
          (measurableSet_lt (measurable_const.mul (measurable_condExp_fst F hXQ)) measurable_const))
    have hmeas_E₁ : (layerMeasure P₀).real E₁ ≤ C₁ * (ε * t) ^ (-2 : ℝ) +
        C₁ * (ε * t) ^ (2 * δ - 2) + C₂ * (ε * t) ^ (-2 * (q : ℝ) * δ / (v : ℝ)) := by
      rw [layerMeasure_real_eq_integral P₀ hE₁_m]
      exact (integral_mono (integrable_measureReal_fiber P₀ hE₁_m) (integrable_const _)
        (fun ω₀ ↦ upper_err_fiber_bound F hbal hF X Q hη hs1 htM q ω₀)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have ht_pow : t ^ α = ε ^ (-α) * (ε * t) ^ α := by
      rw [Real.mul_rpow hε0.le ht0.le, ← mul_assoc, ← Real.rpow_add hε0, neg_add_cancel,
        Real.rpow_zero, one_mul]
    have hmul : ∀ {C r : ℝ}, (ε ^ (-α) * (ε * t) ^ α) * (C * (ε * t) ^ r) =
        (ε ^ (-α) * C) * (ε * t) ^ (α + r) := fun {C r} ↦ by
      rw [mul_mul_mul_comm, ← Real.rpow_add hs0]
    exact (mul_le_mul_of_nonneg_left hmeas_E₁ (Real.rpow_nonneg ht0.le α)).trans_eq (by
      rw [ht_pow]; dsimp only [bound]; simp_rw [mul_add, hmul]
      rw [show α + -2 = α - 2 by ring, show α + (2 * δ - 2) = α + 2 * δ - 2 by ring,
        show α + -2 * (q : ℝ) * δ / (v : ℝ) = α - 2 * (q : ℝ) * δ / (v : ℝ) by ring])
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hl.trans_le (mul_nonneg (Real.rpow_nonneg ht α) measureReal_nonneg)
  · have hη_lim : Tendsto (fun η : ℝ ↦ (η / ε) ^ α * a) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun η : ℝ ↦ η / ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.div_const ε).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [Function.comp_def, Real.zero_rpow hα0.ne', zero_mul] using
        ((Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp hdiv).mul_const a
    obtain ⟨η, hηIoo, hη_lt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      (hη_lim.eventually (gt_mem_nhds hu))).exists
    have hE32_lim :
        Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | ε * t / η ≤ condExpCopyCount F X Q ω₀})
          atTop (𝓝 ((η / ε) ^ α * a)) := by
      have hdiv : Tendsto (fun t : ℝ ↦ ε * t / η) atTop atTop :=
        (tendsto_id.const_mul_atTop (div_pos hε0 hηIoo.1)).congr fun t ↦ by simp only [id_eq]; ring
      refine ((hIci_tail.comp hdiv).const_mul ((η / ε) ^ α)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, ← mul_assoc]; congr 1
      rw [← Real.mul_rpow (div_pos hηIoo.1 hε0).le (div_pos (mul_pos hε0 ht) hηIoo.1).le]
      congr 1; field_simp [hε0.ne', hηIoo.1.ne']
    have hsum_lim := (hE31_lim η hηIoo.1).add hE32_lim; rw [zero_add] at hsum_lim
    filter_upwards [hsum_lim.eventually (gt_mem_nhds hη_lt), eventually_ge_atTop (0 : ℝ)] with
      t ht ht0
    let E₃₁ : Set (LayerSample Ω₀) := {ω | t < (singleCopyCount F X Q ω : ℝ) ∧
      ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1 ∧
      η * condExpCopyCount F X Q ω.1 < ε * t}
    let E₃₂ : Set (LayerSample Ω₀) := {ω | ε * t / η ≤ condExpCopyCount F X Q ω.1}
    have hcov : {ω : LayerSample Ω₀ | t < (singleCopyCount F X Q ω : ℝ) ∧
        ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1} ⊆ E₃₁ ∪ E₃₂ :=
      fun ω hω ↦ by
        by_cases hlt : η * condExpCopyCount F X Q ω.1 < ε * t
        · exact Or.inl ⟨hω.1, hω.2, hlt⟩
        · push Not at hlt; rw [mul_comm η] at hlt; exact Or.inr ((div_le_iff₀ hηIoo.1).mpr hlt)
    have hle : (layerMeasure P₀).real {ω : LayerSample Ω₀ | t < (singleCopyCount F X Q ω : ℝ) ∧
        ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1} ≤
        (layerMeasure P₀).real E₃₁ + P₀.real {ω₀ | ε * t / η ≤ condExpCopyCount F X Q ω₀} := by
      rw [← layerMeasure_real_fst_preimage (S := {ω₀ | ε * t / η ≤ condExpCopyCount F X Q ω₀})
        P₀ ((measurable_condExpCopyCount F hXQ) measurableSet_Ici)]
      exact (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0 α)).trans_lt (by
      linarith [show t ^ α * ((layerMeasure P₀).real E₃₁ +
        P₀.real {ω₀ | ε * t / η ≤ condExpCopyCount F X Q ω₀}) =
        t ^ α * (layerMeasure P₀).real E₃₁ +
        t ^ α * P₀.real {ω₀ | ε * t / η ≤ condExpCopyCount F X Q ω₀} by ring])

/-- **Lemma 5 (right open tail)**: regularly varying tail `t ^ α P₀(N_F^* > t) → a` transfers to
`t ^ α (layerMeasure P₀)(N_F > t) → a` for `0 < α < 2`, connected balanced `F` with `3 ≤ v_F`. -/
theorem tendsto_rpow_mul_singleCopyCount_gt {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    (hW3 : 3 ≤ Fintype.card W) (hbal : F.IsDensityBalanced) (hconn : F.Connected)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {ω | t < (singleCopyCount F X Q ω : ℝ)})
      atTop (𝓝 a) := by
  have hF := edgeSet_nonempty_of_connected hW3 hconn
  have hlow_lim : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t / (1 - ε) < condExpCopyCount F X Q ω₀} -
        t ^ α * (layerMeasure P₀).real {ω : LayerSample Ω₀ |
          t < (1 - ε) * condExpCopyCount F X Q ω.1 ∧
            (singleCopyCount F X Q ω : ℝ) ≤ (1 - ε) * condExpCopyCount F X Q ω.1})
        atTop (𝓝 ((1 - ε) ^ α * a)) := by
    intro ε hε0 hε1; have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hdiv : Tendsto (fun t : ℝ ↦ t / (1 - ε)) atTop atTop := by
      simpa only [div_eq_mul_inv, id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr h1ε)
    have hmain : Tendsto (fun t : ℝ ↦
        t ^ α * P₀.real {ω₀ | t / (1 - ε) < condExpCopyCount F X Q ω₀})
        atTop (𝓝 ((1 - ε) ^ α * a)) := by
      refine ((htail.comp hdiv).const_mul ((1 - ε) ^ α)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp only [Function.comp_apply]
      rw [← mul_assoc, ← Real.mul_rpow h1ε.le (div_nonneg ht h1ε.le), mul_div_cancel₀ _ h1ε.ne']
    simpa only [sub_zero] using hmain.sub
      (tendsto_rpow_mul_lower_err_zero (α := α) P₀ F hbal hF hXQ hε0)
  have hup_lim : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | (1 - ε) * t < condExpCopyCount F X Q ω₀} +
        t ^ α * (layerMeasure P₀).real {ω : LayerSample Ω₀ |
          t < (singleCopyCount F X Q ω : ℝ) ∧
            ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1})
        atTop (𝓝 ((1 - ε) ^ (-α) * a)) := by
    intro ε hε0 hε1; have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hmain : Tendsto (fun t : ℝ ↦
        t ^ α * P₀.real {ω₀ | (1 - ε) * t < condExpCopyCount F X Q ω₀})
        atTop (𝓝 ((1 - ε) ^ (-α) * a)) := by
      refine ((htail.comp (tendsto_id.const_mul_atTop h1ε)).const_mul ((1 - ε) ^ (-α))).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp only [Function.comp_apply, id_eq]
      rw [← mul_assoc, Real.mul_rpow h1ε.le ht, ← mul_assoc, ← Real.rpow_add h1ε, neg_add_cancel,
        Real.rpow_zero, one_mul]
    simpa only [add_zero] using hmain.add
      (tendsto_rpow_mul_upper_err_zero P₀ F hbal hF hXQ hα0 hα2 hε0 htail)
  have hpow1 : ∀ r : ℝ, Tendsto (fun ε : ℝ ↦ (1 - ε) ^ r) (𝓝[>] 0) (𝓝 1) := fun r ↦ by
    have hc : Continuous (fun ε : ℝ ↦ (1 : ℝ) - ε) := continuous_const.sub continuous_id
    have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto.comp h1
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨ε, hεIoo, hεl⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      ((hpow1 α).eventually (lt_mem_nhds ((div_lt_one ha).mpr hl)))).exists
    filter_upwards [(hlow_lim ε hεIoo.1 hεIoo.2).eventually (lt_mem_nhds ((div_lt_iff₀ ha).mp hεl)),
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    refine ht.trans_le ?_
    have h1ε : 0 < 1 - ε := sub_pos.mpr hεIoo.2
    let E₂ : Set (LayerSample Ω₀) := {ω | t < (1 - ε) * condExpCopyCount F X Q ω.1 ∧
      (singleCopyCount F X Q ω : ℝ) ≤ (1 - ε) * condExpCopyCount F X Q ω.1}
    have hcov : {ω : LayerSample Ω₀ | t / (1 - ε) < condExpCopyCount F X Q ω.1} ⊆
        {ω : LayerSample Ω₀ | t < (singleCopyCount F X Q ω : ℝ)} ∪ E₂ := fun ω hω ↦ by
      have hω' : t < (1 - ε) * condExpCopyCount F X Q ω.1 := by
        simpa only [mul_comm] using (div_lt_iff₀ h1ε).mp hω
      by_cases hgt : t < (singleCopyCount F X Q ω : ℝ)
      · exact Or.inl hgt
      · push Not at hgt; exact Or.inr ⟨hω', hgt.trans hω'.le⟩
    have hle : P₀.real {ω₀ | t / (1 - ε) < condExpCopyCount F X Q ω₀} -
        (layerMeasure P₀).real E₂ ≤
        (layerMeasure P₀).real {ω : LayerSample Ω₀ | t < (singleCopyCount F X Q ω : ℝ)} := by
      rw [← layerMeasure_real_fst_preimage (S := {ω₀ | t / (1 - ε) < condExpCopyCount F X Q ω₀})
        P₀ ((measurable_condExpCopyCount F hXQ) measurableSet_Ioi), sub_le_iff_le_add]
      exact (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0 α)
  · obtain ⟨ε, hεIoo, hεu⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      ((hpow1 (-α)).eventually (gt_mem_nhds ((one_lt_div ha).mpr hu)))).exists
    filter_upwards [(hup_lim ε hεIoo.1 hεIoo.2).eventually (gt_mem_nhds ((lt_div_iff₀ ha).mp hεu)),
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    refine lt_of_le_of_lt ?_ ht
    let E₃ : Set (LayerSample Ω₀) := {ω | t < (singleCopyCount F X Q ω : ℝ) ∧
      ε * t < (singleCopyCount F X Q ω : ℝ) - condExpCopyCount F X Q ω.1}
    have hcov : {ω : LayerSample Ω₀ | t < (singleCopyCount F X Q ω : ℝ)} ⊆
        {ω : LayerSample Ω₀ | (1 - ε) * t < condExpCopyCount F X Q ω.1} ∪ E₃ := fun ω hω ↦ by
      by_cases hgt : (1 - ε) * t < condExpCopyCount F X Q ω.1
      · exact Or.inl hgt
      · push Not at hgt; dsimp only [E₃, Set.mem_ofPred_eq] at hω ⊢; exact Or.inr ⟨hω, by linarith⟩
    have hle : (layerMeasure P₀).real {ω : LayerSample Ω₀ | t < (singleCopyCount F X Q ω : ℝ)} ≤
        P₀.real {ω₀ | (1 - ε) * t < condExpCopyCount F X Q ω₀} + (layerMeasure P₀).real E₃ := by
      rw [← layerMeasure_real_fst_preimage (S := {ω₀ | (1 - ε) * t < condExpCopyCount F X Q ω₀})
        P₀ ((measurable_condExpCopyCount F hXQ) measurableSet_Ioi)]
      exact (measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0 α)

/-- **Lemma 5 (right closed tail)**: regularly varying tail `t ^ α P₀(N_F^* > t) → a` transfers to
`t ^ α Law(N_F)([t, ∞)) → a` for `0 < α < 2`, connected balanced `F` with `3 ≤ v_F`. -/
theorem tendsto_rpow_mul_singleCopyCount_Ici {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W) (hW3 : 3 ≤ Fintype.card W)
    (hbal : F.IsDensityBalanced) (hconn : F.Connected) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ t ^ α *
        ((layerMeasure P₀).map (fun ω ↦ (singleCopyCount F X Q ω : ℝ))).real (Set.Ici t))
      atTop (𝓝 a) :=
  tendsto_rpow_mul_Ici_of_Ioi <|
    (tendsto_rpow_mul_singleCopyCount_gt P₀ F hW3 hbal hconn hXQ ha hα0 hα2 htail).congr fun t ↦ by
      rw [map_measureReal_apply (measurable_singleCopyCount_real F hXQ) measurableSet_Ioi]; rfl

/-- **Lemma 5 (left tail)**: since `singleCopyCount` is nonnegative, its left tail vanishes
identically for `t > 0`, giving `t ^ α Law(N_F)((-∞, -t]) → 0`. -/
theorem tendsto_rpow_mul_singleCopyCount_Iic_neg {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (α : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ α *
        ((layerMeasure P₀).map (fun ω ↦ (singleCopyCount F X Q ω : ℝ))).real (Set.Iic (-t)))
      atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
    have hemp : (fun ω : LayerSample Ω₀ ↦ (singleCopyCount F X Q ω : ℝ)) ⁻¹' Set.Iic (-t) = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      linarith [Nat.cast_nonneg (α := ℝ) (singleCopyCount F X Q ω)]
    dsimp only; rw [map_measureReal_apply (measurable_singleCopyCount_real F hXQ) measurableSet_Iic,
      hemp, measureReal_empty, mul_zero]

end LemmaStable

/-! ### 4. Alpha = 1 Truncated Mean Comparison -/

section AlphaOneTruncatedMean

private lemma integrableOn_singleCopyCount_condExp_le {W Ω₀ : Type*} [Fintype W]
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (R : ℝ) :
    IntegrableOn (fun ω : LayerSample Ω₀ ↦ (singleCopyCount F X Q ω : ℝ))
      {ω | condExpCopyCount F X Q ω.1 ≤ R} (layerMeasure P₀) := by
  have hmN := measurable_singleCopyCount_real F hXQ
  let A : Set Ω₀ := {ω₀ | condExpCopyCount F X Q ω₀ ≤ R}
  have hA : MeasurableSet A := (measurable_condExpCopyCount F hXQ) measurableSet_Iic
  have hset : {ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R} = A ×ˢ Set.univ := by
    ext ω; simp [A]
  rw [IntegrableOn, hset, layerMeasure_def, ← Measure.restrict_prod_eq_prod_univ]
  refine ⟨hmN.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun ω : LayerSample Ω₀ ↦ ‖(singleCopyCount F X Q ω : ℝ)‖ₑ)
      = fun ω ↦ ENNReal.ofReal (singleCopyCount F X Q ω : ℝ) from funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)],
    lintegral_prod (fun ω : LayerSample Ω₀ ↦ ENNReal.ofReal (singleCopyCount F X Q ω : ℝ))
      (ENNReal.measurable_ofReal.comp hmN).aemeasurable,
    show (fun ω₀ ↦ ∫⁻ u, ENNReal.ofReal (singleCopyCount F X Q (ω₀, u) : ℝ) ∂edgeThresholdMeasure) =
      fun ω₀ ↦ ENNReal.ofReal (condExpCopyCount F X Q ω₀) from funext fun ω₀ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_singleCopyCount_fiber F X Q ω₀)
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), integral_singleCopyCount_fiber]]
  refine lt_of_le_of_lt (setLIntegral_mono' hA fun ω₀ (hω₀ : condExpCopyCount F X Q ω₀ ≤ R) ↦
    ENNReal.ofReal_le_ofReal (hω₀.trans (le_max_left R 0))) ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P₀ A)

private lemma truncatedMean_sub_eq_diff_tail_integrals {W Ω₀ : Type*} [Fintype W]
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (R : ℝ) :
    truncatedMean ((layerMeasure P₀).map (fun ω ↦ (singleCopyCount F X Q ω : ℝ))) R -
        truncatedMean (P₀.map (condExpCopyCount F X Q)) R =
      ∫ ω in {ω : LayerSample Ω₀ | (singleCopyCount F X Q ω : ℝ) ≤ R ∧
          R < condExpCopyCount F X Q ω.1}, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) -
      ∫ ω in {ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R ∧
          R < (singleCopyCount F X Q ω : ℝ)}, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) := by
  have hmN := measurable_singleCopyCount_real F hXQ
  have hmNs := measurable_condExpCopyCount F hXQ; have hmNs1 := measurable_condExp_fst F hXQ
  have hS : MeasurableSet {x : ℝ | |x| ≤ R} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have htruncN : truncatedMean ((layerMeasure P₀).map (fun ω ↦ (singleCopyCount F X Q ω : ℝ))) R =
      ∫ ω in {ω : LayerSample Ω₀ | (singleCopyCount F X Q ω : ℝ) ≤ R},
        (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) := by
    rw [truncatedMean_def, show (fun x : ℝ ↦ x) = id from rfl,
      setIntegral_map hS aestronglyMeasurable_id hmN.aemeasurable]
    simp only [id_eq]; congr 1; congr 1; ext ω; simp
  have htruncNs : truncatedMean (P₀.map (condExpCopyCount F X Q)) R =
      ∫ ω in {ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R},
        (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) := by
    rw [truncatedMean_def, show (fun x : ℝ ↦ x) = id from rfl,
      setIntegral_map hS aestronglyMeasurable_id hmNs.aemeasurable]
    have hpre : condExpCopyCount F X Q ⁻¹' {x : ℝ | |x| ≤ R} =
        {ω₀ : Ω₀ | condExpCopyCount F X Q ω₀ ≤ R} := by
      ext ω₀; simp [abs_of_nonneg (condExpCopyCount_nonneg F X Q ω₀)]
    simp only [id_eq]; rw [hpre, ← setIntegral_singleCopyCount_eq_setIntegral_condExpCopyCount P₀ F
      hXQ]; congr 1; congr 1; ext ω; simp
  let S₀ : Set (LayerSample Ω₀) :=
    {ω | (singleCopyCount F X Q ω : ℝ) ≤ R ∧ condExpCopyCount F X Q ω.1 ≤ R}
  let S₁ : Set (LayerSample Ω₀) :=
    {ω | (singleCopyCount F X Q ω : ℝ) ≤ R ∧ R < condExpCopyCount F X Q ω.1}
  let S₂ : Set (LayerSample Ω₀) :=
    {ω | condExpCopyCount F X Q ω.1 ≤ R ∧ R < (singleCopyCount F X Q ω : ℝ)}
  have hS₀_m : MeasurableSet S₀ :=
    (measurableSet_le hmN measurable_const).inter (measurableSet_le hmNs1 measurable_const)
  have hS₁_m : MeasurableSet S₁ :=
    (measurableSet_le hmN measurable_const).inter (measurableSet_lt measurable_const hmNs1)
  have hS₂_m : MeasurableSet S₂ :=
    (measurableSet_le hmNs1 measurable_const).inter (measurableSet_lt measurable_const hmN)
  have hint_S₀ := integrableOn_singleCopyCount_of_bound P₀ F hXQ hS₀_m R fun _ hω ↦ hω.1
  have hint_S₁ := integrableOn_singleCopyCount_of_bound P₀ F hXQ hS₁_m R fun _ hω ↦ hω.1
  have hint_S₂ : IntegrableOn (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) S₂ (layerMeasure P₀) :=
    (integrableOn_singleCopyCount_condExp_le P₀ F hXQ R).mono_set fun _ hω ↦ hω.1
  have hcovN : {ω : LayerSample Ω₀ | (singleCopyCount F X Q ω : ℝ) ≤ R} = S₀ ∪ S₁ := by
    ext ω; simp only [S₀, S₁, Set.mem_ofPred_eq, Set.mem_union]
    rcases le_or_gt (condExpCopyCount F X Q ω.1) R with h | h <;> tauto
  have hcovNs : {ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R} = S₀ ∪ S₂ := by
    ext ω; simp only [S₀, S₂, Set.mem_ofPred_eq, Set.mem_union]
    rcases le_or_gt (singleCopyCount F X Q ω : ℝ) R with h | h <;> tauto
  rw [htruncN, htruncNs, hcovN, hcovNs, setIntegral_union
    (Set.disjoint_left.mpr fun _ (h0 : _ ∈ S₀) (h1 : _ ∈ S₁) ↦ not_lt_of_ge h0.2 h1.2) hS₁_m
    hint_S₀ hint_S₁, setIntegral_union
    (Set.disjoint_left.mpr fun _ (h0 : _ ∈ S₀) (h2 : _ ∈ S₂) ↦ not_lt_of_ge h0.1 h2.2) hS₂_m
    hint_S₀ hint_S₂]; ring

private lemma tendsto_truncatedMean_upper_piece {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {a δ : ℝ} (hδ0 : 0 < δ)
    (htail : Tendsto (fun t : ℝ ↦ t * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a)) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 (a * δ / (1 + δ))) ∧
      ∀ᶠ R in atTop,
        ∫ ω in {ω : LayerSample Ω₀ | (singleCopyCount F X Q ω : ℝ) ≤ R ∧
            R < condExpCopyCount F X Q ω.1},
          (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) ≤ B R := by
  let v : ℕ := Fintype.card W
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have := two_le_card_of_edgeSet_nonempty hF; exact_mod_cast (by omega : 0 < v)
  let M₀ : ℝ := (copyConst F : ℝ) * ((2 * v).choose v : ℝ)
  let C_v : ℝ := subgraphVarianceIntegralConst F; let δ' : ℝ := δ / (1 + δ)
  have hδ' : 0 < δ' := div_pos hδ0 (by linarith)
  let B : ℝ → ℝ := fun R ↦
    (R * P₀.real {ω₀ | R < condExpCopyCount F X Q ω₀} -
      (1 + δ)⁻¹ * (((1 + δ) * R) * P₀.real {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀})) +
    ((1 + δ)⁻¹ * (((1 + δ) * R) * P₀.real {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀})) *
      (C_v / (δ' ^ 2 * R ^ ((2 : ℝ) / (v : ℝ))))
  refine ⟨B, ?_, ?_⟩
  · have hmul_lim := htail.comp (tendsto_id.const_mul_atTop (by linarith : 0 < 1 + δ))
    have h2 : Tendsto (fun R : ℝ ↦ C_v / (δ' ^ 2 * R ^ ((2 : ℝ) / (v : ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_rpow_neg_atTop (div_pos two_pos hv_pos)).const_mul (C_v / δ' ^ 2)).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          rw [Real.rpow_neg hR.le]; field_simp [(Real.rpow_pos_of_pos hR _).ne', hδ'.ne'])
    have hsum :=
      (htail.sub (hmul_lim.const_mul (1 + δ)⁻¹)).add ((hmul_lim.const_mul (1 + δ)⁻¹).mul h2)
    rw [mul_zero, add_zero, show a - (1 + δ)⁻¹ * a = a * δ / (1 + δ) by
      field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring] at hsum
    exact hsum.congr fun R ↦ by simp only [B, Function.comp_apply, id_eq]
  · filter_upwards [eventually_gt_atTop (max M₀ 1)] with R hR
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hRM : M₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hmN := measurable_singleCopyCount_real F hXQ
    have hmNs := measurable_condExpCopyCount F hXQ; have hmNs1 := measurable_condExp_fst F hXQ
    let S₁₁ : Set (LayerSample Ω₀) := {ω | (singleCopyCount F X Q ω : ℝ) ≤ R ∧
      R < condExpCopyCount F X Q ω.1 ∧ condExpCopyCount F X Q ω.1 ≤ (1 + δ) * R}
    let S₁₂ : Set (LayerSample Ω₀) := {ω | (singleCopyCount F X Q ω : ℝ) ≤ R ∧
      (1 + δ) * R < condExpCopyCount F X Q ω.1}
    have hS₁₁_m : MeasurableSet S₁₁ := (measurableSet_le hmN measurable_const).inter
      ((measurableSet_lt measurable_const hmNs1).inter (measurableSet_le hmNs1 measurable_const))
    have hS₁₂_m : MeasurableSet S₁₂ :=
      (measurableSet_le hmN measurable_const).inter (measurableSet_lt measurable_const hmNs1)
    have hint1 := integrableOn_singleCopyCount_of_bound P₀ F hXQ hS₁₁_m R fun _ hω ↦ hω.1
    have hint2 := integrableOn_singleCopyCount_of_bound P₀ F hXQ hS₁₂_m R fun _ hω ↦ hω.1
    have hS_eq : {ω : LayerSample Ω₀ | (singleCopyCount F X Q ω : ℝ) ≤ R ∧
        R < condExpCopyCount F X Q ω.1} = S₁₁ ∪ S₁₂ := by
      ext ω; simp only [S₁₁, S₁₂, Set.mem_ofPred_eq, Set.mem_union]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · rcases le_or_gt (condExpCopyCount F X Q ω.1) ((1 + δ) * R) with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h3⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, (lt_mul_of_one_lt_left hR0 (by linarith)).trans h3⟩
    have hbd1 : ∫ ω in S₁₁, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) ≤
        R * P₀.real {ω₀ | R < condExpCopyCount F X Q ω₀} -
          (1 + δ)⁻¹ * (((1 + δ) * R) * P₀.real {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀}) := by
      have hm1 : (layerMeasure P₀).real S₁₁ ≤ P₀.real {ω₀ | R < condExpCopyCount F X Q ω₀ ∧
          condExpCopyCount F X Q ω₀ ≤ (1 + δ) * R} :=
        (measureReal_mono (fun ω (hω : ω ∈ S₁₁) ↦ by dsimp only [S₁₁] at hω; exact hω.2)
          (measure_ne_top _ _)).trans_eq (layerMeasure_real_fst_preimage P₀
            ((hmNs measurableSet_Ioi).inter (hmNs measurableSet_Iic)))
      rw [measureReal_condExpCopyCount_Ioc P₀ F hXQ (by nlinarith)] at hm1
      refine ((setIntegral_mono_on hint1 integrableOn_const hS₁₁_m fun _ hω ↦ hω.1).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
        ((mul_le_mul_of_nonneg_left hm1 hR0.le).trans_eq ?_)
      field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]
    let c := C_v / (δ' ^ 2 * R ^ ((2 : ℝ) / (v : ℝ)))
    have hfib : ∀ ω₀ : Ω₀, edgeThresholdMeasure.real {u | (ω₀, u) ∈ S₁₂} ≤
        ({ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀}).indicator (fun _ ↦ c) ω₀ := by
      intro ω₀
      by_cases hgt : (1 + δ) * R < condExpCopyCount F X Q ω₀
      · rw [Set.indicator_of_mem hgt]
        have hNstar_gt : R < condExpCopyCount F X Q ω₀ :=
          (lt_mul_of_one_lt_left hR0 (by linarith)).trans hgt
        have h2v := two_mul_card_le_of_condExp_gt hF X Q (hRM.trans hNstar_gt)
        have hsub : {u : Sym2 ℕ → ℝ | (ω₀, u) ∈ S₁₂} ⊆
            (bernoulliGraphAt (X ω₀) (Q ω₀)) ⁻¹' {G : SimpleGraph (Fin (X ω₀)) |
              δ' * condExpCopyCount F X Q ω₀ ≤ |(G.copyCount F : ℝ) -
                ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀)|} := fun u hu ↦ by
          simp only [S₁₂, Set.mem_ofPred_eq, Set.mem_preimage, singleCopyCount_def,
            integral_copyCount_binomialRandom_eq, condExpCopyCount_def] at hu ⊢
          have h1δ : 1 - δ' = (1 + δ)⁻¹ := by
            dsimp only [δ']; field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]; ring
          have hR_lt : R < (1 - δ') * condExpCopyCount F X Q ω₀ := by
            rw [h1δ, inv_mul_eq_div, lt_div_iff₀ (by linarith)]; linarith
          have hdiff : δ' * condExpCopyCount F X Q ω₀ ≤ condExpCopyCount F X Q ω₀ -
              ((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) := by linarith [hu.1]
          rw [condExpCopyCount_def, ← neg_sub] at hdiff; exact hdiff.trans (neg_le_abs _)
        have hNstar_pos : 0 < condExpCopyCount F X Q ω₀ := hR0.trans hNstar_gt
        have hch : edgeThresholdMeasure.real {u | (ω₀, u) ∈ S₁₂} ≤
            Var[fun G : SimpleGraph (Fin (X ω₀)) ↦ (G.copyCount F : ℝ);
              G(Fin (X ω₀), Q ω₀)] / (δ' * condExpCopyCount F X Q ω₀) ^ 2 := by
          refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
          rw [measureReal_preimage_bernoulliGraphAt, measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
            (meas_ge_le_variance_div_sq (memLp_copyCountReal F (X ω₀) (Q ω₀))
              (mul_pos hδ' hNstar_pos))
        have hvar := variance_copyCount_binomialRandom_le_integral_sq (V := Fin (X ω₀)) hF
          (by simpa [Nat.card_eq_fintype_card] using (by omega : Fintype.card W ≤ X ω₀)) (Q ω₀)
        rw [Fintype.card_fin, integral_copyCount_binomialRandom_eq, ← condExpCopyCount_def] at hvar
        have hpsi_gt : R < subgraphPsi F (X ω₀) (Q ω₀ : ℝ) :=
          hNstar_gt.trans_le (condExpCopyCount_le_subgraphPsi _ _ _ _)
        have hPhi_ge : R ^ ((2 : ℝ) / (v : ℝ)) ≤ subgraphPhi F (X ω₀) (Q ω₀ : ℝ) :=
          rpow_two_div_card_le_phi_of_one_le_psi hbal hF (X ω₀) hR0.le
            (hR1.le.trans hpsi_gt.le) hpsi_gt.le
        have hPhi_pos : 0 < subgraphPhi F (X ω₀) (Q ω₀ : ℝ) :=
          lt_of_lt_of_le (Real.rpow_pos_of_pos hR0 _) hPhi_ge
        calc edgeThresholdMeasure.real {u | (ω₀, u) ∈ S₁₂}
            ≤ (C_v * (condExpCopyCount F X Q ω₀) ^ 2 / subgraphPhi F (X ω₀) (Q ω₀ : ℝ)) /
                (δ' * condExpCopyCount F X Q ω₀) ^ 2 :=
              hch.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _))
          _ = C_v / (δ' ^ 2 * subgraphPhi F (X ω₀) (Q ω₀ : ℝ)) := by
              field_simp [hNstar_pos.ne', hδ'.ne', hPhi_pos.ne']
          _ ≤ c := by dsimp only [c]; gcongr; exact (subgraphVarianceIntegralConst_pos hF).le
      · rw [Set.indicator_of_notMem hgt]
        have hemp : {u : Sym2 ℕ → ℝ | (ω₀, u) ∈ S₁₂} = ∅ := by ext u; simp [S₁₂, hgt]
        rw [hemp, measureReal_empty]
    have hbd2 : ∫ ω in S₁₂, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) ≤
        ((1 + δ)⁻¹ * (((1 + δ) * R) * P₀.real {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀})) *
          c := by
      have hS₁₂_le : (layerMeasure P₀).real S₁₂ ≤
          c * P₀.real {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀} := by
        rw [layerMeasure_real_eq_integral P₀ hS₁₂_m]
        have hsm : MeasurableSet {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀} :=
          hmNs measurableSet_Ioi
        calc ∫ ω₀, edgeThresholdMeasure.real {u | (ω₀, u) ∈ S₁₂} ∂P₀
            ≤ ∫ ω₀, ({ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀}).indicator
                (fun _ ↦ c) ω₀ ∂P₀ :=
              integral_mono (integrable_measureReal_fiber P₀ hS₁₂_m)
                ((integrable_const c).indicator hsm) hfib
          _ = c * P₀.real {ω₀ | (1 + δ) * R < condExpCopyCount F X Q ω₀} := by
              rw [integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_comm]
      refine ((setIntegral_mono_on hint2 integrableOn_const hS₁₂_m fun _ hω ↦ hω.1).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
        ((mul_le_mul_of_nonneg_left hS₁₂_le hR0.le).trans_eq ?_)
      field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]
    rw [hS_eq, setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ S₁₁) (h2 : _ ∈ S₁₂) ↦
      not_le_of_gt h2.2 h1.2.2) hS₁₂_m hint1 hint2]
    exact add_le_add hbd1 hbd2

private lemma fiber_indicator_le_moment_div {W Ω₀ : Type*} [Fintype W] (F : SimpleGraph W)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (ω₀ : Ω₀) {δ R : ℝ} (hδ0 : 0 < δ) (hR0 : 0 < R)
    (hNs : condExpCopyCount F X Q ω₀ ≤ (1 - δ) * R) {q : ℕ} (hq : 1 ≤ q)
    (hfu_int : Integrable (fun u ↦
      ({ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R ∧
        R < (singleCopyCount F X Q ω : ℝ)}.indicator
        (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (ω₀, u))) edgeThresholdMeasure) :
    ∫ u, ({ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R ∧
          R < (singleCopyCount F X Q ω : ℝ)}.indicator
        (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (ω₀, u)) ∂edgeThresholdMeasure ≤
      (∫ G, ((G.copyCount F : ℝ) -
          ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀)) ^ (2 * q) ∂G(Fin (X ω₀), Q ω₀)) /
        (δ ^ (2 * q) * R ^ (2 * q - 1)) := by
  let S₂ : Set (LayerSample Ω₀) :=
    {ω | condExpCopyCount F X Q ω.1 ≤ R ∧ R < (singleCopyCount F X Q ω : ℝ)}
  let g : (Sym2 ℕ → ℝ) → ℝ := fun u ↦
    ((singleCopyCount F X Q (ω₀, u) : ℝ) - condExpCopyCount F X Q ω₀) ^ (2 * q) /
      (δ ^ (2 * q) * R ^ (2 * q - 1))
  have hg_int : Integrable g edgeThresholdMeasure := by
    simp only [g, singleCopyCount_def]
    have hm_pow : Measurable (fun u ↦ (((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) -
        condExpCopyCount F X Q ω₀) ^ (2 * q)) :=
      (measurable_of_countable (fun G : SimpleGraph (Fin (X ω₀)) ↦
        ((G.copyCount F : ℝ) - condExpCopyCount F X Q ω₀) ^ (2 * q))).comp
        (measurable_bernoulliGraphAt (X ω₀) (Q ω₀))
    refine (Integrable.of_bound hm_pow.aestronglyMeasurable
      ((((X ω₀).choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) +
        condExpCopyCount F X Q ω₀) ^ (2 * q)) (Eventually.of_forall fun u ↦ ?_)).div_const _
    rw [Real.norm_eq_abs, ← pow_abs]
    have hnn_g : (0 : ℝ) ≤ ((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) := Nat.cast_nonneg _
    have hnn_c : 0 ≤ condExpCopyCount F X Q ω₀ := condExpCopyCount_nonneg F X Q ω₀
    have hle_g : ((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) ≤
        ((X ω₀).choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) := by
      have h := singleCopyCount_le_choose_mul_copyConst F X Q (ω₀, u)
      rw [singleCopyCount_def] at h; exact_mod_cast h
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ⟨?_, ?_⟩) _ <;> linarith
  have hf_le_g : ∀ u, S₂.indicator (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (ω₀, u) ≤ g u := by
    intro u; dsimp only [g]
    by_cases hu : (ω₀, u) ∈ S₂
    · rw [Set.indicator_of_mem hu]; dsimp only [S₂, Set.mem_ofPred_eq] at hu
      set Δ : ℝ := (singleCopyCount F X Q (ω₀, u) : ℝ) - condExpCopyCount F X Q ω₀
      have hΔ : δ * R < Δ := by dsimp only [Δ]; linarith [hu.2]
      have hN_le : (singleCopyCount F X Q (ω₀, u) : ℝ) ≤ Δ / δ := by
        rw [le_div_iff₀ hδ0]; have hNs_nn := condExpCopyCount_nonneg F X Q ω₀
        have hdiff_nn : 0 ≤ (1 - δ) * ((singleCopyCount F X Q (ω₀, u) : ℝ) - R) :=
          mul_nonneg (by nlinarith) (sub_pos.mpr hu.2).le
        dsimp only [Δ]; linarith [hNs, hdiff_nn]
      have h1_le : 1 ≤ (Δ / (δ * R)) ^ (2 * q - 1) :=
        one_le_pow₀ (by rw [one_le_div (mul_pos hδ0 hR0)]; exact hΔ.le)
      calc (singleCopyCount F X Q (ω₀, u) : ℝ) ≤ Δ / δ := hN_le
        _ ≤ (Δ / δ) * (Δ / (δ * R)) ^ (2 * q - 1) :=
            le_mul_of_one_le_right (div_nonneg ((mul_pos hδ0 hR0).trans hΔ).le hδ0.le) h1_le
        _ = Δ ^ (2 * q) / (δ ^ (2 * q) * R ^ (2 * q - 1)) := by
            have hk : 2 * q - 1 + 1 = 2 * q := by omega
            rw [div_pow, mul_pow, div_mul_div_comm, ← pow_succ', hk, ← mul_assoc, ← pow_succ', hk]
    · rw [Set.indicator_of_notMem hu]; refine div_nonneg ?_ (by positivity)
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  refine (integral_mono hfu_int hg_int hf_le_g).trans_eq ?_
  dsimp only [g]; simp_rw [singleCopyCount_def, integral_div, condExpCopyCount_def,
    ← integral_copyCount_binomialRandom_eq (X ω₀) (Q ω₀) F]
  rw [integral_comp_bernoulliGraphAt (Q ω₀) (fun G : SimpleGraph (Fin (X ω₀)) ↦
    ((G.copyCount F : ℝ) - ∫ G', (G'.copyCount F : ℝ) ∂G(Fin (X ω₀), Q ω₀)) ^ (2 * q))]

private lemma truncatedMean_lower_fiber_le {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty)
    (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) {δ R : ℝ} (hδ0 : 0 < δ) (hR1 : 1 < R)
    (hRM : (copyConst F : ℝ) * ((2 * Fintype.card W).choose (Fintype.card W) : ℝ) < R)
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (ω₀ : Ω₀) :
    ∫ u, ({ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R ∧
          R < (singleCopyCount F X Q ω : ℝ)}.indicator
        (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (ω₀, u)) ∂edgeThresholdMeasure ≤
      (Set.Ioc ((1 - δ) * R) R).indicator (fun _ ↦ R) (condExpCopyCount F X Q ω₀) +
        subgraphVarianceConst F / (δ ^ 2 * R) +
        subgraphMomentIntegralConst F (Fintype.card W) / (δ ^ (2 * Fintype.card W) * R) := by
  let v : ℕ := Fintype.card W
  have hv1 : 1 ≤ v := le_trans (by decide) (two_le_card_of_edgeSet_nonempty hF)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv1; have hR0 : 0 < R := zero_lt_one.trans hR1
  let C₁ : ℝ := subgraphVarianceConst F; let Cₘ : ℝ := subgraphMomentIntegralConst F v
  have hC1_nn : 0 ≤ C₁ := subgraphVarianceConst_nonneg F
  have hCm_nn : 0 ≤ Cₘ := subgraphMomentIntegralConst_nonneg F v
  let S₂ : Set (LayerSample Ω₀) :=
    {ω | condExpCopyCount F X Q ω.1 ≤ R ∧ R < (singleCopyCount F X Q ω : ℝ)}
  let f : LayerSample Ω₀ → ℝ := S₂.indicator (fun ω ↦ (singleCopyCount F X Q ω : ℝ))
  change ∫ u, f (ω₀, u) ∂edgeThresholdMeasure ≤
    (Set.Ioc ((1 - δ) * R) R).indicator (fun _ ↦ R) (condExpCopyCount F X Q ω₀) +
      C₁ / (δ ^ 2 * R) + Cₘ / (δ ^ (2 * v) * R)
  have hmN := measurable_singleCopyCount_real F hXQ; have hmNs1 := measurable_condExp_fst F hXQ
  have hS₂_m : MeasurableSet S₂ :=
    (measurableSet_le hmNs1 measurable_const).inter (measurableSet_lt measurable_const hmN)
  have hint_u := integrable_singleCopyCount_fiber F X Q ω₀
  have hfu_int : Integrable (fun u ↦ f (ω₀, u)) edgeThresholdMeasure :=
    (hint_u.indicator ((measurable_prodMk_left : Measurable fun u ↦ (ω₀, u)) hS₂_m)).congr
      (Eventually.of_forall fun u ↦ by
        classical simp only [f, Set.indicator_apply, Set.mem_preimage])
  by_cases hleR : condExpCopyCount F X Q ω₀ ≤ R
  · by_cases hgt : (1 - δ) * R < condExpCopyCount F X Q ω₀
    · rw [Set.indicator_of_mem (s := Set.Ioc ((1 - δ) * R) R) ⟨hgt, hleR⟩]
      have h1 : ∫ u, f (ω₀, u) ∂edgeThresholdMeasure ≤
          ∫ u, (singleCopyCount F X Q (ω₀, u) : ℝ) ∂edgeThresholdMeasure :=
        integral_mono hfu_int hint_u fun u ↦ by
          classical
          simp only [f, Set.indicator_apply]
          split_ifs; exacts [le_rfl, Nat.cast_nonneg _]
      rw [integral_singleCopyCount_fiber] at h1
      linarith [show 0 ≤ C₁ / (δ ^ 2 * R) by positivity,
        show 0 ≤ Cₘ / (δ ^ (2 * v) * R) by positivity]
    · push Not at hgt; rw [Set.indicator_of_notMem (by simp [hgt]), zero_add]
      by_cases hX2v : 2 * v ≤ X ω₀
      · by_cases hq0 : (Q ω₀ : ℝ) = 0
        · have hmeas0 : edgeThresholdMeasure.real
              {u | R < (singleCopyCount F X Q (ω₀, u) : ℝ)} = 0 := by
            change edgeThresholdMeasure.real ((bernoulliGraphAt (X ω₀) (Q ω₀)) ⁻¹'
              {G : SimpleGraph (Fin (X ω₀)) | R < (G.copyCount F : ℝ)}) = 0
            rw [measureReal_preimage_bernoulliGraphAt]
            exact binomialRandom_real_copyCount_gt_zero hF (X ω₀) hq0 hR0.le
          have hmeas0' :
              edgeThresholdMeasure {u | ¬R < (singleCopyCount F X Q (ω₀, u) : ℝ)}ᶜ = 0 := by
            convert (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hmeas0 using 2; ext u; simp
          have hzero : (fun u ↦ f (ω₀, u)) =ᵐ[edgeThresholdMeasure] fun _ ↦ 0 := by
            filter_upwards [ae_iff.mpr hmeas0'] with u hu
            classical simp only [f, Set.indicator_apply, ite_eq_right_iff]
            exact fun hm ↦ False.elim (hu hm.2)
          rw [integral_congr_ae hzero, integral_zero]; positivity
        · have hq_pos : 0 < (Q ω₀ : ℝ) := lt_of_le_of_ne (Q ω₀).2.1 (Ne.symm hq0)
          have hX_pos : 0 < X ω₀ := by omega
          let Ψ : ℝ := subgraphPsi F (X ω₀) (Q ω₀ : ℝ); let Φ : ℝ := subgraphPhi F (X ω₀) (Q ω₀ : ℝ)
          have hΨ_pos : 0 < Ψ := subgraphPsi_pos F hX_pos hq_pos
          have hPhi_pos : 0 < Φ := subgraphPhi_pos hF hX_pos hq_pos
          by_cases hΨ1 : Ψ ≤ 1
          · have hmom := fiber_indicator_le_moment_div F X Q ω₀ hδ0 hR0 hgt (q := 1) le_rfl hfu_int
            simp only [mul_one] at hmom
            rw [← variance_eq_integral (memLp_copyCountReal F (X ω₀) (Q ω₀)).aemeasurable] at hmom
            have hvar := variance_copyCount_binomialRandom_le (V := Fin (X ω₀)) hF (Q ω₀)
            rw [Fintype.card_fin] at hvar
            have hpsi_div := psi_sq_div_phi_le_one hbal hF (X ω₀) hq_pos hX_pos hΨ1
            have hle1 : ∫ u, f (ω₀, u) ∂edgeThresholdMeasure ≤ C₁ / (δ ^ 2 * R) := by
              refine hmom.trans ?_; rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
              refine div_le_div_of_nonneg_right (hvar.trans ?_) (by positivity)
              have hPhi_nn : 0 ≤ Φ := hPhi_pos.le; have hnum_nn : 0 ≤ C₁ * Ψ ^ 2 := by positivity
              calc C₁ * Ψ ^ 2 * (1 - (Q ω₀ : ℝ)) / Φ
                  ≤ C₁ * Ψ ^ 2 * 1 / Φ := by gcongr; linarith [(Q ω₀).2.1]
                _ = C₁ * (Ψ ^ 2 / Φ) := by ring
                _ ≤ C₁ := (mul_le_mul_of_nonneg_left hpsi_div hC1_nn).trans_eq (mul_one _)
            linarith [show 0 ≤ Cₘ / (δ ^ (2 * v) * R) by positivity]
          · push Not at hΨ1
            have hPhi_ge := subgraphPhi_ge_of_one_le_psi hbal hF (X ω₀) hΨ1.le
            have hPhi1 : 1 ≤ Φ := (Real.one_le_rpow hΨ1.le (by positivity)).trans hPhi_ge
            have hmom := fiber_indicator_le_moment_div F X Q ω₀ hδ0 hR0 hgt (q := v) hv1 hfu_int
            have hcm := centralMoment_copyCount_binomialRandom_le_integral_pow (V := Fin (X ω₀)) hF
              (by simpa [Nat.card_eq_fintype_card] using (by omega : Fintype.card W ≤ X ω₀))
              v (Q ω₀) (by simpa [Fintype.card_fin] using hPhi1)
            rw [Fintype.card_fin] at hcm
            have hNstar_le_Phi : (condExpCopyCount F X Q ω₀) ^ 2 ≤ Φ ^ v :=
              (pow_le_pow_left₀ (condExpCopyCount_nonneg F X Q ω₀)
                (condExpCopyCount_le_subgraphPsi F X Q ω₀) 2).trans ((by
                rw [← Real.rpow_natCast (Ψ ^ ((2 : ℝ) / (v : ℝ))) v, ← Real.rpow_mul hΨ_pos.le,
                  div_mul_cancel₀ _ hv_pos.ne', ← Real.rpow_natCast Ψ 2]; norm_num :
                Ψ ^ 2 = (Ψ ^ ((2 : ℝ) / (v : ℝ))) ^ v).trans_le
                (pow_le_pow_left₀ (Real.rpow_nonneg hΨ_pos.le _) hPhi_ge v))
            have hnum_le : (condExpCopyCount F X Q ω₀) ^ (2 * v) / Φ ^ v ≤ R ^ (2 * v - 2) := by
              rw [show 2 * v = (2 * v - 2) + 2 by omega, pow_add, mul_div_assoc]
              exact (mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hPhi_pos v)).mpr hNstar_le_Phi)
                (pow_nonneg (condExpCopyCount_nonneg F X Q ω₀) _)).trans ((mul_one _).trans_le
                (pow_le_pow_left₀ (condExpCopyCount_nonneg F X Q ω₀) hleR (2 * v - 2)))
            have hle2 : ∫ u, f (ω₀, u) ∂edgeThresholdMeasure ≤ Cₘ / (δ ^ (2 * v) * R) := by
              refine hmom.trans ((div_le_div_of_nonneg_right hcm
                (show 0 ≤ δ ^ (2 * v) * R ^ (2 * v - 1) by positivity)).trans ?_)
              rw [integral_copyCount_binomialRandom_eq, ← condExpCopyCount_def]
              calc Cₘ * (condExpCopyCount F X Q ω₀) ^ (2 * v) / Φ ^ v /
                    (δ ^ (2 * v) * R ^ (2 * v - 1))
                  = Cₘ * ((condExpCopyCount F X Q ω₀) ^ (2 * v) / Φ ^ v) /
                      (δ ^ (2 * v) * R ^ (2 * v - 1)) := by ring
                _ ≤ Cₘ * R ^ (2 * v - 2) / (δ ^ (2 * v) * R ^ (2 * v - 1)) := by gcongr
                _ = Cₘ / (δ ^ (2 * v) * R) := by
                    rw [show 2 * v - 1 = (2 * v - 2) + 1 by omega, pow_add, pow_one]
                    field_simp [hR0.ne']
            linarith [show 0 ≤ C₁ / (δ ^ 2 * R) by positivity]
      · rw [show (fun u ↦ f (ω₀, u)) = fun _ ↦ 0 from funext fun u ↦ by
            classical simp only [f, Set.indicator_apply, ite_eq_right_iff]
            exact fun hu ↦ False.elim
              (hX2v (two_mul_card_le_of_singleCopyCount_gt F X Q u (hRM.trans hu.2))),
          integral_zero]; positivity
  · rw [show (fun u ↦ f (ω₀, u)) = fun _ ↦ 0 from funext fun u ↦ by
        classical simp only [f, Set.indicator_apply, ite_eq_right_iff]
        exact fun hu ↦ False.elim (hleR hu.1), integral_zero]
    exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hR0.le)
      (condExpCopyCount F X Q ω₀)) (by positivity)) (by positivity)

private lemma tendsto_truncatedMean_lower_piece {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {a δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (htail : Tendsto (fun t : ℝ ↦ t * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a)) :
    ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 (a * δ / (1 - δ))) ∧
      ∀ᶠ R in atTop,
        ∫ ω in {ω : LayerSample Ω₀ | condExpCopyCount F X Q ω.1 ≤ R ∧
            R < (singleCopyCount F X Q ω : ℝ)},
          (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) ≤ B R := by
  let v : ℕ := Fintype.card W; let M₀ : ℝ := (copyConst F : ℝ) * ((2 * v).choose v : ℝ)
  let C₁ : ℝ := subgraphVarianceConst F; let Cₘ : ℝ := subgraphMomentIntegralConst F v
  let B : ℝ → ℝ := fun R ↦
    ((1 - δ)⁻¹ * (((1 - δ) * R) * P₀.real {ω₀ | (1 - δ) * R < condExpCopyCount F X Q ω₀}) -
      R * P₀.real {ω₀ | R < condExpCopyCount F X Q ω₀}) +
    C₁ / (δ ^ 2 * R) + Cₘ / (δ ^ (2 * v) * R)
  refine ⟨B, ?_, ?_⟩
  · have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    have h2 : Tendsto (fun R : ℝ ↦ C₁ / (δ ^ 2 * R)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (δ ^ 2)⁻¹).const_mul C₁
    have h3 : Tendsto (fun R : ℝ ↦ Cₘ / (δ ^ (2 * v) * R)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (δ ^ (2 * v))⁻¹).const_mul Cₘ
    have hsum := (((htail.comp (tendsto_id.const_mul_atTop h1δ)).const_mul (1 - δ)⁻¹).sub
      htail).add h2 |>.add h3
    rw [add_zero, add_zero, show (1 - δ)⁻¹ * a - a = a * δ / (1 - δ) by
      field_simp [h1δ.ne']; ring] at hsum
    exact hsum.congr fun R ↦ by simp only [B, Function.comp_apply, id_eq]
  · filter_upwards [eventually_gt_atTop (max M₀ 1)] with R hR
    have hR1 : 1 < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hRM : M₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hmN := measurable_singleCopyCount_real F hXQ
    have hmNs := measurable_condExpCopyCount F hXQ; have hmNs1 := measurable_condExp_fst F hXQ
    let S₂ : Set (LayerSample Ω₀) :=
      {ω | condExpCopyCount F X Q ω.1 ≤ R ∧ R < (singleCopyCount F X Q ω : ℝ)}
    have hS₂_m : MeasurableSet S₂ :=
      (measurableSet_le hmNs1 measurable_const).inter (measurableSet_lt measurable_const hmN)
    have hint_S₂ : IntegrableOn (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) S₂ (layerMeasure P₀) :=
      (integrableOn_singleCopyCount_condExp_le P₀ F hXQ R).mono_set fun _ hω ↦ hω.1
    let f : LayerSample Ω₀ → ℝ := S₂.indicator (fun ω ↦ (singleCopyCount F X Q ω : ℝ))
    have hf_int' : Integrable f (P₀.prod edgeThresholdMeasure) := by
      change Integrable f (P₀.prod (Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue))
      rw [← layerMeasure_def]; exact hint_S₂.integrable_indicator hS₂_m
    let indR : Ω₀ → ℝ := {ω₀ | (1 - δ) * R < condExpCopyCount F X Q ω₀ ∧
      condExpCopyCount F X Q ω₀ ≤ R}.indicator (fun _ ↦ R)
    have hsm : MeasurableSet {ω₀ | (1 - δ) * R < condExpCopyCount F X Q ω₀ ∧
        condExpCopyCount F X Q ω₀ ≤ R} := (hmNs measurableSet_Ioi).inter (hmNs measurableSet_Iic)
    have hindR_int : Integrable indR P₀ := (integrable_const R).indicator hsm
    have hI₂_le : ∫ ω in S₂, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) ≤
        R * P₀.real {ω₀ | (1 - δ) * R < condExpCopyCount F X Q ω₀ ∧
          condExpCopyCount F X Q ω₀ ≤ R} + C₁ / (δ ^ 2 * R) + Cₘ / (δ ^ (2 * v) * R) := by
      rw [← integral_indicator hS₂_m]
      change ∫ ω, f ω ∂(layerMeasure P₀) ≤ _; rw [layerMeasure_def, integral_prod f hf_int']
      refine (integral_mono hf_int'.integral_prod_left
        ((hindR_int.add (integrable_const _)).add (integrable_const _)) fun ω₀ ↦ by
          simp only [Pi.add_apply]
          rw [show indR ω₀ = (Set.Ioc ((1 - δ) * R) R).indicator (fun _ ↦ R)
            (condExpCopyCount F X Q ω₀) by simp [indR, Set.indicator_apply]]
          exact truncatedMean_lower_fiber_le F hbal hF X Q hδ0 hR1 hRM hXQ ω₀).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add (f := fun x ↦ indR x + C₁ / (δ ^ 2 * R))
          (g := fun _ ↦ Cₘ / (δ ^ (2 * v) * R))
          (hindR_int.add (integrable_const _)) (integrable_const _),
        integral_add hindR_int (integrable_const _), integral_indicator hsm, setIntegral_const,
        smul_eq_mul, mul_comm, integral_const, integral_const, probReal_univ, one_smul, one_smul]
    refine hI₂_le.trans ?_; rw [measureReal_condExpCopyCount_Ioc P₀ F hXQ (by nlinarith)]
    dsimp only [B]; field_simp [show (1 : ℝ) - δ ≠ 0 by linarith]; exact le_rfl

/-- **Alpha = 1 truncated-mean comparison**: under `t P₀(N_F^* > t) → a > 0`, the truncated means
of `singleCopyCount` and `condExpCopyCount` satisfy
`truncatedMean(Law N_F, R) - truncatedMean(Law N_F^*, R) → 0`. -/
theorem tendsto_truncatedMean_singleCopyCount_sub_condExpCopyCount_zero {W Ω₀ : Type*}
    [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (F : SimpleGraph W) (hW3 : 3 ≤ Fintype.card W) (hbal : F.IsDensityBalanced)
    (hconn : F.Connected) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) {a : ℝ} (ha : 0 < a)
    (htail : Tendsto (fun t : ℝ ↦ t * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a)) :
    Tendsto (fun R : ℝ ↦
        truncatedMean ((layerMeasure P₀).map (fun ω ↦ (singleCopyCount F X Q ω : ℝ))) R -
          truncatedMean (P₀.map (condExpCopyCount F X Q)) R) atTop (𝓝 0) := by
  have hF := edgeSet_nonempty_of_connected hW3 hconn
  have hmN := measurable_singleCopyCount_real F hXQ; have hmNs1 := measurable_condExp_fst F hXQ
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (8 * a))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) ha))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨B₁, hB₁_lim, hB₁_bd⟩ := tendsto_truncatedMean_upper_piece P₀ F hbal hF hXQ hδ0 htail
  obtain ⟨B₂, hB₂_lim, hB₂_bd⟩ := tendsto_truncatedMean_lower_piece P₀ F hbal hF hXQ hδ0 hδ1 htail
  have hB₁_small : ∀ᶠ R in atTop, B₁ R < ε / 2 := hB₁_lim.eventually (gt_mem_nhds (by
    calc a * δ / (1 + δ) ≤ a * δ := div_le_self (mul_nonneg ha.le hδ0.le) (by linarith)
      _ ≤ a * (ε / (8 * a)) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
      _ = ε / 8 := by field_simp [ha.ne']
      _ < ε / 2 := by linarith))
  have hB₂_small : ∀ᶠ R in atTop, B₂ R < ε / 2 := hB₂_lim.eventually (gt_mem_nhds (by
    have hδ_half : (1 / 2 : ℝ) ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε / (8 * a))]
    calc a * δ / (1 - δ) ≤ a * δ / (1 / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg ha.le hδ0.le) (by norm_num) hδ_half
      _ = 2 * a * δ := by ring
      _ ≤ 2 * a * (ε / (8 * a)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by field_simp [ha.ne']; ring
      _ < ε / 2 := by linarith))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB₁_bd, hB₂_bd, hB₁_small, hB₂_small] with
    R _ hI₁ hI₂ hB₁ hB₂
  rw [Real.dist_eq, sub_zero, truncatedMean_sub_eq_diff_tail_integrals P₀ F hXQ]
  let S₁ : Set (LayerSample Ω₀) :=
    {ω | (singleCopyCount F X Q ω : ℝ) ≤ R ∧ R < condExpCopyCount F X Q ω.1}
  let S₂ : Set (LayerSample Ω₀) :=
    {ω | condExpCopyCount F X Q ω.1 ≤ R ∧ R < (singleCopyCount F X Q ω : ℝ)}
  have hnn1 : 0 ≤ ∫ ω in S₁, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) :=
    setIntegral_nonneg ((measurableSet_le hmN measurable_const).inter
      (measurableSet_lt measurable_const hmNs1)) fun _ _ ↦ Nat.cast_nonneg _
  have hnn2 : 0 ≤ ∫ ω in S₂, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) :=
    setIntegral_nonneg ((measurableSet_le hmNs1 measurable_const).inter
      (measurableSet_lt measurable_const hmN)) fun _ _ ↦ Nat.cast_nonneg _
  calc |∫ ω in S₁, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) -
        ∫ ω in S₂, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)|
      ≤ |∫ ω in S₁, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)| +
        |∫ ω in S₂, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)| := abs_sub _ _
    _ ≤ B₁ R + B₂ R := by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]; exact add_le_add hI₁ hI₂
    _ < ε / 2 + ε / 2 := add_lt_add hB₁ hB₂
    _ = ε := by ring

end AlphaOneTruncatedMean

end Papers.arxiv_2107_02683
