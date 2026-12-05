module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed

/-!
# Local $\mathcal{L}_{1,1+}$ Structure of $C(\Delta)^*$

This module proves that the dual space $C(\Delta)^*$ is an $\mathcal{L}_{1,1+}$-space
(`exists_finDim_ell1_approx_dualCantor`), used in Claim 2 of Step 1 in Chen, Kania, and Ruan
(`arXiv:2108.03057`, Section 3, line 317): every finite-dimensional subspace
$\gamma \subseteq C(\Delta)^*$ embeds into a finite-dimensional subspace
$E \subseteq C(\Delta)^*$ whose Banach–Mazur distance to $\ell_1^m$ is at most $1 + \varepsilon$,
constructed via the Riesz–Markov–Kakutani total variation measure of a basis of $\gamma$,
Radon–Nikodym densities in $L_1(\mu)$, simple-function partitions, and a Neumann-series
perturbation of an Auerbach basis.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_03057.exists_finDim_ell1_approx_dualCantor`: local $\mathcal{L}_{1, 1+}$
  property of `StrongDual ℝ C(cantorSet, ℝ)`.

## Source correspondence

- `main.tex` (Section 3, line 317): local $\mathcal{L}_{1,1+}$
  structure of $C(\Delta)^*$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetDualEll1 : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-! ### 1. Isometric embedding $L_1(\mu) \hookrightarrow C(\Delta)^*$ and Riesz densities -/

section MeasureDual

private lemma exists_isCompact_diff_lt (μ : Measure cantorSet) [IsFiniteMeasure μ]
    {A : Set cantorSet} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set cantorSet, K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < ENNReal.ofReal δ := by
  have hreg : μ.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet := by
    have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace cantorSet :=
      isCompact_cantorSet.isClosed.isCompletelyPseudoMetrizableSpace
    exact MeasureTheory.innerRegular_isCompact_isClosed_measurableSet_of_finite μ
  by_cases hsmall : μ A ≤ ENNReal.ofReal (δ / 2)
  · refine ⟨∅, empty_subset A, isCompact_empty, ?_⟩
    rw [sdiff_empty]
    exact lt_of_le_of_lt hsmall ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
  · push Not at hsmall
    have hsub_lt : μ A - ENNReal.ofReal (δ / 2) < μ A :=
      ENNReal.sub_lt_self (measure_ne_top μ A)
        (ne_of_gt (lt_trans (ENNReal.ofReal_pos.mpr (by linarith)) hsmall))
        (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    obtain ⟨K, hKA, ⟨hKcomp, _⟩, hKlt⟩ := hreg hA (μ A - ENNReal.ofReal (δ / 2)) hsub_lt
    refine ⟨K, hKA, hKcomp, ?_⟩
    have hle : μ (A \ K) ≤ ENNReal.ofReal (δ / 2) := by
      rw [measure_sdiff hKA hKcomp.isClosed.nullMeasurableSet (measure_ne_top μ K)]
      have h1 : μ A ≤ μ K + ENNReal.ofReal (δ / 2) := tsub_le_iff_right.mp hKlt.le
      exact tsub_le_iff_left.mpr h1
    exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))

private lemma exists_continuous_approx_sign (μ : Measure cantorSet) [IsFiniteMeasure μ]
    {A : Set cantorSet} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C(cantorSet, ℝ), ‖g‖ ≤ 1 ∧
      ∫ x, |(by classical exact if x ∈ A then (1 : ℝ) else -1) - g x| ∂μ < δ := by
  classical
  obtain ⟨K₀, hK₀A, hK₀c, hK₀μ⟩ := exists_isCompact_diff_lt μ hA (by linarith : 0 < δ / 4)
  obtain ⟨K₁, hK₁Ac, hK₁c, hK₁μ⟩ := exists_isCompact_diff_lt μ hA.compl (by linarith : 0 < δ / 4)
  have hdisj : Disjoint K₁ K₀ :=
    Set.disjoint_left.mpr fun x hx₁ hx₀ ↦ hK₁Ac hx₁ (hK₀A hx₀)
  obtain ⟨g₀, hgK₁, hgK₀, hg01⟩ :=
    exists_continuous_zero_one_of_isClosed hK₁c.isClosed hK₀c.isClosed hdisj
  let g : C(cantorSet, ℝ) := (2 : ℝ) • g₀ - 1
  have hgnorm : ‖g‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    have h0 := (hg01 x).1; have h1 := (hg01 x).2
    change |2 * g₀ x - 1| ≤ 1
    rw [abs_le]; constructor <;> linarith
  refine ⟨g, hgnorm, ?_⟩
  let E : Set cantorSet := (A \ K₀) ∪ (Aᶜ \ K₁)
  have hE_meas : MeasurableSet E :=
    (hA.diff hK₀c.isClosed.measurableSet).union (hA.compl.diff hK₁c.isClosed.measurableSet)
  have hpt : ∀ x : cantorSet,
      |(if x ∈ A then (1 : ℝ) else -1) - g x| ≤ (2 : ℝ) * E.indicator (1 : cantorSet → ℝ) x := by
    intro x
    change |(if x ∈ A then (1 : ℝ) else -1) - (2 * g₀ x - 1)| ≤
      (2 : ℝ) * E.indicator (1 : cantorSet → ℝ) x
    by_cases hx₀ : x ∈ K₀
    · have hxA : x ∈ A := hK₀A hx₀
      simp only [hxA, ↓reduceIte, hgK₀ hx₀, Pi.one_apply]
      have h0 : |(1 : ℝ) - (2 * 1 - 1)| = 0 := by norm_num
      rw [h0]
      exact mul_nonneg (by norm_num)
        (indicator_nonneg (f := (1 : cantorSet → ℝ)) (fun _ _ ↦ zero_le_one) x)
    · by_cases hx₁ : x ∈ K₁
      · have hxAc : x ∉ A := hK₁Ac hx₁
        simp only [hxAc, ↓reduceIte, hgK₁ hx₁, Pi.zero_apply]
        have h0 : |(-1 : ℝ) - (2 * 0 - 1)| = 0 := by norm_num
        rw [h0]
        exact mul_nonneg (by norm_num)
          (indicator_nonneg (f := (1 : cantorSet → ℝ)) (fun _ _ ↦ zero_le_one) x)
      · have hxE : x ∈ E := by
          by_cases hxA : x ∈ A
          · exact Or.inl ⟨hxA, hx₀⟩
          · exact Or.inr ⟨hxA, hx₁⟩
        rw [indicator_of_mem hxE, Pi.one_apply, mul_one, abs_le]
        have h0 := (hg01 x).1; have h1 := (hg01 x).2
        split_ifs <;> constructor <;> linarith
  have hint_lhs : Integrable (fun x ↦ |(if x ∈ A then (1 : ℝ) else -1) - g x|) μ := by
    have hs : Integrable (fun x : cantorSet ↦ if x ∈ A then (1 : ℝ) else -1) μ :=
      Integrable.of_bound
        ((Measurable.ite hA measurable_const measurable_const).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hg : Integrable (fun x ↦ g x) μ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    exact (hs.sub hg).abs
  have hint_rhs : Integrable (fun x ↦ (2 : ℝ) * E.indicator (1 : cantorSet → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul 2
  calc ∫ x, |(if x ∈ A then (1 : ℝ) else -1) - g x| ∂μ
      ≤ ∫ x, (2 : ℝ) * E.indicator (1 : cantorSet → ℝ) x ∂μ := integral_mono hint_lhs hint_rhs hpt
    _ = 2 * (μ E).toReal := by
        rw [integral_const_mul, integral_indicator hE_meas]; simp [Measure.real]
    _ ≤ 2 * (μ (A \ K₀) + μ (Aᶜ \ K₁)).toReal :=
        mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le _ _)) (by norm_num)
    _ = 2 * ((μ (A \ K₀)).toReal + (μ (Aᶜ \ K₁)).toReal) := by
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    _ < 2 * (δ / 4 + δ / 4) :=
        mul_lt_mul_of_pos_left
          (add_lt_add (ENNReal.toReal_lt_of_lt_ofReal hK₀μ) (ENNReal.toReal_lt_of_lt_ofReal hK₁μ))
          (by norm_num)
    _ = δ := by ring

private lemma integrable_lp_mul_continuous (μ : Measure cantorSet)
    (h : MeasureTheory.Lp ℝ 1 μ) (g : C(cantorSet, ℝ)) :
    Integrable (fun t : cantorSet ↦ h t * g t) μ := by
  have hh := L1.integrable_coeFn h
  refine (hh.norm.mul_const ‖g‖).mono'
    (hh.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (abs_nonneg _)

private noncomputable def lpOneToDualCantorFun (μ : Measure cantorSet)
    (h : MeasureTheory.Lp ℝ 1 μ) : StrongDual ℝ C(cantorSet, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t : cantorSet, h t * g t ∂μ
      map_add' := fun g₁ g₂ ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_lp_mul_continuous μ h g₁)
          (integrable_lp_mul_continuous μ h g₂)
      map_smul' := fun c g ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun t : cantorSet ↦ h t * (c * g t)) = fun t ↦ c * (h t * g t) := by
          ext t; ring
        rw [hmul, integral_const_mul] }
    ‖h‖
    fun g ↦ by
      have hh := L1.integrable_coeFn h
      calc ‖∫ t : cantorSet, h t * g t ∂μ‖
          ≤ ∫ t : cantorSet, ‖h t * g t‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : cantorSet, ‖h t‖ * ‖g‖ ∂μ := by
            refine integral_mono (integrable_lp_mul_continuous μ h g).norm
              (hh.norm.mul_const ‖g‖) fun t ↦ ?_
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (norm_nonneg _)
        _ = (∫ t : cantorSet, ‖h t‖ ∂μ) * ‖g‖ := integral_mul_const _ _
        _ = ‖h‖ * ‖g‖ := by rw [← L1.norm_eq_integral_norm h]

private lemma norm_lpOneToDualCantorFun_eq (μ : Measure cantorSet) [IsFiniteMeasure μ]
    (h : MeasureTheory.Lp ℝ 1 μ) : ‖lpOneToDualCantorFun μ h‖ = ‖h‖ := by
  classical
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg h) _) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hh := L1.integrable_coeFn h
  let trunc : ℕ → cantorSet → ℝ := fun n t ↦ max (-(n : ℝ)) (min (n : ℝ) (h t))
  have htrunc_meas : ∀ n : ℕ, AEStronglyMeasurable (trunc n) μ := fun n ↦
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hh.aestronglyMeasurable)
  have htrunc_bound : ∀ (n : ℕ) (t : cantorSet), ‖h t - trunc n t‖ ≤ 2 * ‖h t‖ := by
    intro n t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    have h1 : -(n : ℝ) ≤ trunc n t := le_max_left _ _
    have h2 : trunc n t ≤ (n : ℝ) :=
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)
    have h3 : trunc n t ≤ |h t| := by
      rcases le_total 0 (h t) with ht | ht
      · exact (max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (min_le_right _ _)).trans (le_abs_self _)
      · exact (max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          ((min_le_right _ _).trans ht)).trans (abs_nonneg _)
    have h4 : -|h t| ≤ trunc n t := by
      rcases le_total 0 (h t) with ht | ht
      · have : 0 ≤ trunc n t := le_max_of_le_right (le_min (Nat.cast_nonneg _) ht)
        linarith [abs_nonneg (h t)]
      · have : h t ≤ trunc n t :=
          le_max_of_le_right
            (le_min (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_of_nonpos ht]) le_rfl)
        linarith [abs_of_nonpos ht]
    constructor <;> linarith [neg_abs_le (h t), le_abs_self (h t)]
  have hdom : Filter.Tendsto (fun n : ℕ ↦ ∫ t : cantorSet, ‖h t - trunc n t‖ ∂μ)
      Filter.atTop (nhds 0) := by
    have hdom' := tendsto_integral_filter_of_dominated_convergence
      (F := fun n (t : cantorSet) ↦ ‖h t - trunc n t‖)
      (f := fun _ : cantorSet ↦ (0 : ℝ))
      (l := Filter.atTop)
      (fun t ↦ 2 * ‖h t‖)
      (Filter.Eventually.of_forall fun n ↦ (hh.aestronglyMeasurable.sub (htrunc_meas n)).norm)
      (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun t ↦ by
        simpa [Real.norm_eq_abs, abs_abs] using htrunc_bound n t)
      (hh.norm.const_mul 2)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · simpa [integral_zero] using hdom'
    · obtain ⟨N, hN⟩ := exists_nat_ge |h t|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hn_ge : |h t| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have heq : trunc n t = h t := by
        dsimp [trunc]
        rw [min_eq_right ((le_abs_self (h t)).trans hn_ge),
          max_eq_right (by linarith [neg_abs_le (h t)])]
      simp [heq]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdom) (ε / 3) (by linarith)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hN_err : ∫ t : cantorSet, ‖h t - trunc N t‖ ∂μ < ε / 3 := by
    have h1 := hN₀ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
  let fN : cantorSet → ℝ := (htrunc_meas N).aemeasurable.mk (trunc N)
  let hN : cantorSet → ℝ := fun t ↦ max (-(N : ℝ)) (min (N : ℝ) (fN t))
  have hhN_meas : Measurable hN :=
    measurable_const.sup (measurable_const.inf (htrunc_meas N).aemeasurable.measurable_mk)
  have hhN_bound : ∀ t : cantorSet, |hN t| ≤ (N : ℝ) := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hhN_ae : trunc N =ᵐ[μ] hN := by
    filter_upwards [(htrunc_meas N).aemeasurable.ae_eq_mk] with t ht
    dsimp [hN, fN]
    rw [← ht, min_eq_right (max_le (by linarith) (min_le_left _ _)), max_eq_right (le_max_left _ _)]
  have hhN_int : Integrable hN μ :=
    Integrable.of_bound hhN_meas.aestronglyMeasurable (N : ℝ)
      (Filter.Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hhN_bound t)
  let A : Set cantorSet := {t : cantorSet | 0 ≤ hN t}
  have hA_meas : MeasurableSet A := measurableSet_Ici.preimage hhN_meas
  obtain ⟨g, hgnorm, hg_approx⟩ :=
    exists_continuous_approx_sign μ hA_meas (div_pos (by linarith : 0 < ε / 3) hN_pos)
  let sgn : cantorSet → ℝ := fun t ↦ if t ∈ A then 1 else -1
  have hsgn_meas : Measurable sgn := Measurable.ite hA_meas measurable_const measurable_const
  have hg_int : Integrable (fun t ↦ g t) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hs_int : Integrable sgn μ :=
    Integrable.of_bound hsgn_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; dsimp [sgn]; split_ifs <;> norm_num)
  have hg_pt : ∀ t : cantorSet, |g t| ≤ 1 := fun t ↦
    (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm t : |g t| ≤ ‖g‖).trans hgnorm
  have h_err1 : ∫ t : cantorSet, ‖h t - hN t‖ ∂μ < ε / 3 := by
    have hae : (fun t ↦ ‖h t - hN t‖) =ᵐ[μ] fun t ↦ ‖h t - trunc N t‖ := by
      filter_upwards [hhN_ae] with t ht; rw [ht]
    rwa [integral_congr_ae hae]
  have hint_t1 : Integrable (fun t ↦ hN t * (sgn t - g t)) μ :=
    ((hs_int.sub hg_int).norm.const_mul (N : ℝ)).mono'
      (hhN_meas.aestronglyMeasurable.mul (hs_int.sub hg_int).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hhN_bound t) (abs_nonneg _))
  have hint_t2 : Integrable (fun t ↦ (hN t - h t) * g t) μ :=
    (hhN_int.sub hh).norm.mono'
      ((hhN_int.sub hh).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg_pt t))
  have h_err2 : ∫ t : cantorSet, ‖hN t * (sgn t - g t)‖ ∂μ ≤ ε / 3 := by
    calc ∫ t : cantorSet, ‖hN t * (sgn t - g t)‖ ∂μ
        ≤ ∫ t : cantorSet, (N : ℝ) * |sgn t - g t| ∂μ := by
          refine integral_mono hint_t1.norm ((hs_int.sub hg_int).abs.const_mul (N : ℝ)) fun t ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hhN_bound t) (abs_nonneg _)
      _ = (N : ℝ) * ∫ t : cantorSet, |sgn t - g t| ∂μ := integral_const_mul _ _
      _ ≤ (N : ℝ) * (ε / 3 / (N : ℝ)) := mul_le_mul_of_nonneg_left hg_approx.le hN_pos.le
      _ = ε / 3 := mul_div_cancel₀ _ hN_pos.ne'
  have h_err3 : ∫ t : cantorSet, ‖(hN t - h t) * g t‖ ∂μ < ε / 3 := by
    calc ∫ t : cantorSet, ‖(hN t - h t) * g t‖ ∂μ
        ≤ ∫ t : cantorSet, ‖h t - hN t‖ ∂μ := by
          refine integral_mono hint_t2.norm (hh.sub hhN_int).norm fun t ↦ ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sub_comm]
          exact mul_le_of_le_one_right (abs_nonneg _) (hg_pt t)
      _ < ε / 3 := h_err1
  have h_abs_eq : (fun t ↦ ‖hN t‖) = fun t ↦ hN t * sgn t := by
    ext t; rw [Real.norm_eq_abs]; dsimp [sgn, A]
    split_ifs with ht
    · rw [abs_of_nonneg ht, mul_one]
    · push Not at ht; rw [abs_of_neg ht, mul_neg_one]
  have h_int_hN : ∫ t : cantorSet, ‖hN t‖ ∂μ ≤ ‖lpOneToDualCantorFun μ h‖ + 2 * ε / 3 := by
    rw [h_abs_eq]
    have hdecomp : ∀ t : cantorSet,
        hN t * sgn t = h t * g t + (hN t * (sgn t - g t) + (hN t - h t) * g t) := fun t ↦ by ring
    have hadd1 := integral_add (integrable_lp_mul_continuous μ h g) (hint_t1.add hint_t2)
    have hadd2 := integral_add hint_t1 hint_t2
    simp only [Pi.add_apply] at hadd1 hadd2
    simp_rw [hdecomp]; rw [hadd1, hadd2]
    have h1 : ∫ t : cantorSet, h t * g t ∂μ ≤ ‖lpOneToDualCantorFun μ h‖ :=
      (le_abs_self _).trans (((lpOneToDualCantorFun μ h).le_opNorm g).trans
        (by simpa using mul_le_mul_of_nonneg_left hgnorm (norm_nonneg _)))
    have h2 : ∫ t : cantorSet, hN t * (sgn t - g t) ∂μ ≤ ε / 3 :=
      (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans h_err2)
    have h3 : ∫ t : cantorSet, (hN t - h t) * g t ∂μ ≤ ε / 3 :=
      (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans h_err3.le)
    linarith
  rw [L1.norm_eq_integral_norm]
  have htri : ∫ t : cantorSet, ‖h t‖ ∂μ ≤
      (∫ t : cantorSet, ‖h t - hN t‖ ∂μ) + ∫ t : cantorSet, ‖hN t‖ ∂μ := by
    have hadd3 : ∫ t : cantorSet, ‖h t - hN t‖ + ‖hN t‖ ∂μ =
        (∫ t : cantorSet, ‖h t - hN t‖ ∂μ) + ∫ t : cantorSet, ‖hN t‖ ∂μ :=
      integral_add (hh.sub hhN_int).norm hhN_int.norm
    rw [← hadd3]
    refine integral_mono hh.norm ((hh.sub hhN_int).norm.add hhN_int.norm) fun t ↦ ?_
    simpa [sub_add_cancel] using norm_add_le (h t - hN t) (hN t)
  linarith

private noncomputable def lpOneToDualCantor (μ : Measure cantorSet) [IsFiniteMeasure μ] :
    MeasureTheory.Lp ℝ 1 μ →ₗᵢ[ℝ] StrongDual ℝ C(cantorSet, ℝ) where
  toFun := lpOneToDualCantorFun μ
  map_add' h₁ h₂ := by
    ext g
    have hae : (fun t : cantorSet ↦ (h₁ + h₂) t * g t) =ᵐ[μ]
        fun t : cantorSet ↦ h₁ t * g t + h₂ t * g t := by
      filter_upwards [Lp.coeFn_add h₁ h₂] with t ht; rw [ht, Pi.add_apply, add_mul]
    change ∫ t : cantorSet, (h₁ + h₂) t * g t ∂μ =
      (∫ t : cantorSet, h₁ t * g t ∂μ) + ∫ t : cantorSet, h₂ t * g t ∂μ
    rw [integral_congr_ae hae,
      integral_add (integrable_lp_mul_continuous μ h₁ g) (integrable_lp_mul_continuous μ h₂ g)]
  map_smul' c h := by
    ext g
    have hae : (fun t : cantorSet ↦ (c • h) t * g t) =ᵐ[μ]
        fun t : cantorSet ↦ c * (h t * g t) := by
      filter_upwards [Lp.coeFn_smul c h] with t ht; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
    change ∫ t : cantorSet, (c • h) t * g t ∂μ = c * ∫ t : cantorSet, h t * g t ∂μ
    rw [integral_congr_ae hae, integral_const_mul]
  norm_map' := norm_lpOneToDualCantorFun_eq μ

private noncomputable def dualCantorToCc (φ : StrongDual ℝ C(cantorSet, ℝ)) :
    C_c(cantorSet, ℝ) →ₗ[ℝ] ℝ where
  toFun f := φ f.toContinuousMap
  map_add' f g := φ.map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := φ.map_smul c f.toContinuousMap

private lemma dualCantorToCc_bddAbove (φ : StrongDual ℝ C(cantorSet, ℝ))
    (f : C_c(cantorSet, ℝ)) :
    BddAbove ((dualCantorToCc φ) '' Set.Icc 0 f) := by
  refine ⟨‖φ‖ * ‖f.toContinuousMap‖, ?_⟩
  rintro _ ⟨g, ⟨hg0, hgf⟩, rfl⟩
  have hgnorm : ‖g.toContinuousMap‖ ≤ ‖f.toContinuousMap‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    have h0x : 0 ≤ g x := hg0 x
    have hxf : g x ≤ f x := hgf x
    change |g x| ≤ ‖f.toContinuousMap‖
    rw [abs_of_nonneg h0x]
    have hx := f.toContinuousMap.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hx
    exact hxf.trans ((le_abs_self _).trans hx)
  calc φ g.toContinuousMap ≤ |φ g.toContinuousMap| := le_abs_self _
    _ = ‖φ g.toContinuousMap‖ := rfl
    _ ≤ ‖φ‖ * ‖g.toContinuousMap‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * ‖f.toContinuousMap‖ := mul_le_mul_of_nonneg_left hgnorm (norm_nonneg φ)

private noncomputable def rieszTotalVarCantor (φ : StrongDual ℝ C(cantorSet, ℝ)) :
    Measure cantorSet :=
  _root_.RealRMK.rieszMeasure
      (TauCeti.RealRMK.posPart (dualCantorToCc φ) (dualCantorToCc_bddAbove φ)) +
    _root_.RealRMK.rieszMeasure
      (TauCeti.RealRMK.negPart (dualCantorToCc φ) (dualCantorToCc_bddAbove φ))

private lemma mem_range_lpOneToDualCantor_of_le {μ : Measure cantorSet} [IsFiniteMeasure μ]
    (φ : StrongDual ℝ C(cantorSet, ℝ)) (hle : rieszTotalVarCantor φ ≤ μ) :
    φ ∈ LinearMap.range (lpOneToDualCantor μ).toLinearMap := by
  let μPos : Measure cantorSet :=
    _root_.RealRMK.rieszMeasure
      (TauCeti.RealRMK.posPart (dualCantorToCc φ) (dualCantorToCc_bddAbove φ))
  let μNeg : Measure cantorSet :=
    _root_.RealRMK.rieszMeasure
      (TauCeti.RealRMK.negPart (dualCantorToCc φ) (dualCantorToCc_bddAbove φ))
  have hPos_le : μPos ≤ μ := le_trans (Measure.le_add_right le_rfl) hle
  have hNeg_le : μNeg ≤ μ := le_trans (Measure.le_add_left le_rfl) hle
  have : IsFiniteMeasure μPos := isFiniteMeasure_of_le μ hPos_le
  have : IsFiniteMeasure μNeg := isFiniteMeasure_of_le μ hNeg_le
  have hPos_ac : μPos ≪ μ := Measure.absolutelyContinuous_of_le hPos_le
  have hNeg_ac : μNeg ≪ μ := Measure.absolutelyContinuous_of_le hNeg_le
  let fPos : cantorSet → ℝ := fun t ↦ (μPos.rnDeriv μ t).toReal
  let fNeg : cantorSet → ℝ := fun t ↦ (μNeg.rnDeriv μ t).toReal
  have hfPos_int : Integrable fPos μ := by
    have h1 := Measure.integrableOn_toReal_rnDeriv (μ := μPos) (ν := μ) (measure_ne_top _ univ)
    rwa [integrableOn_univ] at h1
  have hfNeg_int : Integrable fNeg μ := by
    have h1 := Measure.integrableOn_toReal_rnDeriv (μ := μNeg) (ν := μ) (measure_ne_top _ univ)
    rwa [integrableOn_univ] at h1
  have hfSub_int : Integrable (fun t ↦ fPos t - fNeg t) μ := hfPos_int.sub hfNeg_int
  let h : MeasureTheory.Lp ℝ 1 μ := hfSub_int.toL1 (fun t ↦ fPos t - fNeg t)
  refine ⟨h, ?_⟩
  ext g
  have hh_ae : (h : cantorSet → ℝ) =ᵐ[μ] fun t ↦ fPos t - fNeg t := hfSub_int.coeFn_toL1
  have hae_mul : (fun t : cantorSet ↦ h t * g t) =ᵐ[μ]
      fun t : cantorSet ↦ fPos t * g t - fNeg t * g t := by
    filter_upwards [hh_ae] with t ht; rw [ht, sub_mul]
  have hint_pos_g : Integrable (fun t : cantorSet ↦ fPos t * g t) μ :=
    (hfPos_int.norm.mul_const ‖g‖).mono'
      (hfPos_int.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (abs_nonneg _))
  have hint_neg_g : Integrable (fun t : cantorSet ↦ fNeg t * g t) μ :=
    (hfNeg_int.norm.mul_const ‖g‖).mono'
      (hfNeg_int.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t) (abs_nonneg _))
  change ∫ t : cantorSet, h t * g t ∂μ = φ g
  rw [integral_congr_ae hae_mul, integral_sub hint_pos_g hint_neg_g]
  have hintPos : ∫ t : cantorSet, fPos t * g t ∂μ = ∫ t : cantorSet, g t ∂μPos := by
    have hwd := Measure.withDensity_rnDeriv_eq μPos μ hPos_ac
    conv_rhs => rw [← hwd]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv μPos μ).aemeasurable
      ((Measure.rnDeriv_ne_top μPos μ).mono fun _ h ↦ lt_top_iff_ne_top.mpr h) g]
    rfl
  have hintNeg : ∫ t : cantorSet, fNeg t * g t ∂μ = ∫ t : cantorSet, g t ∂μNeg := by
    have hwd := Measure.withDensity_rnDeriv_eq μNeg μ hNeg_ac
    conv_rhs => rw [← hwd]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv μNeg μ).aemeasurable
      ((Measure.rnDeriv_ne_top μNeg μ).mono fun _ h ↦ lt_top_iff_ne_top.mpr h) g]
    rfl
  rw [hintPos, hintNeg]
  exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
    (dualCantorToCc_bddAbove φ) (CompactlySupportedContinuousMap.continuousMapEquiv g)

end MeasureDual

/-! ### 2. Local $\mathcal{L}_{1, 1+}$ structure of $C(\Delta)^*$ (`main.tex:317`) -/

section LocalEll1

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (μ : Measure cantorSet) (u : ι → MeasureTheory.Lp ℝ 1 μ) :
    ((∑ j ∈ s, u j : MeasureTheory.Lp ℝ 1 μ) : cantorSet → ℝ) =ᵐ[μ]
      fun t ↦ ∑ j ∈ s, (u j : cantorSet → ℝ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 1) (μ := μ)] with t ht
    simpa using ht
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ j ∈ s, u j), ih] with t ht1 ht2
    rw [ht1, Pi.add_apply, ht2]

private lemma integrable_and_integral_finset_sum_real {ι : Type*} (s : Finset ι)
    (μ : Measure cantorSet) (f : ι → cantorSet → ℝ) (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun t ↦ ∑ j ∈ s, f j t) μ ∧
      ∫ t : cantorSet, ∑ j ∈ s, f j t ∂μ = ∑ j ∈ s, ∫ t : cantorSet, f j t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨integrable_zero _ _ _, by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hsum_int, hsum_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := integral_add ha_int hsum_int
    exact ⟨ha_int.add hsum_int, by rw [hadd, hsum_eq]⟩

private noncomputable def disjointIndicatorEmbedding (μ : Measure cantorSet) [IsFiniteMeasure μ]
    {m : ℕ} (A : Fin m → Set cantorSet) (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_pos : ∀ j, 0 < μ (A j)) (hA_disj : Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂)) :
    lp (fun _ : Fin m ↦ ℝ) 1 →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 μ where
  toFun c := ∑ j : Fin m, (c j * ((μ (A j)).toReal)⁻¹) •
    indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ)
  map_add' c₁ c₂ := by
    simp only [lp.coeFn_add, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      mul_assoc, mul_smul]
  norm_map' c := by
    let u : Fin m → MeasureTheory.Lp ℝ 1 μ := fun j ↦
      (c j * ((μ (A j)).toReal)⁻¹) •
        indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ)
    change ‖∑ j : Fin m, u j‖ = ‖c‖
    have hu_ae : ∀ j : Fin m,
        (u j : cantorSet → ℝ) =ᵐ[μ]
          fun t : cantorSet ↦ (A j).indicator (fun _ ↦ c j * ((μ (A j)).toReal)⁻¹) t := by
      intro j
      have hind_ae :
          (indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ) :
            cantorSet → ℝ) =ᵐ[μ] (A j).indicator fun _ ↦ (1 : ℝ) :=
        indicatorConstLp_coeFn
      filter_upwards [Lp.coeFn_smul (c j * ((μ (A j)).toReal)⁻¹)
        (indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ)), hind_ae]
        with t ht1 ht2
      by_cases htA : t ∈ A j <;> simp [u, ht1, ht2, htA]
    have hu_all : ∀ᵐ t ∂μ, ∀ j : Fin m,
        (u j : cantorSet → ℝ) t =
          (A j).indicator (fun _ ↦ c j * ((μ (A j)).toReal)⁻¹) t :=
      (ae_all_iff (μ := μ)).mpr hu_ae
    have hnorm_pt : ∀ᵐ t ∂μ,
        ‖(∑ j : Fin m, u j : MeasureTheory.Lp ℝ 1 μ) t‖ =
          ∑ j : Fin m, ‖(u j : cantorSet → ℝ) t‖ := by
      filter_upwards [lp_coeFn_finset_sum Finset.univ μ u, hu_all] with t hst hjt
      rw [hst]
      by_cases hex : ∃ j₀ : Fin m, t ∈ A j₀
      · obtain ⟨j₀, hj₀⟩ := hex
        have hsum1 : (∑ j : Fin m, (u j : cantorSet → ℝ) t) = (u j₀ : cantorSet → ℝ) t := by
          refine Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)
          rw [hjt j, indicator_of_notMem (Set.disjoint_left.mp (hA_disj hne.symm) hj₀)]
        have hsum2 : (∑ j : Fin m, ‖(u j : cantorSet → ℝ) t‖) = ‖(u j₀ : cantorSet → ℝ) t‖ := by
          refine Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)
          rw [hjt j, indicator_of_notMem (Set.disjoint_left.mp (hA_disj hne.symm) hj₀), norm_zero]
        rw [hsum1, hsum2]
      · push Not at hex
        have hzero : ∀ j : Fin m, (u j : cantorSet → ℝ) t = 0 := fun j ↦ by
          rw [hjt j, indicator_of_notMem (hex j)]
        simp [hzero]
    rw [L1.norm_eq_integral_norm, integral_congr_ae hnorm_pt,
      (integrable_and_integral_finset_sum_real Finset.univ μ _
        fun j _ ↦ (L1.integrable_coeFn (u j)).norm).2]
    have hterm : ∀ j : Fin m, ∫ t : cantorSet, ‖(u j : cantorSet → ℝ) t‖ ∂μ = ‖c j‖ := by
      intro j
      rw [← L1.norm_eq_integral_norm (u j)]
      dsimp [u]
      have hpos := ENNReal.toReal_pos (hA_pos j).ne' (measure_ne_top μ (A j))
      rw [norm_smul, norm_indicatorConstLp (by norm_num : (1 : ℝ≥0∞) ≠ 0)
        (by norm_num : (1 : ℝ≥0∞) ≠ ⊤), Measure.real, ENNReal.toReal_one,
        div_self one_ne_zero, Real.rpow_one, norm_one, one_mul,
        Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos),
        mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    simp_rw [hterm]
    simpa [ENNReal.toReal_one, tsum_fintype] using
      (lp.norm_eq_tsum_rpow (p := 1) (by simp) c).symm

private noncomputable def linearIsometrySubmoduleEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (J : E₁ →ₗᵢ[ℝ] E₂) (F₀ : Submodule ℝ E₁) :
    F₀ ≃ₗᵢ[ℝ] F₀.map J.toLinearMap :=
  let f : F₀ →ₗ[ℝ] F₀.map J.toLinearMap :=
    { toFun := fun x ↦ ⟨J x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add J _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul J _ _) }
  { toLinearEquiv := LinearEquiv.ofBijective f
      ⟨fun _ _ h ↦ Subtype.ext (J.injective (congrArg Subtype.val h)),
        fun ⟨y, hy⟩ ↦ by rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
    norm_map' := fun x ↦ J.norm_map x.1 }

private lemma exists_disjointIndicator_approx (μ : Measure cantorSet) [IsFiniteMeasure μ]
    {k : ℕ} (b : Fin k → MeasureTheory.Lp ℝ 1 μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (A : Fin m → Set cantorSet)
      (hA_meas : ∀ j, MeasurableSet (A j)) (hA_pos : ∀ j, 0 < μ (A j))
      (hA_disj : Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂))
      (w : Fin k → MeasureTheory.Lp ℝ 1 μ),
      (∀ r, w r ∈ LinearMap.range
        (disjointIndicatorEmbedding μ A hA_meas hA_pos hA_disj).toLinearMap) ∧
      (∀ r, ‖w r - b r‖ ≤ δ) := by
  classical
  have hdense := Lp.simpleFunc.denseRange (E := ℝ) (p := 1) (μ := μ) (by norm_num)
  have happrox_sf : ∀ r : Fin k,
      ∃ sf : Lp.simpleFunc ℝ 1 μ, ‖b r - (sf : MeasureTheory.Lp ℝ 1 μ)‖ < δ := by
    intro r
    obtain ⟨sf, hsf⟩ := Metric.denseRange_iff.mp hdense (b r) δ hδ
    rw [dist_eq_norm] at hsf
    exact ⟨sf, hsf⟩
  choose sf_r hsf_r using happrox_sf
  let s_r : Fin k → SimpleFunc cantorSet ℝ := fun r ↦ Lp.simpleFunc.toSimpleFunc (sf_r r)
  let S_map : cantorSet → (Fin k → ℝ) := fun t r ↦ s_r r t
  have hS_meas : Measurable S_map := Measurable.of_eval fun r ↦ (s_r r).measurable
  let F_all : Finset (Fin k → ℝ) := Fintype.piFinset fun r ↦ (s_r r).range
  let V : Finset (Fin k → ℝ) := F_all.filter fun v ↦ 0 < μ (S_map ⁻¹' {v})
  let m : ℕ := V.card
  let eV : Fin m ≃ V := (V.equivFin).symm
  let A : Fin m → Set cantorSet := fun j ↦ S_map ⁻¹' {(eV j).1}
  have hA_meas : ∀ j : Fin m, MeasurableSet (A j) := fun j ↦
    hS_meas (measurableSet_singleton _)
  have hA_pos : ∀ j : Fin m, 0 < μ (A j) := fun j ↦
    (Finset.mem_filter.mp (eV j).2).2
  have hA_disj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (A j₁) (A j₂) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ hne (eV.injective (Subtype.ext ?_))
    exact (ht1 : S_map t = (eV j₁).1).symm.trans (ht2 : S_map t = (eV j₂).1)
  let Φ := disjointIndicatorEmbedding μ A hA_meas hA_pos hA_disj
  let w : Fin k → MeasureTheory.Lp ℝ 1 μ := fun r ↦
    Φ ⟨fun j : Fin m ↦ (eV j).1 r * (μ (A j)).toReal,
      memℓp_gen (hasSum_fintype _).summable⟩
  have hw_eq : ∀ r : Fin k, w r = (sf_r r : MeasureTheory.Lp ℝ 1 μ) := by
    intro r
    refine Lp.ext ?_
    have hae_rhs : ((sf_r r : MeasureTheory.Lp ℝ 1 μ) : cantorSet → ℝ) =ᵐ[μ]
        fun t : cantorSet ↦ s_r r t :=
      (Lp.simpleFunc.toSimpleFunc_eq_toFun (sf_r r)).symm
    have hae_sum := lp_coeFn_finset_sum Finset.univ μ
      (fun j : Fin m ↦ (((eV j).1 r * (μ (A j)).toReal) * ((μ (A j)).toReal)⁻¹) •
        indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ))
    have hterm_ae : ∀ j : Fin m,
        ((((eV j).1 r * (μ (A j)).toReal) * ((μ (A j)).toReal)⁻¹) •
          indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ) :
            MeasureTheory.Lp ℝ 1 μ) =ᵐ[μ]
          fun t : cantorSet ↦ (A j).indicator (fun _ ↦ (eV j).1 r) t := by
      intro j
      have hpos_j := ENNReal.toReal_pos (hA_pos j).ne' (measure_ne_top μ (A j))
      have hsc : ((eV j).1 r * (μ (A j)).toReal) * ((μ (A j)).toReal)⁻¹ = (eV j).1 r := by
        rw [mul_assoc, mul_inv_cancel₀ hpos_j.ne', mul_one]
      rw [hsc]
      have hind_ae :
          (indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ) :
            cantorSet → ℝ) =ᵐ[μ] (A j).indicator fun _ ↦ (1 : ℝ) :=
        indicatorConstLp_coeFn
      filter_upwards [Lp.coeFn_smul ((eV j).1 r)
        (indicatorConstLp 1 (hA_meas j) (measure_ne_top μ (A j)) (1 : ℝ)), hind_ae]
        with t ht1 ht2
      by_cases htA : t ∈ A j <;> simp [ht1, ht2, htA]
    have hnull_union : μ (⋃ v ∈ (F_all \ V : Finset _), S_map ⁻¹' {v}) = 0 := by
      simp_rw [← Finset.mem_coe]
      rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
      intro v hv
      rw [Finset.mem_coe] at hv
      have hv_all : v ∈ F_all := (Finset.mem_sdiff.mp hv).1
      have hv_not : v ∉ V := (Finset.mem_sdiff.mp hv).2
      simp only [V, Finset.mem_filter, hv_all, true_and, not_lt, nonpos_iff_eq_zero] at hv_not
      exact hv_not
    have hae_cover : ∀ᵐ t ∂μ, t ∉ ⋃ v ∈ (F_all \ V : Finset _), S_map ⁻¹' {v} :=
      compl_mem_ae_iff.mpr (by simpa using hnull_union)
    filter_upwards [hae_rhs, hae_sum, ae_all_iff.mpr hterm_ae, hae_cover] with t htr hts htt htc
    dsimp [w, Φ, disjointIndicatorEmbedding]
    rw [hts, htr]
    simp only [htt]
    have hSt_all : S_map t ∈ F_all :=
      Fintype.mem_piFinset.mpr fun i ↦ SimpleFunc.mem_range_self (s_r i) t
    have hSt_V : S_map t ∈ V := by
      by_contra hnot
      exact htc (mem_biUnion (Finset.mem_sdiff.mpr ⟨hSt_all, hnot⟩) rfl)
    let j₀ : Fin m := eV.symm ⟨S_map t, hSt_V⟩
    have htA₀ : t ∈ A j₀ := by
      change S_map t = (eV (eV.symm ⟨S_map t, hSt_V⟩)).1; rw [eV.apply_symm_apply]
    rw [Finset.sum_eq_single j₀]
    · rw [indicator_of_mem htA₀]; dsimp [j₀]; rw [eV.apply_symm_apply]
    · intro j _ hne
      rw [indicator_of_notMem (Set.disjoint_left.mp (hA_disj hne.symm) htA₀)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  refine ⟨m, A, hA_meas, hA_pos, hA_disj, w, fun r ↦ ⟨_, rfl⟩, fun r ↦ ?_⟩
  rw [hw_eq r, norm_sub_rev]
  exact (hsf_r r).le

private lemma exists_finDim_L1_subspace_approx (μ : Measure cantorSet) [IsFiniteMeasure μ]
    (γ₀ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ)) [FiniteDimensional ℝ γ₀]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (F₀ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ))
      (U₀ : lp (fun _ : Fin m ↦ ℝ) 1 ≃L[ℝ] F₀),
      γ₀ ≤ F₀ ∧ ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ *
        ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ ≤ 1 + ε := by
  set k := Module.finrank ℝ γ₀
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hsub : Subsingleton γ₀ := Module.finrank_zero_iff.mp hk0
    have hγ₀_bot : γ₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : γ₀) 0)
    have hsub_lp : Subsingleton (lp (fun _ : Fin 0 ↦ ℝ) 1) :=
      ⟨fun a b ↦ by ext i; exact Fin.elim0 i⟩
    let U0 : lp (fun _ : Fin 0 ↦ ℝ) 1 ≃L[ℝ] (⊥ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ)) :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
        map_add' := fun _ _ ↦ Subsingleton.elim _ _,
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _,
        left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun _ ↦ Subsingleton.elim _ _,
        continuous_toFun := continuous_const, continuous_invFun := continuous_const }
    refine ⟨0, ⊥, U0, hγ₀_bot ▸ le_rfl, ?_⟩
    have hnorm0 : ‖(U0 : lp (fun _ : Fin 0 ↦ ℝ) 1 →L[ℝ]
        (⊥ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ)))‖ = 0 :=
      ContinuousLinearMap.opNorm_subsingleton _
    rw [hnorm0, zero_mul]; linarith
  · obtain ⟨b₀, ψ₀, _, hψ₀_ext, hsys₀⟩ := γ₀.exists_isAuerbachSystem (𝕜 := ℝ)
    let η : ℝ := min (1 / 2) (ε / (2 + ε))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
    have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    let δ : ℝ := η / (2 * k)
    have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
    have hkδ_le_η : (k : ℝ) * δ ≤ η := by
      dsimp [δ]; calc (k : ℝ) * (η / (2 * (k : ℝ))) = η / 2 := by field_simp [hk_real.ne']
        _ ≤ η := by linarith
    obtain ⟨m, A, hA_meas, hA_pos, hA_disj, w, hw_mem, hw_dist⟩ :=
      exists_disjointIndicator_approx μ (fun r ↦ (b₀ r : MeasureTheory.Lp ℝ 1 μ)) hδ_pos
    let Φ := disjointIndicatorEmbedding μ A hA_meas hA_pos hA_disj
    let K_lin : MeasureTheory.Lp ℝ 1 μ →ₗ[ℝ] MeasureTheory.Lp ℝ 1 μ :=
      { toFun := fun f ↦ ∑ r : Fin k,
          (ψ₀ r f) • (w r - (b₀ r : MeasureTheory.Lp ℝ 1 μ))
        map_add' := fun _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hK_bound : ∀ f : MeasureTheory.Lp ℝ 1 μ, ‖K_lin f‖ ≤ η * ‖f‖ := by
      intro f
      calc ‖K_lin f‖
          ≤ ∑ r : Fin k, ‖(ψ₀ r f) • (w r - (b₀ r : MeasureTheory.Lp ℝ 1 μ))‖ :=
            norm_sum_le Finset.univ fun r ↦ (ψ₀ r f) • (w r - (b₀ r : MeasureTheory.Lp ℝ 1 μ))
        _ = ∑ r : Fin k, ‖ψ₀ r f‖ * ‖w r - (b₀ r : MeasureTheory.Lp ℝ 1 μ)‖ := by
            simp only [norm_smul]
        _ ≤ ∑ _r : Fin k, ‖f‖ * δ := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have h1 : ‖ψ₀ r f‖ ≤ ‖f‖ := by
              simpa [hsys₀.norm_right r] using (ψ₀ r).le_opNorm f
            exact mul_le_mul h1 (hw_dist r) (norm_nonneg _) (norm_nonneg f)
        _ = ((k : ℝ) * δ) * ‖f‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ η * ‖f‖ := mul_le_mul_of_nonneg_right hkδ_le_η (norm_nonneg f)
    let K : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ := K_lin.mkContinuous η hK_bound
    have hK_norm : ‖K‖ ≤ η := LinearMap.mkContinuous_norm_le _ hη_pos.le _
    have hK_lt : ‖-K‖ < 1 := by rw [norm_neg]; exact lt_of_le_of_lt hK_norm hη_lt_one
    let uPert : (MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ)ˣ := Units.oneSub (-K) hK_lt
    let Tpert : MeasureTheory.Lp ℝ 1 μ ≃L[ℝ] MeasureTheory.Lp ℝ 1 μ :=
      ContinuousLinearEquiv.unitsEquiv ℝ (MeasureTheory.Lp ℝ 1 μ) uPert
    have hTpert_apply : ∀ f : MeasureTheory.Lp ℝ 1 μ, Tpert f = f + K f := fun f ↦ by
      change (uPert : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ) f = f + K f
      simp [uPert, sub_neg_eq_add]
    have hTpert_norm : ‖(Tpert : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ)‖ ≤ 1 + η := by
      have heq : (Tpert : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ) =
          ContinuousLinearMap.id ℝ (MeasureTheory.Lp ℝ 1 μ) + K :=
        ContinuousLinearMap.ext fun f ↦ hTpert_apply f
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hK_norm)
    have hpow_le : ∀ n : ℕ, ‖(-K) ^ n‖ ≤ η ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ n ih =>
        rw [pow_succ, pow_succ]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [norm_neg]; exact mul_le_mul ih hK_norm (norm_nonneg _) (pow_nonneg hη_pos.le n)
    have hTpert_symm_norm :
        ‖(Tpert.symm : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ)‖ ≤ (1 - η)⁻¹ := by
      change ‖∑' n : ℕ, (-K) ^ n‖ ≤ (1 - η)⁻¹
      have hsumm : Summable (fun n : ℕ ↦ ‖(-K) ^ n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le
          (summable_geometric_of_lt_one hη_pos.le hη_lt_one)
      calc ‖∑' n : ℕ, (-K) ^ n‖
          ≤ ∑' n : ℕ, ‖(-K) ^ n‖ := norm_tsum_le_tsum_norm hsumm
        _ ≤ ∑' n : ℕ, η ^ n :=
            hsumm.tsum_le_tsum hpow_le (summable_geometric_of_lt_one hη_pos.le hη_lt_one)
        _ = (1 - η)⁻¹ := tsum_geometric_of_lt_one hη_pos.le hη_lt_one
    let M₀ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ) := LinearMap.range Φ.toLinearMap
    have hTpert_maps : ∀ f ∈ γ₀, Tpert f ∈ M₀ := by
      intro f hf
      rw [hTpert_apply]
      have hf_repr : (⟨f, hf⟩ : γ₀) = ∑ r : Fin k, ψ₀ r f • b₀ r := by
        rw [← b₀.sum_repr ⟨f, hf⟩]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hψ₀_ext r ⟨f, hf⟩]; rfl
      have hf_val : f = ∑ r : Fin k, (ψ₀ r f) • (b₀ r : MeasureTheory.Lp ℝ 1 μ) := by
        have h1 := congrArg (Subtype.val : γ₀ → MeasureTheory.Lp ℝ 1 μ) hf_repr
        rwa [Submodule.coe_sum] at h1
      have hsum_eq : f + K f = ∑ r : Fin k, (ψ₀ r f) • w r := by
        calc f + K f
            = (∑ r : Fin k, (ψ₀ r f) • (b₀ r : MeasureTheory.Lp ℝ 1 μ)) + K f :=
              congrArg (· + K f) hf_val
          _ = (∑ r : Fin k, (ψ₀ r f) • (b₀ r : MeasureTheory.Lp ℝ 1 μ)) +
                ∑ r : Fin k, (ψ₀ r f) • (w r - (b₀ r : MeasureTheory.Lp ℝ 1 μ)) := by
              simp only [K, K_lin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
          _ = ∑ r : Fin k, (ψ₀ r f) • w r := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ by rw [← smul_add, add_sub_cancel]
      rw [hsum_eq]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hw_mem r)
    let F₀ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ) :=
      M₀.map Tpert.symm.toLinearEquiv.toLinearMap
    have hγ₀_le_F₀ : γ₀ ≤ F₀ := fun f hf ↦
      ⟨Tpert f, hTpert_maps f hf, Tpert.symm_apply_apply f⟩
    let eLpM₀ : lp (fun _ : Fin m ↦ ℝ) 1 ≃ₗᵢ[ℝ] M₀ := Φ.equivRange
    let eM₀F₀ : M₀ ≃L[ℝ] F₀ :=
      { toLinearEquiv := Tpert.symm.toLinearEquiv.submoduleMap M₀
        continuous_toFun := (Tpert.symm.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (Tpert.continuous.comp continuous_subtype_val).subtype_mk _ }
    let U₀ : lp (fun _ : Fin m ↦ ℝ) 1 ≃L[ℝ] F₀ := eLpM₀.toContinuousLinearEquiv.trans eM₀F₀
    have hU₀_norm : ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ ≤ (1 - η)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (by linarith)) fun c ↦ ?_
      change ‖Tpert.symm (Φ c)‖ ≤ (1 - η)⁻¹ * ‖c‖
      refine ((Tpert.symm : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ).le_opNorm
        (Φ c)).trans ?_
      rw [Φ.norm_map]
      exact mul_le_mul_of_nonneg_right hTpert_symm_norm (norm_nonneg c)
    have hU₀inv_norm : ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ ≤ 1 + η := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y ↦ ?_
      change ‖eLpM₀.symm (eM₀F₀.symm y)‖ ≤ (1 + η) * ‖y‖
      rw [eLpM₀.symm.norm_map]
      change ‖Tpert y.1‖ ≤ (1 + η) * ‖y‖
      refine ((Tpert : MeasureTheory.Lp ℝ 1 μ →L[ℝ] MeasureTheory.Lp ℝ 1 μ).le_opNorm
        y.1).trans ?_
      rw [← AddSubgroupClass.coe_norm]
      exact mul_le_mul_of_nonneg_right hTpert_norm (norm_nonneg y)
    have hprod : ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ *
        ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ ≤ 1 + ε := by
      have hη_bound : η ≤ ε / (2 + ε) := min_le_right _ _
      have hlin : (1 + η) ≤ (1 - η) * (1 + ε) := by
        have hmul : η * (2 + ε) ≤ ε := (le_div_iff₀ (by linarith)).mp hη_bound
        nlinarith
      calc ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ *
              ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖
          ≤ (1 - η)⁻¹ * (1 + η) :=
            mul_le_mul hU₀_norm hU₀inv_norm (norm_nonneg _) (inv_nonneg.mpr (by linarith))
        _ ≤ (1 - η)⁻¹ * ((1 - η) * (1 + ε)) :=
            mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (by linarith))
        _ = 1 + ε := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
    exact ⟨m, F₀, U₀, hγ₀_le_F₀, hprod⟩

/-- **Local $\mathcal{L}_{1, 1+}$ property of $C(\Delta)^*$** (`main.tex`, line 317): for every
finite-dimensional subspace `γ` of `StrongDual ℝ C(cantorSet, ℝ)` and every `ε > 0`, there exist
`m : ℕ`, a finite-dimensional subspace `E ≥ γ`, and a continuous linear equivalence
`U : lp (fun _ : Fin m ↦ ℝ) 1 ≃L[ℝ] E` such that `‖U‖ * ‖U⁻¹‖ ≤ 1 + ε`. -/
theorem exists_finDim_ell1_approx_dualCantor
    (γ : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ))) [FiniteDimensional ℝ γ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ)))
      (U : lp (fun _ : Fin m ↦ ℝ) 1 ≃L[ℝ] E),
      FiniteDimensional ℝ E ∧ γ ≤ E ∧
        ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ *
          ‖(U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ ≤ 1 + ε := by
  set k := Module.finrank ℝ γ
  let bγ : Module.Basis (Fin k) ℝ γ := Module.finBasis ℝ γ
  let μ : Measure cantorSet := ∑ r : Fin k, rieszTotalVarCantor (bγ r).1
  have hμ_fin : IsFiniteMeasure μ := by dsimp [μ, rieszTotalVarCantor]; infer_instance
  let J := lpOneToDualCantor μ
  have hγ_range : γ ≤ LinearMap.range J.toLinearMap := by
    intro φ hφ
    have hφ_eq : φ = ∑ r : Fin k, bγ.repr ⟨φ, hφ⟩ r • (bγ r).1 := by
      have h1 := congrArg (Subtype.val : γ → StrongDual ℝ C(cantorSet, ℝ))
        (bγ.sum_repr ⟨φ, hφ⟩).symm
      rwa [Submodule.coe_sum] at h1
    rw [hφ_eq]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    refine mem_range_lpOneToDualCantor_of_le (bγ r).1 ?_
    exact Finset.single_le_sum (f := fun r' : Fin k ↦ rieszTotalVarCantor (bγ r').1)
      (fun _ _ ↦ Measure.zero_le _) (Finset.mem_univ r)
  let γ₀ : Submodule ℝ (MeasureTheory.Lp ℝ 1 μ) := γ.comap J.toLinearMap
  have hγ₀_map : γ₀.map J.toLinearMap = γ := Submodule.map_comap_eq_of_le hγ_range
  let eγγ₀ : γ₀ ≃ₗᵢ[ℝ] γ :=
    (linearIsometrySubmoduleEquiv J γ₀).trans (LinearIsometryEquiv.ofEq _ _ hγ₀_map)
  have hγ₀_fin : FiniteDimensional ℝ γ₀ :=
    Module.Finite.of_basis (bγ.map eγγ₀.symm.toLinearEquiv)
  obtain ⟨m, F₀, U₀, hγ₀_le_F₀, hU₀_prod⟩ := exists_finDim_L1_subspace_approx μ γ₀ hε
  let E : Submodule ℝ (StrongDual ℝ C(cantorSet, ℝ)) := F₀.map J.toLinearMap
  have hγ_le_E : γ ≤ E := by rw [← hγ₀_map]; exact Submodule.map_mono hγ₀_le_F₀
  let eF₀E : F₀ ≃ₗᵢ[ℝ] E := linearIsometrySubmoduleEquiv J F₀
  let U : lp (fun _ : Fin m ↦ ℝ) 1 ≃L[ℝ] E := U₀.trans eF₀E.toContinuousLinearEquiv
  have hlp_fin : FiniteDimensional ℝ (lp (fun _ : Fin m ↦ ℝ) 1) := by
    let ePi : lp (fun _ : Fin m ↦ ℝ) 1 ≃ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun c ↦ c, invFun := fun v ↦ ⟨v, memℓp_gen (hasSum_fintype _).summable⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ePi.symm.finiteDimensional
  have hE_fin : FiniteDimensional ℝ E := U.toLinearEquiv.finiteDimensional
  have hU_norm : ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ ≤
      ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ ?_
    change ‖eF₀E (U₀ c)‖ ≤ ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ * ‖c‖
    rw [eF₀E.norm_map]
    exact (U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀).le_opNorm c
  have hUinv_norm : ‖(U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ ≤
      ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖U₀.symm (eF₀E.symm y)‖ ≤ ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ * ‖y‖
    refine ((U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1).le_opNorm _).trans ?_
    rw [eF₀E.symm.norm_map]
  refine ⟨m, E, U, hE_fin, hγ_le_E, ?_⟩
  calc ‖(U : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] E)‖ *
          ‖(U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖
      ≤ ‖(U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀)‖ *
          ‖(U₀.symm : F₀ →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1)‖ :=
        mul_le_mul hU_norm hUinv_norm
          (norm_nonneg (U.symm : E →L[ℝ] lp (fun _ : Fin m ↦ ℝ) 1))
          (norm_nonneg (U₀ : lp (fun _ : Fin m ↦ ℝ) 1 →L[ℝ] F₀))
    _ ≤ 1 + ε := hU₀_prod

end LocalEll1

end Papers.arxiv_2108_03057
