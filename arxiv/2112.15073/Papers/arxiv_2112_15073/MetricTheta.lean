module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.GeneralProperties
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lusin

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Metric Structure and Local Concentration Function `θ`

This module formalizes two parts of Dmitry Treschev's paper "$\mu$-norm of an operator":

* `Papers.«arxiv-2112.15073».norm_projSet_le_of_bounds` (`lem:piDf`, `\label{piDf}`, Section 9.1):
  an `L²`-localization bound for `‖π_D f‖` when `D ⊆ A`, `f = π_A f`, and `c ≤ |f| ≤ c⁻¹` on `A`.
* `Papers.«arxiv-2112.15073».thetaEps` and `Papers.«arxiv-2112.15073».thetaFn` (Section 5):
  the local ball concentration `θ_ε(x) = ‖W π_{B_ε(x)}‖²` and its right limit `θ(x)`.
* `prop:theta` (`\label{prop:theta}`, `\label{dim<inttheta}`): existence of the limit
  `lim_{ε → 0⁺} θ_ε(x) = θ(x)`, Borel measurability of `θ` on compact metric spaces via finite
  `ε_j`-nets, and the integral lower bound `‖W‖_μ² ≤ ∫ x, θ(x) ∂μ` via monotone approximation,
  Lusin's theorem, compact uniform continuity, and finite `ε`-net partitions.
* `exa:cantorian` (`\label{exa:cantorian}`): strict inequality `‖W‖_μ² < ∫ θ dμ` for the
  projector `W = π_U` onto a dense open set `U ⊂ AddCircle (2 * π)` of Haar measure `< 1`.

All statements and proofs hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology

section SubsetNormBound

private lemma norm_projSet_sq_eq_setIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    ‖projSet μ hs f‖ ^ 2 = ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [projSet_apply_ae μ hs f] with x hx
  rw [hx]
  by_cases hxs : x ∈ s
  · simp [hxs]
  · simp [hxs]

/-- **Lemma `lem:piDf` (`\label{piDf}`)**: for measurable `D ⊆ A`, `f = π_A f ∈ L²(X, μ)`,
and `c ≤ ‖f x‖ ≤ c⁻¹` almost everywhere on `A` (`0 < c`),
`‖π_D f‖ ≤ (√(μ.real D) / (c² √(μ.real A))) ‖f‖`. -/
theorem norm_projSet_le_of_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {D A : Set X} (hD : MeasurableSet D) (hA : MeasurableSet A)
    (hDA : D ⊆ A) {f : Lp ℂ 2 μ} (hf : projSet μ hA f = f) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᵐ x ∂μ, x ∈ A → c ≤ ‖f x‖ ∧ ‖f x‖ ≤ c⁻¹) :
    ‖projSet μ hD f‖ ≤ (Real.sqrt (μ.real D) / (c ^ 2 * Real.sqrt (μ.real A))) * ‖f‖ := by
  by_cases hμA : μ A = 0
  · have hμD : μ D = 0 := measure_mono_null hDA hμA
    rw [projSet_eq_zero_of_measure_zero μ hD hμD, zero_apply, norm_zero]
    positivity
  · have hμA_pos : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
    have hint_f : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
      (Lp.memLp f).integrable_norm_pow two_ne_zero
    have hf_sq : ‖f‖ ^ 2 = ∫ x in A, ‖f x‖ ^ 2 ∂μ := by
      conv_lhs => rw [← hf]
      rw [norm_projSet_sq_eq_setIntegral μ hA f]
    have hlow_ae : ∀ᵐ x ∂μ.restrict A, c ^ 2 ≤ ‖f x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem hA, (ae_restrict_of_ae hbound)] with x hxA hx
      exact pow_le_pow_left₀ hc.le (hx hxA).1 2
    have hlow : c ^ 2 * μ.real A ≤ ‖f‖ ^ 2 := by
      calc
        c ^ 2 * μ.real A = ∫ _ in A, c ^ 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in A, ‖f x‖ ^ 2 ∂μ :=
          integral_mono_ae (integrableOn_const (hs := measure_ne_top μ A))
            hint_f.integrableOn hlow_ae
        _ = ‖f‖ ^ 2 := hf_sq.symm
    have hup_ae : ∀ᵐ x ∂μ.restrict D, ‖f x‖ ^ 2 ≤ (c⁻¹) ^ 2 := by
      filter_upwards [ae_restrict_mem hD, (ae_restrict_of_ae hbound)] with x hxD hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hx (hDA hxD)).2 2
    have hup : ‖projSet μ hD f‖ ^ 2 ≤ (c⁻¹) ^ 2 * μ.real D := by
      rw [norm_projSet_sq_eq_setIntegral μ hD f]
      calc
        ∫ x in D, ‖f x‖ ^ 2 ∂μ ≤ ∫ _ in D, (c⁻¹) ^ 2 ∂μ :=
          integral_mono_ae hint_f.integrableOn
            (integrableOn_const (hs := measure_ne_top μ D)) hup_ae
        _ = (c⁻¹) ^ 2 * μ.real D := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hdenom_pos : 0 < c ^ 2 * μ.real A := mul_pos (pow_pos hc 2) hμA_pos
    have hfrac : 1 ≤ ‖f‖ ^ 2 / (c ^ 2 * μ.real A) := (one_le_div hdenom_pos).2 hlow
    have hsq :
        ‖projSet μ hD f‖ ^ 2 ≤
          ((Real.sqrt (μ.real D) / (c ^ 2 * Real.sqrt (μ.real A))) * ‖f‖) ^ 2 := by
      calc
        ‖projSet μ hD f‖ ^ 2 ≤ (c⁻¹) ^ 2 * μ.real D := hup
        _ = ((c⁻¹) ^ 2 * μ.real D) * 1 := (mul_one _).symm
        _ ≤ ((c⁻¹) ^ 2 * μ.real D) * (‖f‖ ^ 2 / (c ^ 2 * μ.real A)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = ((Real.sqrt (μ.real D) / (c ^ 2 * Real.sqrt (μ.real A))) * ‖f‖) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt measureReal_nonneg,
            Real.sq_sqrt hμA_pos.le]
          field_simp
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

end SubsetNormBound

section Theta

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] (W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)

omit [MetricSpace X] [BorelSpace X] in
private lemma norm_comp_projSet_sq_le_of_subset {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) :
    ‖W ∘L projSet μ hs‖ ^ 2 ≤ ‖W ∘L projSet μ ht‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _)
    (norm_comp_projSet_le_of_ae_subset μ W hs ht (by simp [sdiff_eq_empty.2 hst])) 2

/-- Local concentration `θ_ε(x) = ‖W π_{B_ε(x)}‖²` on the open `ε`-ball around `x`. -/
def thetaEps (x : X) (ε : ℝ) : ℝ :=
  ‖W ∘L projSet μ (measurableSet_ball (x := x) (ε := ε))‖ ^ 2

theorem thetaEps_def (x : X) (ε : ℝ) :
    thetaEps μ W x ε = ‖W ∘L projSet μ (measurableSet_ball (x := x) (ε := ε))‖ ^ 2 := by
  rw [thetaEps]

theorem thetaEps_nonneg (x : X) (ε : ℝ) : 0 ≤ thetaEps μ W x ε := by
  rw [thetaEps_def]
  exact sq_nonneg _

theorem thetaEps_le_opNorm_sq (x : X) (ε : ℝ) : thetaEps μ W x ε ≤ ‖W‖ ^ 2 := by
  rw [thetaEps_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_comp_projSet_le μ W _) 2

theorem thetaEps_mono (x : X) : Monotone (thetaEps μ W x) := by
  intro ε₁ ε₂ hε
  rw [thetaEps_def, thetaEps_def]
  exact norm_comp_projSet_sq_le_of_subset μ W _ _ (Metric.ball_subset_ball hε)

/-- Right limit function `θ(x) = inf_{ε > 0} θ_ε(x) = lim_{ε → 0⁺} θ_ε(x)`. -/
def thetaFn (x : X) : ℝ :=
  sInf (thetaEps μ W x '' Set.Ioi 0)

theorem thetaFn_def (x : X) : thetaFn μ W x = sInf (thetaEps μ W x '' Set.Ioi 0) := by
  rw [thetaFn]

private lemma bddBelow_thetaEps_image (x : X) :
    BddBelow (thetaEps μ W x '' Set.Ioi 0) :=
  ⟨0, by rintro _ ⟨ε, _, rfl⟩; exact thetaEps_nonneg μ W x ε⟩

private lemma nonempty_thetaEps_image (x : X) :
    (thetaEps μ W x '' Set.Ioi 0).Nonempty :=
  ⟨thetaEps μ W x 1, 1, zero_lt_one, rfl⟩

theorem thetaFn_nonneg (x : X) : 0 ≤ thetaFn μ W x := by
  rw [thetaFn_def]
  refine le_csInf (nonempty_thetaEps_image μ W x) ?_
  rintro _ ⟨ε, _, rfl⟩
  exact thetaEps_nonneg μ W x ε

theorem thetaFn_le_thetaEps (x : X) {ε : ℝ} (hε : 0 < ε) :
    thetaFn μ W x ≤ thetaEps μ W x ε := by
  rw [thetaFn_def]
  exact csInf_le (bddBelow_thetaEps_image μ W x) ⟨ε, hε, rfl⟩

theorem thetaFn_le_opNorm_sq (x : X) : thetaFn μ W x ≤ ‖W‖ ^ 2 :=
  (thetaFn_le_thetaEps μ W x zero_lt_one).trans (thetaEps_le_opNorm_sq μ W x 1)

/-- **Proposition `prop:theta` (existence of limit)**: `lim_{ε → 0⁺} θ_ε(x) = θ(x)`. -/
theorem tendsto_thetaEps_nhdsGT (x : X) :
    Tendsto (thetaEps μ W x) (𝓝[>] 0) (𝓝 (thetaFn μ W x)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ha.trans_le (thetaFn_le_thetaEps μ W x hε)
  · rw [thetaFn_def] at hb
    obtain ⟨_, ⟨δ, hδ, rfl⟩, hδb⟩ := exists_lt_of_csInf_lt (nonempty_thetaEps_image μ W x) hb
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (thetaEps_mono μ W x hε.2.le).trans_lt hδb

private def epsSeq (j : ℕ) : ℝ :=
  (1 / 3 : ℝ) ^ (j + 1)

private lemma epsSeq_pos (j : ℕ) : 0 < epsSeq j := by
  dsimp [epsSeq]
  positivity

private lemma three_mul_epsSeq_succ (j : ℕ) : 3 * epsSeq (j + 1) = epsSeq j := by
  dsimp [epsSeq]
  rw [pow_succ']
  ring

private lemma tendsto_epsSeq : Tendsto epsSeq atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ ↦ (1 / 3 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact h.comp (tendsto_add_atTop_nat 1)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_fin_net [CompactSpace X] [Nonempty X] {r : ℝ} (hr : 0 < r) :
    ∃ (K : ℕ) (pts : Fin (K + 1) → X), ∀ x : X, ∃ k : Fin (K + 1), dist (pts k) x < r := by
  obtain ⟨t, _, htfin, htcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hr
  let fset : Finset X := htfin.toFinset
  have hfne : fset.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀ := htcov (Set.mem_univ x₀)
    simp only [Set.mem_iUnion, exists_prop] at hx₀
    obtain ⟨y, hyt, _⟩ := hx₀
    exact ⟨y, htfin.mem_toFinset.2 hyt⟩
  have hcard : 1 ≤ fset.card := Finset.card_pos.mpr hfne
  let K : ℕ := fset.card - 1
  have hK : K + 1 = fset.card := Nat.sub_add_cancel hcard
  let pts : Fin (K + 1) → X := fun k ↦ (fset.equivFin.symm (k.cast hK)).1
  refine ⟨K, pts, fun x ↦ ?_⟩
  have hx := htcov (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨y, hyt, hxy⟩ := hx
  have hyf : y ∈ fset := htfin.mem_toFinset.2 hyt
  let k : Fin (K + 1) := (fset.equivFin ⟨y, hyf⟩).cast hK.symm
  refine ⟨k, ?_⟩
  have hpk : pts k = y := by
    simp [pts, k]
  rw [hpk, dist_comm]
  exact Metric.mem_ball.1 hxy

omit [MeasurableSpace X] [BorelSpace X] in
private lemma nearestIdx_set_nonempty {K : ℕ} (pts : Fin (K + 1) → X) (x : X) :
    (Finset.univ.filter fun k ↦ ∀ i, dist (pts k) x ≤ dist (pts i) x).Nonempty := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (fun k ↦ dist (pts k) x) Finset.univ_nonempty
  exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, fun i ↦ hk i (Finset.mem_univ i)⟩⟩

private noncomputable def nearestIdx {K : ℕ} (pts : Fin (K + 1) → X) (x : X) : Fin (K + 1) := by
  classical
  exact (Finset.univ.filter fun k ↦ ∀ i, dist (pts k) x ≤ dist (pts i) x).min'
    (nearestIdx_set_nonempty pts x)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma dist_nearestIdx_le {K : ℕ} (pts : Fin (K + 1) → X) (x : X) (i : Fin (K + 1)) :
    dist (pts (nearestIdx pts x)) x ≤ dist (pts i) x := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun k ↦ ∀ j, dist (pts k) x ≤ dist (pts j) x)
    (nearestIdx_set_nonempty pts x)
  exact (Finset.mem_filter.1 hmem).2 i

omit [MeasurableSpace X] [BorelSpace X] in
private lemma nearestIdx_eq_iff {K : ℕ} (pts : Fin (K + 1) → X) (x : X) (k : Fin (K + 1)) :
    nearestIdx pts x = k ↔
      (∀ i, dist (pts k) x ≤ dist (pts i) x) ∧ (∀ i < k, dist (pts k) x < dist (pts i) x) := by
  classical
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun m ↦ ∀ i, dist (pts m) x ≤ dist (pts i) x
  have hS : S.Nonempty := nearestIdx_set_nonempty pts x
  change S.min' hS = k ↔ _
  constructor
  · intro hmin
    have hkS : k ∈ S := hmin ▸ Finset.min'_mem S hS
    refine ⟨(Finset.mem_filter.1 hkS).2, fun i hik ↦ ?_⟩
    have hiS : i ∉ S := fun hi ↦ hik.not_ge (hmin ▸ Finset.min'_le S i hi)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hiS
    obtain ⟨m, hm⟩ := hiS
    exact ((Finset.mem_filter.1 hkS).2 m).trans_lt hm
  · rintro ⟨hk1, hk2⟩
    have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk1⟩
    refine le_antisymm (Finset.min'_le S k hkS) (Finset.le_min' S hS k fun m hm ↦ ?_)
    by_contra hmk
    have hlt : m < k := lt_of_not_ge hmk
    exact (hk2 m hlt).not_ge ((Finset.mem_filter.1 hm).2 k)

private lemma measurable_nearestIdx {K : ℕ} (pts : Fin (K + 1) → X) :
    Measurable (nearestIdx pts) := by
  intro s _
  have hs : (nearestIdx pts) ⁻¹' s = ⋃ k ∈ s, {x : X | nearestIdx pts x = k} := by
    ext x
    simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have hset : {x : X | nearestIdx pts x = k} =
      (⋂ i, {x : X | dist (pts k) x ≤ dist (pts i) x}) ∩
        (⋂ i, ⋂ (_ : i < k), {x : X | dist (pts k) x < dist (pts i) x}) := by
    ext x
    simp [nearestIdx_eq_iff]
  rw [hset]
  have hd : ∀ m, Measurable (fun x : X ↦ dist (pts m) x) := fun m ↦
    (continuous_const.dist continuous_id).measurable
  refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ measurableSet_le (hd k) (hd i)) ?_
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hd k) (hd i)

private noncomputable def netPtsSeq [CompactSpace X] [Nonempty X] (j : ℕ) :
    Σ K : ℕ, Fin (K + 1) → X :=
  ⟨(exists_fin_net (epsSeq_pos j)).choose,
    (exists_fin_net (epsSeq_pos j)).choose_spec.choose⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma netPtsSeq_cover [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) :
    ∃ k : Fin ((netPtsSeq j).1 + 1), dist ((netPtsSeq j).2 k) x < epsSeq j :=
  (exists_fin_net (epsSeq_pos j)).choose_spec.choose_spec x

private noncomputable def yNet [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) : X :=
  (netPtsSeq j).2 (nearestIdx (netPtsSeq j).2 x)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma dist_yNet_lt [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) :
    dist (yNet j x) x < epsSeq j := by
  obtain ⟨k, hk⟩ := netPtsSeq_cover j x
  exact (dist_nearestIdx_le (netPtsSeq j).2 x k).trans_lt hk

private noncomputable def thetaTilde [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) : ℝ :=
  ‖W ∘L projSet μ (measurableSet_ball (x := yNet j x) (ε := 2 * epsSeq j))‖ ^ 2

private lemma measurable_thetaTilde [CompactSpace X] [Nonempty X] (j : ℕ) :
    Measurable (thetaTilde μ W j) := by
  let g : Fin ((netPtsSeq j).1 + 1) → ℝ := fun k ↦
    ‖W ∘L projSet μ (measurableSet_ball (x := (netPtsSeq j).2 k) (ε := 2 * epsSeq j))‖ ^ 2
  have hcomp : thetaTilde μ W j = g ∘ nearestIdx (netPtsSeq j).2 := by
    ext x
    rfl
  rw [hcomp]
  exact (measurable_of_countable g).comp (measurable_nearestIdx _)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma ball_subset_ball_yNet [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) :
    Metric.ball x (epsSeq j) ⊆ Metric.ball (yNet j x) (2 * epsSeq j) := by
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  calc
    dist z (yNet j x) ≤ dist z x + dist x (yNet j x) := dist_triangle z x (yNet j x)
    _ < epsSeq j + epsSeq j := by
      rw [dist_comm x (yNet j x)]
      exact add_lt_add hz (dist_yNet_lt j x)
    _ = 2 * epsSeq j := (two_mul _).symm

omit [MeasurableSpace X] [BorelSpace X] in
private lemma ball_yNet_subset_ball [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) :
    Metric.ball (yNet j x) (2 * epsSeq j) ⊆ Metric.ball x (3 * epsSeq j) := by
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  calc
    dist z x ≤ dist z (yNet j x) + dist (yNet j x) x := dist_triangle z (yNet j x) x
    _ < 2 * epsSeq j + epsSeq j := add_lt_add hz (dist_yNet_lt j x)
    _ = 3 * epsSeq j := by ring

private lemma thetaEps_le_thetaTilde [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) :
    thetaEps μ W x (epsSeq j) ≤ thetaTilde μ W j x := by
  rw [thetaEps_def, thetaTilde]
  exact norm_comp_projSet_sq_le_of_subset μ W _ _ (ball_subset_ball_yNet j x)

private lemma thetaTilde_le_thetaEps [CompactSpace X] [Nonempty X] (j : ℕ) (x : X) :
    thetaTilde μ W j x ≤ thetaEps μ W x (3 * epsSeq j) := by
  rw [thetaEps_def, thetaTilde]
  exact norm_comp_projSet_sq_le_of_subset μ W _ _ (ball_yNet_subset_ball j x)

private lemma tendsto_thetaTilde [CompactSpace X] [Nonempty X] (x : X) :
    Tendsto (fun j ↦ thetaTilde μ W j x) atTop (𝓝 (thetaFn μ W x)) := by
  have h1 : Tendsto (fun j ↦ thetaEps μ W x (epsSeq j)) atTop (𝓝 (thetaFn μ W x)) :=
    (tendsto_thetaEps_nhdsGT μ W x).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_epsSeq, Eventually.of_forall epsSeq_pos⟩)
  have h2 : Tendsto (fun j ↦ thetaEps μ W x (3 * epsSeq j)) atTop (𝓝 (thetaFn μ W x)) := by
    refine (tendsto_thetaEps_nhdsGT μ W x).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j ↦ mul_pos three_pos
      (epsSeq_pos j)⟩
    simpa only [mul_zero] using tendsto_epsSeq.const_mul 3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun j ↦ thetaEps_le_thetaTilde μ W j x) (fun j ↦ thetaTilde_le_thetaEps μ W j x)

private lemma thetaTilde_antitone [CompactSpace X] [Nonempty X] (x : X) :
    Antitone (fun j ↦ thetaTilde μ W j x) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [thetaTilde, thetaTilde]
  refine norm_comp_projSet_sq_le_of_subset μ W _ _ fun z hz ↦ ?_
  rw [Metric.mem_ball] at hz ⊢
  calc
    dist z (yNet j x) ≤ dist z (yNet (j + 1) x) + dist (yNet (j + 1) x) x + dist x (yNet j x) :=
      dist_triangle4 z (yNet (j + 1) x) x (yNet j x)
    _ < 2 * epsSeq (j + 1) + epsSeq (j + 1) + epsSeq j := by
      rw [dist_comm x (yNet j x)]
      exact add_lt_add (add_lt_add hz (dist_yNet_lt (j + 1) x)) (dist_yNet_lt j x)
    _ = 3 * epsSeq (j + 1) + epsSeq j := by ring
    _ = 2 * epsSeq j := by rw [three_mul_epsSeq_succ, two_mul]

/-- **Proposition `prop:theta` (measurability)**: on a compact metric space, `θ` is measurable. -/
theorem measurable_thetaFn [CompactSpace X] : Measurable (thetaFn μ W) := by
  by_cases hX : Nonempty X
  · exact measurable_of_tendsto_metrizable (fun j ↦ measurable_thetaTilde μ W j)
      (tendsto_pi_nhds.2 fun x ↦ tendsto_thetaTilde μ W x)
  · intro s _
    have : IsEmpty X := not_nonempty_iff.1 hX
    rw [Set.eq_empty_of_isEmpty ((thetaFn μ W) ⁻¹' s)]
    exact MeasurableSet.empty

private lemma integrable_thetaFn [CompactSpace X] : Integrable (thetaFn μ W) μ := by
  refine Integrable.mono' (integrable_const (‖W‖ ^ 2)) (measurable_thetaFn μ W).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (thetaFn_nonneg μ W x)]
  exact thetaFn_le_opNorm_sq μ W x

/-- **Proposition `prop:theta` (`\label{dim<inttheta}`)**: on a compact metric space,
`‖W‖_μ² ≤ ∫ x, θ(x) ∂μ`. -/
theorem muNormSq_le_integral_thetaFn [CompactSpace X] :
    muNormSq μ W ≤ ∫ x, thetaFn μ W x ∂μ := by
  by_cases hX : Nonempty X
  swap
  · have hμ0 : μ Set.univ = 0 := by
      have hempty : (Set.univ : Set X) = ∅ := Set.univ_eq_empty_iff.2 (not_nonempty_iff.1 hX)
      rw [hempty, measure_empty]
    have hμr0 : μ.real Set.univ = 0 := by simp [measureReal_def, hμ0]
    have hnorm0 : muNormSq μ W ≤ 0 := by
      have h1 := (muNormSq_le_partitionMeanSq μ (AEPartition.trivial μ MeasurableSet.univ) W).trans
        (partitionMeanSq_le_opNorm_sq μ _ W)
      simpa [hμr0] using h1
    have hint0 : ∫ x, thetaFn μ W x ∂μ = 0 := by
      rw [← setIntegral_univ, show (Set.univ : Set X) = ∅ from Set.univ_eq_empty_iff.2
        (not_nonempty_iff.1 hX), setIntegral_empty]
    linarith
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let σ : ℝ := δ / (4 * (μ.real Set.univ + 1))
    let σ₁ : ℝ := δ / (4 * (‖W‖ ^ 2 + 1))
    let σ₂ : ℝ := δ / (4 * (μ.real Set.univ + 1))
    have hσ : 0 < σ := by positivity
    have hσ₁ : 0 < σ₁ := by positivity
    have hσ₂ : 0 < σ₂ := by positivity
    let Sset : ℕ → Set X := fun j ↦ {x : X | σ < thetaTilde μ W j x - thetaFn μ W x}
    have hSset_meas : ∀ j, MeasurableSet (Sset j) := fun j ↦
      measurableSet_lt measurable_const ((measurable_thetaTilde μ W j).sub (measurable_thetaFn μ W))
    have hSset_anti : Antitone Sset := by
      intro j₁ j₂ hj x hx
      exact hx.trans_le (sub_le_sub_right (thetaTilde_antitone μ W x hj) _)
    have hSset_iInter : ⋂ j, Sset j = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, Sset,
        Set.mem_ofPred_eq]
      have htend : Tendsto (fun j ↦ thetaTilde μ W j x - thetaFn μ W x) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_thetaTilde μ W x).sub (tendsto_const_nhds (x := thetaFn μ W x))
      obtain ⟨j, hj⟩ := ((tendsto_order.1 htend).2 σ hσ).exists
      exact ⟨j, hj.not_gt⟩
    have hSset_tendsto : Tendsto (fun j ↦ μ (Sset j)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j ↦ μ (Sset j)) atTop (𝓝 (μ (⋂ j, Sset j))) :=
        tendsto_measure_iInter_atTop (fun j ↦ (hSset_meas j).nullMeasurableSet)
          hSset_anti ⟨0, measure_ne_top μ _⟩
      rwa [hSset_iInter, measure_empty] at h0
    obtain ⟨j', hj'⟩ :=
      (hSset_tendsto.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hσ₁))).exists
    obtain ⟨F, _, hFclosed, hFμ, hFcont⟩ :=
      (measurable_thetaFn μ W).exists_isClosed_measure_sdiff_lt_continuousOn
        MeasurableSet.univ (measure_ne_top μ Set.univ) (ENNReal.ofReal_pos.2 hσ₁).ne'
    have hFcμ : μ Fᶜ < ENNReal.ofReal σ₁ := by
      rw [Set.compl_eq_univ_sdiff]
      exact hFμ
    have hFcompact : IsCompact F := hFclosed.isCompact
    obtain ⟨ε'', hε'', hUnif⟩ :=
      Metric.uniformContinuousOn_iff.1 (hFcompact.uniformContinuousOn_of_continuous hFcont) σ₂ hσ₂
    let ε : ℝ := min (epsSeq j' / 2) (ε'' / 2)
    have hε_pos : 0 < ε := lt_min (half_pos (epsSeq_pos j')) (half_pos hε'')
    have hε_lt_j' : ε < epsSeq j' :=
      (min_le_left _ _).trans_lt (half_lt_self (epsSeq_pos j'))
    have hε_lt_uc : ε < ε'' := (min_le_right _ _).trans_lt (half_lt_self hε'')
    let S : Set X := Fᶜ ∪ Sset j'
    have hSmeas : MeasurableSet S := hFclosed.measurableSet.compl.union (hSset_meas j')
    have hS_real : μ.real S ≤ 2 * σ₁ := by
      have hle : μ S ≤ μ Fᶜ + μ (Sset j') := measure_union_le _ _
      have hle' : μ S ≤ ENNReal.ofReal (2 * σ₁) := by
        refine hle.trans ?_
        rw [two_mul, ENNReal.ofReal_add hσ₁.le hσ₁.le]
        exact add_le_add hFcμ.le hj'.le
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle'
    have hG_tb : TotallyBounded Sᶜ :=
      isCompact_univ.totallyBounded.subset (Set.subset_univ Sᶜ)
    obtain ⟨t, htG, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded hG_tb ε hε_pos
    let fset : Finset X := htfin.toFinset
    let K : ℕ := fset.card
    let y : Fin K → X := fun k ↦ (fset.equivFin.symm k).1
    have hy_mem : ∀ k : Fin K, y k ∈ Sᶜ := fun k ↦
      htG (htfin.mem_toFinset.1 (fset.equivFin.symm k).2)
    have hcov : Sᶜ ⊆ ⋃ k : Fin K, Metric.ball (y k) ε := by
      intro x hx
      have hxt := htcov hx
      simp only [Set.mem_iUnion, exists_prop] at hxt
      obtain ⟨z, hzt, hxz⟩ := hxt
      have hzf : z ∈ fset := htfin.mem_toFinset.2 hzt
      refine Set.mem_iUnion.2 ⟨fset.equivFin ⟨z, hzf⟩, ?_⟩
      simpa [y] using hxz
    let Xpart : Fin K → Set X := fun k ↦
      (Metric.ball (y k) ε \ S) \ ⋃ (i : Fin K) (_ : i < k), Metric.ball (y i) ε
    have hXpart_meas : ∀ k : Fin K, MeasurableSet (Xpart k) := fun k ↦
      (measurableSet_ball.diff hSmeas).diff
        (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
    have hXpart_disj : Pairwise (Function.onFun Disjoint Xpart) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases hne.lt_or_gt with hlt | hlt
      · exact hx₂.2 (Set.mem_iUnion₂.2 ⟨k₁, hlt, hx₁.1.1⟩)
      · exact hx₁.2 (Set.mem_iUnion₂.2 ⟨k₂, hlt, hx₂.1.1⟩)
    let χ : AEPartition μ Set.univ :=
      { size := K + 1
        part := Fin.cases S Xpart
        measurableSet_part := Fin.cases hSmeas hXpart_meas
        ae_subset := fun _ ↦ by simp
        ae_cover := by
          classical
          have hcov_all : (Set.univ : Set X) \ ⋃ i : Fin (K + 1), Fin.cases S Xpart i = ∅ := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, true_and,
              Set.mem_empty_iff_false, iff_false, not_not]
            by_cases hxS : x ∈ S
            · exact ⟨0, by simpa using hxS⟩
            · have hx_cov : ∃ k : Fin K, x ∈ Metric.ball (y k) ε :=
                Set.mem_iUnion.1 (hcov hxS)
              let ks : Finset (Fin K) := Finset.univ.filter fun k ↦ x ∈ Metric.ball (y k) ε
              have hks : ks.Nonempty := by
                obtain ⟨k, hk⟩ := hx_cov
                exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
              let k₀ := ks.min' hks
              have hk₀ := Finset.mem_filter.1 (Finset.min'_mem ks hks)
              refine ⟨k₀.succ, ?_⟩
              simp only [Fin.cases_succ, Xpart, Set.mem_sdiff, Set.mem_iUnion, not_exists]
              refine ⟨⟨hk₀.2, hxS⟩, fun i hi hxi ↦ ?_⟩
              have hi_ks : i ∈ ks := Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩
              exact hi.not_ge (Finset.min'_le ks i hi_ks)
          simp [hcov_all]
        ae_pairwiseDisjoint := by
          intro i j hij
          refine Fin.cases (fun j hij ↦ ?_) (fun k₁ j hij ↦ ?_) i j hij
          · refine Fin.cases (fun h ↦ False.elim (h rfl)) (fun k _ ↦ ?_) j hij
            have hinter : S ∩ Xpart k = ∅ := by
              ext x
              exact ⟨fun ⟨hxS, hxX⟩ ↦ hxX.1.2 hxS, False.elim⟩
            change μ (S ∩ Xpart k) = 0
            simp [hinter]
          · refine Fin.cases (fun _ ↦ ?_) (fun k₂ hij ↦ ?_) j hij
            · have hinter : Xpart k₁ ∩ S = ∅ := by
                ext x
                exact ⟨fun ⟨hxX, hxS⟩ ↦ hxX.1.2 hxS, False.elim⟩
              change μ (Xpart k₁ ∩ S) = 0
              simp [hinter]
            · have hne : k₁ ≠ k₂ := fun heq ↦ hij (congrArg Fin.succ heq)
              change μ (Xpart k₁ ∩ Xpart k₂) = 0
              rw [(hXpart_disj hne).inter_eq, measure_empty] }
    have hpart_bound : ∀ k : Fin K,
        μ.real (Xpart k) * ‖W ∘L projSet μ (hXpart_meas k)‖ ^ 2 ≤
          (∫ x in Xpart k, thetaFn μ W x ∂μ) + μ.real (Xpart k) * (σ + σ₂) := by
      intro k
      have hX_sub : Xpart k ⊆ Metric.ball (yNet j' (y k)) (2 * epsSeq j') := by
        intro x hx
        have hball : x ∈ Metric.ball (y k) (epsSeq j') :=
          Metric.ball_subset_ball hε_lt_j'.le hx.1.1
        exact ball_subset_ball_yNet j' (y k) hball
      have hnorm_le : ‖W ∘L projSet μ (hXpart_meas k)‖ ^ 2 ≤ thetaTilde μ W j' (y k) := by
        rw [thetaTilde]
        exact norm_comp_projSet_sq_le_of_subset μ W (hXpart_meas k) _ hX_sub
      have hyk_notS : y k ∉ Sset j' := fun h ↦ (hy_mem k) (Or.inr h)
      have hyk_F : y k ∈ F := by
        by_contra h
        exact (hy_mem k) (Or.inl h)
      have htilde_le : thetaTilde μ W j' (y k) ≤ thetaFn μ W (y k) + σ := by
        have hle : thetaTilde μ W j' (y k) - thetaFn μ W (y k) ≤ σ := by
          simpa [Sset] using hyk_notS
        linarith
      have hpt : ∀ x ∈ Xpart k,
          ‖W ∘L projSet μ (hXpart_meas k)‖ ^ 2 ≤ thetaFn μ W x + (σ + σ₂) := by
        intro x hx
        have hxF : x ∈ F := by
          by_contra h
          exact hx.1.2 (Or.inl h)
        have hdist : dist x (y k) < ε'' := (Metric.mem_ball.1 hx.1.1).trans hε_lt_uc
        have huc := hUnif x hxF (y k) hyk_F hdist
        rw [Real.dist_eq, abs_sub_lt_iff] at huc
        linarith
      have hint_X : IntegrableOn (fun x ↦ thetaFn μ W x + (σ + σ₂)) (Xpart k) μ :=
        (integrable_thetaFn μ W).integrableOn.add
          (integrableOn_const (hs := measure_ne_top μ (Xpart k)))
      calc
        μ.real (Xpart k) * ‖W ∘L projSet μ (hXpart_meas k)‖ ^ 2
            = ∫ _ in Xpart k, ‖W ∘L projSet μ (hXpart_meas k)‖ ^ 2 ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Xpart k, (thetaFn μ W x + (σ + σ₂)) ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ (Xpart k)))
            hint_X (hXpart_meas k) hpt
        _ = (∫ x in Xpart k, thetaFn μ W x ∂μ) + ∫ _ in Xpart k, (σ + σ₂) ∂μ :=
          integral_add (integrable_thetaFn μ W).integrableOn
            (integrableOn_const (hs := measure_ne_top μ (Xpart k)))
        _ = (∫ x in Xpart k, thetaFn μ W x ∂μ) + μ.real (Xpart k) * (σ + σ₂) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hsum_int :
        ∑ k : Fin K, ∫ x in Xpart k, thetaFn μ W x ∂μ ≤ ∫ x, thetaFn μ W x ∂μ := by
      rw [← integral_iUnion_fintype hXpart_meas hXpart_disj
        (fun k ↦ (integrable_thetaFn μ W).integrableOn)]
      exact setIntegral_le_integral (integrable_thetaFn μ W)
        (Eventually.of_forall (thetaFn_nonneg μ W))
    have hsum_meas : ∑ k : Fin K, μ.real (Xpart k) ≤ μ.real Set.univ := by
      have htot := AEPartition.sum_measureReal_eq χ
      rw [Fin.sum_univ_succ] at htot
      have h0 : (χ.part 0) = S := rfl
      have hsuc : ∀ k : Fin K, χ.part k.succ = Xpart k := fun _ ↦ rfl
      simp only [h0, hsuc] at htot
      linarith [measureReal_nonneg (μ := μ) (s := S)]
    have hchi_le : partitionMeanSq μ χ W ≤
        (∫ x, thetaFn μ W x ∂μ) + (2 * σ₁ * ‖W‖ ^ 2 + μ.real Set.univ * (σ + σ₂)) := by
      rw [partitionMeanSq_def, Fin.sum_univ_succ]
      have h0_eq : μ.real (χ.part 0) * ‖W ∘L projSet μ (χ.measurableSet_part 0)‖ ^ 2 ≤
          2 * σ₁ * ‖W‖ ^ 2 := by
        have hp0 : χ.part 0 = S := rfl
        simp only [hp0]
        calc
          μ.real S * ‖W ∘L projSet μ _‖ ^ 2 ≤ μ.real S * ‖W‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_comp_projSet_le μ W _) 2)
              measureReal_nonneg
          _ ≤ 2 * σ₁ * ‖W‖ ^ 2 := mul_le_mul_of_nonneg_right hS_real (sq_nonneg _)
      have hsuc_eq :
          ∑ k : Fin K,
              μ.real (χ.part k.succ) * ‖W ∘L projSet μ (χ.measurableSet_part k.succ)‖ ^ 2 ≤
            (∫ x, thetaFn μ W x ∂μ) + μ.real Set.univ * (σ + σ₂) := by
        calc
          ∑ k : Fin K,
              μ.real (χ.part k.succ) * ‖W ∘L projSet μ (χ.measurableSet_part k.succ)‖ ^ 2
              = ∑ k : Fin K, μ.real (Xpart k) * ‖W ∘L projSet μ (hXpart_meas k)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ ↦ rfl
          _ ≤ ∑ k : Fin K, ((∫ x in Xpart k, thetaFn μ W x ∂μ) + μ.real (Xpart k) * (σ + σ₂)) :=
            Finset.sum_le_sum fun k _ ↦ hpart_bound k
          _ = (∑ k : Fin K, ∫ x in Xpart k, thetaFn μ W x ∂μ) +
                (∑ k : Fin K, μ.real (Xpart k)) * (σ + σ₂) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
          _ ≤ (∫ x, thetaFn μ W x ∂μ) + μ.real Set.univ * (σ + σ₂) := by
            gcongr
      linarith
    have hdelta : 2 * σ₁ * ‖W‖ ^ 2 + μ.real Set.univ * (σ + σ₂) < δ := by
      have hterm1 : 2 * σ₁ * ‖W‖ ^ 2 < δ / 2 := by
        dsimp [σ₁]
        have hpos : 0 < ‖W‖ ^ 2 + 1 := by positivity
        have hlt : ‖W‖ ^ 2 / (‖W‖ ^ 2 + 1) < 1 := (div_lt_one hpos).2 (lt_add_one _)
        calc
          2 * (δ / (4 * (‖W‖ ^ 2 + 1))) * ‖W‖ ^ 2
              = (δ / 2) * (‖W‖ ^ 2 / (‖W‖ ^ 2 + 1)) := by field_simp; ring
          _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hδ)
          _ = δ / 2 := mul_one _
      have hterm2 : μ.real Set.univ * (σ + σ₂) < δ / 2 := by
        dsimp [σ, σ₂]
        have hpos : 0 < μ.real Set.univ + 1 := by positivity
        have hlt : μ.real Set.univ / (μ.real Set.univ + 1) < 1 := (div_lt_one hpos).2 (lt_add_one _)
        calc
          μ.real Set.univ * (δ / (4 * (μ.real Set.univ + 1)) + δ / (4 * (μ.real Set.univ + 1)))
              = (δ / 2) * (μ.real Set.univ / (μ.real Set.univ + 1)) := by field_simp; ring
          _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hδ)
          _ = δ / 2 := mul_one _
      linarith
    calc
      muNormSq μ W ≤ partitionMeanSq μ χ W := muNormSq_le_partitionMeanSq μ χ W
      _ ≤ (∫ x, thetaFn μ W x ∂μ) + (2 * σ₁ * ‖W‖ ^ 2 + μ.real Set.univ * (σ + σ₂)) := hchi_le
      _ < (∫ x, thetaFn μ W x ∂μ) + δ := add_lt_add_right hdelta _

end Theta

section CantorianExample

/-- Local positivity fact `0 < 2 * π` for `AddCircle (2 * π)`. -/
local instance instFactPosTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- **Example `exa:cantorian` (`\label{exa:cantorian}`)**: on `T = AddCircle (2 * π)` with
normalized Haar measure, the projector `W = π_U` onto a dense open set `U` of measure `< 1`
satisfies `θ ≡ 1` while `‖W‖_μ² = μ(U) < 1 = ∫ θ dμ`. -/
theorem exists_isOpen_dense_strict_muNormSq_lt_integral_thetaFn :
    ∃ (U : Set (AddCircle (2 * Real.pi))) (hU : MeasurableSet U),
      IsOpen U ∧ Dense U ∧
        (∀ x, thetaFn AddCircle.haarAddCircle (projSet AddCircle.haarAddCircle hU) x = 1) ∧
        muNormSq AddCircle.haarAddCircle (projSet AddCircle.haarAddCircle hU) <
          ∫ x, thetaFn AddCircle.haarAddCircle
            (projSet AddCircle.haarAddCircle hU) x ∂AddCircle.haarAddCircle := by
  let haar : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  let seq : ℕ → AddCircle (2 * Real.pi) := TopologicalSpace.denseSeq (AddCircle (2 * Real.pi))
  let r : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) / 2 ^ (n + 1)
  let U : Set (AddCircle (2 * Real.pi)) := ⋃ n : ℕ, Metric.ball (seq n) (r n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_dense : Dense U := by
    refine (TopologicalSpace.denseRange_denseSeq (AddCircle (2 * Real.pi))).mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, Metric.mem_ball_self (hr_pos n)⟩
  have hhaar_ball : ∀ (z : AddCircle (2 * Real.pi)) (n : ℕ),
      haar (Metric.ball z (r n)) ≤
        (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    intro z n
    have h1 : haar (Metric.ball z (r n)) ≤ haar (Metric.closedBall z (r n)) :=
      measure_mono Metric.ball_subset_closedBall
    have h2 : haar (Metric.closedBall z (r n)) =
        (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ENNReal.ofReal (min (2 * Real.pi) (2 * r n)) := by
      dsimp [haar]
      rw [AddCircle.haarAddCircle_eq_smul_volume, smul_apply, smul_eq_mul,
        AddCircle.volume_closedBall]
    have h3 : min (2 * Real.pi) (2 * r n) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
      refine min_le_of_right_le ?_
      dsimp [r]
      refine le_of_eq ?_
      rw [pow_succ', div_pow, one_pow]
      field_simp
    exact h1.trans (h2.trans_le (by gcongr))
  have hU_lt_one : haar U < 1 := by
    have hsum_half : ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) =
        ENNReal.ofReal (1 / 2) := by
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) =
            ENNReal.ofReal (1 / 4) * (2⁻¹ : ℝ≥0∞) ^ n := by
        intro n
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          show ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
      simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hpi_gt : (1 / 2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hfrac_lt : (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_inv_of_pos Real.two_pi_pos, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 ?_
      rw [inv_mul_lt_one₀ Real.two_pi_pos]
      exact hpi_gt
    calc
      haar U ≤ ∑' n : ℕ, haar (Metric.ball (seq n) (r n)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) :=
        tsum_le_tsum fun n ↦ hhaar_ball (seq n) n
      _ = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.tsum_mul_left, hsum_half]
      _ < 1 := hfrac_lt
  have htheta : ∀ x : AddCircle (2 * Real.pi),
      thetaFn haar (projSet haar hU_meas) x = 1 := by
    intro x
    have heps : ∀ ε ∈ Set.Ioi (0 : ℝ),
        thetaEps haar (projSet haar hU_meas) x ε = 1 := by
      intro ε hε
      rw [thetaEps_def, projSet_comp_projSet]
      have hopen : IsOpen (U ∩ Metric.ball x ε) := hU_open.inter Metric.isOpen_ball
      have hne : (U ∩ Metric.ball x ε).Nonempty := by
        rw [Set.inter_comm]
        exact hU_dense.inter_open_nonempty _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
      have hpos : 0 < haar (U ∩ Metric.ball x ε) := hopen.measure_pos haar hne
      rw [norm_projSet_sq_eq, ite_eq_left_iff.2 fun h ↦ absurd hpos h]
    have himg : thetaEps haar (projSet haar hU_meas) x '' Set.Ioi 0 = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ε, hε, rfl⟩
        exact heps ε hε
      · rintro rfl
        exact ⟨1, zero_lt_one, heps 1 zero_lt_one⟩
    rw [thetaFn_def, himg, csInf_singleton]
  have hint_one :
      ∫ x, thetaFn haar (projSet haar hU_meas) x ∂haar = 1 := by
    simp_rw [htheta]
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hmuNorm : muNormSq haar (projSet haar hU_meas) < 1 := by
    rw [muNormSq_projSet haar hU_meas, measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using hU_lt_one)
  refine ⟨U, hU_meas, hU_open, hU_dense, htheta, ?_⟩
  rw [hint_one]
  exact hmuNorm

end CantorianExample

end Papers.arxiv_2112_15073
