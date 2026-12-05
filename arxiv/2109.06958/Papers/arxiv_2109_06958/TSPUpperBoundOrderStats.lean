module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Statistic Spacing Distributions on `[0, 1]^k`

This module establishes the exact 1-gap and 2-gap marginal spacing laws for `k` i.i.d. uniform
points in `(0, 1)`, together with independence between the sorted `x`-coordinates and the
correspondingly permuted `y`-coordinates. These identities power the 1-strip-with-swap upper bound
`tspBeta < betaUpper` in `TSPUpperBound.lean`.

## Main definitions

- `unitIooMeasure`: uniform probability measure `volume.restrict (Set.Ioo 0 1)` on `ℝ`.
- `sortedX`: order statistics `x ∘ Tuple.sort x` of a tuple `x : Fin k → ℝ`.
- `orderGap`: `i`-th spacing of a sorted tuple (`y 0` at `i = 0`, `y i - y (i - 1)` for `i > 0`).

## Main results

- `integral_sortedX_and_y`: under product i.i.d. measures `μ_x × μ_y`, sorting `x` and applying the
  same permutation to `y` leaves `y` independent of `sortedX x` with unchanged distribution.
- `integral_sortedX_gap`: exact 1-gap marginal density `k (1 - u)^{k - 1}` on `(0, 1)`.
- `integral_sortedX_twoGaps`: exact 2-gap joint density `k (k - 1) (1 - u - v)^{k - 2}`.
- `integral_sortedX_gap_indicator_mul` and `integral_sortedX_twoGaps_indicator`: closed-form
  truncated first moment and joint CDF of uniform order-statistic spacings.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section OrderStatSpacings

/-- Uniform probability measure on `(0, 1) ⊆ ℝ`. -/
noncomputable def unitIooMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

theorem unitIooMeasure_eq : unitIooMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [unitIooMeasure]

instance isProbabilityMeasure_unitIooMeasure : IsProbabilityMeasure unitIooMeasure := by
  constructor
  rw [unitIooMeasure_eq, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Order statistics `x ∘ Tuple.sort x` of `x : Fin k → ℝ`. -/
noncomputable def sortedX {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ :=
  x ∘ Tuple.sort x

theorem sortedX_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    sortedX x i = x (Tuple.sort x i) := by
  rw [sortedX]; rfl

theorem monotone_sortedX {k : ℕ} (x : Fin k → ℝ) : Monotone (sortedX x) :=
  Tuple.monotone_sort x

/-- `i`-th spacing of `y : Fin k → ℝ`: `y 0` for `i = 0`, and `y i - y (i - 1)` for `i > 0`. -/
def orderGap {k : ℕ} (y : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : 0 < i.val then y i - y ⟨i.val - 1, by omega⟩ else y i

theorem orderGap_zero {k : ℕ} (hk : 0 < k) (y : Fin k → ℝ) :
    orderGap y ⟨0, hk⟩ = y ⟨0, hk⟩ := by
  simp [orderGap]

theorem orderGap_succ {k : ℕ} (y : Fin k → ℝ) {i : Fin k} (hi : 0 < i.val) :
    orderGap y i = y i - y ⟨i.val - 1, by omega⟩ := by
  simp [orderGap, hi]

private theorem measurable_orderGap_coord {k : ℕ} (i : Fin k) :
    Measurable (fun y : Fin k → ℝ ↦ orderGap y i) := by
  by_cases hi : 0 < i.val
  · have hEq : (fun y : Fin k → ℝ ↦ orderGap y i) =
        fun y ↦ y i - y ⟨i.val - 1, by omega⟩ := funext fun y ↦ orderGap_succ y hi
    rw [hEq]
    exact (measurable_pi_apply i).sub (measurable_pi_apply _)
  · have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi0 : i = ⟨0, hk⟩ := Fin.ext (by change i.val = 0; omega)
    have hEq : (fun y : Fin k → ℝ ↦ orderGap y i) = fun y ↦ y ⟨0, hk⟩ :=
      funext fun y ↦ by rw [hi0, orderGap_zero]
    rw [hEq]
    exact measurable_pi_apply _

private theorem piCongrLeft_apply_const {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) :
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm) x i = x (σ i) := by
  change (Equiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm) x i = x (σ i)
  simpa using Equiv.piCongrLeft_apply (fun _ : Fin k ↦ ℝ) σ.symm x i

/-- Open scaled standard simplex `{ d : Fin k → ℝ | (∀ i, 0 < d i) ∧ ∑ i, d i < t }`. -/
private def openSimplex (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  { d | (∀ i, 0 < d i) ∧ ∑ i, d i < t }

private theorem measurableSet_openSimplex (k : ℕ) (t : ℝ) : MeasurableSet (openSimplex k t) := by
  have h1 : MeasurableSet { d : Fin k → ℝ | ∀ i, 0 < d i } := by
    rw [show { d : Fin k → ℝ | ∀ i, 0 < d i } = ⋂ i : Fin k, { d | 0 < d i } by ext d; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet { d : Fin k → ℝ | ∑ i : Fin k, d i < t } :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  exact h1.inter h2

/-- Cumulative-sum matrix `L_{i,j} = 1_{j ≤ i}` on `Fin k`. -/
private def cumSumMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Cumulative-sum linear map `d ↦ (i ↦ ∑_{j ≤ i} d j)` on `Fin k → ℝ`. -/
private noncomputable def cumSumLin (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  Matrix.toLin' (cumSumMatrix k)

private theorem cumSumLin_apply {k : ℕ} (d : Fin k → ℝ) (i : Fin k) :
    cumSumLin k d i = ∑ j ∈ Finset.univ.filter (· ≤ i), d j := by
  change (cumSumMatrix k).mulVec d i = _
  simp only [Matrix.mulVec, dotProduct, cumSumMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

private theorem cumSumLin_det (k : ℕ) : LinearMap.det (cumSumLin k) = 1 := by
  rw [cumSumLin, LinearMap.det_toLin']
  have hlt : (cumSumMatrix k).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    change (if j ≤ i then (1 : ℝ) else 0) = 0
    simp [not_le.mpr hij']
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  change (if i ≤ i then (1 : ℝ) else 0) = 1
  simp

private theorem orderGap_cumSumLin {k : ℕ} (d : Fin k → ℝ) (i : Fin k) :
    orderGap (cumSumLin k d) i = d i := by
  by_cases hi : 0 < i.val
  · rw [orderGap_succ _ hi, cumSumLin_apply, cumSumLin_apply]
    let prev : Fin k := ⟨i.val - 1, by omega⟩
    have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· ≤ prev)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, prev,
        Fin.le_def, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.univ.filter (· ≤ prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, prev, Fin.le_def]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    ring
  · have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi0 : i = ⟨0, hk⟩ := Fin.ext (by change i.val = 0; omega)
    rw [hi0, orderGap_zero hk, cumSumLin_apply]
    have hsing : Finset.univ.filter (· ≤ (⟨0, hk⟩ : Fin k)) = {⟨0, hk⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    rw [hsing, Finset.sum_singleton]

private theorem cumSumLin_orderGap {k : ℕ} (y : Fin k → ℝ) (i : Fin k) :
    cumSumLin k (orderGap y) i = y i := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    rw [cumSumLin_apply]
    have hsing : Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin k)) = {⟨0, hm⟩} := by
      ext j; simp [Fin.le_def, Fin.ext_iff]
    rw [hsing, Finset.sum_singleton, orderGap_zero]
  | succ m ih =>
    rw [cumSumLin_apply]
    let cur : Fin k := ⟨m + 1, hm⟩
    let prev : Fin k := ⟨m, by omega⟩
    have hsplit : Finset.univ.filter (· ≤ cur) = insert cur (Finset.univ.filter (· ≤ prev)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, cur, prev,
        Fin.le_def, Fin.ext_iff]
      omega
    have hnot : cur ∉ Finset.univ.filter (· ≤ prev) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cur, prev, Fin.le_def]
      omega
    rw [hsplit, Finset.sum_insert hnot, ← cumSumLin_apply, ih (by omega),
      orderGap_succ y (by simp [cur])]
    have hprev : (⟨cur.val - 1, by omega⟩ : Fin k) = prev := by ext; simp [cur, prev]
    rw [hprev]; ring

private noncomputable def cumSumMeasEquiv (k : ℕ) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun := cumSumLin k
  invFun := orderGap
  left_inv d := funext fun i ↦ orderGap_cumSumLin d i
  right_inv y := funext fun i ↦ cumSumLin_orderGap y i
  measurable_toFun := (cumSumLin k).continuous_of_finiteDimensional.measurable
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_orderGap_coord i

private theorem measurePreserving_cumSumLin (k : ℕ) :
    MeasurePreserving (cumSumLin k) volume volume := by
  refine ⟨(cumSumLin k).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [cumSumLin_det]; norm_num),
    cumSumLin_det]
  simp

/-- Strictly increasing tuples in `(0, 1)^k`. -/
private def openInc (k : ℕ) : Set (Fin k → ℝ) :=
  { y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 }

private theorem measurableSet_openInc (k : ℕ) : MeasurableSet (openInc k) := by
  have h1 : MeasurableSet { y : Fin k → ℝ | StrictMono y } := by
    have hEq : { y : Fin k → ℝ | StrictMono y } =
        ⋂ i : Fin k, ⋂ j : Fin k, if i < j then { y | y i < y j } else Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, StrictMono]
      constructor
      · intro h i j
        split_ifs with hij
        · exact h hij
        · trivial
      · intro h i j hij
        specialize h i j
        simp only [hij, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · exact MeasurableSet.univ
  have h2 : MeasurableSet { y : Fin k → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 } := by
    rw [show { y : Fin k → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 } =
        ⋂ i : Fin k, (fun y : Fin k → ℝ ↦ y i) ⁻¹' Set.Ioo (0 : ℝ) 1 by ext y; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)
  exact h1.inter h2

private theorem cumSumLin_preimage_openInc (k : ℕ) :
    cumSumLin k ⁻¹' openInc k = openSimplex k 1 := by
  ext d
  simp only [Set.mem_preimage, openInc, openSimplex, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hsm, hIoo⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [← orderGap_cumSumLin d i]
      by_cases hi : 0 < i.val
      · rw [orderGap_succ _ hi]
        have hlt : (⟨i.val - 1, by omega⟩ : Fin k) < i := by simp [Fin.lt_def]; omega
        linarith [hsm hlt]
      · have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hi0 : i = ⟨0, hk⟩ := Fin.ext (by change i.val = 0; omega)
        rw [hi0, orderGap_zero]
        exact (hIoo ⟨0, hk⟩).1
    · cases k with
      | zero => simp
      | succ m =>
        have hlast := (hIoo ⟨m, Nat.lt_succ_self m⟩).2
        rw [cumSumLin_apply] at hlast
        have hall : Finset.univ.filter (· ≤ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))) =
            Finset.univ := by
          ext j; simp [Fin.le_def]; omega
        rwa [hall] at hlast
  · rintro ⟨hpos, hsum⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [cumSumLin_apply, cumSumLin_apply]
      have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) :=
        fun t ht ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp ht).2 (le_of_lt hij)⟩
      have hmem : j ∈ Finset.univ.filter (· ≤ j) \ Finset.univ.filter (· ≤ i) := by
        simp [not_le.mpr hij]
      have hdiff : ∑ t ∈ Finset.univ.filter (· ≤ j), d t -
          ∑ t ∈ Finset.univ.filter (· ≤ i), d t =
          ∑ t ∈ Finset.univ.filter (· ≤ j) \ Finset.univ.filter (· ≤ i), d t :=
        (Finset.sum_sdiff_eq_sub hsub).symm
      have hgt : 0 < ∑ t ∈ Finset.univ.filter (· ≤ j) \ Finset.univ.filter (· ≤ i), d t :=
        lt_of_lt_of_le (hpos j) (Finset.single_le_sum (fun t _ ↦ le_of_lt (hpos t)) hmem)
      linarith
    · rw [cumSumLin_apply]
      exact lt_of_lt_of_le (hpos i)
        (Finset.single_le_sum (fun t _ ↦ le_of_lt (hpos t)) (by simp))
    · rw [cumSumLin_apply]
      exact lt_of_le_of_lt
        (Finset.sum_le_univ_sum_of_nonneg fun t ↦ le_of_lt (hpos t)) hsum

/-- Exact Lebesgue volume of the open scaled `k`-simplex: `t^k / k!` for `t > 0`. -/
private theorem volume_openSimplex (k : ℕ) :
    ∀ {t : ℝ}, 0 < t → volume (openSimplex k t) = ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    intro t ht
    have hEq : openSimplex 0 t = Set.univ := by ext d; simp [openSimplex, ht]
    rw [hEq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [Measure.pi_univ]; simp
  | succ k ih =>
    intro t ht
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (0 : Fin (k + 1))
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin k → ℝ)) :=
      { p | p.1 ∈ Set.Ioo 0 t ∧ p.2 ∈ openSimplex k (t - p.1) }
    have hpre : openSimplex (k + 1) t = e ⁻¹' S := by
      ext d
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, openSimplex, Set.mem_Ioo]
      change ((∀ i, 0 < d i) ∧ ∑ i : Fin (k + 1), d i < t) ↔
        ((0 < d 0 ∧ d 0 < t) ∧ (∀ j : Fin k, 0 < d j.succ) ∧ ∑ j : Fin k, d j.succ < t - d 0)
      rw [Fin.sum_univ_succ, Fin.forall_fin_succ]
      constructor
      · rintro ⟨⟨h0, hs⟩, hsum⟩
        have hsnn : 0 ≤ ∑ j : Fin k, d j.succ := Finset.sum_nonneg fun j _ ↦ le_of_lt (hs j)
        exact ⟨⟨h0, by linarith⟩, hs, by linarith⟩
      · rintro ⟨⟨h0, _⟩, hs, hsum⟩
        exact ⟨⟨h0, hs⟩, by linarith⟩
    have hS_meas : MeasurableSet S := by
      have h1 : MeasurableSet { p : ℝ × (Fin k → ℝ) | p.1 ∈ Set.Ioo 0 t } :=
        measurableSet_Ioo.preimage measurable_fst
      have h2 : MeasurableSet { p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 < p.2 j } := by
        rw [show { p : ℝ × (Fin k → ℝ) | ∀ j : Fin k, 0 < p.2 j } =
            ⋂ j : Fin k, { p | 0 < p.2 j } by ext p; simp]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have h3 : MeasurableSet { p : ℝ × (Fin k → ℝ) | ∑ j : Fin k, p.2 j < t - p.1 } :=
        measurableSet_lt
          (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      exact h1.inter (h2.inter h3)
    rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
    have hsec : ∀ u : ℝ, volume (Prod.mk u ⁻¹' S) =
        if u ∈ Set.Ioo 0 t then ENNReal.ofReal ((t - u) ^ k / (k.factorial : ℝ)) else 0 := by
      intro u
      by_cases hu : u ∈ Set.Ioo 0 t
      · simp only [hu, ↓reduceIte]
        have hEq : Prod.mk u ⁻¹' S = openSimplex k (t - u) := by
          ext d'
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hu, true_and]
        rw [hEq]
        exact ih (sub_pos.mpr hu.2)
      · simp only [hu, ↓reduceIte]
        have hEq : Prod.mk u ⁻¹' S = ∅ := by
          ext d'
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, hu, false_and, Set.mem_empty_iff_false]
        rw [hEq, measure_empty]
    simp_rw [hsec]
    have hEq_ind : (fun u : ℝ ↦ if u ∈ Set.Ioo 0 t then
          ENNReal.ofReal ((t - u) ^ k / (k.factorial : ℝ)) else 0) =
        (Set.Ioo (0 : ℝ) t).indicator
          (fun u ↦ ENNReal.ofReal ((t - u) ^ k / (k.factorial : ℝ))) := by
      ext u; simp [Set.indicator]
    rw [hEq_ind, lintegral_indicator measurableSet_Ioo]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt ht)]
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ -((t - x) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℝ))
            ((t - u) ^ k / (k.factorial : ℝ)) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) u := by
          simpa using (hasDerivAt_const u t).fun_sub (hasDerivAt_id u)
        have h2 : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (t - u) ^ k * (-1)) u := by
          have hp := h1.fun_pow (k + 1)
          rw [Nat.add_sub_cancel] at hp
          exact hp
        convert h2.fun_neg.div_const (((k + 1).factorial : ℕ) : ℝ) using 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
      simp only [sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, sub_zero,
        zero_sub, neg_div, neg_neg]
    · exact ((by fun_prop : Continuous fun u : ℝ ↦ (t - u) ^ k / (k.factorial : ℝ)).integrableOn_Icc
        ).mono_set Set.Ioo_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦
        div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hu.2)) k) (by positivity))

private theorem measurableSet_tupleSort_eq (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    MeasurableSet { x : Fin k → ℝ | Tuple.sort x = σ } := by
  have hpre : { x : Fin k → ℝ | Tuple.sort x = σ } =
      { x : Fin k → ℝ | Monotone (x ∘ σ) ∧ IsStable x σ } := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [eq_comm, Tuple.eq_sort_iff]
  rw [hpre]
  have h1 : MeasurableSet { x : Fin k → ℝ | Monotone (x ∘ σ) } := by
    have hEq : { x : Fin k → ℝ | Monotone (x ∘ σ) } =
        ⋂ i : Fin k, ⋂ j : Fin k, if i ≤ j then { x | x (σ i) ≤ x (σ j) } else Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Monotone, Function.comp_apply]
      constructor
      · intro h i j
        split_ifs with hij
        · exact h hij
        · trivial
      · intro h i j hij
        specialize h i j
        simp only [hij, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
    · exact MeasurableSet.univ
  have h2 : MeasurableSet { x : Fin k → ℝ | IsStable x σ } := by
    have hEq : { x : Fin k → ℝ | IsStable x σ } =
        ⋂ i : Fin k, ⋂ j : Fin k,
          if (i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j) then Set.univ else { x | x i ≠ x j } := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Tuple.isStable_iff]
      constructor
      · intro h i j
        split_ifs with hij
        · trivial
        · intro heq; exact hij (h heq)
      · intro h i j heq
        specialize h i j
        by_contra hnot
        simp only [hnot, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h heq
    rw [hEq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  exact h1.inter h2

/-- Measurability of `sortedX : (Fin k → ℝ) → (Fin k → ℝ)`. -/
theorem measurable_sortedX (k : ℕ) : Measurable (sortedX (k := k)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hEq : (fun x : Fin k → ℝ ↦ sortedX x i) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin k), if Tuple.sort x = σ then x (σ i) else 0 := by
    ext x
    rw [Finset.sum_ite_eq Finset.univ (Tuple.sort x) (fun σ ↦ x (σ i))]
    simp [sortedX_apply]
  rw [hEq]
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  exact Measurable.ite (measurableSet_tupleSort_eq k σ) (measurable_pi_apply (σ i)) measurable_const

/-- Measurability of `(x, y) ↦ y ∘ Tuple.sort x`. -/
theorem measurable_permuteBySort (k : ℕ) :
    Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ fun i : Fin k ↦ p.2 (Tuple.sort p.1 i)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hEq : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.2 (Tuple.sort p.1 i)) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin k), if Tuple.sort p.1 = σ then p.2 (σ i) else 0 := by
    ext p
    rw [Finset.sum_ite_eq Finset.univ (Tuple.sort p.1) (fun σ ↦ p.2 (σ i))]
    simp
  rw [hEq]
  refine Finset.measurable_sum _ fun σ _ ↦ ?_
  exact Measurable.ite ((measurableSet_tupleSort_eq k σ).preimage measurable_fst)
    ((measurable_pi_apply (σ i)).comp measurable_snd) measurable_const

/-- Under product i.i.d. measures `μ_x × μ_y`, sorting `x` and applying the same permutation to `y`
leaves `y` independent of `sortedX x` with identical marginal `μ_y`. -/
theorem integral_sortedX_and_y {k : ℕ} {ν_y : Measure ℝ} [IsProbabilityMeasure ν_y]
    {F : (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hF : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      F (sortedX p.1) (fun i ↦ p.2 (Tuple.sort p.1 i)))
      ((Measure.pi fun _ : Fin k ↦ unitIooMeasure).prod (Measure.pi fun _ : Fin k ↦ ν_y))) :
    ∫ p : (Fin k → ℝ) × (Fin k → ℝ),
        F (sortedX p.1) (fun i ↦ p.2 (Tuple.sort p.1 i))
        ∂((Measure.pi fun _ : Fin k ↦ unitIooMeasure).prod (Measure.pi fun _ : Fin k ↦ ν_y)) =
      ∫ x : Fin k → ℝ,
        (∫ y : Fin k → ℝ, F (sortedX x) y ∂Measure.pi fun _ : Fin k ↦ ν_y)
        ∂Measure.pi fun _ : Fin k ↦ unitIooMeasure := by
  rw [integral_prod _ hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  let σ : Equiv.Perm (Fin k) := Tuple.sort x
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin k ↦ ν_y)
      (Measure.pi fun _ : Fin k ↦ ν_y) :=
    measurePreserving_piCongrLeft (fun _ : Fin k ↦ ν_y) σ.symm
  have hfun : (fun y : Fin k → ℝ ↦ F (sortedX x) (fun i ↦ y (σ i))) =
      fun y ↦ F (sortedX x) (e y) := funext fun y ↦ by
    congr 1; funext i; exact (piCongrLeft_apply_const σ y i).symm
  dsimp only
  rw [hfun]
  exact hmp.integral_comp' (g := fun y ↦ F (sortedX x) y)

/-- Product of `unitIooMeasure` on `Fin k → ℝ` equals `volume` restricted to `(0, 1)^k`. -/
private theorem unitIooPi_eq_volume_restrict (k : ℕ) :
    Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      volume.restrict (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) 1) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
    MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [unitIooMeasure_eq, Measure.restrict_apply (hs i)]

/-- Almost every tuple `x : Fin k → ℝ` under `unitIooMeasure^k` is injective and lies in `(0, 1)^k`.
-/
private theorem ae_injective_and_Ioo_pi (k : ℕ) :
    ∀ᵐ x : Fin k → ℝ ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure),
      Function.Injective x ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  let μ := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  have hmem : ∀ᵐ x : Fin k → ℝ ∂μ, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ unitIooMeasure) i
    have h1 : ∀ᵐ t : ℝ ∂unitIooMeasure, t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      change unitIooMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
      rw [unitIooMeasure_eq, Measure.restrict_apply measurableSet_Ioo.compl]
      simp
    exact hmp.quasiMeasurePreserving.ae h1
  have hinj : ∀ᵐ x : Fin k → ℝ ∂μ, Function.Injective x := by
    have hpair : ∀ i j : Fin k, i ≠ j → ∀ᵐ x : Fin k → ℝ ∂μ, x i ≠ x j := by
      intro i j hij
      rw [ae_iff]
      have hcomp : { x : Fin k → ℝ | ¬ x i ≠ x j } = { x | x i = x j } := by ext x; simp
      rw [hcomp]
      let proj2 : (Fin k → ℝ) → ℝ × ℝ := fun x ↦ (x i, x j)
      have hmp2 : MeasurePreserving proj2 μ (unitIooMeasure.prod unitIooMeasure) := by
        have hm2 : Measurable proj2 := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        refine ⟨hm2, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
        rw [Measure.map_apply hm2 (hs.prod ht)]
        have hpre : proj2 ⁻¹' (s ×ˢ t) = Set.univ.pi fun a : Fin k ↦
            if a = i then s else if a = j then t else Set.univ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, proj2]
          constructor
          · rintro ⟨hsi, htj⟩ a
            by_cases hai : a = i
            · subst hai; simp [hsi]
            · by_cases haj : a = j
              · subst haj; simp [hai, htj]
              · simp [hai, haj]
          · intro hall
            refine ⟨by simpa using hall i, ?_⟩
            have hj := hall j
            simp only [hij.symm, ↓reduceIte] at hj
            exact hj
        rw [hpre, Measure.pi_pi]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_mem]
        have hrest : ∏ a ∈ ((Finset.univ : Finset (Fin k)).erase i).erase j,
            unitIooMeasure (if a = i then s else if a = j then t else Set.univ) = 1 := by
          refine Finset.prod_eq_one fun a ha ↦ ?_
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [hai, haj]
        rw [hrest, mul_one]
        simp [hij.symm]
      have hdiag_meas : MeasurableSet (Set.diagonal ℝ) := isClosed_diagonal.measurableSet
      have hpre_diag : { x : Fin k → ℝ | x i = x j } = proj2 ⁻¹' Set.diagonal ℝ := by
        ext x; simp [proj2, Set.diagonal]
      rw [hpre_diag, hmp2.measure_preimage hdiag_meas.nullMeasurableSet,
        Measure.prod_apply hdiag_meas]
      have hsec : ∀ a : ℝ, unitIooMeasure (Prod.mk a ⁻¹' Set.diagonal ℝ) = 0 := fun a ↦ by
        have hEq : Prod.mk a ⁻¹' Set.diagonal ℝ = {a} := by ext b; simp [eq_comm]
        rw [hEq, unitIooMeasure_eq, Measure.restrict_apply (measurableSet_singleton a)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp [hsec]
    have hall : ∀ᵐ x : Fin k → ℝ ∂μ, ∀ i j : Fin k, i ≠ j → x i ≠ x j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hij)
        · exact (hpair i j hij).mono fun x hx _ ↦ hx
    exact hall.mono fun x hx i j hij ↦ by
      by_contra hne
      exact hx i j hne hij
  exact hinj.and hmem

/-- Transfer integrability and Bochner integral from the open unit simplex `openSimplex k 1` to
`f (sortedX x)` on `unitIooMeasure^k`. -/
private theorem integrable_and_integral_sortedX_eq_simplex {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : Measurable f)
    (hsimp : IntegrableOn (fun d : Fin k → ℝ ↦ f (cumSumLin k d)) (openSimplex k 1) volume) :
    Integrable (fun x : Fin k → ℝ ↦ f (sortedX x))
      (Measure.pi fun _ : Fin k ↦ unitIooMeasure) ∧
    ∫ x : Fin k → ℝ, f (sortedX x) ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      (k.factorial : ℝ) * ∫ d in openSimplex k 1, f (cumSumLin k d) ∂volume := by
  let μ := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  let piece : Equiv.Perm (Fin k) → Set (Fin k → ℝ) := fun σ ↦
    { x | StrictMono (x ∘ σ) ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 }
  have hpre_piece : ∀ σ : Equiv.Perm (Fin k),
      piece σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm) ⁻¹' openInc k := by
    intro σ; ext x
    simp only [Set.mem_preimage, piece, openInc, Set.mem_ofPred_eq]
    have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm) x = x ∘ σ :=
      funext fun i ↦ piCongrLeft_apply_const σ x i
    rw [he]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 (σ i)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa using h2 (σ.symm i)⟩⟩
  have hpiece_meas : ∀ σ, MeasurableSet (piece σ) := fun σ ↦ by
    rw [hpre_piece σ]
    exact (measurableSet_openInc k).preimage
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm).measurable
  have hpiece_disj : ∀ σ₁ σ₂ : Equiv.Perm (Fin k), σ₁ ≠ σ₂ → Disjoint (piece σ₁) (piece σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    have heq1 : x ∘ σ₁ = x ∘ Tuple.sort x :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hx1.1.monotone
    have heq2 : x ∘ σ₂ = x ∘ Tuple.sort x :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hx2.1.monotone
    have hxinj : Function.Injective x := by
      intro a b hab
      have h1 : (x ∘ σ₁) (σ₁.symm a) = (x ∘ σ₁) (σ₁.symm b) := by simpa using hab
      exact σ₁.symm.injective (hx1.1.injective h1)
    exact Equiv.ext fun i ↦ hxinj (congrFun (heq1.trans heq2.symm) i)
  have hunion_ae : (⋃ σ : Equiv.Perm (Fin k), piece σ) =ᵐ[μ] Set.univ := by
    refine Filter.eventuallyEqSet_univ.mpr ?_
    filter_upwards [ae_injective_and_Ioo_pi k] with x ⟨hinj, hIoo⟩
    refine Set.mem_iUnion.mpr ⟨Tuple.sort x, fun i j hij ↦ ?_, hIoo⟩
    exact lt_of_le_of_ne (Tuple.monotone_sort x (le_of_lt hij))
      fun heq ↦ ne_of_lt hij ((Tuple.sort x).injective (hinj heq))
  have hμ_restrict : μ.restrict (openInc k) = volume.restrict (openInc k) := by
    have hsub : openInc k ⊆ Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) 1 :=
      fun y hy i _ ↦ hy.2 i
    dsimp only [μ]
    rw [unitIooPi_eq_volume_restrict k, Measure.restrict_restrict (measurableSet_openInc k),
      Set.inter_eq_left.mpr hsub]
  have hmp_T := measurePreserving_cumSumLin k
  have hemb_T : MeasurableEmbedding (cumSumLin k) := (cumSumMeasEquiv k).measurableEmbedding
  have hint_x : Integrable (fun x : Fin k → ℝ ↦ f (sortedX x)) μ := by
    refine ⟨(hf.comp (measurable_sortedX k)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle_sum : ∫⁻ x, ‖f (sortedX x)‖ₑ ∂μ ≤
        ∑ σ : Equiv.Perm (Fin k), ∫⁻ x in piece σ, ‖f (sortedX x)‖ₑ ∂μ := by
      calc ∫⁻ x, ‖f (sortedX x)‖ₑ ∂μ
          = ∫⁻ x in ⋃ σ : Equiv.Perm (Fin k), piece σ, ‖f (sortedX x)‖ₑ ∂μ := by
            rw [setLIntegral_congr hunion_ae, setLIntegral_univ]
        _ ≤ ∑' σ : Equiv.Perm (Fin k), ∫⁻ x in piece σ, ‖f (sortedX x)‖ₑ ∂μ :=
            lintegral_iUnion_le _ _
        _ = ∑ σ : Equiv.Perm (Fin k), ∫⁻ x in piece σ, ‖f (sortedX x)‖ₑ ∂μ :=
            tsum_eq_sum fun _ h ↦ False.elim (h (Finset.mem_univ _))
    refine lt_of_le_of_lt hle_sum (ENNReal.sum_lt_top.mpr fun σ _ ↦ ?_)
    have hcongr : ∫⁻ x in piece σ, ‖f (sortedX x)‖ₑ ∂μ =
        ∫⁻ x in piece σ, ‖f (x ∘ σ)‖ₑ ∂μ := by
      refine setLIntegral_congr_fun (hpiece_meas σ) fun x hx ↦ ?_
      change ‖f (x ∘ Tuple.sort x)‖ₑ = ‖f (x ∘ σ)‖ₑ
      rw [Tuple.comp_sort_eq_comp_iff_monotone.mpr hx.1.monotone]
    rw [hcongr, hpre_piece σ]
    let eσ := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm
    have hmp_σ : MeasurePreserving eσ μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin k ↦ unitIooMeasure) σ.symm
    have he_app : ∀ x, eσ x = x ∘ σ := fun x ↦ funext fun i ↦ piCongrLeft_apply_const σ x i
    have hstep1 : ∫⁻ x in eσ ⁻¹' openInc k, ‖f (x ∘ σ)‖ₑ ∂μ =
        ∫⁻ y in openInc k, ‖f y‖ₑ ∂μ := by
      simp_rw [← he_app]
      exact hmp_σ.setLIntegral_comp_preimage_emb eσ.measurableEmbedding (fun y ↦ ‖f y‖ₑ) (openInc k)
    rw [hstep1, hμ_restrict]
    have hstep2 : ∫⁻ d in cumSumLin k ⁻¹' openInc k, ‖f (cumSumLin k d)‖ₑ ∂volume =
        ∫⁻ y in openInc k, ‖f y‖ₑ ∂volume :=
      hmp_T.setLIntegral_comp_preimage_emb hemb_T (fun y ↦ ‖f y‖ₑ) (openInc k)
    rw [← hstep2, cumSumLin_preimage_openInc k]
    exact hsimp.2
  refine ⟨hint_x, ?_⟩
  have hsplit : ∫ x, f (sortedX x) ∂μ =
      ∑ σ : Equiv.Perm (Fin k), ∫ x in piece σ, f (sortedX x) ∂μ := by
    have hbi : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), piece σ) =
        ⋃ σ : Equiv.Perm (Fin k), piece σ := by ext x; simp
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae, ← hbi,
      integral_biUnion_finset Finset.univ (fun σ _ ↦ hpiece_meas σ)
        (fun σ₁ _ σ₂ _ hne ↦ hpiece_disj σ₁ σ₂ hne) (fun _ _ ↦ hint_x.integrableOn)]
  have hpiece_eq : ∀ σ : Equiv.Perm (Fin k),
      ∫ x in piece σ, f (sortedX x) ∂μ = ∫ d in openSimplex k 1, f (cumSumLin k d) ∂volume := by
    intro σ
    have hcongr : ∫ x in piece σ, f (sortedX x) ∂μ = ∫ x in piece σ, f (x ∘ σ) ∂μ := by
      refine setIntegral_congr_fun (hpiece_meas σ) fun x hx ↦ ?_
      change f (x ∘ Tuple.sort x) = f (x ∘ σ)
      rw [Tuple.comp_sort_eq_comp_iff_monotone.mpr hx.1.monotone]
    rw [hcongr, hpre_piece σ]
    let eσ := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm
    have hmp_σ : MeasurePreserving eσ μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin k ↦ unitIooMeasure) σ.symm
    have he_app : ∀ x, eσ x = x ∘ σ := fun x ↦ funext fun i ↦ piCongrLeft_apply_const σ x i
    have hstep1 : ∫ x in eσ ⁻¹' openInc k, f (x ∘ σ) ∂μ = ∫ y in openInc k, f y ∂μ := by
      simp_rw [← he_app]
      exact hmp_σ.setIntegral_preimage_emb eσ.measurableEmbedding f (openInc k)
    rw [hstep1, hμ_restrict, ← cumSumLin_preimage_openInc k]
    exact (hmp_T.setIntegral_preimage_emb hemb_T f (openInc k)).symm
  rw [hsplit]
  simp_rw [hpiece_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Exact 1-gap marginal density of `orderGap (sortedX x) i` under `unitIooMeasure^k`:
`k * (1 - u)^(k - 1)` on `(0, 1)`. -/
theorem integral_sortedX_gap {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_int : IntegrableOn (fun u : ℝ ↦ g u * ((k : ℝ) * (1 - u) ^ (k - 1)))
      (Set.Ioo (0 : ℝ) 1) volume) :
    Integrable (fun x : Fin k → ℝ ↦ g (orderGap (sortedX x) i))
      (Measure.pi fun _ : Fin k ↦ unitIooMeasure) ∧
    ∫ x : Fin k → ℝ, g (orderGap (sortedX x) i) ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      ∫ u in Set.Ioo (0 : ℝ) 1, g u * ((k : ℝ) * (1 - u) ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmeas_f : Measurable (fun y : Fin (m + 1) → ℝ ↦ g (orderGap y i)) :=
    hg_meas.comp (measurable_orderGap_coord i)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp_e : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  let S : Set (ℝ × (Fin m → ℝ)) :=
    { p | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ openSimplex m (1 - p.1) }
  have hpre_S : openSimplex (m + 1) 1 = e ⁻¹' S := by
    ext d
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, openSimplex, Set.mem_Ioo]
    change ((∀ j, 0 < d j) ∧ ∑ j : Fin (m + 1), d j < 1) ↔
      ((0 < d i ∧ d i < 1) ∧ (∀ j : Fin m, 0 < d (i.succAbove j)) ∧
        ∑ j : Fin m, d (i.succAbove j) < 1 - d i)
    rw [Fin.sum_univ_succAbove _ i, Fin.forall_iff_succAbove i]
    constructor
    · rintro ⟨⟨hi0, hs⟩, hsum⟩
      have hsnn : 0 ≤ ∑ j : Fin m, d (i.succAbove j) :=
        Finset.sum_nonneg fun j _ ↦ le_of_lt (hs j)
      exact ⟨⟨hi0, by linarith⟩, hs, by linarith⟩
    · rintro ⟨⟨hi0, _⟩, hs, hsum⟩
      exact ⟨⟨hi0, hs⟩, by linarith⟩
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet { p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) 1 } :=
      measurableSet_Ioo.preimage measurable_fst
    have h2 : MeasurableSet { p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j } := by
      rw [show { p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j } =
          ⋂ j : Fin m, { p | 0 < p.2 j } by ext p; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
    have h3 : MeasurableSet { p : ℝ × (Fin m → ℝ) | ∑ j : Fin m, p.2 j < 1 - p.1 } :=
      measurableSet_lt
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd)
        (measurable_const.sub measurable_fst)
    exact h1.inter (h2.inter h3)
  have hS_int : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ g p.1) S (volume.prod volume) := by
    refine ⟨(hg_meas.comp measurable_fst).aestronglyMeasurable, ?_⟩
    have hmeas_ind : Measurable (S.indicator fun p : ℝ × (Fin m → ℝ) ↦ ‖g p.1‖ₑ) :=
      (hg_meas.eNorm.comp measurable_fst).indicator hS_meas
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator hS_meas,
      lintegral_prod _ hmeas_ind.aemeasurable]
    have hsec : ∀ u : ℝ, ∫⁻ d' : Fin m → ℝ,
          S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ ‖g p.1‖ₑ) (u, d') ∂volume =
        if u ∈ Set.Ioo (0 : ℝ) 1 then
          ‖g u‖ₑ * ENNReal.ofReal ((1 - u) ^ m / (m.factorial : ℝ)) else 0 := by
      intro u
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hu, ↓reduceIte]
        have hEq : (fun d' : Fin m → ℝ ↦
              S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ ‖g p.1‖ₑ) (u, d')) =
            (openSimplex m (1 - u)).indicator (fun _ ↦ ‖g u‖ₑ) := by
          ext d'
          by_cases hd' : d' ∈ openSimplex m (1 - u)
          · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, hd', and_self, ↓reduceIte]
          · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, hd', and_false, ↓reduceIte]
        rw [hEq, lintegral_indicator (measurableSet_openSimplex m (1 - u)), setLIntegral_const,
          volume_openSimplex m (sub_pos.mpr hu.2)]
      · simp only [hu, ↓reduceIte]
        have hEq : (fun d' : Fin m → ℝ ↦
              S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ ‖g p.1‖ₑ) (u, d')) = fun _ ↦ 0 := by
          ext d'; simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, false_and, ↓reduceIte]
        rw [hEq, lintegral_zero]
    simp_rw [hsec]
    have hEq_ite : (fun u : ℝ ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then
          ‖g u‖ₑ * ENNReal.ofReal ((1 - u) ^ m / (m.factorial : ℝ)) else 0) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun u ↦ ‖g u‖ₑ * ENNReal.ofReal ((1 - u) ^ m / (m.factorial : ℝ))) := by
      ext u; simp [Set.indicator]
    rw [hEq_ite, lintegral_indicator measurableSet_Ioo]
    have hbd : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
          ‖g u‖ₑ * ENNReal.ofReal ((1 - u) ^ m / (m.factorial : ℝ)) =
        ENNReal.ofReal (1 / ((m + 1).factorial : ℝ)) *
          ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖g u * (((m + 1 : ℕ) : ℝ) * (1 - u) ^ m)‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr (le_of_lt hu.2)
      rw [eNorm_mul,
        Real.eNorm_eq_ofReal (show 0 ≤ ((m + 1 : ℕ) : ℝ) * (1 - u) ^ m by positivity),
        ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    rw [hbd]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int.2
  have hsimp_int : IntegrableOn (fun d : Fin (m + 1) → ℝ ↦ g (orderGap (cumSumLin (m + 1) d) i))
      (openSimplex (m + 1) 1) volume := by
    simp_rw [orderGap_cumSumLin]
    have hfun : (fun d : Fin (m + 1) → ℝ ↦ g (d i)) = (fun p : ℝ × (Fin m → ℝ) ↦ g p.1) ∘ e := rfl
    rw [hpre_S, hfun]
    exact (hmp_e.integrableOn_comp_preimage e.measurableEmbedding).mpr hS_int
  obtain ⟨hint_x, hval_x⟩ := integrable_and_integral_sortedX_eq_simplex hmeas_f hsimp_int
  refine ⟨hint_x, ?_⟩
  rw [hval_x]
  simp_rw [orderGap_cumSumLin]
  have hstep1 : ∫ d in openSimplex (m + 1) 1, g (d i) ∂volume =
      ∫ p in S, g p.1 ∂(volume.prod volume) := by
    rw [hpre_S]
    change ∫ d in e ⁻¹' S, (fun p : ℝ × (Fin m → ℝ) ↦ g p.1) (e d) ∂volume = _
    exact hmp_e.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ g p.1) S
  rw [hstep1, ← integral_indicator hS_meas,
    integral_prod _ ((integrable_indicator_iff hS_meas).mpr hS_int)]
  have hsec_int : ∀ u : ℝ, ∫ d' : Fin m → ℝ,
        S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ g p.1) (u, d') ∂volume =
      if u ∈ Set.Ioo (0 : ℝ) 1 then g u * ((1 - u) ^ m / (m.factorial : ℝ)) else 0 := by
    intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hu, ↓reduceIte]
      have hEq : (fun d' : Fin m → ℝ ↦ S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ g p.1) (u, d')) =
          (openSimplex m (1 - u)).indicator (fun _ ↦ g u) := by
        ext d'
        by_cases hd' : d' ∈ openSimplex m (1 - u)
        · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, hd', and_self, ↓reduceIte]
        · simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, hd', and_false, ↓reduceIte]
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr (le_of_lt hu.2)
      rw [hEq, integral_indicator (measurableSet_openSimplex m (1 - u)), setIntegral_const,
        smul_eq_mul, Measure.real, volume_openSimplex m (sub_pos.mpr hu.2),
        ENNReal.toReal_ofReal (by positivity), mul_comm]
    · simp only [hu, ↓reduceIte]
      have hEq : (fun d' : Fin m → ℝ ↦ S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ g p.1) (u, d')) =
          fun _ ↦ 0 := by
        ext d'; simp only [Set.indicator, S, Set.mem_ofPred_eq, hu, false_and, ↓reduceIte]
      rw [hEq, integral_zero]
  simp_rw [hsec_int]
  have hEq_ind : (fun u : ℝ ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then
        g u * ((1 - u) ^ m / (m.factorial : ℝ)) else 0) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ g u * ((1 - u) ^ m / (m.factorial : ℝ))) := by
    ext u; simp [Set.indicator]
  rw [hEq_ind, integral_indicator measurableSet_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  change ((m + 1).factorial : ℝ) * (g u * ((1 - u) ^ m / (m.factorial : ℝ))) =
    g u * (((m + 1 : ℕ) : ℝ) * (1 - u) ^ m)
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hmf]

/-- Exact 2-gap joint density of `(orderGap (sortedX x) i, orderGap (sortedX x) j)` for `i ≠ j`
under `unitIooMeasure^k`: `k * (k - 1) * (1 - u - v)^(k - 2)` on `{0 < u, 0 < v, u + v < 1}`. -/
theorem integral_sortedX_twoGaps {k : ℕ} (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_int : IntegrableOn (fun p : ℝ × ℝ ↦
        g p.1 p.2 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - p.1 - p.2) ^ (k - 2)))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 } (volume.prod volume)) :
    Integrable (fun x : Fin k → ℝ ↦ g (orderGap (sortedX x) i) (orderGap (sortedX x) j))
      (Measure.pi fun _ : Fin k ↦ unitIooMeasure) ∧
    ∫ x : Fin k → ℝ, g (orderGap (sortedX x) i) (orderGap (sortedX x) j)
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ v in Set.Ioo (0 : ℝ) (1 - u),
        g u v * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hmeas_f : Measurable (fun y : Fin (m + 2) → ℝ ↦ g (orderGap y i) (orderGap y j)) :=
    hg_meas.comp ((measurable_orderGap_coord i).prodMk (measurable_orderGap_coord j))
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) i
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j'
  let e : (Fin (m + 2) → ℝ) ≃ᵐ ℝ × (ℝ × (Fin m → ℝ)) :=
    e1.trans ((MeasurableEquiv.refl ℝ).prodCongr e2)
  have hmp_e : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id volume).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j')).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) i)
  have he_app : ∀ d : Fin (m + 2) → ℝ,
      e d = (d i, (d j, fun t : Fin m ↦ d (i.succAbove (j'.succAbove t)))) := fun d ↦ by
    change (d i, (i.removeNth d j', j'.removeNth (i.removeNth d))) = _
    simp only [Fin.removeNth_apply, hj']
    rfl
  let T2 : Set (ℝ × ℝ) := { p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 }
  have hT2_meas : MeasurableSet T2 :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  let S : Set (ℝ × (ℝ × (Fin m → ℝ))) :=
    { q | (q.1, q.2.1) ∈ T2 ∧ q.2.2 ∈ openSimplex m (1 - q.1 - q.2.1) }
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet { q : ℝ × (ℝ × (Fin m → ℝ)) | (q.1, q.2.1) ∈ T2 } :=
      hT2_meas.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : MeasurableSet { q : ℝ × (ℝ × (Fin m → ℝ)) | ∀ t : Fin m, 0 < q.2.2 t } := by
      rw [show { q : ℝ × (ℝ × (Fin m → ℝ)) | ∀ t : Fin m, 0 < q.2.2 t } =
          ⋂ t : Fin m, { q | 0 < q.2.2 t } by ext q; simp]
      exact MeasurableSet.iInter fun t ↦
        measurableSet_lt measurable_const
          ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
    have h3 : MeasurableSet { q : ℝ × (ℝ × (Fin m → ℝ)) |
        ∑ t : Fin m, q.2.2 t < 1 - q.1 - q.2.1 } :=
      measurableSet_lt
        (Finset.measurable_sum _ fun t _ ↦
          (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
        ((measurable_const.sub measurable_fst).sub (measurable_fst.comp measurable_snd))
    exact h1.inter (h2.inter h3)
  have hpre_S : openSimplex (m + 2) 1 = e ⁻¹' S := by
    ext d
    simp only [Set.mem_preimage, S, T2, openSimplex, Set.mem_ofPred_eq, he_app]
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j', hj',
      Fin.forall_iff_succAbove i, Fin.forall_iff_succAbove j', hj']
    constructor
    · rintro ⟨⟨hi0, hj0, hrest⟩, hsum⟩
      have hnn : 0 ≤ ∑ t : Fin m, d (i.succAbove (j'.succAbove t)) :=
        Finset.sum_nonneg fun t _ ↦ le_of_lt (hrest t)
      exact ⟨⟨hi0, hj0, by linarith⟩, hrest, by linarith⟩
    · rintro ⟨⟨hi0, hj0, _⟩, hrest, hsum⟩
      exact ⟨⟨hi0, hj0, hrest⟩, by linarith⟩
  have hS_int : IntegrableOn (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) S
      (volume.prod (volume.prod volume)) := by
    have hmeas_q : Measurable (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) :=
      hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    refine ⟨hmeas_q.aestronglyMeasurable, ?_⟩
    have hmeas_ind : Measurable (S.indicator fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ ‖g q.1 q.2.1‖ₑ) :=
      hmeas_q.eNorm.indicator hS_meas
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator hS_meas,
      lintegral_prod _ hmeas_ind.aemeasurable]
    have hinner_u : ∀ u : ℝ, ∫⁻ p2 : ℝ × (Fin m → ℝ),
          S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ ‖g q.1 q.2.1‖ₑ) (u, p2)
            ∂(volume.prod volume) =
        if u ∈ Set.Ioo (0 : ℝ) 1 then
          ∫⁻ v in Set.Ioo (0 : ℝ) (1 - u),
            ‖g u v‖ₑ * ENNReal.ofReal ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0 := by
      intro u
      have hm_u : Measurable (fun p2 : ℝ × (Fin m → ℝ) ↦
            S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ ‖g q.1 q.2.1‖ₑ) (u, p2)) :=
        hmeas_ind.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm_u.aemeasurable]
      have hsec_v : ∀ v : ℝ, ∫⁻ d' : Fin m → ℝ,
            S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ ‖g q.1 q.2.1‖ₑ) (u, (v, d')) ∂volume =
          if (u, v) ∈ T2 then
            ‖g u v‖ₑ * ENNReal.ofReal ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0 := by
        intro v
        by_cases huv : (u, v) ∈ T2
        · simp only [huv, ↓reduceIte]
          have hEq : (fun d' : Fin m → ℝ ↦
                S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ ‖g q.1 q.2.1‖ₑ) (u, (v, d'))) =
              (openSimplex m (1 - u - v)).indicator (fun _ ↦ ‖g u v‖ₑ) := by
            ext d'; by_cases hd' : d' ∈ openSimplex m (1 - u - v) <;> simp [S, huv, hd']
          rw [hEq, lintegral_indicator (measurableSet_openSimplex m _), setLIntegral_const,
            volume_openSimplex m (by linarith [huv.2.2])]
        · simp only [huv, ↓reduceIte]
          have hEq : (fun d' : Fin m → ℝ ↦
                S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ ‖g q.1 q.2.1‖ₑ) (u, (v, d'))) =
              fun _ ↦ 0 := by ext d'; simp [S, huv]
          rw [hEq, lintegral_zero]
      simp_rw [hsec_v]
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hu, ↓reduceIte]
        have hEq_v : (fun v : ℝ ↦ if (u, v) ∈ T2 then
              ‖g u v‖ₑ * ENNReal.ofReal ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0) =
            (Set.Ioo (0 : ℝ) (1 - u)).indicator (fun v ↦
              ‖g u v‖ₑ * ENNReal.ofReal ((1 - u - v) ^ m / (m.factorial : ℝ))) := by
          ext v
          have hiff : (u, v) ∈ T2 ↔ v ∈ Set.Ioo (0 : ℝ) (1 - u) := by
            simp only [T2, Set.mem_ofPred_eq, Set.mem_Ioo]
            exact ⟨fun ⟨_, hv, huv⟩ ↦ ⟨hv, by linarith⟩,
              fun ⟨hv, hvu⟩ ↦ ⟨hu.1, hv, by linarith⟩⟩
          by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
          · simp [hv, hiff.mpr hv]
          · have hnot : (u, v) ∉ T2 := fun h ↦ hv (hiff.mp h)
            simp [hv, hnot]
        rw [hEq_v, lintegral_indicator measurableSet_Ioo]
      · simp only [hu, ↓reduceIte]
        have hEq_v : (fun v : ℝ ↦ if (u, v) ∈ T2 then
              ‖g u v‖ₑ * ENNReal.ofReal ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0) =
            fun _ ↦ 0 := by
          ext v
          have hnot : (u, v) ∉ T2 := fun ⟨hu0, hv0, huv⟩ ↦ hu ⟨hu0, by linarith⟩
          simp [hnot]
        rw [hEq_v, lintegral_zero]
    simp_rw [hinner_u]
    have hle_T2 : ∫⁻ u : ℝ, (if u ∈ Set.Ioo (0 : ℝ) 1 then
          ∫⁻ v in Set.Ioo (0 : ℝ) (1 - u),
            ‖g u v‖ₑ * ENNReal.ofReal ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0) ∂volume =
        ENNReal.ofReal (1 / ((m + 2).factorial : ℝ)) *
          ∫⁻ p in T2,
            ‖g p.1 p.2 * (((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
              (1 - p.1 - p.2) ^ ((m + 2) - 2))‖ₑ ∂(volume.prod volume) := by
      have hmeas_T2 : Measurable (T2.indicator fun p : ℝ × ℝ ↦
            ‖g p.1 p.2 * (((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
              (1 - p.1 - p.2) ^ ((m + 2) - 2))‖ₑ) :=
        ((hg_meas.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          (((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
            (1 - p.1 - p.2) ^ ((m + 2) - 2))).measurable).eNorm).indicator hT2_meas
      rw [← lintegral_indicator hT2_meas, lintegral_prod _ hmeas_T2.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · simp only [hu, ↓reduceIte]
        have hEq_v : (fun v : ℝ ↦ T2.indicator (fun p : ℝ × ℝ ↦
              ‖g p.1 p.2 * (((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
                (1 - p.1 - p.2) ^ ((m + 2) - 2))‖ₑ) (u, v)) =
            (Set.Ioo (0 : ℝ) (1 - u)).indicator (fun v ↦
              ‖g u v * (((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
                (1 - u - v) ^ ((m + 2) - 2))‖ₑ) := by
          ext v
          have hiff : (u, v) ∈ T2 ↔ v ∈ Set.Ioo (0 : ℝ) (1 - u) := by
            simp only [T2, Set.mem_ofPred_eq, Set.mem_Ioo]
            exact ⟨fun ⟨_, hv, huv⟩ ↦ ⟨hv, by linarith⟩,
              fun ⟨hv, hvu⟩ ↦ ⟨hu.1, hv, by linarith⟩⟩
          by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
          · simp [hv, hiff.mpr hv]
          · have hnot : (u, v) ∉ T2 := fun h ↦ hv (hiff.mp h)
            simp [hv, hnot]
        rw [hEq_v, lintegral_indicator measurableSet_Ioo,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
        have h1uv : 0 ≤ 1 - u - v := by linarith [hv.2]
        rw [eNorm_mul,
          Real.eNorm_eq_ofReal (show 0 ≤ ((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
            (1 - u - v) ^ ((m + 2) - 2) by positivity),
          ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hm2, hm1, hmf]
      · simp only [hu, ↓reduceIte]
        have hEq_v : (fun v : ℝ ↦ T2.indicator (fun p : ℝ × ℝ ↦
              ‖g p.1 p.2 * (((m + 2 : ℕ) : ℝ) * (((m + 2) - 1 : ℕ) : ℝ) *
                (1 - p.1 - p.2) ^ ((m + 2) - 2))‖ₑ) (u, v)) = fun _ ↦ 0 := by
          ext v
          have hnot : (u, v) ∉ T2 := fun ⟨hu0, hv0, huv⟩ ↦ hu ⟨hu0, by linarith⟩
          simp [hnot]
        rw [hEq_v, lintegral_zero, mul_zero]
    rw [hle_T2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_int.2
  have hsimp_int : IntegrableOn (fun d : Fin (m + 2) → ℝ ↦
        g (orderGap (cumSumLin (m + 2) d) i) (orderGap (cumSumLin (m + 2) d) j))
      (openSimplex (m + 2) 1) volume := by
    simp_rw [orderGap_cumSumLin]
    have hfun : (fun d : Fin (m + 2) → ℝ ↦ g (d i) (d j)) =
        (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) ∘ e := funext fun d ↦ by simp [he_app]
    rw [hpre_S, hfun]
    exact (hmp_e.integrableOn_comp_preimage e.measurableEmbedding).mpr hS_int
  obtain ⟨hint_x, hval_x⟩ := integrable_and_integral_sortedX_eq_simplex hmeas_f hsimp_int
  refine ⟨hint_x, ?_⟩
  rw [hval_x]
  simp_rw [orderGap_cumSumLin]
  have hstep1 : ∫ d in openSimplex (m + 2) 1, g (d i) (d j) ∂volume =
      ∫ q in S, g q.1 q.2.1 ∂(volume.prod (volume.prod volume)) := by
    rw [hpre_S]
    have hpt : (fun d : Fin (m + 2) → ℝ ↦ g (d i) (d j)) =
        fun d ↦ (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) (e d) :=
      funext fun d ↦ by simp [he_app]
    rw [hpt]
    exact hmp_e.setIntegral_preimage_emb e.measurableEmbedding
      (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) S
  rw [hstep1, ← integral_indicator hS_meas,
    integral_prod _ ((integrable_indicator_iff hS_meas).mpr hS_int)]
  have hS_ind_int : Integrable (S.indicator fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1)
      (volume.prod (volume.prod volume)) := (integrable_indicator_iff hS_meas).mpr hS_int
  have hae_int_u : ∀ᵐ u : ℝ ∂volume,
      Integrable (fun p2 : ℝ × (Fin m → ℝ) ↦
        S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) (u, p2))
      (volume.prod volume) := hS_ind_int.prod_right_ae
  have hsec_u : ∀ᵐ u : ℝ ∂volume,
      ∫ p2 : ℝ × (Fin m → ℝ),
        S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) (u, p2) ∂(volume.prod volume) =
      if u ∈ Set.Ioo (0 : ℝ) 1 then
        ∫ v in Set.Ioo (0 : ℝ) (1 - u), g u v * ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0 := by
    filter_upwards [hae_int_u] with u hu_int
    rw [integral_prod _ hu_int]
    have hsec_v : ∀ v : ℝ, ∫ d' : Fin m → ℝ,
          S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) (u, (v, d')) ∂volume =
        if (u, v) ∈ T2 then g u v * ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0 := by
      intro v
      by_cases huv : (u, v) ∈ T2
      · simp only [huv, ↓reduceIte]
        have hEq : (fun d' : Fin m → ℝ ↦
              S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) (u, (v, d'))) =
            (openSimplex m (1 - u - v)).indicator (fun _ ↦ g u v) := by
          ext d'; by_cases hd' : d' ∈ openSimplex m (1 - u - v) <;> simp [S, huv, hd']
        have h1uv : 0 ≤ 1 - u - v := by linarith [huv.2.2]
        rw [hEq, integral_indicator (measurableSet_openSimplex m _), setIntegral_const,
          smul_eq_mul, Measure.real, volume_openSimplex m (by linarith [huv.2.2]),
          ENNReal.toReal_ofReal (by positivity), mul_comm]
      · simp only [huv, ↓reduceIte]
        have hEq : (fun d' : Fin m → ℝ ↦
              S.indicator (fun q : ℝ × (ℝ × (Fin m → ℝ)) ↦ g q.1 q.2.1) (u, (v, d'))) =
            fun _ ↦ 0 := by ext d'; simp [S, huv]
        rw [hEq, integral_zero]
    simp_rw [hsec_v]
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hu, ↓reduceIte]
      have hEq_v : (fun v : ℝ ↦ if (u, v) ∈ T2 then
            g u v * ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0) =
          (Set.Ioo (0 : ℝ) (1 - u)).indicator (fun v ↦
            g u v * ((1 - u - v) ^ m / (m.factorial : ℝ))) := by
        ext v
        have hiff : (u, v) ∈ T2 ↔ v ∈ Set.Ioo (0 : ℝ) (1 - u) := by
          simp only [T2, Set.mem_ofPred_eq, Set.mem_Ioo]
          exact ⟨fun ⟨_, hv, huv⟩ ↦ ⟨hv, by linarith⟩,
            fun ⟨hv, hvu⟩ ↦ ⟨hu.1, hv, by linarith⟩⟩
        by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
        · simp [hv, hiff.mpr hv]
        · have hnot : (u, v) ∉ T2 := fun h ↦ hv (hiff.mp h)
          simp [hv, hnot]
      rw [hEq_v, integral_indicator measurableSet_Ioo]
    · simp only [hu, ↓reduceIte]
      have hEq_v : (fun v : ℝ ↦ if (u, v) ∈ T2 then
            g u v * ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0) = fun _ ↦ 0 := by
        ext v
        have hnot : (u, v) ∉ T2 := fun ⟨hu0, hv0, huv⟩ ↦ hu ⟨hu0, by linarith⟩
        simp [hnot]
      rw [hEq_v, integral_zero]
  rw [integral_congr_ae hsec_u]
  have hEq_u : (fun u : ℝ ↦ if u ∈ Set.Ioo (0 : ℝ) 1 then
        ∫ v in Set.Ioo (0 : ℝ) (1 - u), g u v * ((1 - u - v) ^ m / (m.factorial : ℝ)) else 0) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦
        ∫ v in Set.Ioo (0 : ℝ) (1 - u), g u v * ((1 - u - v) ^ m / (m.factorial : ℝ))) := by
    ext u; simp [Set.indicator]
  rw [hEq_u, integral_indicator measurableSet_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
  rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_mul]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hmf]

/-- Exact closed-form truncated first moment of any 1-gap `orderGap (sortedX x) i` on `[0, c]`:
`E[G · 1_{G ≤ c}] = (1 - (1 - c)^k * (1 + k * c)) / (k + 1)` for `k ≥ 1`, `0 ≤ c ≤ 1`. -/
theorem integral_sortedX_gap_indicator_mul {k : ℕ} (hk : 1 ≤ k) (i : Fin k) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ x : Fin k → ℝ,
        (if orderGap (sortedX x) i ≤ c then orderGap (sortedX x) i else 0)
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      (1 - (1 - c) ^ k * (1 + (k : ℝ) * c)) / ((k : ℝ) + 1) := by
  let g : ℝ → ℝ := fun u ↦ if u ≤ c then u else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id measurable_const
  have hcont : Continuous (fun u : ℝ ↦ u * ((k : ℝ) * (1 - u) ^ (k - 1))) := by fun_prop
  have hg_int : IntegrableOn (fun u : ℝ ↦ g u * ((k : ℝ) * (1 - u) ^ (k - 1)))
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).mono'
      ((hg_meas.mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hnn : 0 ≤ u * ((k : ℝ) * (1 - u) ^ (k - 1)) :=
      mul_nonneg (le_of_lt hu.1) (mul_nonneg (Nat.cast_nonneg k)
        (pow_nonneg (sub_nonneg.mpr (le_of_lt hu.2)) _))
    dsimp only [g]
    split_ifs
    · rw [Real.norm_of_nonneg hnn]
    · simp [hnn]
  rw [(integral_sortedX_gap hk i hg_meas hg_int).2]
  have hEq : (fun u : ℝ ↦ g u * ((k : ℝ) * (1 - u) ^ (k - 1))) =
      (Set.Iic c).indicator (fun u ↦ u * ((k : ℝ) * (1 - u) ^ (k - 1))) := by
    ext u; dsimp only [g]; by_cases hu : u ≤ c <;> simp [hu]
  rw [hEq, setIntegral_indicator measurableSet_Iic]
  have hinter : ∫ u in Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c,
        u * ((k : ℝ) * (1 - u) ^ (k - 1)) =
      ∫ u in (0 : ℝ)..c, u * ((k : ℝ) * (1 - u) ^ (k - 1)) := by
    by_cases hceq : c = 1
    · subst hceq
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic 1 = Set.Ioo (0 : ℝ) 1 :=
        Set.inter_eq_left.mpr fun u hu ↦ le_of_lt hu.2
      rw [hset, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    · have hclt : c < 1 := lt_of_le_of_ne hc1 hceq
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic c = Set.Ioc (0 : ℝ) c := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, hle⟩ ↦ ⟨⟨h0, lt_of_le_of_lt hle hclt⟩, hle⟩⟩
      rw [hset, ← intervalIntegral.integral_of_le hc0]
  rw [hinter]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) c,
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ k * (1 + (k : ℝ) * t)) / ((k : ℝ) + 1))
        (u * ((k : ℝ) * (1 - u) ^ (k - 1))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ k)
        ((k : ℝ) * (1 - u) ^ (k - 1) * (-1)) u := h1.fun_pow k
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 + (k : ℝ) * t) (k : ℝ) u := by
      simpa using ((hasDerivAt_id u).const_mul (k : ℝ)).const_add 1
    convert (h2.fun_mul h3).fun_neg.div_const ((k : ℝ) + 1) using 1
    have hpow : (1 - u) ^ k = (1 - u) * (1 - u) ^ (k - 1) := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hk]
      rw [pow_succ', Nat.pred_eq_sub_one]
    rw [hpow]
    field_simp [hk1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable (μ := volume) _ _)]
  simp only [sub_zero, one_pow, mul_zero, add_zero, one_mul]
  ring

/-- Expected first order statistic `E[X_(0)] = 1 / (k + 1)` for `k ≥ 1`. -/
theorem integral_sortedX_first {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : Fin k → ℝ, sortedX x ⟨0, hk⟩ ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      1 / ((k : ℝ) + 1) := by
  have h := integral_sortedX_gap_indicator_mul hk ⟨0, hk⟩ (c := 1) (by norm_num) (le_refl 1)
  have hsub : (1 - (1 - (1 : ℝ)) ^ k * (1 + (k : ℝ) * 1)) / ((k : ℝ) + 1) =
      1 / ((k : ℝ) + 1) := by
    rw [sub_self, zero_pow (by omega : k ≠ 0), zero_mul, sub_zero]
  rw [hsub] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [ae_injective_and_Ioo_pi k] with x ⟨_, hIoo⟩
  rw [orderGap_zero, sortedX_apply]
  have hle : x (Tuple.sort x ⟨0, hk⟩) ≤ 1 := le_of_lt (hIoo _).2
  simp [hle]

/-- Expected complement of the last order statistic `E[1 - X_(k - 1)] = 1 / (k + 1)` for `k ≥ 1`.
-/
theorem integral_sortedX_last_gap {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : Fin k → ℝ, (1 - sortedX x ⟨k - 1, by omega⟩)
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      1 / ((k : ℝ) + 1) := by
  let μ := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  let flip1 : ℝ → ℝ := fun t ↦ 1 - t
  have hmp1 : MeasurePreserving flip1 unitIooMeasure unitIooMeasure := by
    have hmp_vol : MeasurePreserving flip1 volume volume := by
      have h1 : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
        refine ⟨measurable_neg, ?_⟩
        have hmul : (fun t : ℝ ↦ -t) = fun t : ℝ ↦ (-1 : ℝ) * t := funext fun t ↦ by ring
        rw [hmul, Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
        norm_num
      have h2 : MeasurePreserving (fun t : ℝ ↦ (1 : ℝ) + t) volume volume :=
        measurePreserving_add_left volume (1 : ℝ)
      have hEq : flip1 = (fun t : ℝ ↦ (1 : ℝ) + t) ∘ (fun t : ℝ ↦ -t) :=
        funext fun t ↦ by simp [flip1, sub_eq_add_neg]
      rw [hEq]
      exact h2.comp h1
    refine ⟨(continuous_const.sub continuous_id).measurable, ?_⟩
    have himg : flip1 ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioo, flip1]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    rw [unitIooMeasure_eq]
    have hmap : Measure.map flip1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        (Measure.map flip1 volume).restrict (Set.Ioo (0 : ℝ) 1) := by
      conv_lhs => rw [← himg]
      exact (Measure.restrict_map (continuous_const.sub continuous_id).measurable
        measurableSet_Ioo).symm
    rw [hmap, hmp_vol.map_eq]
  let flipEquiv : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    { toFun := fun x i ↦ flip1 (x i)
      invFun := fun x i ↦ flip1 (x i)
      left_inv := fun x ↦ funext fun i ↦ by dsimp only [flip1]; ring
      right_inv := fun x ↦ funext fun i ↦ by dsimp only [flip1]; ring
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        (continuous_const.sub continuous_id).measurable.comp (measurable_pi_apply i)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        (continuous_const.sub continuous_id).measurable.comp (measurable_pi_apply i) }
  have hmp : MeasurePreserving flipEquiv μ μ :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hmp1
  have hflip_eq : ∀ᵐ x : Fin k → ℝ ∂μ,
      1 - sortedX x ⟨k - 1, by omega⟩ = sortedX (flipEquiv x) ⟨0, hk⟩ := by
    filter_upwards [ae_injective_and_Ioo_pi k] with x _
    let σ := Tuple.sort x
    let τ : Equiv.Perm (Fin k) := Fin.revPerm.trans σ
    have hmono : Monotone ((flipEquiv x) ∘ τ) := by
      intro a b hab
      have hta : ((flipEquiv x) ∘ τ) a = 1 - x (σ (Fin.rev a)) := rfl
      have htb : ((flipEquiv x) ∘ τ) b = 1 - x (σ (Fin.rev b)) := rfl
      rw [hta, htb]
      have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
      have hm : x (σ (Fin.rev b)) ≤ x (σ (Fin.rev a)) := Tuple.monotone_sort x hrev
      linarith
    have hsort : (flipEquiv x) ∘ τ = (flipEquiv x) ∘ Tuple.sort (flipEquiv x) :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
    have h0 := congrFun hsort ⟨0, hk⟩
    have hrev0 : Fin.rev (⟨0, hk⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
      ext; simp [Fin.rev]
    have hlhs : ((flipEquiv x) ∘ τ) ⟨0, hk⟩ = 1 - sortedX x ⟨k - 1, by omega⟩ := by
      change 1 - x (σ (Fin.rev ⟨0, hk⟩)) = 1 - sortedX x ⟨k - 1, by omega⟩
      rw [hrev0, sortedX_apply]
    have hrhs : ((flipEquiv x) ∘ Tuple.sort (flipEquiv x)) ⟨0, hk⟩ =
        sortedX (flipEquiv x) ⟨0, hk⟩ :=
      (sortedX_apply (flipEquiv x) ⟨0, hk⟩).symm
    rw [← hlhs, h0, hrhs]
  rw [integral_congr_ae hflip_eq, ← integral_sortedX_first hk]
  exact hmp.integral_comp' (g := fun y ↦ sortedX y ⟨0, hk⟩)

/-- Exact closed-form joint CDF of any two distinct spacings `(G_i, G_j)` (`i ≠ j`, `k ≥ 2`) when
`0 ≤ a`, `0 ≤ c`, `a + c ≤ 1`: `P(G_i ≤ a, G_j ≤ c) = 1 - (1 - a)^k - (1 - c)^k + (1 - a - c)^k`.
-/
theorem integral_sortedX_twoGaps_indicator {k : ℕ} (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    {a c : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hac : a + c ≤ 1) :
    ∫ x : Fin k → ℝ,
        (if orderGap (sortedX x) i ≤ a ∧ orderGap (sortedX x) j ≤ c then (1 : ℝ) else 0)
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      1 - (1 - a) ^ k - (1 - c) ^ k + (1 - a - c) ^ k := by
  let g : ℝ → ℝ → ℝ := fun u v ↦ if u ≤ a ∧ v ≤ c then 1 else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    have hset : MeasurableSet { p : ℝ × ℝ | p.1 ≤ a ∧ p.2 ≤ c } :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset measurable_const measurable_const
  let T2 : Set (ℝ × ℝ) := { p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 }
  have hT2_sub : T2 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun p hp ↦
    ⟨⟨le_of_lt hp.1, by linarith [hp.2.1, hp.2.2]⟩,
     ⟨le_of_lt hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - p.1 - p.2) ^ (k - 2))) := by fun_prop
  have hg_int : IntegrableOn (fun p : ℝ × ℝ ↦
      g p.1 p.2 * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - p.1 - p.2) ^ (k - 2)))
      T2 (volume.prod volume) := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    refine (hcont.continuousOn.integrableOn_compact hcomp |>.mono_set hT2_sub).mono'
      ((hg_meas.mul hcont.measurable).aestronglyMeasurable) ?_
    have hT2_meas : MeasurableSet T2 :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
    refine (ae_restrict_iff' hT2_meas).mpr (Filter.Eventually.of_forall fun p hp ↦ ?_)
    have hnn : 0 ≤ (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - p.1 - p.2) ^ (k - 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (by linarith [hp.2.2]) _)
    dsimp only [g]
    split_ifs
    · rw [one_mul, Real.norm_of_nonneg hnn]
    · simp [hnn]
  rw [(integral_sortedX_twoGaps hk hij hg_meas hg_int).2]
  have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ∫ v in Set.Ioo (0 : ℝ) (1 - u),
        g u v * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2)) =
      if u ≤ a then (k : ℝ) * ((1 - u) ^ (k - 1) - (1 - u - c) ^ (k - 1)) else 0 := by
    intro u hu
    by_cases hua : u ≤ a
    · simp only [hua, ↓reduceIte]
      have hcu : c ≤ 1 - u := by linarith
      have hEq : (fun v : ℝ ↦ g u v * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2))) =
          (Set.Iic c).indicator (fun v ↦
            (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2)) := by
        ext v; dsimp only [g]; by_cases hv : v ≤ c <;> simp [hua, hv]
      rw [hEq, setIntegral_indicator measurableSet_Iic]
      have hint_v : ∫ v in Set.Ioo (0 : ℝ) (1 - u) ∩ Set.Iic c,
            (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2) =
          ∫ v in (0 : ℝ)..c, (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2) := by
        by_cases hceq : c = 1 - u
        · have hsub : Set.Ioo (0 : ℝ) (1 - u) ⊆ Set.Iic (1 - u) := fun v hv ↦ le_of_lt hv.2
          rw [hceq, Set.inter_eq_left.mpr hsub,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [hu.2])]
        · have hclt : c < 1 - u := lt_of_le_of_ne hcu hceq
          have hset : Set.Ioo (0 : ℝ) (1 - u) ∩ Set.Iic c = Set.Ioc (0 : ℝ) c := by
            ext v; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
            exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩,
              fun ⟨h0, hle⟩ ↦ ⟨⟨h0, lt_of_le_of_lt hle hclt⟩, hle⟩⟩
          rw [hset, ← intervalIntegral.integral_of_le hc0]
      rw [hint_v]
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) c,
          HasDerivAt (fun t : ℝ ↦ -((k : ℝ) * (1 - u - t) ^ (k - 1)))
            ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2)) v := fun v _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - u - t) (-1) v := by
          simpa using (hasDerivAt_const v (1 - u)).fun_sub (hasDerivAt_id v)
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 - u - t) ^ (k - 1))
            (((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 1 - 1) * (-1)) v := h1.fun_pow (k - 1)
        rw [show k - 1 - 1 = k - 2 by omega] at h2
        convert (h2.const_mul (k : ℝ)).fun_neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
      simp only [sub_zero, sub_neg_eq_add]
      ring
    · simp only [hua, ↓reduceIte]
      have hEq : (fun v : ℝ ↦ g u v * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (1 - u - v) ^ (k - 2))) =
          fun _ ↦ 0 := by ext v; simp [g, hua]
      rw [hEq, integral_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner]
  have hEq_u : (fun u : ℝ ↦ if u ≤ a then
        (k : ℝ) * ((1 - u) ^ (k - 1) - (1 - u - c) ^ (k - 1)) else 0) =
      (Set.Iic a).indicator (fun u ↦ (k : ℝ) * ((1 - u) ^ (k - 1) - (1 - u - c) ^ (k - 1))) := by
    ext u; by_cases hu : u ≤ a <;> simp [hu]
  rw [hEq_u, setIntegral_indicator measurableSet_Iic]
  have hint_u : ∫ u in Set.Ioo (0 : ℝ) 1 ∩ Set.Iic a,
        (k : ℝ) * ((1 - u) ^ (k - 1) - (1 - u - c) ^ (k - 1)) =
      ∫ u in (0 : ℝ)..a, (k : ℝ) * ((1 - u) ^ (k - 1) - (1 - u - c) ^ (k - 1)) := by
    have ha1 : a ≤ 1 := by linarith
    by_cases haeq : a = 1
    · subst haeq
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Iic 1 := fun u hu ↦ le_of_lt hu.2
      rw [Set.inter_eq_left.mpr hsub,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    · have halt : a < 1 := lt_of_le_of_ne ha1 haeq
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic a = Set.Ioc (0 : ℝ) a := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩,
          fun ⟨h0, hle⟩ ↦ ⟨⟨h0, lt_of_le_of_lt hle halt⟩, hle⟩⟩
      rw [hset, ← intervalIntegral.integral_of_le ha0]
  rw [hint_u]
  have hd_u : ∀ u ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ k) + (1 - t - c) ^ k)
        ((k : ℝ) * ((1 - u) ^ (k - 1) - (1 - u - c) ^ (k - 1))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t - c) (-1) u := by
      simpa using h1.fun_sub (hasDerivAt_const u c)
    convert (h1.fun_pow k).fun_neg.fun_add (h2.fun_pow k) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
  simp only [sub_zero, one_pow]
  ring

/-- Exact closed-form band probability `P(a₁ < G_i ≤ a₂, G_j ≤ c)` for `i ≠ j`, `k ≥ 2`,
`0 ≤ a₁ ≤ a₂`, `0 ≤ c`, `a₂ + c ≤ 1`. -/
theorem integral_sortedX_twoGaps_band_indicator {k : ℕ} (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    {a₁ a₂ c : ℝ} (ha1 : 0 ≤ a₁) (ha12 : a₁ ≤ a₂) (hc0 : 0 ≤ c) (hac : a₂ + c ≤ 1) :
    ∫ x : Fin k → ℝ,
        (if a₁ < orderGap (sortedX x) i ∧ orderGap (sortedX x) i ≤ a₂ ∧
            orderGap (sortedX x) j ≤ c then (1 : ℝ) else 0)
        ∂Measure.pi (fun _ : Fin k ↦ unitIooMeasure) =
      ((1 - a₁) ^ k - (1 - a₂) ^ k) - ((1 - a₁ - c) ^ k - (1 - a₂ - c) ^ k) := by
  let μ := Measure.pi (fun _ : Fin k ↦ unitIooMeasure)
  let f1 : (Fin k → ℝ) → ℝ := fun x ↦
    if orderGap (sortedX x) i ≤ a₁ ∧ orderGap (sortedX x) j ≤ c then 1 else 0
  let f2 : (Fin k → ℝ) → ℝ := fun x ↦
    if orderGap (sortedX x) i ≤ a₂ ∧ orderGap (sortedX x) j ≤ c then 1 else 0
  have hmeas_gap : ∀ t : Fin k, Measurable (fun x : Fin k → ℝ ↦ orderGap (sortedX x) t) :=
    fun t ↦ (measurable_orderGap_coord t).comp (measurable_sortedX k)
  have hf1_int : Integrable f1 μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [f1]; split_ifs <;> norm_num)
    exact (Measurable.ite
      ((measurableSet_le (hmeas_gap i) measurable_const).inter
        (measurableSet_le (hmeas_gap j) measurable_const))
      measurable_const measurable_const).aestronglyMeasurable
  have hf2_int : Integrable f2 μ := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [f2]; split_ifs <;> norm_num)
    exact (Measurable.ite
      ((measurableSet_le (hmeas_gap i) measurable_const).inter
        (measurableSet_le (hmeas_gap j) measurable_const))
      measurable_const measurable_const).aestronglyMeasurable
  have hdiff : (fun x : Fin k → ℝ ↦
        if a₁ < orderGap (sortedX x) i ∧ orderGap (sortedX x) i ≤ a₂ ∧
            orderGap (sortedX x) j ≤ c then (1 : ℝ) else 0) =
      fun x ↦ f2 x - f1 x := by
    ext x
    dsimp only [f1, f2]
    by_cases hc : orderGap (sortedX x) j ≤ c
    · by_cases h1 : orderGap (sortedX x) i ≤ a₁
      · have h2 : orderGap (sortedX x) i ≤ a₂ := le_trans h1 ha12
        have hnot : ¬ a₁ < orderGap (sortedX x) i := not_lt.mpr h1
        simp [hc, h1, h2, hnot]
      · have hgt : a₁ < orderGap (sortedX x) i := lt_of_not_ge h1
        by_cases h2 : orderGap (sortedX x) i ≤ a₂ <;> simp [hc, h1, hgt, h2]
    · simp [hc]
  rw [hdiff, integral_sub hf2_int hf1_int,
    integral_sortedX_twoGaps_indicator hk hij (le_trans ha1 ha12) hc0 hac,
    integral_sortedX_twoGaps_indicator hk hij ha1 hc0 (by linarith)]
  ring

end OrderStatSpacings

end Papers.arxiv_2109_06958
