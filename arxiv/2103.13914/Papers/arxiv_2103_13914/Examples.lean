module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import Papers.arxiv_2103_13914.LSpaceIntegral
public import Papers.arxiv_2103_13914.MDistanceSpaces

/-!
# Examples of FM-Distance Spaces

This module formalizes the classes and benchmark examples of `FM`-distance spaces from
Vladyslav Babenko, Vira Babenko, and Oleg Kovalenko, *Fixed Point Theorems in M-distance Spaces*,
`arXiv:2103.13914v1`:

1. **`M`-metric spaces (`MMetric`)**: monoid-valued metrics, the step-sum bound
   `MMetric.orderedSum_step_ge`, proof that every `M`-metric space is an `FM`-distance space
   (`MMetric.isFMSpace`), the classical `MetricSpace` bridge `metricMMetric`, and the `C(T, ℝ)`
   metric `contMapMMetric` on `C(T, X)` with uniform-convergence and completeness equivalences.
2. **`K`-metric, `K`-normed, and cone metric spaces**: Kantorovich vector-valued norms (`KNorm`)
   instantiated on `C(T, E)`, and the bridge from Huang–Zhang cone metric spaces
   (`ConeMetric.IsCone`, `ConeMetric.IsConeMetric`) over solid cones in real normed spaces to
   `IsPartiallyOrderedMonoid`, `ValidEpsilonSet`, `MMetric`, `IsFMSpace`, and `1`-to-`1`
   equivalences for convergence, Cauchy sequences, and completeness.
3. **Non-metric `FM`-distance spaces and separation of Fréchet-Wilson properties**:
   `piecewiseQuadDist` (a complete `FM`-distance on `ℝ` failing the triangle inequality),
   `sqMDistance` (satisfying `HasFrechetWilson` but failing `IsFMSpace` via harmonic partial sums),
   and `contMapPiecewiseMDistance` on `C(T, X)` (an `FM`-distance failing the triangle inequality
   on any nontrivial `L`-space `X`).
4. **Cartesian products of `FM`-distance spaces**: `prodSumMDistance` (over general, not
   necessarily commutative, partially ordered monoids), `prodSupMDistance`, and
   `prodCoordMDistance` over `prodCoordNullSeqFamily`.

## Main declarations

- `Papers.arxiv_2103_13914.MMetric`, `Papers.arxiv_2103_13914.MMetric.orderedSum_step_ge`,
  `Papers.arxiv_2103_13914.MMetric.isFMSpace`, `Papers.arxiv_2103_13914.metricMMetric`,
  `Papers.arxiv_2103_13914.contMapMMetric`, `Papers.arxiv_2103_13914.contMapMMetric_isComplete`.
- `Papers.arxiv_2103_13914.KNorm`, `Papers.arxiv_2103_13914.contMapKNorm`,
  `Papers.arxiv_2103_13914.cone_isPartiallyOrderedMonoid`,
  `Papers.arxiv_2103_13914.coneInterior_validEpsilonSet`,
  `Papers.arxiv_2103_13914.coneNullSeqFamily`, `Papers.arxiv_2103_13914.coneMMetric`,
  `Papers.arxiv_2103_13914.coneMMetric_isFMSpace`,
  `Papers.arxiv_2103_13914.coneMMetric_convergesTo_iff`,
  `Papers.arxiv_2103_13914.coneMMetric_isCauchySeq_iff`,
  `Papers.arxiv_2103_13914.coneMMetric_isComplete_iff`.
- `Papers.arxiv_2103_13914.piecewiseQuadDist`,
  `Papers.arxiv_2103_13914.piecewiseQuadDist_isFMSpace`,
  `Papers.arxiv_2103_13914.piecewiseQuadDist_isComplete`,
  `Papers.arxiv_2103_13914.piecewiseQuadDist_not_triangle`,
  `Papers.arxiv_2103_13914.sqMDistance`, `Papers.arxiv_2103_13914.sqMDistance_hasFrechetWilson`,
  `Papers.arxiv_2103_13914.not_sqMDistance_isFMSpace`,
  `Papers.arxiv_2103_13914.contMapPiecewiseMDistance`,
  `Papers.arxiv_2103_13914.contMapPiecewiseMDistance_isFMSpace`,
  `Papers.arxiv_2103_13914.contMapPiecewiseMDistance_isComplete`,
  `Papers.arxiv_2103_13914.contMapPiecewiseMDistance_not_triangle`.
- `Papers.arxiv_2103_13914.prodSumMDistance`, `Papers.arxiv_2103_13914.prodSupMDistance`,
  `Papers.arxiv_2103_13914.prodCoordNullSeqFamily`,
  `Papers.arxiv_2103_13914.prodCoordMDistance`.

## Source correspondence

- Section 2.4 (`s::examples`), item 1 & Section 4.3 (`s::fredholmEquation`, `h_{C(T, X)}`):
  `MMetric`, `MMetric.orderedSum_step_ge`, `MMetric.isFMSpace`, `metricMMetric`,
  `metricMMetric_convergesTo_iff`, `metricMMetric_isCauchySeq_iff`, `metricMMetric_isComplete_iff`,
  `contMapMMetric`, `contMapMMetric_convergesTo_iff`, `contMapMMetric_isCauchySeq_iff`,
  `contMapMMetric_isComplete`.
- Section 2.4 (`s::examples`), item 2: `KNorm`, `KNorm.toMMetric`, `KNorm.isFMSpace`,
  `contMapKNorm`, `cone_isPartiallyOrderedMonoid`, `coneInterior_validEpsilonSet`,
  `coneNullSeqFamily`, `coneMMetric`, `coneMMetric_isFMSpace`, `coneMMetric_convergesTo_iff`,
  `coneMMetric_isCauchySeq_iff`, `coneMMetric_isComplete_iff`.
- Section 2.4 (`s::examples`), item 3 & Section 2.2 Remark 2: `piecewiseQuadDist`,
  `piecewiseQuadDist_isFMSpace`, `piecewiseQuadDist_isComplete`, `piecewiseQuadDist_not_triangle`,
  `sqMDistance`, `sqMDistance_hasFrechetWilson`, `not_sqMDistance_isFMSpace`,
  `exists_hasFrechetWilson_not_isFMSpace`, `contMapPiecewiseMDistance`,
  `contMapPiecewiseMDistance_isFMSpace`, `contMapPiecewiseMDistance_isComplete`,
  `contMapPiecewiseMDistance_not_triangle`.
- Section 2.4 (`s::examples`), item 4 & Section 3.3: `prodSumMDistance`,
  `prodSumMDistance_isFMSpace`, `prodSumMDistance_convergesTo_iff`, `prodSumMDistance_isComplete`,
  `prodSupMDistance`, `prodSupMDistance_isFMSpace`, `prodSupMDistance_convergesTo_iff`,
  `prodSupMDistance_isComplete`, `prodCoordNullSeqFamily`, `prodCoordMDistance`,
  `prodCoordMDistance_isFMSpace`, `prodCoordMDistance_convergesTo_iff`,
  `prodCoordMDistance_isComplete`.
-/

public section

open Filter Set
open scoped Topology Papers.arxiv_2103_13914

namespace Papers.arxiv_2103_13914

/-! ### M-metric spaces, classical metric spaces, and C(T, X) -/

/-- An `M`-valued metric space `(X, h)` taking values in the positive cone of a partially ordered
additive monoid `M`: an `M`-distance satisfying `dist x z ≤ dist x y + dist y z`. -/
structure MMetric (X M : Type*) [AddMonoid M] [PartialOrder M] extends MDistance X M where
  /-- The monoid-valued triangle inequality `dist x z ≤ dist x y + dist y z`. -/
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z

namespace MMetric

section Basic

variable {X M : Type*} [AddMonoid M] [PartialOrder M]

/-- Two `M`-metrics on `X` are equal iff they assign the same distance to every pair of points. -/
@[ext]
theorem ext {h₁ h₂ : MMetric X M} (h : ∀ x y : X, h₁.dist x y = h₂.dist x y) : h₁ = h₂ := by
  cases h₁; cases h₂; congr
  exact MDistance.ext (funext fun x ↦ funext fun y ↦ h x y)

/-- Coercion from `MMetric X M` to `MDistance X M`. -/
instance instCoeToMDistance : Coe (MMetric X M) (MDistance X M) := ⟨MMetric.toMDistance⟩

@[simp]
theorem mk_dist (d : MDistance X M) (htri : ∀ x y z : X, d.dist x z ≤ d.dist x y + d.dist y z)
    (x y : X) : (MMetric.mk d htri).dist x y = d.dist x y := by rfl

end Basic

section FMSpace

variable {X M : Type*} [AddMonoid M] [PartialOrder M] [IsPartiallyOrderedMonoid M]

/-- Iterated triangle inequality in an `M`-metric space: for `a < b`, `d.dist (u a) (u b)` is
bounded above by `orderedSum (fun s ↦ d.dist (u s) (u (s + 1))) a (b - 1)`. -/
theorem orderedSum_step_ge (d : MMetric X M) (u : ℕ → X) {a b : ℕ} (hab : a < b) :
    d.dist (u a) (u b) ≤ orderedSum (fun s ↦ d.dist (u s) (u (s + 1))) a (b - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hab : a + 1 ≤ b)
  clear hab
  induction k with
  | zero =>
    have hsub : a + 1 + 0 - 1 = a := by omega
    rw [Nat.add_zero, hsub, orderedSum_self]
  | succ k ih =>
    have hsub : a + 1 + (k + 1) - 1 = (a + k) + 1 := by omega
    have hprev : a + 1 + k - 1 = a + k := by omega
    have hidx : a + 1 + (k + 1) = (a + 1 + k) + 1 := by omega
    have heq1 : a + 1 + k = a + k + 1 := by omega
    rw [hprev] at ih
    rw [hsub, hidx, orderedSum_succ_right (fun s ↦ d.dist (u s) (u (s + 1))) (by omega), ← heq1]
    exact (d.dist_triangle (u a) (u (a + 1 + k)) (u (a + 1 + k + 1))).trans (add_le_add_left ih _)

/-- Every `M`-metric space over a partially ordered monoid is an `FM`-distance space. -/
theorem isFMSpace (d : MMetric X M) (N : NullSeqFamily M) : d.toMDistance.IsFMSpace N := by
  rw [MDistance.isFMSpace_def]
  exact fun u a b _ _ hab hstep ↦
    N.mem_of_le hstep (fun k ↦ d.dist_nonneg (u (a k)) (u (b k)))
      (fun k ↦ d.orderedSum_step_ge u (hab k))

/-- Every `M`-metric space over a partially ordered monoid satisfies the Fréchet-Wilson property. -/
theorem hasFrechetWilson (d : MMetric X M) (N : NullSeqFamily M) :
    d.toMDistance.HasFrechetWilson N :=
  (d.isFMSpace N).hasFrechetWilson

end FMSpace

end MMetric

section ClassicalMetric

/-- Every classical metric space `(X, dist)` canonically forms an `ℝ`-valued `M`-metric space. -/
def metricMMetric (X : Type*) [MetricSpace X] : MMetric X ℝ where
  dist := dist
  dist_nonneg _ _ := dist_nonneg
  dist_comm := dist_comm
  dist_eq_zero_iff := dist_eq_zero
  dist_triangle := dist_triangle

@[simp]
theorem metricMMetric_dist (X : Type*) [MetricSpace X] (x y : X) :
    (metricMMetric X).dist x y = dist x y := by rfl

/-- Every classical metric space is an `FM`-distance space with respect to any null-sequence family
on `ℝ`. -/
theorem metricMMetric_isFMSpace (X : Type*) [MetricSpace X] (N : NullSeqFamily ℝ) :
    (metricMMetric X).toMDistance.IsFMSpace N :=
  (metricMMetric X).isFMSpace N

private lemma realNullSeqFamily_eq_epsilon :
    realNullSeqFamily = epsilonNullSeqFamily realPosEpsilonSet := by
  refine SetLike.ext fun u ↦ ?_
  rw [mem_realNullSeqFamily_iff, mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [Metric.tendsto_atTop]
  refine forall₂_congr fun ε _ ↦ exists_congr fun K ↦ forall₂_congr fun n _ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]

/-- Convergence in `metricMMetric X` with respect to `realNullSeqFamily` coincides with standard
metric convergence `Tendsto u atTop (𝓝 x)`. -/
theorem metricMMetric_convergesTo_iff {X : Type*} [MetricSpace X] {u : ℕ → X} {x : X} :
    (metricMMetric X).toMDistance.ConvergesTo realNullSeqFamily u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [MDistance.convergesTo_def, mem_realNullSeqFamily_iff]
  simp only [metricMMetric_dist, dist_nonneg, implies_true, true_and]
  exact tendsto_iff_dist_tendsto_zero.symm

/-- Cauchy sequences in `metricMMetric X` with respect to `realNullSeqFamily` coincide with
classical `CauchySeq`. -/
theorem metricMMetric_isCauchySeq_iff {X : Type*} [MetricSpace X] {u : ℕ → X} :
    (metricMMetric X).toMDistance.IsCauchySeq realNullSeqFamily u ↔ CauchySeq u := by
  rw [realNullSeqFamily_eq_epsilon, MDistance.isCauchySeq_epsilonNullSeqFamily_iff,
    Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · simpa only [metricMMetric_dist, dist_comm] using hK hn hnm
    · simpa only [metricMMetric_dist] using hK hm hmn
  · obtain ⟨K, hK⟩ := h e he
    exact ⟨K, fun n m hn hnm ↦ by simpa only [metricMMetric_dist] using hK n hn m (hn.trans hnm)⟩

/-- Completeness of `metricMMetric X` with respect to `realNullSeqFamily` is equivalent to
`CompleteSpace X`. -/
theorem metricMMetric_isComplete_iff (X : Type*) [MetricSpace X] :
    (metricMMetric X).toMDistance.IsComplete realNullSeqFamily ↔ CompleteSpace X := by
  rw [MDistance.isComplete_def]
  refine ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (metricMMetric_isCauchySeq_iff.mpr hu)
    exact ⟨x, metricMMetric_convergesTo_iff.mp hx⟩
  · have : CompleteSpace X := h
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (metricMMetric_isCauchySeq_iff.mp hu)
    exact ⟨x, metricMMetric_convergesTo_iff.mpr hx⟩

/-- Every complete metric space `X` is complete as an `ℝ`-metric space under `realNullSeqFamily`. -/
theorem metricMMetric_isComplete (X : Type*) [MetricSpace X] [CompleteSpace X] :
    (metricMMetric X).toMDistance.IsComplete realNullSeqFamily :=
  (metricMMetric_isComplete_iff X).mpr inferInstance

end ClassicalMetric

section ContinuousMapMMetric

/-- The `C(T, ℝ)`-valued metric on `C(T, X)` defined pointwise by `h(x, y)(t) = dist (x t) (y t)`.
-/
def contMapMMetric (T X : Type*) [TopologicalSpace T] [MetricSpace X] :
    MMetric C(T, X) C(T, ℝ) where
  dist x y := ⟨fun t ↦ dist (x t) (y t), x.continuous.dist y.continuous⟩
  dist_nonneg _ _ _ := dist_nonneg
  dist_comm x y := by ext t; exact dist_comm (x t) (y t)
  dist_eq_zero_iff {x y} :=
    ⟨fun h ↦ by ext t; exact dist_eq_zero.mp (DFunLike.congr_fun h t),
      fun h ↦ by subst h; ext t; exact dist_self (x t)⟩
  dist_triangle x y z t := dist_triangle (x t) (y t) (z t)

@[simp]
theorem contMapMMetric_dist_apply {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    (x y : C(T, X)) (t : T) :
    (contMapMMetric T X).dist x y t = dist (x t) (y t) := by rfl

/-- Over any nonempty topological space `T` and metric space `X`, `contMapMMetric T X` is an
`FM`-distance space with respect to every null-sequence family on `C(T, ℝ)`. -/
theorem contMapMMetric_isFMSpace (T X : Type*) [TopologicalSpace T] [Nonempty T] [MetricSpace X]
    (N : NullSeqFamily C(T, ℝ)) :
    (contMapMMetric T X).toMDistance.IsFMSpace N :=
  (contMapMMetric T X).isFMSpace N

/-- On a compact space `T`, the supremum norm of `(contMapMMetric T X).dist x y` in `C(T, ℝ)`
equals the uniform metric `dist x y` on `C(T, X)`. -/
theorem norm_contMapMMetric_dist {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [MetricSpace X] (x y : C(T, X)) :
    ‖(contMapMMetric T X).dist x y‖ = dist x y := by
  refine le_antisymm ((ContinuousMap.norm_le _ dist_nonneg).mpr fun t ↦ ?_)
    ((ContinuousMap.dist_le (norm_nonneg _)).mpr fun t ↦ ?_)
  · rw [contMapMMetric_dist_apply, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact ContinuousMap.dist_apply_le_dist t
  · simpa only [contMapMMetric_dist_apply] using
      ContinuousMap.apply_le_norm ((contMapMMetric T X).dist x y) t

section CompactNonemptyDomain

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T] [MetricSpace X]

/-- On a compact nonempty space `T`, convergence in `contMapMMetric T X` with respect to
`contMapNullSeqFamily T` coincides with uniform convergence `Tendsto u atTop (𝓝 x)` in `C(T, X)`. -/
theorem contMapMMetric_convergesTo_iff {u : ℕ → C(T, X)} {x : C(T, X)} :
    (contMapMMetric T X).toMDistance.ConvergesTo (contMapNullSeqFamily T) u x ↔
      Tendsto u atTop (𝓝 x) := by
  rw [MDistance.convergesTo_def, mem_contMapNullSeqFamily_iff]
  have hnonneg : ∀ n, 0 ≤ (contMapMMetric T X).dist (u n) x :=
    fun n ↦ (contMapMMetric T X).dist_nonneg (u n) x
  simp only [hnonneg, implies_true, true_and]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, norm_contMapMMetric_dist]
  exact tendsto_iff_dist_tendsto_zero.symm

private lemma contMapNullSeqFamily_eq_epsilon :
    contMapNullSeqFamily T = epsilonNullSeqFamily (contMapPosEpsilonSet T) := by
  refine SetLike.ext fun u ↦ ?_
  rw [mem_contMapNullSeqFamily_iff, mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [Metric.tendsto_atTop]
  refine ⟨fun h e he ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty e.continuous.continuousOn
    have hm : 0 < e t₀ := he t₀
    obtain ⟨K, hK⟩ := h (e t₀ / 2) (half_pos hm)
    refine ⟨K, fun n hn ↦ ContinuousMap.lt_def.mpr ?_⟩
    have hnorm : ‖u n‖ < e t₀ / 2 := by simpa only [dist_zero_right] using hK n hn
    have hpt : ∀ t, u n t < e t := fun t ↦ by
      have h2 : e t₀ ≤ e t := ht₀ (mem_univ t)
      linarith [ContinuousMap.apply_le_norm (u n) t]
    exact ⟨fun t ↦ (hpt t).le, t₀, hpt t₀⟩
  · obtain ⟨K, hK⟩ := h (ContinuousMap.const T (ε / 2)) (fun _ ↦ half_pos hε)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hnorm : ‖u n‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ContinuousMap.le_def.mp (hu n) t)]
      exact (hK n hn).le t
    linarith

/-- On a compact nonempty space `T`, Cauchy sequences in `contMapMMetric T X` with respect to
`contMapNullSeqFamily T` coincide with uniform Cauchy sequences in `C(T, X)`. -/
theorem contMapMMetric_isCauchySeq_iff {u : ℕ → C(T, X)} :
    (contMapMMetric T X).toMDistance.IsCauchySeq (contMapNullSeqFamily T) u ↔ CauchySeq u := by
  rw [contMapNullSeqFamily_eq_epsilon, MDistance.isCauchySeq_epsilonNullSeqFamily_iff,
    Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨K, hK⟩ := h (ContinuousMap.const T (ε / 2)) (fun _ ↦ half_pos hε)
    have hbd : ∀ ⦃i j : ℕ⦄, K ≤ i → i ≤ j → dist (u i) (u j) < ε := fun i j hi hij ↦ by
      have hd : dist (u i) (u j) ≤ ε / 2 :=
        (ContinuousMap.dist_le (half_pos hε).le).mpr fun t ↦ (hK hi hij).le t
      linarith
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rcases le_total n m with hnm | hmn
    · rw [dist_comm]; exact hbd hn hnm
    · exact hbd hm hmn
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty e.continuous.continuousOn
    have hm : 0 < e t₀ := he t₀
    obtain ⟨K, hK⟩ := h (e t₀ / 2) (half_pos hm)
    refine ⟨K, fun n m hn hnm ↦ ContinuousMap.lt_def.mpr ?_⟩
    have hd : dist (u n) (u m) < e t₀ / 2 := hK n hn m (hn.trans hnm)
    have hpt : ∀ t, (contMapMMetric T X).dist (u n) (u m) t < e t := fun t ↦ by
      have h2 : e t₀ ≤ e t := ht₀ (mem_univ t)
      rw [contMapMMetric_dist_apply]
      linarith [ContinuousMap.dist_apply_le_dist (f := u n) (g := u m) t]
    exact ⟨fun t ↦ (hpt t).le, t₀, hpt t₀⟩

end CompactNonemptyDomain

/-- On a compact nonempty space `T`, completeness of `contMapMMetric T X` with respect to
`contMapNullSeqFamily T` is equivalent to `CompleteSpace C(T, X)`. -/
theorem contMapMMetric_isComplete_iff (T X : Type*) [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] [MetricSpace X] :
    (contMapMMetric T X).toMDistance.IsComplete (contMapNullSeqFamily T) ↔
      CompleteSpace C(T, X) := by
  rw [MDistance.isComplete_def]
  refine ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (contMapMMetric_isCauchySeq_iff.mpr hu)
    exact ⟨x, contMapMMetric_convergesTo_iff.mp hx⟩
  · have : CompleteSpace C(T, X) := h
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (contMapMMetric_isCauchySeq_iff.mp hu)
    exact ⟨x, contMapMMetric_convergesTo_iff.mpr hx⟩

/-- For any compact nonempty topological space `T` and complete metric space `X`, `C(T, X)`
equipped with `contMapMMetric T X` is complete with respect to `contMapNullSeqFamily T`. -/
theorem contMapMMetric_isComplete (T X : Type*) [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] [MetricSpace X] [CompleteSpace X] :
    (contMapMMetric T X).toMDistance.IsComplete (contMapNullSeqFamily T) :=
  (contMapMMetric_isComplete_iff T X).mpr inferInstance

end ContinuousMapMMetric

/-! ### K-metric, K-normed, and cone metric spaces -/

section KNormedSpaces

/-- A Kantorovich vector-valued norm (`K`-norm) on a real vector space `X` taking values in the
positive cone of a partially ordered real vector space `E`. -/
structure KNorm (X E : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [PartialOrder E] where
  /-- The vector-valued norm `X → E`. -/
  norm : X → E
  /-- Nonnegativity `0 ≤ norm x` for all `x`. -/
  norm_nonneg : ∀ x : X, 0 ≤ norm x
  /-- Point separation `norm x = 0 ↔ x = 0`. -/
  norm_eq_zero_iff : ∀ {x : X}, norm x = 0 ↔ x = 0
  /-- Absolute real homogeneity `norm (a • x) = |a| • norm x`. -/
  norm_smul : ∀ (a : ℝ) (x : X), norm (a • x) = |a| • norm x
  /-- Subadditivity `norm (x + y) ≤ norm x + norm y`. -/
  norm_add_le : ∀ x y : X, norm (x + y) ≤ norm x + norm y

namespace KNorm

variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E] [PartialOrder E]

/-- Two `K`-norms are equal iff they agree on every vector. -/
@[ext]
theorem ext {ν₁ ν₂ : KNorm X E} (h : ∀ x : X, ν₁.norm x = ν₂.norm x) : ν₁ = ν₂ := by
  cases ν₁; cases ν₂; congr; exact funext h

/-- Symmetry under negation `ν.norm (-x) = ν.norm x`. -/
@[simp]
theorem norm_neg (ν : KNorm X E) (x : X) : ν.norm (-x) = ν.norm x := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_smul] using ν.norm_smul (-1) x

/-- Every `K`-norm on `X` induces a translation-invariant `E`-metric `d(x, y) = ν(x - y)`. -/
def toMMetric (ν : KNorm X E) : MMetric X E where
  dist x y := ν.norm (x - y)
  dist_nonneg x y := ν.norm_nonneg (x - y)
  dist_comm x y := by rw [← neg_sub y x, ν.norm_neg]
  dist_eq_zero_iff {x y} := by rw [ν.norm_eq_zero_iff, sub_eq_zero]
  dist_triangle x y z := by
    rw [← sub_add_sub_cancel x y z]
    exact ν.norm_add_le (x - y) (y - z)

@[simp]
theorem toMMetric_dist (ν : KNorm X E) (x y : X) :
    ν.toMMetric.dist x y = ν.norm (x - y) := by rfl

/-- Every `K`-normed space over a partially ordered vector space `E` satisfying
`IsPartiallyOrderedMonoid E` is an `FM`-distance space. -/
theorem isFMSpace [IsPartiallyOrderedMonoid E] (ν : KNorm X E) (N : NullSeqFamily E) :
    ν.toMMetric.toMDistance.IsFMSpace N :=
  ν.toMMetric.isFMSpace N

end KNorm

/-- Canonical `C(T, ℝ)`-valued `K`-norm on `C(T, E)` for a real normed space `E`, assigning to
`x : C(T, E)` the continuous pointwise norm function `t ↦ ‖x t‖`. -/
def contMapKNorm (T E : Type*) [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    KNorm C(T, E) C(T, ℝ) where
  norm x := ⟨fun t ↦ ‖x t‖, x.continuous.norm⟩
  norm_nonneg _ _ := norm_nonneg _
  norm_eq_zero_iff {x} :=
    ⟨fun h ↦ by ext t; exact norm_eq_zero.mp (DFunLike.congr_fun h t),
      fun h ↦ by subst h; ext t; simp⟩
  norm_smul a x := by ext t; exact norm_smul a (x t)
  norm_add_le x y t := norm_add_le (x t) (y t)

@[simp]
theorem contMapKNorm_norm_apply {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : C(T, E)) (t : T) :
    (contMapKNorm T E).norm x t = ‖x t‖ := by rfl

/-- The `C(T, ℝ)`-metric induced by `contMapKNorm T E` coincides with `contMapMMetric T E`. -/
theorem contMapKNorm_toMMetric_eq (T E : Type*) [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (contMapKNorm T E).toMMetric = contMapMMetric T E := by
  ext x y t
  exact (dist_eq_norm (x t) (y t)).symm

end KNormedSpaces

section ConeMetricBridge

open PaperLib

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equipped with `hP.toPartialOrder`, any real normed space `E` with a cone `P`
(`ConeMetric.IsCone P`) forms a partially ordered additive monoid. -/
theorem cone_isPartiallyOrderedMonoid {P : Set E} (hP : ConeMetric.IsCone P) :
    let _ : PartialOrder E := hP.toPartialOrder
    IsPartiallyOrderedMonoid E := by
  let _ : PartialOrder E := hP.toPartialOrder
  refine IsPartiallyOrderedMonoid.of_add_le_add (fun _ _ _ _ h₁ h₂ ↦ hP.coneLe_add_add h₁ h₂) ?_
  obtain ⟨v, hvP, hv0⟩ := hP.exists_ne_zero
  exact ⟨v, ConeMetric.coneLe_zero_left.mpr hvP, hv0.symm⟩

/-- For any solid cone `P` (`(interior P).Nonempty`) in a real normed space `E`, `interior P` is a
valid threshold set (`ValidEpsilonSet E (interior P)`) under `hP.toPartialOrder`. -/
theorem coneInterior_validEpsilonSet {P : Set E} (hP : ConeMetric.IsCone P)
    (hsolid : (interior P).Nonempty) :
    let _ : PartialOrder E := hP.toPartialOrder
    ValidEpsilonSet E (interior P) := by
  let _ : PartialOrder E := hP.toPartialOrder
  refine ⟨hsolid, fun e he ↦ ⟨ConeMetric.coneLe_zero_left.mpr (interior_subset he),
      fun h0 ↦ hP.zero_notMem_interior (h0 ▸ he)⟩, fun x hx hall ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hsolid
    have hmem : ∀ n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1)) • c₀ - x ∈ P := fun n ↦
      hall _ (ConeMetric.smul_mem_interior_of_pos hP hc₀ (by positivity))
    have htend : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) • c₀ - x) atTop (𝓝 (-x)) := by
      simpa only [zero_smul, zero_sub] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const c₀).sub tendsto_const_nhds
    exact hP.eq_zero_of_neg_mem (ConeMetric.coneLe_zero_left.mp hx)
      (hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem))
  · refine ⟨(1 / 2 : ℝ) • e, ConeMetric.smul_mem_interior_of_pos hP he (by positivity), ?_⟩
    have hsum : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • e = e := by rw [← add_smul]; norm_num
    change ConeMetric.coneLe P ((1 / 2 : ℝ) • e + (1 / 2 : ℝ) • e) e
    rw [hsum]
    exact hP.coneLe_refl e

/-- The `E`-null sequence family induced by `interior P` for a solid cone `P` in `E`. -/
def coneNullSeqFamily {P : Set E} (hP : ConeMetric.IsCone P) (hsolid : (interior P).Nonempty) :
    @NullSeqFamily E _ hP.toPartialOrder := by
  let _ : PartialOrder E := hP.toPartialOrder
  have _ : IsPartiallyOrderedMonoid E := cone_isPartiallyOrderedMonoid hP
  exact epsilonNullSeqFamily (coneInterior_validEpsilonSet hP hsolid)

/-- Membership in `coneNullSeqFamily hP hsolid` is equivalent to cone nonnegativity together with
eventual interior domination `ConeMetric.coneLl P (u n) c` for every `c ∈ interior P`. -/
theorem mem_coneNullSeqFamily_iff {P : Set E} (hP : ConeMetric.IsCone P)
    (hsolid : (interior P).Nonempty) {u : ℕ → E} :
    u ∈ coneNullSeqFamily hP hsolid ↔
      (∀ n, ConeMetric.coneLe P 0 (u n)) ∧
        ∀ c ∈ interior P, ∃ K : ℕ, ∀ n ≥ K, ConeMetric.coneLl P (u n) c := by
  let _ : PartialOrder E := hP.toPartialOrder
  have _ : IsPartiallyOrderedMonoid E := cone_isPartiallyOrderedMonoid hP
  change u ∈ epsilonNullSeqFamily (coneInterior_validEpsilonSet hP hsolid) ↔ _
  rw [mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hc ↦ ?_, fun h e he ↦ ?_⟩
  · have hhalf : (1 / 2 : ℝ) • c ∈ interior P :=
      ConeMetric.smul_mem_interior_of_pos hP hc (by positivity)
    obtain ⟨K, hK⟩ := h ((1 / 2 : ℝ) • c) hhalf
    refine ⟨K, fun n hn ↦ ConeMetric.coneLl_iff.mpr ?_⟩
    have hdecomp : c - u n = ((1 / 2 : ℝ) • c - u n) + (1 / 2 : ℝ) • c := by
      have hsum : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c = c := by rw [← add_smul]; norm_num
      calc c - u n = ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c) - u n := by rw [hsum]
        _ = ((1 / 2 : ℝ) • c - u n) + (1 / 2 : ℝ) • c := by abel
    rw [hdecomp]
    exact ConeMetric.add_mem_interior_of_mem_left hP (hK n hn).1 hhalf
  · obtain ⟨K, hK⟩ := h e he
    exact ⟨K, fun n hn ↦ ⟨ConeMetric.coneLl_imp_coneLe (hK n hn),
      fun heq ↦ hP.not_coneLl_self e (heq ▸ hK n hn)⟩⟩

/-- Every Huang–Zhang cone metric `hd : ConeMetric.IsConeMetric P d` over `hP : ConeMetric.IsCone P`
induces an `E`-valued `M`-metric `MMetric X E` under `hP.toPartialOrder`. -/
def coneMMetric {P : Set E} (hP : ConeMetric.IsCone P) {d : X → X → E}
    (hd : ConeMetric.IsConeMetric P d) :
    @MMetric X E _ hP.toPartialOrder :=
  let _ : PartialOrder E := hP.toPartialOrder
  { dist := d
    dist_nonneg := hd.coneLe_zero
    dist_comm := hd.symm
    dist_eq_zero_iff := hd.eq_zero_iff
    dist_triangle := fun x y z ↦ hd.triangle x z y }

/-- Distance evaluation on `coneMMetric hP hd`. -/
theorem coneMMetric_dist {P : Set E} (hP : ConeMetric.IsCone P) {d : X → X → E}
    (hd : ConeMetric.IsConeMetric P d) (x y : X) :
    let _ : PartialOrder E := hP.toPartialOrder
    (coneMMetric hP hd).dist x y = d x y := by rfl

/-- Every cone metric space over a cone `P` in a real normed space `E` is an `FM`-distance space
with respect to any null-sequence family on `(E, ≤_P)` (in particular `coneNullSeqFamily`). -/
theorem coneMMetric_isFMSpace {P : Set E} (hP : ConeMetric.IsCone P) {d : X → X → E}
    (hd : ConeMetric.IsConeMetric P d) (N : @NullSeqFamily E _ hP.toPartialOrder) :
    let _ : PartialOrder E := hP.toPartialOrder
    (coneMMetric hP hd).toMDistance.IsFMSpace N := by
  let _ : PartialOrder E := hP.toPartialOrder
  have _ : IsPartiallyOrderedMonoid E := cone_isPartiallyOrderedMonoid hP
  exact (coneMMetric hP hd).isFMSpace N

/-- Over a solid cone `P`, sequence convergence in `coneMMetric hP hd` with respect to
`coneNullSeqFamily hP hsolid` agrees `1`-to-`1` with `ConeMetric.ConvergesTo P d`. -/
theorem coneMMetric_convergesTo_iff {P : Set E} (hP : ConeMetric.IsCone P)
    (hsolid : (interior P).Nonempty) {d : X → X → E} (hd : ConeMetric.IsConeMetric P d)
    {u : ℕ → X} {x : X} :
    (let _ : PartialOrder E := hP.toPartialOrder;
      (coneMMetric hP hd).toMDistance.ConvergesTo (coneNullSeqFamily hP hsolid) u x) ↔
      ConeMetric.ConvergesTo P d u x := by
  let _ : PartialOrder E := hP.toPartialOrder
  rw [MDistance.convergesTo_def, mem_coneNullSeqFamily_iff hP hsolid, ConeMetric.convergesTo_iff_ge]
  have hdist : ∀ n, (coneMMetric hP hd).dist (u n) x = d (u n) x :=
    fun n ↦ coneMMetric_dist hP hd (u n) x
  simp_rw [hdist]
  have hnonneg : ∀ n, ConeMetric.coneLe P 0 (d (u n) x) := fun n ↦ hd.coneLe_zero (u n) x
  simp only [hnonneg, implies_true, true_and, ConeMetric.coneLl_zero_left]

/-- Over a solid cone `P`, Cauchy sequences in `coneMMetric hP hd` with respect to
`coneNullSeqFamily hP hsolid` agree `1`-to-`1` with `ConeMetric.IsCauchySeq P d`. -/
theorem coneMMetric_isCauchySeq_iff {P : Set E} (hP : ConeMetric.IsCone P)
    (hsolid : (interior P).Nonempty) {d : X → X → E} (hd : ConeMetric.IsConeMetric P d)
    {u : ℕ → X} :
    (let _ : PartialOrder E := hP.toPartialOrder;
      (coneMMetric hP hd).toMDistance.IsCauchySeq (coneNullSeqFamily hP hsolid) u) ↔
      ConeMetric.IsCauchySeq P d u := by
  let _ : PartialOrder E := hP.toPartialOrder
  have _ : IsPartiallyOrderedMonoid E := cone_isPartiallyOrderedMonoid hP
  change (coneMMetric hP hd).toMDistance.IsCauchySeq
      (epsilonNullSeqFamily (coneInterior_validEpsilonSet hP hsolid)) u ↔ _
  rw [MDistance.isCauchySeq_epsilonNullSeqFamily_iff, ConeMetric.isCauchySeq_iff]
  have hdist : ∀ n m, (coneMMetric hP hd).dist (u n) (u m) = d (u n) (u m) :=
    fun n m ↦ coneMMetric_dist hP hd (u n) (u m)
  simp_rw [hdist]
  refine ⟨fun h ε hε ↦ ?_, fun h e he ↦ ?_⟩
  · have hhalf : (1 / 2 : ℝ) • ε ∈ interior P :=
      ConeMetric.smul_mem_interior_of_pos hP (ConeMetric.coneLl_zero_left.mp hε) (by positivity)
    obtain ⟨K, hK⟩ := h ((1 / 2 : ℝ) • ε) hhalf
    refine ⟨K, fun i hi j hj ↦ ConeMetric.coneLl_iff.mpr ?_⟩
    have hle : (1 / 2 : ℝ) • ε - d (u i) (u j) ∈ P := by
      rcases le_total i j with hij | hji
      · exact (hK hi hij).1
      · rw [hd.symm (u i) (u j)]; exact (hK hj hji).1
    have hdecomp : ε - d (u i) (u j) = ((1 / 2 : ℝ) • ε - d (u i) (u j)) + (1 / 2 : ℝ) • ε := by
      have hsum : (1 / 2 : ℝ) • ε + (1 / 2 : ℝ) • ε = ε := by rw [← add_smul]; norm_num
      calc ε - d (u i) (u j) = ((1 / 2 : ℝ) • ε + (1 / 2 : ℝ) • ε) - d (u i) (u j) := by rw [hsum]
        _ = ((1 / 2 : ℝ) • ε - d (u i) (u j)) + (1 / 2 : ℝ) • ε := by abel
    rw [hdecomp]
    exact ConeMetric.add_mem_interior_of_mem_left hP hle hhalf
  · obtain ⟨K, hK⟩ := h e (ConeMetric.coneLl_zero_left.mpr he)
    exact ⟨K, fun n m hn hnm ↦ ⟨ConeMetric.coneLl_imp_coneLe (hK n hn m (hn.trans hnm)),
      fun heq ↦ hP.not_coneLl_self e (heq ▸ hK n hn m (hn.trans hnm))⟩⟩

/-- Over a solid cone `P`, completeness of `coneMMetric hP hd` with respect to
`coneNullSeqFamily hP hsolid` agrees `1`-to-`1` with `ConeMetric.IsComplete P d`. -/
theorem coneMMetric_isComplete_iff {P : Set E} (hP : ConeMetric.IsCone P)
    (hsolid : (interior P).Nonempty) {d : X → X → E} (hd : ConeMetric.IsConeMetric P d) :
    (let _ : PartialOrder E := hP.toPartialOrder;
      (coneMMetric hP hd).toMDistance.IsComplete (coneNullSeqFamily hP hsolid)) ↔
      ConeMetric.IsComplete P d := by
  let _ : PartialOrder E := hP.toPartialOrder
  rw [MDistance.isComplete_def, ConeMetric.isComplete_iff]
  exact forall_congr' fun _ ↦ imp_congr (coneMMetric_isCauchySeq_iff hP hsolid hd)
    (exists_congr fun _ ↦ coneMMetric_convergesTo_iff hP hsolid hd)

end ConeMetricBridge

/-! ### Non-metric FM-distance spaces and separation of Fréchet-Wilson properties -/

section PiecewiseQuadraticDistance

/-- The piecewise linear-quadratic real distance `d(x, y) = |x - y|` if `|x - y| ≤ 1` and
`(x - y)^2` if `|x - y| > 1`. -/
noncomputable def piecewiseQuadDist : MDistance ℝ ℝ where
  dist x y := if |x - y| ≤ 1 then |x - y| else (x - y) ^ 2
  dist_nonneg x y := by split_ifs <;> [exact abs_nonneg (x - y); exact sq_nonneg (x - y)]
  dist_comm x y := by
    have h1 : |x - y| = |y - x| := abs_sub_comm x y
    have h2 : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    simp only [h1, h2]
  dist_eq_zero_iff {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    split_ifs at h
    · exact sub_eq_zero.mp (abs_eq_zero.mp h)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem piecewiseQuadDist_dist_def (x y : ℝ) :
    piecewiseQuadDist.dist x y = if |x - y| ≤ 1 then |x - y| else (x - y) ^ 2 := by rfl

/-- Equivalent closed-form formula `piecewiseQuadDist.dist x y = max |x - y| ((x - y) ^ 2)`. -/
theorem piecewiseQuadDist_dist_eq_max (x y : ℝ) :
    piecewiseQuadDist.dist x y = max |x - y| ((x - y) ^ 2) := by
  rw [piecewiseQuadDist_dist_def, ← sq_abs (x - y)]
  split_ifs with hle
  · exact (max_eq_left (by nlinarith [abs_nonneg (x - y)])).symm
  · push Not at hle
    exact (max_eq_right (by nlinarith)).symm

/-- For `|x - y| ≤ 1`, `piecewiseQuadDist.dist x y` agrees with `|x - y|`. -/
theorem piecewiseQuadDist_dist_of_le_one {x y : ℝ} (h : |x - y| ≤ 1) :
    piecewiseQuadDist.dist x y = |x - y| := by
  rw [piecewiseQuadDist_dist_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd h hnot

/-- For `|x - y| > 1`, `piecewiseQuadDist.dist x y` equals `(x - y) ^ 2`. -/
theorem piecewiseQuadDist_dist_of_gt_one {x y : ℝ} (h : 1 < |x - y|) :
    piecewiseQuadDist.dist x y = (x - y) ^ 2 := by
  rw [piecewiseQuadDist_dist_def, ite_eq_right_iff]
  exact fun hle ↦ absurd hle (not_le.mpr h)

/-- `piecewiseQuadDist` dominates the standard Euclidean metric `|x - y|` everywhere on `ℝ`. -/
theorem abs_sub_le_piecewiseQuadDist (x y : ℝ) : |x - y| ≤ piecewiseQuadDist.dist x y := by
  rw [piecewiseQuadDist_dist_eq_max]; exact le_max_left _ _

/-- Monotonicity of `piecewiseQuadDist.dist · 0` on nonnegative arguments. -/
theorem piecewiseQuadDist_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    piecewiseQuadDist.dist a 0 ≤ piecewiseQuadDist.dist b 0 := by
  have hb : 0 ≤ b := ha.trans hab
  simp only [piecewiseQuadDist_dist_eq_max, sub_zero, abs_of_nonneg ha, abs_of_nonneg hb]
  exact max_le_max hab (pow_le_pow_left₀ ha hab 2)

/-- Joint continuity of `piecewiseQuadDist.dist` on `ℝ × ℝ`. -/
theorem continuous_piecewiseQuadDist :
    Continuous (fun p : ℝ × ℝ ↦ piecewiseQuadDist.dist p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ piecewiseQuadDist.dist p.1 p.2) =
      fun p : ℝ × ℝ ↦ max |p.1 - p.2| ((p.1 - p.2) ^ 2) :=
    funext fun p ↦ piecewiseQuadDist_dist_eq_max p.1 p.2
  rw [heq]
  exact (continuous_fst.sub continuous_snd).abs.max ((continuous_fst.sub continuous_snd).pow 2)

/-- `(ℝ, piecewiseQuadDist)` is an `FM`-distance space with respect to `realNullSeqFamily`. -/
theorem piecewiseQuadDist_isFMSpace : piecewiseQuadDist.IsFMSpace realNullSeqFamily := by
  rw [realNullSeqFamily_eq_epsilon]
  refine piecewiseQuadDist.isFMSpace_of_epsilon_chain realPosEpsilonSet fun e he ↦ ?_
  refine ⟨min e 1, lt_min (he : 0 < e) zero_lt_one, fun m c hm hsum ↦ ?_⟩
  have hstep := (metricMMetric ℝ).orderedSum_step_ge c (a := 0) (b := m) hm
  rw [metricMMetric_dist, Real.dist_eq] at hstep
  have htri : |c 0 - c m| ≤
      orderedSum (fun k ↦ piecewiseQuadDist.dist (c k) (c (k + 1))) 0 (m - 1) :=
    hstep.trans (orderedSum_mono fun k _ _ ↦ by
      rw [metricMMetric_dist, Real.dist_eq]
      exact abs_sub_le_piecewiseQuadDist (c k) (c (k + 1)))
  have hlt : |c 0 - c m| < min e 1 := htri.trans_lt hsum
  rw [piecewiseQuadDist_dist_of_le_one (hlt.le.trans (min_le_right e 1))]
  exact hlt.trans_le (min_le_left e 1)

/-- Convergence in `piecewiseQuadDist` with respect to `realNullSeqFamily` coincides with standard
convergence in `ℝ`. -/
theorem piecewiseQuadDist_convergesTo_iff {u : ℕ → ℝ} {x : ℝ} :
    piecewiseQuadDist.ConvergesTo realNullSeqFamily u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [MDistance.convergesTo_def, mem_realNullSeqFamily_iff]
  simp only [piecewiseQuadDist.dist_nonneg, implies_true, true_and]
  refine ⟨fun h ↦ tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ by simpa only [Real.dist_eq] using abs_sub_le_piecewiseQuadDist (u n) x) h),
    fun h ↦ ?_⟩
  have hcont : Continuous (fun y : ℝ ↦ piecewiseQuadDist.dist y x) :=
    continuous_piecewiseQuadDist.comp (continuous_id.prodMk continuous_const)
  simpa only [Function.comp_def, piecewiseQuadDist.dist_self x] using
    hcont.continuousAt.tendsto.comp h

/-- Cauchy sequences in `piecewiseQuadDist` with respect to `realNullSeqFamily` coincide with
classical Cauchy sequences in `ℝ`. -/
theorem piecewiseQuadDist_isCauchySeq_iff {u : ℕ → ℝ} :
    piecewiseQuadDist.IsCauchySeq realNullSeqFamily u ↔ CauchySeq u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [← metricMMetric_isCauchySeq_iff, MDistance.isCauchySeq_def]
    rw [MDistance.isCauchySeq_def] at hu
    intro a b ha hb hab
    refine realNullSeqFamily.mem_of_le (hu ha hb hab) (fun _ ↦ dist_nonneg) fun k ↦ ?_
    simpa only [metricMMetric_dist, Real.dist_eq] using
      abs_sub_le_piecewiseQuadDist (u (a k)) (u (b k))
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu
    exact (piecewiseQuadDist_convergesTo_iff.mpr hx).isCauchySeq
      piecewiseQuadDist_isFMSpace.hasFrechetWilson

/-- `(ℝ, piecewiseQuadDist)` is complete with respect to `realNullSeqFamily`. -/
theorem piecewiseQuadDist_isComplete : piecewiseQuadDist.IsComplete realNullSeqFamily := by
  rw [MDistance.isComplete_def]
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (piecewiseQuadDist_isCauchySeq_iff.mp hu)
  exact ⟨x, piecewiseQuadDist_convergesTo_iff.mpr hx⟩

/-- `piecewiseQuadDist` violates the triangle inequality on `ℝ` (`0, 1, 2` gives `4 > 1 + 1`). -/
theorem piecewiseQuadDist_not_triangle :
    ∃ x y z : ℝ, ¬ piecewiseQuadDist.dist x z ≤
      piecewiseQuadDist.dist x y + piecewiseQuadDist.dist y z := by
  refine ⟨0, 1, 2, ?_⟩
  rw [piecewiseQuadDist_dist_of_gt_one (by norm_num),
    piecewiseQuadDist_dist_of_le_one (by norm_num),
    piecewiseQuadDist_dist_of_le_one (by norm_num)]
  norm_num

/-- `piecewiseQuadDist` does not arise from any `MMetric ℝ ℝ`. -/
theorem not_exists_mmetric_eq_piecewiseQuadDist :
    ¬ ∃ m : MMetric ℝ ℝ, m.toMDistance = piecewiseQuadDist := by
  rintro ⟨m, hm⟩
  obtain ⟨x, y, z, hnot⟩ := piecewiseQuadDist_not_triangle
  have htri := m.dist_triangle x y z
  change m.toMDistance.dist x z ≤ m.toMDistance.dist x y + m.toMDistance.dist y z at htri
  rw [hm] at htri
  exact hnot htri

end PiecewiseQuadraticDistance

section SquaredDistanceSeparation

/-- The squared Euclidean distance `d(x, y) = (x - y)^2` on `ℝ`. -/
def sqMDistance : MDistance ℝ ℝ where
  dist x y := (x - y) ^ 2
  dist_nonneg x y := sq_nonneg (x - y)
  dist_comm x y := by ring
  dist_eq_zero_iff := by simp [sub_eq_zero]

@[simp]
theorem sqMDistance_dist (x y : ℝ) : sqMDistance.dist x y = (x - y) ^ 2 := by rfl

/-- `(ℝ, sqMDistance)` satisfies the Fréchet-Wilson property with respect to `realNullSeqFamily`
via `(a - b)^2 ≤ 2((a - c)^2 + (c - b)^2)`. -/
theorem sqMDistance_hasFrechetWilson : sqMDistance.HasFrechetWilson realNullSeqFamily := by
  rw [MDistance.hasFrechetWilson_def]
  intro x y z hsum
  refine realNullSeqFamily.mem_of_le (realNullSeqFamily.add_mem hsum hsum)
    (fun n ↦ sq_nonneg (x n - y n)) fun n ↦ ?_
  simp only [sqMDistance_dist]
  nlinarith [sq_nonneg ((x n - z n) - (z n - y n))]

private lemma sum_Icc_inv_telescope (n : ℕ) :
    ∀ d : ℕ, ∑ s ∈ Finset.Icc n (n + d), ((1 : ℝ) / s - 1 / (s + 1)) =
      (1 : ℝ) / n - 1 / (n + d + 1)
  | 0 => by simp
  | d + 1 => by
    rw [Nat.add_succ, Finset.sum_Icc_succ_top (by omega), sum_Icc_inv_telescope n d]
    push_cast
    ring

private lemma inv_sq_succ_le_telescope {s : ℕ} (hs : 1 ≤ s) :
    ((1 : ℝ) / ((s : ℝ) + 1)) ^ 2 ≤ (1 : ℝ) / s - 1 / (s + 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  rw [div_sub_div 1 1 hs_pos.ne' hs1_pos.ne', one_mul, mul_one, add_sub_cancel_left,
    div_pow, one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hs_pos hs1_pos) (by nlinarith)

private lemma harmonicPartialSum_step_isCauchySeries :
    IsCauchySeries realNullSeqFamily
      (fun k ↦ sqMDistance.dist (∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1))
        (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (j + 1))) := by
  have hstep_eq : ∀ k : ℕ,
      sqMDistance.dist (∑ j ∈ Finset.range k, (1 : ℝ) / (j + 1))
        (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (j + 1)) =
        ((1 : ℝ) / ((k : ℝ) + 1)) ^ 2 := fun k ↦ by
    rw [sqMDistance_dist, Finset.sum_range_succ, sub_add_cancel_left, neg_sq]
  simp_rw [hstep_eq]
  rw [realNullSeqFamily_eq_epsilon,
    isCauchySeries_epsilonNullSeqFamily_iff realPosEpsilonSet (fun k ↦ sq_nonneg _)]
  intro e he
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (he : 0 < e)
  refine ⟨K + 1, fun n m hn hnm ↦ ?_⟩
  rw [orderedSum_eq_sum_Icc]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hn1 : 1 ≤ n := by omega
  have hle1 : ∑ s ∈ Finset.Icc n (n + d), ((1 : ℝ) / ((s : ℝ) + 1)) ^ 2 ≤
      (1 : ℝ) / n - 1 / (n + d + 1) := by
    rw [← sum_Icc_inv_telescope n d]
    exact Finset.sum_le_sum fun s hs ↦ inv_sq_succ_le_telescope (hn1.trans (Finset.mem_Icc.mp hs).1)
  have hpos_end : 0 < (1 : ℝ) / ((n : ℝ) + d + 1) := by positivity
  have hn_le : (1 : ℝ) / n ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
  linarith

private lemma harmonicPartialSum_two_mul_sub_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ (∑ j ∈ Finset.range (2 * n), (1 : ℝ) / (j + 1)) -
      (∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)) := by
  rw [(Finset.sum_Ico_eq_sub _ (by omega)).symm]
  have hlow : ∑ _j ∈ Finset.Ico n (2 * n), (1 : ℝ) / (2 * n) ≤
      ∑ j ∈ Finset.Ico n (2 * n), (1 : ℝ) / (j + 1) :=
    Finset.sum_le_sum fun j hj ↦ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (Finset.mem_Ico.mp hj).2)
  rw [Finset.sum_const, Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul] at hlow
  have hval : (n : ℝ) * ((1 : ℝ) / (2 * n)) = 1 / 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rwa [hval] at hlow

/-- `(ℝ, sqMDistance)` does NOT satisfy the strong Fréchet-Wilson (`FM`-space) property with
respect to `realNullSeqFamily`, witnessed by harmonic partial sums
`x n = ∑ k ∈ Finset.range n, 1 / (k + 1)`. -/
theorem not_sqMDistance_isFMSpace : ¬ sqMDistance.IsFMSpace realNullSeqFamily := by
  intro hFM
  let u : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)
  have hcauchy : sqMDistance.IsCauchySeq realNullSeqFamily u :=
    hFM.isCauchySeq_of_isCauchySeries_step harmonicPartialSum_step_isCauchySeries
  rw [MDistance.isCauchySeq_def] at hcauchy
  have ha : StrictMono (fun k : ℕ ↦ k + 1) := fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hb : StrictMono (fun k : ℕ ↦ 2 * (k + 1)) := fun _ _ h ↦ by dsimp only; omega
  have hmem := hcauchy ha hb (fun _ ↦ by omega)
  rw [mem_realNullSeqFamily_iff] at hmem
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hmem.2) (1 / 4) (by norm_num)
  have hlt : |sqMDistance.dist (u (K + 1)) (u (2 * (K + 1)))| < 1 / 4 := by
    simpa only [Real.dist_eq, sub_zero] using hK K le_rfl
  have hdiff : (1 / 2 : ℝ) ≤ u (2 * (K + 1)) - u (K + 1) :=
    harmonicPartialSum_two_mul_sub_ge (by omega)
  have hge : (1 / 4 : ℝ) ≤ sqMDistance.dist (u (K + 1)) (u (2 * (K + 1))) := by
    rw [sqMDistance.dist_comm, sqMDistance_dist]; nlinarith
  rw [abs_of_nonneg (sqMDistance.dist_nonneg _ _)] at hlt
  linarith

/-- The Fréchet-Wilson property does not imply the strong Fréchet-Wilson (`FM`-space) property. -/
theorem exists_hasFrechetWilson_not_isFMSpace :
    ∃ d : MDistance ℝ ℝ,
      d.HasFrechetWilson realNullSeqFamily ∧ ¬ d.IsFMSpace realNullSeqFamily :=
  ⟨sqMDistance, sqMDistance_hasFrechetWilson, not_sqMDistance_isFMSpace⟩

end SquaredDistanceSeparation

section ContMapPiecewiseMDistance

/-- The `C(T, ℝ)`-valued `M`-distance on `C(T, X)` obtained by composing the pointwise metric on
`X` with `piecewiseQuadDist`: `d(x, y)(t) = piecewiseQuadDist.dist (dist (x t) (y t)) 0`. -/
noncomputable def contMapPiecewiseMDistance (T X : Type*) [TopologicalSpace T] [MetricSpace X] :
    MDistance C(T, X) C(T, ℝ) where
  dist x y :=
    ⟨fun t ↦ piecewiseQuadDist.dist (dist (x t) (y t)) 0,
      continuous_piecewiseQuadDist.comp ((x.continuous.dist y.continuous).prodMk continuous_const)⟩
  dist_nonneg x y t := piecewiseQuadDist.dist_nonneg (dist (x t) (y t)) 0
  dist_comm x y := by
    ext t
    change piecewiseQuadDist.dist (dist (x t) (y t)) 0 =
      piecewiseQuadDist.dist (dist (y t) (x t)) 0
    rw [dist_comm]
  dist_eq_zero_iff {x y} :=
    ⟨fun h ↦ by
      ext t
      exact dist_eq_zero.mp (piecewiseQuadDist.dist_eq_zero.mp (DFunLike.congr_fun h t)),
      fun h ↦ by
      subst h; ext t
      change piecewiseQuadDist.dist (dist (x t) (x t)) 0 = 0
      rw [dist_self, piecewiseQuadDist.dist_self]⟩

@[simp]
theorem contMapPiecewiseMDistance_dist_apply {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    (x y : C(T, X)) (t : T) :
    (contMapPiecewiseMDistance T X).dist x y t =
      piecewiseQuadDist.dist (dist (x t) (y t)) 0 := by rfl

/-- Pointwise dominance `(contMapMMetric T X).dist x y ≤ (contMapPiecewiseMDistance T X).dist x y`
in `C(T, ℝ)`. -/
theorem contMapMMetric_dist_le_contMapPiecewiseMDistance {T X : Type*} [TopologicalSpace T]
    [MetricSpace X] (x y : C(T, X)) :
    (contMapMMetric T X).dist x y ≤ (contMapPiecewiseMDistance T X).dist x y :=
  ContinuousMap.le_def.mpr fun t ↦ by
    rw [contMapMMetric_dist_apply, contMapPiecewiseMDistance_dist_apply]
    simpa only [sub_zero, abs_of_nonneg dist_nonneg] using
      abs_sub_le_piecewiseQuadDist (dist (x t) (y t)) 0

/-- For any compact nonempty topological space `T` and metric space `X` (in particular any
`L`-space `X` on a compact metric space `T`), `contMapPiecewiseMDistance T X` is an `FM`-distance
space with respect to `contMapNullSeqFamily T`. -/
theorem contMapPiecewiseMDistance_isFMSpace (T X : Type*) [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] [MetricSpace X] :
    (contMapPiecewiseMDistance T X).IsFMSpace (contMapNullSeqFamily T) := by
  rw [contMapNullSeqFamily_eq_epsilon]
  refine (contMapPiecewiseMDistance T X).isFMSpace_of_epsilon_chain (contMapPosEpsilonSet T)
    fun e he ↦ ?_
  let δ : C(T, ℝ) := ⟨fun t ↦ min (e t / 2) 1, (e.continuous.div_const 2).min continuous_const⟩
  refine ⟨δ, fun t ↦ lt_min (half_pos (he t)) zero_lt_one,
    fun m c hm hsum ↦ ContinuousMap.lt_def.mpr ?_⟩
  have hle_δ := hsum.le
  have hpt : ∀ t : T, (contMapPiecewiseMDistance T X).dist (c 0) (c m) t < e t := fun t ↦ by
    have htri := (contMapMMetric T X).orderedSum_step_ge c (a := 0) (b := m) hm
    have hmono : orderedSum (fun k ↦ (contMapMMetric T X).dist (c k) (c (k + 1))) 0 (m - 1) ≤
        orderedSum (fun k ↦ (contMapPiecewiseMDistance T X).dist (c k) (c (k + 1))) 0 (m - 1) :=
      orderedSum_mono fun k _ _ ↦
        contMapMMetric_dist_le_contMapPiecewiseMDistance (c k) (c (k + 1))
    have hdist_le : dist (c 0 t) (c m t) ≤ min (e t / 2) 1 := ((htri.trans hmono).trans hle_δ) t
    have hle1 : |dist (c 0 t) (c m t) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg dist_nonneg]; exact hdist_le.trans (min_le_right _ _)
    rw [contMapPiecewiseMDistance_dist_apply, piecewiseQuadDist_dist_of_le_one hle1,
      sub_zero, abs_of_nonneg dist_nonneg]
    exact (hdist_le.trans (min_le_left _ _)).trans_lt (half_lt_self (he t))
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact ⟨fun t ↦ (hpt t).le, t₀, hpt t₀⟩

/-- On a compact nonempty space `T`, convergence in `contMapPiecewiseMDistance T X` with respect to
`contMapNullSeqFamily T` coincides with uniform convergence in `C(T, X)`. -/
theorem contMapPiecewiseMDistance_convergesTo_iff {T X : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] [MetricSpace X] {u : ℕ → C(T, X)} {x : C(T, X)} :
    (contMapPiecewiseMDistance T X).ConvergesTo (contMapNullSeqFamily T) u x ↔
      Tendsto u atTop (𝓝 x) := by
  rw [← contMapMMetric_convergesTo_iff]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [MDistance.convergesTo_def] at hu ⊢
    exact (contMapNullSeqFamily T).mem_of_le hu
      (fun n ↦ (contMapMMetric T X).dist_nonneg (u n) x)
      (fun n ↦ contMapMMetric_dist_le_contMapPiecewiseMDistance (u n) x)
  · obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (contMapMMetric_convergesTo_iff.mp hu)) 1 zero_lt_one
    rw [MDistance.convergesTo_def] at hu ⊢
    refine (contMapNullSeqFamily T).mem_of_eventuallyEq hu
      (fun n ↦ (contMapPiecewiseMDistance T X).dist_nonneg (u n) x)
      (eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩)
    ext t
    have hle1 : |dist (u n t) (x t) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg dist_nonneg]
      exact (ContinuousMap.dist_apply_le_dist t).trans (hK n hn).le
    rw [contMapPiecewiseMDistance_dist_apply, piecewiseQuadDist_dist_of_le_one hle1,
      sub_zero, abs_of_nonneg dist_nonneg, contMapMMetric_dist_apply]

/-- On a compact nonempty space `T`, Cauchy sequences in `contMapPiecewiseMDistance T X` with
respect to `contMapNullSeqFamily T` coincide with uniform Cauchy sequences in `C(T, X)`. -/
theorem contMapPiecewiseMDistance_isCauchySeq_iff {T X : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] [MetricSpace X] {u : ℕ → C(T, X)} :
    (contMapPiecewiseMDistance T X).IsCauchySeq (contMapNullSeqFamily T) u ↔ CauchySeq u := by
  rw [← contMapMMetric_isCauchySeq_iff]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [MDistance.isCauchySeq_def] at hu ⊢
    exact fun a b ha hb hab ↦ (contMapNullSeqFamily T).mem_of_le (hu ha hb hab)
      (fun k ↦ (contMapMMetric T X).dist_nonneg (u (a k)) (u (b k)))
      (fun k ↦ contMapMMetric_dist_le_contMapPiecewiseMDistance (u (a k)) (u (b k)))
  · obtain ⟨K, hK⟩ := (Metric.cauchySeq_iff.mp (contMapMMetric_isCauchySeq_iff.mp hu)) 1 zero_lt_one
    rw [MDistance.isCauchySeq_def] at hu ⊢
    intro a b ha hb hab
    refine (contMapNullSeqFamily T).mem_of_eventuallyEq (hu ha hb hab)
      (fun k ↦ (contMapPiecewiseMDistance T X).dist_nonneg (u (a k)) (u (b k)))
      (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
    ext t
    have hka : K ≤ a k := hk.trans (ha.id_le k)
    have hle1 : |dist (u (a k) t) (u (b k) t) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg dist_nonneg]
      exact (ContinuousMap.dist_apply_le_dist t).trans
        (hK (a k) hka (b k) (hka.trans (hab k).le)).le
    rw [contMapPiecewiseMDistance_dist_apply, piecewiseQuadDist_dist_of_le_one hle1,
      sub_zero, abs_of_nonneg dist_nonneg, contMapMMetric_dist_apply]

/-- For any compact nonempty topological space `T` and complete metric space `X`,
`contMapPiecewiseMDistance T X` is complete with respect to `contMapNullSeqFamily T`. -/
theorem contMapPiecewiseMDistance_isComplete (T X : Type*) [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] [MetricSpace X] [CompleteSpace X] :
    (contMapPiecewiseMDistance T X).IsComplete (contMapNullSeqFamily T) := by
  rw [MDistance.isComplete_def]
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (contMapPiecewiseMDistance_isCauchySeq_iff.mp hu)
  exact ⟨x, contMapPiecewiseMDistance_convergesTo_iff.mpr hx⟩

/-- When `T` is nonempty and `X` is a nontrivial `L`-space, `contMapPiecewiseMDistance T X` fails
the triangle inequality on `C(T, X)` along a non-degenerate scalar ray `0, r • v, (2 * r) • v`. -/
theorem contMapPiecewiseMDistance_not_triangle (T X : Type*) [TopologicalSpace T] [Nonempty T]
    [MetricSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X] [Nontrivial X] :
    ∃ x y z : C(T, X), ¬ (contMapPiecewiseMDistance T X).dist x z ≤
      (contMapPiecewiseMDistance T X).dist x y + (contMapPiecewiseMDistance T X).dist y z := by
  obtain ⟨v, hv⟩ : ∃ v : X, v ≠ 0 := exists_ne 0
  have hv_pos : 0 < dist v 0 := dist_pos.mpr hv
  let r : ℝ := (dist v 0)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hv_pos
  let x : C(T, X) := ContinuousMap.const T 0
  let y : C(T, X) := ContinuousMap.const T (r • v)
  let z : C(T, X) := ContinuousMap.const T ((2 * r) • v)
  refine ⟨x, y, z, fun htri ↦ ?_⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hle := ContinuousMap.le_def.mp htri t₀
  have hxz_dist : dist (x t₀) (z t₀) = 2 := by
    change dist 0 ((2 * r) • v) = 2
    rw [dist_comm, IsLSpace.dist_smul_zero, abs_of_pos (by positivity), mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', mul_one]
  have hxy_dist : dist (x t₀) (y t₀) = 1 := by
    change dist 0 (r • v) = 1
    rw [dist_comm, IsLSpace.dist_smul_zero, abs_of_pos hr_pos, inv_mul_cancel₀ hv_pos.ne']
  have hyz_dist : dist (y t₀) (z t₀) ≤ 1 := by
    change dist (r • v) ((2 * r) • v) ≤ 1
    have hsub := IsLSpace.dist_smul_sub_le_of_nonneg (a := r) (b := 2 * r)
      hr_pos.le (by positivity) v
    have habs : |r - 2 * r| * dist v 0 = 1 := by
      rw [show r - 2 * r = -r by ring, abs_neg, abs_of_pos hr_pos, inv_mul_cancel₀ hv_pos.ne']
    rwa [habs] at hsub
  have hxz_val : (contMapPiecewiseMDistance T X).dist x z t₀ = 4 := by
    rw [contMapPiecewiseMDistance_dist_apply, hxz_dist,
      piecewiseQuadDist_dist_of_gt_one (by norm_num)]; norm_num
  have hxy_val : (contMapPiecewiseMDistance T X).dist x y t₀ = 1 := by
    rw [contMapPiecewiseMDistance_dist_apply, hxy_dist,
      piecewiseQuadDist_dist_of_le_one (by norm_num)]; norm_num
  have hyz_val : (contMapPiecewiseMDistance T X).dist y z t₀ ≤ 1 := by
    rw [contMapPiecewiseMDistance_dist_apply]
    have h1 : piecewiseQuadDist.dist 1 0 = 1 := by
      rw [piecewiseQuadDist_dist_of_le_one (by norm_num)]; norm_num
    linarith [piecewiseQuadDist_mono_nonneg dist_nonneg hyz_dist]
  rw [ContinuousMap.add_apply, hxz_val, hxy_val] at hle
  linarith

end ContMapPiecewiseMDistance

/-! ### Cartesian products of FM-distance spaces -/

section OrderedSumProduct

private lemma term_le_orderedSum {M : Type*} [AddMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] (u : ℕ → M) (a j b : ℕ)
    (haj : a ≤ j) (hjb : j ≤ b) (hu : ∀ k, a ≤ k → k ≤ b → 0 ≤ u k) :
    u j ≤ orderedSum u a b := by
  have htail : u j ≤ orderedSum u j b := by
    rcases eq_or_lt_of_le hjb with rfl | _
    · rw [orderedSum_self]
    · rw [orderedSum_succ_left u hjb]
      exact le_add_of_nonneg_right (orderedSum_nonneg fun k _ hk2 ↦ hu k (by omega) hk2)
  rcases eq_or_lt_of_le haj with rfl | _
  · exact htail
  · have hsplit := orderedSum_split u (a := a) (m := j - 1) (b := b) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at hsplit
    rw [hsplit]
    exact htail.trans (le_add_of_nonneg_left
      (orderedSum_nonneg fun k hk1 _ ↦ hu k hk1 (by omega)))

/-- The ordered-sum Cartesian product distance `d^Σ` on `Fin m → X` (`[NeZero m]`), defined via
`orderedSum` over arbitrary (not necessarily commutative) partially ordered monoids `M`. -/
def prodSumMDistance (m : ℕ) [NeZero m] {X M : Type*} [AddMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] (d : MDistance X M) : MDistance (Fin m → X) M where
  dist x y := orderedSum (fun k ↦ if hk : k < m then d.dist (x ⟨k, hk⟩) (y ⟨k, hk⟩) else 0)
    0 (m - 1)
  dist_nonneg x y := orderedSum_nonneg fun k _ _ ↦ by
    split_ifs with hk <;> [exact d.dist_nonneg (x ⟨k, hk⟩) (y ⟨k, hk⟩); exact le_rfl]
  dist_comm x y := orderedSum_congr fun k _ _ ↦ by
    split_ifs with hk <;> [exact d.dist_comm (x ⟨k, hk⟩) (y ⟨k, hk⟩); rfl]
  dist_eq_zero_iff {x y} := by
    have hm : 0 < m := NeZero.pos m
    refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
    · ext ⟨i, hi⟩
      have hle := term_le_orderedSum
        (fun k ↦ if hk : k < m then d.dist (x ⟨k, hk⟩) (y ⟨k, hk⟩) else 0)
        0 i (m - 1) (Nat.zero_le i) (by omega) fun k _ _ ↦ by
          split_ifs with hk <;> [exact d.dist_nonneg (x ⟨k, hk⟩) (y ⟨k, hk⟩); exact le_rfl]
      simp only [hi, ↓reduceDIte, h0] at hle
      exact d.dist_eq_zero.mp (le_antisymm hle (d.dist_nonneg (x ⟨i, hi⟩) (y ⟨i, hi⟩)))
    · subst h
      have hzero : ∀ b : ℕ, orderedSum (fun _ ↦ (0 : M)) 0 b = 0 := by
        intro b; induction b with
        | zero => simp
        | succ b ih => rw [orderedSum_succ_right _ (by omega), ih, add_zero]
      exact (orderedSum_congr fun k _ _ ↦ by split_ifs <;> simp).trans (hzero (m - 1))

theorem prodSumMDistance_dist_def (m : ℕ) [NeZero m] {X M : Type*} [AddMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] (d : MDistance X M) (x y : Fin m → X) :
    (prodSumMDistance m d).dist x y =
      orderedSum (fun k ↦ if hk : k < m then d.dist (x ⟨k, hk⟩) (y ⟨k, hk⟩) else 0)
        0 (m - 1) := by rfl

/-- When `M` is commutative, `(prodSumMDistance m d).dist x y = ∑ i : Fin m, d.dist (x i) (y i)`. -/
@[simp]
theorem prodSumMDistance_dist_eq_sum (m : ℕ) [NeZero m] {X M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsPartiallyOrderedMonoid M] (d : MDistance X M) (x y : Fin m → X) :
    (prodSumMDistance m d).dist x y = ∑ i : Fin m, d.dist (x i) (y i) := by
  have hm : 0 < m := NeZero.pos m
  rw [prodSumMDistance_dist_def, orderedSum_eq_sum_Icc]
  symm
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ (i : ℕ))
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le i.1, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ by simp [i.isLt])

/-- Each coordinate distance `d.dist (x i) (y i)` is bounded above by
`(prodSumMDistance m d).dist x y`. -/
theorem le_prodSumMDistance_dist {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] (d : MDistance X M) (x y : Fin m → X) (i : Fin m) :
    d.dist (x i) (y i) ≤ (prodSumMDistance m d).dist x y := by
  rw [prodSumMDistance_dist_def]
  have hle := term_le_orderedSum
    (fun k ↦ if hk : k < m then d.dist (x ⟨k, hk⟩) (y ⟨k, hk⟩) else 0)
    0 i.1 (m - 1) (Nat.zero_le i.1) (by have := i.isLt; omega) fun k _ _ ↦ by
      split_ifs with hk <;> [exact d.dist_nonneg (x ⟨k, hk⟩) (y ⟨k, hk⟩); exact le_rfl]
  simpa only [i.isLt, ↓reduceDIte, Fin.eta] using hle

/-- If `(X, d)` is an `FM`-distance space over a (not necessarily commutative) partially ordered
monoid `M`, then `(Fin m → X, prodSumMDistance m d)` is also an `FM`-distance space. -/
theorem prodSumMDistance_isFMSpace {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M] [PartialOrder M]
    [IsPartiallyOrderedMonoid M] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsFMSpace N) :
    (prodSumMDistance m d).IsFMSpace N := by
  rw [MDistance.isFMSpace_def] at hd ⊢
  intro u a b ha hb hab hstep
  simp_rw [prodSumMDistance_dist_def]
  refine N.orderedSum_mem 0 (m - 1) fun j _ _ ↦ ?_
  by_cases hj : j < m
  · simp only [hj, ↓reduceDIte]
    exact hd (fun s ↦ u s ⟨j, hj⟩) ha hb hab (N.mem_of_le hstep
      (fun _ ↦ orderedSum_nonneg fun s _ _ ↦ d.dist_nonneg (u s ⟨j, hj⟩) (u (s + 1) ⟨j, hj⟩))
      (fun k ↦ orderedSum_mono fun s _ _ ↦ le_prodSumMDistance_dist d (u s) (u (s + 1)) ⟨j, hj⟩))
  · simpa only [hj, ↓reduceDIte] using N.zero_fun_mem

/-- Convergence in `prodSumMDistance m d` is equivalent to coordinatewise convergence in `d`. -/
theorem prodSumMDistance_convergesTo_iff {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [PartialOrder M] [IsPartiallyOrderedMonoid M] {d : MDistance X M} {N : NullSeqFamily M}
    {u : ℕ → Fin m → X} {x : Fin m → X} :
    (prodSumMDistance m d).ConvergesTo N u x ↔
      ∀ i : Fin m, d.ConvergesTo N (fun n ↦ u n i) (x i) := by
  simp only [MDistance.convergesTo_def]
  refine ⟨fun hu i ↦ N.mem_of_le hu (fun n ↦ d.dist_nonneg (u n i) (x i))
    (fun n ↦ le_prodSumMDistance_dist d (u n) x i), fun hu ↦ ?_⟩
  simp_rw [prodSumMDistance_dist_def]
  exact N.orderedSum_mem 0 (m - 1) fun j _ _ ↦ by
    by_cases hj : j < m
    · simpa only [hj, ↓reduceDIte] using hu ⟨j, hj⟩
    · simpa only [hj, ↓reduceDIte] using N.zero_fun_mem

/-- Cauchyness in `prodSumMDistance m d` is equivalent to coordinatewise Cauchyness in `d`. -/
theorem prodSumMDistance_isCauchySeq_iff {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [PartialOrder M] [IsPartiallyOrderedMonoid M] {d : MDistance X M} {N : NullSeqFamily M}
    {u : ℕ → Fin m → X} :
    (prodSumMDistance m d).IsCauchySeq N u ↔
      ∀ i : Fin m, d.IsCauchySeq N (fun n ↦ u n i) := by
  simp only [MDistance.isCauchySeq_def]
  refine ⟨fun hu i a b ha hb hab ↦ N.mem_of_le (hu ha hb hab)
    (fun k ↦ d.dist_nonneg (u (a k) i) (u (b k) i))
    (fun k ↦ le_prodSumMDistance_dist d (u (a k)) (u (b k)) i), fun hu _ _ ha hb hab ↦ ?_⟩
  simp_rw [prodSumMDistance_dist_def]
  exact N.orderedSum_mem 0 (m - 1) fun j _ _ ↦ by
    by_cases hj : j < m
    · simpa only [hj, ↓reduceDIte] using hu ⟨j, hj⟩ ha hb hab
    · simpa only [hj, ↓reduceDIte] using N.zero_fun_mem

/-- If `(X, d)` is complete with respect to `N`, then `(Fin m → X, prodSumMDistance m d)` is also
complete with respect to `N`. -/
theorem prodSumMDistance_isComplete {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [PartialOrder M] [IsPartiallyOrderedMonoid M] {d : MDistance X M} {N : NullSeqFamily M}
    (hd : d.IsComplete N) :
    (prodSumMDistance m d).IsComplete N := by
  rw [MDistance.isComplete_def] at hd ⊢
  intro u hu
  classical
  have hcoord := prodSumMDistance_isCauchySeq_iff.mp hu
  exact ⟨fun i ↦ Classical.choose (hd (hcoord i)),
    prodSumMDistance_convergesTo_iff.mpr fun i ↦ Classical.choose_spec (hd (hcoord i))⟩

end OrderedSumProduct

section SupProduct

private lemma finset_sup'_mem_nullSeqFamily {ι M : Type*} [AddMonoid M] [SemilatticeSup M]
    {N : NullSeqFamily M} (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → ℕ → M} (hf : ∀ i ∈ s, f i ∈ N) :
    (fun n ↦ s.sup' hs (fun i ↦ f i n)) ∈ N := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i s his hs ih =>
    have hstep : (fun n ↦ (Finset.cons i s his).sup' (Finset.cons_nonempty his) (fun j ↦ f j n)) =
        fun n ↦ f i n ⊔ s.sup' hs (fun j ↦ f j n) :=
      funext fun n ↦ Finset.sup'_cons hs (f := fun j ↦ f j n)
    rw [hstep]
    exact hsup (hf i (Finset.mem_cons_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- The finite-supremum Cartesian product distance `d^∨` on `Fin m → X` (`[NeZero m]`) over a
partially ordered monoid `M` with binary suprema (`SemilatticeSup M`). -/
def prodSupMDistance (m : ℕ) [NeZero m] {X M : Type*} [AddMonoid M] [SemilatticeSup M]
    (d : MDistance X M) : MDistance (Fin m → X) M where
  dist x y := Finset.univ.sup' Finset.univ_nonempty fun i ↦ d.dist (x i) (y i)
  dist_nonneg x y :=
    let i₀ : Fin m := ⟨0, NeZero.pos m⟩
    (d.dist_nonneg (x i₀) (y i₀)).trans
      (Finset.le_sup' (fun i ↦ d.dist (x i) (y i)) (Finset.mem_univ i₀))
  dist_comm x y :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ d.dist_comm (x i) (y i)
  dist_eq_zero_iff {x y} :=
    ⟨fun h0 ↦ by
      ext i
      have hle := Finset.le_sup' (fun j ↦ d.dist (x j) (y j)) (Finset.mem_univ i)
      rw [h0] at hle
      exact d.dist_eq_zero.mp (le_antisymm hle (d.dist_nonneg (x i) (y i))),
      fun h ↦ by
      subst h; exact Finset.sup'_eq_of_forall Finset.univ_nonempty _ fun i _ ↦ d.dist_self (x i)⟩

@[simp]
theorem prodSupMDistance_dist (m : ℕ) [NeZero m] {X M : Type*} [AddMonoid M] [SemilatticeSup M]
    (d : MDistance X M) (x y : Fin m → X) :
    (prodSupMDistance m d).dist x y =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ d.dist (x i) (y i) := by rfl

/-- Each coordinate distance `d.dist (x i) (y i)` is bounded above by
`(prodSupMDistance m d).dist x y`. -/
theorem le_prodSupMDistance_dist {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M] [SemilatticeSup M]
    (d : MDistance X M) (x y : Fin m → X) (i : Fin m) :
    d.dist (x i) (y i) ≤ (prodSupMDistance m d).dist x y := by
  rw [prodSupMDistance_dist]
  exact Finset.le_sup' (fun j ↦ d.dist (x j) (y j)) (Finset.mem_univ i)

/-- Under binary supremum closure of `N`, `(Fin m → X, prodSupMDistance m d)` is an `FM`-distance
space whenever `(X, d)` is an `FM`-distance space. -/
theorem prodSupMDistance_isFMSpace {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [SemilatticeSup M] [IsPartiallyOrderedMonoid M] {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    (hd : d.IsFMSpace N) :
    (prodSupMDistance m d).IsFMSpace N := by
  rw [MDistance.isFMSpace_def] at hd ⊢
  intro u a b ha hb hab hstep
  simp_rw [prodSupMDistance_dist]
  refine finset_sup'_mem_nullSeqFamily hsup Finset.univ_nonempty fun i _ ↦
    hd (fun s ↦ u s i) ha hb hab (N.mem_of_le hstep
      (fun _ ↦ orderedSum_nonneg fun s _ _ ↦ d.dist_nonneg (u s i) (u (s + 1) i))
      (fun k ↦ orderedSum_mono fun s _ _ ↦ le_prodSupMDistance_dist d (u s) (u (s + 1)) i))

/-- Under binary supremum closure of `N`, convergence in `prodSupMDistance m d` is equivalent to
coordinatewise convergence in `d`. -/
theorem prodSupMDistance_convergesTo_iff {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [SemilatticeSup M] {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    {u : ℕ → Fin m → X} {x : Fin m → X} :
    (prodSupMDistance m d).ConvergesTo N u x ↔
      ∀ i : Fin m, d.ConvergesTo N (fun n ↦ u n i) (x i) := by
  simp only [MDistance.convergesTo_def]
  refine ⟨fun hu i ↦ N.mem_of_le hu (fun n ↦ d.dist_nonneg (u n i) (x i))
    (fun n ↦ le_prodSupMDistance_dist d (u n) x i), fun hu ↦ ?_⟩
  simp_rw [prodSupMDistance_dist]
  exact finset_sup'_mem_nullSeqFamily hsup Finset.univ_nonempty fun i _ ↦ hu i

/-- Under binary supremum closure of `N`, Cauchyness in `prodSupMDistance m d` is equivalent to
coordinatewise Cauchyness in `d`. -/
theorem prodSupMDistance_isCauchySeq_iff {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [SemilatticeSup M] {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    {u : ℕ → Fin m → X} :
    (prodSupMDistance m d).IsCauchySeq N u ↔
      ∀ i : Fin m, d.IsCauchySeq N (fun n ↦ u n i) := by
  simp only [MDistance.isCauchySeq_def]
  refine ⟨fun hu i a b ha hb hab ↦ N.mem_of_le (hu ha hb hab)
    (fun k ↦ d.dist_nonneg (u (a k) i) (u (b k) i))
    (fun k ↦ le_prodSupMDistance_dist d (u (a k)) (u (b k)) i), fun hu _ _ ha hb hab ↦ ?_⟩
  simp_rw [prodSupMDistance_dist]
  exact finset_sup'_mem_nullSeqFamily hsup Finset.univ_nonempty fun i _ ↦ hu i ha hb hab

/-- Under binary supremum closure of `N`, completeness of `(X, d)` implies completeness of
`(Fin m → X, prodSupMDistance m d)`. -/
theorem prodSupMDistance_isComplete {m : ℕ} [NeZero m] {X M : Type*} [AddMonoid M]
    [SemilatticeSup M] {d : MDistance X M} {N : NullSeqFamily M}
    (hsup : ∀ ⦃u v : ℕ → M⦄, u ∈ N → v ∈ N → (fun n ↦ u n ⊔ v n) ∈ N)
    (hd : d.IsComplete N) :
    (prodSupMDistance m d).IsComplete N := by
  rw [MDistance.isComplete_def] at hd ⊢
  intro u hu
  classical
  have hcoord := (prodSupMDistance_isCauchySeq_iff hsup).mp hu
  exact ⟨fun i ↦ Classical.choose (hd (hcoord i)),
    (prodSupMDistance_convergesTo_iff hsup).mpr fun i ↦ Classical.choose_spec (hd (hcoord i))⟩

end SupProduct

section CoordProduct

/-- Coordinatewise family `N(M^m)` of null sequences in `Fin m → M`: membership holds iff every
coordinate `(fun n ↦ u n i)` belongs to `N`. -/
def prodCoordNullSeqFamily (m : ℕ) {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) : NullSeqFamily (Fin m → M) where
  carrier := {u : ℕ → Fin m → M | ∀ i : Fin m, (fun n ↦ u n i) ∈ N}
  nonneg_of_mem' _ hu n i := N.nonneg (hu i) n
  zero_mem' _ := N.zero_fun_mem
  eq_zero_of_const_mem' _ hx hu := funext fun i ↦ N.eq_zero_of_const_mem' (hx i) (hu i)
  add_mem' _ _ hu hv i := N.add_mem (hu i) (hv i)
  mem_of_le' _ _ hu hv0 hvu i := N.mem_of_le (hu i) (fun n ↦ hv0 n i) (fun n ↦ hvu n i)
  mem_of_eventuallyEq' _ _ hu hv0 hev i :=
    N.mem_of_eventuallyEq (hu i) (fun n ↦ hv0 n i) (hev.mono fun _ hn ↦ congr_fun hn i)
  prepend_mem' u hu x hx i := by
    have heq : (fun n ↦ (if n = 0 then x else u (n - 1)) i) =
        fun n ↦ if n = 0 then x i else u (n - 1) i :=
      funext fun n ↦ apply_ite (fun f : Fin m → M ↦ f i) (n = 0) x (u (n - 1))
    rw [heq]; exact N.prepend_one_mem (hu i) (hx i)
  subseq_mem' _ hu _ hφ i := N.subseq_mem (hu i) hφ

@[simp]
theorem mem_prodCoordNullSeqFamily_iff {m : ℕ} {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) {u : ℕ → Fin m → M} :
    u ∈ prodCoordNullSeqFamily m N ↔ ∀ i : Fin m, (fun n ↦ u n i) ∈ N := by rfl

/-- Evaluation of `orderedSum` on a function space commutes with coordinate projection. -/
@[simp]
theorem orderedSum_pi_apply {ι M : Type*} [AddMonoid M] (u : ℕ → ι → M) (a b : ℕ) (i : ι) :
    orderedSum u a b i = orderedSum (fun s ↦ u s i) a b := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, orderedSum_succ_right u (by omega),
        orderedSum_succ_right (fun s ↦ u s i) (by omega), Pi.add_apply, ih]
  · rw [orderedSum_of_lt u (Nat.lt_of_not_ge hab),
      orderedSum_of_lt (fun s ↦ u s i) (Nat.lt_of_not_ge hab), Pi.zero_apply]

/-- A series in `Fin m → M` is Cauchy with respect to `prodCoordNullSeqFamily m N` iff each
coordinate series is Cauchy with respect to `N`. -/
theorem isCauchySeries_prodCoordNullSeqFamily_iff {m : ℕ} {M : Type*} [AddMonoid M]
    [PartialOrder M] (N : NullSeqFamily M) {u : ℕ → Fin m → M} :
    IsCauchySeries (prodCoordNullSeqFamily m N) u ↔
      ∀ i : Fin m, IsCauchySeries N (fun n ↦ u n i) := by
  simp only [isCauchySeries_def, mem_prodCoordNullSeqFamily_iff]
  refine ⟨fun ⟨hu, hc⟩ i ↦ ⟨fun n ↦ hu n i, fun _ _ ha hb hab ↦ ?_⟩,
    fun h ↦ ⟨fun n i ↦ (h i).1 n, fun _ _ ha hb hab i ↦ ?_⟩⟩
  · simpa only [orderedSum_pi_apply] using hc ha hb hab i
  · simpa only [orderedSum_pi_apply] using (h i).2 ha hb hab

/-- A series in `Fin m → M` converges to `s` with respect to `prodCoordNullSeqFamily m N` iff each
coordinate series converges to `s i` with respect to `N`. -/
theorem seriesConvergesTo_prodCoordNullSeqFamily_iff {m : ℕ} {M : Type*} [AddMonoid M]
    [PartialOrder M] (N : NullSeqFamily M) {u : ℕ → Fin m → M} {s : Fin m → M} :
    SeriesConvergesTo (prodCoordNullSeqFamily m N) u s ↔
      ∀ i : Fin m, SeriesConvergesTo N (fun n ↦ u n i) (s i) := by
  simp only [seriesConvergesTo_def, partialSum_def, mem_prodCoordNullSeqFamily_iff]
  refine ⟨fun ⟨hs, hu, r, hrN, hrs⟩ i ↦ ⟨hs i, fun n ↦ hu n i, fun n ↦ r n i, hrN i, fun n ↦ ?_⟩,
    fun h ↦ ?_⟩
  · have hn := congr_fun (hrs n) i
    rwa [Pi.add_apply, orderedSum_pi_apply] at hn
  · classical
    refine ⟨fun i ↦ (h i).1, fun n i ↦ (h i).2.1 n, fun n i ↦ Classical.choose (h i).2.2 n,
      fun i ↦ (Classical.choose_spec (h i).2.2).1, fun n ↦ funext fun i ↦ ?_⟩
    rw [Pi.add_apply, orderedSum_pi_apply]
    exact (Classical.choose_spec (h i).2.2).2 n

/-- Coordinatewise `(Fin m → M)`-valued distance `d^m` on `Fin m → X`, defined by
`d^m(x, y)(i) = d(x i, y i)`. -/
def prodCoordMDistance (m : ℕ) {X M : Type*} [AddMonoid M] [PartialOrder M]
    (d : MDistance X M) : MDistance (Fin m → X) (Fin m → M) where
  dist x y i := d.dist (x i) (y i)
  dist_nonneg x y i := d.dist_nonneg (x i) (y i)
  dist_comm x y := funext fun i ↦ d.dist_comm (x i) (y i)
  dist_eq_zero_iff {x _} :=
    ⟨fun h ↦ funext fun i ↦ d.dist_eq_zero.mp (congr_fun h i),
      fun h ↦ h ▸ funext fun i ↦ d.dist_self (x i)⟩

@[simp]
theorem prodCoordMDistance_dist_apply {m : ℕ} {X M : Type*} [AddMonoid M] [PartialOrder M]
    (d : MDistance X M) (x y : Fin m → X) (i : Fin m) :
    (prodCoordMDistance m d).dist x y i = d.dist (x i) (y i) := by rfl

/-- If `(X, d)` is an `FM`-distance space with respect to `N`, then
`(Fin m → X, prodCoordMDistance m d)` is an `FM`-distance space with respect to
`prodCoordNullSeqFamily m N`. -/
theorem prodCoordMDistance_isFMSpace {m : ℕ} {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {N : NullSeqFamily M} (hd : d.IsFMSpace N) :
    (prodCoordMDistance m d).IsFMSpace (prodCoordNullSeqFamily m N) := by
  rw [MDistance.isFMSpace_def] at hd ⊢
  intro u a b ha hb hab hstep i
  simp only [prodCoordMDistance_dist_apply]
  exact hd (fun s ↦ u s i) ha hb hab
    (by simpa only [orderedSum_pi_apply, prodCoordMDistance_dist_apply] using hstep i)

/-- Convergence in `prodCoordMDistance m d` with respect to `prodCoordNullSeqFamily m N` is
equivalent to coordinatewise convergence in `d` with respect to `N`. -/
@[simp]
theorem prodCoordMDistance_convergesTo_iff {m : ℕ} {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {N : NullSeqFamily M} {u : ℕ → Fin m → X} {x : Fin m → X} :
    (prodCoordMDistance m d).ConvergesTo (prodCoordNullSeqFamily m N) u x ↔
      ∀ i : Fin m, d.ConvergesTo N (fun n ↦ u n i) (x i) := by
  simp only [MDistance.convergesTo_def, mem_prodCoordNullSeqFamily_iff,
    prodCoordMDistance_dist_apply]

/-- Cauchyness in `prodCoordMDistance m d` with respect to `prodCoordNullSeqFamily m N` is
equivalent to coordinatewise Cauchyness in `d` with respect to `N`. -/
theorem prodCoordMDistance_isCauchySeq_iff {m : ℕ} {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {N : NullSeqFamily M} {u : ℕ → Fin m → X} :
    (prodCoordMDistance m d).IsCauchySeq (prodCoordNullSeqFamily m N) u ↔
      ∀ i : Fin m, d.IsCauchySeq N (fun n ↦ u n i) := by
  simp only [MDistance.isCauchySeq_def, mem_prodCoordNullSeqFamily_iff,
    prodCoordMDistance_dist_apply]
  exact ⟨fun h i a b ha hb hab ↦ h ha hb hab i, fun h a b ha hb hab i ↦ h i ha hb hab⟩

/-- If `(X, d)` is complete with respect to `N`, then `(Fin m → X, prodCoordMDistance m d)` is
complete with respect to `prodCoordNullSeqFamily m N`. -/
theorem prodCoordMDistance_isComplete {m : ℕ} {X M : Type*} [AddMonoid M] [PartialOrder M]
    {d : MDistance X M} {N : NullSeqFamily M} (hd : d.IsComplete N) :
    (prodCoordMDistance m d).IsComplete (prodCoordNullSeqFamily m N) := by
  rw [MDistance.isComplete_def] at hd ⊢
  intro u hu
  classical
  have hcoord := prodCoordMDistance_isCauchySeq_iff.mp hu
  exact ⟨fun i ↦ Classical.choose (hd (hcoord i)),
    prodCoordMDistance_convergesTo_iff.mpr fun i ↦ Classical.choose_spec (hd (hcoord i))⟩

end CoordProduct

end Papers.arxiv_2103_13914
