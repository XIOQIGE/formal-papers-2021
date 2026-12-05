module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph

/-!
# Foundations for Random Geometric Graph Perturbations

Foundational definitions and lemmas for `d`-dimensional random geometric graphs on the unit
hypercube $[0, 1]^d$, coordinatewise Lipschitz concentration (McDiarmid / Azuma bounded-differences
inequalities), hypergrid tessellations into $m^d$ cells, friend-cell adjacency and clique bounds,
and measurability and Lipschitz properties of sparse and vacant cell counts.

## Main declarations

- **Unit hypercube, uniform cube measure, and random geometric graphs**:
  `unitCube`, `unitCube_def`, `mem_unitCube_iff`, `measurableSet_unitCube`, `volume_unitCube`,
  `uniformCubeMeasure`, `uniformCubeMeasure_def`, `instIsProbabilityMeasureUniformCubeMeasure`,
  `uniformCubeMeasure_ae_mem_unitCube`, `uniformCubeMeasure_apply`,
  `uniformCubeMeasure_real_apply`, `uniformCubeMeasure_real_le_volume_real`,
  `rggSampleMeasure`, `rggSampleMeasure_def`, `instIsProbabilityMeasureRggSampleMeasure`,
  `rggGraph`, `rggGraph_def`, `rggGraph_adj`, `rggGraph_mono`, `unitBallVolume`,
  `unitBallVolume_def`, `unitBallVolume_pos`, `volume_real_closedBall`,
  `uniformCubeMeasure_real_closedBall_le`.
- **Azuma / McDiarmid concentration**: `IsCoordLipschitz`, `isCoordLipschitz_def`,
  `isCoordLipschitz_iff`, `isCoordLipschitz_iff_hasBoundedDifferences`, `azuma_upper_tail`,
  `azuma_lower_tail`, `azuma_upper_tail_pi`, `azuma_lower_tail_pi`,
  `azuma_upper_tail_uniformSample`, `azuma_lower_tail_uniformSample`.
- **Hypergrid tessellation, friends, and cell counts**: `cellInterval`, `cellSet`,
  `measurableSet_cellSet`, `pairwise_disjoint_cellSet`, `cellSet_subset_unitCube`,
  `iUnion_cellSet_eq_unitCube`, `uniformCubeMeasure_real_cellSet`, `AreFriends`, `friendGraph`,
  `friendGraph_adj`, `degree_friendGraph_le`, `dist_le_of_mem_cellSet_of_eq_or_friend`,
  `rggGraph_adj_of_mem_cellSet`, `cellVerts`, `IsSparseCell`, `IsDenseCell`, `IsLinkedCell`,
  `IsVacantCell`, `isVacantCell_inter_of_not_isLinkedCell`,
  `isVacantCell_sdiff_of_not_isLinkedCell`, `sparseCellCount`, `vacantCellCount`,
  `measurable_sparseCellCount`, `isCoordLipschitz_sparseCellCount`,
  `measurable_vacantCellCount`, `isCoordLipschitz_vacantCellCount`.

## Source correspondence

- `main.tex` (arXiv:2102.02321): ``
  (`azuma_upper_tail`, `azuma_lower_tail`, `azuma_upper_tail_pi`, `azuma_lower_tail_pi`) and
  `` (`cellInterval`, `cellSet`, `AreFriends`, `friendGraph`,
  `degree_friendGraph_le`, `dist_le_of_mem_cellSet_of_eq_or_friend`, `rggGraph_adj_of_mem_cellSet`,
  `cellVerts`, `IsSparseCell`, `IsDenseCell`, `IsLinkedCell`, `IsVacantCell`, `sparseCellCount`,
  `vacantCellCount`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02321

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Function

/-! ### 1. Unit Hypercube, Uniform Cube Measure, and Random Geometric Graphs -/

section UnitCube

/-- The closed `d`-dimensional unit hypercube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The unit hypercube `unitCube d` is Borel measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have heq : unitCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc 0 1 := by
    ext x
    simp [mem_unitCube_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

/-- The `d`-dimensional Lebesgue measure of `unitCube d` equals `1`. -/
theorem volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' box = unitCube d := by
    ext x
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, mem_unitCube_iff]
    rfl
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) box = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- The uniform probability measure on the `d`-dimensional unit hypercube $[0, 1]^d$. -/
def uniformCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)

/-- Definitional unfolding of `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d) := by rfl

/-- `uniformCubeMeasure d` is a Borel probability measure. -/
scoped instance instIsProbabilityMeasureUniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [uniformCubeMeasure_def, Measure.restrict_apply_univ, volume_unitCube]

/-- Almost every point drawn from `uniformCubeMeasure d` lies in `unitCube d`. -/
theorem uniformCubeMeasure_ae_mem_unitCube (d : ℕ) :
    ∀ᵐ x ∂uniformCubeMeasure d, x ∈ unitCube d := by
  rw [uniformCubeMeasure_def]; exact ae_restrict_mem (measurableSet_unitCube d)

/-- Evaluation of `uniformCubeMeasure d` on any set. -/
theorem uniformCubeMeasure_apply (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    uniformCubeMeasure d s =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (s ∩ unitCube d) := by
  rw [uniformCubeMeasure_def, Measure.restrict_apply' (measurableSet_unitCube d)]

/-- Real-valued mass of a set under `uniformCubeMeasure d`. -/
theorem uniformCubeMeasure_real_apply (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (uniformCubeMeasure d).real s =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (s ∩ unitCube d) := by
  rw [uniformCubeMeasure_def, measureReal_restrict_apply' (measurableSet_unitCube d)]

/-- Upper bound on `(uniformCubeMeasure d).real s` by `volume.real s` when `volume s ≠ ⊤`. -/
theorem uniformCubeMeasure_real_le_volume_real (d : ℕ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : (volume : Measure (EuclideanSpace ℝ (Fin d))) s ≠ ⊤ := by finiteness) :
    (uniformCubeMeasure d).real s ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).real s := by
  rw [uniformCubeMeasure_real_apply]; exact measureReal_mono Set.inter_subset_left hs

/-- The i.i.d. sampling measure for `n` points drawn uniformly from $[0, 1]^d$. -/
def rggSampleMeasure (d n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.uniformSampleMeasure (Fin n) (uniformCubeMeasure d)

/-- Definitional unfolding of `rggSampleMeasure`. -/
theorem rggSampleMeasure_def (d n : ℕ) :
    rggSampleMeasure d n =
      ProbabilityTheory.uniformSampleMeasure (Fin n) (uniformCubeMeasure d) := by rfl

/-- `rggSampleMeasure d n` is a probability measure. -/
scoped instance instIsProbabilityMeasureRggSampleMeasure (d n : ℕ) :
    IsProbabilityMeasure (rggSampleMeasure d n) := by
  rw [rggSampleMeasure_def]; infer_instance

/-- The `d`-dimensional geometric graph on `Fin n` with point positions `X` and threshold `r`. -/
def rggGraph (d n : ℕ) (r : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    _root_.SimpleGraph (Fin n) :=
  _root_.SimpleGraph.geometricGraph X r

/-- Definitional unfolding of `rggGraph`. -/
theorem rggGraph_def (d n : ℕ) (r : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    rggGraph d n r X = _root_.SimpleGraph.geometricGraph X r := by rfl

/-- Adjacency characterization for `rggGraph`. -/
@[simp, grind =]
theorem rggGraph_adj {d n : ℕ} (r : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (u v : Fin n) :
    (rggGraph d n r X).Adj u v ↔ u ≠ v ∧ Dist.dist (X u) (X v) ≤ r := by
  rw [rggGraph_def, _root_.SimpleGraph.geometricGraph_adj]

/-- Classical decidability of adjacency in `rggGraph`. -/
scoped instance instDecidableRelRggGraphAdj (d n : ℕ) (r : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    DecidableRel (rggGraph d n r X).Adj :=
  Classical.decRel _

/-- Monotonicity of `rggGraph` in the radius threshold `r`. -/
theorem rggGraph_mono {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : rggGraph d n r₁ X ≤ rggGraph d n r₂ X := by
  rw [rggGraph_def, rggGraph_def]; exact _root_.SimpleGraph.geometricGraph_mono X hr

/-- Volume $V_d$ of the closed unit Euclidean ball in $\mathbb{R}^d$. -/
def unitBallVolume (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1)

/-- Definitional unfolding of `unitBallVolume`. -/
theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 1) := by rfl

/-- The unit ball volume $V_d$ is strictly positive for all `d : ℕ`. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_def, measureReal_def]
  refine ENNReal.toReal_pos ?_ measure_closedBall_lt_top.ne
  have hball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact (hball.trans_le (measure_mono Metric.ball_subset_closedBall)).ne'

/-- Scaling formula for the Lebesgue volume of a closed Euclidean ball of radius `r ≥ 0`. -/
theorem volume_real_closedBall (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall x r) =
      unitBallVolume d * r ^ d := by
  rw [Measure.addHaar_real_closedBall' volume x hr, finrank_euclideanSpace_fin,
    mul_comm, unitBallVolume_def]

/-- Upper bound on the `uniformCubeMeasure d` mass of any closed ball of radius `r ≥ 0`. -/
theorem uniformCubeMeasure_real_closedBall_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    (uniformCubeMeasure d).real (Metric.closedBall x r) ≤ unitBallVolume d * r ^ d :=
  (uniformCubeMeasure_real_le_volume_real d measure_closedBall_lt_top.ne).trans_eq
    (volume_real_closedBall d x hr)

end UnitCube

/-! ### 2. Azuma / McDiarmid Bounded-Differences Inequality -/

section Azuma

/-- Coordinatewise `L`-Lipschitz condition on `Fin n → Ω`: changing a single coordinate changes
`f` by at most `L`. -/
def IsCoordLipschitz {Ω : Type*} {n : ℕ} (L : ℝ) (f : (Fin n → Ω) → ℝ) : Prop :=
  ∀ (x y : Fin n → Ω), (∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = y j) → |f x - f y| ≤ L

/-- Definitional unfolding of `IsCoordLipschitz`. -/
theorem isCoordLipschitz_def {Ω : Type*} {n : ℕ} (L : ℝ) (f : (Fin n → Ω) → ℝ) :
    IsCoordLipschitz L f =
      ∀ (x y : Fin n → Ω), (∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = y j) → |f x - f y| ≤ L := by
  rfl

/-- Unfolding equivalence for `IsCoordLipschitz`. -/
@[simp, grind =]
theorem isCoordLipschitz_iff {Ω : Type*} {n : ℕ} (L : ℝ) (f : (Fin n → Ω) → ℝ) :
    IsCoordLipschitz L f ↔
      ∀ (x y : Fin n → Ω), (∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = y j) → |f x - f y| ≤ L := by
  rfl

/-- Equivalence between `IsCoordLipschitz` and `ProbabilityTheory.HasBoundedDifferences` with
constant coordinate bounds `fun _ ↦ L`. -/
theorem isCoordLipschitz_iff_hasBoundedDifferences {Ω : Type*} {n : ℕ} {L : ℝ}
    {f : (Fin n → Ω) → ℝ} :
    IsCoordLipschitz L f ↔ ProbabilityTheory.HasBoundedDifferences f (fun _ : Fin n ↦ L) := by
  rw [isCoordLipschitz_iff, ProbabilityTheory.hasBoundedDifferences_iff]
  exact ⟨fun h i x y hxy ↦ h x y ⟨i, hxy⟩, fun h x y ⟨i, hxy⟩ ↦ h i x y hxy⟩

private lemma isCoordLipschitz_neg {Ω : Type*} {n : ℕ} {L : ℝ} {f : (Fin n → Ω) → ℝ}
    (hf : IsCoordLipschitz L f) : IsCoordLipschitz L (fun x ↦ -f x) := by
  intro x y hxy
  rw [neg_sub_neg, abs_sub_comm]
  exact hf x y hxy

/-- Upper-tail concentration inequality for a measurable coordinatewise `L`-Lipschitz function
under a product probability measure `Measure.pi μ`. -/
theorem azuma_upper_tail_pi {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hlip : IsCoordLipschitz L f) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | (∫ y, f y ∂Measure.pi μ) + t ≤ f x} ≤
      Real.exp (-(t ^ 2) / (2 * L ^ 2 * n)) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hbd : ProbabilityTheory.HasBoundedDifferences f (fun _ : Fin n ↦ L) :=
      isCoordLipschitz_iff_hasBoundedDifferences.mp hlip
    have hset : {x : Fin n → Ω | (∫ y, f y ∂Measure.pi μ) + t ≤ f x} =
        {x : Fin n → Ω | t ≤ f x - ∫ y, f y ∂Measure.pi μ} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
    rw [hset]
    refine (hbd.measureReal_sub_integral_ge_le μ hf ht).trans ?_
    refine Real.exp_le_exp.mpr ?_
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hden : 0 < (n : ℝ) * L ^ 2 := mul_pos hn_pos (sq_pos_of_pos hL)
    rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [sq_nonneg t, sq_nonneg L]

/-- Lower-tail concentration inequality for a measurable coordinatewise `L`-Lipschitz function
under a product probability measure `Measure.pi μ`. -/
theorem azuma_lower_tail_pi {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hlip : IsCoordLipschitz L f) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * L ^ 2 * n)) := by
  have hset : {x : Fin n → Ω | f x ≤ (∫ y, f y ∂Measure.pi μ) - t} =
      {x : Fin n → Ω | (∫ y, -f y ∂Measure.pi μ) + t ≤ -f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, integral_neg]
    exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
  rw [hset]
  exact azuma_upper_tail_pi μ hf.neg hL (isCoordLipschitz_neg hlip) ht

/-- Upper-tail concentration inequality under `ProbabilityTheory.uniformSampleMeasure`. -/
theorem azuma_upper_tail_uniformSample {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hlip : IsCoordLipschitz L f) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.uniformSampleMeasure (Fin n) ν).real
        {x | (∫ y, f y ∂ProbabilityTheory.uniformSampleMeasure (Fin n) ν) + t ≤ f x} ≤
      Real.exp (-(t ^ 2) / (2 * L ^ 2 * n)) := by
  rw [ProbabilityTheory.uniformSampleMeasure_def]
  exact azuma_upper_tail_pi (fun _ ↦ ν) hf hL hlip ht

/-- Lower-tail concentration inequality under `ProbabilityTheory.uniformSampleMeasure`. -/
theorem azuma_lower_tail_uniformSample {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hlip : IsCoordLipschitz L f) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.uniformSampleMeasure (Fin n) ν).real
        {x | f x ≤ (∫ y, f y ∂ProbabilityTheory.uniformSampleMeasure (Fin n) ν) - t} ≤
      Real.exp (-(t ^ 2) / (2 * L ^ 2 * n)) := by
  rw [ProbabilityTheory.uniformSampleMeasure_def]
  exact azuma_lower_tail_pi (fun _ ↦ ν) hf hL hlip ht

/-- **Azuma / McDiarmid upper-tail inequality** for independent random variables
`X : Fin n → Ω' → Ω` and a measurable coordinatewise `L`-Lipschitz function
`f : (Fin n → Ω) → ℝ`. -/
theorem azuma_upper_tail {Ω' Ω : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω]
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω' → Ω}
    (hX : ProbabilityTheory.iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hlip : IsCoordLipschitz L f) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (∫ ω', f (fun i ↦ X i ω') ∂μ) + t ≤ f (fun i ↦ X i ω)} ≤
      Real.exp (-(t ^ 2) / (2 * L ^ 2 * n)) := by
  let φ : Ω' → Fin n → Ω := fun ω i ↦ X i ω
  have hφ : Measurable φ := measurable_pi_iff.mpr hXm
  have hmap : μ.map φ = Measure.pi (fun i ↦ μ.map (X i)) :=
    hX.map_fun_eq_pi_map fun i ↦ (hXm i).aemeasurable
  have hint : (∫ ω', f (fun i ↦ X i ω') ∂μ) =
      ∫ y, f y ∂Measure.pi (fun i ↦ μ.map (X i)) := by
    rw [← hmap]
    exact (integral_map hφ.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable).symm
  let S : Set (Fin n → Ω) :=
    {x | (∫ y, f y ∂Measure.pi (fun i ↦ μ.map (X i))) + t ≤ f x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have hpre :
      φ ⁻¹' S = {ω | (∫ ω', f (fun i ↦ X i ω') ∂μ) + t ≤ f (fun i ↦ X i ω)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hint, φ]
  rw [← hpre, ← map_measureReal_apply hφ hS, hmap]
  exact azuma_upper_tail_pi (fun i ↦ μ.map (X i)) hf hL hlip ht

/-- **Azuma / McDiarmid lower-tail inequality** for independent random variables
`X : Fin n → Ω' → Ω` and a measurable coordinatewise `L`-Lipschitz function
`f : (Fin n → Ω) → ℝ`. -/
theorem azuma_lower_tail {Ω' Ω : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω]
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω' → Ω}
    (hX : ProbabilityTheory.iIndepFun X μ) (hXm : ∀ i, Measurable (X i))
    {f : (Fin n → Ω) → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L)
    (hlip : IsCoordLipschitz L f) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | f (fun i ↦ X i ω) ≤ (∫ ω', f (fun i ↦ X i ω') ∂μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * L ^ 2 * n)) := by
  have hset : {ω | f (fun i ↦ X i ω) ≤ (∫ ω', f (fun i ↦ X i ω') ∂μ) - t} =
      {ω | (∫ ω', -f (fun i ↦ X i ω') ∂μ) + t ≤ -f (fun i ↦ X i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, integral_neg]
    exact ⟨fun hω ↦ by linarith, fun hω ↦ by linarith⟩
  rw [hset]
  exact azuma_upper_tail hX hXm hf.neg hL (isCoordLipschitz_neg hlip) ht

end Azuma

/-! ### 3. Hypergrid Tessellation, Friends, and Cell Counts -/

section Tessellation

/-- The `k`-th subinterval of $[0, 1]$ in a uniform partition into `m` intervals (`[k/m, (k+1)/m)`
for `k + 1 < m`, and `[k/m, (k+1)/m]` for `k + 1 = m`). -/
def cellInterval (m : ℕ) (k : Fin m) : Set ℝ :=
  if k.val + 1 = m then
    Set.Icc ((k.val : ℝ) / m) (((k.val : ℝ) + 1) / m)
  else
    Set.Ico ((k.val : ℝ) / m) (((k.val : ℝ) + 1) / m)

/-- Definitional unfolding of `cellInterval`. -/
theorem cellInterval_def (m : ℕ) (k : Fin m) :
    cellInterval m k =
      if k.val + 1 = m then
        Set.Icc ((k.val : ℝ) / m) (((k.val : ℝ) + 1) / m)
      else
        Set.Ico ((k.val : ℝ) / m) (((k.val : ℝ) + 1) / m) := by
  rfl

/-- Every `cellInterval m k` is Borel measurable. -/
theorem measurableSet_cellInterval (m : ℕ) (k : Fin m) :
    MeasurableSet (cellInterval m k) := by
  rw [cellInterval_def]
  split_ifs <;> simp [measurableSet_Icc, measurableSet_Ico]

private lemma cellInterval_subset_Icc {m : ℕ} (k : Fin m) :
    cellInterval m k ⊆ Set.Icc ((k.val : ℝ) / m) (((k.val : ℝ) + 1) / m) := by
  intro x hx
  rw [cellInterval_def] at hx
  split_ifs at hx
  · exact hx
  · exact Set.Ico_subset_Icc_self hx

private lemma pairwise_disjoint_cellInterval (m : ℕ) :
    Pairwise (Disjoint on cellInterval m) := by
  have hlt_absurd : ∀ a b : Fin m, a.val < b.val →
      ∀ x ∈ cellInterval m a, x ∈ cellInterval m b → False := by
    intro a b hlt x hxa hxb
    have hne_m : a.val + 1 ≠ m := Nat.ne_of_lt (Nat.lt_of_le_of_lt hlt b.isLt)
    rw [cellInterval_def] at hxa
    split_ifs at hxa with h
    · exact absurd h hne_m
    have hxb' := cellInterval_subset_Icc b hxb
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos b).ne')
    have hk : ((a.val : ℝ) + 1) / m ≤ (b.val : ℝ) / m :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hm_pos.le
    linarith [hxa.2, hxb'.1]
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact hlt_absurd k₁ k₂ hlt x hx₁ hx₂
  · exact hlt_absurd k₂ k₁ hlt x hx₂ hx₁

private lemma volume_cellInterval {m : ℕ} (k : Fin m) :
    (volume : Measure ℝ) (cellInterval m k) = ENNReal.ofReal (1 / (m : ℝ)) := by
  rw [cellInterval_def]
  have hdiff : ((k.val : ℝ) + 1) / m - (k.val : ℝ) / m = 1 / (m : ℝ) := by ring
  split_ifs
  · rw [Real.volume_Icc, hdiff]
  · rw [Real.volume_Ico, hdiff]

/-- The hypergrid cell indexed by `c : Fin d → Fin m` in the side-`1 / m` tessellation of
$[0, 1]^d$. -/
def cellSet (d m : ℕ) (c : Fin d → Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ cellInterval m (c i)}

/-- Definitional unfolding of `cellSet`. -/
theorem cellSet_def (d m : ℕ) (c : Fin d → Fin m) :
    cellSet d m c =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ cellInterval m (c i)} := by rfl

/-- Membership characterization for `cellSet`. -/
@[simp, grind =]
theorem mem_cellSet_iff {d m : ℕ} (c : Fin d → Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cellSet d m c ↔ ∀ i : Fin d, x i ∈ cellInterval m (c i) := by rfl

/-- Every hypergrid cell `cellSet d m c` is Borel measurable. -/
theorem measurableSet_cellSet (d m : ℕ) (c : Fin d → Fin m) :
    MeasurableSet (cellSet d m c) := by
  have heq : cellSet d m c =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' cellInterval m (c i) := by
    ext x; simp [mem_cellSet_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_cellInterval m (c i)).preimage (EuclideanSpace.proj i).continuous.measurable

/-- Distinct hypergrid cells are pairwise disjoint. -/
theorem pairwise_disjoint_cellSet (d m : ℕ) :
    Pairwise (Disjoint on cellSet d m) := by
  intro c₁ c₂ hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp (pairwise_disjoint_cellInterval m hi) (hx₁ i) (hx₂ i)

/-- Every hypergrid cell is contained in `unitCube d` (when `0 < m`). -/
theorem cellSet_subset_unitCube {d m : ℕ} (hm : 0 < m) (c : Fin d → Fin m) :
    cellSet d m c ⊆ unitCube d := by
  intro x hx i
  have hxi := cellInterval_subset_Icc (c i) (hx i)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h0 : 0 ≤ ((c i).val : ℝ) / m := by positivity
  have h1 : (((c i).val : ℝ) + 1) / m ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast (c i).isLt
  exact ⟨h0.trans hxi.1, hxi.2.trans h1⟩

/-- The hypergrid cells partition `unitCube d` when `0 < m`. -/
theorem iUnion_cellSet_eq_unitCube (d m : ℕ) (hm : 0 < m) :
    (⋃ c : Fin d → Fin m, cellSet d m c) = unitCube d := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun c ↦ cellSet_subset_unitCube hm c
  · intro x hx
    rw [Set.mem_iUnion]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hcoord : ∀ i : Fin d, ∃ k : Fin m, x i ∈ cellInterval m k := fun i ↦ by
      have hxi := (mem_unitCube_iff x).mp hx i
      by_cases hx1 : x i = 1
      · refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, ?_⟩
        rw [cellInterval_def]
        split_ifs with h
        · have hmsub : (((m - 1 : ℕ) : ℝ) + 1) / m = 1 := by
            have : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast Nat.sub_add_cancel hm
            rw [this, div_self hm_pos.ne']
          rw [hx1, hmsub]
          exact ⟨(div_le_one hm_pos).2 (by exact_mod_cast Nat.sub_le m 1), le_rfl⟩
        · exact absurd (Nat.sub_add_cancel hm) h
      · have hxlt : x i < 1 := lt_of_le_of_ne hxi.2 hx1
        have hxm_nn : 0 ≤ x i * m := mul_nonneg hxi.1 hm_pos.le
        have hxm_lt : x i * m < m := (mul_lt_mul_of_pos_right hxlt hm_pos).trans_eq (one_mul _)
        let k_nat : ℕ := Nat.floor (x i * m)
        refine ⟨⟨k_nat, (Nat.floor_lt hxm_nn).mpr hxm_lt⟩, ?_⟩
        have hlo : (k_nat : ℝ) / m ≤ x i := (div_le_iff₀ hm_pos).2 (Nat.floor_le hxm_nn)
        have hhi : x i < ((k_nat : ℝ) + 1) / m :=
          (lt_div_iff₀ hm_pos).2 (Nat.lt_floor_add_one (x i * m))
        rw [cellInterval_def]
        split_ifs
        · exact ⟨hlo, hhi.le⟩
        · exact ⟨hlo, hhi⟩
    choose c hc using hcoord
    exact ⟨c, hc⟩

/-- Every hypergrid cell has uniform cube measure `(1 / (m : ℝ)) ^ d`. -/
theorem uniformCubeMeasure_real_cellSet (d m : ℕ) (hm : 0 < m) (c : Fin d → Fin m) :
    (uniformCubeMeasure d).real (cellSet d m c) = (1 / (m : ℝ)) ^ d := by
  rw [uniformCubeMeasure_real_apply, Set.inter_eq_left.mpr (cellSet_subset_unitCube hm c),
    measureReal_def]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let box : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ cellInterval m (c i)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' box = cellSet d m c := by
    ext x
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, mem_cellSet_iff]
    rfl
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun i ↦ measurableSet_cellInterval m (c i)
  rw [← hpre, hmp.measure_preimage hbox_meas.nullMeasurableSet]
  change ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) box).toReal = (1 / (m : ℝ)) ^ d
  rw [Measure.pi_pi]
  simp only [volume_cellInterval, Finset.prod_const, Finset.card_fin]
  have hm_nn : 0 ≤ 1 / (m : ℝ) := by positivity
  rw [← ENNReal.ofReal_pow hm_nn, ENNReal.toReal_ofReal (pow_nonneg hm_nn d)]

/-- Two hypergrid cells `c₁, c₂` are **friends** if they are distinct and differ by at most `1`
in every coordinate. -/
def AreFriends {d m : ℕ} (c₁ c₂ : Fin d → Fin m) : Prop :=
  c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1

/-- Definitional unfolding of `AreFriends`. -/
theorem areFriends_def {d m : ℕ} (c₁ c₂ : Fin d → Fin m) :
    AreFriends c₁ c₂ =
      (c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1) := by rfl

/-- Unfolding equivalence for `AreFriends`. -/
@[simp, grind =]
theorem areFriends_iff {d m : ℕ} (c₁ c₂ : Fin d → Fin m) :
    AreFriends c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1 := by rfl

/-- The **friend graph** on the `m^d` hypergrid cells `Fin d → Fin m`. -/
def friendGraph (d m : ℕ) : _root_.SimpleGraph (Fin d → Fin m) where
  Adj := AreFriends
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ by
    have hi := h.2 i; rw [← Int.natAbs_neg, neg_sub]; exact hi⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `friendGraph`. -/
theorem friendGraph_def (d m : ℕ) :
    friendGraph d m =
      { Adj := AreFriends
        symm := ⟨fun _ _ h ↦ by
          rcases (areFriends_iff _ _).mp h with ⟨h1, h2⟩
          refine (areFriends_iff _ _).mpr ⟨h1.symm, fun i ↦ ?_⟩
          rw [← Int.natAbs_neg, neg_sub]; exact h2 i⟩
        loopless := ⟨fun _ h ↦ ((areFriends_iff _ _).mp h).1 rfl⟩ } := by rfl

/-- Adjacency characterization for `friendGraph`. -/
@[simp, grind =]
theorem friendGraph_adj {d m : ℕ} (c₁ c₂ : Fin d → Fin m) :
    (friendGraph d m).Adj c₁ c₂ ↔ AreFriends c₁ c₂ := by rfl

/-- Classical decidability of adjacency in `friendGraph`. -/
scoped instance instDecidableRelFriendGraphAdj (d m : ℕ) :
    DecidableRel (friendGraph d m).Adj :=
  Classical.decRel _

/-- Every cell has at most `3 ^ d - 1` friends. -/
theorem degree_friendGraph_le (d m : ℕ) (c : Fin d → Fin m) :
    (friendGraph d m).degree c ≤ 3 ^ d - 1 := by
  classical
  let steps : Finset ℤ := {-1, 0, 1}
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ steps
  let target : Finset (Fin d → ℤ) := box \ {0}
  have hsteps_card : steps.card = 3 := by decide
  have hbox_card : box.card = 3 ^ d := by simp [box, Fintype.card_piFinset, hsteps_card]
  have hzero_mem : (0 : Fin d → ℤ) ∈ box := by simp [box, steps]
  have htarget_card : target.card = 3 ^ d - 1 := by
    simp [target, Finset.card_sdiff, hzero_mem, hbox_card]
  let φ : (Fin d → Fin m) → (Fin d → ℤ) := fun c' i ↦ (c' i : ℤ) - (c i : ℤ)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    ext i
    have hi : ((a i : ℤ) - (c i : ℤ)) = ((b i : ℤ) - (c i : ℤ)) := congrFun hab i
    have hval : ((a i).val : ℤ) = ((b i).val : ℤ) := by linarith
    exact_mod_cast hval
  have himg_sub : ((friendGraph d m).neighborFinset c).image φ ⊆ target := by
    intro δ hδ
    rw [Finset.mem_image] at hδ
    rcases hδ with ⟨c', hc', rfl⟩
    rw [_root_.SimpleGraph.mem_neighborFinset, friendGraph_adj, areFriends_iff] at hc'
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨?_, fun h0 ↦ hc'.1 ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      have hi := hc'.2 i
      rw [← Int.natAbs_neg, neg_sub] at hi
      change ((c' i : ℤ) - (c i : ℤ)) ∈ steps
      have hsub : -1 ≤ (c' i : ℤ) - (c i : ℤ) ∧ (c' i : ℤ) - (c i : ℤ) ≤ 1 := by omega
      simp only [steps, Finset.mem_insert, Finset.mem_singleton]; omega
    · ext i
      have hi : ((c' i : ℤ) - (c i : ℤ)) = 0 := congrFun h0 i
      omega
  calc
    (friendGraph d m).degree c = ((friendGraph d m).neighborFinset c).card := rfl
    _ = (((friendGraph d m).neighborFinset c).image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ target.card := Finset.card_le_card himg_sub
    _ = 3 ^ d - 1 := htarget_card

/-- Points in the same cell or in friend cells are within Euclidean distance `2 * √d / m`,
hence within `r` whenever `2 * √d / m ≤ r`. -/
theorem dist_le_of_mem_cellSet_of_eq_or_friend {d m : ℕ} (hm : 0 < m)
    {c₁ c₂ : Fin d → Fin m} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cellSet d m c₁) (hy : y ∈ cellSet d m c₂)
    (hcf : c₁ = c₂ ∨ (friendGraph d m).Adj c₁ c₂)
    {r : ℝ} (hr : 2 * Real.sqrt d / m ≤ r) :
    Dist.dist x y ≤ r := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc_abs : ∀ i : Fin d, |(c₁ i : ℝ) - (c₂ i : ℝ)| ≤ 1 := fun i ↦ by
    rcases hcf with rfl | hadj
    · simp
    · rw [friendGraph_adj, areFriends_iff] at hadj
      have hi : Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1 := hadj.2 i
      have hle : -1 ≤ (c₁ i : ℤ) - (c₂ i : ℤ) ∧ (c₁ i : ℤ) - (c₂ i : ℤ) ≤ 1 := by omega
      rw [abs_le]; exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  have hcoord : ∀ i : Fin d, Dist.dist (x i) (y i) ≤ 2 / (m : ℝ) := fun i ↦ by
    have hxi := cellInterval_subset_Icc (c₁ i) (hx i)
    have hyi := cellInterval_subset_Icc (c₂ i) (hy i)
    have hci := abs_le.mp (hc_abs i)
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : ((c₁ i).val : ℝ) / m - (((c₂ i).val : ℝ) + 1) / m =
          -((((c₂ i).val : ℝ) - ((c₁ i).val : ℝ)) + 1) / m := by ring
      have h2 : -(2 / (m : ℝ)) ≤ -((((c₂ i).val : ℝ) - ((c₁ i).val : ℝ)) + 1) / m := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [hci.1]) hm_pos.le
      linarith [hxi.1, hyi.2]
    · have h1 : (((c₁ i).val : ℝ) + 1) / m - ((c₂ i).val : ℝ) / m =
          (((c₁ i).val : ℝ) - ((c₂ i).val : ℝ) + 1) / m := by ring
      have h2 : (((c₁ i).val : ℝ) - ((c₂ i).val : ℝ) + 1) / m ≤ 2 / m :=
        div_le_div_of_nonneg_right (by linarith [hci.2]) hm_pos.le
      linarith [hxi.2, hyi.1]
  have hsum : ∑ i : Fin d, Dist.dist (x i) (y i) ^ 2 ≤ (2 * Real.sqrt d / m) ^ 2 := by
    calc
      ∑ i : Fin d, Dist.dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin d, (2 / (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hnn : 0 ≤ Dist.dist (x i) (y i) := dist_nonneg
            dsimp only at hnn
            exact pow_le_pow_left₀ hnn (hcoord i) 2
      _ = (d : ℝ) * (2 / (m : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * Real.sqrt d / m) ^ 2 := by
            rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  rw [EuclideanSpace.dist_eq]
  exact ((Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))).trans hr

/-- Distinct vertices lying in the same cell or friend cells are adjacent in `rggGraph d n r X`
whenever `2 * √d / m ≤ r`. -/
theorem rggGraph_adj_of_mem_cellSet {d m n : ℕ} (hm : 0 < m)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : Fin d → Fin m} {u v : Fin n}
    (huv : u ≠ v) (hu : X u ∈ cellSet d m c₁) (hv : X v ∈ cellSet d m c₂)
    (hcf : c₁ = c₂ ∨ (friendGraph d m).Adj c₁ c₂)
    {r : ℝ} (hr : 2 * Real.sqrt d / m ≤ r) :
    (rggGraph d n r X).Adj u v :=
  (rggGraph_adj r X u v).mpr ⟨huv, dist_le_of_mem_cellSet_of_eq_or_friend hm hu hv hcf hr⟩

/-- The finite set of vertices in `Fin n` whose positions under `X` lie in cell `c`. -/
def cellVerts (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin d → Fin m) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v ↦ X v ∈ cellSet d m c)

/-- Membership characterization for `cellVerts`. -/
@[simp, grind =]
theorem mem_cellVerts_iff {d m n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) (v : Fin n) :
    v ∈ cellVerts d m n X c ↔ X v ∈ cellSet d m c := by
  classical
  simp [cellVerts]

/-- A cell `c` is **sparse** with respect to `X` if it contains at most `2 * 3 ^ d` vertices. -/
def IsSparseCell (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) : Prop :=
  (cellVerts d m n X c).card ≤ 2 * 3 ^ d

/-- Definitional unfolding of `IsSparseCell`. -/
theorem isSparseCell_def (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) :
    IsSparseCell d m n X c = ((cellVerts d m n X c).card ≤ 2 * 3 ^ d) := by rfl

/-- Unfolding equivalence for `IsSparseCell`. -/
@[simp, grind =]
theorem isSparseCell_iff (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) :
    IsSparseCell d m n X c ↔ (cellVerts d m n X c).card ≤ 2 * 3 ^ d := by rfl

/-- A cell `c` is **dense** with respect to `X` if it contains strictly more than `2 * 3 ^ d`
vertices. -/
def IsDenseCell (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) : Prop :=
  2 * 3 ^ d < (cellVerts d m n X c).card

/-- Definitional unfolding of `IsDenseCell`. -/
theorem isDenseCell_def (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) :
    IsDenseCell d m n X c = (2 * 3 ^ d < (cellVerts d m n X c).card) := by rfl

/-- Unfolding equivalence for `IsDenseCell`. -/
@[simp, grind =]
theorem isDenseCell_iff (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) :
    IsDenseCell d m n X c ↔ 2 * 3 ^ d < (cellVerts d m n X c).card := by rfl

/-- A cell is dense if and only if it is not sparse. -/
theorem isDenseCell_iff_not_isSparseCell (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin d → Fin m) :
    IsDenseCell d m n X c ↔ ¬ IsSparseCell d m n X c := by
  simp [IsDenseCell, IsSparseCell]

/-- A cell `c` is **`{u, v}`-linked** with respect to `H` and `X` if it contains two distinct
vertices `x, y ∉ {u, v}` with `H.Adj u x` and `H.Adj v y`. -/
def IsLinkedCell {d m n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u v : Fin n) (c : Fin d → Fin m) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
    X x ∈ cellSet d m c ∧ X y ∈ cellSet d m c ∧ H.Adj u x ∧ H.Adj v y

/-- Definitional unfolding of `IsLinkedCell`. -/
theorem isLinkedCell_def {d m n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u v : Fin n) (c : Fin d → Fin m) :
    IsLinkedCell H X u v c =
      (∃ x y : Fin n, x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
        X x ∈ cellSet d m c ∧ X y ∈ cellSet d m c ∧ H.Adj u x ∧ H.Adj v y) := by rfl

/-- Unfolding equivalence for `IsLinkedCell`. -/
@[simp, grind =]
theorem isLinkedCell_iff {d m n : ℕ} (H : _root_.SimpleGraph (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u v : Fin n) (c : Fin d → Fin m) :
    IsLinkedCell H X u v c ↔
      ∃ x y : Fin n, x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
        X x ∈ cellSet d m c ∧ X y ∈ cellSet d m c ∧ H.Adj u x ∧ H.Adj v y := by rfl

/-- A cell `c` is **`S`-vacant** with respect to `X` if at most one vertex of `S` lies in `c`. -/
def IsVacantCell {d m n : ℕ} (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin d → Fin m) : Prop := by
  classical
  exact (S.filter (fun w ↦ X w ∈ cellSet d m c)).card ≤ 1

/-- Characterization of `IsVacantCell` independent of any decidability instance. -/
@[simp, grind =]
theorem isVacantCell_iff {d m n : ℕ} (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin d → Fin m) :
    IsVacantCell S X c ↔
      ∀ x ∈ S, ∀ y ∈ S, X x ∈ cellSet d m c → X y ∈ cellSet d m c → x = y := by
  classical
  simp only [IsVacantCell, Finset.card_le_one, Finset.mem_filter]
  exact ⟨fun h x hx y hy hxc hyc ↦ h x ⟨hx, hxc⟩ y ⟨hy, hyc⟩,
    fun h x hx y hy ↦ h x hx.1 y hy.1 hx.2 hy.2⟩

/-- Equivalence between `IsVacantCell S X c` and `(S.filter ...).card ≤ 1` for any
`DecidablePred` instance. -/
theorem isVacantCell_iff_card_le_one {d m n : ℕ} (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin d → Fin m)
    [DecidablePred fun w ↦ X w ∈ cellSet d m c] :
    IsVacantCell S X c ↔ (S.filter (fun w ↦ X w ∈ cellSet d m c)).card ≤ 1 := by
  rw [isVacantCell_iff, Finset.card_le_one]
  simp only [Finset.mem_filter]
  exact ⟨fun h x hx y hy ↦ h x hx.1 y hy.1 hx.2 hy.2,
    fun h x hx y hy hxc hyc ↦ h x ⟨hx, hxc⟩ y ⟨hy, hyc⟩⟩

/-- If cell `c` is not `{u, v}`-linked in `H`, then `c` is `(N_H(u) ∩ N_H(v))`-vacant. -/
theorem isVacantCell_inter_of_not_isLinkedCell {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) {u v : Fin n}
    [Fintype (H.neighborSet u)] [Fintype (H.neighborSet v)]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin d → Fin m)
    (hnot : ¬ IsLinkedCell H X u v c) :
    IsVacantCell (H.neighborFinset u ∩ H.neighborFinset v) X c := by
  rw [isVacantCell_iff]
  intro x hx y hy hxc hyc
  by_contra hxy
  rw [Finset.mem_inter, _root_.SimpleGraph.mem_neighborFinset,
    _root_.SimpleGraph.mem_neighborFinset] at hx hy
  exact hnot ⟨x, y, hxy, hx.1.ne.symm, hx.2.ne.symm, hy.1.ne.symm, hy.2.ne.symm,
    hxc, hyc, hx.1, hy.2⟩

/-- If cell `c` is not `{u, v}`-linked in `H`, then `c` is vacant for at least one of the
exclusive neighbor sets `N_H(u) \ (N_H(v) ∪ {v})` or `N_H(v) \ (N_H(u) ∪ {u})`. -/
theorem isVacantCell_sdiff_of_not_isLinkedCell {d m n : ℕ}
    (H : _root_.SimpleGraph (Fin n)) {u v : Fin n}
    [Fintype (H.neighborSet u)] [Fintype (H.neighborSet v)]
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin d → Fin m)
    (hnot : ¬ IsLinkedCell H X u v c) :
    IsVacantCell ((H.neighborFinset u) \ (H.neighborFinset v ∪ {v})) X c ∨
      IsVacantCell ((H.neighborFinset v) \ (H.neighborFinset u ∪ {u})) X c := by
  by_contra hboth
  rw [not_or, isVacantCell_iff, isVacantCell_iff] at hboth
  push Not at hboth
  obtain ⟨⟨x, hx, _, _, hxc, _, _⟩, ⟨y, hy, _, _, hyc, _, _⟩⟩ := hboth
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
    _root_.SimpleGraph.mem_neighborFinset, _root_.SimpleGraph.mem_neighborFinset, not_or] at hx hy
  have hxy : x ≠ y := fun heq ↦ hx.2.1 (heq ▸ hy.1)
  exact hnot ⟨x, y, hxy, hx.1.ne.symm, hx.2.2, hy.2.2, hy.1.ne.symm, hxc, hyc, hx.1, hy.1⟩

/-- The real-valued number of sparse cells with respect to `X`. -/
def sparseCellCount (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun c : Fin d → Fin m ↦ IsSparseCell d m n X c)).card : ℝ)

/-- Definitional unfolding of `sparseCellCount` for any decidability instance on
`IsSparseCell d m n X`. -/
theorem sparseCellCount_def (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun c : Fin d → Fin m ↦ IsSparseCell d m n X c] :
    sparseCellCount d m n X =
      ((Finset.univ.filter (fun c : Fin d → Fin m ↦ IsSparseCell d m n X c)).card : ℝ) := by
  rw [sparseCellCount]
  exact Nat.cast_inj.mpr (congrArg Finset.card (by ext c; simp))

/-- The real-valued number of `S`-vacant cells with respect to `X`. -/
def vacantCellCount (d m n : ℕ) (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun c : Fin d → Fin m ↦ IsVacantCell S X c)).card : ℝ)

/-- Definitional unfolding of `vacantCellCount` for any decidability instance on
`IsVacantCell S X`. -/
theorem vacantCellCount_def (d m n : ℕ) (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun c : Fin d → Fin m ↦ IsVacantCell S X c] :
    vacantCellCount d m n S X =
      ((Finset.univ.filter (fun c : Fin d → Fin m ↦ IsVacantCell S X c)).card : ℝ) := by
  rw [vacantCellCount]
  exact Nat.cast_inj.mpr (congrArg Finset.card (by ext c; simp))

private lemma measurable_set_card_filter_cellSet_le (d m n : ℕ) (S : Finset (Fin n)) (k : ℕ)
    (c : Fin d → Fin m) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
      ∃ A : Finset (Fin n), (∀ w, w ∈ A ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ A.card ≤ k} := by
  classical
  let cnt : (Fin n → EuclideanSpace ℝ (Fin d)) → ℕ :=
    fun X ↦ ∑ w ∈ S, if X w ∈ cellSet d m c then 1 else 0
  have hcnt : Measurable cnt :=
    Finset.measurable_sum _ fun w _ ↦
      Measurable.ite ((measurableSet_cellSet d m c).preimage (measurable_pi_apply w))
        measurable_const measurable_const
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) |
      ∃ A : Finset (Fin n), (∀ w, w ∈ A ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ A.card ≤ k} =
      cnt ⁻¹' Set.Iic k := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    constructor
    · rintro ⟨A, hA, hAk⟩
      have hA_eq : A = S.filter (fun w ↦ X w ∈ cellSet d m c) := by ext w; simp [hA]
      rwa [hA_eq, Finset.card_filter] at hAk
    · intro hcnt_le
      refine ⟨S.filter (fun w ↦ X w ∈ cellSet d m c), fun w ↦ by simp, ?_⟩
      rwa [Finset.card_filter]
  rw [heq]
  exact (MeasurableSet.of_discrete (s := Set.Iic k)).preimage hcnt

private lemma measurable_of_cellCountLe {d m n : ℕ}
    {F : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (S : Finset (Fin n)) (k : ℕ)
    (hF : ∀ X, ∃ A : Finset (Fin d → Fin m),
      (∀ c, c ∈ A ↔
        ∃ W : Finset (Fin n), (∀ w, w ∈ W ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ W.card ≤ k) ∧
      F X = (A.card : ℝ)) :
    Measurable F := by
  classical
  have hsum : F = fun X ↦ ∑ c : Fin d → Fin m,
      if ∃ W : Finset (Fin n), (∀ w, w ∈ W ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ W.card ≤ k then
        (1 : ℝ) else 0 := by
    funext X
    obtain ⟨A, hA, hFX⟩ := hF X
    have hA_eq : A = Finset.univ.filter (fun c : Fin d → Fin m ↦
        ∃ W : Finset (Fin n), (∀ w, w ∈ W ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ W.card ≤ k) := by
      ext c; simp [hA]
    rw [hFX, hA_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact Finset.measurable_sum _ fun c _ ↦
    Measurable.ite (measurable_set_card_filter_cellSet_le d m n S k c)
      measurable_const measurable_const

private lemma isCoordLipschitz_of_cellCountLe {d m n : ℕ}
    {F : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (S : Finset (Fin n)) (k : ℕ)
    (hF : ∀ X, ∃ A : Finset (Fin d → Fin m),
      (∀ c, c ∈ A ↔
        ∃ W : Finset (Fin n), (∀ w, w ∈ W ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ W.card ≤ k) ∧
      F X = (A.card : ℝ)) :
    IsCoordLipschitz 1 F := by
  classical
  intro X Y ⟨i, hXY⟩
  obtain ⟨A, hA, hFX⟩ := hF X
  obtain ⟨B, hB, hFY⟩ := hF Y
  have hsdiff_le : ∀ (Z₁ Z₂ : Fin n → EuclideanSpace ℝ (Fin d))
      (A₁ A₂ : Finset (Fin d → Fin m)),
      (∀ j : Fin n, j ≠ i → Z₁ j = Z₂ j) →
      (∀ c, c ∈ A₁ ↔
        ∃ W : Finset (Fin n), (∀ w, w ∈ W ↔ w ∈ S ∧ Z₁ w ∈ cellSet d m c) ∧ W.card ≤ k) →
      (∀ c, c ∈ A₂ ↔
        ∃ W : Finset (Fin n), (∀ w, w ∈ W ↔ w ∈ S ∧ Z₂ w ∈ cellSet d m c) ∧ W.card ≤ k) →
      (A₁ \ A₂).card ≤ 1 := by
    intro Z₁ Z₂ A₁ A₂ hZ hA₁ hA₂
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    have hmem : ∀ c ∈ A₁ \ A₂, Z₂ i ∈ cellSet d m c := fun c hc ↦ by
      rw [Finset.mem_sdiff] at hc
      obtain ⟨W₁, hW₁, hW₁k⟩ := (hA₁ c).mp hc.1
      by_contra hnot
      have hsub : S.filter (fun w ↦ Z₂ w ∈ cellSet d m c) ⊆ W₁ := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [hW₁]
        refine ⟨hw.1, ?_⟩
        rcases eq_or_ne w i with rfl | hwi
        · exact absurd hw.2 hnot
        · rw [hZ w hwi]; exact hw.2
      exact hc.2 ((hA₂ c).mpr ⟨S.filter (fun w ↦ Z₂ w ∈ cellSet d m c),
        fun w ↦ by simp, (Finset.card_le_card hsub).trans hW₁k⟩)
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_cellSet d m hne) (hmem c₁ hc₁) (hmem c₂ hc₂)
  have hAB : (A \ B).card ≤ 1 := hsdiff_le X Y A B hXY hA hB
  have hBA : (B \ A).card ≤ 1 := hsdiff_le Y X B A (fun j hj ↦ (hXY j hj).symm) hB hA
  have hcardA : (A.card : ℝ) = ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff A B).symm
  have hcardB : (B.card : ℝ) = ((A ∩ B).card : ℝ) + ((B \ A).card : ℝ) := by
    exact_mod_cast (by rw [Finset.inter_comm A B, Finset.card_inter_add_card_sdiff B A])
  have hAB_r : ((A \ B).card : ℝ) ≤ 1 := by exact_mod_cast hAB
  have hBA_r : ((B \ A).card : ℝ) ≤ 1 := by exact_mod_cast hBA
  rw [hFX, hFY, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A \ B).card,
    Nat.cast_nonneg (α := ℝ) (B \ A).card]

private lemma sparseCellCount_spec (d m n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ A : Finset (Fin d → Fin m),
      (∀ c, c ∈ A ↔ ∃ W : Finset (Fin n),
        (∀ w, w ∈ W ↔ w ∈ Finset.univ ∧ X w ∈ cellSet d m c) ∧ W.card ≤ 2 * 3 ^ d) ∧
      sparseCellCount d m n X = (A.card : ℝ) := by
  classical
  refine ⟨Finset.univ.filter (fun c ↦ IsSparseCell d m n X c), fun c ↦ ?_,
    sparseCellCount_def d m n X⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSparseCell_iff]
  exact ⟨fun h ↦ ⟨cellVerts d m n X c, fun w ↦ by simp, h⟩,
    fun ⟨W, hW, hWk⟩ ↦ (by ext w; simp [hW] : W = cellVerts d m n X c) ▸ hWk⟩

private lemma vacantCellCount_spec (d m n : ℕ) (S : Finset (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ A : Finset (Fin d → Fin m),
      (∀ c, c ∈ A ↔ ∃ W : Finset (Fin n),
        (∀ w, w ∈ W ↔ w ∈ S ∧ X w ∈ cellSet d m c) ∧ W.card ≤ 1) ∧
      vacantCellCount d m n S X = (A.card : ℝ) := by
  classical
  refine ⟨Finset.univ.filter (fun c ↦ IsVacantCell S X c), fun c ↦ ?_,
    vacantCellCount_def d m n S X⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isVacantCell_iff_card_le_one]
  exact ⟨fun h ↦ ⟨S.filter (fun w ↦ X w ∈ cellSet d m c), fun w ↦ by simp, h⟩,
    fun ⟨W, hW, hWk⟩ ↦ (by ext w; simp [hW] : W = S.filter (fun w ↦ X w ∈ cellSet d m c)) ▸ hWk⟩

/-- `sparseCellCount d m n` is Borel measurable on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_sparseCellCount (d m n : ℕ) :
    Measurable (sparseCellCount d m n) :=
  measurable_of_cellCountLe Finset.univ (2 * 3 ^ d) (sparseCellCount_spec d m n)

/-- `sparseCellCount d m n` is coordinatewise `1`-Lipschitz. -/
theorem isCoordLipschitz_sparseCellCount (d m n : ℕ) :
    IsCoordLipschitz 1 (sparseCellCount d m n) :=
  isCoordLipschitz_of_cellCountLe Finset.univ (2 * 3 ^ d) (sparseCellCount_spec d m n)

/-- `vacantCellCount d m n S` is Borel measurable on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_vacantCellCount (d m n : ℕ) (S : Finset (Fin n)) :
    Measurable (vacantCellCount d m n S) :=
  measurable_of_cellCountLe S 1 (vacantCellCount_spec d m n S)

/-- `vacantCellCount d m n S` is coordinatewise `1`-Lipschitz. -/
theorem isCoordLipschitz_vacantCellCount (d m n : ℕ) (S : Finset (Fin n)) :
    IsCoordLipschitz 1 (vacantCellCount d m n S) :=
  isCoordLipschitz_of_cellCountLe S 1 (vacantCellCount_spec d m n S)

end Tessellation

end Papers.arxiv_2102_02321
