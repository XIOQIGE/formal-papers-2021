module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Rabern and Landon Rabern,
   "Structural fixed-point theorems", arXiv:2104.04626 (v1),
   https://arxiv.org/abs/2104.04626. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Instances.SequenceMetric
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Approximate Fixed Points on Compact Metric Spaces and the Cantor Reciprocal Metric

This module formalizes the topological and metric foundations of Section 3 of Brian Rabern and
Landon Rabern, *Structural fixed-point theorems* (`arXiv:2104.04626v1`) in Lean 4 with standard
Lean axioms:

1. **Approximate fixed-point principle on compact metric spaces**: every continuous self-map `f` of
   a compact metric space admitting `ε`-approximate fixed points (`dist (f x) x < ε`) for all
   `ε > 0` has an actual fixed point (`exists_fixedPt_of_forall_pos_exists_dist_lt`), illustrated
   by a non-degenerate contraction witness `halfContractWitness` on `Set.Icc (0 : ℝ) 1` together
   with sharpness counterexamples on `{x : ℝ // 0 ≤ x}` and `Set.Icc (0 : ℝ) 1` showing that neither
   compactness nor continuity can be dropped.
2. **Reciprocal first-difference ultrametric and Cantor-space compactness**: prefix-agreement bounds
   for `PiNat.invFirstDiffDist` and the topology-compatible metric `PiNat.invFirstDiffMetricSpace`
   (imported from `PaperLib.Topology.Instances.SequenceMetric`), Tychonoff compactness
   `compactSpace_nat_fin_two` of `ℕ → Fin 2`, and the resulting coordinatewise prefix-approximation
   fixed-point criterion `exists_fixedPt_of_forall_exists_forall_le_eq`.

## Main declarations

* `exists_fixedPt_of_forall_pos_exists_dist_lt`,
  `exists_isFixedPt_of_forall_pos_exists_dist_lt`,
  `nonempty_fixedPoints_of_forall_pos_exists_dist_lt`: continuous self-maps with arbitrarily small
  displacement on a compact metric space possess fixed points.
* `halfContractWitness`, `halfContractWitness_def`, `coe_halfContractWitness`,
  `exists_nontrivial_compact_metric_approx_fixedPt_witness`: non-trivial compact metric witness
  `x ↦ x / 2` on `Set.Icc (0 : ℝ) 1`.
* `noncompactApproxFixedWitness`, `noncompactApproxFixedWitness_def`,
  `coe_noncompactApproxFixedWitness`, `completeSpace_subtype_nonneg`,
  `not_compactSpace_subtype_nonneg`, `continuous_noncompactApproxFixedWitness`,
  `forall_pos_exists_dist_noncompactApproxFixedWitness_lt`,
  `noncompactApproxFixedWitness_ne_self`, `exists_continuous_approx_fixedPt_free_on_nonneg`:
  non-compactness sharpness witness `x ↦ x + exp (-x)` on the complete metric space
  `{x : ℝ // 0 ≤ x}`.
* `discontinuousApproxFixedWitness`, `discontinuousApproxFixedWitness_def`,
  `coe_discontinuousApproxFixedWitness_zero`, `coe_discontinuousApproxFixedWitness_of_ne_zero`,
  `not_continuous_discontinuousApproxFixedWitness`,
  `forall_pos_exists_dist_discontinuousApproxFixedWitness_lt`,
  `discontinuousApproxFixedWitness_ne_self`, `exists_approx_fixedPt_free_on_Icc`:
  discontinuity sharpness witness on the compact metric space `Set.Icc (0 : ℝ) 1`.
* `invFirstDiffDist_lt_one_div_add_one_of_forall_le`, `invFirstDiffDist_lt_one_div_of_forall_le`,
  `compactSpace_nat_fin_two`, `exists_fixedPt_of_forall_exists_forall_le_eq`: prefix-agreement
  distance bounds for `PiNat.invFirstDiffDist`, compactness of Cantor space `ℕ → Fin 2`, and
  fixed points from coordinatewise prefix approximations.

## Source correspondence

* `FixedPoint.tex`, Section 3 (`lines 100, 110–115, 123`):
  * `` (Lemma 2, `lines 110–115`):
    `exists_fixedPt_of_forall_pos_exists_dist_lt`,
    `exists_isFixedPt_of_forall_pos_exists_dist_lt`,
    `nonempty_fixedPoints_of_forall_pos_exists_dist_lt`, positive witness `halfContractWitness`, and
    sharpness witnesses `noncompactApproxFixedWitness` and `discontinuousApproxFixedWitness`.
  * Cantor space $2^\omega = (\mathbb{N} \to \mathrm{Fin}\,2)$ compactness and reciprocal
    first-difference metric (`lines 100, 123`): `invFirstDiffDist_lt_one_div_add_one_of_forall_le`,
    `invFirstDiffDist_lt_one_div_of_forall_le`, `compactSpace_nat_fin_two`, and
    `exists_fixedPt_of_forall_exists_forall_le_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04626

open Filter Function Metric PiNat Set Topology

/-! ### Approximate fixed-point lemma on compact metric spaces -/

/-- On a compact metric space `M`, every continuous map `f : M → M` that admits points of
arbitrarily small displacement `dist (f x) x < ε` for every `ε > 0` has a fixed point `f x = x`. -/
theorem exists_fixedPt_of_forall_pos_exists_dist_lt {M : Type*} [MetricSpace M]
    [CompactSpace M] {f : M → M} (hf : Continuous f)
    (happrox : ∀ ε > 0, ∃ x : M, dist (f x) x < ε) :
    ∃ x : M, f x = x := by
  obtain ⟨x₀, -⟩ := happrox 1 zero_lt_one
  obtain ⟨x, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨x₀, mem_univ x₀⟩ (hf.dist continuous_id).continuousOn
  refine ⟨x, ?_⟩
  by_contra hne
  obtain ⟨y, hy⟩ := happrox (dist (f x) x) (dist_pos.mpr hne)
  exact (hy.trans_le (hmin (mem_univ y))).false

/-- `Function.IsFixedPt` formulation of `exists_fixedPt_of_forall_pos_exists_dist_lt`. -/
theorem exists_isFixedPt_of_forall_pos_exists_dist_lt {M : Type*} [MetricSpace M]
    [CompactSpace M] {f : M → M} (hf : Continuous f)
    (happrox : ∀ ε > 0, ∃ x : M, dist (f x) x < ε) :
    ∃ x : M, IsFixedPt f x :=
  exists_fixedPt_of_forall_pos_exists_dist_lt hf happrox

/-- Set-nonemptiness formulation of `exists_fixedPt_of_forall_pos_exists_dist_lt` for
`Function.fixedPoints f`. -/
theorem nonempty_fixedPoints_of_forall_pos_exists_dist_lt {M : Type*} [MetricSpace M]
    [CompactSpace M] {f : M → M} (hf : Continuous f)
    (happrox : ∀ ε > 0, ∃ x : M, dist (f x) x < ε) :
    (fixedPoints f).Nonempty :=
  exists_isFixedPt_of_forall_pos_exists_dist_lt hf happrox

/-! ### Non-degenerate witness and sharpness counterexamples -/

/-- Non-trivial contraction witness on `Set.Icc (0 : ℝ) 1` sending `x` to `x / 2`. -/
@[expose] noncomputable def halfContractWitness (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Definitional formula for `halfContractWitness`. -/
theorem halfContractWitness_def (x : Set.Icc (0 : ℝ) 1) :
    halfContractWitness x = ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ :=
  rfl

/-- Coercion to `ℝ` of `halfContractWitness x`. -/
@[simp]
theorem coe_halfContractWitness (x : Set.Icc (0 : ℝ) 1) :
    (halfContractWitness x : ℝ) = x.1 / 2 :=
  rfl

/-- Non-degenerate compact metric witness satisfying all hypotheses and the conclusion of
`exists_fixedPt_of_forall_pos_exists_dist_lt` for a non-identity map on `Set.Icc (0 : ℝ) 1`. -/
theorem exists_nontrivial_compact_metric_approx_fixedPt_witness :
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧ CompactSpace (Set.Icc (0 : ℝ) 1) ∧
      ∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        f ≠ id ∧ Continuous f ∧ (∀ ε > 0, ∃ x, dist (f x) x < ε) ∧ ∃ x, f x = x := by
  refine ⟨⟨⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩, ?_⟩⟩,
    inferInstance, halfContractWitness, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at h01
  · intro h
    have h1 := congrArg (fun g ↦ (g ⟨1, right_mem_Icc.mpr zero_le_one⟩ : ℝ)) h
    norm_num at h1
  · exact (continuous_subtype_val.div_const 2).subtype_mk _
  · intro ε hε
    refine ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
    have h0 : halfContractWitness ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
      ext
      simp
    rw [h0, dist_self]
    exact hε
  · refine ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
    ext
    simp

/-- Non-compactness sharpness map on `{x : ℝ // 0 ≤ x}` sending `x` to `x + Real.exp (-x)`. -/
@[expose] noncomputable def noncompactApproxFixedWitness (x : {x : ℝ // 0 ≤ x}) :
    {x : ℝ // 0 ≤ x} :=
  ⟨x.1 + Real.exp (-x.1), add_nonneg x.2 (Real.exp_nonneg _)⟩

/-- Definitional formula for `noncompactApproxFixedWitness`. -/
theorem noncompactApproxFixedWitness_def (x : {x : ℝ // 0 ≤ x}) :
    noncompactApproxFixedWitness x =
      ⟨x.1 + Real.exp (-x.1), add_nonneg x.2 (Real.exp_nonneg _)⟩ :=
  rfl

/-- Coercion to `ℝ` of `noncompactApproxFixedWitness x`. -/
@[simp]
theorem coe_noncompactApproxFixedWitness (x : {x : ℝ // 0 ≤ x}) :
    (noncompactApproxFixedWitness x : ℝ) = x.1 + Real.exp (-x.1) :=
  rfl

/-- The nonnegative half-line `{x : ℝ // 0 ≤ x}` is a complete metric space. -/
theorem completeSpace_subtype_nonneg : CompleteSpace {x : ℝ // 0 ≤ x} :=
  isClosed_Ici.completeSpace_coe

/-- The nonnegative half-line `{x : ℝ // 0 ≤ x}` is not compact. -/
theorem not_compactSpace_subtype_nonneg : ¬ CompactSpace {x : ℝ // 0 ≤ x} := by
  intro hcomp
  obtain ⟨C, hC⟩ := isCompact_univ.isBounded.subset_closedBall (⟨0, le_rfl⟩ : {x : ℝ // 0 ≤ x})
  let y : {x : ℝ // 0 ≤ x} := ⟨max 0 C + 1, by positivity⟩
  have hy : dist y ⟨0, le_rfl⟩ ≤ C := mem_closedBall.mp (hC (mem_univ y))
  have hdist : dist y ⟨0, le_rfl⟩ = max 0 C + 1 := by
    change |max 0 C + 1 - 0| = max 0 C + 1
    rw [sub_zero, abs_of_nonneg (by positivity)]
  linarith [le_max_right (0 : ℝ) C]

/-- `noncompactApproxFixedWitness` is continuous on `{x : ℝ // 0 ≤ x}`. -/
theorem continuous_noncompactApproxFixedWitness : Continuous noncompactApproxFixedWitness :=
  (continuous_subtype_val.add (Real.continuous_exp.comp continuous_subtype_val.neg)).subtype_mk _

/-- `noncompactApproxFixedWitness` admits points of arbitrarily small positive displacement on
`{x : ℝ // 0 ≤ x}`. -/
theorem forall_pos_exists_dist_noncompactApproxFixedWitness_lt :
    ∀ ε > 0, ∃ x : {x : ℝ // 0 ≤ x}, dist (noncompactApproxFixedWitness x) x < ε := by
  intro ε hε
  refine ⟨⟨1 / ε, by positivity⟩, ?_⟩
  have hdist : dist (noncompactApproxFixedWitness ⟨1 / ε, by positivity⟩) ⟨1 / ε, by positivity⟩ =
      Real.exp (-(1 / ε)) := by
    change |(1 / ε + Real.exp (-(1 / ε))) - 1 / ε| = Real.exp (-(1 / ε))
    rw [add_sub_cancel_left, abs_of_pos (Real.exp_pos _)]
  rw [hdist, Real.exp_neg]
  have hlt : 1 / ε < Real.exp (1 / ε) := by
    linarith [Real.add_one_le_exp (1 / ε)]
  have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 / ε) hlt
  simpa using hinv

/-- `noncompactApproxFixedWitness` has no fixed point on `{x : ℝ // 0 ≤ x}`. -/
theorem noncompactApproxFixedWitness_ne_self (x : {x : ℝ // 0 ≤ x}) :
    noncompactApproxFixedWitness x ≠ x := by
  intro h
  have hval : x.1 + Real.exp (-x.1) = x.1 := congrArg Subtype.val h
  linarith [Real.exp_pos (-x.1)]

/-- Compactness cannot be omitted from `exists_fixedPt_of_forall_pos_exists_dist_lt`, even when the
ambient metric space `{x : ℝ // 0 ≤ x}` is complete. -/
theorem exists_continuous_approx_fixedPt_free_on_nonneg :
    CompleteSpace {x : ℝ // 0 ≤ x} ∧ ¬ CompactSpace {x : ℝ // 0 ≤ x} ∧
      ∃ f : {x : ℝ // 0 ≤ x} → {x : ℝ // 0 ≤ x},
        Continuous f ∧ (∀ ε > 0, ∃ x, dist (f x) x < ε) ∧ ∀ x, f x ≠ x :=
  ⟨completeSpace_subtype_nonneg, not_compactSpace_subtype_nonneg, noncompactApproxFixedWitness,
    continuous_noncompactApproxFixedWitness, forall_pos_exists_dist_noncompactApproxFixedWitness_lt,
    noncompactApproxFixedWitness_ne_self⟩

/-- Discontinuity sharpness map on the compact interval `Set.Icc (0 : ℝ) 1`, sending `0` to `1` and
`x ≠ 0` to `x / 2`. -/
@[expose] noncomputable def discontinuousApproxFixedWitness (x : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  if x.1 = 0 then ⟨1, right_mem_Icc.mpr zero_le_one⟩
  else ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Definitional formula for `discontinuousApproxFixedWitness`. -/
theorem discontinuousApproxFixedWitness_def (x : Set.Icc (0 : ℝ) 1) :
    discontinuousApproxFixedWitness x =
      if x.1 = 0 then ⟨1, right_mem_Icc.mpr zero_le_one⟩
      else ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ :=
  rfl

/-- At `0 ∈ Set.Icc (0 : ℝ) 1`, `discontinuousApproxFixedWitness` takes value `1`. -/
@[simp]
theorem coe_discontinuousApproxFixedWitness_zero :
    (discontinuousApproxFixedWitness (0 : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := by
  rw [discontinuousApproxFixedWitness_def]
  simp

/-- At any `x ∈ Set.Icc (0 : ℝ) 1` with `x.1 ≠ 0`, `discontinuousApproxFixedWitness x` has value
`x.1 / 2`. -/
theorem coe_discontinuousApproxFixedWitness_of_ne_zero {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≠ 0) :
    (discontinuousApproxFixedWitness x : ℝ) = x.1 / 2 := by
  rw [discontinuousApproxFixedWitness_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- `discontinuousApproxFixedWitness` is not continuous on `Set.Icc (0 : ℝ) 1`. -/
theorem not_continuous_discontinuousApproxFixedWitness :
    ¬ Continuous discontinuousApproxFixedWitness := by
  intro hf
  let z0 : Set.Icc (0 : ℝ) 1 := 0
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hu : Tendsto u atTop (𝓝 z0) :=
    tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 : Tendsto (fun n ↦ (discontinuousApproxFixedWitness (u n) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have h := (continuous_subtype_val.tendsto (discontinuousApproxFixedWitness z0)).comp
      ((hf.tendsto z0).comp hu)
    rwa [coe_discontinuousApproxFixedWitness_zero] at h
  have hfun : (fun n ↦ (discontinuousApproxFixedWitness (u n) : ℝ)) =
      fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / 2 := by
    ext n
    exact coe_discontinuousApproxFixedWitness_of_ne_zero (by positivity)
  have hlim0 : Tendsto (fun n ↦ (discontinuousApproxFixedWitness (u n) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    rw [hfun]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2 : ℝ)
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim0
  norm_num at heq

/-- `discontinuousApproxFixedWitness` admits points of arbitrarily small positive displacement on
`Set.Icc (0 : ℝ) 1`. -/
theorem forall_pos_exists_dist_discontinuousApproxFixedWitness_lt :
    ∀ ε > 0, ∃ x : Set.Icc (0 : ℝ) 1, dist (discontinuousApproxFixedWitness x) x < ε := by
  intro ε hε
  let t : ℝ := min 1 ε
  have ht0 : 0 < t := lt_min zero_lt_one hε
  let x : Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht0.le, min_le_left 1 ε⟩⟩
  refine ⟨x, ?_⟩
  have hxval : (discontinuousApproxFixedWitness x : ℝ) = t / 2 :=
    coe_discontinuousApproxFixedWitness_of_ne_zero ht0.ne'
  have hdist : dist (discontinuousApproxFixedWitness x) x = t / 2 := by
    change |(discontinuousApproxFixedWitness x : ℝ) - t| = t / 2
    rw [hxval, show t / 2 - t = -(t / 2) by ring, abs_neg, abs_of_pos (half_pos ht0)]
  rw [hdist]
  linarith [min_le_right (1 : ℝ) ε]

/-- `discontinuousApproxFixedWitness` has no fixed point on `Set.Icc (0 : ℝ) 1`. -/
theorem discontinuousApproxFixedWitness_ne_self (x : Set.Icc (0 : ℝ) 1) :
    discontinuousApproxFixedWitness x ≠ x := by
  intro h
  have hval : (discontinuousApproxFixedWitness x : ℝ) = x.1 := congrArg Subtype.val h
  by_cases hx : x.1 = 0
  · rw [discontinuousApproxFixedWitness_def, ite_eq_left_iff.mpr fun hne ↦ absurd hx hne] at hval
    norm_num [hx] at hval
  · rw [coe_discontinuousApproxFixedWitness_of_ne_zero hx] at hval
    exact hx (by linarith)

/-- Continuity cannot be omitted from `exists_fixedPt_of_forall_pos_exists_dist_lt` on the compact
metric space `Set.Icc (0 : ℝ) 1`. -/
theorem exists_approx_fixedPt_free_on_Icc :
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧
      ∃ f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
        ¬ Continuous f ∧ (∀ ε > 0, ∃ x, dist (f x) x < ε) ∧ ∀ x, f x ≠ x :=
  ⟨inferInstance, discontinuousApproxFixedWitness, not_continuous_discontinuousApproxFixedWitness,
    forall_pos_exists_dist_discontinuousApproxFixedWitness_lt,
    discontinuousApproxFixedWitness_ne_self⟩

/-! ### Prefix-agreement bounds and Cantor-space fixed-point criterion -/

/-- If `x y : ℕ → A` agree on all coordinates `i ≤ k`, then
`PiNat.invFirstDiffDist x y < 1 / (k + 1)`. -/
theorem invFirstDiffDist_lt_one_div_add_one_of_forall_le {A : Type*} {x y : ℕ → A} (k : ℕ)
    (h : ∀ i ≤ k, x i = y i) :
    PiNat.invFirstDiffDist x y < 1 / ((k : ℝ) + 1) := by
  have hmem : x ∈ cylinder y (k + 1) :=
    mem_cylinder_iff.mpr fun i hi ↦ h i (Nat.lt_succ_iff.mp hi)
  have hle : PiNat.invFirstDiffDist x y ≤ (((k + 1 : ℕ) : ℝ) + 1)⁻¹ :=
    PiNat.mem_cylinder_iff_invFirstDiffDist_le.mp hmem
  have hlt : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ < ((k : ℝ) + 1)⁻¹ := by
    apply inv_strictAnti₀ (by positivity)
    push_cast
    linarith
  rw [one_div]
  exact hle.trans_lt hlt

/-- If `1 ≤ k` and `x y : ℕ → A` agree on all coordinates `i ≤ k`, then
`PiNat.invFirstDiffDist x y < 1 / k`. -/
theorem invFirstDiffDist_lt_one_div_of_forall_le {A : Type*} {x y : ℕ → A} {k : ℕ}
    (hk : 1 ≤ k) (h : ∀ i ≤ k, x i = y i) :
    PiNat.invFirstDiffDist x y < 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  exact (invFirstDiffDist_lt_one_div_add_one_of_forall_le k h).trans
    (one_div_lt_one_div_of_lt hkpos (lt_add_one (k : ℝ)))

/-- Tychonoff compactness of Cantor space `ℕ → Fin 2` equipped with the product topology. -/
theorem compactSpace_nat_fin_two : CompactSpace (ℕ → Fin 2) :=
  inferInstance

/-- On a countable power `ℕ → A` of a compact discrete space `A` (such as Cantor space `ℕ → Fin 2`),
any continuous self-map `f` admitting for every `k : ℕ` a point `x` whose first `k + 1` coordinates
`0, …, k` are fixed (`∀ i ≤ k, f x i = x i`) has a fixed point `f x = x`. -/
theorem exists_fixedPt_of_forall_exists_forall_le_eq {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace A] {f : (ℕ → A) → ℕ → A} (hf : Continuous f)
    (happrox : ∀ k : ℕ, ∃ x : ℕ → A, ∀ i ≤ k, f x i = x i) :
    ∃ x : ℕ → A, f x = x := by
  let ms : MetricSpace (ℕ → A) := PiNat.invFirstDiffMetricSpace A
  have htop : ms.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℕ → A)) :=
    PiNat.topologicalSpace_invFirstDiffMetricSpace_eq A
  have hcont : @Continuous (ℕ → A) (ℕ → A) ms.toUniformSpace.toTopologicalSpace
      ms.toUniformSpace.toTopologicalSpace f := by
    rw [htop]
    exact hf
  have hcomp : @CompactSpace (ℕ → A) ms.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    infer_instance
  refine @exists_fixedPt_of_forall_pos_exists_dist_lt (ℕ → A) ms hcomp f hcont ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, hx⟩ := happrox k
  refine ⟨x, ?_⟩
  rw [PiNat.invFirstDiffMetricSpace_dist_eq]
  exact (invFirstDiffDist_lt_one_div_add_one_of_forall_le k hx).trans hk

end Papers.arxiv_2104_04626
