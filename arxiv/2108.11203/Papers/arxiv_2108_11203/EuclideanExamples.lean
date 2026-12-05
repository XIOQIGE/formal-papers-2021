module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, T. D. Narang, "Metrically
   Round and Sleek Metric Spaces", arXiv:2108.11203, https://arxiv.org/abs/2108.11203, DOI:
   https://doi.org/10.1007/s41478-022-00459-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2108_11203.Defs

import Papers.arxiv_2108_11203.MetricMaps

/-!
# Real-Line, Planar, and Higher-Dimensional Examples of Round and Sleek Spaces

This module formalizes Theorem 6 (`\label{c2}`), the higher-dimensional separation of sleek and
round Euclidean subspaces, the real-line and planar examples from Section 1, and the
discrete-product and interval-strip examples from Section 2 of Jitender Singh and T. D. Narang,
*Metrically Round and Sleek Metric Spaces* (`article2021.tex`,
`arXiv:2108.11203v1`).

## Main declarations

- **Sleek implies round on subspaces of $\mathbb{R}$**:
  - `Metric.isRound_of_isSleek_real_subspace`: every subspace of $\mathbb{R}$ that is sleek under
    the Euclidean metric is round.
- **Real-line examples**:
  - `Metric.isRound_rat_range`, `Metric.isSleek_rat_range`, `Metric.instIsRoundRat`,
    `Metric.instIsSleekRat`: $\mathbb{Q}$ is both round and sleek under the Euclidean metric.
  - `Metric.isRound_Ioo_zero_one`, `Metric.isSleek_Ioo_zero_one`: $(0, 1)$ is both round and sleek.
  - `Metric.isRound_Icc_zero_one`, `Metric.not_isSleek_Icc_zero_one`: $[0, 1]$ is round but not
    sleek.
  - `Metric.not_isSleek_Ioc_zero_one`: $(0, 1]$ is not sleek under the Euclidean metric.
  - `Metric.not_isMetricallyRound_Icc_union_Icc`, `Metric.not_isMetricallySleek_Icc_union_Icc`:
    $[0, 1] \cup [2, 3]$ is neither metrically round nor metrically sleek.
- **Planar Euclidean examples on `EuclideanSpace ℝ (Fin 2)`**:
  - `Metric.planarUnitCircle`, `Metric.planarHorizontalSegment`, `Metric.isRound_planarUnitCircle`,
    `Metric.isRound_planarHorizontalSegment`, `Metric.not_isRound_planarUnitCircle_inter_segment`:
    the unit circle $S^1$ and $[-1, 1] \times \{0\}$ are round, whereas their intersection is not.
  - `Metric.planarRightArc`, `Metric.planarLeftArc`, `Metric.isSleek_planarRightArc`,
    `Metric.isSleek_planarLeftArc`, `Metric.not_isSleek_planarRightArc_union_leftArc`: two open
    antipodal circular arcs are each sleek while their union is not sleek.
  - `Metric.isSleek_fst_unconstrained_planar`, `Metric.planarLowerHalfPlane`,
    `Metric.planarRightHalfPlane`, `Metric.isSleek_planarLowerHalfPlane`,
    `Metric.isSleek_planarRightHalfPlane`,
    `Metric.not_isSleek_planarLower_inter_rightHalfPlane`:
    closed half-planes $\mathbb{R} \times (-\infty, 0]$ and $[0, \infty) \times \mathbb{R}$ are
    sleek while their intersection is not sleek.
  - `Metric.planarTwoLines`, `Metric.isSleek_planarTwoLines`, `Metric.not_isRound_planarTwoLines`:
    the two-line space $\mathbb{R} \times \{0, 1\}$ in $\mathbb{R}^2$ is sleek but not round.
  - `Metric.isSleek_planarClosedStrip`, `Metric.isSleek_planarHalfOpenStrip`: the strips
    $\mathbb{R} \times [0, 1]$ and $\mathbb{R} \times (0, 1]$ are sleek in $\mathbb{R}^2$.
- **Higher-dimensional separation on `EuclideanSpace ℝ (Fin n)` ($n > 1$)**:
  - `Metric.euclideanParallelLines`, `Metric.isSleek_euclideanParallelLines`,
    `Metric.not_isRound_euclideanParallelLines`,
    `Metric.exists_subspace_euclideanSpace_isSleek_and_not_isRound`: for every $n > 1$,
    $(\mathbb{R}^n, \rho_n)$ contains a subspace that is sleek but not round.
- **Product $\mathbb{R}_{\mathrm{dis}} \times \mathbb{R}$ via pairwise unions**:
  - `Metric.DiscreteReal`, `Metric.instDecidableEqDiscreteReal`,
    `Metric.instNontrivialDiscreteReal`, `Metric.instMetricSpaceDiscreteReal`,
    `Metric.DiscreteReal.dist_def`, `Metric.DiscreteReal.dist_of_ne`,
    `Metric.DiscreteReal.ball_one`, `Metric.DiscreteReal.isOpen_singleton`,
    `Metric.instDiscreteTopologyDiscreteReal`, `Metric.discreteRealSlice`,
    `Metric.isSleek_discreteRealSlice`, `Metric.isSleek_discreteRealSlice_union`,
    `Metric.instIsSleekDiscreteRealProd`, `Metric.not_isRound_discreteRealProd`:
    the Euclidean product metric on $\mathbb{R}_{\mathrm{dis}} \times \mathbb{R}$ is sleek (via
    pairwise unions of vertical slices) and not round.

## Source correspondence

- Section 1, Examples 2–4 (lines 113–117):
  `Metric.isRound_rat_range`, `Metric.instIsRoundRat`, `Metric.isRound_Ioo_zero_one`,
  `Metric.isRound_Icc_zero_one`, `Metric.not_isMetricallyRound_Icc_union_Icc`,
  `Metric.planarUnitCircle`, `Metric.planarHorizontalSegment`, `Metric.isRound_planarUnitCircle`,
  `Metric.isRound_planarHorizontalSegment`, `Metric.not_isRound_planarUnitCircle_inter_segment`.
- Section 1, Examples 1–2 for sleek spaces (lines 148–161):
  `Metric.planarRightArc`, `Metric.planarLeftArc`, `Metric.isSleek_planarRightArc`,
  `Metric.isSleek_planarLeftArc`, `Metric.not_isSleek_planarRightArc_union_leftArc`,
  `Metric.planarLowerHalfPlane`, `Metric.planarRightHalfPlane`,
  `Metric.isSleek_planarLowerHalfPlane`, `Metric.isSleek_planarRightHalfPlane`,
  `Metric.not_isSleek_planarLower_inter_rightHalfPlane`.
- Section 1, line 169 and two-line space $X' = \mathbb{R} \times \{0, 1\}$ (lines 170–188):
  `Metric.isSleek_rat_range`, `Metric.instIsSleekRat`, `Metric.isSleek_Ioo_zero_one`,
  `Metric.not_isSleek_Icc_zero_one`, `Metric.not_isMetricallySleek_Icc_union_Icc`,
  `Metric.planarTwoLines`, `Metric.isSleek_planarTwoLines`, `Metric.not_isRound_planarTwoLines`.
- Section 2, Theorem 6 (`\label{c2}`, lines 259–265) and higher-dimensional separation
  (line 266):
  `Metric.isRound_of_isSleek_real_subspace`, `Metric.euclideanParallelLines`,
  `Metric.isSleek_euclideanParallelLines`, `Metric.not_isRound_euclideanParallelLines`,
  `Metric.exists_subspace_euclideanSpace_isSleek_and_not_isRound`.
- Section 2, Example 1 (`\label{ex1}`, lines 418–420) and Example 3 (line 426):
  `Metric.DiscreteReal`, `Metric.discreteRealSlice`, `Metric.isSleek_discreteRealSlice_union`,
  `Metric.instIsSleekDiscreteRealProd`, `Metric.not_isRound_discreteRealProd`,
  `Metric.not_isSleek_Ioc_zero_one`, `Metric.isSleek_planarClosedStrip`,
  `Metric.isSleek_planarHalfOpenStrip`.

-/

@[expose] public section

open Set Filter Metric
open scoped Topology ENNReal

namespace Papers.arxiv_2108_11203

namespace Metric

/-! ### Private Helpers -/

section PrivateHelpers

private lemma accPt_compl_closedBall_of_tendsto {X : Type*} [MetricSpace X] {x y : X}
    (z : ℕ → X) (htend : Tendsto z atTop (𝓝 y)) (hgt : ∀ n, dist x y < dist x (z n)) :
    AccPt y (𝓟 (closedBall x (dist x y))ᶜ) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend hU)
  refine ⟨z N, ⟨hN N le_rfl, ?_⟩, fun heq ↦ (hgt N).ne' (heq ▸ rfl)⟩
  rw [mem_compl_iff, mem_closedBall', not_le]
  exact hgt N

private lemma real_dist_lt_perturb (a b δ : ℝ) (hδ : 0 < δ) :
    dist a b < dist a (if a ≤ b then b + δ else b - δ) := by
  split_ifs with h
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [not_le] at h
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h), abs_of_pos (by linarith)]
    linarith

private lemma dist_sq_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma dist_sq_cos_sin (a b : ℝ) :
    dist (!₂[Real.cos a, Real.sin a] : EuclideanSpace ℝ (Fin 2)) !₂[Real.cos b, Real.sin b] ^ 2 =
      2 - 2 * Real.cos (b - a) := by
  rw [dist_sq_fin2]
  change (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
    2 - 2 * Real.cos (b - a)
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

private lemma isSleek_of_add_single_mem {n : ℕ} (j : Fin n)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hshift : ∀ v ∈ S, ∀ t : ℝ, v + t • EuclideanSpace.single j (1 : ℝ) ∈ S) :
    IsSleek S := by
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro x y _
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let s : ℕ → ℝ := fun k ↦ if x.1 j ≤ y.1 j then δ k else -δ k
  let z : ℕ → S := fun k ↦ ⟨y.1 + s k • EuclideanSpace.single j (1 : ℝ), hshift y.1 y.2 (s k)⟩
  refine accPt_compl_closedBall_of_tendsto z ?_ fun k ↦ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have hnorm1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    have hdist_eq : (fun k ↦ dist (z k) y) = δ := by
      funext k
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖y.1 + s k • EuclideanSpace.single j (1 : ℝ) - y.1‖ = δ k
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
      have hδpos : 0 ≤ δ k := by positivity
      by_cases hxy : x.1 j ≤ y.1 j
      · simp [s, hxy, abs_of_nonneg hδpos]
      · simp [s, hxy, abs_of_nonneg hδpos]
    rw [hdist_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, Subtype.dist_eq, Subtype.dist_eq,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hsum : ∑ i ∈ Finset.univ.erase j, dist (x.1 i) ((z k).1 i) ^ 2 =
        ∑ i ∈ Finset.univ.erase j, dist (x.1 i) (y.1 i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      change dist (x.1 i) ((y.1 + s k • EuclideanSpace.single j (1 : ℝ)) i) ^ 2 =
        dist (x.1 i) (y.1 i) ^ 2
      simp [hij]
    rw [hsum]
    have hj_lt : dist (x.1 j) (y.1 j) < dist (x.1 j) ((z k).1 j) := by
      have hval : (z k).1 j = if x.1 j ≤ y.1 j then y.1 j + δ k else y.1 j - δ k := by
        change (y.1 + s k • EuclideanSpace.single j (1 : ℝ)) j = _
        split_ifs with hxy <;> simp [s, hxy, sub_eq_add_neg]
      rw [hval]
      exact real_dist_lt_perturb (x.1 j) (y.1 j) (δ k) (by positivity)
    have hj_sq : dist (x.1 j) (y.1 j) ^ 2 < dist (x.1 j) ((z k).1 j) ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := x.1 j) (y := y.1 j)]) hj_lt
    linarith

private lemma withLp_prod_dist_sq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (u v : WithLp 2 (α × β)) :
    dist u v ^ 2 = dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2 := by
  have hnn : 0 ≤ dist u.fst v.fst ^ (2 : ℝ) + dist u.snd v.snd ^ (2 : ℝ) := by positivity
  rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_two, ← Real.rpow_mul hnn, one_div_mul_cancel (by norm_num),
    Real.rpow_one, Real.rpow_two, Real.rpow_two]

end PrivateHelpers

/-! ### Sleek Implies Round on Real-Line Subspaces -/

section RealLineTheorem

private lemma mem_closure_ball_of_isSleek_real_subspace_lt (S : Set ℝ) [IsSleek S]
    [Nontrivial S] {x y : S} (hxy_lt : x.1 < y.1) : y ∈ closure (ball x (dist x y)) := by
  by_contra hnot
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds hnot)
  set ε : ℝ := min δ (y.1 - x.1)
  have hε_pos : 0 < ε := lt_min hδ_pos (sub_pos.mpr hxy_lt)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_le_diff : ε ≤ y.1 - x.1 := min_le_right _ _
  have hleft_empty : ∀ w : S, w.1 ∈ Ioo (y.1 - ε) (y.1 + ε) → y.1 ≤ w.1 := by
    intro w hw
    by_contra! hw_lt
    have hw_ball_y : w ∈ ball y δ := by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt), neg_sub]
      linarith [hw.1]
    have hw_ball_x : w ∈ ball x (dist x y) := by
      rw [mem_ball', Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_neg (sub_neg.mpr hxy_lt), neg_sub,
        abs_of_neg (sub_neg.mpr (by linarith [hw.1] : x.1 < w.1)), neg_sub]
      linarith
    exact (hδ_disj hw_ball_y) (subset_closure hw_ball_x)
  obtain ⟨seq, hseq_ne, hseq_tend⟩ := IsSleek.exists_seq_ne_tendsto y
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hseq_tend (ball_mem_nhds y (half_pos hε_pos)))
  let z : S := seq N
  have hz_ball : dist z y < ε / 2 := mem_ball.mp (hN N le_rfl)
  have hz_abs : |z.1 - y.1| < ε / 2 := by simpa [Subtype.dist_eq, Real.dist_eq] using hz_ball
  have hz_mem : z.1 ∈ Ioo (y.1 - ε) (y.1 + ε) :=
    ⟨by linarith [(abs_lt.mp hz_abs).1], by linarith [(abs_lt.mp hz_abs).2]⟩
  have hz_gt : y.1 < z.1 :=
    lt_of_le_of_ne (hleft_empty z hz_mem) (Subtype.coe_ne_coe.mpr (hseq_ne N)).symm
  have hz_ub : z.1 < y.1 + ε / 2 := by linarith [(abs_lt.mp hz_abs).2]
  let U : Set S := {w : S | w.1 ∈ Ioo (y.1 - ε) (2 * z.1 - y.1)}
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hzU : z ∈ U := ⟨by linarith, by linarith⟩
  have hyU : y ∈ U := ⟨by linarith, by linarith⟩
  have hmax : IsMaxOn (dist z) U y := by
    intro w hw
    have hw_ge : y.1 ≤ w.1 :=
      hleft_empty w ⟨hw.1, by linarith [hw.2]⟩
    change dist z w ≤ dist z y
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hz_gt), abs_le]
    exact ⟨by linarith [hw.2], by linarith⟩
  exact not_isSleek_iff_exists_isOpen_isMaxOn.mpr ⟨z, U, hUo, hzU, y, hyU, hmax⟩ ‹IsSleek S›

/-- Any subspace of the real line that is sleek under the Euclidean metric is round. -/
theorem isRound_of_isSleek_real_subspace (S : Set ℝ) [IsSleek S] : IsRound S := by
  by_cases hsub : Subsingleton S
  · exact instIsRoundOfSubsingleton
  · have hnontriv : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    rw [isRound_iff_forall_ne_mem_closure_ball]
    intro x y hxy
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hxy) with hlt | hgt
    · exact mem_closure_ball_of_isSleek_real_subspace_lt S hlt
    · let Sneg : Set ℝ := Neg.neg '' S
      let e : S ≃ᵢ Sneg :=
        { toFun := fun w ↦ ⟨-w.1, ⟨w.1, w.2, rfl⟩⟩
          invFun := fun w ↦ ⟨-w.1, by
            obtain ⟨u, hu, hu_eq⟩ := w.2
            have hu' : -w.1 = u := by linarith
            exact hu' ▸ hu⟩
          left_inv := fun w ↦ Subtype.ext (neg_neg w.1)
          right_inv := fun w ↦ Subtype.ext (neg_neg w.1)
          isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
            simp only [Subtype.dist_eq, Real.dist_eq]
            rw [show -u.1 - -v.1 = -(u.1 - v.1) by ring, abs_neg] }
      have hSleekNeg : IsSleek Sneg := (IsometryEquiv.isSleek_iff e).mp ‹IsSleek S›
      have hNontrivNeg : Nontrivial Sneg := e.injective.nontrivial
      have hx_lt : (e x).1 < (e y).1 := by
        change -x.1 < -y.1
        linarith
      have hcl : e y ∈ closure (ball (e x) (dist (e x) (e y))) :=
        mem_closure_ball_of_isSleek_real_subspace_lt Sneg hx_lt
      have himg : closure (ball (e x) (dist (e x) (e y))) =
          e.toHomeomorph '' closure (ball x (dist x y)) := by
        rw [e.toHomeomorph.image_closure, e.coe_toHomeomorph, e.image_ball, e.dist_eq]
      rw [himg] at hcl
      obtain ⟨w, hw, hweq⟩ := hcl
      exact e.injective hweq ▸ hw

end RealLineTheorem

/-! ### Real-Line Examples -/

section RealLineExamples

/-- The rational numbers viewed as a subspace of `ℝ` form a round metric space. -/
theorem isRound_rat_range : IsRound ↥(Set.range ((↑) : ℚ → ℝ)) :=
  Dense.isRound Rat.denseRange_cast

/-- The rational numbers viewed as a subspace of `ℝ` form a sleek metric space. -/
theorem isSleek_rat_range : IsSleek ↥(Set.range ((↑) : ℚ → ℝ)) :=
  Dense.isSleek Rat.denseRange_cast

private noncomputable def ratCastRangeIsometryEquiv : ℚ ≃ᵢ ↥(Set.range ((↑) : ℚ → ℝ)) where
  toEquiv := Equiv.ofInjective ((↑) : ℚ → ℝ) Rat.cast_injective
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (p : ℝ) (q : ℝ) = dist p q
    exact (Rat.dist_cast p q).symm

/-- The rational line `ℚ` is a round metric space. -/
scoped instance instIsRoundRat : IsRound ℚ :=
  (IsometryEquiv.isRound_iff ratCastRangeIsometryEquiv).mpr isRound_rat_range

/-- The rational line `ℚ` is a sleek metric space. -/
scoped instance instIsSleekRat : IsSleek ℚ :=
  (IsometryEquiv.isSleek_iff ratCastRangeIsometryEquiv).mpr isSleek_rat_range

/-- The open unit interval `(0, 1)` in `ℝ` is a round metric space. -/
theorem isRound_Ioo_zero_one : IsRound ↥(Ioo (0 : ℝ) 1) :=
  IsOpen.isRound isOpen_Ioo

/-- The open unit interval `(0, 1)` in `ℝ` is a sleek metric space. -/
theorem isSleek_Ioo_zero_one : IsSleek ↥(Ioo (0 : ℝ) 1) :=
  IsOpen.isSleek isOpen_Ioo

/-- The closed unit interval `[0, 1]` in `ℝ` is a round metric space. -/
theorem isRound_Icc_zero_one : IsRound ↥(Icc (0 : ℝ) 1) := by
  have hcomp : CompleteSpace ↥(Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  exact isRound_of_complete_isMengerConvex

/-- The closed unit interval `[0, 1]` in `ℝ` is not a sleek metric space. -/
theorem not_isSleek_Icc_zero_one : ¬ IsSleek ↥(Icc (0 : ℝ) 1) := by
  have hcomp : CompactSpace ↥(Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hnontriv : Nontrivial ↥(Icc (0 : ℝ) 1) :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  exact not_isSleek_of_compactSpace

/-- The half-open unit interval `(0, 1]` in `ℝ` is not a sleek metric space. -/
theorem not_isSleek_Ioc_zero_one : ¬ IsSleek ↥(Ioc (0 : ℝ) 1) := by
  intro hSleek
  let p : ↥(Ioc (0 : ℝ) 1) := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : ↥(Ioc (0 : ℝ) 1) := ⟨1, by norm_num, le_rfl⟩
  have hclosed : closedBall p (1 / 2) = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [w.2.1], by linarith [w.2.2]⟩
  have hq_int : q ∈ interior (closedBall p (1 / 2)) := by
    rw [hclosed, interior_univ]
    trivial
  rw [interior_closedBall_eq_of_isSleek p (by norm_num), mem_ball, Subtype.dist_eq, Real.dist_eq]
    at hq_int
  change |1 - (1 / 2 : ℝ)| < 1 / 2 at hq_int
  norm_num at hq_int

/-- The disjoint union of intervals `[0, 1] ∪ [2, 3]` in `ℝ` is not metrically round. -/
theorem not_isMetricallyRound_Icc_union_Icc :
    ¬ TopologicalSpace.IsMetricallyRound ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) := by
  let A : Set ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) := Subtype.val ⁻¹' Icc (0 : ℝ) 1
  let K : Set ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) := Subtype.val ⁻¹' Icc (2 : ℝ) 3
  have hcomp : CompactSpace ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  have hAc : IsClosed A := isClosed_Icc.preimage continuous_subtype_val
  have hKc : IsClosed K := isClosed_Icc.preimage continuous_subtype_val
  refine TopologicalSpace.not_isMetricallyRound_of_union_isClosed_isCompact ?_ ?_ ?_ ?_
    hAc hKc hKc.isCompact
  · ext w
    rcases w.2 with hw | hw
    · simp [A, K, hw]
    · simp [A, K, hw]
  · exact ⟨⟨0, Or.inl (left_mem_Icc.mpr zero_le_one)⟩, left_mem_Icc.mpr zero_le_one⟩
  · exact ⟨⟨2, Or.inr (left_mem_Icc.mpr (by norm_num))⟩, left_mem_Icc.mpr (by norm_num)⟩
  · exact disjoint_left.mpr fun w hwA hwK ↦ by linarith [hwA.2, hwK.1]

/-- The disjoint union of intervals `[0, 1] ∪ [2, 3]` in `ℝ` is not metrically sleek. -/
theorem not_isMetricallySleek_Icc_union_Icc :
    ¬ TopologicalSpace.IsMetricallySleek ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) := by
  have hcomp : CompactSpace ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  have hnontriv : Nontrivial ↥(Icc (0 : ℝ) 1 ∪ Icc 2 3) :=
    ⟨⟨0, Or.inl (left_mem_Icc.mpr zero_le_one)⟩, ⟨2, Or.inr (left_mem_Icc.mpr (by norm_num))⟩,
      fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv⟩
  exact TopologicalSpace.not_isMetricallySleek_of_compactSpace

end RealLineExamples

/-! ### Planar Euclidean Examples on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarExamples

/-- The unit circle in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarUnitCircle : Set (EuclideanSpace ℝ (Fin 2)) := sphere 0 1

/-- Definitional equality for `Metric.planarUnitCircle`. -/
theorem planarUnitCircle_def : planarUnitCircle = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Coordinate characterization of membership in `Metric.planarUnitCircle`. -/
@[simp, grind =]
theorem mem_planarUnitCircle_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarUnitCircle ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [planarUnitCircle_def, EuclideanSpace.sphere_zero_eq 1 zero_le_one, mem_ofPred_eq,
    Fin.sum_univ_two, one_pow]

/-- The closed horizontal segment `[-1, 1] × {0}` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarHorizontalSegment : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Icc (-1) 1 ∧ v 1 = 0}

/-- Definitional equality for `Metric.planarHorizontalSegment`. -/
theorem planarHorizontalSegment_def :
    planarHorizontalSegment = {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Icc (-1) 1 ∧ v 1 = 0} := rfl

/-- Coordinate characterization of membership in `Metric.planarHorizontalSegment`. -/
@[simp, grind =]
theorem mem_planarHorizontalSegment_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarHorizontalSegment ↔ v 0 ∈ Icc (-1) 1 ∧ v 1 = 0 := Iff.rfl

private lemma planarUnitCircle_exists_mem_ball_of_eq_neg {x y : ↥planarUnitCircle}
    (hantip : y.1 = -x.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball x (dist x y), dist y z < ε := by
  have hx_sq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := mem_planarUnitCircle_iff.mp x.2
  have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  let s : ℝ := min 1 (ε / 3)
  have hs_pos : 0 < s := lt_min zero_lt_one (by positivity)
  have hs_le : s ≤ ε / 3 := min_le_right _ _
  let xPerp : EuclideanSpace ℝ (Fin 2) := !₂[-x.1 1, x.1 0]
  let a : ℝ := (1 - s ^ 2) / (1 + s ^ 2)
  let b : ℝ := 2 * s / (1 + s ^ 2)
  let v : EuclideanSpace ℝ (Fin 2) := a • y.1 + b • xPerp
  have hden_pos : 0 < 1 + s ^ 2 := by positivity
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b]
    field_simp
    ring
  have hv0 : v 0 = a * (-x.1 0) + b * (-x.1 1) := by
    simp [v, hantip, xPerp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hv1 : v 1 = a * (-x.1 1) + b * x.1 0 := by
    simp [v, hantip, xPerp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hv_mem : v ∈ planarUnitCircle := by
    rw [mem_planarUnitCircle_iff, hv0, hv1]
    calc
      (a * (-x.1 0) + b * (-x.1 1)) ^ 2 + (a * (-x.1 1) + b * x.1 0) ^ 2
        = (a ^ 2 + b ^ 2) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
      _ = 1 := by rw [hab_sq, hx_sq, mul_one]
  have hdist_xy : dist x y = 2 := by
    rw [Subtype.dist_eq, hantip, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x.1, norm_smul,
      Real.norm_of_nonneg zero_le_two, hx_norm, mul_one]
  have hdist_xv : dist x.1 v < 2 := by
    rw [← sq_lt_sq₀ dist_nonneg zero_le_two, dist_sq_fin2, hv0, hv1]
    have hsq_id :
        (x.1 0 - (a * (-x.1 0) + b * (-x.1 1))) ^ 2 +
          (x.1 1 - (a * (-x.1 1) + b * x.1 0)) ^ 2 =
        ((1 + a) ^ 2 + b ^ 2) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
    rw [hsq_id, hx_sq, mul_one]
    have hval : (1 + a) ^ 2 + b ^ 2 = 4 / (1 + s ^ 2) := by
      simp only [a, b]
      field_simp
      ring
    rw [hval, div_lt_iff₀ hden_pos]
    nlinarith [sq_pos_of_pos hs_pos]
  have hdist_vy : dist v y.1 < ε := by
    have hlt_2s : dist v y.1 < 2 * s := by
      rw [← sq_lt_sq₀ dist_nonneg (by positivity), dist_sq_fin2, hv0, hv1,
        show y.1 0 = -x.1 0 by rw [hantip]; simp,
        show y.1 1 = -x.1 1 by rw [hantip]; simp]
      have hsq_id :
          (a * (-x.1 0) + b * (-x.1 1) - -x.1 0) ^ 2 +
            (a * (-x.1 1) + b * x.1 0 - -x.1 1) ^ 2 =
          ((a - 1) ^ 2 + b ^ 2) * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
      rw [hsq_id, hx_sq, mul_one]
      have hval : (a - 1) ^ 2 + b ^ 2 = 4 * s ^ 2 / (1 + s ^ 2) := by
        simp only [a, b]
        field_simp
        ring
      rw [hval, div_lt_iff₀ hden_pos]
      nlinarith [sq_pos_of_pos hs_pos]
    linarith
  refine ⟨⟨v, hv_mem⟩, ?_, ?_⟩
  · rw [mem_ball', Subtype.dist_eq, hdist_xy]
    exact hdist_xv
  · rw [dist_comm, Subtype.dist_eq]
    exact hdist_vy

private lemma planarUnitCircle_dot_bounds {x y : ↥planarUnitCircle}
    (hxy : x ≠ y) (hantip : y.1 ≠ -x.1) :
    -1 < x.1 0 * y.1 0 + x.1 1 * y.1 1 ∧ x.1 0 * y.1 0 + x.1 1 * y.1 1 < 1 := by
  have hx_sq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := mem_planarUnitCircle_iff.mp x.2
  have hy_sq : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := mem_planarUnitCircle_iff.mp y.2
  constructor
  · have hne : x.1 + y.1 ≠ 0 := fun h ↦ hantip (eq_neg_of_add_eq_zero_right h)
    have hpos : 0 < ‖x.1 + y.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hpos
    have hid : (x.1 + y.1) 0 ^ 2 + (x.1 + y.1) 1 ^ 2 =
        (x.1 0 ^ 2 + x.1 1 ^ 2) + (y.1 0 ^ 2 + y.1 1 ^ 2) +
          2 * (x.1 0 * y.1 0 + x.1 1 * y.1 1) := by
      simp [PiLp.add_apply]; ring
    rw [hid, hx_sq, hy_sq] at hpos
    linarith
  · have hpos : 0 < dist x.1 y.1 ^ 2 := sq_pos_of_pos (dist_pos.mpr (Subtype.coe_ne_coe.mpr hxy))
    rw [dist_sq_fin2] at hpos
    have hid : (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 =
        (x.1 0 ^ 2 + x.1 1 ^ 2) + (y.1 0 ^ 2 + y.1 1 ^ 2) -
          2 * (x.1 0 * y.1 0 + x.1 1 * y.1 1) := by
      ring
    rw [hid, hx_sq, hy_sq] at hpos
    linarith

private lemma planarUnitCircle_exists_mem_ball_of_ne_neg {x y : ↥planarUnitCircle}
    (hxy : x ≠ y) (hantip : y.1 ≠ -x.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball x (dist x y), dist y z < ε := by
  have hx_sq : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := mem_planarUnitCircle_iff.mp x.2
  have hy_sq : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := mem_planarUnitCircle_iff.mp y.2
  have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy_norm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  let t : ℝ := 1 - min (1 / 4) (ε / 5)
  have ht_lt : t < 1 := by
    linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : 0 < ε / 5)]
  have ht_ge : 3 / 4 ≤ t := by linarith [min_le_left (1 / 4 : ℝ) (ε / 5)]
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_le : 1 - t ≤ ε / 5 := by linarith [min_le_right (1 / 4 : ℝ) (ε / 5)]
  let u : EuclideanSpace ℝ (Fin 2) := (1 - t) • x.1 + t • y.1
  let c : ℝ := x.1 0 * y.1 0 + x.1 1 * y.1 1
  obtain ⟨hc_gt, hc_lt⟩ := planarUnitCircle_dot_bounds hxy hantip
  have hu_sq : ‖u‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hid : u 0 ^ 2 + u 1 ^ 2 =
        (1 - t) ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) +
          2 * t * (1 - t) * c + t ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2) := by
      simp [u, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hid, hx_sq, hy_sq]
    ring
  have hu_gt_2t1 : 2 * t - 1 < ‖u‖ := by
    rw [← sq_lt_sq₀ (by linarith) (norm_nonneg u), hu_sq]
    nlinarith [mul_pos (by linarith : 0 < t) h1t_pos]
  have hu_pos : 0 < ‖u‖ := by linarith
  have hu_lt_one : ‖u‖ < 1 := by
    rw [← sq_lt_sq₀ (norm_nonneg u) zero_le_one, hu_sq, one_pow]
    nlinarith [mul_pos (by linarith : 0 < t) h1t_pos]
  let v : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hv_mem : v ∈ planarUnitCircle := by
    rw [planarUnitCircle_def, mem_sphere_zero_iff_norm]
    exact hv_norm
  have hdiff_lt : |‖u‖ - t| < 1 - t := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc_abs : |c| ≤ 1 := abs_le.mpr ⟨hc_gt.le, hc_lt.le⟩
  have hmul_lt : c * (‖u‖ - t) < 1 - t := by
    calc
      c * (‖u‖ - t) ≤ |c * (‖u‖ - t)| := le_abs_self _
      _ = |c| * |‖u‖ - t| := abs_mul c (‖u‖ - t)
      _ ≤ 1 * |‖u‖ - t| := mul_le_mul_of_nonneg_right hc_abs (abs_nonneg _)
      _ < 1 - t := by linarith
  have hxv_lt : dist x.1 v < dist x.1 y.1 := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_fin2, dist_sq_fin2]
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := mem_planarUnitCircle_iff.mp hv_mem
    have hv0 : v 0 = ‖u‖⁻¹ * ((1 - t) * x.1 0 + t * y.1 0) := by
      simp [v, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hv1 : v 1 = ‖u‖⁻¹ * ((1 - t) * x.1 1 + t * y.1 1) := by
      simp [v, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hinner_v : x.1 0 * v 0 + x.1 1 * v 1 = ((1 - t) + t * c) / ‖u‖ := by
      rw [hv0, hv1, div_eq_inv_mul]
      calc
        x.1 0 * (‖u‖⁻¹ * ((1 - t) * x.1 0 + t * y.1 0)) +
            x.1 1 * (‖u‖⁻¹ * ((1 - t) * x.1 1 + t * y.1 1))
          = ‖u‖⁻¹ * ((1 - t) * (x.1 0 ^ 2 + x.1 1 ^ 2) + t * c) := by simp [c]; ring
        _ = ‖u‖⁻¹ * (1 - t + t * c) := by rw [hx_sq, mul_one]
    have hinner_gt : c < x.1 0 * v 0 + x.1 1 * v 1 := by
      rw [hinner_v, lt_div_iff₀ hu_pos]
      linarith
    calc
      (x.1 0 - v 0) ^ 2 + (x.1 1 - v 1) ^ 2
        = (x.1 0 ^ 2 + x.1 1 ^ 2) + (v 0 ^ 2 + v 1 ^ 2) - 2 * (x.1 0 * v 0 + x.1 1 * v 1) := by
          ring
      _ = 2 - 2 * (x.1 0 * v 0 + x.1 1 * v 1) := by rw [hx_sq, hv_sq]; norm_num
      _ < 2 - 2 * c := by linarith
      _ = (x.1 0 ^ 2 + x.1 1 ^ 2) + (y.1 0 ^ 2 + y.1 1 ^ 2) - 2 * c := by
          rw [hx_sq, hy_sq]; norm_num
      _ = (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 := by simp [c]; ring
  have hvy_lt : dist v y.1 < ε := by
    have hvu : dist v u = 1 - ‖u‖ := by
      have hsub : v - u = (‖u‖⁻¹ - 1) • u := by dsimp only [v]; rw [sub_smul, one_smul]
      have hinv_ge : 1 ≤ ‖u‖⁻¹ := (one_le_inv₀ hu_pos).mpr hu_lt_one.le
      calc
        dist v u = ‖(‖u‖⁻¹ - 1) • u‖ := by rw [dist_eq_norm, hsub]
        _ = |‖u‖⁻¹ - 1| * ‖u‖ := norm_smul _ u
        _ = (‖u‖⁻¹ - 1) * ‖u‖ := by rw [abs_of_nonneg (sub_nonneg.mpr hinv_ge)]
        _ = 1 - ‖u‖ := by rw [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul]
    have huy : dist u y.1 ≤ 2 * (1 - t) := by
      have hsub : u - y.1 = (1 - t) • (x.1 - y.1) := by dsimp only [u]; module
      calc
        dist u y.1 = ‖(1 - t) • (x.1 - y.1)‖ := by rw [dist_eq_norm, hsub]
        _ = (1 - t) * dist x.1 y.1 := by
            rw [norm_smul, Real.norm_of_nonneg h1t_pos.le, dist_eq_norm]
        _ ≤ (1 - t) * (‖x.1‖ + ‖y.1‖) := by gcongr; exact norm_sub_le x.1 y.1
        _ = 2 * (1 - t) := by rw [hx_norm, hy_norm]; ring
    linarith [dist_triangle v u y.1]
  refine ⟨⟨v, hv_mem⟩, ?_, ?_⟩
  · rw [mem_ball', Subtype.dist_eq]
    exact hxv_lt
  · rw [dist_comm, Subtype.dist_eq]
    exact hvy_lt

/-- The Euclidean unit circle in `EuclideanSpace ℝ (Fin 2)` is a round metric space. -/
theorem isRound_planarUnitCircle : IsRound ↥planarUnitCircle := by
  rw [isRound_iff_forall_ne_mem_closure_ball]
  intro x y hxy
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hantip : y.1 = -x.1
  · exact planarUnitCircle_exists_mem_ball_of_eq_neg hantip hε
  · exact planarUnitCircle_exists_mem_ball_of_ne_neg hxy hantip hε

/-- The closed horizontal segment `[-1, 1] × {0}` in `EuclideanSpace ℝ (Fin 2)` is a round
metric space. -/
theorem isRound_planarHorizontalSegment : IsRound ↥planarHorizontalSegment := by
  let e : ↥(Icc (-1 : ℝ) 1) ≃ᵢ ↥planarHorizontalSegment :=
    { toFun := fun t ↦ ⟨!₂[t.1, 0], by simp [t.2]⟩
      invFun := fun v ↦ ⟨v.1 0, (mem_planarHorizontalSegment_iff.mp v.2).1⟩
      left_inv := fun t ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by
        ext i
        fin_cases i
        · simp
        · simp [(mem_planarHorizontalSegment_iff.mp v.2).2])
      isometry_toFun := Isometry.of_dist_eq fun s t ↦ by
        rw [Subtype.dist_eq, Subtype.dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_fin2]
        simp [Real.dist_eq, sq_abs] }
  have hcomp : CompleteSpace ↥(Icc (-1 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have hround : IsRound ↥(Icc (-1 : ℝ) 1) := isRound_of_complete_isMengerConvex
  exact (IsometryEquiv.isRound_iff e).mp hround

/-- The intersection of `Metric.planarUnitCircle` and `Metric.planarHorizontalSegment` is not a
round metric space. -/
theorem not_isRound_planarUnitCircle_inter_segment :
    ¬ IsRound ↥(planarUnitCircle ∩ planarHorizontalSegment) := by
  let p : ↥(planarUnitCircle ∩ planarHorizontalSegment) :=
    ⟨!₂[-1, 0], ⟨by simp, by simp⟩⟩
  let q : ↥(planarUnitCircle ∩ planarHorizontalSegment) :=
    ⟨!₂[1, 0], ⟨by simp, by simp⟩⟩
  have hpq : p ≠ q := fun h ↦ by
    have hv := congrArg (fun w : ↥(planarUnitCircle ∩ planarHorizontalSegment) ↦ w.1 0) h
    simp [p, q] at hv
    norm_num at hv
  have hnontriv : Nontrivial ↥(planarUnitCircle ∩ planarHorizontalSegment) := ⟨p, q, hpq⟩
  have hsing : ({p} : Set ↥(planarUnitCircle ∩ planarHorizontalSegment)) = ball p 1 := by
    ext w
    rw [mem_singleton_iff, mem_ball, Subtype.dist_eq]
    constructor
    · rintro rfl
      rw [dist_self]
      exact zero_lt_one
    · intro hlt
      obtain ⟨hw_circ, hw_seg⟩ := w.2
      rw [mem_planarUnitCircle_iff] at hw_circ
      rw [mem_planarHorizontalSegment_iff] at hw_seg
      have hw0_sq : w.1 0 ^ 2 = 1 := by rw [hw_seg.2] at hw_circ; linarith
      have hw0_cases : w.1 0 = -1 ∨ w.1 0 = 1 := by
        rcases sq_eq_one_iff.mp hw0_sq with h1 | hm1
        · exact Or.inr h1
        · exact Or.inl hm1
      rcases hw0_cases with hneg | hpos
      · refine Subtype.ext ?_
        ext i
        fin_cases i
        · simp [p, hneg]
        · simp [p, hw_seg.2]
      · exfalso
        rw [← sq_lt_sq₀ dist_nonneg zero_le_one, dist_sq_fin2, one_pow] at hlt
        simp [p, hpos, hw_seg.2] at hlt
        norm_num at hlt
  have hopen : IsOpen ({p} : Set ↥(planarUnitCircle ∩ planarHorizontalSegment)) := by
    rw [hsing]
    exact isOpen_ball
  exact not_isRound_of_isOpen_singleton hopen

/-- The open right circular arc `{ (cos t, sin t) | t ∈ (-π/4, π/4) }` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRightArc : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ ↦ !₂[Real.cos t, Real.sin t]) '' Ioo (-Real.pi / 4) (Real.pi / 4)

/-- Definitional equality for `Metric.planarRightArc`. -/
theorem planarRightArc_def :
    planarRightArc =
      (fun t : ℝ ↦ !₂[Real.cos t, Real.sin t]) '' Ioo (-Real.pi / 4) (Real.pi / 4) := rfl

/-- Membership characterization for `Metric.planarRightArc`. -/
@[simp, grind =]
theorem mem_planarRightArc_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarRightArc ↔ ∃ t ∈ Ioo (-Real.pi / 4) (Real.pi / 4), !₂[Real.cos t, Real.sin t] = v :=
  Iff.rfl

/-- The open left circular arc `{ (cos t, sin t) | t ∈ (3π/4, 5π/4) }` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarLeftArc : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ ↦ !₂[Real.cos t, Real.sin t]) '' Ioo (3 * Real.pi / 4) (5 * Real.pi / 4)

/-- Definitional equality for `Metric.planarLeftArc`. -/
theorem planarLeftArc_def :
    planarLeftArc =
      (fun t : ℝ ↦ !₂[Real.cos t, Real.sin t]) '' Ioo (3 * Real.pi / 4) (5 * Real.pi / 4) := rfl

/-- Membership characterization for `Metric.planarLeftArc`. -/
@[simp, grind =]
theorem mem_planarLeftArc_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarLeftArc ↔
      ∃ t ∈ Ioo (3 * Real.pi / 4) (5 * Real.pi / 4), !₂[Real.cos t, Real.sin t] = v :=
  Iff.rfl

/-- The open right circular arc `Metric.planarRightArc` is a sleek metric space. -/
theorem isSleek_planarRightArc : IsSleek ↥planarRightArc := by
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro x y hxy
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := mem_planarRightArc_iff.mp x.2
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := mem_planarRightArc_iff.mp y.2
  have hne : φ ≠ θ := fun h ↦ hxy (Subtype.ext (by rw [← hφ_eq, ← hθ_eq, h]))
  let t : ℕ → ℝ := fun k ↦
    if φ < θ then θ + (Real.pi / 4 - θ) / (2 * ((k : ℝ) + 1))
    else θ - (θ - (-Real.pi / 4)) / (2 * ((k : ℝ) + 1))
  have ht_mem : ∀ k, t k ∈ Ioo (-Real.pi / 4) (Real.pi / 4) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    by_cases hlt : φ < θ
    · have hd_pos : 0 < Real.pi / 4 - θ := sub_pos.mpr hθ_mem.2
      have hdiv_pos : 0 < (Real.pi / 4 - θ) / (2 * ((k : ℝ) + 1)) := div_pos hd_pos hk_pos
      have hdiv_lt : (Real.pi / 4 - θ) / (2 * ((k : ℝ) + 1)) < Real.pi / 4 - θ :=
        div_lt_self hd_pos (by linarith)
      simp only [t, hlt, ↓reduceIte]
      exact ⟨by linarith [hθ_mem.1], by linarith⟩
    · have hd_pos : 0 < θ - (-Real.pi / 4) := sub_pos.mpr hθ_mem.1
      have hdiv_pos : 0 < (θ - (-Real.pi / 4)) / (2 * ((k : ℝ) + 1)) := div_pos hd_pos hk_pos
      have hdiv_lt : (θ - (-Real.pi / 4)) / (2 * ((k : ℝ) + 1)) < θ - (-Real.pi / 4) :=
        div_lt_self hd_pos (by linarith)
      simp only [t, hlt, ↓reduceIte]
      exact ⟨by linarith, by linarith [hθ_mem.2]⟩
  let z : ℕ → ↥planarRightArc := fun k ↦
    ⟨!₂[Real.cos (t k), Real.sin (t k)], mem_planarRightArc_iff.mpr ⟨t k, ht_mem k, rfl⟩⟩
  refine accPt_compl_closedBall_of_tendsto z ?_ fun k ↦ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht_tend : Tendsto t atTop (𝓝 θ) := by
      have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      by_cases hlt : φ < θ
      · have hfn : t = fun k : ℕ ↦ θ + ((Real.pi / 4 - θ) / 2) * (1 / ((k : ℝ) + 1)) := by
          funext k
          simp only [t, hlt, ↓reduceIte]
          field_simp
        rw [hfn]
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hzero)
      · have hfn : t = fun k : ℕ ↦ θ - ((θ - (-Real.pi / 4)) / 2) * (1 / ((k : ℝ) + 1)) := by
          funext k
          simp only [t, hlt, ↓reduceIte]
          field_simp
        rw [hfn]
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hzero)
    have hdist_eq : (fun k ↦ dist (z k) y) =
        fun k ↦ Real.sqrt (2 - 2 * Real.cos (t k - θ)) := by
      funext k
      rw [Subtype.dist_eq, dist_comm, ← hθ_eq]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by linarith [Real.cos_le_one (t k - θ)]) dist_nonneg]
      exact (dist_sq_cos_sin θ (t k)).symm
    rw [hdist_eq]
    have hcont : Continuous fun s : ℝ ↦ Real.sqrt (2 - 2 * Real.cos (s - θ)) :=
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.sub continuous_const)))).sqrt
    have hev : Real.sqrt (2 - 2 * Real.cos (θ - θ)) = 0 := by simp
    exact hev ▸ (hcont.tendsto θ).comp ht_tend
  · rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, Subtype.dist_eq, Subtype.dist_eq, ← hφ_eq, ← hθ_eq]
    change dist (!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))
        !₂[Real.cos θ, Real.sin θ] ^ 2 <
      dist (!₂[Real.cos φ, Real.sin φ] : EuclideanSpace ℝ (Fin 2))
        !₂[Real.cos (t k), Real.sin (t k)] ^ 2
    rw [dist_sq_cos_sin φ θ, dist_sq_cos_sin φ (t k)]
    have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    by_cases hlt : φ < θ
    · have htk_gt : θ < t k := by
        simp only [t, hlt, ↓reduceIte]
        linarith [div_pos (sub_pos.mpr hθ_mem.2) hk_pos]
      have h1 : θ - φ ∈ Icc 0 Real.pi :=
        ⟨by linarith, by linarith [hφ_mem.1, hθ_mem.2]⟩
      have h2 : t k - φ ∈ Icc 0 Real.pi :=
        ⟨by linarith, by linarith [hφ_mem.1, (ht_mem k).2]⟩
      have hcos : Real.cos (t k - φ) < Real.cos (θ - φ) :=
        Real.strictAntiOn_cos h1 h2 (by linarith)
      linarith
    · have hgt : θ < φ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have htk_lt : t k < θ := by
        simp only [t, hlt, ↓reduceIte]
        linarith [div_pos (sub_pos.mpr hθ_mem.1) hk_pos]
      have h1 : φ - θ ∈ Icc 0 Real.pi :=
        ⟨by linarith, by linarith [hφ_mem.2, hθ_mem.1]⟩
      have h2 : φ - t k ∈ Icc 0 Real.pi :=
        ⟨by linarith, by linarith [hφ_mem.2, (ht_mem k).1]⟩
      have hcos : Real.cos (φ - t k) < Real.cos (φ - θ) :=
        Real.strictAntiOn_cos h1 h2 (by linarith)
      rw [← Real.cos_neg (θ - φ), neg_sub, ← Real.cos_neg (t k - φ), neg_sub]
      linarith

/-- The open left circular arc `Metric.planarLeftArc` is a sleek metric space. -/
theorem isSleek_planarLeftArc : IsSleek ↥planarLeftArc := by
  let e : ↥planarRightArc ≃ᵢ ↥planarLeftArc :=
    { toFun := fun v ↦ ⟨-v.1, by
        obtain ⟨t, ht, hvt⟩ := mem_planarRightArc_iff.mp v.2
        refine mem_planarLeftArc_iff.mpr ⟨t + Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [← hvt]
        ext i
        fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]⟩
      invFun := fun w ↦ ⟨-w.1, by
        obtain ⟨s, hs, hws⟩ := mem_planarLeftArc_iff.mp w.2
        refine mem_planarRightArc_iff.mpr
          ⟨s - Real.pi, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rw [← hws]
        ext i
        fin_cases i <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]⟩
      left_inv := fun v ↦ Subtype.ext (neg_neg v.1)
      right_inv := fun w ↦ Subtype.ext (neg_neg w.1)
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
        simp only [Subtype.dist_eq, dist_neg_neg] }
  exact (IsometryEquiv.isSleek_iff e).mp isSleek_planarRightArc

/-- The union `Metric.planarRightArc ∪ Metric.planarLeftArc` is not a sleek metric space. -/
theorem not_isSleek_planarRightArc_union_leftArc :
    ¬ IsSleek ↥(planarRightArc ∪ planarLeftArc) := by
  intro hSleek
  let p : ↥(planarRightArc ∪ planarLeftArc) := ⟨!₂[1, 0], Or.inl <|
    mem_planarRightArc_iff.mpr ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by ext i; fin_cases i <;> simp⟩⟩
  let q : ↥(planarRightArc ∪ planarLeftArc) := ⟨!₂[-1, 0], Or.inr <|
    mem_planarLeftArc_iff.mpr ⟨Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      by ext i; fin_cases i <;> simp⟩⟩
  have hclosed : closedBall p 2 = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    rw [mem_closedBall, Subtype.dist_eq, ← sq_le_sq₀ dist_nonneg zero_le_two, dist_sq_fin2]
    have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 := by
      rcases w.2 with hw | hw
      · obtain ⟨t, -, hwt⟩ := mem_planarRightArc_iff.mp hw
        rw [← hwt]
        change Real.cos t ^ 2 + Real.sin t ^ 2 = 1
        exact Real.cos_sq_add_sin_sq t
      · obtain ⟨t, -, hwt⟩ := mem_planarLeftArc_iff.mp hw
        rw [← hwt]
        change Real.cos t ^ 2 + Real.sin t ^ 2 = 1
        exact Real.cos_sq_add_sin_sq t
    have hw0_ge : -1 ≤ w.1 0 := by nlinarith [sq_nonneg (w.1 1), sq_nonneg (w.1 0 + 1)]
    have hp0 : p.1 0 = 1 := by simp [p]
    have hp1 : p.1 1 = 0 := by simp [p]
    rw [hp0, hp1]
    nlinarith
  have hq_int : q ∈ interior (closedBall p 2) := by
    rw [hclosed, interior_univ]
    trivial
  rw [interior_closedBall_eq_of_isSleek p zero_lt_two, mem_ball, Subtype.dist_eq,
    ← sq_lt_sq₀ dist_nonneg zero_le_two, dist_sq_fin2] at hq_int
  simp [p, q] at hq_int
  norm_num at hq_int

/-- Any subset of `EuclideanSpace ℝ (Fin 2)` whose membership depends only on the second coordinate
is a sleek metric space. -/
theorem isSleek_fst_unconstrained_planar (T : Set ℝ) :
    IsSleek ↥{v : EuclideanSpace ℝ (Fin 2) | v 1 ∈ T} :=
  isSleek_of_add_single_mem (0 : Fin 2) {v : EuclideanSpace ℝ (Fin 2) | v 1 ∈ T} fun v hv t ↦ by
    change (v + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 ∈ T
    simpa using hv

/-- The closed lower half-plane `ℝ × (-∞, 0]` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarLowerHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 ≤ 0}

/-- Definitional equality for `Metric.planarLowerHalfPlane`. -/
theorem planarLowerHalfPlane_def :
    planarLowerHalfPlane = {v : EuclideanSpace ℝ (Fin 2) | v 1 ≤ 0} := rfl

/-- Coordinate characterization of membership in `Metric.planarLowerHalfPlane`. -/
@[simp, grind =]
theorem mem_planarLowerHalfPlane_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarLowerHalfPlane ↔ v 1 ≤ 0 := Iff.rfl

/-- The closed right half-plane `[0, ∞) × ℝ` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarRightHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0}

/-- Definitional equality for `Metric.planarRightHalfPlane`. -/
theorem planarRightHalfPlane_def :
    planarRightHalfPlane = {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} := rfl

/-- Coordinate characterization of membership in `Metric.planarRightHalfPlane`. -/
@[simp, grind =]
theorem mem_planarRightHalfPlane_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarRightHalfPlane ↔ 0 ≤ v 0 := Iff.rfl

/-- The closed lower half-plane `Metric.planarLowerHalfPlane` is a sleek metric space. -/
theorem isSleek_planarLowerHalfPlane : IsSleek ↥planarLowerHalfPlane :=
  isSleek_fst_unconstrained_planar (Iic 0)

/-- The closed right half-plane `Metric.planarRightHalfPlane` is a sleek metric space. -/
theorem isSleek_planarRightHalfPlane : IsSleek ↥planarRightHalfPlane := by
  let e : ↥{v : EuclideanSpace ℝ (Fin 2) | v 1 ∈ Ici (0 : ℝ)} ≃ᵢ ↥planarRightHalfPlane :=
    { toFun := fun v ↦ ⟨!₂[v.1 1, v.1 0], show 0 ≤ (!₂[v.1 1, v.1 0] : EuclideanSpace ℝ (Fin 2)) 0
        from v.2⟩
      invFun := fun v ↦ ⟨!₂[v.1 1, v.1 0], mem_planarRightHalfPlane_iff.mp v.2⟩
      left_inv := fun v ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun v ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
        rw [Subtype.dist_eq, Subtype.dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
          dist_sq_fin2, dist_sq_fin2]
        change (u.1 1 - v.1 1) ^ 2 + (u.1 0 - v.1 0) ^ 2 =
          (u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2
        ring }
  exact (IsometryEquiv.isSleek_iff e).mp (isSleek_fst_unconstrained_planar (Ici 0))

/-- The closed fourth quadrant `Metric.planarLowerHalfPlane ∩ Metric.planarRightHalfPlane` is
not a sleek metric space. -/
theorem not_isSleek_planarLower_inter_rightHalfPlane :
    ¬ IsSleek ↥(planarLowerHalfPlane ∩ planarRightHalfPlane) := by
  intro hSleek
  let Q := planarLowerHalfPlane ∩ planarRightHalfPlane
  let p : ↥Q := ⟨!₂[1, -1], ⟨by simp, by simp⟩⟩
  let q : ↥Q := ⟨!₂[0, 0], ⟨by simp, by simp⟩⟩
  have hsub : ball q 1 ⊆ closedBall p (Real.sqrt 2) := by
    intro w hw
    rw [mem_ball, Subtype.dist_eq, ← sq_lt_sq₀ dist_nonneg zero_le_one, dist_sq_fin2, one_pow]
      at hw
    have hw_q : w.1 1 ≤ 0 ∧ 0 ≤ w.1 0 := w.2
    have hq0 : q.1 0 = 0 := by simp [q]
    have hq1 : q.1 1 = 0 := by simp [q]
    rw [hq0, hq1] at hw
    have hw0_lt : w.1 0 < 1 := by nlinarith [sq_nonneg (w.1 1)]
    have hw1_gt : -1 < w.1 1 := by nlinarith [sq_nonneg (w.1 0)]
    rw [mem_closedBall, Subtype.dist_eq, ← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt zero_le_two, dist_sq_fin2]
    have hp0 : p.1 0 = 1 := by simp [p]
    have hp1 : p.1 1 = -1 := by simp [p]
    rw [hp0, hp1]
    nlinarith [sq_nonneg (w.1 0 - 1), sq_nonneg (w.1 1 + 1)]
  have hq_int : q ∈ interior (closedBall p (Real.sqrt 2)) :=
    mem_interior.mpr ⟨ball q 1, hsub, isOpen_ball, mem_ball_self zero_lt_one⟩
  rw [interior_closedBall_eq_of_isSleek p (Real.sqrt_pos.mpr zero_lt_two), mem_ball,
    Subtype.dist_eq, ← sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two,
    dist_sq_fin2] at hq_int
  simp [p, q] at hq_int
  norm_num at hq_int

/-- The two-line subspace `ℝ × {0, 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarTwoLines : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 = 0 ∨ v 1 = 1}

/-- Definitional equality for `Metric.planarTwoLines`. -/
theorem planarTwoLines_def :
    planarTwoLines = {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0 ∨ v 1 = 1} := rfl

/-- Coordinate characterization of membership in `Metric.planarTwoLines`. -/
@[simp, grind =]
theorem mem_planarTwoLines_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ planarTwoLines ↔ v 1 = 0 ∨ v 1 = 1 := Iff.rfl

/-- The two-line subspace `Metric.planarTwoLines` is a sleek metric space. -/
theorem isSleek_planarTwoLines : IsSleek ↥planarTwoLines :=
  isSleek_fst_unconstrained_planar ({0, 1} : Set ℝ)

/-- The two-line subspace `Metric.planarTwoLines` is not a round metric space. -/
theorem not_isRound_planarTwoLines : ¬ IsRound ↥planarTwoLines := by
  intro hRound
  let p : ↥planarTwoLines := ⟨!₂[0, 0], Or.inl (by simp)⟩
  let q : ↥planarTwoLines := ⟨!₂[0, 1], Or.inr (by simp)⟩
  have hpq : p ≠ q := fun h ↦ by
    have hv := congrArg (fun w : ↥planarTwoLines ↦ w.1 1) h
    simp [p, q] at hv
  have hdist_pq : dist p q = 1 := by
    rw [Subtype.dist_eq, ← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_fin2]
    simp [p, q]
  have hcl := isRound_iff_forall_ne_mem_closure_ball.mp hRound hpq
  obtain ⟨w, hw_ball, hw_q⟩ := Metric.mem_closure_iff.mp hcl (1 / 2) (by norm_num)
  rw [mem_ball', Subtype.dist_eq, hdist_pq, ← sq_lt_sq₀ dist_nonneg zero_le_one, dist_sq_fin2,
    one_pow] at hw_ball
  have hp0 : p.1 0 = 0 := by simp [p]
  have hp1 : p.1 1 = 0 := by simp [p]
  rw [hp0, hp1] at hw_ball
  have hw1 : w.1 1 = 0 := by
    rcases mem_planarTwoLines_iff.mp w.2 with h0 | h1
    · exact h0
    · exfalso; rw [h1] at hw_ball; nlinarith [sq_nonneg (w.1 0)]
  rw [Subtype.dist_eq, ← sq_lt_sq₀ dist_nonneg (by norm_num), dist_sq_fin2] at hw_q
  have hq0 : q.1 0 = 0 := by simp [q]
  have hq1 : q.1 1 = 1 := by simp [q]
  rw [hq0, hq1, hw1] at hw_q
  nlinarith [sq_nonneg (w.1 0)]

/-- The closed horizontal strip `ℝ × [0, 1]` in `EuclideanSpace ℝ (Fin 2)` is sleek. -/
theorem isSleek_planarClosedStrip :
    IsSleek ↥{v : EuclideanSpace ℝ (Fin 2) | v 1 ∈ Icc (0 : ℝ) 1} :=
  isSleek_fst_unconstrained_planar (Icc 0 1)

/-- The half-open horizontal strip `ℝ × (0, 1]` in `EuclideanSpace ℝ (Fin 2)` is sleek. -/
theorem isSleek_planarHalfOpenStrip :
    IsSleek ↥{v : EuclideanSpace ℝ (Fin 2) | v 1 ∈ Ioc (0 : ℝ) 1} :=
  isSleek_fst_unconstrained_planar (Ioc 0 1)

end PlanarExamples

/-! ### Higher-Dimensional Separation in `EuclideanSpace ℝ (Fin n)` -/

section HigherDimExamples

/-- The family of parallel lines `ℝ × {1, 2, ..., n} × {0}^{n - 2}` in
`EuclideanSpace ℝ (Fin n)`. -/
def euclideanParallelLines (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (∀ i : Fin n, (i : ℕ) = 1 → ∃ k : Fin n, v i = (k : ℝ) + 1) ∧
    ∀ i : Fin n, 2 ≤ (i : ℕ) → v i = 0}

/-- Definitional equality for `Metric.euclideanParallelLines`. -/
theorem euclideanParallelLines_def (n : ℕ) :
    euclideanParallelLines n =
      {v : EuclideanSpace ℝ (Fin n) |
        (∀ i : Fin n, (i : ℕ) = 1 → ∃ k : Fin n, v i = (k : ℝ) + 1) ∧
          ∀ i : Fin n, 2 ≤ (i : ℕ) → v i = 0} := rfl

/-- Membership characterization for `Metric.euclideanParallelLines`. -/
@[simp, grind =]
theorem mem_euclideanParallelLines_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ euclideanParallelLines n ↔
      (∀ i : Fin n, (i : ℕ) = 1 → ∃ k : Fin n, v i = (k : ℝ) + 1) ∧
        ∀ i : Fin n, 2 ≤ (i : ℕ) → v i = 0 := Iff.rfl

/-- For `1 < n`, `Metric.euclideanParallelLines n` is a sleek metric space. -/
theorem isSleek_euclideanParallelLines {n : ℕ} (hn : 1 < n) :
    IsSleek ↥(euclideanParallelLines n) := by
  let j0 : Fin n := ⟨0, by omega⟩
  refine isSleek_of_add_single_mem j0 (euclideanParallelLines n) fun v hv t ↦ ?_
  rw [mem_euclideanParallelLines_iff] at hv ⊢
  constructor
  · intro i hi
    have hij : i ≠ j0 := fun h ↦ by subst h; simp [j0] at hi
    simpa [hij] using hv.1 i hi
  · intro i hi
    have hij : i ≠ j0 := fun h ↦ by subst h; simp [j0] at hi
    simpa [hij] using hv.2 i hi

/-- For `1 < n`, `Metric.euclideanParallelLines n` is not a round metric space. -/
theorem not_isRound_euclideanParallelLines {n : ℕ} (hn : 1 < n) :
    ¬ IsRound ↥(euclideanParallelLines n) := by
  intro hRound
  let i1 : Fin n := ⟨1, hn⟩
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, hn⟩
  have hv1_mem : EuclideanSpace.single i1 (1 : ℝ) ∈ euclideanParallelLines n := by
    rw [mem_euclideanParallelLines_iff]
    constructor
    · intro i hi
      have hii : i = i1 := Fin.ext hi
      subst hii
      exact ⟨k0, by simp [k0]⟩
    · intro i hi
      have hij : i ≠ i1 := fun h ↦ by subst h; simp [i1] at hi
      simp [hij]
  have hv2_mem : EuclideanSpace.single i1 (2 : ℝ) ∈ euclideanParallelLines n := by
    rw [mem_euclideanParallelLines_iff]
    constructor
    · intro i hi
      have hii : i = i1 := Fin.ext hi
      subst hii
      exact ⟨k1, by simp [k1]; norm_num⟩
    · intro i hi
      have hij : i ≠ i1 := fun h ↦ by subst h; simp [i1] at hi
      simp [hij]
  let p : ↥(euclideanParallelLines n) := ⟨EuclideanSpace.single i1 1, hv1_mem⟩
  let q : ↥(euclideanParallelLines n) := ⟨EuclideanSpace.single i1 2, hv2_mem⟩
  have hpq : p ≠ q := fun h ↦ by
    have hv := congrArg (fun w : ↥(euclideanParallelLines n) ↦ w.1 i1) h
    simp [p, q] at hv
  have hdist_pq : dist p q = 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub : EuclideanSpace.single i1 (1 : ℝ) - EuclideanSpace.single i1 (2 : ℝ) =
        EuclideanSpace.single i1 (-1 : ℝ) := by
      ext i
      by_cases hi : i = i1 <;> simp [hi]
      norm_num
    change ‖EuclideanSpace.single i1 (1 : ℝ) - EuclideanSpace.single i1 (2 : ℝ)‖ = 1
    rw [hsub]
    simp
  have hcl := isRound_iff_forall_ne_mem_closure_ball.mp hRound hpq
  obtain ⟨w, hw_ball, hw_q⟩ := Metric.mem_closure_iff.mp hcl (1 / 2) (by norm_num)
  rw [mem_ball', Subtype.dist_eq, hdist_pq] at hw_ball
  have hsq_p : dist (p.1 i1) (w.1 i1) ^ 2 ≤ dist p.1 w.1 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (dist (p.1 i) (w.1 i))) (Finset.mem_univ i1)
  have hi1_lt : dist (p.1 i1) (w.1 i1) < 1 := by
    have hlt_sq : dist (p.1 i1) (w.1 i1) ^ 2 < 1 ^ 2 :=
      hsq_p.trans_lt (sq_lt_sq' (by linarith [dist_nonneg (x := p.1) (y := w.1)]) hw_ball)
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hlt_sq
  obtain ⟨k, hk⟩ := (mem_euclideanParallelLines_iff.mp w.2).1 i1 rfl
  have hp_i1 : p.1 i1 = 1 := by simp [p]
  rw [hp_i1, hk, Real.dist_eq, show (1 : ℝ) - ((k : ℝ) + 1) = -(k : ℝ) by ring, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg k)] at hi1_lt
  have hk_nat : (k : ℕ) < 1 := by exact_mod_cast hi1_lt
  have hk0 : (k : ℕ) = 0 := Nat.lt_one_iff.mp hk_nat
  have hw_i1 : w.1 i1 = 1 := by rw [hk, hk0]; norm_num
  have hsq_q : dist (q.1 i1) (w.1 i1) ^ 2 ≤ dist q.1 w.1 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (dist (q.1 i) (w.1 i))) (Finset.mem_univ i1)
  have hq_i1 : q.1 i1 = 2 := by simp [q]
  have hdist_qi1 : dist (q.1 i1) (w.1 i1) = 1 := by
    rw [hq_i1, hw_i1, Real.dist_eq]
    norm_num
  rw [hdist_qi1, one_pow] at hsq_q
  have hqw_ge : 1 ≤ dist q.1 w.1 := by
    nlinarith [dist_nonneg (x := q.1) (y := w.1)]
  rw [Subtype.dist_eq] at hw_q
  linarith

/-- For every `n > 1`, `EuclideanSpace ℝ (Fin n)` admits a subspace that is sleek but not round.
-/
theorem exists_subspace_euclideanSpace_isSleek_and_not_isRound {n : ℕ} (hn : 1 < n) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), IsSleek S ∧ ¬ IsRound S :=
  ⟨euclideanParallelLines n, isSleek_euclideanParallelLines hn,
    not_isRound_euclideanParallelLines hn⟩

end HigherDimExamples

/-! ### Discrete-Real Product `ℝ_dis × ℝ` via Pairwise Unions -/

section DiscreteRealProduct

/-- A wrapper around `ℝ` carrying the discrete `{0, 1}` metric (`dist x y = 1` for `x ≠ y`). -/
@[ext]
structure DiscreteReal where
  /-- The underlying real coordinate. -/
  val : ℝ

/-- Decidable equality on `Metric.DiscreteReal`, inherited from `ℝ`. -/
noncomputable instance instDecidableEqDiscreteReal : DecidableEq DiscreteReal :=
  fun x y ↦ decidable_of_iff (x.val = y.val) DiscreteReal.ext_iff.symm

/-- `Metric.DiscreteReal` has at least two distinct points. -/
instance instNontrivialDiscreteReal : Nontrivial DiscreteReal :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg DiscreteReal.val h)⟩

/-- The discrete `{0, 1}` metric space structure on `Metric.DiscreteReal`. -/
noncomputable instance instMetricSpaceDiscreteReal : MetricSpace DiscreteReal where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp; split_ifs <;> norm_num
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · simp [hxz, hxy]; split_ifs <;> norm_num
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- Definitional formula for distance in `Metric.DiscreteReal`. -/
theorem DiscreteReal.dist_def (x y : DiscreteReal) :
    dist x y = if x = y then 0 else 1 := rfl

/-- Off-diagonal distance formula in `Metric.DiscreteReal`. -/
@[simp, grind =]
theorem DiscreteReal.dist_of_ne {x y : DiscreteReal} (h : x ≠ y) : dist x y = 1 := by
  simp [DiscreteReal.dist_def, h]

/-- In `Metric.DiscreteReal`, the open unit ball centered at `x` is the singleton `{x}`. -/
@[simp]
theorem DiscreteReal.ball_one (x : DiscreteReal) : ball x 1 = {x} := by
  ext y
  simp only [mem_ball, DiscreteReal.dist_def, mem_singleton_iff]
  split_ifs with h <;> simp [h]

/-- Every singleton in `Metric.DiscreteReal` is open. -/
theorem DiscreteReal.isOpen_singleton (x : DiscreteReal) : IsOpen ({x} : Set DiscreteReal) := by
  rw [← DiscreteReal.ball_one x]
  exact isOpen_ball

/-- `Metric.DiscreteReal` carries the discrete topology. -/
instance instDiscreteTopologyDiscreteReal : DiscreteTopology DiscreteReal :=
  discreteTopology_iff_isOpen_singleton.mpr DiscreteReal.isOpen_singleton

/-- The vertical slice `{x} × ℝ` inside the Euclidean product
`WithLp 2 (Metric.DiscreteReal × ℝ)`. -/
def discreteRealSlice (x : DiscreteReal) : Set (WithLp 2 (DiscreteReal × ℝ)) :=
  {p | p.ofLp.1 = x}

/-- Definitional equality for `Metric.discreteRealSlice`. -/
theorem discreteRealSlice_def (x : DiscreteReal) :
    discreteRealSlice x = {p : WithLp 2 (DiscreteReal × ℝ) | p.ofLp.1 = x} := rfl

/-- Membership characterization for `Metric.discreteRealSlice`. -/
@[simp, grind =]
theorem mem_discreteRealSlice_iff {x : DiscreteReal} {p : WithLp 2 (DiscreteReal × ℝ)} :
    p ∈ discreteRealSlice x ↔ p.ofLp.1 = x := Iff.rfl

/-- Every pairwise union `Metric.discreteRealSlice x ∪ Metric.discreteRealSlice y` is a sleek
metric space. -/
theorem isSleek_discreteRealSlice_union (x y : DiscreteReal) :
    IsSleek ↥(discreteRealSlice x ∪ discreteRealSlice y) := by
  rw [isSleek_iff_forall_ne_accPt_compl_closedBall]
  intro u v _
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let s : ℕ → ℝ := fun k ↦ if u.1.snd ≤ v.1.snd then v.1.snd + δ k else v.1.snd - δ k
  let z : ℕ → ↥(discreteRealSlice x ∪ discreteRealSlice y) :=
    fun k ↦ ⟨WithLp.toLp 2 (v.1.fst, s k), by simpa [discreteRealSlice] using v.2⟩
  refine accPt_compl_closedBall_of_tendsto z ?_ fun k ↦ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have hdist_eq : (fun k ↦ dist (z k) v) = δ := by
      funext k
      have hnonneg : 0 ≤ δ k := by positivity
      rw [← sq_eq_sq₀ dist_nonneg hnonneg, Subtype.dist_eq, withLp_prod_dist_sq]
      have hfst : dist (z k).1.fst v.1.fst = 0 := by
        change dist v.1.fst v.1.fst = 0
        exact dist_self _
      have hsnd : dist (z k).1.snd v.1.snd ^ 2 = δ k ^ 2 := by
        change dist (s k) v.1.snd ^ 2 = δ k ^ 2
        rw [Real.dist_eq]
        by_cases huv : u.1.snd ≤ v.1.snd <;> simp [s, huv, abs_of_nonneg hnonneg]
      rw [hfst, hsnd, zero_pow two_ne_zero, zero_add]
    rw [hdist_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, Subtype.dist_eq, Subtype.dist_eq,
      withLp_prod_dist_sq, withLp_prod_dist_sq]
    have hfst : (z k).1.fst = v.1.fst := rfl
    have hsnd : (z k).1.snd = s k := rfl
    rw [hfst, hsnd]
    have hsnd_lt : dist u.1.snd v.1.snd < dist u.1.snd (s k) :=
      real_dist_lt_perturb u.1.snd v.1.snd (δ k) (by positivity)
    have hsnd_sq : dist u.1.snd v.1.snd ^ 2 < dist u.1.snd (s k) ^ 2 :=
      sq_lt_sq' (by linarith [dist_nonneg (x := u.1.snd) (y := v.1.snd)]) hsnd_lt
    linarith

/-- Every single vertical slice `Metric.discreteRealSlice x` is a sleek metric space. -/
theorem isSleek_discreteRealSlice (x : DiscreteReal) : IsSleek ↥(discreteRealSlice x) := by
  have h := isSleek_discreteRealSlice_union x x
  rwa [union_self] at h

/-- The Euclidean product `WithLp 2 (Metric.DiscreteReal × ℝ)` is a sleek metric space. -/
instance instIsSleekDiscreteRealProd : IsSleek (WithLp 2 (DiscreteReal × ℝ)) := by
  have hunion : IsSleek ↥(⋃ x : DiscreteReal, discreteRealSlice x) :=
    isSleek_iUnion_of_pairwise_union discreteRealSlice isSleek_discreteRealSlice_union
  let e : WithLp 2 (DiscreteReal × ℝ) ≃ᵢ ↥(⋃ x : DiscreteReal, discreteRealSlice x) :=
    { toFun := fun p ↦ ⟨p, mem_iUnion.mpr ⟨p.ofLp.1, rfl⟩⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact (IsometryEquiv.isSleek_iff e).mpr hunion

/-- The Euclidean product `WithLp 2 (Metric.DiscreteReal × ℝ)` is not a round metric space. -/
theorem not_isRound_discreteRealProd : ¬ IsRound (WithLp 2 (DiscreteReal × ℝ)) := by
  intro hRound
  let p : WithLp 2 (DiscreteReal × ℝ) := WithLp.toLp 2 (⟨0⟩, (0 : ℝ))
  let q : WithLp 2 (DiscreteReal × ℝ) := WithLp.toLp 2 (⟨1⟩, (0 : ℝ))
  have hpq : p ≠ q := fun h ↦ by
    have hv := congrArg (fun w : WithLp 2 (DiscreteReal × ℝ) ↦ w.fst.val) h
    simp [p, q] at hv
  have hdist_pq : dist p q = 1 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, withLp_prod_dist_sq]
    have hfst_ne : p.fst ≠ q.fst := fun h ↦
      zero_ne_one (congrArg DiscreteReal.val h)
    have hfst_d : dist p.fst q.fst = 1 := DiscreteReal.dist_of_ne hfst_ne
    have hsnd_d : dist p.snd q.snd = 0 := dist_self 0
    rw [hfst_d, hsnd_d]
    norm_num
  have hcl := isRound_iff_forall_ne_mem_closure_ball.mp hRound hpq
  obtain ⟨w, hw_ball, hw_q⟩ := Metric.mem_closure_iff.mp hcl (1 / 2) (by norm_num)
  rw [mem_ball', hdist_pq] at hw_ball
  have hpw_fst : dist p.fst w.fst < 1 := (WithLp.dist_fst_le p w).trans_lt hw_ball
  have hwfst : w.fst = p.fst := by
    by_contra hne
    rw [DiscreteReal.dist_of_ne (Ne.symm hne)] at hpw_fst
    exact lt_irrefl 1 hpw_fst
  have hqw_ge : 1 ≤ dist q w := by
    have hne : q.fst ≠ w.fst := by
      rw [hwfst]
      exact fun h ↦ one_ne_zero (congrArg DiscreteReal.val h)
    calc
      1 = dist q.fst w.fst := (DiscreteReal.dist_of_ne hne).symm
      _ ≤ dist q w := WithLp.dist_fst_le q w
  linarith

end DiscreteRealProduct

end Metric

end Papers.arxiv_2108_11203
