module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel van den Berg, Andrea Malchiodi, "On
   some variational problems involving capacity, torsional rigidity, perimeter and measure",
   arXiv:2109.04915 (v2), https://arxiv.org/abs/2109.04915, DOI:
   https://doi.org/10.1515/acv-2021-0076. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04915.Section4.Theorem8Bounds

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Section 4, Part 3: Planar Jung Theorem (`arXiv:2109.04915v2`)

Proves Jung's theorem in `ℝ²` (`exists_closedBall_diam_div_sqrt_three`) and the resulting upper
bound `logCap (closure Ω) ≤ Metric.diam Ω / √3` (`logCap_closure_le_diam_div_sqrt_three`) used in
Theorem 7(iii) (``, `(e95)`).
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-- **Jung's theorem in `ℝ²`**: every nonempty compact planar set `K` is covered by a closed disk
of radius `Metric.diam K / √3`. -/
theorem exists_closedBall_diam_div_sqrt_three {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2), K ⊆ Metric.closedBall x₀ (Metric.diam K / Real.sqrt 3) := by
  set D : ℝ := Metric.diam K
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  let p₀ : EuclideanSpace ℝ (Fin 2) := hK_ne.some
  have hp₀ : p₀ ∈ K := hK_ne.some_mem
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · refine ⟨p₀, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, ← hD0, zero_div]
    exact (Metric.dist_le_diam_of_mem hK_comp.isBounded hy hp₀).trans hD0.symm.le
  · let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ sSup ((dist x ·) '' K)
    have hR_att : ∀ x, ∃ y ∈ K, dist x y = R x := fun x ↦ by
      obtain ⟨y, hy, hy_max⟩ := hK_comp.exists_isMaxOn hK_ne
        (continuous_const.dist continuous_id).continuousOn
      refine ⟨y, hy, le_antisymm ?_ ?_⟩
      · exact le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove ⟨y, hy, rfl⟩
      · exact csSup_le ⟨dist x y, y, hy, rfl⟩ fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ hy_max hz
    have hR_le : ∀ x y, R x ≤ R y + dist x y := fun x y ↦ by
      obtain ⟨z, hz, hzx⟩ := hR_att x
      rw [← hzx]
      have hzy : dist y z ≤ R y :=
        le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove ⟨z, hz, rfl⟩
      linarith [dist_triangle x y z]
    have hR_cont : Continuous R :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
        exact ⟨by linarith [hR_le y x, dist_comm x y], by linarith [hR_le x y]⟩).continuous
    obtain ⟨x₀, -, hx₀_min⟩ := (isCompact_closedBall p₀ D).exists_isMinOn
      ⟨p₀, Metric.mem_closedBall_self hD_nn⟩ hR_cont.continuousOn
    have hRx₀_min : ∀ x : EuclideanSpace ℝ (Fin 2), R x₀ ≤ R x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall p₀ D
      · exact hx₀_min hx
      · have hx_gt : D < dist x p₀ := by simpa [Metric.mem_closedBall] using hx
        have hRp₀ : R p₀ ≤ D := by
          obtain ⟨z, hz, hzp₀⟩ := hR_att p₀
          rw [← hzp₀]; exact Metric.dist_le_diam_of_mem hK_comp.isBounded hp₀ hz
        have hRx_ge : dist x p₀ ≤ R x :=
          le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove ⟨p₀, hp₀, rfl⟩
        exact (hx₀_min (Metric.mem_closedBall_self hD_nn)).trans
          (hRp₀.trans (hx_gt.le.trans hRx_ge))
    set R₀ : ℝ := R x₀
    have hR₀_pos : 0 < R₀ := by
      obtain ⟨y₁, hy₁, y₂, hy₂, hlt⟩ : ∃ y₁ ∈ K, ∃ y₂ ∈ K, D / 2 < dist y₁ y₂ := by
        by_contra! hle
        have hdiam : D ≤ D / 2 := Metric.diam_le_of_forall_dist_le (by positivity) hle
        linarith
      have h1 : dist x₀ y₁ ≤ R₀ :=
        le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove ⟨y₁, hy₁, rfl⟩
      have h2 : dist x₀ y₂ ≤ R₀ :=
        le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove ⟨y₂, hy₂, rfl⟩
      have htri : dist y₁ y₂ ≤ dist x₀ y₁ + dist x₀ y₂ := by
        rw [dist_comm x₀ y₁]; exact dist_triangle y₁ x₀ y₂
      linarith
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ K | dist x₀ y = R₀}
    have hC_ne : C.Nonempty := by obtain ⟨y, hy, hyR⟩ := hR_att x₀; exact ⟨y, hy, hyR⟩
    have hC_comp : IsCompact C :=
      hK_comp.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
    have hx₀_mem : x₀ ∈ convexHull ℝ C := by
      by_contra hx₀_nmem
      obtain ⟨f, c, hfx₀, hfC⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ C)
        hC_comp.convexHull.isClosed hx₀_nmem
      let w : EuclideanSpace ℝ (Fin 2) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm f
      have hfz : ∀ z, ⟪w, z⟫_ℝ = f z := fun z ↦
        congrArg (fun g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ g z)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).apply_symm_apply f)
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        obtain ⟨y₀, hy₀⟩ := hC_ne
        have hlt1 := hfC y₀ (subset_convexHull ℝ C hy₀)
        rw [← hfz, hw0, inner_zero_left] at hfx₀ hlt1
        linarith
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hnw).le, inv_mul_cancel₀ hnw.ne']
      let δ : ℝ := (c - f x₀) / ‖w‖
      have hδ : 0 < δ := div_pos (sub_pos.mpr hfx₀) hnw
      have huC : ∀ y ∈ C, δ < ⟪y - x₀, u⟫_ℝ := fun y hy ↦ by
        have hfy : c < f y := hfC y (subset_convexHull ℝ C hy)
        have hin : ⟪y - x₀, u⟫_ℝ = (f y - f x₀) / ‖w‖ := by
          rw [real_inner_comm, real_inner_smul_left, inner_sub_right, hfz, hfz, div_eq_inv_mul]
        rw [hin]; exact div_lt_div_of_pos_right (by linarith) hnw
      let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y ∈ K | ⟪y - x₀, u⟫_ℝ ≤ δ / 2}
      obtain ⟨m, hm_lt, hmS₁⟩ : ∃ m : ℝ, m < R₀ ∧ ∀ y ∈ S₁, dist x₀ y ≤ m := by
        rcases S₁.eq_empty_or_nonempty with hS₁e | hS₁ne
        · exact ⟨R₀ / 2, by linarith, fun y hy ↦ by simp [hS₁e] at hy⟩
        · have hS₁_closed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ⟪y - x₀, u⟫_ℝ ≤ δ / 2} :=
            isClosed_le ((continuous_id.sub continuous_const).inner continuous_const)
              continuous_const
          have hS₁_comp : IsCompact S₁ := hK_comp.inter_right hS₁_closed
          obtain ⟨yₘ, hyₘ, hmax⟩ := hS₁_comp.exists_isMaxOn hS₁ne
            (continuous_const.dist continuous_id).continuousOn
          have hyₘ_lt : dist x₀ yₘ < R₀ := by
            have hyₘ_le : dist x₀ yₘ ≤ R₀ :=
              le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove
                ⟨yₘ, hyₘ.1, rfl⟩
            refine lt_of_le_of_ne hyₘ_le fun heq ↦ ?_
            have := huC yₘ ⟨hyₘ.1, heq⟩
            linarith [hyₘ.2]
          exact ⟨dist x₀ yₘ, hyₘ_lt, fun _ hy ↦ hmax hy⟩
      let ε : ℝ := min (δ / 2) ((R₀ - m) / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      let x₁ : EuclideanSpace ℝ (Fin 2) := x₀ + ε • u
      have hx₁_lt : R x₁ < R₀ := by
        obtain ⟨y, hyK, hyR⟩ := hR_att x₁
        rw [← hyR]
        by_cases hyS₁ : y ∈ S₁
        · have h1 : dist x₁ y ≤ dist x₀ y + ε := by
            calc dist x₁ y ≤ dist x₁ x₀ + dist x₀ y := dist_triangle x₁ x₀ y
              _ = dist x₀ y + ε := by
                  rw [dist_eq_norm, show x₁ - x₀ = ε • u by simp [x₁], norm_smul, hu, mul_one,
                    Real.norm_of_nonneg hε.le, add_comm]
          have h2 := hmS₁ y hyS₁
          have h3 : ε ≤ (R₀ - m) / 2 := min_le_right _ _
          linarith
        · have hy_gt : δ / 2 < ⟪y - x₀, u⟫_ℝ := by
            by_contra! hle; exact hyS₁ ⟨hyK, hle⟩
          have hy_le : ‖y - x₀‖ ≤ R₀ := by
            rw [← dist_eq_norm, dist_comm]
            exact le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove
              ⟨y, hyK, rfl⟩
          have hε_le : ε ≤ δ / 2 := min_le_left _ _
          have hsq : dist x₁ y ^ 2 < R₀ ^ 2 := by
            rw [dist_comm, dist_eq_norm, show y - x₁ = (y - x₀) - ε • u by
                dsimp only [x₁]; abel,
              norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_of_nonneg hε.le,
              real_inner_smul_right]
            have hny : ‖y - x₀‖ ^ 2 ≤ R₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
            nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 hR₀_pos.le hsq
      linarith [hRx₀_min x₁]
    obtain ⟨ι, _, z, w, hz_sub, hli, hw_pos, hw_sum, hwz⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx₀_mem
    classical
    have hcard : Fintype.card ι ≤ 3 := (hli.card_le_finrank_succ).trans
      (Nat.add_le_add_right ((Submodule.finrank_le _).trans finrank_euclideanSpace_fin.le) 1)
    have hzC : ∀ i : ι, z i ∈ C := fun i ↦ hz_sub (Set.mem_range_self i)
    have hdiff_sum : ∑ i : ι, w i • (z i - x₀) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwz, hw_sum, one_smul,
        sub_self]
    have hinner0 : ∑ i : ι, ∑ j : ι, w i * w j * ⟪z i - x₀, z j - x₀⟫_ℝ = 0 := by
      have h1 : ∑ i : ι, ∑ j : ι, w i * w j * ⟪z i - x₀, z j - x₀⟫_ℝ =
          ⟪∑ i : ι, w i • (z i - x₀), ∑ j : ι, w j • (z j - x₀)⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [h1, hdiff_sum, inner_zero_left]
    have hz_norm : ∀ i : ι, ‖z i - x₀‖ ^ 2 = R₀ ^ 2 := fun i ↦ by
      rw [← dist_eq_norm, dist_comm, (hzC i).2]
    have hpair_eq : ∑ i : ι, ∑ j : ι, w i * w j * ‖z i - z j‖ ^ 2 = 2 * R₀ ^ 2 := by
      have hterm : ∀ i j : ι, w i * w j * ‖z i - z j‖ ^ 2 =
          w i * w j * (2 * R₀ ^ 2) - 2 * (w i * w j * ⟪z i - x₀, z j - x₀⟫_ℝ) := fun i j ↦ by
        rw [show z i - z j = (z i - x₀) - (z j - x₀) by abel, norm_sub_sq_real, hz_norm i,
          hz_norm j]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hinner0,
        mul_zero, sub_zero]
      have hw_prod : (∑ i : ι, ∑ j : ι, w i * w j) = 1 := by
        simp_rw [← Finset.mul_sum, hw_sum, mul_one, hw_sum]
      rw [hw_prod, one_mul]
    have hpair_ub : ∑ i : ι, ∑ j : ι, w i * w j * ‖z i - z j‖ ^ 2 ≤
        D ^ 2 * (1 - ∑ i : ι, w i ^ 2) := by
      have h_ite : ∀ i j : ι, w i * w j * ‖z i - z j‖ ^ 2 ≤
          if i = j then 0 else w i * w j * D ^ 2 := fun i j ↦ by
        split_ifs with hij
        · simp [hij]
        · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw_pos i).le (hw_pos j).le)
          rw [← dist_eq_norm]
          exact pow_le_pow_left₀ dist_nonneg
            (Metric.dist_le_diam_of_mem hK_comp.isBounded (hzC i).1 (hzC j).1) 2
      have hsum_ite : ∑ i : ι, ∑ j : ι, (if i = j then (0 : ℝ) else w i * w j * D ^ 2) =
          D ^ 2 * (1 - ∑ i : ι, w i ^ 2) := by
        have hsplit : ∀ i j : ι, (if i = j then (0 : ℝ) else w i * w j * D ^ 2) =
            w i * w j * D ^ 2 - (if i = j then w i * w j * D ^ 2 else 0) := fun i j ↦ by
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib]
        have htot : ∑ i : ι, ∑ j : ι, w i * w j * D ^ 2 = D ^ 2 := by
          have htot' : ∑ i : ι, ∑ j : ι, w i * w j * D ^ 2 =
              (∑ i : ι, w i) * (∑ j : ι, w j) * D ^ 2 := by
            calc ∑ i : ι, ∑ j : ι, w i * w j * D ^ 2
                = ∑ i : ι, (w i * (∑ j : ι, w j)) * D ^ 2 := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ = (∑ i : ι, w i) * (∑ j : ι, w j) * D ^ 2 := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]
          rw [htot', hw_sum, one_mul, one_mul]
        have hdiag : ∑ i : ι, ∑ j : ι, (if i = j then w i * w j * D ^ 2 else 0) =
            D ^ 2 * ∑ i : ι, w i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right hji.symm)
            (fun hi ↦ (hi (Finset.mem_univ i)).elim), ite_eq_left rfl]
          ring
        rw [htot, hdiag]; ring
      exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h_ite i j).trans_eq hsum_ite
    have hcs : (1 : ℝ) ≤ 3 * ∑ i : ι, w i ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) w
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hw_sum] at h1
      have hcard_r : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hcard
      have hsum_nn : 0 ≤ ∑ i : ι, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have hR₀_sq : R₀ ^ 2 ≤ (D / Real.sqrt 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg D]
    have hR₀_le : R₀ ≤ D / Real.sqrt 3 :=
      le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hR₀_sq
    refine ⟨x₀, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact (le_csSup (hK_comp.image (continuous_const.dist continuous_id)).bddAbove
      ⟨y, hy, rfl⟩).trans hR₀_le

/-- Logarithmic capacity of a bounded admissible convex planar domain is at most `diam(Ω) / √3`. -/
lemma logCap_closure_le_diam_div_sqrt_three
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsAdmissibleConvex Ω) :
    logCap (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2))) / Real.sqrt 3 := by
  obtain ⟨hne, hbdd, _⟩ := (isAdmissibleConvex_iff Ω).1 hΩ
  obtain ⟨x₀, hx₀⟩ := exists_closedBall_diam_div_sqrt_three hbdd.isCompact_closure hne.closure
  rw [Metric.diam_closure] at hx₀
  exact (logCap_mono hx₀ isBounded_closedBall).trans_eq
    (logCap_closedBall x₀ (div_nonneg Metric.diam_nonneg (Real.sqrt_nonneg _)))

end

end

end Papers.arxiv_2109_04915
