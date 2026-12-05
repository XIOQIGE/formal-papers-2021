module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ApproximateGrunbaum
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Papers.arxiv_2106_04819.CuttingPlaneGeometry
public import Papers.arxiv_2106_04819.Defs
public import Papers.arxiv_2106_04819.LocalContextualTrajectories
public import Papers.arxiv_2106_04819.Reduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module proves machine-checked counterexamples for literal discrepancies identified in
Gollapudi, Guruganesh, Kollias, Manurangsi, Paes Leme, and Schneider, *Contextual Recommendations
and Low-Regret Cutting-Plane Algorithms* (`arXiv:2106.04819v1`), together with a joint
non-vacuity witness for the paper's standing problem assumptions, strictly under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2106_04819.standing_hypotheses_nonempty`: joint satisfiability witness on a
  non-degenerate `2`-dimensional convex body, contextual recommendation sequence, and adaptive local
  feedback instance.
- `Papers.arxiv_2106_04819.thm_john_literal_false`: counterexample to the literal `q ∈ K`
  requirement in `thm:john` (`model.tex:72`; repaired to `A.symm q ∈ K` in `johns_theorem`).
- `Papers.arxiv_2106_04819.volume_reduction_reverse_ineq_literal_false`: counterexample to the
  reversed proof inequality `\Vol(K^+ + rB) ≥ \Vol(K + rB) - \Vol((K + rB) ∩ H^-(b + r))` in
  `cutting_planes.tex:107`.
- `Papers.arxiv_2106_04819.list_curvature_index_literal_false`: counterexample to the
  logarithm-omitting index `j = -⌈width(K, v_i) / (100 d)⌉` in
  `list-contextual-selection.tex:157, 170`.
- `Papers.arxiv_2106_04819.local_feedback_diff_ineq_literal_false`: counterexample to the
  intermediate inequality `⟪xLoc_t - x_t, wStar - p_t⟫ ≥ max_{x ∈ L_t} ⟪x - x_t, wStar - p_t⟫`
  in `contextual-search-not-worse.tex:62`.

## Source correspondence

- `model.tex:72` (`thm:john`)
- `cutting_planes.tex:107` (`lem:volume-reduction` proof)
- `list-contextual-selection.tex:157, 170`
  (`thm:low-regret-list` proof)
- `contextual-search-not-worse.tex:62`
  (`thm:reduction-local` proof)
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

/-! ### 1. Joint non-vacuity witness for standing problem assumptions -/

/-- Joint non-vacuity witness showing that the standing assumptions on hidden weights `wStar`,
full-dimensional convex bodies `K`, action sets `X t`, optimal responses `xStar t`, single-round
local feedback `IsValidLocalFeedback`, and multi-round adaptive local feedback
`IsValidAdaptiveLocalFeedback` are simultaneously inhabited on a non-degenerate `2`-dimensional
instance. -/
theorem standing_hypotheses_nonempty :
    ∃ (wStar : EuclideanSpace ℝ (Fin 2)) (K : Set (EuclideanSpace ℝ (Fin 2)))
      (X : Finset (EuclideanSpace ℝ (Fin 2))) (xStar xLoc : EuclideanSpace ℝ (Fin 2)),
      wStar ∈ unitBall 2 ∧ wStar ∈ K ∧ Convex.IsConvexBody K ∧
      (X : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitBall 2 ∧ 2 ≤ X.card ∧
      xStar ∈ bestResponseSet (X : Set (EuclideanSpace ℝ (Fin 2))) wStar ∧
      IsValidLocalFeedback (X : Set (EuclideanSpace ℝ (Fin 2)))
        (X : Set (EuclideanSpace ℝ (Fin 2))) wStar xLoc ∧
      ∀ T : ℕ, IsValidAdaptiveLocalFeedback (fun _ ↦ X) wStar (fun _ _ ↦ xLoc) T := by
  let wStar : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 1 / 5]
  let a₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let a₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {a₁, a₂}
  have hw_norm : ‖wStar‖ ≤ 1 := by
    have hsq : ‖wStar‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, wStar]; norm_num
    nlinarith [norm_nonneg wStar]
  have ha₁_norm : ‖a₁‖ = 1 := by
    have hsq : ‖a₁‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [a₁, Fin.sum_univ_two]
    nlinarith [norm_nonneg a₁]
  have ha₂_norm : ‖a₂‖ = 1 := by
    have hsq : ‖a₂‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [a₂, Fin.sum_univ_two]
    nlinarith [norm_nonneg a₂]
  have ha_ne : a₁ ≠ a₂ := by
    intro h; have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [a₁, a₂] at h0
  have hfb : IsValidLocalFeedback (X : Set (EuclideanSpace ℝ (Fin 2)))
      (X : Set (EuclideanSpace ℝ (Fin 2))) wStar a₁ := by
    refine isValidLocalFeedback_iff.mpr ⟨Finset.mem_insert_self _ _, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy2
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hy2]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, a₁, a₂, wStar]
      norm_num
  refine ⟨wStar, unitBall 2, X, a₁, a₁, mem_unitBall_iff.mpr hw_norm,
    mem_unitBall_iff.mpr hw_norm, isConvexBody_unitBall 2, ?_, ?_, ?_, hfb, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx2
    · exact mem_unitBall_iff.mpr ha₁_norm.le
    · rw [Finset.mem_singleton.mp hx2]; exact mem_unitBall_iff.mpr ha₂_norm.le
  · rw [Finset.card_pair ha_ne]
  · refine mem_bestResponseSet_iff.mpr ⟨Finset.mem_insert_self _ _, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy2
    · exact le_rfl
    · rw [Finset.mem_singleton.mp hy2]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, a₁, a₂, wStar]
      norm_num
  · intro T
    rw [isValidAdaptiveLocalFeedback_iff]
    intro _ _ _ L _ hLsub _
    rw [isValidLocalFeedback_iff] at hfb ⊢
    exact ⟨hfb.1, fun x hxL ↦ hfb.2 x (hLsub hxL)⟩

/-! ### 2. Literal `q ∈ K` error in `thm:john` (`model.tex:72`) -/

/-- Counterexample showing that `thm:john` (`model.tex:72`) is literally false as written when
requiring `q ∈ K` alongside `q +ᵥ unitBall d ⊆ A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d)`: for the
convex body `K = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc 10 14}`, no such `q ∈ K` and
`A : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)` exist. -/
theorem thm_john_literal_false :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (10 : ℝ) 14}
    Convex.IsConvexBody K ∧
      ¬ ∃ (q : EuclideanSpace ℝ (Fin 1))
          (A : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)),
        q ∈ K ∧ q +ᵥ unitBall 1 ⊆ A '' K ∧ A '' K ⊆ q +ᵥ ((1 : ℝ) • unitBall 1) := by
  intro K
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1), x = (x 0) • e₀ := fun x ↦ by
    ext i; fin_cases i; simp [e₀]
  have hnorm1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x 0| := fun x ↦ by
    conv_lhs => rw [hcoord x]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have hx' : x 0 ∈ Icc (10 : ℝ) 14 := hx
    have hy' : y 0 ∈ Icc (10 : ℝ) 14 := hy
    change (a • x + b • y) 0 ∈ Icc (10 : ℝ) 14
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx'.1, hy'.1], by nlinarith [hx'.2, hy'.2]⟩
  have hclosed : IsClosed K := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact isClosed_Icc.preimage hcont
  have hcomp : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨14, fun x hx ↦ ?_⟩
    have hx' : x 0 ∈ Icc (10 : ℝ) 14 := hx
    rw [hnorm1 x, abs_le]; constructor <;> linarith [hx'.1, hx'.2]
  have hint : (interior K).Nonempty := by
    refine ⟨(12 : ℝ) • e₀, mem_interior.mpr ⟨Metric.ball ((12 : ℝ) • e₀) 1, ?_,
      Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩⟩
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, hnorm1] at hx
    have hsub : |x 0 - 12| < 1 := by simpa [e₀] using hx
    have hab := abs_lt.mp hsub
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hconv, hcomp, hint⟩, ?_⟩
  rintro ⟨q, A, hqK, h_in, h_out⟩
  let a : ℝ := (A e₀) 0
  have hA_coord : ∀ x : EuclideanSpace ℝ (Fin 1), (A x) 0 = x 0 * a := fun x ↦ by
    calc (A x) 0 = (A ((x 0) • e₀)) 0 := by rw [← hcoord x]
      _ = ((x 0) • A e₀) 0 := by rw [map_smul]
      _ = x 0 * a := by simp [a]
  have hq_mem : q 0 ∈ Icc (10 : ℝ) 14 := hqK
  have hx10 : (10 : ℝ) • e₀ ∈ K := by
    change ((10 : ℝ) • e₀) 0 ∈ Icc (10 : ℝ) 14
    rw [PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one]; norm_num
  have hx14 : (14 : ℝ) • e₀ ∈ K := by
    change ((14 : ℝ) • e₀) 0 ∈ Icc (10 : ℝ) 14
    rw [PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one]; norm_num
  have h_in_bound : ∀ y : EuclideanSpace ℝ (Fin 1), y ∈ unitBall 1 →
      ∃ x ∈ K, q 0 + y 0 = x 0 * a := by
    intro y hy
    obtain ⟨x, hxK, hxq⟩ := h_in ⟨y, hy, rfl⟩
    refine ⟨x, hxK, ?_⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxq
    dsimp only [vadd_eq_add] at h0
    rw [PiLp.add_apply, hA_coord] at h0
    linarith
  have h_out_bound : ∀ x ∈ K, |x 0 * a - q 0| ≤ 1 := by
    intro x hxK
    obtain ⟨y, hy, hyq⟩ := h_out ⟨x, hxK, rfl⟩
    rw [one_smul] at hy
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hyq
    dsimp only [vadd_eq_add] at h0
    rw [PiLp.add_apply, hA_coord] at h0
    have hy1 : |y 0| ≤ 1 := by rw [← hnorm1]; exact mem_unitBall_iff.mp hy
    rw [show x 0 * a - q 0 = y 0 by linarith]
    exact hy1
  obtain ⟨x_plus, hx_plusK, hplus⟩ := h_in_bound e₀ (mem_unitBall_iff.mpr he₀_norm.le)
  obtain ⟨x_minus, hx_minusK, hminus⟩ := h_in_bound (-e₀) (by
    rw [mem_unitBall_iff, norm_neg, he₀_norm])
  have hx_plus_mem : x_plus 0 ∈ Icc (10 : ℝ) 14 := hx_plusK
  have hx_minus_mem : x_minus 0 ∈ Icc (10 : ℝ) 14 := hx_minusK
  have h10_out := abs_le.mp (h_out_bound ((10 : ℝ) • e₀) hx10)
  have h14_out := abs_le.mp (h_out_bound ((14 : ℝ) • e₀) hx14)
  simp only [PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one] at h10_out h14_out
  have h_a_le : 4 * |a| ≤ 2 := by
    rcases le_total a 0 with ha | ha
    · rw [abs_of_nonpos ha]; linarith [h10_out.2, h14_out.1]
    · rw [abs_of_nonneg ha]; linarith [h10_out.1, h14_out.2]
  have h_a_ge : 2 ≤ 4 * |a| := by
    have hdiff : (x_plus 0 - x_minus 0) * a = 2 := by
      have he1 : q 0 + 1 = x_plus 0 * a := by rwa [he₀_0] at hplus
      have he2 : q 0 - 1 = x_minus 0 * a := by
        have h : (-e₀) 0 = -1 := by simp [e₀]
        linarith
      linarith
    have hdx : |x_plus 0 - x_minus 0| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [hx_plus_mem.1, hx_plus_mem.2, hx_minus_mem.1,
        hx_minus_mem.2]
    have hprod : 2 = |x_plus 0 - x_minus 0| * |a| := by
      rw [← abs_mul, hdiff]; norm_num
    nlinarith [abs_nonneg a]
  have ha_abs : |a| = 1 / 2 := by linarith
  have hq_mid : q 0 = 12 * a := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp ha_abs with ha1 | ha2
    · rw [ha1] at h10_out h14_out ⊢; linarith [h10_out.1, h14_out.2]
    · rw [ha2] at h10_out h14_out ⊢; linarith [h10_out.2, h14_out.1]
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2) |>.mp ha_abs with ha1 | ha2
  · rw [ha1] at hq_mid; linarith [hq_mem.1, hq_mem.2]
  · rw [ha2] at hq_mid; linarith [hq_mem.1, hq_mem.2]

/-! ### 3. Reversed proof inequality in `lem:volume-reduction` (`cutting_planes.tex:107`) -/

/-- Counterexample showing that the proof-text inequality
`\Vol(K^+ + rB) ≥ \Vol(K + rB) - \Vol((K + rB) ∩ H^-(b + r))` in `cutting_planes.tex:107`
does not hold (the direction should be `≤`): for `d = 2`, `K = unitBall 2`, `u = e₀`, `b = 0`,
and `r = 1 / 64`, all hypotheses of `lem:volume-reduction` hold, yet `K_pos + r • unitBall 2`
misses a nonempty open ball inside `(K + r • unitBall 2) \ H_minus`, so its volume is strictly
smaller than `volume.real (K + r • unitBall 2) - volume.real ((K + r • unitBall 2) ∩ H_minus)`.
-/
theorem volume_reduction_reverse_ineq_literal_false :
    ¬ (∀ (d : ℕ), 1 ≤ d →
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))), Convex.IsConvexBody K →
      ∀ (u : EuclideanSpace ℝ (Fin d)), u ∈ unitSphere d →
      ∀ (b r : ℝ), 0 ≤ r →
        r ≤ Convex.width K u / (16 * Real.exp 1 * (d : ℝ)) →
        |b| ≤ Convex.width K u / (16 * Real.exp 1 * (d : ℝ)) →
        let c := Convex.centroid (K + r • unitBall d)
        let K_pos := K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}
        let H_minus := {x | ⟪u, x - c⟫_ℝ ≤ -(b + r)}
        volume.real (K + r • unitBall d) - volume.real ((K + r • unitBall d) ∩ H_minus) ≤
          volume.real (K_pos + r • unitBall d)) := by
  intro hall
  let K : Set (EuclideanSpace ℝ (Fin 2)) := unitBall 2
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let r : ℝ := 1 / 64
  have hu_norm : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hu_sph : u ∈ unitSphere 2 := mem_unitSphere_iff.mpr hu_norm
  have hw_eq : Convex.width K u = 2 := by
    rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 from unitBall_def 2,
      Convex.width_closedBall 0 zero_le_one u, hu_norm]
    norm_num
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hr_le : r ≤ Convex.width K u / (16 * Real.exp 1 * ((2 : ℕ) : ℝ)) := by
    rw [hw_eq]; norm_num
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h0_le : |(0 : ℝ)| ≤ Convex.width K u / (16 * Real.exp 1 * ((2 : ℕ) : ℝ)) := by
    rw [abs_zero]; positivity
  have hineq := hall 2 (by omega) K (isConvexBody_unitBall 2) u hu_sph 0 r (by norm_num) hr_le h0_le
  dsimp only at hineq
  let L : Set (EuclideanSpace ℝ (Fin 2)) := K + r • unitBall 2
  have hL_eq : L = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + r) := by
    rw [show L = Metric.closedBall 0 1 + r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 by
      simp [L, K, unitBall_def]]
    rw [smul_closedBall_eq_closedBall (by norm_num : (0 : ℝ) ≤ r)]
    ext x; simp only [mem_add, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact (norm_add_le a b).trans (add_le_add ha hb)
    · intro hx
      refine ⟨((1 : ℝ) / (1 + r)) • x, ?_, (r / (1 + r)) • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [div_mul_eq_mul_div, div_le_one (by norm_num [r])]
        linarith [show 1 + r = 65 / 64 by norm_num [r]]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num [r])]
        nlinarith [show (0 : ℝ) ≤ r by norm_num [r]]
      · rw [← add_smul, ← add_div, div_self (by norm_num [r]), one_smul]
  have hc0 : Convex.centroid L = 0 := by
    let g := (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    have hg_apply : ∀ y : EuclideanSpace ℝ (Fin 2), g y = -y := fun _ ↦ rfl
    have hneg : g '' L = L := by
      rw [hL_eq]; ext x
      simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, hg_apply, norm_neg]; exact hy,
        fun hx ↦ ⟨-x, by rw [norm_neg]; exact hx, by rw [hg_apply, neg_neg]⟩⟩
    have hsym : -Convex.centroid L = Convex.centroid L := by
      rw [← hg_apply, ← Convex.centroid_image_linearIsometryEquiv, hneg]
    have h2 : (2 : ℝ) • Convex.centroid L = 0 := by
      rw [two_smul]; calc Convex.centroid L + Convex.centroid L
          = Convex.centroid L + -Convex.centroid L := by rw [hsym]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  change volume.real L - volume.real (L ∩ {x | ⟪u, x - Convex.centroid L⟫_ℝ ≤ -(0 + r)}) ≤
    volume.real ((K ∩ {x | -0 ≤ ⟪u, x - Convex.centroid L⟫_ℝ}) + r • unitBall 2) at hineq
  rw [hc0, neg_zero, zero_add] at hineq
  simp only [sub_zero] at hineq
  let A : Set (EuclideanSpace ℝ (Fin 2)) := (K ∩ {x | 0 ≤ ⟪u, x⟫_ℝ}) + r • unitBall 2
  let B : Set (EuclideanSpace ℝ (Fin 2)) := L ∩ {x | ⟪u, x⟫_ℝ ≤ -r}
  let z : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 128, 649 / 640]
  let δ : ℝ := 1 / 10000
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball z δ
  have hinner_u : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪u, x⟫_ℝ = x 0 := fun x ↦ by
    simp [u, EuclideanSpace.inner_single_left]
  have hA_sub : A ⊆ L := add_subset_add_right inter_subset_left
  have hB_sub : B ⊆ L := inter_subset_left
  have hz_ball : ‖z‖ ≤ (1 + r) - δ := by
    have hsq : ‖z‖ ^ 2 ≤ ((1 + r) - δ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, z, r, δ]
      norm_num
    have hpos : (0 : ℝ) ≤ (1 + r) - δ := by norm_num [r, δ]
    nlinarith [norm_nonneg z]
  have hC_sub : C ⊆ L := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [hL_eq, Metric.mem_closedBall, dist_zero_right]
    have htri := norm_le_norm_add_norm_sub' x z
    linarith
  have hC_disj_B : Disjoint C B := by
    rw [Set.disjoint_left]
    intro x hxC hxB
    rw [Metric.mem_ball, dist_eq_norm] at hxC
    have hzx : |z 0 - x 0| < δ := by
      calc |z 0 - x 0| = |(z - x) 0| := rfl
        _ ≤ ‖z - x‖ := PiLp.norm_apply_le (z - x) 0
        _ = ‖x - z‖ := norm_sub_rev z x
        _ < δ := hxC
    have hxB0 : x 0 ≤ -r := by simpa [B, hinner_u] using hxB.2
    have hz0 : z 0 = -1 / 128 := by simp [z]
    have hzx' := abs_lt.mp hzx
    dsimp only [r, δ] at hxB0 hzx'
    linarith [hzx'.1, hzx'.2]
  have hC_disj_A : Disjoint C A := by
    rw [Set.disjoint_left]
    rintro x hxC ⟨y, ⟨hyK, hy0⟩, b, hb, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxC
    have hy_norm : ‖y‖ ≤ 1 := mem_unitBall_iff.mp hyK
    have hb_norm : ‖b‖ ≤ r := by
      rw [smul_unitBall_eq_closedBall (by norm_num : (0 : ℝ) ≤ r), Metric.mem_closedBall,
        dist_zero_right] at hb
      exact hb
    have hy0' : 0 ≤ y 0 := by simpa [hinner_u] using hy0
    have hy1' : y 1 ≤ 1 := (abs_le.mp (le_trans (PiLp.norm_apply_le y 1) hy_norm)).2
    have hzy_sq : (106 : ℝ) / 409600 ≤ ‖z - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hz0 : z 0 = -1 / 128 := by simp [z]
      have hz1 : z 1 = 649 / 640 := by simp [z]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hz0, hz1]
      have ht1 : (1 / 128 : ℝ) ^ 2 ≤ (-1 / 128 - y 0) ^ 2 := by nlinarith
      have ht2 : (9 / 640 : ℝ) ^ 2 ≤ (649 / 640 - y 1) ^ 2 := by nlinarith
      linarith
    have hlt_sq : (r + δ) ^ 2 < (106 : ℝ) / 409600 := by norm_num [r, δ]
    have hzy_gt : r + δ < ‖z - y‖ := by
      by_contra hle; push Not at hle
      have hsq_le : ‖z - y‖ ^ 2 ≤ (r + δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      exact absurd (hzy_sq.trans_lt (hsq_le.trans_lt hlt_sq)) (lt_irrefl _)
    have htri : ‖z - y‖ ≤ ‖z - (y + b)‖ + ‖b‖ := by
      have heq : z - y = (z - (y + b)) + b := by abel
      calc ‖z - y‖ = ‖(z - (y + b)) + b‖ := by rw [heq]
        _ ≤ ‖z - (y + b)‖ + ‖b‖ := norm_add_le _ _
    have hzx : ‖z - (y + b)‖ < δ := by rwa [norm_sub_rev]
    linarith
  have hAB_null : volume (A ∩ B) = 0 := by
    have hsub : A ∩ B ⊆ {x | ⟪u, x⟫_ℝ = -r} := by
      rintro x ⟨⟨y, ⟨_, hy0⟩, b, hb, rfl⟩, hxB⟩
      have hb_norm : ‖b‖ ≤ r := by
        rw [smul_unitBall_eq_closedBall (by norm_num : (0 : ℝ) ≤ r), Metric.mem_closedBall,
          dist_zero_right] at hb
        exact hb
      have hbu : -r ≤ ⟪u, b⟫_ℝ := by
        have h1 : |⟪u, b⟫_ℝ| ≤ ‖u‖ * ‖b‖ := abs_real_inner_le_norm _ _
        rw [hu_norm, one_mul] at h1
        linarith [(abs_le.mp h1).1]
      have hy0' : 0 ≤ ⟪u, y⟫_ℝ := hy0
      have hxu : ⟪u, y + b⟫_ℝ ≤ -r := hxB.2
      change ⟪u, y + b⟫_ℝ = -r
      rw [inner_add_right] at hxu ⊢
      linarith
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker (innerSL ℝ u : _ →ₗ[ℝ] ℝ)
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have huW : u ∈ W := htop ▸ Submodule.mem_top
      have h1 : ⟪u, u⟫_ℝ = 0 := huW
      rw [real_inner_self_eq_norm_sq, hu_norm] at h1
      norm_num at h1
    have hshift : {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫_ℝ = -r} =
        ((-r) • u) +ᵥ (W : Set _) := by
      ext x
      simp only [mem_ofPred_eq, mem_vadd_set, SetLike.mem_coe, W, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, vadd_eq_add]
      refine ⟨fun hx ↦ ⟨x + r • u, ?_, by rw [neg_smul]; abel⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
      · change ⟪u, x + r • u⟫_ℝ = 0
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
          one_pow, mul_one, hx]
        ring
      · have hy0 : ⟪u, y⟫_ℝ = 0 := hy
        rw [← hyx, inner_add_right, hy0, add_zero, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hnull : volume {x : EuclideanSpace ℝ (Fin 2) | ⟪u, x⟫_ℝ = -r} = 0 := by
      rw [hshift, measure_vadd]
      exact Measure.addHaar_submodule volume W hW_ne
    exact measure_mono_null hsub hnull
  have hL_comp : IsCompact L := by
    rw [hL_eq]; exact isCompact_closedBall 0 (1 + r)
  have hL_ne_top : volume L ≠ ⊤ := (hL_comp.measure_lt_top (μ := volume)).ne
  have hA_meas : MeasurableSet A := by
    have hKc : IsCompact (K ∩ {x | 0 ≤ ⟪u, x⟫_ℝ}) :=
      (isCompact_unitBall 2).inter_right (isClosed_le continuous_const
        (continuous_const.inner continuous_id))
    have hbc : IsCompact (r • unitBall 2) := (isCompact_unitBall 2).smul r
    exact (hKc.add hbc).isClosed.measurableSet
  have hB_meas : MeasurableSet B :=
    (hL_comp.inter_right (isClosed_le (continuous_const.inner continuous_id)
      continuous_const)).isClosed.measurableSet
  have hC_meas : MeasurableSet C := Metric.isOpen_ball.measurableSet
  have hsum_meas : volume A + volume B + volume C ≤ volume L := by
    have h1 := measure_union_add_inter (μ := volume) A hB_meas
    rw [hAB_null, add_zero] at h1
    have hdisj : Disjoint (A ∪ B) C := Disjoint.union_left hC_disj_A.symm hC_disj_B.symm
    have h2 : volume (A ∪ B ∪ C) = volume (A ∪ B) + volume C :=
      measure_union hdisj hC_meas
    have h3 : A ∪ B ∪ C ⊆ L := union_subset (union_subset hA_sub hB_sub) hC_sub
    calc volume A + volume B + volume C = volume (A ∪ B) + volume C := by rw [h1]
      _ = volume (A ∪ B ∪ C) := h2.symm
      _ ≤ volume L := measure_mono h3
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hL_ne_top (measure_mono hA_sub)
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hL_ne_top (measure_mono hB_sub)
  have hC_fin : volume C ≠ ⊤ := ne_top_of_le_ne_top hL_ne_top (measure_mono hC_sub)
  have hC_pos : 0 < volume.real C :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z (by norm_num [δ])).ne' hC_fin
  have hto := ENNReal.toReal_mono hL_ne_top hsum_meas
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hA_fin, hB_fin⟩) hC_fin,
    ENNReal.toReal_add hA_fin hB_fin] at hto
  change volume.real A + volume.real B + volume.real C ≤ volume.real L at hto
  change volume.real L - volume.real B ≤ volume.real A at hineq
  linarith

/-! ### 4. Logarithm-omitting index in `thm:low-regret-list` (`list-contextual-selection.tex:157`)
-/

/-- Counterexample showing that the literal dyadic index definition
`j = -⌈width(K, v_i) / (100 d)⌉` in `list-contextual-selection.tex:157` (without a logarithm)
evaluates to `-1` for `d = 1`, `K = unitBall 1`, and `v = e₀`, violating both `0 ≤ j`
(`list-contextual-selection.tex:132`) and `2^(-j) ≤ width(K, v) / (50 d)`
(`list-contextual-selection.tex:170`). -/
theorem list_curvature_index_literal_false :
    ¬ (∀ (d : ℕ), 1 ≤ d →
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))), Convex.IsConvexBody K → K ⊆ unitBall d →
      ∀ (v : EuclideanSpace ℝ (Fin d)), v ∈ unitSphere d →
        let j : ℤ := -Int.ceil (Convex.width K v / (100 * (d : ℝ)))
        (0 : ℤ) ≤ j ∧ (2 : ℝ) ^ (-j) ≤ Convex.width K v / (50 * (d : ℝ))) := by
  intro h
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hv_norm : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hv_sph : v ∈ unitSphere 1 := mem_unitSphere_iff.mpr hv_norm
  have hspec := h 1 (by omega) (unitBall 1) (isConvexBody_unitBall 1) Subset.rfl v hv_sph
  have hw : Convex.width (unitBall 1) v = 2 := by
    rw [unitBall_def, Convex.width_closedBall 0 zero_le_one v, hv_norm]; norm_num
  dsimp only at hspec
  rw [hw] at hspec
  have hceil : Int.ceil ((2 : ℝ) / (100 * ((1 : ℕ) : ℝ))) = 1 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [hceil] at hspec
  linarith [hspec.1]

/-! ### 5. Local feedback intermediate inequality (`contextual-search-not-worse.tex:62`) -/

/-- Counterexample showing that the intermediate inequality
`⟪xLoc_t - x_t, wStar - p_t⟫_ℝ ≥ max_{x ∈ L_t} ⟪x - x_t, wStar - p_t⟫_ℝ`
in `contextual-search-not-worse.tex:62` is false in general: on `d = 1`, with `wStar = (1/2) • e₀`,
`p = e₀`, `X = L = {-e₀, (1/2) • e₀}`, `x = (1/2) • e₀ ∈ bestResponseSet X p`, and valid local
feedback `xLoc = (1/2) • e₀`, the alternative action `x' = -e₀ ∈ L` satisfies
`⟪xLoc - x, wStar - p⟫_ℝ = 0 < 3 / 4 = ⟪x' - x, wStar - p⟫_ℝ`. -/
theorem local_feedback_diff_ineq_literal_false :
    ∃ (wStar p : EuclideanSpace ℝ (Fin 1)) (X L : Set (EuclideanSpace ℝ (Fin 1)))
      (x xLoc x' : EuclideanSpace ℝ (Fin 1)),
      wStar ∈ unitBall 1 ∧ p ∈ unitBall 1 ∧ X ⊆ unitBall 1 ∧ L ⊆ X ∧
      x ∈ bestResponseSet X p ∧ IsValidLocalFeedback X L wStar xLoc ∧ x' ∈ L ∧
      ⟪xLoc - x, wStar - p⟫_ℝ < ⟪x' - x, wStar - p⟫_ℝ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let wStar : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  let p : EuclideanSpace ℝ (Fin 1) := e₀
  let x : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  let x' : EuclideanSpace ℝ (Fin 1) := -e₀
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x', x}
  have hwStar : wStar ∈ unitBall 1 := by
    rw [mem_unitBall_iff]; simp [wStar, norm_smul, he₀]; norm_num
  have hp : p ∈ unitBall 1 := by rw [mem_unitBall_iff]; simp [p, he₀]
  have hX : X ⊆ unitBall 1 := by
    intro y hy; rcases hy with rfl | rfl
    · rw [mem_unitBall_iff, norm_neg, he₀]
    · rw [mem_unitBall_iff]; simp [x, norm_smul, he₀]; norm_num
  have hx_br : x ∈ bestResponseSet X p := by
    refine mem_bestResponseSet_iff.mpr ⟨Or.inr rfl, fun y hy ↦ ?_⟩
    rcases hy with rfl | rfl
    · simp only [x', x, p, e₀, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
      norm_num
    · exact le_rfl
  have hxLoc : IsValidLocalFeedback X X wStar x := by
    refine isValidLocalFeedback_iff.mpr ⟨Or.inr rfl, fun y hy ↦ ?_⟩
    rcases hy with rfl | rfl
    · simp only [x', x, wStar, e₀, inner_neg_left, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]
      norm_num
    · exact le_rfl
  refine ⟨wStar, p, X, X, x, x, x', hwStar, hp, hX, Subset.rfl, hx_br, hxLoc, Or.inl rfl, ?_⟩
  simp only [sub_self, inner_zero_left]
  simp only [x', x, wStar, p, e₀]
  rw [show -e₀ - (1 / 2 : ℝ) • e₀ = (-3 / 2 : ℝ) • e₀ by module]
  rw [show (1 / 2 : ℝ) • e₀ - e₀ = (-1 / 2 : ℝ) • e₀ by module]
  simp [inner_smul_left, inner_smul_right, he₀]
  norm_num

end Papers.arxiv_2106_04819
