/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Weak and Strong Convergence of
   Generalized Proximal Point Algorithms with Relaxed Parameters", arXiv:2110.07015,
   https://arxiv.org/abs/2110.07015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07015.ResolventAndCluster

import PaperLib.Optimization.MonotoneOperator.Perturbation
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Closed-Ball Truncation of Maximally Monotone Operators

Formalization of the ball-truncation results (`` and ``)
from Section 2 of Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms
with Relaxed Parameters* (`arXiv:2110.07015`):

- `subdifferential_indicatorEReal_closedBall` and `opAdd_subdifferential_indicatorEReal_closedBall`
  (``(i));
- `mem_ball_inter_zeroSet_opAdd_eq`, `isMaximalMonotone_opAdd_closedBall`,
  `nonempty_zeroSet_opAdd_closedBall`, `resolvent_opAdd_closedBall_eq`, and
  `nonempty_zeroSet_of_not_subsingleton_opAdd_closedBall` (``(ii));
- `exists_opAdd_closedBall_prop` (``).
-/

@[expose] public section

open Bornology Filter Metric MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section BallTruncation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit formula for the subdifferential `∂ ι_{B[0;r]}(x)` (``(i)):
`{0}` when `‖x‖ < r`, `ℝ₊ • x` when `‖x‖ = r`, and `∅` when `‖x‖ > r`. -/
theorem subdifferential_indicatorEReal_closedBall {r : ℝ} (hr : 0 < r) (x : H) :
    TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)) x =
      if ‖x‖ < r then {0}
      else if ‖x‖ = r then {v : H | ∃ t : ℝ, 0 ≤ t ∧ v = t • x}
      else ∅ := by
  classical
  rw [subdifferential_indicatorEReal_eq_convexNormalCone]
  by_cases hlt : ‖x‖ < r
  · simp only [hlt, ↓reduceIte]
    have hx_mem : x ∈ closedBall (0 : H) r := by
      simpa only [mem_closedBall, dist_zero_right] using hlt.le
    ext v
    simp only [mem_convexNormalCone_iff, mem_closedBall, dist_zero_right, hx_mem, true_and,
      mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hv y _ ↦ by simp [hv]⟩
    set s : ℝ := (r - ‖x‖) / (2 * (‖v‖ + 1))
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hlt) (by positivity)
    have hyn : ‖x + s • v‖ ≤ r := by
      have hsv : s * ‖v‖ ≤ (r - ‖x‖) / 2 := by
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [sub_nonneg.mpr hlt.le]
      calc ‖x + s • v‖ ≤ ‖x‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖x‖ + s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ ≤ ‖x‖ + (r - ‖x‖) / 2 := by linarith
        _ ≤ r := by linarith
    have hin := hv (x + s • v) hyn
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at hin
    have hsq_nonpos : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hin hs_pos
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg v])
  · by_cases heq : ‖x‖ = r
    · simp only [heq, lt_self_iff_false, ↓reduceIte]
      have hx_mem : x ∈ closedBall (0 : H) r := by
        simp only [mem_closedBall, dist_zero_right, heq, le_refl]
      ext v
      simp only [mem_convexNormalCone_iff, mem_closedBall, dist_zero_right, hx_mem, true_and]
      constructor
      · intro hv
        let t : ℝ := ⟪v, x⟫_ℝ / r ^ 2
        let w : H := v - t • x
        have ht_nn : 0 ≤ t := by
          have hneg := hv (-x) (by simp [heq])
          have hxy : -x - x = (-2 : ℝ) • x := by rw [neg_smul, two_smul]; abel
          rw [hxy, real_inner_smul_right] at hneg
          dsimp only [t]
          exact div_nonneg (by linarith) (sq_nonneg r)
        have hwx : ⟪w, x⟫_ℝ = 0 := by
          dsimp only [w, t]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, heq]
          field_simp [hr.ne']
          ring
        have hw_zero : w = 0 := by
          let s : ℝ := min (1 / 2) (min (r / (2 * (‖w‖ + 1))) (1 / (2 * (t + 1))))
          have hs_pos : 0 < s :=
            lt_min (by norm_num) (lt_min (div_pos hr (by positivity))
              (div_pos one_pos (by positivity)))
          have hs_half : s ≤ 1 / 2 := min_le_left _ _
          have hs_w : s * ‖w‖ ≤ r / 2 := by
            have hs1 : s ≤ r / (2 * (‖w‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
            calc s * ‖w‖ ≤ (r / (2 * (‖w‖ + 1))) * ‖w‖ :=
                  mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
              _ ≤ r / 2 := by
                  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
                  nlinarith [hr]
          have hs_t : s * t ≤ 1 / 2 := by
            have hs2 : s ≤ 1 / (2 * (t + 1)) := (min_le_right _ _).trans (min_le_right _ _)
            calc s * t ≤ (1 / (2 * (t + 1))) * t := mul_le_mul_of_nonneg_right hs2 ht_nn
              _ ≤ 1 / 2 := by
                  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
                  nlinarith
          let ε : ℝ := s ^ 2 * ‖w‖ ^ 2 / r ^ 2
          have hε_nn : 0 ≤ ε := by positivity
          have hε_le : ε ≤ 1 / 4 := by
            have hsw_sq : s ^ 2 * ‖w‖ ^ 2 ≤ (r / 2) ^ 2 := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (mul_nonneg hs_pos.le (norm_nonneg _)) hs_w 2
            dsimp only [ε]
            rw [div_le_div_iff₀ (sq_pos_of_pos hr) (by norm_num : (0 : ℝ) < 4)]
            linarith
          let y : H := (1 - ε) • x + s • w
          have hxw : ⟪x, w⟫_ℝ = 0 := by rw [real_inner_comm, hwx]
          have hy_sq : ‖y‖ ^ 2 ≤ r ^ 2 := by
            have h1 : ‖y‖ ^ 2 = (1 - ε) ^ 2 * ‖x‖ ^ 2 + 2 * ((1 - ε) * s * ⟪x, w⟫_ℝ) +
                s ^ 2 * ‖w‖ ^ 2 := by
              dsimp only [y]
              rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hs_pos.le, real_inner_smul_left, real_inner_smul_right]
              ring
            rw [hxw, mul_zero, mul_zero, add_zero, heq] at h1
            have hsq_eps : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith
            have hsw_eq : s ^ 2 * ‖w‖ ^ 2 = ε * r ^ 2 := by
              dsimp only [ε]
              field_simp [hr.ne']
            nlinarith [mul_le_mul_of_nonneg_right hsq_eps (sq_nonneg r)]
          have hy_mem : ‖y‖ ≤ r := by nlinarith [norm_nonneg y]
          have hin := hv y hy_mem
          have hv_split : v = t • x + w := by dsimp only [w]; abel
          have hyx : y - x = (-ε) • x + s • w := by
            dsimp only [y]
            rw [sub_smul, one_smul, neg_smul]
            abel
          have hin_exp : ⟪v, y - x⟫_ℝ = -ε * t * r ^ 2 + s * ‖w‖ ^ 2 := by
            rw [hv_split, hyx]
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_self_eq_norm_sq, heq, hwx, hxw]
            ring
          rw [hin_exp] at hin
          have hεt : ε * t * r ^ 2 = s ^ 2 * t * ‖w‖ ^ 2 := by
            dsimp only [ε]
            field_simp [hr.ne']
          have hfac : s * (1 - s * t) * ‖w‖ ^ 2 ≤ 0 := by linarith
          have hpos_coeff : 0 < s * (1 - s * t) := mul_pos hs_pos (by linarith)
          have hw_sq_le : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hfac hpos_coeff
          exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg w])
        refine ⟨t, ht_nn, ?_⟩
        dsimp only [w] at hw_zero
        exact sub_eq_zero.mp hw_zero
      · rintro ⟨t, ht_nn, rfl⟩ y hy
        rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, heq]
        have hcs : ⟪x, y⟫_ℝ ≤ r ^ 2 :=
          (real_inner_le_norm x y).trans (by
            calc ‖x‖ * ‖y‖ = r * ‖y‖ := by rw [heq]
              _ ≤ r * r := mul_le_mul_of_nonneg_left hy hr.le
              _ = r ^ 2 := by ring)
        exact mul_nonpos_of_nonneg_of_nonpos ht_nn (sub_nonpos.mpr hcs)
    · simp only [hlt, heq, ↓reduceIte]
      have hgt : r < ‖x‖ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      exact convexNormalCone_of_notMem (by simp [mem_closedBall, dist_zero_right, hgt])

/-- Explicit pointwise formula for `tildeA := A + ∂ ι_{B[0;r]}` (``(i)). -/
theorem opAdd_subdifferential_indicatorEReal_closedBall (A : H → Set H) {r : ℝ} (hr : 0 < r)
    (x : H) :
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r))) x =
      if ‖x‖ < r then A x
      else if ‖x‖ = r then {w : H | ∃ a ∈ A x, ∃ t : ℝ, 0 ≤ t ∧ w = a + t • x}
      else ∅ := by
  rw [opAdd_def, subdifferential_indicatorEReal_closedBall hr x]
  by_cases hlt : ‖x‖ < r
  · simp [hlt]
  · by_cases heq : ‖x‖ = r
    · simp only [heq, lt_self_iff_false, ↓reduceIte]
      ext w
      constructor
      · rintro ⟨a, ha, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨a, ha, t, ht, rfl⟩
      · rintro ⟨a, ha, t, ht, rfl⟩; exact ⟨a, ha, t • x, ⟨t, ht, rfl⟩, rfl⟩
    · simp [hlt, heq]

/-- Zero-set equality `B(0; r) ∩ zer A = B(0; r) ∩ zer tildeA`
(``(ii)(c), second part). -/
theorem mem_ball_inter_zeroSet_opAdd_eq (A : H → Set H) {r : ℝ} (hr : 0 < r) :
    ball (0 : H) r ∩ zeroSet A =
      ball (0 : H) r ∩ zeroSet (opAdd A (TauCeti.subdifferential (innerₗ H)
        (indicatorEReal (closedBall (0 : H) r)))) := by
  ext y
  simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_zeroSet_iff]
  constructor
  · rintro ⟨hy_lt, hyA⟩
    refine ⟨hy_lt, ?_⟩
    rw [opAdd_subdifferential_indicatorEReal_closedBall A hr y]
    simpa only [hy_lt, ↓reduceIte] using hyA
  · rintro ⟨hy_lt, hytilde⟩
    refine ⟨hy_lt, ?_⟩
    rw [opAdd_subdifferential_indicatorEReal_closedBall A hr y] at hytilde
    simpa only [hy_lt, ↓reduceIte] using hytilde

variable [CompleteSpace H]

/-- Maximal monotonicity of `tildeA := A + ∂ ι_{B[0;r]}` under `dom A ∩ B(0; r) ≠ ∅`
(``(ii)(a)). -/
theorem isMaximalMonotone_opAdd_closedBall {A : H → Set H} (hA : IsMaximalMonotone A)
    {r : ℝ} (hr : 0 < r) (hdom : (effectiveDomain A ∩ ball (0 : H) r).Nonempty) :
    IsMaximalMonotone
      (opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))) := by
  rw [subdifferential_indicatorEReal_eq_convexNormalCone]
  let B : H → Set H := convexNormalCone (closedBall (0 : H) r)
  have hB_ne : (closedBall (0 : H) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone hB_ne isClosed_closedBall (convex_closedBall 0 r)
  have hmono : IsSetMonotone (opAdd A B) := isSetMonotone_opAdd hA.isSetMonotone hB.isSetMonotone
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  obtain ⟨z₀, hz₀_dom, hz₀_ball⟩ := hdom
  obtain ⟨a₀, ha₀⟩ := hz₀_dom
  have hz₀_norm : ‖z₀‖ < r := by simpa only [mem_ball, dist_zero_right] using hz₀_ball
  have hz₀_mem : z₀ ∈ closedBall (0 : H) r := by
    simpa only [mem_closedBall, dist_zero_right] using hz₀_norm.le
  have h0B : (0 : H) ∈ B z₀ := zero_mem_convexNormalCone hz₀_mem
  let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ inv_pos.mpr (by positivity)
  have hsol : ∀ n : ℕ, ∃ x a : H, a ∈ A x ∧ y - x = a + yosidaApprox B (γ n) x := by
    intro n
    have hcoc : IsCocoercive (γ n) (yosidaApprox B (γ n)) := hB.isCocoercive_yosidaApprox (hγ_pos n)
    have hGn_mono : IsMonotoneOperator (yosidaApprox B (γ n)) :=
      hcoc.isMonotoneOperator (hγ_pos n).le
    have hGn_lip := hB.lipschitzWith_yosidaApprox (hγ_pos n)
    have hmax := hA.add_ofFun_of_lipschitzWith hGn_mono hGn_lip
    obtain ⟨x, a, ha, _, rfl, hsum⟩ := hmax.surjective_id_add y
    exact ⟨x, a, ha, hsum.symm⟩
  choose x a ha hsum using hsol
  let j : ℕ → H := fun n ↦ resolvent B (γ n) (x n)
  let b : ℕ → H := fun n ↦ yosidaApprox B (γ n) (x n)
  have hb_mem : ∀ n : ℕ, b n ∈ B (j n) := fun n ↦ yosidaApprox_mem_resolvent hB (hγ_pos n) (x n)
  have hxj : ∀ n : ℕ, j n = x n - γ n • b n := fun n ↦ by
    dsimp only [j, b, yosidaApprox_apply]
    rw [smul_inv_smul₀ (hγ_pos n).ne', sub_sub_cancel]
  have hGz₀ : ∀ n : ℕ, yosidaApprox B (γ n) z₀ = 0 := fun n ↦ by
    have hmem0 : (γ n)⁻¹ • (z₀ - z₀) ∈ B z₀ := by simpa only [sub_self, smul_zero] using h0B
    rw [yosidaApprox_apply, ((hB.eq_resolvent_iff_mem (hγ_pos n)).mpr hmem0).symm, sub_self,
      smul_zero]
  have hinner_ab : ∀ n : ℕ, 0 ≤ ⟪x n - z₀, b n⟫_ℝ ∧
      ⟪x n - z₀, b n⟫_ℝ ≤ ⟪x n - z₀, y - a₀ - z₀⟫_ℝ - ‖x n - z₀‖ ^ 2 := fun n ↦ by
    have hb_nn : 0 ≤ ⟪x n - z₀, b n⟫_ℝ := by
      have hcoc := (hB.isCocoercive_yosidaApprox (hγ_pos n)).isMonotoneOperator (hγ_pos n).le
        (x n) z₀
      rw [hGz₀ n, sub_zero, real_inner_comm] at hcoc
      exact hcoc
    have ha_nn : 0 ≤ ⟪x n - z₀, a n - a₀⟫_ℝ := hA.isSetMonotone (ha n) ha₀
    have hadd : ⟪x n - z₀, b n⟫_ℝ ≤ ⟪x n - z₀, (a n + b n) - a₀⟫_ℝ := by
      rw [show (a n + b n) - a₀ = b n + (a n - a₀) by abel, inner_add_right]
      linarith
    have hrew : (a n + b n) - a₀ = (y - a₀ - z₀) - (x n - z₀) := by
      rw [← hsum n]; abel
    rw [hrew, inner_sub_right, real_inner_self_eq_norm_sq] at hadd
    exact ⟨hb_nn, hadd⟩
  let R₀ : ℝ := ‖y - a₀ - z₀‖
  have hx_bd : ∀ n : ℕ, ‖x n - z₀‖ ≤ R₀ := fun n ↦ by
    have hle := (hinner_ab n).1.trans (hinner_ab n).2
    have hcs : ⟪x n - z₀, y - a₀ - z₀⟫_ℝ ≤ ‖x n - z₀‖ * R₀ := real_inner_le_norm _ _
    have hsq : ‖x n - z₀‖ ^ 2 ≤ ‖x n - z₀‖ * R₀ := by linarith
    rcases eq_or_lt_of_le (norm_nonneg (x n - z₀)) with hz | hpos
    · rw [← hz]; positivity
    · rw [sq] at hsq; exact le_of_mul_le_mul_left hsq hpos
  let ρ : ℝ := r - ‖z₀‖
  have hρ_pos : 0 < ρ := sub_pos.mpr hz₀_norm
  let M : ℝ := R₀ ^ 2 / ρ
  have hM_nn : 0 ≤ M := by positivity
  have hb_bd : ∀ n : ℕ, ‖b n‖ ≤ M := fun n ↦ by
    rcases eq_or_ne (b n) 0 with hb0 | hbn0
    · simpa [hb0] using hM_nn
    · have hb_pos : 0 < ‖b n‖ := norm_pos_iff.mpr hbn0
      let w : H := z₀ + (ρ / ‖b n‖) • b n
      have hw_mem : w ∈ closedBall (0 : H) r := by
        rw [mem_closedBall, dist_zero_right]
        calc ‖w‖ ≤ ‖z₀‖ + ‖(ρ / ‖b n‖) • b n‖ := norm_add_le _ _
          _ = ‖z₀‖ + (ρ / ‖b n‖) * ‖b n‖ := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le hb_pos.le)]
          _ = r := by rw [div_mul_cancel₀ _ hb_pos.ne']; dsimp only [ρ]; ring
      have hin := (hb_mem n).2 w hw_mem
      have hbw : ⟪b n, w - j n⟫_ℝ = ρ * ‖b n‖ + ⟪b n, z₀ - j n⟫_ℝ := by
        dsimp only [w]
        rw [show z₀ + (ρ / ‖b n‖) • b n - j n = (ρ / ‖b n‖) • b n + (z₀ - j n) by abel,
          inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, div_mul_cancel₀ _ hb_pos.ne']
      have hbj : ⟪b n, j n - z₀⟫_ℝ ≤ ⟪b n, x n - z₀⟫_ℝ := by
        rw [hxj n, show x n - γ n • b n - z₀ = (x n - z₀) - γ n • b n by abel,
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [mul_nonneg (hγ_pos n).le (sq_nonneg ‖b n‖)]
      have hbx_le : ⟪b n, x n - z₀⟫_ℝ ≤ R₀ ^ 2 := by
        rw [real_inner_comm]
        have h1 := (hinner_ab n).2
        have hcs : ⟪x n - z₀, y - a₀ - z₀⟫_ℝ ≤ R₀ * R₀ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx_bd n) (norm_nonneg _))
        rw [← sq] at hcs
        linarith [sq_nonneg ‖x n - z₀‖]
      have hρb : ρ * ‖b n‖ ≤ R₀ ^ 2 := by
        have : ⟪b n, j n - z₀⟫_ℝ = -⟪b n, z₀ - j n⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        linarith
      dsimp only [M]
      exact (le_div_iff₀ hρ_pos).mpr (by linarith)
  have hx_diff_sq : ∀ n m : ℕ, ‖x n - x m‖ ^ 2 ≤ 2 * M ^ 2 * (γ n + γ m) := fun n m ↦ by
    have ha_mono : 0 ≤ ⟪x n - x m, a n - a m⟫_ℝ := hA.isSetMonotone (ha n) (ha m)
    have hb_mono : 0 ≤ ⟪j n - j m, b n - b m⟫_ℝ := hB.isSetMonotone (hb_mem n) (hb_mem m)
    have ha_sub : a n - a m = -(x n - x m) - (b n - b m) := by
      have hn := hsum n; have hm := hsum m
      have h1 : a n = y - x n - b n := eq_sub_of_add_eq hn.symm
      have h2 : a m = y - x m - b m := eq_sub_of_add_eq hm.symm
      rw [h1, h2]; abel
    have hj_sub : j n - j m = (x n - x m) - (γ n • b n - γ m • b m) := by
      rw [hxj n, hxj m]; abel
    have hcomb : 0 ≤ -‖x n - x m‖ ^ 2 + ⟪γ m • b m - γ n • b n, b n - b m⟫_ℝ := by
      rw [ha_sub, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq] at ha_mono
      rw [hj_sub, inner_sub_left] at hb_mono
      have hneg : -⟪γ n • b n - γ m • b m, b n - b m⟫_ℝ =
          ⟪γ m • b m - γ n • b n, b n - b m⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      linarith
    have hcs : ⟪γ m • b m - γ n • b n, b n - b m⟫_ℝ ≤ (γ n + γ m) * M * (2 * M) := by
      have h1 : ‖γ m • b m - γ n • b n‖ ≤ (γ n + γ m) * M := by
        calc ‖γ m • b m - γ n • b n‖ ≤ ‖γ m • b m‖ + ‖γ n • b n‖ := norm_sub_le _ _
          _ = γ m * ‖b m‖ + γ n * ‖b n‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (hγ_pos m).le,
                Real.norm_of_nonneg (hγ_pos n).le]
          _ ≤ γ m * M + γ n * M :=
              add_le_add (mul_le_mul_of_nonneg_left (hb_bd m) (hγ_pos m).le)
                (mul_le_mul_of_nonneg_left (hb_bd n) (hγ_pos n).le)
          _ = (γ n + γ m) * M := by ring
      have h2 : ‖b n - b m‖ ≤ 2 * M :=
        (norm_sub_le (b n) (b m)).trans (by linarith [hb_bd n, hb_bd m])
      exact (real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    linarith
  have hγ_zero : Tendsto γ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim_rhs : Tendsto (fun n ↦ 2 * M ^ 2 * (2 * γ n)) atTop (𝓝 0) := by
      simpa using (hγ_zero.const_mul 2).const_mul (2 * M ^ 2)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_rhs).2 (ε ^ 2) (sq_pos_of_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hmax : γ m + γ n ≤ 2 * γ N := by
      have hγ_anti : Antitone γ := fun i j hij ↦
        inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hij 1)
      linarith [hγ_anti hm, hγ_anti hn]
    have hsq_lt : ‖x m - x n‖ ^ 2 < ε ^ 2 := calc
      ‖x m - x n‖ ^ 2 ≤ 2 * M ^ 2 * (γ m + γ n) := hx_diff_sq m n
      _ ≤ 2 * M ^ 2 * (2 * γ N) := mul_le_mul_of_nonneg_left hmax (by positivity)
      _ < ε ^ 2 := hN N le_rfl
    nlinarith [norm_nonneg (x m - x n)]
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hj_lim : Tendsto j atTop (𝓝 x_star) := by
    have hjx : Tendsto (fun n ↦ j n - x n) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n ↦ γ n * M) (fun n ↦ by
        rw [hxj n, show x n - γ n • b n - x n = -(γ n • b n) by abel, norm_neg, norm_smul,
          Real.norm_of_nonneg (hγ_pos n).le]
        exact mul_le_mul_of_nonneg_left (hb_bd n) (hγ_pos n).le)
        (by simpa using hγ_zero.mul_const M)
    simpa only [sub_add_cancel, zero_add] using hjx.add hx_lim
  have hb_bdd : IsBounded (range b) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hb_bd n⟩
  obtain ⟨b_star, φ, hφ, hb_weak⟩ := nonempty_weakSeqClusterPts_of_isBounded hb_bdd
  have hx_sub : Tendsto (fun i ↦ x (φ i)) atTop (𝓝 x_star) := hx_lim.comp hφ.tendsto_atTop
  have hj_sub : Tendsto (fun i ↦ j (φ i)) atTop (𝓝 x_star) := hj_lim.comp hφ.tendsto_atTop
  have ha_weak : Tendsto (fun i ↦ toWeakSpace ℝ H (a (φ i))) atTop
      (𝓝 (toWeakSpace ℝ H (y - x_star - b_star))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have heq_a : ∀ i, f (a (φ i)) = f y - f (x (φ i)) - f (b (φ i)) := fun i ↦ by
      have hn : a (φ i) = y - x (φ i) - b (φ i) := eq_sub_of_add_eq (hsum (φ i)).symm
      rw [hn, map_sub, map_sub]
    simp_rw [heq_a]
    have hfx : Tendsto (fun i ↦ f (x (φ i))) atTop (𝓝 (f x_star)) :=
      (f.continuous.tendsto x_star).comp hx_sub
    have hfb : Tendsto (fun i ↦ f (b (φ i))) atTop (𝓝 (f b_star)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hb_weak) f
    simpa only [map_sub] using ((tendsto_const_nhds (x := f y)).sub hfx).sub hfb
  have hb_star : b_star ∈ B x_star :=
    hB.mem_of_tendsto_of_tendsto_toWeakSpace hj_sub hb_weak fun i ↦ hb_mem (φ i)
  have ha_star : y - x_star - b_star ∈ A x_star :=
    hA.mem_of_tendsto_of_tendsto_toWeakSpace hx_sub ha_weak fun i ↦ ha (φ i)
  exact ⟨x_star, y - x_star - b_star, ha_star, b_star, hb_star, by abel⟩

/-- Nonemptiness of `\mathrm{zer}(A + ∂ ι_{B[0;r]})` under `dom A ∩ B(0; r) ≠ ∅`
(``(ii)(b)). -/
theorem nonempty_zeroSet_opAdd_closedBall {A : H → Set H} (hA : IsMaximalMonotone A)
    {r : ℝ} (hr : 0 < r) (hdom : (effectiveDomain A ∩ ball (0 : H) r).Nonempty) :
    (zeroSet (opAdd A (TauCeti.subdifferential (innerₗ H)
      (indicatorEReal (closedBall (0 : H) r))))).Nonempty := by
  let tildeA : H → Set H :=
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))
  have htilde : IsMaximalMonotone tildeA := isMaximalMonotone_opAdd_closedBall hA hr hdom
  let x : ℕ → H := fun n ↦ resolvent tildeA ((n : ℝ) + 1) 0
  let u : ℕ → H := fun n ↦ ((n : ℝ) + 1)⁻¹ • (-x n)
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n ↦ by positivity
  have hu_mem : ∀ n : ℕ, u n ∈ tildeA (x n) := fun n ↦ by
    simpa only [u, zero_sub] using htilde.sub_resolvent_mem (hpos n) 0
  have hx_norm : ∀ n : ℕ, ‖x n‖ ≤ r := fun n ↦ by
    by_contra hgt
    rw [not_le] at hgt
    have hemp : tildeA (x n) = ∅ := by
      dsimp only [tildeA]
      rw [opAdd_subdifferential_indicatorEReal_closedBall A hr (x n)]
      simp [not_lt.mpr hgt.le, hgt.ne']
    have hmem := hu_mem n
    rw [hemp] at hmem
    exact hmem
  have hx_bdd : IsBounded (range x) :=
    isBounded_iff_forall_norm_le.mpr ⟨r, by rintro _ ⟨n, rfl⟩; exact hx_norm n⟩
  obtain ⟨x_star, φ, hφ, hx_weak⟩ := nonempty_weakSeqClusterPts_of_isBounded hx_bdd
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * r) (fun n : ℕ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le), norm_neg]
      exact mul_le_mul_of_nonneg_left (hx_norm n) (inv_nonneg.mpr (hpos n).le))
      (by simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const r)
  have h0_mem : (0 : H) ∈ tildeA x_star :=
    htilde.mem_of_tendsto_toWeakSpace_of_tendsto hx_weak (hu_lim.comp hφ.tendsto_atTop)
      fun i ↦ hu_mem (φ i)
  exact ⟨x_star, h0_mem⟩

/-- Agreement of resolvents `J_{γ tildeA}(x) = J_{γ A}(x)` whenever either lies in `B(0; r)`
(``(ii)(c), first part). -/
theorem resolvent_opAdd_closedBall_eq {A : H → Set H} (hA : IsMaximalMonotone A)
    {r : ℝ} (hr : 0 < r) (hdom : (effectiveDomain A ∩ ball (0 : H) r).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {x : H}
    (hx : resolvent A γ x ∈ ball (0 : H) r ∨
      resolvent (opAdd A (TauCeti.subdifferential (innerₗ H)
        (indicatorEReal (closedBall (0 : H) r)))) γ x ∈ ball (0 : H) r) :
    resolvent (opAdd A (TauCeti.subdifferential (innerₗ H)
      (indicatorEReal (closedBall (0 : H) r)))) γ x = resolvent A γ x := by
  let tildeA : H → Set H :=
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))
  have htilde : IsMaximalMonotone tildeA := isMaximalMonotone_opAdd_closedBall hA hr hdom
  rcases hx with hxA | hxtilde
  · have hlt : ‖resolvent A γ x‖ < r := by simpa only [mem_ball, dist_zero_right] using hxA
    have hmem : γ⁻¹ • (x - resolvent A γ x) ∈ tildeA (resolvent A γ x) := by
      dsimp only [tildeA]
      rw [opAdd_subdifferential_indicatorEReal_closedBall A hr]
      simp only [hlt, ↓reduceIte]
      exact hA.sub_resolvent_mem hγ x
    exact ((htilde.eq_resolvent_iff_mem hγ).mpr hmem).symm
  · have hlt : ‖resolvent tildeA γ x‖ < r := by
      simpa only [mem_ball, dist_zero_right] using hxtilde
    have hmem : γ⁻¹ • (x - resolvent tildeA γ x) ∈ A (resolvent tildeA γ x) := by
      have h := htilde.sub_resolvent_mem hγ x
      dsimp only [tildeA] at h hlt
      rw [opAdd_subdifferential_indicatorEReal_closedBall A hr] at h
      simpa only [hlt, ↓reduceIte] using h
    exact (hA.eq_resolvent_iff_mem hγ).mpr hmem

/-- If `zer(A + ∂ ι_{B[0;r]})` is not a singleton, then `zer A ≠ ∅`
(``(ii)(d)). -/
theorem nonempty_zeroSet_of_not_subsingleton_opAdd_closedBall {A : H → Set H}
    (hA : IsMaximalMonotone A) {r : ℝ} (hr : 0 < r)
    (hdom : (effectiveDomain A ∩ ball (0 : H) r).Nonempty)
    (hns : ¬ (zeroSet (opAdd A (TauCeti.subdifferential (innerₗ H)
      (indicatorEReal (closedBall (0 : H) r))))).Subsingleton) :
    (zeroSet A).Nonempty := by
  let tildeA : H → Set H :=
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))
  have htilde : IsMaximalMonotone tildeA := isMaximalMonotone_opAdd_closedBall hA hr hdom
  rw [Set.not_subsingleton_iff] at hns
  obtain ⟨x, hx, y, hy, hxy⟩ := hns
  have hx_le : ‖x‖ ≤ r := by
    by_contra hgt
    rw [not_le] at hgt
    have hemp : tildeA x = ∅ := by
      dsimp only [tildeA]
      rw [opAdd_subdifferential_indicatorEReal_closedBall A hr x]
      simp [not_lt.mpr hgt.le, hgt.ne']
    change (0 : H) ∈ tildeA x at hx
    rw [hemp] at hx
    exact hx
  have hy_le : ‖y‖ ≤ r := by
    by_contra hgt
    rw [not_le] at hgt
    have hemp : tildeA y = ∅ := by
      dsimp only [tildeA]
      rw [opAdd_subdifferential_indicatorEReal_closedBall A hr y]
      simp [not_lt.mpr hgt.le, hgt.ne']
    change (0 : H) ∈ tildeA y at hy
    rw [hemp] at hy
    exact hy
  let z : H := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz_mem : z ∈ zeroSet tildeA := by
    simpa only [z] using htilde.convex_zeroSet hx hy (by norm_num) (by norm_num) (by norm_num)
  have hz_sq : ‖z‖ ^ 2 < r ^ 2 := by
    have hid := norm_one_sub_smul_add_smul_sq (1 / 2 : ℝ) x y
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hid
    have hdiff_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hx2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    have hy2 : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_le 2
    change ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 < r ^ 2
    nlinarith
  have hz_lt : ‖z‖ < r := by nlinarith [norm_nonneg z, hr]
  have hz_ball : z ∈ ball (0 : H) r ∩ zeroSet tildeA :=
    ⟨by simpa only [mem_ball, dist_zero_right] using hz_lt, hz_mem⟩
  rw [← mem_ball_inter_zeroSet_opAdd_eq A hr] at hz_ball
  exact ⟨z, hz_ball.2⟩

/-- Bounded-resolvent truncation proposition ``: if `(y_k)` and
`(J_{c_k A} y_k)` are bounded, then for some `r > 0`, `tildeA := A + ∂ ι_{B[0;r]}` is maximally
monotone with `zer tildeA ≠ ∅`, `Ω((y_k)) ∩ zer tildeA ⊆ zer A`, and
`∀ k, J_{c_k A} y_k = J_{c_k tildeA} y_k`. -/
theorem exists_opAdd_closedBall_prop {A : H → Set H} (hA : IsMaximalMonotone A)
    {y : ℕ → H} {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hy_bdd : IsBounded (range y)) (hJ_bdd : IsBounded (range fun k ↦ resolvent A (c k) (y k))) :
    ∃ r : ℝ, 0 < r ∧
      let tildeA := opAdd A (TauCeti.subdifferential (innerₗ H)
        (indicatorEReal (closedBall (0 : H) r)))
      IsMaximalMonotone tildeA ∧
        (zeroSet tildeA).Nonempty ∧
        (weakSeqClusterPts y ∩ zeroSet tildeA) ⊆ zeroSet A ∧
        (∀ k, resolvent A (c k) (y k) = resolvent tildeA (c k) (y k)) := by
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hy_bdd
  obtain ⟨R₂, hR₂⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
  let r : ℝ := 2 * max 1 (max R₁ R₂)
  have hr : 0 < r := by positivity
  have hy_half : ∀ k, ‖y k‖ ≤ r / 2 := fun k ↦
    (hR₁ (y k) (mem_range_self k)).trans ((le_max_left R₁ R₂).trans
      ((le_max_right 1 _).trans (by dsimp only [r]; linarith)))
  have hJ_half : ∀ k, ‖resolvent A (c k) (y k)‖ ≤ r / 2 := fun k ↦
    (hR₂ (resolvent A (c k) (y k)) (mem_range_self k)).trans ((le_max_right R₁ R₂).trans
      ((le_max_right 1 _).trans (by dsimp only [r]; linarith)))
  have hJ_ball : ∀ k, resolvent A (c k) (y k) ∈ ball (0 : H) r := fun k ↦ by
    rw [mem_ball, dist_zero_right]
    linarith [hJ_half k]
  have hdom : (effectiveDomain A ∩ ball (0 : H) r).Nonempty :=
    ⟨resolvent A (c 0) (y 0), ⟨_, hA.sub_resolvent_mem (hc 0) (y 0)⟩, hJ_ball 0⟩
  let tildeA : H → Set H :=
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))
  have htilde : IsMaximalMonotone tildeA := isMaximalMonotone_opAdd_closedBall hA hr hdom
  have hzer_ne : (zeroSet tildeA).Nonempty := nonempty_zeroSet_opAdd_closedBall hA hr hdom
  have hΩ_sub : weakSeqClusterPts y ∩ zeroSet tildeA ⊆ zeroSet A := by
    intro z ⟨hzΩ, hztilde⟩
    have hz_ball : z ∈ ball (0 : H) r := by
      have hz_closed := weakSeqClusterPts_subset_closedBall hy_half hzΩ
      rw [mem_closedBall, dist_zero_right] at hz_closed
      rw [mem_ball, dist_zero_right]
      linarith
    have hz_inter : z ∈ ball (0 : H) r ∩ zeroSet tildeA := ⟨hz_ball, hztilde⟩
    rw [← mem_ball_inter_zeroSet_opAdd_eq A hr] at hz_inter
    exact hz_inter.2
  have hJ_eq : ∀ k, resolvent A (c k) (y k) = resolvent tildeA (c k) (y k) := fun k ↦
    (resolvent_opAdd_closedBall_eq hA hr hdom (hc k) (Or.inl (hJ_ball k))).symm
  exact ⟨r, hr, htilde, hzer_ne, hΩ_sub, hJ_eq⟩

end BallTruncation

end Papers.arxiv_2110_07015
