module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Message Delivery in the Plane by Robots with Different
   Speeds", arXiv:2109.12185, https://arxiv.org/abs/2109.12185. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import PaperLib.Geometry.Euclidean.ApolloniusCircle
public import Papers.arxiv_2109_12185.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Offline Algorithm for Two Robots (Core Lemmas and Source-Starting Case)

Formalization of Section 2 and Section 2.1 (`sec:offline_two_robots`, `sec:optimal_two_robots`,
`main.tex:245-556`) of *Message Delivery in the Plane by Robots with Different Speeds*
(`arXiv:2109.12185`), directly reusing `EuclideanGeometry.Sphere.apollonius` from
`PaperLib.Geometry.Euclidean.ApolloniusCircle`.

## Main definitions

* `twoRobotInstance`: the two-robot planar instance with slow robot `r₁` at `L` (speed `1`) and
  fast robot `r_v` at `K` (speed `v > 1`).
* `handoverLocus`: the equal-arrival-time locus `{M | dist L S + dist S M = dist K M / v}`.
* `apolloniusCircle`: abbreviation for `EuclideanGeometry.Sphere.apollonius S K (1 / v)`.
* `alg1Literal`, `alg1Repaired`: literal and repaired versions of Algorithm 1
  (`alg:two_robot_source_opt`, `main.tex:422-454`).

## Main results

* `twoRobot_opt_case1`, `twoRobot_opt_case2`: optimality in the two solo-delivery cases.
* `lm_optimal_m` (Lemma 2.1, `\label{lm:optimal_m}`, `main.tex:278-281`): in Case 3, an optimal
  handover point exists on `handoverLocus S L K v` and achieves `optEucl`.
* `lm_apollonius` (Lemma 2.2, `\label{lm:apollonius}`, `main.tex:362-372`): center, radius, and
  ratio-locus formulas for `apolloniusCircle S K v`.
* `lm_on_apollonius` (Lemma 2.3, `\label{lm:on_apollonius}`, `main.tex:391-396`): when `L = S` and
  `dist K D / v < dist S D`, the optimal handover lies on `apolloniusCircle S K v`.
* `alg1_literal_counterexample`: counterexample showing literal line 430 (`sin β ≤ 1 / v`) of
  Algorithm 1 fails for obtuse `β = ∠SKD`.
* `thm_source_repaired` (Theorem 2.1, `\label{thm:source}`, `main.tex:456-462`): repaired
  Algorithm 1 returns the exact optimal delivery time.
* `optimal_handover_angle_bisector`, `alhazen_collinearity_and_quartic`: radial angle-bisector
  optimality condition `∠KMC = ∠DMC`, reflection collinearity, and Alhazen's degree-4 algebraic
  equation in `tan(α / 2)`.
-/

public section

namespace Papers.arxiv_2109_12185

open scoped RealInnerProductSpace

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### Section 1: Two-Robot Instance and Three-Case Classification -/

/-- A two-robot planar message-delivery instance: robot `0` (`r₁`) starts at `L` with speed `1`,
and robot `1` (`r_v`) starts at `K` with speed `v > 1`. -/
def twoRobotInstance (S D L K : Plane) (v : ℝ) (hv : 1 < v) : Instance 2 where
  source := S
  dest := D
  pos := ![L, K]
  speed := ![1, v]
  speed_nonneg i := by
    fin_cases i
    · norm_num
    · simp; linarith

/-- Source point of `twoRobotInstance`. -/
theorem twoRobotInstance_source (S D L K : Plane) (v : ℝ) (hv : 1 < v) :
    (twoRobotInstance S D L K v hv).source = S := by rfl

/-- Destination point of `twoRobotInstance`. -/
theorem twoRobotInstance_dest (S D L K : Plane) (v : ℝ) (hv : 1 < v) :
    (twoRobotInstance S D L K v hv).dest = D := by rfl

/-- Robot `0` has strictly positive speed `1` in `twoRobotInstance`. -/
theorem twoRobotInstance_exists_speed_pos (S D L K : Plane) (v : ℝ) (hv : 1 < v) :
    ∃ i, 0 < (twoRobotInstance S D L K v hv).speed i :=
  ⟨0, by simp [twoRobotInstance]⟩

/-- The equal-arrival-time handover locus `{M | dist L S + dist S M = dist K M / v}` for two
robots `r₁` (at `L`, speed `1`) and `r_v` (at `K`, speed `v`). -/
def handoverLocus (S L K : Plane) (v : ℝ) : Set Plane :=
  {M : Plane | dist L S + dist S M = dist K M / v}

/-- Membership characterization for `handoverLocus`. -/
theorem mem_handoverLocus_iff {S L K M : Plane} {v : ℝ} :
    M ∈ handoverLocus S L K v ↔ dist L S + dist S M = dist K M / v := by rfl

/-- Any schedule for `twoRobotInstance` has delivery time bounded below by either robot `0` solo,
robot `1` solo, or a handover `r₁ → r_v` at some point `M`. -/
theorem twoRobot_schedule_lower_bound {S D L K : Plane} {v : ℝ} (hv : 1 < v)
    (s : DeliverySchedule dist (twoRobotInstance S D L K v hv)) :
    dist L S + dist S D ≤ s.totalTime ∨
      (dist K S + dist S D) / v ≤ s.totalTime ∨
      ∃ M : Plane, max (dist L S + dist S M) (dist K M / v) + dist M D / v ≤ s.totalTime := by
  have hv0 : 0 < v := by linarith
  obtain ⟨k, hk, c, q, t, hsm, _, _, ht_mono, hq0, hqk, htlast, hst, hlg⟩ :=
    exists_strictly_increasing_speed_chain (d := dist) (I := twoRobotInstance S D L K v hv)
      dist_triangle s
  have hts : t ⟨k, Nat.lt_succ_self k⟩ = s.totalTime := htlast
  have hspd_lt : ∀ a b : Fin k, a < b →
      (twoRobotInstance S D L K v hv).speed (c a) <
        (twoRobotInstance S D L K v hv).speed (c b) := hsm
  have hk_le2 : k ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h01 := hspd_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    have h12 := hspd_lt ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
    rcases fin2_eq_zero_or_one (c ⟨0, by omega⟩) with hc0 | hc0 <;>
    rcases fin2_eq_zero_or_one (c ⟨1, by omega⟩) with hc1 | hc1 <;>
    rcases fin2_eq_zero_or_one (c ⟨2, by omega⟩) with hc2 | hc2 <;>
    simp [hc0, hc1, hc2, twoRobotInstance] at h01 h12 <;> linarith
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · -- Single carrier leg
    have hst0 := hst ⟨0, Nat.one_pos⟩
    have hlg0 := hlg ⟨0, Nat.one_pos⟩
    have h0eq : (⟨0, Nat.one_pos⟩ : Fin 1).castSucc = 0 := rfl
    have h1eq : (⟨0, Nat.one_pos⟩ : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
    rw [h0eq, hq0] at hst0 hlg0
    rw [h1eq, hqk, hts] at hlg0
    rcases fin2_eq_zero_or_one (c ⟨0, Nat.one_pos⟩) with hc0 | hc0
    · left
      rw [hc0] at hst0 hlg0
      change dist L S ≤ 1 * t 0 at hst0
      change dist S D ≤ 1 * (s.totalTime - t 0) at hlg0
      linarith
    · right; left
      rw [hc0] at hst0 hlg0
      change dist K S ≤ v * t 0 at hst0
      change dist S D ≤ v * (s.totalTime - t 0) at hlg0
      rw [div_le_iff₀ hv0]
      linarith
  · -- Two carrier legs: strictly increasing speeds force `c 0 = 0` and `c 1 = 1`
    have h01 : (twoRobotInstance S D L K v hv).speed (c 0) <
        (twoRobotInstance S D L K v hv).speed (c 1) := hspd_lt 0 1 (by decide)
    have hc0 : c 0 = 0 := by
      rcases fin2_eq_zero_or_one (c 0) with h | h
      · exact h
      · exfalso
        rcases fin2_eq_zero_or_one (c 1) with h1 | h1
        · simp [h, h1, twoRobotInstance] at h01; linarith
        · simp [h, h1, twoRobotInstance] at h01
    have hc1 : c 1 = 1 := by
      rcases fin2_eq_zero_or_one (c 1) with h1 | h1
      · exfalso; simp [hc0, h1, twoRobotInstance] at h01
      · exact h1
    let M : Plane := q ⟨1, by decide⟩
    right; right; refine ⟨M, ?_⟩
    have hst0 := hst 0
    have hlg0 := hlg 0
    have hst1 := hst 1
    have hlg1 := hlg 1
    rw [hc0] at hst0 hlg0
    rw [hc1] at hst1 hlg1
    have hq0' : q (0 : Fin 2).castSucc = S := hq0
    have hq1' : q (0 : Fin 2).succ = M := rfl
    have hq1'' : q (1 : Fin 2).castSucc = M := rfl
    have hq2' : q (1 : Fin 2).succ = D := hqk
    have ht2' : t (1 : Fin 2).succ = s.totalTime := hts
    rw [hq0'] at hst0 hlg0
    rw [hq1'] at hlg0
    rw [hq1''] at hst1 hlg1
    rw [hq2', ht2'] at hlg1
    change dist L S ≤ 1 * t 0 at hst0
    change dist S M ≤ 1 * (t ⟨1, by decide⟩ - t 0) at hlg0
    change dist K M ≤ v * t ⟨1, by decide⟩ at hst1
    change dist M D ≤ v * (s.totalTime - t ⟨1, by decide⟩) at hlg1
    have htM1 : dist L S + dist S M ≤ t ⟨1, by decide⟩ := by linarith
    have htM2 : dist K M / v ≤ t ⟨1, by decide⟩ := (div_le_iff₀' hv0).mpr hst1
    have hMD : dist M D / v ≤ s.totalTime - t ⟨1, by decide⟩ := (div_le_iff₀' hv0).mpr hlg1
    have hmax : max (dist L S + dist S M) (dist K M / v) ≤ t ⟨1, by decide⟩ :=
      max_le htM1 htM2
    linarith

/-- Any handover point `M` yields an explicit feasible two-robot delivery schedule of time
`max (dist L S + dist S M) (dist K M / v) + dist M D / v`. -/
theorem twoRobot_exists_schedule_of_handover {S D L K : Plane} {v : ℝ} (hv : 1 < v) (M : Plane) :
    ∃ s : DeliverySchedule dist (twoRobotInstance S D L K v hv),
      s.totalTime = max (dist L S + dist S M) (dist K M / v) + dist M D / v := by
  have hv0 : 0 < v := by linarith
  let t0 : ℝ := dist L S
  let t1 : ℝ := max (dist L S + dist S M) (dist K M / v)
  let t2 : ℝ := t1 + dist M D / v
  have ht01 : t0 ≤ t1 := le_trans (le_add_of_nonneg_right dist_nonneg) (le_max_left _ _)
  have ht12 : t1 ≤ t2 := le_add_of_nonneg_right (div_nonneg dist_nonneg hv0.le)
  let c : Fin 2 → Fin 2 := ![0, 1]
  have hc : Function.Injective c := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢
  let q : Fin 3 → Plane := ![S, M, D]
  let t : Fin 3 → ℝ := ![t0, t1, t2]
  have hmono : Monotone t := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact ht01
    · exact le_trans ht01 ht12
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact ht12
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl
  obtain ⟨s, hs⟩ := exists_schedule_of_chain_eucl (twoRobotInstance S D L K v hv)
    (by decide : 0 < 2) c hc q t dist_nonneg hmono rfl rfl
    (fun j ↦ by
      fin_cases j
      · change dist L S ≤ 1 * t0; dsimp [t0]; linarith
      · change dist K M ≤ v * t1
        have : dist K M / v ≤ t1 := le_max_right _ _
        exact (div_le_iff₀' hv0).mp this)
    (fun j ↦ by
      fin_cases j
      · change dist S M ≤ 1 * (t1 - t0)
        have : dist L S + dist S M ≤ t1 := le_max_left _ _
        dsimp [t0]; linarith
      · change dist M D ≤ v * (t2 - t1)
        dsimp [t2]; field_simp [hv0.ne']; linarith)
  exact ⟨s, hs⟩

/-- **Case 1** (`main.tex:257-260`): when `dist K S / v ≤ dist L S`, the fast robot reaches `S` no
later than the slow robot and delivers solo in optimal time `(dist K S + dist S D) / v`. -/
theorem twoRobot_opt_case1 {S D L K : Plane} {v : ℝ} (hv : 1 < v)
    (h1 : dist K S / v ≤ dist L S) :
    optEucl (twoRobotInstance S D L K v hv) = (dist K S + dist S D) / v := by
  have hv0 : 0 < v := by linarith
  have hub : optEucl (twoRobotInstance S D L K v hv) ≤ (dist K S + dist S D) / v := by
    simpa [twoRobotInstance] using optEucl_le_solo (twoRobotInstance S D L K v hv) 1 hv0
  refine le_antisymm hub (le_optEucl (twoRobotInstance_exists_speed_pos S D L K v hv) fun s ↦ ?_)
  rcases twoRobot_schedule_lower_bound hv s with hsolo0 | hsolo1 | ⟨M, hM⟩
  · have hSD_div : dist S D / v ≤ dist S D := div_le_self dist_nonneg hv.le
    rw [add_div]
    linarith
  · exact hsolo1
  · have hSM_div : dist S M / v ≤ dist S M := div_le_self dist_nonneg hv.le
    have htri : dist S D ≤ dist S M + dist M D := dist_triangle S M D
    have htri_div : dist S D / v ≤ dist S M / v + dist M D / v := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hv0.le
    have hmax : dist L S + dist S M ≤ max (dist L S + dist S M) (dist K M / v) := le_max_left _ _
    rw [add_div]
    linarith

/-- **Case 2** (`main.tex:261-265`): when `dist L S + dist S D ≤ dist K D / v`, the slow robot
delivers solo in optimal time `dist L S + dist S D`. -/
theorem twoRobot_opt_case2 {S D L K : Plane} {v : ℝ} (hv : 1 < v)
    (h2 : dist L S + dist S D ≤ dist K D / v) :
    optEucl (twoRobotInstance S D L K v hv) = dist L S + dist S D := by
  have hv0 : 0 < v := by linarith
  have hub : optEucl (twoRobotInstance S D L K v hv) ≤ dist L S + dist S D := by
    simpa [twoRobotInstance] using optEucl_le_solo (twoRobotInstance S D L K v hv) 0 zero_lt_one
  refine le_antisymm hub (le_optEucl (twoRobotInstance_exists_speed_pos S D L K v hv) fun s ↦ ?_)
  rcases twoRobot_schedule_lower_bound hv s with hsolo0 | hsolo1 | ⟨M, hM⟩
  · exact hsolo0
  · have htri : dist K D ≤ dist K S + dist S D := dist_triangle K S D
    have hdiv : dist K D / v ≤ (dist K S + dist S D) / v := div_le_div_of_nonneg_right htri hv0.le
    linarith
  · have htri : dist K D ≤ dist K M + dist M D := dist_triangle K M D
    have hdiv : dist K D / v ≤ dist K M / v + dist M D / v := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hv0.le
    have hmax : dist K M / v ≤ max (dist L S + dist S M) (dist K M / v) := le_max_right _ _
    linarith

/-! ### Section 2: Lemma 2.1 (Optimal Equal-Arrival-Time Handover in Case 3) -/

/-- `handoverLocus S L K v` is compact whenever `v > 1`. -/
theorem handoverLocus_isCompact (S L K : Plane) {v : ℝ} (hv : 1 < v) :
    IsCompact (handoverLocus S L K v) := by
  have hv0 : 0 < v := by linarith
  have hclosed : IsClosed (handoverLocus S L K v) := by
    have hcont1 : Continuous (fun M : Plane ↦ dist L S + dist S M) :=
      continuous_const.add (continuous_const.dist continuous_id)
    have hcont2 : Continuous (fun M : Plane ↦ dist K M / v) :=
      (continuous_const.dist continuous_id).div_const v
    exact isClosed_eq hcont1 hcont2
  have hbdd : Bornology.IsBounded (handoverLocus S L K v) := by
    rw [Metric.isBounded_iff_subset_closedBall S]
    refine ⟨dist K S / (v - 1), fun M hM ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    have heq : dist L S + dist S M = dist K M / v := hM
    have hmul : v * (dist L S + dist S M) = dist K M := by
      rw [heq]; field_simp [hv0.ne']
    have htri : dist K M ≤ dist K S + dist S M := dist_triangle K S M
    have hsub : (v - 1) * dist S M ≤ dist K S := by nlinarith [dist_nonneg (x := L) (y := S)]
    exact (le_div_iff₀' (sub_pos.mpr hv)).mpr hsub
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Waiting elimination (core of Lemma 2.1): in Case 3 (`dist L S < dist K S / v`), any candidate
handover point `M` can be replaced by a point `M' ∈ handoverLocus S L K v` with equal or strictly
smaller delivery time. -/
theorem exists_handoverLocus_le_of_point {S L K D : Plane} {v : ℝ} (hv : 1 < v)
    (h1 : dist L S < dist K S / v) (M : Plane) :
    ∃ M' ∈ handoverLocus S L K v,
      (dist K M' + dist M' D) / v ≤ max (dist L S + dist S M) (dist K M / v) + dist M D / v := by
  have hv0 : 0 < v := by linarith
  rcases le_or_gt (dist L S + dist S M) (dist K M / v) with hwait1 | hwaitv
  · -- Slow robot arrives first (or simultaneously): slide `M` along segment `M → K`
    let γ : ℝ → Plane := fun t ↦ (1 - t) • M + t • K
    let g : ℝ → ℝ := fun t ↦ dist L S + dist S (γ t) - dist K (γ t) / v
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      ((continuous_const.add (continuous_const.dist hγ_cont)).sub
        ((continuous_const.dist hγ_cont).div_const v)).continuousOn
    have hg0 : g 0 ≤ 0 := by simp [g, γ]; linarith
    have hg1 : 0 ≤ g 1 := by
      simp only [g, γ, sub_self, zero_smul, one_smul, zero_add, dist_self, zero_div, sub_zero]
      exact add_nonneg dist_nonneg dist_nonneg
    obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont ⟨hg0, hg1⟩
    let M' : Plane := γ lam
    have hM'_mem : M' ∈ handoverLocus S L K v := sub_eq_zero.mp hlam_eq
    have hseg : dist K M' + dist M' M = dist K M := by
      have h1' : dist K M' = (1 - lam) * dist K M := by
        rw [dist_eq_norm_sub, show K - M' = (1 - lam) • (K - M) by dsimp [M', γ]; module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam_mem.2), ← dist_eq_norm_sub]
      have h2' : dist M' M = lam * dist K M := by
        rw [dist_eq_norm_sub, show M' - M = lam • (K - M) by dsimp [M', γ]; module,
          norm_smul, Real.norm_of_nonneg hlam_mem.1, ← dist_eq_norm_sub]
      linarith
    have htri : dist M' D ≤ dist M' M + dist M D := dist_triangle M' M D
    have hsum : dist K M' + dist M' D ≤ dist K M + dist M D := by linarith
    refine ⟨M', hM'_mem, ?_⟩
    have hdiv : (dist K M' + dist M' D) / v ≤ dist K M / v + dist M D / v := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hsum hv0.le
    have hmax : dist K M / v ≤ max (dist L S + dist S M) (dist K M / v) := le_max_right _ _
    linarith
  · -- Fast robot arrives first: slide `M` along segment `S → M`
    let γ : ℝ → Plane := fun t ↦ (1 - t) • S + t • M
    let g : ℝ → ℝ := fun t ↦ dist L S + dist S (γ t) - dist K (γ t) / v
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      ((continuous_const.add (continuous_const.dist hγ_cont)).sub
        ((continuous_const.dist hγ_cont).div_const v)).continuousOn
    have hg0 : g 0 ≤ 0 := by simp [g, γ]; linarith
    have hg1 : 0 ≤ g 1 := by simp [g, γ]; linarith
    obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont ⟨hg0, hg1⟩
    let M' : Plane := γ lam
    have hM'_mem : M' ∈ handoverLocus S L K v := sub_eq_zero.mp hlam_eq
    have hseg : dist S M' + dist M' M = dist S M := by
      have h1' : dist S M' = lam * dist S M := by
        rw [dist_eq_norm_sub, show S - M' = lam • (S - M) by dsimp [M', γ]; module,
          norm_smul, Real.norm_of_nonneg hlam_mem.1, ← dist_eq_norm_sub]
      have h2' : dist M' M = (1 - lam) * dist S M := by
        rw [dist_eq_norm_sub, show M' - M = (1 - lam) • (S - M) by dsimp [M', γ]; module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam_mem.2), ← dist_eq_norm_sub]
      linarith
    have htri : dist M' D ≤ dist M' M + dist M D := dist_triangle M' M D
    have hdiv_tri : dist M' D / v ≤ dist M' M / v + dist M D / v := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hv0.le
    have hM'M_div : dist M' M / v ≤ dist M' M := div_le_self dist_nonneg hv.le
    have hloc : dist K M' / v = dist L S + dist S M' := hM'_mem.symm
    have hmax : dist L S + dist S M ≤ max (dist L S + dist S M) (dist K M / v) := le_max_left _ _
    refine ⟨M', hM'_mem, ?_⟩
    rw [add_div, hloc]
    linarith

/-- **Lemma 2.1** (`\label{lm:optimal_m}`, `main.tex:278-281`):
In Case 3 (`dist L S < dist K S / v` and `dist K D / v < dist L S + dist S D`), there exists an
optimal handover point `M* ∈ handoverLocus S L K v` (`dist L S + dist S M* = dist K M* / v`)
minimizing `(dist K M + dist M D) / v` over `handoverLocus S L K v`, whose value equals
`optEucl (twoRobotInstance S D L K v hv)` and is achieved by an explicit delivery schedule. -/
theorem lm_optimal_m {S D L K : Plane} {v : ℝ} (hv : 1 < v)
    (h1 : dist L S < dist K S / v) (h2 : dist K D / v < dist L S + dist S D) :
    ∃ Mstar ∈ handoverLocus S L K v,
      (∀ M ∈ handoverLocus S L K v,
        (dist K Mstar + dist Mstar D) / v ≤ (dist K M + dist M D) / v) ∧
      optEucl (twoRobotInstance S D L K v hv) = (dist K Mstar + dist Mstar D) / v ∧
      ∃ s : DeliverySchedule dist (twoRobotInstance S D L K v hv),
        s.totalTime = (dist K Mstar + dist Mstar D) / v := by
  have hv0 : 0 < v := by linarith
  have hne : (handoverLocus S L K v).Nonempty := by
    obtain ⟨M', hM', _⟩ := exists_handoverLocus_le_of_point (D := D) hv h1 S
    exact ⟨M', hM'⟩
  have hcomp := handoverLocus_isCompact S L K hv
  let obj : Plane → ℝ := fun M ↦ (dist K M + dist M D) / v
  have hobj_cont : ContinuousOn obj (handoverLocus S L K v) :=
    (((continuous_const.dist continuous_id).add
      (continuous_id.dist continuous_const)).div_const v).continuousOn
  obtain ⟨Mstar, hMstar_mem, hMstar_min⟩ := hcomp.exists_isMinOn hne hobj_cont
  have hmin : ∀ M ∈ handoverLocus S L K v, obj Mstar ≤ obj M := fun M hM ↦ hMstar_min hM
  obtain ⟨sstar, hsstar⟩ := twoRobot_exists_schedule_of_handover (S := S) (D := D) (L := L)
    (K := K) hv Mstar
  have hsstar_eq : sstar.totalTime = obj Mstar := by
    rw [hsstar, show dist L S + dist S Mstar = dist K Mstar / v from hMstar_mem, max_self,
      ← add_div]
  have hub : optEucl (twoRobotInstance S D L K v hv) ≤ obj Mstar := by
    rw [← hsstar_eq]; exact optEucl_le_of_schedule sstar
  have hlb : obj Mstar ≤ optEucl (twoRobotInstance S D L K v hv) := by
    refine le_optEucl (twoRobotInstance_exists_speed_pos S D L K v hv) fun s ↦ ?_
    rcases twoRobot_schedule_lower_bound hv s with hsolo0 | hsolo1 | ⟨M, hM⟩
    · obtain ⟨M', hM'_mem, hM'_le⟩ := exists_handoverLocus_le_of_point (D := D) hv h1 D
      have hmaxD : max (dist L S + dist S D) (dist K D / v) + dist D D / v =
          dist L S + dist S D := by
        rw [dist_self, zero_div, add_zero, max_eq_left h2.le]
      rw [hmaxD] at hM'_le
      exact le_trans (hmin M' hM'_mem) (le_trans hM'_le hsolo0)
    · obtain ⟨M', hM'_mem, hM'_le⟩ := exists_handoverLocus_le_of_point (D := D) hv h1 S
      have hmaxS : max (dist L S + dist S S) (dist K S / v) + dist S D / v =
          (dist K S + dist S D) / v := by
        rw [dist_self, add_zero, max_eq_right h1.le, ← add_div]
      rw [hmaxS] at hM'_le
      exact le_trans (hmin M' hM'_mem) (le_trans hM'_le hsolo1)
    · obtain ⟨M', hM'_mem, hM'_le⟩ := exists_handoverLocus_le_of_point (D := D) hv h1 M
      exact le_trans (hmin M' hM'_mem) (le_trans hM'_le hM)
  exact ⟨Mstar, hMstar_mem, hmin, le_antisymm hub hlb, sstar, hsstar_eq⟩

/-! ### Section 3: Lemma 2.2 (Apollonius Circle) and Lemma 2.3 (`L = S`) -/

/-- **Definition (Apollonius Circle)** (`main.tex:381-385`): the Apollonius circle between `r₁` at
`S` (speed `1`) and `r_v` at `K` (speed `v`), reusing `EuclideanGeometry.Sphere.apollonius` from
`PaperLib.Geometry.Euclidean.ApolloniusCircle`. -/
noncomputable abbrev apolloniusCircle (S K : Plane) (v : ℝ) : EuclideanGeometry.Sphere Plane :=
  EuclideanGeometry.Sphere.apollonius S K (1 / v)

/-- **Lemma 2.2** (`\label{lm:apollonius}`, `main.tex:362-372`):
For `v > 1`, the Apollonius circle `apolloniusCircle S K v` has center
`C = S + (1 / (v ^ 2 - 1)) • (S - K)` and radius `R = v * dist S K / (v ^ 2 - 1)`, and its carrier
equals `{P | dist P K = v * dist P S}` (equivalently `dist P K / dist P S = v` for `P ≠ S`). -/
theorem lm_apollonius (S K : Plane) {v : ℝ} (hv : 1 < v) :
    (apolloniusCircle S K v).center = S + (1 / (v ^ 2 - 1)) • (S - K) ∧
      (apolloniusCircle S K v).radius = v * dist S K / (v ^ 2 - 1) ∧
      (∀ P : Plane, P ∈ apolloniusCircle S K v ↔ dist P K = v * dist P S) ∧
      (∀ P : Plane, P ≠ S → (P ∈ apolloniusCircle S K v ↔ dist P K / dist P S = v)) := by
  have hv0 : 0 < v := by linarith
  have hv2 : 0 < v ^ 2 - 1 := by nlinarith
  have hα0 : 0 ≤ (1 : ℝ) / v := by positivity
  have hα1 : (1 : ℝ) / v < 1 := (div_lt_one hv0).mpr hv
  have h1m : 1 - ((1 : ℝ) / v) ^ 2 ≠ 0 := by
    have : ((1 : ℝ) / v) ^ 2 < 1 := sq_lt_one_iff₀ hα0 |>.mpr hα1
    linarith
  have hC : (apolloniusCircle S K v).center = S + (1 / (v ^ 2 - 1)) • (S - K) := by
    rw [EuclideanGeometry.Sphere.center_apollonius, EuclideanGeometry.Sphere.apolloniusCenter_def]
    change (((1 / v) ^ 2 / (1 - (1 / v) ^ 2)) • (S - K)) + S = S + (1 / (v ^ 2 - 1)) • (S - K)
    rw [add_comm]
    congr 2
    field_simp [hv0.ne', hv2.ne']
  have hR : (apolloniusCircle S K v).radius = v * dist S K / (v ^ 2 - 1) := by
    rw [EuclideanGeometry.Sphere.radius_apollonius,
      EuclideanGeometry.Sphere.apolloniusRadius_of_nonneg_of_lt_one hα0 hα1]
    field_simp [hv0.ne', hv2.ne']
  have hmem : ∀ P : Plane, P ∈ apolloniusCircle S K v ↔ dist P K = v * dist P S := by
    intro P
    rw [EuclideanGeometry.Sphere.mem_apollonius_iff hα0 h1m]
    constructor <;> intro h
    · have := congr_arg (v * ·) h
      field_simp [hv0.ne'] at this
      linarith
    · rw [h]; field_simp [hv0.ne']
  refine ⟨hC, hR, hmem, fun P hPS ↦ ?_⟩
  rw [hmem P, div_eq_iff (dist_pos.mpr hPS).ne']

/-- When `L = S` and `v > 1`, `handoverLocus S S K v` coincides with the Apollonius circle
`apolloniusCircle S K v`. -/
theorem handoverLocus_source_eq_apollonius (S K : Plane) {v : ℝ} (hv : 1 < v) :
    handoverLocus S S K v = (apolloniusCircle S K v : Set Plane) := by
  have hv0 : 0 < v := by linarith
  ext P
  change dist S S + dist S P = dist K P / v ↔ P ∈ apolloniusCircle S K v
  rw [dist_self, zero_add, dist_comm S P, dist_comm K P, (lm_apollonius S K hv).2.2.1 P]
  constructor <;> intro h
  · rw [← mul_div_cancel₀ (dist P K) hv0.ne', ← h]
  · rw [h]; field_simp [hv0.ne']

/-- **Lemma 2.3** (`\label{lm:on_apollonius}`, `main.tex:391-396`):
When the slow robot starts at `S` (`L = S`) and `dist K D / v < dist S D` (Case 3), there exists a
point `M* ∈ apolloniusCircle S K v` minimizing `dist S M + dist M D / v = (dist K M + dist M D) / v`
over the Apollonius circle, achieving `optEucl (twoRobotInstance S D S K v hv)`. -/
theorem lm_on_apollonius {S D K : Plane} {v : ℝ} (hv : 1 < v)
    (h2 : dist K D / v < dist S D) :
    ∃ Mstar ∈ apolloniusCircle S K v,
      (∀ M ∈ apolloniusCircle S K v,
        (dist K Mstar + dist Mstar D) / v ≤ (dist K M + dist M D) / v) ∧
      dist S Mstar + dist Mstar D / v = (dist K Mstar + dist Mstar D) / v ∧
      optEucl (twoRobotInstance S D S K v hv) = (dist K Mstar + dist Mstar D) / v := by
  have hv0 : 0 < v := by linarith
  by_cases hKS : K = S
  · subst hKS
    have hmem : K ∈ apolloniusCircle K K v := by
      rw [(lm_apollonius K K hv).2.2.1]; simp
    refine ⟨K, hmem, fun M hM ↦ ?_, by simp, ?_⟩
    · rw [(lm_apollonius K K hv).2.2.1] at hM
      have hMK0 : dist M K = 0 := by nlinarith [dist_nonneg (x := M) (y := K)]
      rw [dist_eq_zero.mp hMK0]
    · have hc1 := twoRobot_opt_case1 (S := K) (D := D) (L := K) (K := K) hv (by simp)
      exact hc1
  · have h1 : dist S S < dist K S / v := by
      rw [dist_self]
      exact div_pos (dist_pos.mpr hKS) hv0
    have h2' : dist K D / v < dist S S + dist S D := by simpa using h2
    obtain ⟨Mstar, hMstar_loc, hMstar_min, hopt, _⟩ := lm_optimal_m (D := D) hv h1 h2'
    have hloc_eq := handoverLocus_source_eq_apollonius S K hv
    have hMstar_mem : Mstar ∈ apolloniusCircle S K v := by rwa [hloc_eq] at hMstar_loc
    have heq_obj : dist S Mstar + dist Mstar D / v = (dist K Mstar + dist Mstar D) / v := by
      have h : dist S S + dist S Mstar = dist K Mstar / v := hMstar_loc
      rw [dist_self, zero_add] at h
      rw [add_div, ← h]
    refine ⟨Mstar, hMstar_mem, fun M hM ↦ hMstar_min M (by rwa [hloc_eq]), heq_obj, hopt⟩

/-! ### Section 4: Literal Algorithm 1 Counterexample (`main.tex:430`) -/

/-- The candidate meeting point computed by lines 432–433 of literal Algorithm 1
(`alg:two_robot_source_opt`, `main.tex:430-433`) in normalized coordinates `S = (0, 0)`,
`K = (|SK|, 0)`. -/
noncomputable def alg1LiteralRayPoint (S K D : Plane) (v : ℝ) : Plane :=
  let β := EuclideanGeometry.angle S K D
  let α := Real.pi - β - Real.arcsin (v * Real.sin β)
  mkPlane (dist S K / (v ^ 2 - 1) * (v * Real.cos α - 1))
    (dist S K / (v ^ 2 - 1) * (v * Real.sin α))

/-- **Counterexample to Literal Algorithm 1 Line 430** (`main.tex:430-436`):
For `S = (0, 0)`, `K = (1, 0)`, `v = 2`, `D = (2, 1/10)`:
* The instance is in Case 3 (`dist K D / 2 < dist S D`) with `D 1 ≥ 0` and `K` on the `x`-axis.
* The obtuse angle `β = ∠SKD > π / 2` still satisfies literal line 430 (`sin β ≤ 1 / 2`).
* Literal lines 432–433 produce `M_lit` in the lower half-plane with `dist K M_lit < dist K D`
  (so line 434 does NOT enter the bisector fallback).
* Therefore literal Algorithm 1 returns `(dist K M_lit + dist M_lit D) / 2`, which is strictly
  larger than `optEucl`. -/
theorem alg1_literal_counterexample :
    let S : Plane := mkPlane 0 0
    let K : Plane := mkPlane 1 0
    let D : Plane := mkPlane 2 (1 / 10)
    let hv : (1 : ℝ) < 2 := by norm_num
    let β := EuclideanGeometry.angle S K D
    let Mlit := alg1LiteralRayPoint S K D 2
    dist K D / 2 < dist S D ∧
      Real.pi / 2 < β ∧
      Real.sin β ≤ 1 / 2 ∧
      dist K Mlit ≤ dist K D ∧
      optEucl (twoRobotInstance S D S K 2 hv) < (dist K Mlit + dist Mlit D) / 2 := by
  let S : Plane := mkPlane 0 0
  let K : Plane := mkPlane 1 0
  let D : Plane := mkPlane 2 (1 / 10)
  have hv : (1 : ℝ) < 2 := by norm_num
  have hdist_SK : dist S K = 1 := by
    rw [dist_plane]; simp [S, K]
  have hdist_KD_sq : dist K D ^ 2 = 101 / 100 := by
    rw [dist_sq_plane]; simp [K, D]; norm_num
  have hdist_SD_sq : dist S D ^ 2 = 401 / 100 := by
    rw [dist_sq_plane]; simp [S, D]; norm_num
  have hKD_pos : 0 < dist K D := by
    have : 0 < dist K D ^ 2 := by rw [hdist_KD_sq]; norm_num
    exact lt_of_le_of_ne dist_nonneg (fun h ↦ by rw [← h] at this; norm_num at this)
  have hKD_gt1 : 1 < dist K D := by
    rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, hdist_KD_sq]; norm_num
  have hcase3 : dist K D / 2 < dist S D := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [← sq_lt_sq₀ dist_nonneg (by positivity : (0 : ℝ) ≤ dist S D * 2)]
    rw [hdist_KD_sq, mul_pow, hdist_SD_sq]; norm_num
  -- Compute `cos β` and `sin β` for `β = ∠SKD`
  let β := EuclideanGeometry.angle S K D
  have hcosβ : Real.cos β = -1 / dist K D := by
    have hinner : ⟪S -ᵥ K, D -ᵥ K⟫ = -1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, S, K, D]
      norm_num
    have hnorm1 : ‖S -ᵥ K‖ = 1 := by rw [← dist_eq_norm_vsub Plane S K, hdist_SK]
    have hnorm2 : ‖D -ᵥ K‖ = dist K D := by rw [← dist_eq_norm_vsub Plane D K, dist_comm]
    change Real.cos (InnerProductGeometry.angle (S -ᵥ K) (D -ᵥ K)) = -1 / dist K D
    rw [InnerProductGeometry.cos_angle, hinner, hnorm1, hnorm2, one_mul]
  have hβ_gt_pi2 : Real.pi / 2 < β := by
    have hcos_neg : Real.cos β < 0 := by
      rw [hcosβ]; exact div_neg_of_neg_of_pos (by norm_num) hKD_pos
    have hβ_le_pi : β ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have hβ_nn : 0 ≤ β := InnerProductGeometry.angle_nonneg _ _
    by_contra hle
    push Not at hle
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
    linarith
  have hsinβ_sq : Real.sin β ^ 2 = 1 / 101 := by
    have h := Real.sin_sq_add_cos_sq β
    rw [hcosβ, div_pow, hdist_KD_sq] at h
    linarith
  have hsinβ_nn : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hsinβ_pos : 0 < Real.sin β := by
    refine lt_of_le_of_ne hsinβ_nn (fun h ↦ ?_)
    rw [← h] at hsinβ_sq; norm_num at hsinβ_sq
  have hsinβ_le : Real.sin β ≤ 1 / 10 := by
    rw [← sq_le_sq₀ hsinβ_nn (by norm_num : (0 : ℝ) ≤ 1 / 10), hsinβ_sq]; norm_num
  have hsinβ_le_half : Real.sin β ≤ 1 / 2 := by linarith
  -- Analyze `α = π - β - arcsin (2 * sin β)`: strictly negative and `> -π / 4`
  let α := Real.pi - β - Real.arcsin (2 * Real.sin β)
  have hpi_sub_β : Real.pi - β = Real.arcsin (Real.sin β) := by
    have hle : β ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have hmem : Real.pi - β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    rw [← Real.sin_pi_sub β, Real.arcsin_sin hmem.1 hmem.2]
  have hα_neg : α < 0 := by
    dsimp [α]
    rw [hpi_sub_β]
    have hlt : Real.arcsin (Real.sin β) < Real.arcsin (2 * Real.sin β) :=
      Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)
    linarith
  have hα_gt : -(Real.pi / 6) < α := by
    dsimp [α]
    rw [hpi_sub_β]
    have h1 : 0 ≤ Real.arcsin (Real.sin β) := Real.arcsin_nonneg.mpr hsinβ_nn
    have harc_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have h2 : Real.arcsin (2 * Real.sin β) < Real.pi / 6 := by
      rw [← harc_half]
      exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by norm_num)
    linarith
  have hsinα_neg : Real.sin α < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (x := -α) (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at h
    linarith
  have hsinα_gt : -(1 / 2 : ℝ) < Real.sin α := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hα_gt
    rw [Real.sin_neg, Real.sin_pi_div_six] at h
    exact h
  have hcosα_gt : (4 / 5 : ℝ) < Real.cos α := by
    have hsq : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [← sq_lt_sq₀ (by norm_num) hcos_pos.le, hsq]
    nlinarith
  have hcosα_le : Real.cos α ≤ 1 := Real.cos_le_one α
  let Mlit := alg1LiteralRayPoint S K D 2
  have hMlit0 : Mlit 0 = (2 * Real.cos α - 1) / 3 := by
    dsimp [Mlit, alg1LiteralRayPoint]
    rw [mkPlane_zero, hdist_SK]; ring
  have hMlit1 : Mlit 1 = 2 * Real.sin α / 3 := by
    dsimp [Mlit, alg1LiteralRayPoint]
    rw [mkPlane_one, hdist_SK]; ring
  have hKMlit_le_KD : dist K Mlit ≤ dist K D := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_plane, hdist_KD_sq, hMlit0, hMlit1]
    simp only [K, mkPlane_zero, mkPlane_one, zero_sub]
    nlinarith
  -- Compare with feasible handover `Mgood = (1/3, 0)` on the Apollonius circle
  let Mgood : Plane := mkPlane (1 / 3) 0
  have hopt_le : optEucl (twoRobotInstance S D S K 2 hv) ≤ (dist K Mgood + dist Mgood D) / 2 := by
    obtain ⟨s, hs⟩ := twoRobot_exists_schedule_of_handover (S := S) (D := D) (L := S) (K := K)
      hv Mgood
    have hSM : dist S Mgood = 1 / 3 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]; simp [S, Mgood]
    have hKM : dist K Mgood = 2 / 3 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_plane]; simp [K, Mgood]; norm_num
    have hle := optEucl_le_of_schedule s
    rw [hs, dist_self, zero_add, hSM, hKM, show (2 / 3 : ℝ) / 2 = 1 / 3 by norm_num,
      max_self] at hle
    linarith
  have hKM_lt : dist K Mgood < dist K Mlit := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_plane, dist_sq_plane, hMlit0, hMlit1]
    simp only [K, Mgood, mkPlane_zero, mkPlane_one]
    have h1 : (2 : ℝ) / 3 ≤ 1 - (2 * Real.cos α - 1) / 3 := by linarith
    have h2 : (0 : ℝ) < (0 - 2 * Real.sin α / 3) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hMD_lt : dist Mgood D < dist Mlit D := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_plane, dist_sq_plane, hMlit0, hMlit1]
    simp only [D, Mgood, mkPlane_zero, mkPlane_one]
    have h1 : (5 : ℝ) / 3 ≤ 2 - (2 * Real.cos α - 1) / 3 := by linarith
    have h2 : (1 : ℝ) / 10 < 1 / 10 - 2 * Real.sin α / 3 := by linarith
    nlinarith
  refine ⟨hcase3, hβ_gt_pi2, hsinβ_le_half, hKMlit_le_KD, ?_⟩
  linarith

/-! ### Section 5: Repaired Algorithm 1, Theorem 2.1, Angle Bisector, and Alhazen Quartic -/

/-- Repaired ray-intersection condition for Algorithm 1 (`alg:two_robot_source_opt`):
the segment `[K, D]` intersects the closed Apollonius ball `closedBall C R` (equivalently,
`β = ∠SKD ≤ arcsin (1 / v)` and `dist K M_entry ≤ dist K D`). -/
def segIntersectsApollonius (S K D : Plane) (v : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ dist K D ∧
    (s / dist K D) • (D - K) + K ∈
      Metric.closedBall (apolloniusCircle S K v).center (apolloniusCircle S K v).radius

/-- Segment-intersection criterion characterizing `segIntersectsApollonius`. -/
theorem segIntersectsApollonius_iff {S K D : Plane} {v : ℝ} :
    segIntersectsApollonius S K D v ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ dist K D ∧
        (s / dist K D) • (D - K) + K ∈
          Metric.closedBall (apolloniusCircle S K v).center
            (apolloniusCircle S K v).radius := by rfl

/-- Equivalence between `segIntersectsApollonius` and the repaired acute-angle + distance condition
`∠SKD ≤ arcsin (1 / v)` (equivalently `√(1 - 1/v²) · |SK| ≤ ⟪S - K, u⟫`) plus entry-point
distance `s₁ ≤ |KD|`, directly using `PaperLib.Geometry.Euclidean.ApolloniusCircle`. -/
theorem segIntersectsApollonius_iff_angle_and_entry {S K D : Plane} {v : ℝ} (hv : 1 < v)
    (hKS : K ≠ S) (hKD : K ≠ D) :
    let u : Plane := (dist K D)⁻¹ • (D - K)
    let c : ℝ := 1 - (1 / v) ^ 2
    let A : ℝ := ⟪S - K, u⟫
    let s₁ : ℝ := (A - Real.sqrt (A ^ 2 - c * dist S K ^ 2)) / c
    segIntersectsApollonius S K D v ↔
      EuclideanGeometry.angle S K D ≤ Real.arcsin (1 / v) ∧ s₁ ≤ dist K D := by
  have hv0 : 0 < v := by linarith
  have hα0 : 0 < (1 : ℝ) / v := one_div_pos.mpr hv0
  have hα1 : (1 : ℝ) / v < 1 := (div_lt_one hv0).mpr hv
  have hc_pos : 0 < 1 - (1 / v) ^ 2 := sub_pos.mpr (sq_lt_one_iff₀ hα0.le |>.mpr hα1)
  have hKD_pos : 0 < dist K D := dist_pos.mpr hKD
  have hKS_pos : 0 < dist S K := dist_pos.mpr hKS.symm
  let u : Plane := (dist K D)⁻¹ • (D - K)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hKD_pos.le),
      ← dist_eq_norm_sub D K, dist_comm D K, inv_mul_cancel₀ hKD_pos.ne']
  have hray_eq : ∀ s : ℝ, (s / dist K D) • (D - K) + K = (s • u) +ᵥ K := by
    intro s
    change (s / dist K D) • (D - K) + K = s • ((dist K D)⁻¹ • (D - K)) + K
    rw [smul_smul, div_eq_mul_inv]
  -- Relate `Real.sqrt (1 - (1/v)^2) * dist S K ≤ ⟪S - K, u⟫` to `∠SKD ≤ arcsin (1 / v)`
  let β := EuclideanGeometry.angle S K D
  have hA_eq : ⟪S - K, u⟫ = Real.cos β * dist S K := by
    have hcos : Real.cos β = ⟪S - K, D - K⟫ / (‖S - K‖ * ‖D - K‖) :=
      InnerProductGeometry.cos_angle (S - K) (D - K)
    have hnorm1 : ‖S - K‖ = dist S K := (dist_eq_norm_sub S K).symm
    have hnorm2 : ‖D - K‖ = dist K D := by rw [← dist_eq_norm_sub D K, dist_comm]
    dsimp [u]
    rw [real_inner_smul_right, hcos, hnorm1, hnorm2]
    field_simp [hKS_pos.ne', hKD_pos.ne']
  have hcone_iff : Real.sqrt (1 - (1 / v) ^ 2) * dist S K ≤ ⟪S - K, u⟫ ↔
      β ≤ Real.arcsin (1 / v) := by
    rw [hA_eq, mul_le_mul_iff_left₀ hKS_pos]
    have hβ_nn : 0 ≤ β := InnerProductGeometry.angle_nonneg _ _
    have hβ_pi : β ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have harc_nn : 0 ≤ Real.arcsin (1 / v) := Real.arcsin_nonneg.mpr hα0.le
    have harc_le_pi : Real.arcsin (1 / v) ≤ Real.pi :=
      le_trans (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos])
    have hcos_arc : Real.cos (Real.arcsin (1 / v)) = Real.sqrt (1 - (1 / v) ^ 2) :=
      Real.cos_arcsin (1 / v)
    rw [← hcos_arc]
    exact Real.strictAntiOn_cos.le_iff_ge ⟨harc_nn, harc_le_pi⟩ ⟨hβ_nn, hβ_pi⟩
  -- Helper for the tangent case `s₁ = dist S K / √(1 - (1/v)^2)`
  have htangent_s1 : Real.sqrt (1 - (1 / v) ^ 2) * dist S K = ⟪S - K, u⟫ →
      (⟪S - K, u⟫ - Real.sqrt (⟪S - K, u⟫ ^ 2 - (1 - (1 / v) ^ 2) * dist S K ^ 2)) /
        (1 - (1 / v) ^ 2) = dist S K / Real.sqrt (1 - (1 / v) ^ 2) := by
    intro heq
    have hdisc0 : ⟪S - K, u⟫ ^ 2 - (1 - (1 / v) ^ 2) * dist S K ^ 2 = 0 := by
      rw [← heq, mul_pow, Real.sq_sqrt hc_pos.le]; ring
    have hpos_sq : 0 < Real.sqrt (1 - (1 / v) ^ 2) := Real.sqrt_pos.mpr hc_pos
    rw [hdisc0, Real.sqrt_zero, sub_zero, ← heq]
    calc
      Real.sqrt (1 - (1 / v) ^ 2) * dist S K / (1 - (1 / v) ^ 2)
          = Real.sqrt (1 - (1 / v) ^ 2) * dist S K / (Real.sqrt (1 - (1 / v) ^ 2) ^ 2) := by
            rw [Real.sq_sqrt hc_pos.le]
      _ = dist S K / Real.sqrt (1 - (1 / v) ^ 2) := by
            rw [sq]; field_simp [hpos_sq.ne']
  -- Combine cone characterization with interval `[s₁, s₂]` from `PaperLib`
  constructor
  · rintro ⟨s, hs0, hsD, hmem⟩
    rw [hray_eq s, EuclideanGeometry.Sphere.center_apollonius,
      EuclideanGeometry.Sphere.radius_apollonius] at hmem
    have hcone : Real.sqrt (1 - (1 / v) ^ 2) * dist S K ≤ ⟪S - K, u⟫ :=
      (EuclideanGeometry.Sphere.exists_nonneg_ray_mem_closedBall_apollonius_iff
        (z := S) (t := K) (v := u) hα0 hα1 hu_norm).mp ⟨s, hs0, hmem⟩
    refine ⟨hcone_iff.mp hcone, ?_⟩
    rcases lt_or_eq_of_le hcone with hlt | heq
    · obtain ⟨_, _, _, _, hIcc⟩ :=
        EuclideanGeometry.Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc
          (z := S) (t := K) (v := u) hα0 hα1 hu_norm hlt
      exact le_trans ((hIcc s hs0).mp hmem).1 hsD
    · obtain ⟨_, _, _, huniq, _⟩ :=
        EuclideanGeometry.Sphere.ray_apollonius_tangent_spec
          (z := S) (t := K) (v := u) hα0 hα1 hu_norm heq.symm
      have hdist_le : dist ((s • u) +ᵥ K) S ≤ (1 / v) * s :=
        (EuclideanGeometry.Sphere.ray_mem_closedBall_apollonius_iff hα0.le hα1 hu_norm hs0).mp
          hmem
      have hs_eq : s = dist S K / Real.sqrt (1 - (1 / v) ^ 2) := huniq s hs0 hdist_le
      have hs1_eq := htangent_s1 heq
      linarith
  · rintro ⟨hβ_le, hs1_le⟩
    have hcone : Real.sqrt (1 - (1 / v) ^ 2) * dist S K ≤ ⟪S - K, u⟫ := hcone_iff.mpr hβ_le
    rcases lt_or_eq_of_le hcone with hlt | heq
    · obtain ⟨hs1_nn, _, hm1, _, _⟩ :=
        EuclideanGeometry.Sphere.ray_mem_closedBall_apollonius_iff_mem_Icc
          (z := S) (t := K) (v := u) hα0 hα1 hu_norm hlt
      refine ⟨_, hs1_nn, hs1_le, ?_⟩
      rw [hray_eq]
      exact Metric.sphere_subset_closedBall hm1
    · obtain ⟨hs0_nn, hm0, _, _, _⟩ :=
        EuclideanGeometry.Sphere.ray_apollonius_tangent_spec
          (z := S) (t := K) (v := u) hα0 hα1 hu_norm heq.symm
      have hs1_eq := htangent_s1 heq
      refine ⟨dist S K / Real.sqrt (1 - (1 / v) ^ 2), hs0_nn, by linarith, ?_⟩
      rw [hray_eq]
      exact Metric.sphere_subset_closedBall hm0

/-- Repaired Algorithm 1 (`alg:two_robot_source_opt`, `main.tex:422-454`):
* Case 2 (`dist K D / v ≥ dist S D`): returns `dist S D`.
* Case 3a (segment `[K, D]` intersects the Apollonius circle, equivalently `∠SKD ≤ arcsin (1 / v)`
  and `s₁ ≤ |KD|`): returns `dist K D / v` (achieved at the ray intersection point).
* Case 3b (otherwise): returns `sInf {(dist K M + dist M D) / v | M ∈ apolloniusCircle S K v}`
  (attained at the angle-bisector root of Alhazen's quartic). -/
noncomputable def alg1Repaired (S K D : Plane) (v : ℝ) : ℝ :=
  by
    classical
    exact
      if dist S D ≤ dist K D / v then dist S D
      else if segIntersectsApollonius S K D v then dist K D / v
      else sInf {T : ℝ | ∃ M ∈ apolloniusCircle S K v, T = (dist K M + dist M D) / v}

/-- **Theorem 2.1 (Repaired Algorithm 1 Optimality)** (`\label{thm:source}`, `main.tex:456-462`):
For every two-robot instance with `r₁` starting at `S` (speed `1`) and `r_v` starting at `K`
(speed `v > 1`), `alg1Repaired S K D v` equals the exact optimal Euclidean delivery time
`optEucl (twoRobotInstance S D S K v hv)`. -/
theorem thm_source_repaired (S K D : Plane) {v : ℝ} (hv : 1 < v) :
    alg1Repaired S K D v = optEucl (twoRobotInstance S D S K v hv) := by
  have hv0 : 0 < v := by linarith
  have hα0 : 0 < (1 : ℝ) / v := one_div_pos.mpr hv0
  have hα1 : (1 : ℝ) / v < 1 := (div_lt_one hv0).mpr hv
  classical
  unfold alg1Repaired
  split_ifs with hcase2 hseg
  · -- Case 2: slow robot delivers solo
    have h2 : dist S S + dist S D ≤ dist K D / v := by simpa using hcase2
    simpa using (twoRobot_opt_case2 hv h2).symm
  · -- Case 3a: segment `[K, D]` meets the closed Apollonius ball, hence meets the Apollonius circle
    push Not at hcase2
    obtain ⟨Mstar, hMstar_mem, hMstar_min, _, hopt⟩ := lm_on_apollonius hv hcase2
    have hlb : dist K D / v ≤ optEucl (twoRobotInstance S D S K v hv) := by
      rw [hopt]
      exact div_le_div_of_nonneg_right (dist_triangle K Mstar D) hv0.le
    obtain ⟨s, hs0, hsD, hmem⟩ := hseg
    rw [EuclideanGeometry.Sphere.center_apollonius,
      EuclideanGeometry.Sphere.radius_apollonius] at hmem
    have hKD_ne : K ≠ D := by
      intro h; subst h
      have hSK_ne : S ≠ K := fun h' ↦ by subst h'; simp at hcase2
      have hmemK : K ∈ Metric.closedBall (EuclideanGeometry.Sphere.apolloniusCenter S K (1 / v))
          (EuclideanGeometry.Sphere.apolloniusRadius S K (1 / v)) := by
        simpa using hmem
      exact EuclideanGeometry.Sphere.right_notMem_closedBall_apollonius hα0.le hα1 hSK_ne hmemK
    have hKD_pos : 0 < dist K D := dist_pos.mpr hKD_ne
    let γ : ℝ → Plane := fun t ↦ (t / dist K D) • (D - K) + K
    have hM_exists : ∃ t ∈ Set.Icc s (dist K D), γ t ∈ apolloniusCircle S K v := by
      let g : ℝ → ℝ := fun t ↦ dist (γ t) S - (1 / v) * dist (γ t) K
      have hγ_cont : Continuous γ :=
        ((continuous_id.div_const _).smul continuous_const).add continuous_const
      have hg_cont : ContinuousOn g (Set.Icc s (dist K D)) :=
        ((hγ_cont.dist continuous_const).sub
          (continuous_const.mul (hγ_cont.dist continuous_const))).continuousOn
      have hgs : g s ≤ 0 := by
        dsimp [g, γ]
        have h1 := (EuclideanGeometry.Sphere.mem_closedBall_apollonius_iff
          (p := (s / dist K D) • (D - K) + K) (z := S) (t := K) hα0.le hα1).mp hmem
        linarith
      have hgD : 0 ≤ g (dist K D) := by
        have hγD : γ (dist K D) = D := by
          dsimp [γ]; rw [div_self hKD_pos.ne', one_smul, sub_add_cancel]
        dsimp [g]; rw [hγD, dist_comm D S, dist_comm D K, one_div_mul_eq_div]; linarith
      obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc hsD hg_cont ⟨hgs, hgD⟩
      refine ⟨t, ht_mem, ?_⟩
      rw [(lm_apollonius S K hv).2.2.1]
      have h1 : dist (γ t) S = (1 / v) * dist (γ t) K := sub_eq_zero.mp ht0
      have h2 := congr_arg (v * ·) h1
      field_simp [hv0.ne'] at h2
      linarith
    obtain ⟨t, ht_mem, ht_circle⟩ := hM_exists
    have ht0 : 0 ≤ t := le_trans hs0 ht_mem.1
    have htD : t ≤ dist K D := ht_mem.2
    have hcol : dist K (γ t) + dist (γ t) D = dist K D := by
      have h1 : dist K (γ t) = t := by
        rw [dist_comm, dist_eq_norm_sub]
        dsimp [γ]
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (div_nonneg ht0 hKD_pos.le),
          ← dist_eq_norm_sub D K, show dist D K = dist K D from dist_comm D K,
          div_mul_cancel₀ _ hKD_pos.ne']
      have h2 : dist (γ t) D = dist K D - t := by
        rw [dist_eq_norm_sub]
        have hsub : γ t - D = (t / dist K D - 1) • (D - K) := by
          dsimp [γ]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm_sub D K,
          show dist D K = dist K D from dist_comm D K]
        have hle1 : t / dist K D ≤ 1 := (div_le_one hKD_pos).mpr htD
        rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
        field_simp [hKD_pos.ne']
        ring
      linarith
    have hub : optEucl (twoRobotInstance S D S K v hv) ≤ dist K D / v := by
      rw [hopt, ← hcol]
      exact hMstar_min (γ t) ht_circle
    exact (le_antisymm hub hlb).symm
  · -- Case 3b: minimum over the Apollonius circle
    push Not at hcase2
    obtain ⟨Mstar, hMstar_mem, hMstar_min, _, hopt⟩ := lm_on_apollonius hv hcase2
    rw [hopt]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨Mstar, hMstar_mem, rfl⟩
      rintro T ⟨M, _, rfl⟩
      positivity
    · refine le_csInf ⟨(dist K Mstar + dist Mstar D) / v, Mstar, hMstar_mem, rfl⟩ ?_
      rintro T ⟨M, hM, rfl⟩
      exact hMstar_min M hM

/-- **Angle-Bisector Characterization (Theorem 2.1, `main.tex:532-535`)**:
When `K ≠ S`, `dist K D / v < dist S D` (Case 3), and segment `[K, D]` does not intersect the
Apollonius circle, any minimizer `M* ∈ apolloniusCircle S K v` of `dist K M + dist M D` satisfies
the reflection/angle-bisector identity `∠K M* C = ∠D M* C` (where `C` is the Apollonius center). -/
theorem optimal_handover_angle_bisector {S K D Mstar : Plane} {v : ℝ} (hv : 1 < v)
    (hKS : K ≠ S) (hcase3 : dist K D / v < dist S D)
    (hno_seg : ¬ segIntersectsApollonius S K D v)
    (hMstar_mem : Mstar ∈ apolloniusCircle S K v)
    (hMstar_min : ∀ M ∈ apolloniusCircle S K v,
      dist K Mstar + dist Mstar D ≤ dist K M + dist M D) :
    let C := (apolloniusCircle S K v).center
    EuclideanGeometry.angle K Mstar C = EuclideanGeometry.angle D Mstar C := by
  have hv0 : 0 < v := by linarith
  have hα0 : 0 < (1 : ℝ) / v := one_div_pos.mpr hv0
  have hα1 : (1 : ℝ) / v < 1 := (div_lt_one hv0).mpr hv
  let C := (apolloniusCircle S K v).center
  let R := (apolloniusCircle S K v).radius
  have hR_pos : 0 < R := by
    rw [show R = v * dist S K / (v ^ 2 - 1) from (lm_apollonius S K hv).2.1]
    have hv2 : 0 < v ^ 2 - 1 := by nlinarith
    exact div_pos (mul_pos hv0 (dist_pos.mpr hKS.symm)) hv2
  have hMC : dist Mstar C = R := EuclideanGeometry.mem_sphere.mp hMstar_mem
  have hMstar_ne_C : Mstar ≠ C := fun h ↦ by rw [h, dist_self] at hMC; linarith
  have hMstar_ratio : dist Mstar K = v * dist Mstar S :=
    (lm_apollonius S K hv).2.2.1 Mstar |>.mp hMstar_mem
  have hMstar_ne_K : Mstar ≠ K := by
    intro h
    rw [h, dist_self] at hMstar_ratio
    have hKS_pos : 0 < dist K S := dist_pos.mpr hKS
    nlinarith
  have hMstar_ne_D : Mstar ≠ D := by
    intro h
    rw [h, dist_comm D K, dist_comm D S] at hMstar_ratio
    have hdiv : dist K D / v = dist S D := by rw [hMstar_ratio]; field_simp [hv0.ne']
    linarith
  -- Construct orthonormal radial/tangent basis `(n, τ)` at `Mstar` (`n = (Mstar - C) / R`)
  let n : Plane := R⁻¹ • (Mstar - C)
  let τ : Plane := mkPlane (-n 1) (n 0)
  have hn_norm : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), ← dist_eq_norm_sub Mstar C,
      hMC, inv_mul_cancel₀ hR_pos.ne']
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := norm_sq_plane n
    rw [hn_norm, one_pow] at h
    exact h.symm
  have hτ_norm : ‖τ‖ = 1 := by
    have h : ‖τ‖ ^ 2 = 1 := by
      rw [norm_sq_plane]; dsimp [τ]; simp only [mkPlane_zero, mkPlane_one]; nlinarith
    nlinarith [norm_nonneg τ]
  have hnτ_inner : ⟪n, τ⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, τ]; ring
  -- Parameterize the circle around `Mstar`: `γ θ = C + R • (cos θ • n + sin θ • τ)`
  let γ : ℝ → Plane := fun θ ↦ C + (R * Real.cos θ) • n + (R * Real.sin θ) • τ
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ apolloniusCircle S K v := by
    intro θ
    rw [EuclideanGeometry.mem_sphere]
    have hdiff : γ θ - C = (R * Real.cos θ) • n + (R * Real.sin θ) • τ := by
      dsimp [γ]; abel
    have hsq : dist (γ θ) C ^ 2 = R ^ 2 := by
      have h1 : ‖(R * Real.cos θ) • n‖ = |R * Real.cos θ| := by
        rw [norm_smul, hn_norm, mul_one, Real.norm_eq_abs]
      have h2 : ‖(R * Real.sin θ) • τ‖ = |R * Real.sin θ| := by
        rw [norm_smul, hτ_norm, mul_one, Real.norm_eq_abs]
      rw [dist_eq_norm_sub, hdiff, norm_add_sq_real, h1, h2, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hnτ_inner, mul_zero, mul_zero, mul_zero,
        add_zero]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    exact (sq_eq_sq₀ dist_nonneg hR_pos.le).mp hsq
  have hγ0 : γ 0 = Mstar := by
    dsimp [γ, n]
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, zero_smul, add_zero]
    rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, add_sub_cancel]
  -- Differentiate `θ ↦ dist K (γ θ) + dist (γ θ) D` at `θ = 0`
  let φ : ℝ → ℝ := fun θ ↦ dist K (γ θ) + dist (γ θ) D
  have hmin0 : IsLocalMin φ 0 := Filter.Eventually.of_forall fun θ ↦ by
    dsimp [φ]; rw [hγ0]; exact hMstar_min (γ θ) (hγ_mem θ)
  have hderiv_dist : ∀ (P : Plane), Mstar ≠ P →
      HasDerivAt (fun θ ↦ dist (γ θ) P) (R * ⟪Mstar - P, τ⟫ / dist Mstar P) 0 := by
    intro P hMP
    have hd_pos : 0 < dist Mstar P := dist_pos.mpr hMP
    have hsq_eq : (fun θ ↦ dist (γ θ) P) = (fun θ ↦ Real.sqrt (dist (γ θ) P ^ 2)) := by
      ext θ; exact (Real.sqrt_sq dist_nonneg).symm
    rw [hsq_eq]
    have hγ_coords : ∀ θ, dist (γ θ) P ^ 2 =
        (C 0 + R * Real.cos θ * n 0 + R * Real.sin θ * τ 0 - P 0) ^ 2 +
        (C 1 + R * Real.cos θ * n 1 + R * Real.sin θ * τ 1 - P 1) ^ 2 := by
      intro θ; rw [dist_sq_plane]; simp [γ]
    have h0_deriv : HasDerivAt (fun θ ↦ C 0 + R * Real.cos θ * n 0 + R * Real.sin θ * τ 0 - P 0)
        (R * τ 0) 0 := by
      have hc := ((Real.hasDerivAt_cos 0).const_mul R).mul_const (n 0)
      have hs := ((Real.hasDerivAt_sin 0).const_mul R).mul_const (τ 0)
      have h := (((hasDerivAt_const 0 (C 0)).add hc).add hs).sub_const (P 0)
      convert h using 1
      simp
    have h1_deriv : HasDerivAt (fun θ ↦ C 1 + R * Real.cos θ * n 1 + R * Real.sin θ * τ 1 - P 1)
        (R * τ 1) 0 := by
      have hc := ((Real.hasDerivAt_cos 0).const_mul R).mul_const (n 1)
      have hs := ((Real.hasDerivAt_sin 0).const_mul R).mul_const (τ 1)
      have h := (((hasDerivAt_const 0 (C 1)).add hc).add hs).sub_const (P 1)
      convert h using 1
      simp
    have hval0 : C 0 + R * Real.cos 0 * n 0 + R * Real.sin 0 * τ 0 - P 0 = Mstar 0 - P 0 := by
      have := congr_arg (fun p : Plane ↦ p 0) hγ0
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hval1 : C 1 + R * Real.cos 0 * n 1 + R * Real.sin 0 * τ 1 - P 1 = Mstar 1 - P 1 := by
      have := congr_arg (fun p : Plane ↦ p 1) hγ0
      simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hsq_deriv : HasDerivAt (fun θ ↦ dist (γ θ) P ^ 2) (2 * (R * ⟪Mstar - P, τ⟫)) 0 := by
      have hsum := (HasDerivAt.pow h0_deriv 2).add (HasDerivAt.pow h1_deriv 2)
      have heq_fn : (fun θ ↦ dist (γ θ) P ^ 2) =
          (fun θ ↦ (C 0 + R * Real.cos θ * n 0 + R * Real.sin θ * τ 0 - P 0) ^ 2 +
            (C 1 + R * Real.cos θ * n 1 + R * Real.sin θ * τ 1 - P 1) ^ 2) :=
        funext hγ_coords
      rw [heq_fn]
      convert hsum using 1
      rw [hval0, hval1, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
      ring
    have hne0 : dist (γ 0) P ^ 2 ≠ 0 := by rw [hγ0]; exact (sq_pos_of_pos hd_pos).ne'
    have hsqrt : HasDerivAt (fun θ ↦ Real.sqrt (dist (γ θ) P ^ 2))
        (1 / (2 * Real.sqrt (dist (γ 0) P ^ 2)) * (2 * (R * ⟪Mstar - P, τ⟫))) 0 :=
      (Real.hasDerivAt_sqrt hne0).comp 0 hsq_deriv
    convert hsqrt using 1
    rw [hγ0, Real.sqrt_sq dist_nonneg]
    field_simp [hd_pos.ne']
  have hφ_deriv : HasDerivAt φ
      (R * ⟪Mstar - K, τ⟫ / dist Mstar K + R * ⟪Mstar - D, τ⟫ / dist Mstar D) 0 := by
    have hK := (hderiv_dist K hMstar_ne_K).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ dist_comm K (γ θ))
    have hD := hderiv_dist D hMstar_ne_D
    exact hK.add hD
  have hzero : R * ⟪Mstar - K, τ⟫ / dist Mstar K + R * ⟪Mstar - D, τ⟫ / dist Mstar D = 0 := by
    rw [← hφ_deriv.deriv]; exact hmin0.deriv_eq_zero
  -- Define unit vectors `uK = (K - Mstar) / |K - Mstar|`, `uD = (D - Mstar) / |D - Mstar|`
  let uK : Plane := (dist K Mstar)⁻¹ • (K - Mstar)
  let uD : Plane := (dist D Mstar)⁻¹ • (D - Mstar)
  have huK_norm : ‖uK‖ = 1 := by
    dsimp [uK]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm_sub K Mstar,
      inv_mul_cancel₀ (dist_pos.mpr hMstar_ne_K.symm).ne']
  have huD_norm : ‖uD‖ = 1 := by
    dsimp [uD]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm_sub D Mstar,
      inv_mul_cancel₀ (dist_pos.mpr hMstar_ne_D.symm).ne']
  have hτ_sum : ⟪uK, τ⟫ + ⟪uD, τ⟫ = 0 := by
    have hK1 : ⟪uK, τ⟫ = -(⟪Mstar - K, τ⟫ / dist Mstar K) := by
      dsimp [uK]
      rw [real_inner_smul_left, show K - Mstar = -(Mstar - K) by abel, inner_neg_left,
        dist_comm K Mstar]
      ring
    have hD1 : ⟪uD, τ⟫ = -(⟪Mstar - D, τ⟫ / dist Mstar D) := by
      dsimp [uD]
      rw [real_inner_smul_left, show D - Mstar = -(Mstar - D) by abel, inner_neg_left,
        dist_comm D Mstar]
      ring
    rw [hK1, hD1]
    have hdivR : ⟪Mstar - K, τ⟫ / dist Mstar K + ⟪Mstar - D, τ⟫ / dist Mstar D = 0 := by
      have hmul : R * (⟪Mstar - K, τ⟫ / dist Mstar K + ⟪Mstar - D, τ⟫ / dist Mstar D) = 0 := by
        rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
        exact hzero
      exact (mul_eq_zero.mp hmul).resolve_left hR_pos.ne'
    linarith
  -- Parseval identity in `ℝ²` for orthonormal basis `{n, τ}`: `⟪u, n⟫^2 + ⟪u, τ⟫^2 = ‖u‖^2`
  have hparseval : ∀ u : Plane, ⟪u, n⟫ ^ 2 + ⟪u, τ⟫ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    rw [norm_sq_plane, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial, τ, mkPlane_zero, mkPlane_one]
    have h1 : (u 0 * n 0 + u 1 * n 1) ^ 2 + (u 0 * -n 1 + u 1 * n 0) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) * (n 0 ^ 2 + n 1 ^ 2) := by ring
    nlinarith [hn_sq]
  have hsq_eq : ⟪uK, n⟫ ^ 2 = ⟪uD, n⟫ ^ 2 := by
    have hK := hparseval uK
    have hD := hparseval uD
    rw [huK_norm, one_pow] at hK
    rw [huD_norm, one_pow] at hD
    have hτ_eq : ⟪uK, τ⟫ = -⟪uD, τ⟫ := by linarith
    have hτ_sq : ⟪uK, τ⟫ ^ 2 = ⟪uD, τ⟫ ^ 2 := by rw [hτ_eq, neg_sq]
    linarith
  have hn_eq : ⟪uK, n⟫ = ⟪uD, n⟫ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq
    · -- `uK = -uD` implies `Mstar` lies on segment `[K, D]`, contradicting `hno_seg`!
      exfalso
      have hvec : uK + uD = 0 := by
        have h1 : ⟪uK + uD, n⟫ = 0 := by rw [inner_add_left]; linarith
        have h2 : ⟪uK + uD, τ⟫ = 0 := by rw [inner_add_left]; linarith
        have h3 := hparseval (uK + uD)
        rw [h1, h2] at h3
        have hnorm0 : ‖uK + uD‖ = 0 := by nlinarith [norm_nonneg (uK + uD)]
        exact norm_eq_zero.mp hnorm0
      have hsum_dist : dist K Mstar + dist Mstar D = dist K D := by
        have hK_eq : Mstar - K = (-dist K Mstar) • uK := by
          dsimp [uK]; rw [smul_smul, neg_mul, mul_inv_cancel₀ (dist_pos.mpr hMstar_ne_K.symm).ne',
            neg_one_smul]; abel
        have hD_eq : D - Mstar = dist D Mstar • uD := by
          dsimp [uD]; rw [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hMstar_ne_D.symm).ne', one_smul]
        have huD_eq : uD = -uK := eq_neg_of_add_eq_zero_right hvec
        have hDK : D - K = (dist K Mstar + dist Mstar D) • uD := by
          calc
            D - K = (Mstar - K) + (D - Mstar) := by abel
            _ = (-dist K Mstar) • uK + dist D Mstar • uD := by rw [hK_eq, hD_eq]
            _ = dist K Mstar • uD + dist Mstar D • uD := by
              rw [huD_eq, dist_comm D Mstar, smul_neg, neg_smul, smul_neg]
            _ = (dist K Mstar + dist Mstar D) • uD := (add_smul _ _ _).symm
        rw [dist_comm K D, dist_eq_norm_sub D K, hDK, norm_smul, huD_norm, mul_one,
          Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      apply hno_seg
      have hKD_pos : 0 < dist K D := by
        linarith [dist_pos.mpr hMstar_ne_K.symm, dist_nonneg (x := Mstar) (y := D)]
      refine ⟨dist K Mstar, dist_nonneg, by linarith [dist_nonneg (x := Mstar) (y := D)], ?_⟩
      have hpt : (dist K Mstar / dist K D) • (D - K) + K = Mstar := by
        have hK_eq : Mstar - K = dist K Mstar • (-uK) := by
          dsimp [uK]; rw [smul_neg, smul_smul,
            mul_inv_cancel₀ (dist_pos.mpr hMstar_ne_K.symm).ne', one_smul]; abel
        have hD_eq : D - Mstar = dist D Mstar • uD := by
          dsimp [uD]; rw [smul_smul, mul_inv_cancel₀ (dist_pos.mpr hMstar_ne_D.symm).ne', one_smul]
        have huD_eq : uD = -uK := eq_neg_of_add_eq_zero_right hvec
        have hDK : D - K = dist K D • uD := by
          rw [← hsum_dist, add_smul, dist_comm Mstar D, ← hD_eq, huD_eq, ← hK_eq]; abel
        rw [hDK, smul_smul, div_mul_cancel₀ _ hKD_pos.ne', huD_eq, ← hK_eq, sub_add_cancel]
      rw [hpt]
      exact Metric.sphere_subset_closedBall hMstar_mem
  -- Translate `⟪uK, n⟫ = ⟪uD, n⟫` into `cos (∠K Mstar C) = cos (∠D Mstar C)`
  have hcos_eq : Real.cos (EuclideanGeometry.angle K Mstar C) =
      Real.cos (EuclideanGeometry.angle D Mstar C) := by
    have hMC_vec : C - Mstar = (-R) • n := by
      dsimp [n]
      rw [smul_smul, neg_mul, mul_inv_cancel₀ hR_pos.ne', neg_one_smul]
      abel
    have h1 : Real.cos (EuclideanGeometry.angle K Mstar C) = -⟪uK, n⟫ := by
      change Real.cos (InnerProductGeometry.angle (K - Mstar) (C - Mstar)) = -⟪uK, n⟫
      rw [InnerProductGeometry.cos_angle, hMC_vec, real_inner_smul_right, norm_smul, hn_norm,
        mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos, ← dist_eq_norm_sub K Mstar]
      dsimp [uK]; rw [real_inner_smul_left]
      field_simp [hR_pos.ne', (dist_pos.mpr hMstar_ne_K.symm).ne']
    have h2 : Real.cos (EuclideanGeometry.angle D Mstar C) = -⟪uD, n⟫ := by
      change Real.cos (InnerProductGeometry.angle (D - Mstar) (C - Mstar)) = -⟪uD, n⟫
      rw [InnerProductGeometry.cos_angle, hMC_vec, real_inner_smul_right, norm_smul, hn_norm,
        mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos, ← dist_eq_norm_sub D Mstar]
      dsimp [uD]; rw [real_inner_smul_left]
      field_simp [hR_pos.ne', (dist_pos.mpr hMstar_ne_D.symm).ne']
    rw [h1, h2, hn_eq]
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcos_eq

/-- **Alhazen Collinearity & Degree-4 Algebraic Equation** (Theorem 2.1, `main.tex:545-555`):
In normalized coordinates centered at `C = (0, 0)` with `K = (dK, 0)` (`dK = |CK|`), radius `R`,
`D = (xD, yD)`, `M = (R cos α, R sin α)`, and `K' = (dK cos(2α), dK sin(2α))` (the reflection of
`K` across line `CM`), the corrected reflection-collinearity equation
`(dK cos(2α) - xD) * (yD - R sin α) = (dK sin(2α) - yD) * (xD - R cos α)` (correcting the
unscaled `|SK|`/`1` typo in `main.tex:551-553`) reduces under Weierstrass substitution
`t = tan(α / 2)` (`cos α = (1 - t²) / (1 + t²)`, `sin α = 2 t / (1 + t²)`) to the explicit
degree-4 Alhazen polynomial equation in `t`. -/
theorem alhazen_collinearity_and_quartic (dK R xD yD α : ℝ)
    (hcol : (dK * Real.cos (2 * α) - xD) * (yD - R * Real.sin α) =
      (dK * Real.sin (2 * α) - yD) * (xD - R * Real.cos α))
    (hcos_ne : Real.cos (α / 2) ≠ 0) :
    let t := Real.tan (α / 2)
    (dK + R) * yD * t ^ 4 + 2 * (dK * R + 2 * dK * xD + xD * R) * t ^ 3 -
      6 * dK * yD * t ^ 2 + 2 * (dK * R - 2 * dK * xD + xD * R) * t +
      (dK - R) * yD = 0 := by
  let t := Real.tan (α / 2)
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hcos : Real.cos α = (1 - t ^ 2) / (1 + t ^ 2) := by
    have h := Real.cos_two_mul (α / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    have ht : t = Real.sin (α / 2) / Real.cos (α / 2) := Real.tan_eq_sin_div_cos (α / 2)
    rw [h, ht]
    field_simp [hcos_ne]
    nlinarith
  have hsin : Real.sin α = 2 * t / (1 + t ^ 2) := by
    have h := Real.sin_two_mul (α / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    have ht : t = Real.sin (α / 2) / Real.cos (α / 2) := Real.tan_eq_sin_div_cos (α / 2)
    rw [h, ht]
    field_simp [hcos_ne]
    calc
      Real.sin (α / 2) * (Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2)
          = Real.sin (α / 2) * 1 := by rw [add_comm, hsc]
      _ = Real.sin (α / 2) := mul_one _
  have hcos2 : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
  have hsin2 : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  rw [hcos2, hsin2, hcos, hsin] at hcol
  have hpoly : (1 + t ^ 2) ^ 3 * (
      (dK * (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1) - xD) * (yD - R * (2 * t / (1 + t ^ 2))) -
      (dK * (2 * (2 * t / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) - yD) *
        (xD - R * ((1 - t ^ 2) / (1 + t ^ 2)))) =
      (1 + t ^ 2) * ((dK + R) * yD * t ^ 4 + 2 * (dK * R + 2 * dK * xD + xD * R) * t ^ 3 -
        6 * dK * yD * t ^ 2 + 2 * (dK * R - 2 * dK * xD + xD * R) * t +
        (dK - R) * yD) := by
    field_simp [h1t.ne']
    ring
  have hzero : (1 + t ^ 2) ^ 3 * (
      (dK * (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1) - xD) * (yD - R * (2 * t / (1 + t ^ 2))) -
      (dK * (2 * (2 * t / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2))) - yD) *
        (xD - R * ((1 - t ^ 2) / (1 + t ^ 2)))) = 0 := by
    rw [sub_eq_zero.mpr hcol, mul_zero]
  rw [hpoly] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left h1t.ne'

end Papers.arxiv_2109_12185
