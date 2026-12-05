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

public import Papers.arxiv_2109_12185.Defs

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Online Lower Bounds for Two Robots

Formalization of Section 5 (`sec:lower_bounds_two_robots`, `main.tex:1314-1481`) of
*Message Delivery in the Plane by Robots with Different Speeds* (`arXiv:2109.12185`).

We prove both general lower bounds unconditionally for every causal `OnlineAlgorithm 2` (allowing
arbitrary continuous Lipschitz trajectories and adaptive multi-point strategies), using exact
rational adversarial configurations and Cauchy–Schwarz convex dual certificates:

* `thm_lowerbound1` (Theorem 5.1, `\label{thm:lowerbound1}`, `main.tex:1327-1330`):
  When the fast robot does not know whether the slow robot starting at `S` has speed `0` or `1`,
  every online algorithm has competitive ratio at least `1.0391` (`10391 / 10000`).
* `thm_lowerbound2` (Theorem 5.2, `\label{thm:lowerbound2}`, `main.tex:1413-1416`):
  When the slow robot starting at `S` does not know the starting position of the fast robot,
  every online algorithm has competitive ratio at least `1.04059` (`104059 / 100000`).
-/

public section

namespace Papers.arxiv_2109_12185

/-! ### Section 1: Geometric and Continuity Helpers -/

/-- Cauchy–Schwarz linear lower bound on Euclidean distance in `Plane` for any vector `u` of norm
at most `1`. -/
private theorem inner_le_dist_of_norm_sq_le_one (ux uy : ℝ) (p q : Plane)
    (hu : ux ^ 2 + uy ^ 2 ≤ 1) :
    ux * (p 0 - q 0) + uy * (p 1 - q 1) ≤ dist p q := by
  by_cases hneg : ux * (p 0 - q 0) + uy * (p 1 - q 1) ≤ 0
  · exact le_trans hneg dist_nonneg
  · have hpos : 0 ≤ ux * (p 0 - q 0) + uy * (p 1 - q 1) := le_of_not_ge hneg
    rw [← sq_le_sq₀ hpos dist_nonneg, dist_sq_plane]
    have hlag : (ux ^ 2 + uy ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
        (ux * (p 0 - q 0) + uy * (p 1 - q 1)) ^ 2 +
        (ux * (p 1 - q 1) - uy * (p 0 - q 0)) ^ 2 := by ring
    have hsq : 0 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by positivity
    nlinarith [sq_nonneg (ux * (p 1 - q 1) - uy * (p 0 - q 0))]

/-- Lower bound on `dist p q` from a squared rational lower bound `r ^ 2 ≤ dist p q ^ 2`. -/
private theorem le_dist_of_sq_le {p q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) : r ≤ dist p q := by
  rw [← sq_le_sq₀ hr dist_nonneg, dist_sq_plane]
  exact h

/-- Upper bound on `dist p q` from a squared rational upper bound `dist p q ^ 2 ≤ r ^ 2`. -/
private theorem dist_le_of_sq_le {p q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ r ^ 2) : dist p q ≤ r := by
  rw [← sq_le_sq₀ dist_nonneg hr, dist_sq_plane]
  exact h

/-- Case split on `Fin 2`. -/
private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- Exact distance from exact squared coordinates. -/
private theorem dist_eq_of_sq_eq {p q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = r ^ 2) : dist p q = r :=
  le_antisymm (dist_le_of_sq_le hr h.le) (le_dist_of_sq_le hr h.ge)

/-- A two-robot schedule with a single handover `0 → 1` at point `M` and handover time `tM`
achieves total time `tM + dist M D / v`. -/
private theorem optEucl_le_two_robot_handover {I : Instance 2}
    (h0 : I.pos 0 = I.source) (hv0 : I.speed 0 = 1) (hv1 : 0 < I.speed 1)
    (M : Plane) (tM : ℝ)
    (hSM : dist I.source M ≤ tM) (hKM : dist (I.pos 1) M ≤ I.speed 1 * tM) :
    optEucl I ≤ tM + dist M I.dest / I.speed 1 := by
  have htM : 0 ≤ tM := le_trans dist_nonneg hSM
  let t2 : ℝ := tM + dist M I.dest / I.speed 1
  have htM2 : tM ≤ t2 := le_add_of_nonneg_right (div_nonneg dist_nonneg hv1.le)
  let c : Fin 2 → Fin 2 := ![0, 1]
  have hc : Function.Injective c := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢
  let q : Fin 3 → Plane := ![I.source, M, I.dest]
  let t : Fin 3 → ℝ := ![0, tM, t2]
  have hmono : Monotone t := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact htM
    · exact le_trans htM htM2
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact htM2
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl
  obtain ⟨s, hs⟩ := exists_schedule_of_chain_eucl I (by decide : 0 < 2) c hc q t le_rfl hmono
    rfl rfl
    (fun j ↦ by
      fin_cases j
      · change dist (I.pos 0) I.source ≤ I.speed 0 * 0
        simp [h0]
      · change dist (I.pos 1) M ≤ I.speed 1 * tM
        exact hKM)
    (fun j ↦ by
      fin_cases j
      · change dist I.source M ≤ I.speed 0 * (tM - 0)
        simpa [hv0] using hSM
      · change dist M I.dest ≤ I.speed 1 * (t2 - tM)
        have hsub : t2 - tM = dist M I.dest / I.speed 1 := by dsimp [t2]; ring
        rw [hsub, mul_div_cancel₀ _ hv1.ne'])
  have ht2_eq : t ⟨2, by decide⟩ = t2 := rfl
  rw [ht2_eq] at hs
  simpa [hs, t2] using optEucl_le_of_schedule s

/-- In any 2-robot Euclidean schedule with `I.speed 0 ≤ I.speed 1` and `0 < I.speed 1`, either the
total time is at least `min (dist S D / I.speed 0)` (when robot 0 delivers solo) or at least
`(dist K S + dist S D) / I.speed 1` (when robot 1 picks up at `S`), OR robot 1 meets robot 0 at
some time `t ∈ [0, s.totalTime]` and robot 1 is at `D` at time `s.totalTime`. -/
private theorem two_robot_schedule_cases {I : Instance 2}
    (h0pos : I.pos 0 = I.source) (hv0 : I.speed 0 = 1) (hv1 : 1 ≤ I.speed 1)
    (s : DeliverySchedule dist I) :
    dist I.source I.dest ≤ s.totalTime ∨
      (dist (I.pos 1) I.source + dist I.source I.dest) / I.speed 1 ≤ s.totalTime ∨
      (s.traj 1 s.totalTime = I.dest ∧
        ∃ t ∈ Set.Icc 0 s.totalTime, s.traj 0 t = s.traj 1 t) := by
  have hpos1 : 0 < I.speed 1 := by linarith
  by_cases hlast : s.carriers ⟨s.hops - 1, Nat.sub_lt s.hops_pos Nat.one_pos⟩ = 0
  · left
    have hv := s.valid_traj 0
    have hd := hv.dist_le le_rfl s.totalTime_nonneg
    have hdel : s.traj 0 s.totalTime = I.dest := by
      rw [← hlast]
      exact s.deliver_at_totalTime
    rw [hv.at_zero, h0pos, hdel, hv0, one_mul, zero_sub, abs_neg,
      abs_of_nonneg s.totalTime_nonneg] at hd
    exact hd
  · have hlast1 : s.carriers ⟨s.hops - 1, Nat.sub_lt s.hops_pos Nat.one_pos⟩ = 1 :=
      (fin2_eq_zero_or_one _).resolve_left hlast
    have hdel1 : s.traj 1 s.totalTime = I.dest := by
      rw [← hlast1]
      exact s.deliver_at_totalTime
    by_cases hfirst : s.carriers ⟨0, s.hops_pos⟩ = 1
    · right; left
      have hv := s.valid_traj 1
      have hpick : s.traj 1 (s.times 0) = I.source := by
        rw [← hfirst]; exact s.pickup
      have hd1 := hv.dist_le le_rfl s.t0_nonneg
      rw [hv.at_zero, hpick, zero_sub, abs_neg, abs_of_nonneg s.t0_nonneg] at hd1
      have htle : s.times 0 ≤ s.totalTime := s.time_le_totalTime 0
      have hd2 := hv.dist_le s.t0_nonneg s.totalTime_nonneg
      rw [hpick, hdel1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htle)] at hd2
      exact (div_le_iff₀ hpos1).mpr (by linarith)
    · right; right
      refine ⟨hdel1, ?_⟩
      have hfirst0 : s.carriers ⟨0, s.hops_pos⟩ = 0 :=
        (fin2_eq_zero_or_one _).resolve_right hfirst
      have hex : ∃ (j : ℕ) (hj : j + 1 < s.hops),
          s.carriers ⟨j, Nat.lt_of_succ_lt hj⟩ = 0 ∧ s.carriers ⟨j + 1, hj⟩ = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ (m : ℕ) (hm : m < s.hops), s.carriers ⟨m, hm⟩ = 0 := by
          intro m
          induction m with
          | zero => intro _; exact hfirst0
          | succ m ihm =>
            intro hm
            have hm0 := ihm (Nat.lt_of_succ_lt hm)
            have hne1 := hno m hm hm0
            exact (fin2_eq_zero_or_one (s.carriers ⟨m + 1, hm⟩)).resolve_right hne1
        have := hall0 (s.hops - 1) (Nat.sub_lt s.hops_pos Nat.one_pos)
        exact hlast this
      obtain ⟨j, hj, hc0, hc1⟩ := hex
      let tj : ℝ := s.times ⟨j + 1, Nat.lt_succ_of_lt hj⟩
      refine ⟨tj, ⟨s.time_nonneg _, s.time_le_totalTime _⟩, ?_⟩
      have hh := s.handover j hj
      rw [hc0, hc1] at hh
      exact hh

/-- Existence of a minimum meeting time in a nonempty closed subset of `[0, T]`. -/
private theorem exists_min_of_closed_subset_Icc {T : ℝ} {E : Set ℝ}
    (hE_sub : E ⊆ Set.Icc 0 T) (hE_closed : IsClosed E) (hE_ne : E.Nonempty) :
    ∃ t ∈ E, ∀ s ∈ E, t ≤ s := by
  have hcomp : IsCompact E := isCompact_Icc.of_isClosed_subset hE_closed hE_sub
  obtain ⟨t, htE, hmin⟩ := hcomp.exists_isMinOn hE_ne continuousOn_id
  exact ⟨t, htE, fun s hs ↦ hmin hs⟩

/-- Continuous trajectories on `[0, T]` make `{t ∈ [0, T] | f t = g t}` closed. -/
private theorem isClosed_Icc_eq {T : ℝ} {f g : ℝ → Plane}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) :
    IsClosed {t : ℝ | t ∈ Set.Icc 0 T ∧ f t = g t} := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun x hx ↦ hx.1
  have hfc : ContinuousOn f (Set.Icc 0 T) := hf.mono hsub
  have hgc : ContinuousOn g (Set.Icc 0 T) := hg.mono hsub
  have hcont : ContinuousOn (fun t ↦ dist (f t) (g t)) (Set.Icc 0 T) :=
    continuous_dist.comp_continuousOn (hfc.prodMk hgc)
  have heq : {t : ℝ | t ∈ Set.Icc 0 T ∧ f t = g t} =
      Set.Icc 0 T ∩ (fun t ↦ dist (f t) (g t)) ⁻¹' {0} := by
    ext t
    simp [dist_eq_zero]
  rw [heq]
  exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

/-! ### Section 2: Theorem 5.1 (Unknown Speed of the Slow Robot) -/

/-- Source point `S = (25/39, 0)` for the Theorem 5.1 adversarial pair. -/
noncomputable def lb1S : Plane := mkPlane (25 / 39) 0

/-- Starting position `K = (64/39, 0)` of the fast robot (`v = 8/5`) for Theorem 5.1. -/
noncomputable def lb1K : Plane := mkPlane (64 / 39) 0

/-- Destination `D = (448/975, 1536/975)` for Theorem 5.1 (corresponding to the 3-4-5 Apollonius
meeting angle `cos α = 4/5, sin α = 3/5` with `v = 8/5`). -/
noncomputable def lb1D : Plane := mkPlane (448 / 975) (1536 / 975)

/-- Adversarial instance `I₁` for Theorem 5.1 where the slow robot at `S` has speed `1`. -/
noncomputable def lb1InstSpeedOne : Instance 2 where
  source := lb1S
  dest := lb1D
  pos := ![lb1S, lb1K]
  speed := ![1, 8 / 5]
  speed_nonneg i := by fin_cases i <;> norm_num

/-- Adversarial instance `I₀` for Theorem 5.1 where the slow robot at `S` has speed `0`. -/
noncomputable def lb1InstSpeedZero : Instance 2 where
  source := lb1S
  dest := lb1D
  pos := ![lb1S, lb1K]
  speed := ![0, 8 / 5]
  speed_nonneg i := by fin_cases i <;> norm_num

/-- Both Theorem 5.1 instances are solvable (robot 1 has speed `8/5 > 0`). -/
theorem lb1InstSpeedOne_solvable : ∃ i, 0 < lb1InstSpeedOne.speed i :=
  ⟨1, by simp [lb1InstSpeedOne]⟩

/-- The speed-0 Theorem 5.1 instance is solvable (robot 1 has speed `8/5 > 0`). -/
theorem lb1InstSpeedZero_solvable : ∃ i, 0 < lb1InstSpeedZero.speed i :=
  ⟨1, by simp [lb1InstSpeedZero]⟩

/-- Exact distance `dist lb1K lb1S = 1`. -/
private theorem dist_lb1K_lb1S : dist lb1K lb1S = 1 := by
  refine dist_eq_of_sq_eq (by norm_num) ?_
  simp only [lb1K, lb1S, mkPlane_zero, mkPlane_one]
  norm_num

/-- Rational bounds `3/2 ≤ dist lb1S lb1D ≤ 793/500`. -/
private theorem dist_lb1S_lb1D_bounds :
    (3 / 2 : ℝ) ≤ dist lb1S lb1D ∧ dist lb1S lb1D ≤ 793 / 500 := by
  constructor
  · refine le_dist_of_sq_le (by norm_num) ?_
    simp only [lb1S, lb1D, mkPlane_zero, mkPlane_one]
    norm_num
  · refine dist_le_of_sq_le (by norm_num) ?_
    simp only [lb1S, lb1D, mkPlane_zero, mkPlane_one]
    norm_num

/-- Optimal delivery time of `lb1InstSpeedOne` is at most `50 / 39` (witnessed by meeting at
`M = (32/39, 24/39)`). -/
theorem optEucl_lb1InstSpeedOne_le : optEucl lb1InstSpeedOne ≤ 50 / 39 := by
  let M : Plane := mkPlane (32 / 39) (24 / 39)
  have hSM : dist lb1S M = 25 / 39 := by
    refine dist_eq_of_sq_eq (by norm_num) ?_
    simp only [lb1S, M, mkPlane_zero, mkPlane_one]; norm_num
  have hKM : dist lb1K M = 40 / 39 := by
    refine dist_eq_of_sq_eq (by norm_num) ?_
    simp only [lb1K, M, mkPlane_zero, mkPlane_one]; norm_num
  have hMD : dist M lb1D = 40 / 39 := by
    refine dist_eq_of_sq_eq (by norm_num) ?_
    simp only [M, lb1D, mkPlane_zero, mkPlane_one]; norm_num
  have hle := optEucl_le_two_robot_handover (I := lb1InstSpeedOne) rfl rfl
    (by simp [lb1InstSpeedOne])
    M (25 / 39) (by simpa [lb1InstSpeedOne] using hSM.le)
    (by simp only [lb1InstSpeedOne, Matrix.cons_val_one, Matrix.cons_val_fin_one, hKM]; norm_num)
  have hval : (25 / 39 : ℝ) + dist M lb1D / (8 / 5) = 50 / 39 := by rw [hMD]; norm_num
  change optEucl lb1InstSpeedOne ≤ (25 / 39 : ℝ) + dist M lb1D / (8 / 5) at hle
  linarith

/-- Optimal delivery time of `lb1InstSpeedZero` is at most `(1 + dist lb1S lb1D) / (8 / 5)`. -/
theorem optEucl_lb1InstSpeedZero_le :
    optEucl lb1InstSpeedZero ≤ (1 + dist lb1S lb1D) / (8 / 5) := by
  have h := optEucl_le_solo lb1InstSpeedZero 1 (by simp [lb1InstSpeedZero])
  simpa [lb1InstSpeedZero, dist_lb1K_lb1S] using h

/-- Convex dual certificate for Theorem 5.1: for every point `X : Plane` and handover time `t`
satisfying `dist lb1K X / (8/5) ≤ t` and `dist lb1S X ≤ t`, either `t + dist X lb1D / (8/5)`
exceeds `1.0391 * (50/39)` or `t + (dist X lb1S + dist lb1S lb1D) / (8/5)` exceeds
`1.0391 * (1 + dist lb1S lb1D) / (8/5)`. -/
private theorem lb1_dual_certificate (X : Plane) (t : ℝ)
    (htK : dist lb1K X ≤ (8 / 5 : ℝ) * t) (htS : dist lb1S X ≤ t) :
    (10391 / 10000 : ℝ) * (50 / 39) ≤ t + dist X lb1D / (8 / 5) ∨
      (10391 / 10000 : ℝ) * ((1 + dist lb1S lb1D) / (8 / 5)) ≤
        t + (dist X lb1S + dist lb1S lb1D) / (8 / 5) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h0⟩ := h
  -- Exact rational unit-ball dual vectors at optimal X*
  have hcsK : (-943 / 1000 : ℝ) * (X 0 - lb1K 0) + (83 / 250 : ℝ) * (X 1 - lb1K 1) ≤ dist X lb1K :=
    inner_le_dist_of_norm_sq_le_one _ _ X lb1K (by norm_num)
  have hcsS : (847 / 1000 : ℝ) * (X 0 - lb1S 0) + (531 / 1000 : ℝ) * (X 1 - lb1S 1) ≤ dist X lb1S :=
    inner_le_dist_of_norm_sq_le_one _ _ X lb1S (by norm_num)
  have hcsD : (93 / 250 : ℝ) * (X 0 - lb1D 0) + (-116 / 125 : ℝ) * (X 1 - lb1D 1) ≤ dist X lb1D :=
    inner_le_dist_of_norm_sq_le_one _ _ X lb1D (by norm_num)
  rw [dist_comm] at htK htS
  have hSD_hi : dist lb1S lb1D ≤ 793 / 500 := dist_lb1S_lb1D_bounds.2
  -- Dual weights: aK = 983548/781937, aS = 751600/781937, aD = 1, w1 = 8/5, w0 = 42967104/50825905
  let aK : ℝ := 983548 / 781937
  let aS : ℝ := 751600 / 781937
  let w1 : ℝ := 8 / 5
  let w0 : ℝ := 42967104 / 50825905
  let lam0 : ℝ := 2620943 / 5370888
  have hlin : aK * ((-943 / 1000 : ℝ) * (X 0 - lb1K 0) + (83 / 250 : ℝ) * (X 1 - lb1K 1)) +
      aS * ((847 / 1000 : ℝ) * (X 0 - lb1S 0) + (531 / 1000 : ℝ) * (X 1 - lb1S 1)) +
      ((93 / 250 : ℝ) * (X 0 - lb1D 0) + (-116 / 125 : ℝ) * (X 1 - lb1D 1)) ≤
      aK * dist X lb1K + aS * dist X lb1S + dist X lb1D := by
    have haK : 0 ≤ aK := by dsimp [aK]; norm_num
    have haS : 0 ≤ aS := by dsimp [aS]; norm_num
    nlinarith
  -- Express `aK * dist X lb1K + aS * dist X lb1S + dist X lb1D` via `T1` and `T0`
  have hcomb : aK * dist X lb1K + aS * dist X lb1S + dist X lb1D ≤
      w1 * (t + dist X lb1D / (8 / 5)) + w0 * (t + dist X lb1S / (8 / 5)) := by
    have hcoeffK : aK * dist X lb1K ≤ (w1 + w0 * lam0) * t := by
      have hw : aK * (8 / 5 : ℝ) = w1 + w0 * lam0 := by dsimp [aK, w1, w0, lam0]; norm_num
      have haK : 0 ≤ aK := by dsimp [aK]; norm_num
      have h1' : aK * dist X lb1K ≤ aK * ((8 / 5 : ℝ) * t) := mul_le_mul_of_nonneg_left htK haK
      rw [← mul_assoc, hw] at h1'
      exact h1'
    have hcoeffS : aS * dist X lb1S ≤ w0 * (1 - lam0) * t + w0 * (dist X lb1S / (8 / 5)) := by
      have hw : aS = w0 * (1 - lam0) + w0 / (8 / 5 : ℝ) := by dsimp [aS, w0, lam0]; norm_num
      have hw0 : 0 ≤ w0 * (1 - lam0) := by dsimp [w0, lam0]; norm_num
      have : aS * dist X lb1S = w0 * (1 - lam0) * dist X lb1S + w0 * (dist X lb1S / (8 / 5)) := by
        rw [hw]; ring
      nlinarith
    have hcoeffD : dist X lb1D = w1 * (dist X lb1D / (8 / 5)) := by dsimp [w1]; ring
    linarith
  -- Upper bound on `w1 * T1 + w0 * (T0 - |SD|/v)` from `h1` and `h0`
  have h0' : t + dist X lb1S / (8 / 5) <
      ((10391 / 10000 : ℝ) + (391 / 10000 : ℝ) * (793 / 500)) / (8 / 5) := by
    linarith
  have hw1p : 0 < w1 := by dsimp [w1]; norm_num
  have hw0p : 0 < w0 := by dsimp [w0]; norm_num
  have hupper : w1 * (t + dist X lb1D / (8 / 5)) + w0 * (t + dist X lb1S / (8 / 5)) <
      w1 * ((10391 / 10000 : ℝ) * (50 / 39)) +
      w0 * (((10391 / 10000 : ℝ) + (391 / 10000 : ℝ) * (793 / 500)) / (8 / 5)) := by
    nlinarith
  -- Notice `X 0` and `X 1` cancel identically on the LHS!
  have hcancel : aK * ((-943 / 1000 : ℝ) * (X 0 - lb1K 0) + (83 / 250 : ℝ) * (X 1 - lb1K 1)) +
      aS * ((847 / 1000 : ℝ) * (X 0 - lb1S 0) + (531 / 1000 : ℝ) * (X 1 - lb1S 1)) +
      ((93 / 250 : ℝ) * (X 0 - lb1D 0) + (-116 / 125 : ℝ) * (X 1 - lb1D 1)) =
      aK * ((943 / 1000 : ℝ) * (64 / 39)) +
      aS * ((-847 / 1000 : ℝ) * (25 / 39)) +
      ((-93 / 250 : ℝ) * (448 / 975) + (116 / 125 : ℝ) * (1536 / 975)) := by
    simp only [lb1K, lb1S, lb1D, mkPlane_zero, mkPlane_one]
    dsimp [aK, aS]
    ring
  rw [hcancel] at hlin
  have hnum : w1 * ((10391 / 10000 : ℝ) * (50 / 39)) +
      w0 * (((10391 / 10000 : ℝ) + (391 / 10000 : ℝ) * (793 / 500)) / (8 / 5)) ≤
      aK * ((943 / 1000 : ℝ) * (64 / 39)) +
      aS * ((-847 / 1000 : ℝ) * (25 / 39)) +
      ((-93 / 250 : ℝ) * (448 / 975) + (116 / 125 : ℝ) * (1536 / 975)) := by
    dsimp [aK, aS, w1, w0]
    norm_num
  linarith

/-- **Theorem 5.1** (`\label{thm:lowerbound1}`, `main.tex:1327-1330`):
For every causal online algorithm for two robots, on the adversarial pair
`(lb1InstSpeedOne, lb1InstSpeedZero)` where the fast robot at `K` does not know whether the slow
robot at `S` has speed `1` or `0`, the algorithm's competitive ratio is at least `1.0391`
(`10391 / 10000`) on at least one of the two instances. -/
theorem thm_lowerbound1 (A : OnlineAlgorithm 2) :
    (10391 / 10000 : ℝ) * optEucl lb1InstSpeedOne ≤
        (A.run lb1InstSpeedOne lb1InstSpeedOne_solvable).totalTime ∨
      (10391 / 10000 : ℝ) * optEucl lb1InstSpeedZero ≤
        (A.run lb1InstSpeedZero lb1InstSpeedZero_solvable).totalTime := by
  let s₁ := A.run lb1InstSpeedOne lb1InstSpeedOne_solvable
  let s₀ := A.run lb1InstSpeedZero lb1InstSpeedZero_solvable
  have hopt1 : optEucl lb1InstSpeedOne ≤ 50 / 39 := optEucl_lb1InstSpeedOne_le
  have hopt0 : optEucl lb1InstSpeedZero ≤ (1 + dist lb1S lb1D) / (8 / 5) :=
    optEucl_lb1InstSpeedZero_le
  have hSD_lo : (3 / 2 : ℝ) ≤ dist lb1S lb1D := dist_lb1S_lb1D_bounds.1
  rcases two_robot_schedule_cases (I := lb1InstSpeedOne) rfl rfl
    (by simp [lb1InstSpeedOne]; norm_num) s₁ with
    hsolo0 | hsolo1 | ⟨hdel1, t_meet, ht_meet_mem, hmeet⟩
  · -- Robot 0 delivers solo: `s₁.totalTime ≥ dist S D ≥ 3/2 ≥ 1.0391 * 50/39`
    left
    change dist lb1S lb1D ≤ s₁.totalTime at hsolo0
    nlinarith
  · -- Robot 1 picks up at S solo: `s₁.totalTime ≥ (1 + dist S D) / (8/5) ≥ 2.5 / 1.6`
    left
    change (dist lb1K lb1S + dist lb1S lb1D) / (8 / 5) ≤ s₁.totalTime at hsolo1
    rw [dist_lb1K_lb1S] at hsolo1
    nlinarith
  · -- Robot 1 delivers to `D` and meets robot 0 at some time `t_meet ∈ [0, s₁.totalTime]`
    let E₁ : Set ℝ :=
      {t | t ∈ Set.Icc 0 s₁.totalTime ∧ (s₁.traj 1 t = s₁.traj 0 t ∨ s₁.traj 1 t = lb1S)}
    have hE₁_closed : IsClosed E₁ := by
      have hc1 : ContinuousOn (s₁.traj 1) (Set.Ici 0) :=
        (s₁.valid_traj 1).continuousOn_eucl (lb1InstSpeedOne.speed_nonneg 1)
      have hc0 : ContinuousOn (s₁.traj 0) (Set.Ici 0) :=
        (s₁.valid_traj 0).continuousOn_eucl (lb1InstSpeedOne.speed_nonneg 0)
      have hA := isClosed_Icc_eq (T := s₁.totalTime) hc1 hc0
      have hB := isClosed_Icc_eq (T := s₁.totalTime) hc1 (continuousOn_const (c := lb1S))
      have hunion : E₁ = {t | t ∈ Set.Icc 0 s₁.totalTime ∧ s₁.traj 1 t = s₁.traj 0 t} ∪
          {t | t ∈ Set.Icc 0 s₁.totalTime ∧ s₁.traj 1 t = lb1S} := by
        ext t; simp [E₁]
      rw [hunion]
      exact hA.union hB
    have hE₁_ne : E₁.Nonempty := ⟨t_meet, ht_meet_mem, Or.inl hmeet.symm⟩
    obtain ⟨tstar, htstarE, htstar_min⟩ :=
      exists_min_of_closed_subset_Icc (E := E₁) (fun _ hx ↦ hx.1) hE₁_closed hE₁_ne
    have htstar0 : 0 ≤ tstar := htstarE.1.1
    have htstarT : tstar ≤ s₁.totalTime := htstarE.1.2
    by_cases hhitS : s₁.traj 1 tstar = lb1S
    · -- Robot 1 visited `S` at `tstar` and reached `D` at `s₁.totalTime`
      left
      have hv1 := s₁.valid_traj 1
      have hd1 := hv1.dist_le le_rfl htstar0
      rw [hv1.at_zero, hhitS, zero_sub, abs_neg, abs_of_nonneg htstar0] at hd1
      have hd2 := hv1.dist_le htstar0 s₁.totalTime_nonneg
      rw [hhitS, hdel1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htstarT)] at hd2
      change dist lb1K lb1S ≤ (8 / 5 : ℝ) * tstar at hd1
      change dist lb1S lb1D ≤ (8 / 5 : ℝ) * (s₁.totalTime - tstar) at hd2
      rw [dist_lb1K_lb1S] at hd1
      nlinarith
    · -- Robot 1 first meets robot 0 at `X = s₁.traj 1 tstar ≠ lb1S`
      have hmeet_star : s₁.traj 1 tstar = s₁.traj 0 tstar := htstarE.2.resolve_right hhitS
      let X : Plane := s₁.traj 1 tstar
      -- In `s₀`, robot 0 has speed 0, so it stays at `lb1S` forever
      have hs0_r0 : ∀ u, 0 ≤ u → s₀.traj 0 u = lb1S := fun u hu ↦
        (s₀.valid_traj 0).eq_start_of_speed_zero hu
      -- Claim: in `s₀`, robot 1 cannot hit `lb1S` during `[0, tstar]`
      have hs0_noS : ∀ u ∈ Set.Icc 0 tstar, s₀.traj 1 u ≠ lb1S := by
        by_contra hhit
        push Not at hhit
        let E₀ : Set ℝ := {u | u ∈ Set.Icc 0 tstar ∧ s₀.traj 1 u = lb1S}
        have hE₀_closed : IsClosed E₀ :=
          isClosed_Icc_eq ((s₀.valid_traj 1).continuousOn_eucl (lb1InstSpeedZero.speed_nonneg 1))
            continuousOn_const
        obtain ⟨u₀, hu₀E, hu₀_min⟩ :=
          exists_min_of_closed_subset_Icc (E := E₀) (fun _ hx ↦ hx.1) hE₀_closed hhit
        -- On `[0, u₀)`, robot 1 has not met robot 0 in either `s₁` or `s₀`
        have hagree := A.causal lb1InstSpeedOne lb1InstSpeedZero lb1InstSpeedOne_solvable
          lb1InstSpeedZero_solvable 1 u₀ hu₀E.1.1 rfl rfl rfl rfl (fun u hu j hj ↦ by
            have hj0 : j = 0 := (fin2_eq_zero_or_one j).resolve_right hj
            subst hj0
            refine ⟨?_, ?_⟩
            · intro heq
              have hlt : u < tstar := lt_of_lt_of_le hu.2 hu₀E.1.2
              have hmem : u ∈ E₁ := ⟨⟨hu.1, le_trans hlt.le htstarT⟩, Or.inl heq⟩
              exact not_lt.mpr (htstar_min u hmem) hlt
            · intro heq
              rw [hs0_r0 u hu.1] at heq
              have hmem : u ∈ E₀ := ⟨⟨hu.1, le_trans hu.2.le hu₀E.1.2⟩, heq⟩
              exact not_lt.mpr (hu₀_min u hmem) hu.2)
          u₀ ⟨hu₀E.1.1, le_rfl⟩
        have hs1_hit : s₁.traj 1 u₀ = lb1S := hagree.trans hu₀E.2
        rcases lt_or_eq_of_le hu₀E.1.2 with hlt | heq
        · have hmem : u₀ ∈ E₁ := ⟨⟨hu₀E.1.1, le_trans hu₀E.1.2 htstarT⟩, Or.inr hs1_hit⟩
          exact not_lt.mpr (htstar_min u₀ hmem) hlt
        · rw [heq] at hs1_hit
          exact hhitS hs1_hit
      -- Hence by causality on `[0, tstar]`, `s₀.traj 1 tstar = X`!
      have hs0_at_tstar : s₀.traj 1 tstar = X := by
        have hagree := A.causal lb1InstSpeedOne lb1InstSpeedZero lb1InstSpeedOne_solvable
          lb1InstSpeedZero_solvable 1 tstar htstar0 rfl rfl rfl rfl (fun u hu j hj ↦ by
            have hj0 : j = 0 := (fin2_eq_zero_or_one j).resolve_right hj
            subst hj0
            refine ⟨?_, ?_⟩
            · intro heq
              have hmem : u ∈ E₁ := ⟨⟨hu.1, le_trans hu.2.le htstarT⟩, Or.inl heq⟩
              exact not_lt.mpr (htstar_min u hmem) hu.2
            · intro heq
              rw [hs0_r0 u hu.1] at heq
              exact hs0_noS u ⟨hu.1, hu.2.le⟩ heq)
          tstar ⟨htstar0, le_rfl⟩
        exact hagree.symm
      -- In `s₀`, robot 0 is stuck at `lb1S ≠ lb1D`, so robot 1 must visit `lb1S` at some
      -- `tS > tstar` and deliver to `lb1D` at `s₀.totalTime`
      have hSD_ne : lb1S ≠ lb1D := by
        intro h
        have h0' := congr_arg (fun p : Plane ↦ p 0) h
        simp only [lb1S, lb1D, mkPlane_zero] at h0'
        norm_num at h0'
      have hs0_last1 : s₀.carriers ⟨s₀.hops - 1, Nat.sub_lt s₀.hops_pos Nat.one_pos⟩ = 1 := by
        by_contra hne
        have hc0 : s₀.carriers ⟨s₀.hops - 1, Nat.sub_lt s₀.hops_pos Nat.one_pos⟩ = 0 :=
          (fin2_eq_zero_or_one _).resolve_right hne
        have hdel0 := s₀.deliver_at_totalTime
        rw [hc0, hs0_r0 s₀.totalTime s₀.totalTime_nonneg] at hdel0
        exact hSD_ne hdel0
      have hs0_del1 : s₀.traj 1 s₀.totalTime = lb1D := by
        rw [← hs0_last1]; exact s₀.deliver_at_totalTime
      have hs0_visits_S : ∃ tS ∈ Set.Icc 0 s₀.totalTime, s₀.traj 1 tS = lb1S := by
        by_cases hfirst1 : s₀.carriers ⟨0, s₀.hops_pos⟩ = 1
        · refine ⟨s₀.times 0, ⟨s₀.t0_nonneg, s₀.time_le_totalTime 0⟩, ?_⟩
          rw [← hfirst1]; exact s₀.pickup
        · have hfirst0 : s₀.carriers ⟨0, s₀.hops_pos⟩ = 0 :=
            (fin2_eq_zero_or_one _).resolve_right hfirst1
          have hex : ∃ (j : ℕ) (hj : j + 1 < s₀.hops),
              s₀.carriers ⟨j, Nat.lt_of_succ_lt hj⟩ = 0 ∧ s₀.carriers ⟨j + 1, hj⟩ = 1 := by
            by_contra hno
            push Not at hno
            have hall0 : ∀ (m : ℕ) (hm : m < s₀.hops), s₀.carriers ⟨m, hm⟩ = 0 := by
              intro m
              induction m with
              | zero => intro _; exact hfirst0
              | succ m ihm =>
                intro hm
                have hm0 := ihm (Nat.lt_of_succ_lt hm)
                exact (fin2_eq_zero_or_one _).resolve_right (hno m hm hm0)
            have := hall0 (s₀.hops - 1) (Nat.sub_lt s₀.hops_pos Nat.one_pos)
            rw [hs0_last1] at this
            exact absurd this (by decide)
          obtain ⟨j, hj, hc0, hc1⟩ := hex
          let tj := s₀.times ⟨j + 1, Nat.lt_succ_of_lt hj⟩
          refine ⟨tj, ⟨s₀.time_nonneg _, s₀.time_le_totalTime _⟩, ?_⟩
          have hh := s₀.handover j hj
          rw [hc0, hc1, hs0_r0 tj (s₀.time_nonneg _)] at hh
          exact hh.symm
      obtain ⟨tS, htS_mem, htS_eq⟩ := hs0_visits_S
      have htstar_lt_tS : tstar < tS := by
        by_contra hle
        push Not at hle
        exact hs0_noS tS ⟨htS_mem.1, hle⟩ htS_eq
      -- Gather all Lipschitz bounds at `X` and `tstar`
      have htK : dist lb1K X ≤ (8 / 5 : ℝ) * tstar := by
        have h := (s₁.valid_traj 1).dist_le le_rfl htstar0
        rw [(s₁.valid_traj 1).at_zero, zero_sub, abs_neg, abs_of_nonneg htstar0] at h
        exact h
      have htS_bound : dist lb1S X ≤ tstar := by
        have h := (s₁.valid_traj 0).dist_le le_rfl htstar0
        rw [(s₁.valid_traj 0).at_zero, ← hmeet_star, zero_sub, abs_neg,
          abs_of_nonneg htstar0] at h
        simpa [lb1InstSpeedOne] using h
      have hT1_lb : tstar + dist X lb1D / (8 / 5) ≤ s₁.totalTime := by
        have h := (s₁.valid_traj 1).dist_le htstar0 s₁.totalTime_nonneg
        rw [hdel1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htstarT)] at h
        change dist X lb1D ≤ (8 / 5 : ℝ) * (s₁.totalTime - tstar) at h
        linarith
      have hT0_lb : tstar + (dist X lb1S + dist lb1S lb1D) / (8 / 5) ≤ s₀.totalTime := by
        have hA := (s₀.valid_traj 1).dist_le htstar0 htS_mem.1
        rw [hs0_at_tstar, htS_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr htstar_lt_tS.le)] at hA
        have hB := (s₀.valid_traj 1).dist_le htS_mem.1 s₀.totalTime_nonneg
        rw [htS_eq, hs0_del1, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr htS_mem.2)] at hB
        change dist X lb1S ≤ (8 / 5 : ℝ) * (tS - tstar) at hA
        change dist lb1S lb1D ≤ (8 / 5 : ℝ) * (s₀.totalTime - tS) at hB
        linarith
      -- Conclude by the exact rational convex dual certificate!
      rcases lb1_dual_certificate X tstar htK htS_bound with h1 | h0
      · left; nlinarith
      · right; nlinarith

/-! ### Section 3: Theorem 5.2 (Unknown Position of the Fast Robot) -/

/-- Source point `S = (0, 0)` for the Theorem 5.2 symmetric adversarial pair. -/
noncomputable def lb2S : Plane := mkPlane 0 0

/-- Destination point `D = (6/5, 0)` for Theorem 5.2. -/
noncomputable def lb2D : Plane := mkPlane (6 / 5) 0

/-- First adversarial position `K₁ = (-17/50, -47/50)` of the fast robot (`v = 27/10`). -/
noncomputable def lb2K1 : Plane := mkPlane (-17 / 50) (-47 / 50)

/-- Second adversarial position `K₂ = (-17/50, 47/50)` (reflection of `K₁` across `SD`). -/
noncomputable def lb2K2 : Plane := mkPlane (-17 / 50) (47 / 50)

/-- Adversarial instance `I₁` for Theorem 5.2 with fast robot (`v = 27/10`) at `K₁`. -/
noncomputable def lb2Inst1 : Instance 2 where
  source := lb2S
  dest := lb2D
  pos := ![lb2S, lb2K1]
  speed := ![1, 27 / 10]
  speed_nonneg i := by fin_cases i <;> norm_num

/-- Adversarial instance `I₂` for Theorem 5.2 with fast robot (`v = 27/10`) at `K₂`. -/
noncomputable def lb2Inst2 : Instance 2 where
  source := lb2S
  dest := lb2D
  pos := ![lb2S, lb2K2]
  speed := ![1, 27 / 10]
  speed_nonneg i := by fin_cases i <;> norm_num

/-- `lb2Inst1` is solvable. -/
theorem lb2Inst1_solvable : ∃ i, 0 < lb2Inst1.speed i := ⟨1, by simp [lb2Inst1]⟩

/-- `lb2Inst2` is solvable. -/
theorem lb2Inst2_solvable : ∃ i, 0 < lb2Inst2.speed i := ⟨1, by simp [lb2Inst2]⟩

/-- Upper bound `optEucl lb2Inst1 ≤ 703176 / 1000000` (witnessed by meeting at
`M₁ = (1387/5000, -2169/10000)`). -/
theorem optEucl_lb2Inst1_le : optEucl lb2Inst1 ≤ 703176 / 1000000 := by
  let M : Plane := mkPlane (1387 / 5000) (-2169 / 10000)
  let tM : ℝ := 352156 / 1000000
  have hSM : dist lb2S M ≤ tM := by
    refine dist_le_of_sq_le (by dsimp [tM]; norm_num) ?_
    simp only [lb2S, M, mkPlane_zero, mkPlane_one, tM]; norm_num
  have hKM : dist lb2K1 M ≤ (27 / 10 : ℝ) * tM := by
    refine dist_le_of_sq_le (by dsimp [tM]; norm_num) ?_
    simp only [lb2K1, M, mkPlane_zero, mkPlane_one, tM]; norm_num
  have hMD : dist M lb2D ≤ 947754 / 1000000 := by
    refine dist_le_of_sq_le (by norm_num) ?_
    simp only [M, lb2D, mkPlane_zero, mkPlane_one]; norm_num
  have hle := optEucl_le_two_robot_handover (I := lb2Inst1) rfl rfl (by simp [lb2Inst1]) M tM
    (by simpa [lb2Inst1] using hSM) (by simpa [lb2Inst1] using hKM)
  have hnum : tM + (947754 / 1000000 : ℝ) / (27 / 10) ≤ 703176 / 1000000 := by
    dsimp [tM]; norm_num
  have hdiv : dist M lb2D / (27 / 10 : ℝ) ≤ (947754 / 1000000 : ℝ) / (27 / 10) :=
    div_le_div_of_nonneg_right hMD (by norm_num)
  change optEucl lb2Inst1 ≤ tM + dist M lb2D / (27 / 10) at hle
  linarith

/-- Upper bound `optEucl lb2Inst2 ≤ 703176 / 1000000` (witnessed by meeting at
`M₂ = (1387/5000, 2169/10000)`). -/
theorem optEucl_lb2Inst2_le : optEucl lb2Inst2 ≤ 703176 / 1000000 := by
  let M : Plane := mkPlane (1387 / 5000) (2169 / 10000)
  let tM : ℝ := 352156 / 1000000
  have hSM : dist lb2S M ≤ tM := by
    refine dist_le_of_sq_le (by dsimp [tM]; norm_num) ?_
    simp only [lb2S, M, mkPlane_zero, mkPlane_one, tM]; norm_num
  have hKM : dist lb2K2 M ≤ (27 / 10 : ℝ) * tM := by
    refine dist_le_of_sq_le (by dsimp [tM]; norm_num) ?_
    simp only [lb2K2, M, mkPlane_zero, mkPlane_one, tM]; norm_num
  have hMD : dist M lb2D ≤ 947754 / 1000000 := by
    refine dist_le_of_sq_le (by norm_num) ?_
    simp only [M, lb2D, mkPlane_zero, mkPlane_one]; norm_num
  have hle := optEucl_le_two_robot_handover (I := lb2Inst2) rfl rfl (by simp [lb2Inst2]) M tM
    (by simpa [lb2Inst2] using hSM) (by simpa [lb2Inst2] using hKM)
  have hnum : tM + (947754 / 1000000 : ℝ) / (27 / 10) ≤ 703176 / 1000000 := by
    dsimp [tM]; norm_num
  have hdiv : dist M lb2D / (27 / 10 : ℝ) ≤ (947754 / 1000000 : ℝ) / (27 / 10) :=
    div_le_div_of_nonneg_right hMD (by norm_num)
  change optEucl lb2Inst2 ≤ tM + dist M lb2D / (27 / 10) at hle
  linarith

/-- Convex dual certificate on `ℝ⁴` for Theorem 5.2 (using the exact Pythagorean triple
`(660/1021, 779/1021)` with `660² + 779² = 1021²`): for ANY points `X₁, X₂ : Plane` and times
`t₁, t₂` satisfying the adaptive causal bounds, `max T₁ T₂ ≥ 1.04059 * (703176 / 1000000)`. -/
private theorem lb2_dual_certificate (X₁ X₂ : Plane) (t₁ t₂ T₁ T₂ : ℝ)
    (ht1S : dist lb2S X₁ ≤ t₁) (ht1K : dist lb2K1 X₁ ≤ (27 / 10 : ℝ) * t₁)
    (hT1 : t₁ + dist X₁ lb2D / (27 / 10 : ℝ) ≤ T₁)
    (ht2step : t₁ + dist X₁ X₂ ≤ t₂) (ht2K : dist lb2K2 X₂ ≤ (27 / 10 : ℝ) * t₂)
    (hT2 : t₂ + dist X₂ lb2D / (27 / 10 : ℝ) ≤ T₂) :
    (104059 / 100000 : ℝ) * (703176 / 1000000) ≤ T₁ ∨
      (104059 / 100000 : ℝ) * (703176 / 1000000) ≤ T₂ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  -- Exact rational dual parameters from Pythagorean triple (660, 779, 1021)
  let v : ℝ := 27 / 10
  let cx : ℝ := 660 / 1021
  let sy : ℝ := 779 / 1021
  let A : ℝ := (v - 1) / (2 * (v - cx))
  let w1 : ℝ := A
  let w2 : ℝ := 1 - A
  let lam2 : ℝ := 1 - A / w2
  let u12x : ℝ := ((1 - lam2) * cx - 1) / (v * lam2)
  let u12y : ℝ := -(1 - lam2) * sy / (v * lam2)
  have hu12_norm : u12x ^ 2 + u12y ^ 2 ≤ 1 := by
    dsimp [u12x, u12y, lam2, w2, A, cx, sy, v]; norm_num
  have hcsK1 : cx * (X₁ 0 - lb2K1 0) + sy * (X₁ 1 - lb2K1 1) ≤ dist X₁ lb2K1 :=
    inner_le_dist_of_norm_sq_le_one cx sy X₁ lb2K1 (by dsimp [cx, sy]; norm_num)
  have hcsK2 : cx * (X₂ 0 - lb2K2 0) + (-sy) * (X₂ 1 - lb2K2 1) ≤ dist X₂ lb2K2 :=
    inner_le_dist_of_norm_sq_le_one cx (-sy) X₂ lb2K2 (by dsimp [cx, sy]; norm_num)
  have hcsS1 : (1 : ℝ) * (X₁ 0 - lb2S 0) + (0 : ℝ) * (X₁ 1 - lb2S 1) ≤ dist X₁ lb2S :=
    inner_le_dist_of_norm_sq_le_one 1 0 X₁ lb2S (by norm_num)
  have hcsD1 : (-1 : ℝ) * (X₁ 0 - lb2D 0) + (0 : ℝ) * (X₁ 1 - lb2D 1) ≤ dist X₁ lb2D :=
    inner_le_dist_of_norm_sq_le_one (-1) 0 X₁ lb2D (by norm_num)
  have hcsD2 : (-1 : ℝ) * (X₂ 0 - lb2D 0) + (0 : ℝ) * (X₂ 1 - lb2D 1) ≤ dist X₂ lb2D :=
    inner_le_dist_of_norm_sq_le_one (-1) 0 X₂ lb2D (by norm_num)
  have hcs12 : u12x * (X₁ 0 - X₂ 0) + u12y * (X₁ 1 - X₂ 1) ≤ dist X₁ X₂ :=
    inner_le_dist_of_norm_sq_le_one u12x u12y X₁ X₂ hu12_norm
  rw [dist_comm] at ht1S ht1K ht2K
  have hw1p : 0 < w1 := by dsimp [w1, A, cx, v]; norm_num
  have hw2p : 0 < w2 := by dsimp [w2, A, cx, v]; norm_num
  have hlam2p : 0 < lam2 := by dsimp [lam2, w2, A, cx, v]; norm_num
  have h1mlam2p : 0 < 1 - lam2 := by dsimp [lam2, w2, A, cx, v]; norm_num
  have hvpos : 0 < v := by dsimp [v]; norm_num
  -- Lower bound `T₁` via `dist X₁ lb2K1 / v + dist X₁ lb2D / v`
  have hT1_c : (cx * (X₁ 0 - lb2K1 0) + sy * (X₁ 1 - lb2K1 1)) / v +
      (-(X₁ 0 - lb2D 0)) / v ≤ T₁ := by
    have h1a : dist X₁ lb2K1 / v + dist X₁ lb2D / v ≤ T₁ := by
      have : dist X₁ lb2K1 / v ≤ t₁ := (div_le_iff₀' hvpos).mpr ht1K
      dsimp [v] at this ⊢; linarith
    have h1b : (cx * (X₁ 0 - lb2K1 0) + sy * (X₁ 1 - lb2K1 1)) / v ≤ dist X₁ lb2K1 / v :=
      div_le_div_of_nonneg_right hcsK1 hvpos.le
    have h1c : (-(X₁ 0 - lb2D 0)) / v ≤ dist X₁ lb2D / v :=
      div_le_div_of_nonneg_right (by linarith) hvpos.le
    linarith
  -- Lower bound `T₂` via convex combination of `(t₁ + dist X₁ X₂)` and `dist X₂ lb2K2 / v`
  have hT2_c : lam2 * ((X₁ 0 - lb2S 0) + (u12x * (X₁ 0 - X₂ 0) + u12y * (X₁ 1 - X₂ 1))) +
      (1 - lam2) * ((cx * (X₂ 0 - lb2K2 0) + (-sy) * (X₂ 1 - lb2K2 1)) / v) +
      (-(X₂ 0 - lb2D 0)) / v ≤ T₂ := by
    have ht2_a : dist X₁ lb2S + dist X₁ X₂ ≤ t₂ := by linarith
    have ht2_b : dist X₂ lb2K2 / v ≤ t₂ := (div_le_iff₀' hvpos).mpr ht2K
    have hcomb_t2 : lam2 * (dist X₁ lb2S + dist X₁ X₂) + (1 - lam2) * (dist X₂ lb2K2 / v) ≤ t₂ := by
      nlinarith
    have h2a : (X₁ 0 - lb2S 0) + (u12x * (X₁ 0 - X₂ 0) + u12y * (X₁ 1 - X₂ 1)) ≤
        dist X₁ lb2S + dist X₁ X₂ := by linarith
    have h2b : (cx * (X₂ 0 - lb2K2 0) + (-sy) * (X₂ 1 - lb2K2 1)) / v ≤ dist X₂ lb2K2 / v :=
      div_le_div_of_nonneg_right hcsK2 hvpos.le
    have h2c : (-(X₂ 0 - lb2D 0)) / v ≤ dist X₂ lb2D / v :=
      div_le_div_of_nonneg_right (by linarith) hvpos.le
    have hT2' : t₂ + dist X₂ lb2D / v ≤ T₂ := hT2
    have h2a' := mul_le_mul_of_nonneg_left h2a hlam2p.le
    have h2b' := mul_le_mul_of_nonneg_left h2b h1mlam2p.le
    calc
      lam2 * ((X₁ 0 - lb2S 0) + (u12x * (X₁ 0 - X₂ 0) + u12y * (X₁ 1 - X₂ 1))) +
          (1 - lam2) * ((cx * (X₂ 0 - lb2K2 0) + (-sy) * (X₂ 1 - lb2K2 1)) / v) +
          (-(X₂ 0 - lb2D 0)) / v
          ≤ lam2 * (dist X₁ lb2S + dist X₁ X₂) + (1 - lam2) * (dist X₂ lb2K2 / v) +
              dist X₂ lb2D / v := add_le_add (add_le_add h2a' h2b') h2c
      _ ≤ t₂ + dist X₂ lb2D / v := add_le_add hcomb_t2 le_rfl
      _ ≤ T₂ := hT2'
  -- Combine `w1 * hT1_c + w2 * hT2_c`: all `X₁, X₂` coordinates cancel identically!
  have hcomb : w1 * ((cx * (X₁ 0 - lb2K1 0) + sy * (X₁ 1 - lb2K1 1)) / v +
      (-(X₁ 0 - lb2D 0)) / v) +
      w2 * (lam2 * ((X₁ 0 - lb2S 0) + (u12x * (X₁ 0 - X₂ 0) + u12y * (X₁ 1 - X₂ 1))) +
        (1 - lam2) * ((cx * (X₂ 0 - lb2K2 0) + (-sy) * (X₂ 1 - lb2K2 1)) / v) +
        (-(X₂ 0 - lb2D 0)) / v) <
      (104059 / 100000 : ℝ) * (703176 / 1000000) := by
    have hwsum : w1 + w2 = 1 := by dsimp [w1, w2]; ring
    nlinarith
  have hcancel : w1 * ((cx * (X₁ 0 - lb2K1 0) + sy * (X₁ 1 - lb2K1 1)) / v +
      (-(X₁ 0 - lb2D 0)) / v) +
      w2 * (lam2 * ((X₁ 0 - lb2S 0) + (u12x * (X₁ 0 - X₂ 0) + u12y * (X₁ 1 - X₂ 1))) +
        (1 - lam2) * ((cx * (X₂ 0 - lb2K2 0) + (-sy) * (X₂ 1 - lb2K2 1)) / v) +
        (-(X₂ 0 - lb2D 0)) / v) =
      w1 * ((-cx * (-17 / 50) - sy * (-47 / 50) + 6 / 5) / v) +
      w2 * ((1 - lam2) * ((-cx * (-17 / 50) + sy * (47 / 50)) / v) + (6 / 5) / v) := by
    simp only [lb2K1, lb2K2, lb2S, lb2D, mkPlane_zero, mkPlane_one]
    dsimp [u12x, u12y, lam2, w2, w1, A, cx, sy, v]
    ring
  rw [hcancel] at hcomb
  have hnum : (104059 / 100000 : ℝ) * (703176 / 1000000) ≤
      w1 * ((-cx * (-17 / 50) - sy * (-47 / 50) + 6 / 5) / v) +
      w2 * ((1 - lam2) * ((-cx * (-17 / 50) + sy * (47 / 50)) / v) + (6 / 5) / v) := by
    dsimp [lam2, w2, w1, A, cx, sy, v]
    norm_num
  linarith

/-- Reflection across the horizontal axis `SD`. -/
private noncomputable def reflectY (p : Plane) : Plane :=
  mkPlane (p 0) (-p 1)

/-- Reflection across the horizontal axis preserves Euclidean distance. -/
private theorem dist_reflectY (p q : Plane) : dist (reflectY p) (reflectY q) = dist p q := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_plane, dist_sq_plane]
  simp only [reflectY, mkPlane_zero, mkPlane_one]
  ring

/-- `reflectY` fixes `lb2S`, `lb2D`, and swaps `lb2K1` with `lb2K2`. -/
private theorem reflectY_lb2_points :
    reflectY lb2S = lb2S ∧ reflectY lb2D = lb2D ∧
      reflectY lb2K1 = lb2K2 ∧ reflectY lb2K2 = lb2K1 := by
  refine ⟨plane_ext rfl (by simp [reflectY, lb2S]),
    plane_ext rfl (by simp [reflectY, lb2D]),
    plane_ext rfl (by simp [reflectY, lb2K1, lb2K2]; norm_num),
    plane_ext rfl (by simp [reflectY, lb2K1, lb2K2]; norm_num)⟩

/-- **Theorem 5.2** (`\label{thm:lowerbound2}`, `main.tex:1413-1416`):
For every causal online algorithm for two robots, on the symmetric adversarial pair
`(lb2Inst1, lb2Inst2)` where the slow robot at `S` does not know whether the fast robot starts at
`K₁` or `K₂`, the algorithm's competitive ratio is at least `1.04059` (`104059 / 100000`) on at
least one of the two instances. -/
theorem thm_lowerbound2 (A : OnlineAlgorithm 2) :
    (104059 / 100000 : ℝ) * optEucl lb2Inst1 ≤
        (A.run lb2Inst1 lb2Inst1_solvable).totalTime ∨
      (104059 / 100000 : ℝ) * optEucl lb2Inst2 ≤
        (A.run lb2Inst2 lb2Inst2_solvable).totalTime := by
  let s₁ := A.run lb2Inst1 lb2Inst1_solvable
  let s₂ := A.run lb2Inst2 lb2Inst2_solvable
  have hopt1 : optEucl lb2Inst1 ≤ 703176 / 1000000 := optEucl_lb2Inst1_le
  have hopt2 : optEucl lb2Inst2 ≤ 703176 / 1000000 := optEucl_lb2Inst2_le
  have hSD : dist lb2S lb2D = 6 / 5 := by
    refine dist_eq_of_sq_eq (by norm_num) ?_
    simp only [lb2S, lb2D, mkPlane_zero, mkPlane_one]; norm_num
  have hK1S : (9 / 10 : ℝ) ≤ dist lb2K1 lb2S := by
    refine le_dist_of_sq_le (by norm_num) ?_
    simp only [lb2K1, lb2S, mkPlane_zero, mkPlane_one]; norm_num
  have hK2S : (9 / 10 : ℝ) ≤ dist lb2K2 lb2S := by
    refine le_dist_of_sq_le (by norm_num) ?_
    simp only [lb2K2, lb2S, mkPlane_zero, mkPlane_one]; norm_num
  -- Analyze `s₁` and `s₂` via `two_robot_schedule_cases`
  rcases two_robot_schedule_cases (I := lb2Inst1) rfl rfl
    (by simp [lb2Inst1]; norm_num) s₁ with
    hsolo1_0 | hsolo1_1 | ⟨hdel1, t1m, ht1m_mem, hmeet1⟩
  · left; change dist lb2S lb2D ≤ s₁.totalTime at hsolo1_0; rw [hSD] at hsolo1_0; nlinarith
  · left
    change (dist lb2K1 lb2S + dist lb2S lb2D) / (27 / 10) ≤ s₁.totalTime at hsolo1_1
    rw [hSD] at hsolo1_1; nlinarith
  rcases two_robot_schedule_cases (I := lb2Inst2) rfl rfl
    (by simp [lb2Inst2]; norm_num) s₂ with
    hsolo2_0 | hsolo2_1 | ⟨hdel2, t2m, ht2m_mem, hmeet2⟩
  · right; change dist lb2S lb2D ≤ s₂.totalTime at hsolo2_0; rw [hSD] at hsolo2_0; nlinarith
  · right
    change (dist lb2K2 lb2S + dist lb2S lb2D) / (27 / 10) ≤ s₂.totalTime at hsolo2_1
    rw [hSD] at hsolo2_1; nlinarith
  -- Both executions have a meeting between robots `0` and `1`; take the earliest meeting times
  let E₁ : Set ℝ := {t | t ∈ Set.Icc 0 s₁.totalTime ∧ s₁.traj 0 t = s₁.traj 1 t}
  let E₂ : Set ℝ := {t | t ∈ Set.Icc 0 s₂.totalTime ∧ s₂.traj 0 t = s₂.traj 1 t}
  have hE₁_closed : IsClosed E₁ :=
    isClosed_Icc_eq ((s₁.valid_traj 0).continuousOn_eucl (lb2Inst1.speed_nonneg 0))
      ((s₁.valid_traj 1).continuousOn_eucl (lb2Inst1.speed_nonneg 1))
  have hE₂_closed : IsClosed E₂ :=
    isClosed_Icc_eq ((s₂.valid_traj 0).continuousOn_eucl (lb2Inst2.speed_nonneg 0))
      ((s₂.valid_traj 1).continuousOn_eucl (lb2Inst2.speed_nonneg 1))
  obtain ⟨t₁, ht₁E, ht₁_min⟩ :=
    exists_min_of_closed_subset_Icc (E := E₁) (fun _ hx ↦ hx.1) hE₁_closed ⟨t1m, ht1m_mem, hmeet1⟩
  obtain ⟨t₂, ht₂E, ht₂_min⟩ :=
    exists_min_of_closed_subset_Icc (E := E₂) (fun _ hx ↦ hx.1) hE₂_closed ⟨t2m, ht2m_mem, hmeet2⟩
  let X₁ : Plane := s₁.traj 0 t₁
  let X₂ : Plane := s₂.traj 0 t₂
  -- Common Lipschitz inequalities for `(X₁, t₁)` and `(X₂, t₂)`
  have ht1S : dist lb2S X₁ ≤ t₁ := by
    have h := (s₁.valid_traj 0).dist_le le_rfl ht₁E.1.1
    rw [(s₁.valid_traj 0).at_zero, zero_sub, abs_neg, abs_of_nonneg ht₁E.1.1] at h
    simpa [lb2Inst1] using h
  have ht1K : dist lb2K1 X₁ ≤ (27 / 10 : ℝ) * t₁ := by
    have h := (s₁.valid_traj 1).dist_le le_rfl ht₁E.1.1
    rw [(s₁.valid_traj 1).at_zero, ← ht₁E.2, zero_sub, abs_neg, abs_of_nonneg ht₁E.1.1] at h
    exact h
  have hT1 : t₁ + dist X₁ lb2D / (27 / 10 : ℝ) ≤ s₁.totalTime := by
    have h := (s₁.valid_traj 1).dist_le ht₁E.1.1 s₁.totalTime_nonneg
    rw [← ht₁E.2, hdel1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₁E.1.2)] at h
    change dist X₁ lb2D ≤ (27 / 10 : ℝ) * (s₁.totalTime - t₁) at h
    linarith
  have ht2S : dist lb2S X₂ ≤ t₂ := by
    have h := (s₂.valid_traj 0).dist_le le_rfl ht₂E.1.1
    rw [(s₂.valid_traj 0).at_zero, zero_sub, abs_neg, abs_of_nonneg ht₂E.1.1] at h
    simpa [lb2Inst2] using h
  have ht2K : dist lb2K2 X₂ ≤ (27 / 10 : ℝ) * t₂ := by
    have h := (s₂.valid_traj 1).dist_le le_rfl ht₂E.1.1
    rw [(s₂.valid_traj 1).at_zero, ← ht₂E.2, zero_sub, abs_neg, abs_of_nonneg ht₂E.1.1] at h
    exact h
  have hT2 : t₂ + dist X₂ lb2D / (27 / 10 : ℝ) ≤ s₂.totalTime := by
    have h := (s₂.valid_traj 1).dist_le ht₂E.1.1 s₂.totalTime_nonneg
    rw [← ht₂E.2, hdel2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht₂E.1.2)] at h
    change dist X₂ lb2D ≤ (27 / 10 : ℝ) * (s₂.totalTime - t₂) at h
    linarith
  -- Case split on `t₁ ≤ t₂` vs `t₂ ≤ t₁`
  rcases le_total t₁ t₂ with hle | hle
  · -- By causality on `[0, t₁]`, `s₂.traj 0 t₁ = s₁.traj 0 t₁ = X₁`
    have hagree : s₂.traj 0 t₁ = X₁ := (A.causal lb2Inst1 lb2Inst2 lb2Inst1_solvable
      lb2Inst2_solvable 0 t₁ ht₁E.1.1 rfl rfl rfl rfl (fun u hu j hj ↦ by
        have hj1 : j = 1 := (fin2_eq_zero_or_one j).resolve_left hj
        subst hj1
        refine ⟨?_, ?_⟩
        · intro heq
          have hmem : u ∈ E₁ := ⟨⟨hu.1, le_trans hu.2.le ht₁E.1.2⟩, heq⟩
          exact not_lt.mpr (ht₁_min u hmem) hu.2
        · intro heq
          have hlt2 : u < t₂ := lt_of_lt_of_le hu.2 hle
          have hmem : u ∈ E₂ := ⟨⟨hu.1, le_trans hlt2.le ht₂E.1.2⟩, heq⟩
          exact not_lt.mpr (ht₂_min u hmem) hlt2)
      t₁ ⟨ht₁E.1.1, le_rfl⟩).symm
    have ht2step : t₁ + dist X₁ X₂ ≤ t₂ := by
      have h := (s₂.valid_traj 0).dist_le ht₁E.1.1 ht₂E.1.1
      rw [hagree, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h
      change dist X₁ X₂ ≤ 1 * (t₂ - t₁) at h
      linarith
    rcases lb2_dual_certificate X₁ X₂ t₁ t₂ s₁.totalTime s₂.totalTime
      ht1S ht1K hT1 ht2step ht2K hT2 with h1 | h2
    · left; nlinarith
    · right; nlinarith
  · -- Symmetric case `t₂ ≤ t₁`: reflect across `SD` and apply the same dual certificate!
    have hagree : s₁.traj 0 t₂ = X₂ := A.causal lb2Inst1 lb2Inst2 lb2Inst1_solvable
      lb2Inst2_solvable 0 t₂ ht₂E.1.1 rfl rfl rfl rfl (fun u hu j hj ↦ by
        have hj1 : j = 1 := (fin2_eq_zero_or_one j).resolve_left hj
        subst hj1
        refine ⟨?_, ?_⟩
        · intro heq
          have hlt1 : u < t₁ := lt_of_lt_of_le hu.2 hle
          have hmem : u ∈ E₁ := ⟨⟨hu.1, le_trans hlt1.le ht₁E.1.2⟩, heq⟩
          exact not_lt.mpr (ht₁_min u hmem) hlt1
        · intro heq
          have hmem : u ∈ E₂ := ⟨⟨hu.1, le_trans hu.2.le ht₂E.1.2⟩, heq⟩
          exact not_lt.mpr (ht₂_min u hmem) hu.2)
      t₂ ⟨ht₂E.1.1, le_rfl⟩
    have ht1step : t₂ + dist X₂ X₁ ≤ t₁ := by
      have h := (s₁.valid_traj 0).dist_le ht₂E.1.1 ht₁E.1.1
      rw [hagree, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h
      change dist X₂ X₁ ≤ 1 * (t₁ - t₂) at h
      linarith
    obtain ⟨hrS, hrD, hrK1, hrK2⟩ := reflectY_lb2_points
    rcases lb2_dual_certificate (reflectY X₂) (reflectY X₁) t₂ t₁ s₂.totalTime s₁.totalTime
      (by rw [← hrS, dist_reflectY]; exact ht2S)
      (by rw [← hrK2, dist_reflectY]; exact ht2K)
      (by rw [← hrD, dist_reflectY]; exact hT2)
      (by rw [dist_reflectY]; exact ht1step)
      (by rw [← hrK1, dist_reflectY]; exact ht1K)
      (by rw [← hrD, dist_reflectY]; exact hT1) with h2 | h1
    · right; nlinarith
    · left; nlinarith

end Papers.arxiv_2109_12185
