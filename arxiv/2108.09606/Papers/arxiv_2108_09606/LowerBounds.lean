module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songhua Li, Minming Li, Lingjie Duan,
   Victor C. S. Lee, "Online Ride-Hitching in UAV Travelling", arXiv:2108.09606,
   https://arxiv.org/abs/2108.09606. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09606.Offline
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Online Ride-Hitching in UAV Travelling: Lower Bounds on Competitive Ratios

Formalizes Section 4 (`Lower Bounds on Competitive Ratios`, `main.tex:250-298`) together with
Appendices C–D (`main.tex:454-528`) from `arXiv:2108.09606`.

## Main definitions

* `Papers.arxiv_2108_09606.ValidOnlineStream`: Nonempty stream of valid rides in non-decreasing
  release-time order.
* `Papers.arxiv_2108_09606.FlexibleGapStream`: Valid online stream of rides with velocity `v`
  and flexible time gaps `Δt_i ∈ [0, T_ra + T_f0]`.
* `Papers.arxiv_2108_09606.DeterministicOnlineAlg`: Causal, irrevocable deterministic online
  algorithm mapping online streams to feasible selections.
* `Papers.arxiv_2108_09606.IsCompetitive`: Competitive ratio predicate `ξ_ALG(S) ≤ ρ * ξ_OPT(S)`.
* `generalLowerBound`: Lower bound formula of Theorem 3 (Eq. (10), `main.tex:294-297`).

## Main results

* `Papers.arxiv_2108_09606.defaultPower_sufficient_after_Tra_add_Tf0` and
  `arrivalTime_ge_noRide_of_timeGap_ge_noRide` (Proposition 3, `main.tex:281-285`, sharp repairs).
* `Papers.arxiv_2108_09606.timeGap_gt_Tra_add_Tf0_improves_counterexample`: Witness showing a
  ride with `Δt_i > T_ra + T_f0` and `v_i < v₀` can strictly improve on `ξ(∅)`.
* `minSavedLength_le_of_no_waiting` (Lemma 1, `main.tex:287-289`) and its waiting-time
  generalization
  `Papers.arxiv_2108_09606.minSavedLengthAfter_le_of_wait_le`.
* `Papers.arxiv_2108_09606.arrivalTime_ge_of_wait_ge`: Fundamental arrival-time lower bound in
  terms of waiting time `T` and `Len(T)` for rides of velocity `≤ v < v₀`.
* `Papers.arxiv_2108_09606.general_lower_bound` (Theorem 3,
  `main.tex:292-298`): Unconditional lower bound on the competitive ratio of every deterministic
  online algorithm under flexible `Δt_i ∈ [0, T_ra + T_f0]`.
-/

public section

namespace Papers.arxiv_2108_09606

/-! ### Proposition 3 (`\label{themaximumpossibletimegap}`, `main.tex:281-285`) -/

/-- Default-trajectory charging sufficiency at `T_ra + T_f0` (`main.tex:281`):
for any `t ≥ T_ra + T_f0`, recharging from `T_f0` to `t` supplies at least the energy needed to
fly nonstop from `l_f` to `A`; moreover, any ride `V` with `v ≤ v₀` that the UAV can only reach
after departing `l_f` at time `r ≥ T_ra + T_f0` cannot beat `ξ(∅)`. -/
public theorem defaultPower_sufficient_after_Tra_add_Tf0 (I : Instance) {t : ℝ}
    (ht : I.minRechargeTime + I.initFlyTime ≤ t) :
    (I.a - I.initFlyDist) / I.v₀ * (I.β - I.α) ≤ (t - I.initFlyTime) * I.α := by
  rw [← I.minRechargeTime_mul_α]
  exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt I.hα)

/-- Any ride released at `r ≥ T_ra + T_f0` with `v ≤ v₀` that cannot be boarded before flying
from `l_f` starting at `r` yields arrival time at least `ξ(∅)`. -/
public theorem arrivalTime_ge_noRide_of_release_ge_Tra_add_Tf0 (I : Instance) {V : Ride}
    (hV : V.IsValid I) (hv : V.v ≤ I.v₀)
    (hr : I.minRechargeTime + I.initFlyTime ≤ V.r)
    (hreach : V.r + (V.o - I.initFlyDist) / I.v₀ ≤ V.t) :
    I.noRideArrivalTime ≤ V.endTime + (I.a - V.d) / I.v₀ := by
  rw [Ride.endTime_eq]
  have hdur : (V.d - V.o) / I.v₀ ≤ (V.d - V.o) / V.v :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hV.hod) hV.hv hv
  have hsum : I.minRechargeTime + I.initFlyTime + (I.a - I.initFlyDist) / I.v₀ =
      I.noRideArrivalTime := by
    rw [I.minRechargeTime_eq_sub, I.initFlyTime_eq_div]
    have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
    field_simp [hv₀]
    ring
  have hsplit : (V.o - I.initFlyDist) / I.v₀ + (V.d - V.o) / I.v₀ + (I.a - V.d) / I.v₀ =
      (I.a - I.initFlyDist) / I.v₀ := by
    have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
    field_simp [hv₀]
    ring
  linarith

/-- Sharp universal time-gap bound: any feasible sequence containing a ride `V` with
`Δt ≥ ξ(∅)` (hence `t ≥ ξ(∅)`) has arrival time at least `ξ(∅)`. -/
public theorem arrivalTime_ge_noRide_of_timeGap_ge_noRide {I : Instance} {U : List Ride}
    (hU : IsFeasible I U) {V : Ride} (hVmem : V ∈ U) (hgap : I.noRideArrivalTime ≤ V.timeGap) :
    I.noRideArrivalTime ≤ arrivalTime I U := by
  -- Show by induction that `V.t ≤ (lastRide I U).endTime` for any `V ∈ U`.
  have hlast_ge : ∀ (prev : Ride) (P : ℝ) (L : List Ride), IsFeasibleAux I prev P L →
      ∀ W ∈ L, W.t ≤ (L.getLastD prev).endTime := by
    intro prev P L
    induction L generalizing prev P with
    | nil => intro _ _ hW; cases hW
    | cons X rest ih =>
      intro hL W hW
      rcases (isFeasibleAux_cons_iff I prev P X rest).mp hL with ⟨hX, _, hrest⟩
      have hget : (X :: rest).getLastD prev = rest.getLastD X := by
        cases rest <;> simp [List.getLastD]
      rw [hget]
      rcases List.mem_cons.mp hW with rfl | hWrest
      · -- `W.t ≤ W.endTime ≤ (rest.getLastD W).endTime`
        have hWend : W.t ≤ W.endTime := by
          rw [Ride.endTime_eq]
          have : 0 ≤ (W.d - W.o) / W.v := by
            rw [← Ride.duration_eq]
            exact Ride.duration_nonneg hX
          linarith
        have hmono : ∀ (p : Ride) (Q : ℝ) (R : List Ride), IsFeasibleAux I p Q R →
            p.endTime ≤ (R.getLastD p).endTime := by
          intro p Q R
          induction R generalizing p Q with
          | nil => intro _; exact le_rfl
          | cons Y ys ihy =>
            intro hR
            rcases (isFeasibleAux_cons_iff I p Q Y ys).mp hR with ⟨hY, hstep, hys⟩
            have hgetY : (Y :: ys).getLastD p = ys.getLastD Y := by
              cases ys <;> simp [List.getLastD]
            rw [hgetY]
            have hpY : p.endTime ≤ Y.endTime := by
              have htc := (timeCompat_iff I p Y).mp hstep.time
              rw [Ride.endTime_eq, Ride.endTime_eq]
              have h1 : 0 ≤ |Y.o - p.d| / I.v₀ := div_nonneg (abs_nonneg _) (le_of_lt I.hv₀)
              have h2 : 0 ≤ (Y.d - Y.o) / Y.v := by
                rw [← Ride.duration_eq]
                exact Ride.duration_nonneg hY
              linarith
            exact le_trans hpY (ihy Y (ptf I Q p Y) hys)
        exact le_trans hWend (hmono W (ptf I P prev W) rest hrest)
      · exact ih X (ptf I P prev X) hrest W hWrest
  have hVt : V.t ≤ (lastRide I U).endTime := by
    rw [lastRide_eq_getLastD]
    exact hlast_ge I.originRide I.P₀ U ((isFeasible_iff_aux I U).mp hU) V hVmem
  have hVval : V.IsValid I := isFeasible_mem_isValid hU hVmem
  have hlast_le_a : (lastRide I U).d ≤ I.a := by
    cases U with
    | nil => cases hVmem
    | cons X xs =>
      have hmem : lastRide I (X :: xs) ∈ X :: xs := by
        rw [lastRide_eq_getLastD]
        have aux : ∀ (a : Ride) (l : List Ride) (d : Ride), (a :: l).getLastD d ∈ a :: l := by
          intro a l
          induction l generalizing a with
          | nil => intro _; simp [List.getLastD]
          | cons b bs ihb =>
            intro d
            have : (a :: b :: bs).getLastD d = (b :: bs).getLastD a := by simp [List.getLastD]
            rw [this]
            exact List.mem_cons_of_mem a (ihb b a)
        exact aux X xs I.originRide
      exact (isFeasible_mem_isValid hU hmem).hda
  have htail_nonneg : 0 ≤ (I.a - (lastRide I U).d) / I.v₀ :=
    div_nonneg (sub_nonneg.mpr hlast_le_a) (le_of_lt I.hv₀)
  have hmax : (lastRide I U).endTime + (I.a - (lastRide I U).d) / I.v₀ ≤ arrivalTime I U := by
    rw [arrivalTime_eq_max]
    exact le_max_right _ _
  have hgap' : I.noRideArrivalTime ≤ V.t - V.r := by
    rwa [← Ride.timeGap_eq]
  linarith [hVval.hr]

/-- Counterexample to the literal claim accompanying Proposition 3 (`main.tex:281-285`) that the
UAV never needs a ride with `Δt_i ≥ T_ra + T_f0`: with `a = 10, v₀ = 1, α = 1, β = 2, P₀ = 0`
(`T_ra + T_f0 = 10`), the ride `V = (0, 11, 5, 10, 4/5)` has `Δt = 11 > 10` and `v < v₀`, yet is
feasible and strictly beats `ξ(∅) = 20` (`arrivalTime = 69/4 = 17.25`). -/
public theorem timeGap_gt_Tra_add_Tf0_improves_counterexample :
    ∃ (I : Instance) (V : Ride),
      IsFeasible I [V] ∧ V.v < I.v₀ ∧
      I.minRechargeTime + I.initFlyTime < V.timeGap ∧
      arrivalTime I [V] < I.noRideArrivalTime := by
  let I : Instance := {
    a := 10
    v₀ := 1
    α := 1
    β := 2
    P₀ := 0
    ha := by norm_num
    hv₀ := by norm_num
    hα := by norm_num
    hαβ := by norm_num
    hP₀_nonneg := by norm_num
    hP₀_lt := by norm_num
  }
  let V : Ride := ⟨0, 11, 5, 10, 4 / 5⟩
  have hV : V.IsValid I := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  refine ⟨I, V, ?_, by norm_num [I, V], ?_, ?_⟩
  · rw [isFeasible_singleton_iff]
    exact ⟨hV, by norm_num [I, V], by norm_num [I, V]⟩
  · rw [minRechargeTime_eq, initFlyTime_eq, Ride.timeGap_eq]
    norm_num [I, V]
  · rw [arrivalTime_singleton I hV.ho, noRideArrivalTime_eq]
    norm_num [I, V]

/-! ### Lemma 1 (`\label{propforleastlength}`, `main.tex:287-289, 454-468`) and `Len(T)` -/

/-- Upper bound on `totalRideTime U` when all rides move with velocity `≥ v`. -/
public theorem totalRideTime_le_div_of_vel_ge {I : Instance} {U : List Ride} {v : ℝ}
    (hU : IsFeasible I U) (hv : 0 < v) (hvel : ∀ V ∈ U, v ≤ V.v) :
    totalRideTime U ≤ totalRideLength U / v := by
  have aux : ∀ L : List Ride, (∀ V ∈ L, V.IsValid I) → (∀ V ∈ L, v ≤ V.v) →
      totalRideTime L ≤ totalRideLength L / v := by
    intro L hLv hLvel
    induction L with
    | nil => simp
    | cons V rest ih =>
      rw [totalRideTime_cons, totalRideLength_cons, add_div]
      have hV := hLv V List.mem_cons_self
      have hVv := hLvel V List.mem_cons_self
      have h1 : V.duration ≤ V.length / v := by
        rw [Ride.duration_eq, Ride.length_eq]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hV.hod) hv hVv
      have h2 := ih (fun W hW ↦ hLv W (List.mem_cons_of_mem _ hW))
        (fun W hW ↦ hLvel W (List.mem_cons_of_mem _ hW))
      linarith
  exact aux U (fun V hV ↦ isFeasible_mem_isValid hU hV) hvel

/-- Lower bound on `totalRideTime U` when all rides move with velocity `≤ v`. -/
public theorem totalRideTime_ge_div_of_vel_le {I : Instance} {U : List Ride} {v : ℝ}
    (hU : IsFeasible I U) (hvel : ∀ V ∈ U, V.v ≤ v) :
    totalRideLength U / v ≤ totalRideTime U := by
  have aux : ∀ L : List Ride, (∀ V ∈ L, V.IsValid I) → (∀ V ∈ L, V.v ≤ v) →
      totalRideLength L / v ≤ totalRideTime L := by
    intro L hLv hLvel
    induction L with
    | nil => simp
    | cons V rest ih =>
      rw [totalRideTime_cons, totalRideLength_cons, add_div]
      have hV := hLv V List.mem_cons_self
      have hVv := hLvel V List.mem_cons_self
      have h1 : V.length / v ≤ V.duration := by
        rw [Ride.duration_eq, Ride.length_eq]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hV.hod) hV.hv hVv
      have h2 := ih (fun W hW ↦ hLv W (List.mem_cons_of_mem _ hW))
        (fun W hW ↦ hLvel W (List.mem_cons_of_mem _ hW))
      linarith
  exact aux U (fun V hV ↦ isFeasible_mem_isValid hU hV) hvel

/-- Non-negative terminal power inequality: `0 ≤ P₀ + α * ξ(U) - β * (flyingDist U / v₀)`. -/
public theorem terminal_power_nonneg (I : Instance) (U : List Ride) :
    0 ≤ I.P₀ + I.α * arrivalTime I U - I.β * (flyingDist I U / I.v₀) := by
  have h1 : flyingDist I U * (I.β / (I.α * I.v₀)) - I.P₀ / I.α ≤ arrivalTime I U := by
    rw [arrivalTime_eq_max]
    exact le_max_left _ _
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt I.hα)
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  have h3 : I.α * (flyingDist I U * (I.β / (I.α * I.v₀)) - I.P₀ / I.α) =
      I.β * (flyingDist I U / I.v₀) - I.P₀ := by
    field_simp [hα, hv₀]
  linarith

/-- Generalization of Lemma 1 to `Len(T)` (`Table 2`, `main.tex:274`):
if all taken rides have velocity `≥ v > 0` and total stop-and-recharge time is at most `T`,
then the saved ride length is at least `Len(T)`. -/
public theorem minSavedLengthAfter_le_of_wait_le {I : Instance} {U : List Ride} {v T : ℝ}
    (hU : IsFeasible I U) (hv : 0 < v) (hvel : ∀ V ∈ U, v ≤ V.v)
    (hwait : totalWaitTime I U ≤ T) :
    I.minSavedLengthAfter v T ≤ totalRideLength U := by
  rw [minSavedLengthAfter_eq, max_le_iff]
  refine ⟨?_, totalRideLength_nonneg hU⟩
  have hpow := terminal_power_nonneg I U
  have hdecomp := arrivalTime_eq_wait_add_ride_add_fly I U
  have hrt := totalRideTime_le_div_of_vel_ge hU hv hvel
  have hdist := a_le_flyingDist_add_totalRideLength I U
  have hD := I.minSavedLength_denom_pos hv
  rw [div_le_iff₀ hD]
  have hfly_bound : (I.a - totalRideLength U) / I.v₀ ≤ flyingDist I U / I.v₀ :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt I.hv₀)
  -- `0 ≤ P₀ + α * T + α * (L / v) - (β - α) * ((a - L) / v₀)`
  have hstep : 0 ≤ I.P₀ + I.α * T + I.α * (totalRideLength U / v) -
      (I.β - I.α) * ((I.a - totalRideLength U) / I.v₀) := by
    rw [hdecomp] at hpow
    have hαrt : I.α * totalRideTime U ≤ I.α * (totalRideLength U / v) :=
      mul_le_mul_of_nonneg_left hrt (le_of_lt I.hα)
    have hαw : I.α * totalWaitTime I U ≤ I.α * T :=
      mul_le_mul_of_nonneg_left hwait (le_of_lt I.hα)
    have hβαf : (I.β - I.α) * ((I.a - totalRideLength U) / I.v₀) ≤
        (I.β - I.α) * (flyingDist I U / I.v₀) :=
      mul_le_mul_of_nonneg_left hfly_bound (le_of_lt I.β_sub_α_pos)
    linarith
  have hv_v₀ : 0 < v * I.v₀ := mul_pos hv I.hv₀
  have hmul := mul_nonneg hstep (le_of_lt hv_v₀)
  have hv' : v ≠ 0 := ne_of_gt hv
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  have hident :
      (I.P₀ + I.α * T + I.α * (totalRideLength U / v) -
          (I.β - I.α) * ((I.a - totalRideLength U) / I.v₀)) * (v * I.v₀) =
        totalRideLength U * (I.v₀ * I.α - v * I.α + v * I.β) -
          (I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * T * I.α) * v := by
    field_simp [hv', hv₀]
    ring
  linarith

/-- Lemma 1 (`\label{propforleastlength}`, `main.tex:287-289`):
to reach `A` without stop-and-recharge halfway (`totalWaitTime I U = 0`) using rides of velocity
at least `v > 0`, the UAV must save a total distance of at least `L_min`. -/
public theorem minSavedLength_le_of_no_waiting {I : Instance} {U : List Ride} {v : ℝ}
    (hU : IsFeasible I U) (hv : 0 < v) (hvel : ∀ V ∈ U, v ≤ V.v)
    (hnowait : totalWaitTime I U = 0) :
    I.minSavedLength v ≤ totalRideLength U := by
  rw [← I.minSavedLengthAfter_zero hv]
  exact minSavedLengthAfter_le_of_wait_le hU hv hvel (le_of_eq hnowait)

/-- Fundamental arrival-time lower bound for any feasible ride sequence whose rides have velocity
at most `v < v₀` and whose waiting time is at least `T`:
`T + (a - Len(T)) / v₀ + Len(T) / v ≤ ξ(U)`. -/
public theorem arrivalTime_ge_of_wait_ge {I : Instance} {U : List Ride} {v T : ℝ}
    (hU : IsFeasible I U) (hv : 0 < v) (hv_lt : v < I.v₀) (hvel : ∀ V ∈ U, V.v ≤ v)
    (hwait : T ≤ totalWaitTime I U) :
    T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v ≤
      arrivalTime I U := by
  set L := totalRideLength U
  set LT := I.minSavedLengthAfter v T
  by_cases hL : LT ≤ L
  · have hdecomp := arrivalTime_eq_wait_add_ride_add_fly I U
    have hrt : L / v ≤ totalRideTime U := totalRideTime_ge_div_of_vel_le hU hvel
    have hdist := a_le_flyingDist_add_totalRideLength I U
    have hfly : (I.a - L) / I.v₀ ≤ flyingDist I U / I.v₀ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt I.hv₀)
    have hdiff_pos : 0 < 1 / v - 1 / I.v₀ := by
      have : 1 / I.v₀ < 1 / v := one_div_lt_one_div_of_lt hv hv_lt
      linarith
    have hmono : LT * (1 / v - 1 / I.v₀) ≤ L * (1 / v - 1 / I.v₀) :=
      mul_le_mul_of_nonneg_right hL (le_of_lt hdiff_pos)
    have h1 : T + (I.a - LT) / I.v₀ + LT / v = T + I.a / I.v₀ + LT * (1 / v - 1 / I.v₀) := by
      ring
    have h2 : T + (I.a - L) / I.v₀ + L / v = T + I.a / I.v₀ + L * (1 / v - 1 / I.v₀) := by
      ring
    linarith
  · push Not at hL
    have hLT_pos : 0 < LT := lt_of_le_of_lt (totalRideLength_nonneg hU) hL
    rw [← I.minSavedLengthAfter_arrival_eq hv hLT_pos]
    have hdist := a_le_flyingDist_add_totalRideLength I U
    have hfd : I.a - LT ≤ flyingDist I U := by linarith
    have hfirst : flyingDist I U * I.moveUnitTime - I.P₀ / I.α ≤ arrivalTime I U := by
      rw [arrivalTime_eq_max, moveUnitTime_eq]
      exact le_max_left _ _
    have hmul : (I.a - LT) * I.moveUnitTime ≤ flyingDist I U * I.moveUnitTime :=
      mul_le_mul_of_nonneg_right hfd (le_of_lt I.moveUnitTime_pos)
    linarith

/-- Specialization of `arrivalTime_ge_of_wait_ge` at `T = 0`:
for any feasible sequence with all ride velocities `≤ v < v₀`,
`(a - L_min) * T_mu - P₀ / α = L_min / v + (a - L_min) / v₀ ≤ ξ(U)`. -/
public theorem arrivalTime_ge_minSavedLength_bound {I : Instance} {U : List Ride} {v : ℝ}
    (hU : IsFeasible I U) (hv : 0 < v) (hv_lt : v < I.v₀) (hvel : ∀ V ∈ U, V.v ≤ v) :
    (I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α ≤ arrivalTime I U := by
  have h := arrivalTime_ge_of_wait_ge hU hv hv_lt hvel (totalWaitTime_nonneg hU)
  rw [I.minSavedLengthAfter_zero hv, zero_add, add_comm, ← I.minSavedLength_arrival_eq hv] at h
  exact h

/-- Denominator positivity for `T + (a - Len(T)) / v₀ + Len(T) / v` when `0 ≤ T` and `0 < v`. -/
public theorem adaptiveDenom_pos (I : Instance) {v T : ℝ} (hv : 0 < v) (hT : 0 ≤ T) :
    0 < T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v := by
  have hle := I.minSavedLengthAfter_le_a hv hT
  have hnn := I.minSavedLengthAfter_nonneg v T
  by_cases h0 : I.minSavedLengthAfter v T = 0
  · rw [h0, sub_zero, zero_div, add_zero]
    have hfly : 0 < I.a / I.v₀ := div_pos I.ha I.hv₀
    linarith
  · have hpos : 0 < I.minSavedLengthAfter v T := lt_of_le_of_ne hnn (Ne.symm h0)
    have h1 : 0 ≤ (I.a - I.minSavedLengthAfter v T) / I.v₀ :=
      div_nonneg (sub_nonneg.mpr hle) (le_of_lt I.hv₀)
    have h2 : 0 < I.minSavedLengthAfter v T / v := div_pos hpos hv
    linarith

/-! ### Online Algorithm Model and Theorem 3 (`\label{genearllowerbound}`, `main.tex:292-298`) -/

/-- A valid online input stream of rides: nonempty, every ride valid, and released in
non-decreasing order of release time (`main.tex:127`). -/
public structure ValidOnlineStream (I : Instance) (S : List Ride) : Prop where
  /-- At least one ride is released (`n ∈ ℕ⁺`). -/
  nonempty : S ≠ []
  /-- Every ride satisfies the problem validity bounds. -/
  valid : ∀ V ∈ S, V.IsValid I
  /-- Rides are ordered by non-decreasing release time. -/
  release_mono : S.Pairwise (fun V₁ V₂ ↦ V₁.r ≤ V₂.r)

/-- A valid online stream with velocity `v` and flexible time gaps `Δt_i ∈ [0, T_ra + T_f0]`. -/
public structure FlexibleGapStream (I : Instance) (v : ℝ) (S : List Ride) : Prop where
  /-- Underlying valid online stream. -/
  stream : ValidOnlineStream I S
  /-- Every ride travels at speed `v`. -/
  vel_eq : ∀ V ∈ S, V.v = v
  /-- Every ride has time gap in `[0, T_ra + T_f0]` (Proposition 3 range). -/
  gap_le : ∀ V ∈ S, V.timeGap ≤ I.minRechargeTime + I.initFlyTime

/-- A deterministic online ride-hitching algorithm: maps each valid online stream to a feasible
selection and makes irrevocable accept/reject decisions upon each ride's release
(`main.tex:127`). -/
public structure DeterministicOnlineAlg (I : Instance) where
  /-- Selected ride sequence produced on an input stream. -/
  run : List Ride → List Ride
  /-- Output is always a feasible selection from the input stream. -/
  feasible : ∀ S, ValidOnlineStream I S → IsFeasibleFor I S (run S)
  /-- Irrevocability / causality: acceptance of any ride in a nonempty prefix `S₁` depends only
  on `S₁` and cannot be changed by future rides `S₂`. -/
  irrevocable : ∀ S₁ S₂, ValidOnlineStream I (S₁ ++ S₂) → S₁ ≠ [] →
    ∀ V ∈ S₁, V ∈ run (S₁ ++ S₂) ↔ V ∈ run S₁

/-- Competitive ratio predicate (`main.tex:191`): `ALG` is `ρ`-competitive over a class `P` of
input streams iff `ξ_ALG(S) ≤ ρ * ξ_OPT(S)` for every `S` satisfying `P`. -/
public def IsCompetitive (I : Instance) (P : List Ride → Prop)
    (alg : DeterministicOnlineAlg I) (ρ : ℝ) : Prop :=
  ∀ S, P S → arrivalTime I (alg.run S) ≤ ρ * optArrivalTime I S

/-- Lower bound expression of Theorem 3 (`\label{generallbforlimit}`, `main.tex:294-297`):
`(ξ(∅) - T_mu) / (⌈L_min⌉ / v + (a + 1 - ⌈L_min⌉) / v₀)`. -/
public noncomputable def generalLowerBound (I : Instance) (v : ℝ) : ℝ :=
  (I.noRideArrivalTime - I.moveUnitTime) /
    (((⌈I.minSavedLength v⌉ : ℤ) : ℝ) / v +
      (I.a + 1 - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) / I.v₀)

/-- The denominator of `generalLowerBound I v` is strictly positive for all `v > 0`. -/
public theorem generalLowerBound_denom_pos (I : Instance) {v : ℝ} (hv : 0 < v) :
    0 < ((⌈I.minSavedLength v⌉ : ℤ) : ℝ) / v +
      (I.a + 1 - ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)) / I.v₀ := by
  set τ : ℝ := ((⌈I.minSavedLength v⌉ : ℤ) : ℝ)
  have hLpos : 0 < I.minSavedLength v := I.minSavedLength_pos hv
  have hLlt : I.minSavedLength v < I.a := I.minSavedLength_lt_a hv
  have hτ_ge : I.minSavedLength v ≤ τ := Int.le_ceil _
  have hτ_lt : τ < I.minSavedLength v + 1 := Int.ceil_lt_add_one _
  have h1 : 0 < τ / v := div_pos (lt_of_lt_of_le hLpos hτ_ge) hv
  have h2 : 0 < (I.a + 1 - τ) / I.v₀ := div_pos (by linarith) I.hv₀
  linarith

/-- Helper: a subpermutation `U` of `[V₁, V₂]` (`V₁ ≠ V₂`) with `V₁ ∈ U` and `V₂ ∉ U` must equal
`[V₁]`. -/
private theorem eq_singleton_of_subperm_pair_left {V₁ V₂ : Ride} {U : List Ride}
    (hne : V₁ ≠ V₂) (hsp : U.Subperm [V₁, V₂]) (h1 : V₁ ∈ U) (h2 : V₂ ∉ U) : U = [V₁] := by
  have hlen : U.length ≤ 2 := hsp.length_le
  match U with
  | [] => cases h1
  | [W] =>
    simp only [List.mem_singleton] at h1
    rw [h1]
  | [W₁, W₂] =>
    have hm1 : W₁ ∈ [V₁, V₂] := hsp.subset List.mem_cons_self
    have hm2 : W₂ ∈ [V₁, V₂] := hsp.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
    rcases hm1 with rfl | rfl
    · rcases hm2 with rfl | rfl
      · have hsp' : [W₂].Subperm [V₂] := (List.subperm_cons W₂).mp hsp
        have hmem : W₂ ∈ [V₂] := hsp'.subset List.mem_cons_self
        simp only [List.mem_singleton] at hmem
        exact absurd hmem hne
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) h2
    · exact absurd List.mem_cons_self h2
  | _ :: _ :: _ :: _ => simp at hlen

/-- Helper: a subpermutation `U` of `[V₁, V₂]` containing both `V₁` and `V₂` (`V₁ ≠ V₂`) is
either `[V₁, V₂]` or `[V₂, V₁]`. -/
private theorem eq_pair_or_swap_of_subperm {V₁ V₂ : Ride} {U : List Ride}
    (hne : V₁ ≠ V₂) (hsp : U.Subperm [V₁, V₂]) (h1 : V₁ ∈ U) (h2 : V₂ ∈ U) :
    U = [V₁, V₂] ∨ U = [V₂, V₁] := by
  have hlen : U.length ≤ 2 := hsp.length_le
  match U with
  | [] => cases h1
  | [W] =>
    simp only [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  | [W₁, W₂] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl
    · rcases h2 with heq | rfl
      · exact absurd heq.symm hne
      · exact Or.inl rfl
    · rcases h2 with rfl | heq
      · exact Or.inr rfl
      · exact absurd heq.symm hne
  | _ :: _ :: _ :: _ => simp at hlen

/-- Helper: a subpermutation `U` of `[V₁, V₂]` with `V₁ ∉ U` is either `[]` or `[V₂]`. -/
private theorem eq_nil_or_singleton_of_subperm_not_mem_left {V₁ V₂ : Ride} {U : List Ride}
    (hsp : U.Subperm [V₁, V₂]) (h1 : V₁ ∉ U) : U = [] ∨ U = [V₂] := by
  have hsp2 : U.Subperm [V₂] := by
    rcases hsp with ⟨l, hperm, hsub⟩
    have hV1l : V₁ ∉ l := fun h ↦ h1 (hperm.mem_iff.mp h)
    have hsub2 : l.Sublist [V₂] := by
      cases hsub with
      | cons _ h => exact h
      | cons_cons _ _ => exact absurd List.mem_cons_self hV1l
    exact ⟨l, hperm, hsub2⟩
  have hlen : U.length ≤ 1 := hsp2.length_le
  match U with
  | [] => exact Or.inl rfl
  | [W] =>
    have hW : W ∈ [V₂] := hsp2.subset List.mem_cons_self
    simp only [List.mem_singleton] at hW
    exact Or.inr (congrArg List.singleton hW)
  | _ :: _ :: _ => simp at hlen

/-- Theorem 3 (`\label{genearllowerbound}`, `main.tex:292-298`):
for every valid problem instance `I`, ride velocity `0 < v < v₀`, and deterministic online
algorithm `alg`, there exists a valid flexible-gap stream `S` (`Δt_i ∈ [0, T_ra + T_f0]`,
all rides at velocity `v`) on which `alg`'s competitive ratio is at least
`generalLowerBound I v`. -/
public theorem general_lower_bound (I : Instance) {v : ℝ} (hv : 0 < v) (hv_lt : v < I.v₀)
    (alg : DeterministicOnlineAlg I) :
    ∃ S, FlexibleGapStream I v S ∧
      generalLowerBound I v ≤ arrivalTime I (alg.run S) / optArrivalTime I S := by
  set L := I.minSavedLength v
  set τ : ℝ := ((⌈L⌉ : ℤ) : ℝ)
  set denom := τ / v + (I.a + 1 - τ) / I.v₀
  have hdenom_pos : 0 < denom := generalLowerBound_denom_pos I hv
  have hLpos : 0 < L := I.minSavedLength_pos hv
  have hLlt : L < I.a := I.minSavedLength_lt_a hv
  have hτ_ge : L ≤ τ := Int.le_ceil L
  -- Monotonicity of `x / v + (a - x) / v₀` in `x` since `v < v₀`.
  have hL_le_τ_time : L / v + (I.a - L) / I.v₀ ≤ τ / v + (I.a - τ) / I.v₀ := by
    have hdiff : 0 < 1 / v - 1 / I.v₀ := by
      have : 1 / I.v₀ < 1 / v := one_div_lt_one_div_of_lt hv hv_lt
      linarith
    have h1 : L * (1 / v - 1 / I.v₀) ≤ τ * (1 / v - 1 / I.v₀) :=
      mul_le_mul_of_nonneg_right hτ_ge (le_of_lt hdiff)
    have e1 : L / v + (I.a - L) / I.v₀ = I.a / I.v₀ + L * (1 / v - 1 / I.v₀) := by ring
    have e2 : τ / v + (I.a - τ) / I.v₀ = I.a / I.v₀ + τ * (1 / v - 1 / I.v₀) := by ring
    linarith
  -- Case split on `L ≤ 1` vs `1 < L`.
  by_cases hL1 : L ≤ 1
  · -- When `L ≤ 1`, `⌈L⌉ = 1`, and `generalLowerBound I v < 1 ≤ ξ_ALG / ξ_OPT` on `[V₀']`.
    let V : Ride := ⟨0, 0, 0, I.a, v⟩
    have hV : V.IsValid I := ⟨le_rfl, le_rfl, le_rfl, le_of_lt I.ha, le_rfl, hv⟩
    have hstream : FlexibleGapStream I v [V] := {
      stream := ⟨List.cons_ne_nil _ _, fun W hW ↦ by
        simp only [List.mem_singleton] at hW; subst hW; exact hV, List.pairwise_singleton _ _⟩
      vel_eq := fun W hW ↦ by simp only [List.mem_singleton] at hW; subst hW; rfl
      gap_le := fun W hW ↦ by
        simp only [List.mem_singleton] at hW; subst hW
        rw [Ride.timeGap_eq]
        simp only [V, sub_self]
        linarith [I.minRechargeTime_pos, I.initFlyTime_nonneg]
    }
    refine ⟨[V], hstream, ?_⟩
    have hopt_le : optArrivalTime I [V] ≤ arrivalTime I (alg.run [V]) :=
      optArrivalTime_le (alg.feasible [V] hstream.stream)
    have hopt_pos : 0 < optArrivalTime I [V] := optArrivalTime_pos I [V]
    have hratio_ge_one : 1 ≤ arrivalTime I (alg.run [V]) / optArrivalTime I [V] :=
      (one_le_div hopt_pos).mpr hopt_le
    -- Show `generalLowerBound I v ≤ 1`.
    have hlb_le_one : generalLowerBound I v ≤ 1 := by
      simp only [generalLowerBound]
      rw [div_le_one hdenom_pos]
      have hceil_eq : (⌈L⌉ : ℤ) = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; exact hLpos, by simpa⟩
      have hτ1 : τ = 1 := by simp [τ, hceil_eq]
      -- From `L ≤ 1`, `ξ(∅) - T_mu = (a - 1) * T_mu - P₀ / α ≤ (a - L) * T_mu - P₀ / α
      -- = L / v + (a - L) / v₀ ≤ 1 / v + (a - 1) / v₀ < 1 / v + a / v₀ = denom`.
      have hnum : I.noRideArrivalTime - I.moveUnitTime =
          (I.a - 1) * I.moveUnitTime - I.P₀ / I.α := by
        rw [I.noRideArrivalTime_eq_mul]
        ring
      have h1 : (I.a - 1) * I.moveUnitTime - I.P₀ / I.α ≤
          (I.a - L) * I.moveUnitTime - I.P₀ / I.α := by
        have := mul_le_mul_of_nonneg_right (show I.a - 1 ≤ I.a - L by linarith)
          (le_of_lt I.moveUnitTime_pos)
        linarith
      have h2 := I.minSavedLength_arrival_eq hv
      have h3 : (I.a - 1) / I.v₀ ≤ I.a / I.v₀ :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt I.hv₀)
      change I.noRideArrivalTime - I.moveUnitTime ≤ denom
      have hdenom_eq : denom = 1 / v + I.a / I.v₀ := by
        simp only [denom, hτ1, add_sub_cancel_right]
      rw [hnum, hdenom_eq]
      have hL_le_1_time : L / v + (I.a - L) / I.v₀ ≤ 1 / v + (I.a - 1) / I.v₀ := by
        simpa [hτ1] using hL_le_τ_time
      linarith
    exact le_trans hlb_le_one hratio_ge_one
  · -- Main regime: `1 < L`. Hook ride `V₁ = (0, T_f0, l_f, l_f + 1, v)`.
    push Not at hL1
    have hlf_add_1 : I.initFlyDist + 1 ≤ I.a := by
      linarith [I.initFlyDist_add_minSavedLength_lt_a hv]
    let V₁ : Ride := ⟨0, I.initFlyTime, I.initFlyDist, I.initFlyDist + 1, v⟩
    have hV₁ : V₁.IsValid I := {
      hr := le_rfl
      hrt := I.initFlyTime_nonneg
      ho := I.initFlyDist_nonneg
      hod := by norm_num [V₁]
      hda := hlf_add_1
      hv := hv
    }
    have hV₁_feas : IsFeasible I [V₁] := by
      rw [isFeasible_singleton_iff]
      refine ⟨hV₁, ?_, ?_⟩
      · simp only [V₁]
        rw [← I.initFlyTime_eq_div]
      · simp only [V₁]
        rw [initFlyTime_eq I, initFlyDist_eq_div I]
        have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
        have hβα : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
        have hzero : I.P₀ + I.P₀ / (I.β - I.α) * I.α -
            I.P₀ * I.v₀ / (I.β - I.α) * I.β / I.v₀ = 0 := by
          field_simp [hv₀, hβα]
          ring
        linarith
    have hV₁_gap : V₁.timeGap ≤ I.minRechargeTime + I.initFlyTime := by
      rw [Ride.timeGap_eq]
      simp only [V₁, sub_zero]
      linarith [I.minRechargeTime_pos]
    have hnum_pos : 0 < I.noRideArrivalTime - I.moveUnitTime := by
      have hnum : I.noRideArrivalTime - I.moveUnitTime =
          (I.a - 1) * I.moveUnitTime - I.P₀ / I.α := by
        rw [I.noRideArrivalTime_eq_mul]; ring
      have h1 : (I.a - L) * I.moveUnitTime - I.P₀ / I.α <
          (I.a - 1) * I.moveUnitTime - I.P₀ / I.α := by
        have := mul_lt_mul_of_pos_right (show I.a - L < I.a - 1 by linarith) I.moveUnitTime_pos
        linarith
      have h2 := I.minSavedLength_arrival_eq hv
      have h3 : 0 < L / v + (I.a - L) / I.v₀ :=
        add_pos (div_pos hLpos hv) (div_pos (sub_pos.mpr hLlt) I.hv₀)
      linarith
    by_cases hacc : V₁ ∈ alg.run [V₁]
    · -- Case 1: ALG accepts `V₁`. Release `V₂ = (ε, ε, 0, L, v)` with `ε = 1 / (2 * v₀)`.
      set ε := 1 / (2 * I.v₀)
      have hε_pos : 0 < ε := by positivity [I.hv₀]
      have hε_lt_v₀ : ε < 1 / I.v₀ := by
        simp only [ε]
        have : 0 < 1 / I.v₀ := by positivity [I.hv₀]
        have : 1 / (2 * I.v₀) = (1 / I.v₀) / 2 := by ring
        linarith
      have hε_lt_v : ε < 1 / v := lt_trans hε_lt_v₀ (one_div_lt_one_div_of_lt hv hv_lt)
      let V₂ : Ride := ⟨ε, ε, 0, L, v⟩
      have hV₂ : V₂.IsValid I := ⟨le_of_lt hε_pos, le_rfl, le_rfl, le_of_lt hLpos,
        le_of_lt hLlt, hv⟩
      have hne : V₁ ≠ V₂ := by
        intro heq
        have hr : V₁.r = V₂.r := congrArg Ride.r heq
        simp only [V₁, V₂] at hr
        linarith
      have hstream : FlexibleGapStream I v [V₁, V₂] := {
        stream := {
          nonempty := List.cons_ne_nil _ _
          valid := fun W hW ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
            rcases hW with rfl | rfl <;> assumption
          release_mono := by
            refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
            intro W hW
            simp only [List.mem_singleton] at hW
            subst hW
            simp only [V₁, V₂]
            exact le_of_lt hε_pos
        }
        vel_eq := fun W hW ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with rfl | rfl <;> rfl
        gap_le := fun W hW ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with rfl | rfl
          · exact hV₁_gap
          · rw [Ride.timeGap_eq]
            simp only [V₂, sub_self]
            linarith [I.minRechargeTime_pos, I.initFlyTime_nonneg]
      }
      refine ⟨[V₁, V₂], hstream, ?_⟩
      -- Neither `[V₁, V₂]` nor `[V₂, V₁]` is feasible.
      have hnot12 : ¬ IsFeasible I [V₁, V₂] := by
        intro h12
        have h12' : IsFeasible I ([V₁] ++ [V₂]) := by simpa using h12
        have htc := ((isFeasible_append_singleton_iff I [V₁] V₂).mp h12').2.2.time
        rw [timeCompat_iff, lastRide_singleton] at htc
        simp only [V₁, V₂] at htc
        have h1 : 0 ≤ I.initFlyTime := I.initFlyTime_nonneg
        have h2 : 0 ≤ |0 - (I.initFlyDist + 1)| / I.v₀ := div_nonneg (abs_nonneg _) (le_of_lt I.hv₀)
        have h3 : (I.initFlyDist + 1 - I.initFlyDist) / v = 1 / v := by ring
        linarith
      have hnot21 : ¬ IsFeasible I [V₂, V₁] := by
        intro h21
        have h21' : IsFeasible I ([V₂] ++ [V₁]) := by simpa using h21
        have htc := ((isFeasible_append_singleton_iff I [V₂] V₁).mp h21').2.2.time
        rw [timeCompat_iff, lastRide_singleton] at htc
        simp only [V₁, V₂] at htc
        have habs : I.initFlyDist - L ≤ |I.initFlyDist - L| := le_abs_self _
        have hdiv : (I.initFlyDist - L) / I.v₀ ≤ |I.initFlyDist - L| / I.v₀ :=
          div_le_div_of_nonneg_right habs (le_of_lt I.hv₀)
        have hdiff : 0 < L / v - L / I.v₀ := by
          have : L / I.v₀ < L / v := div_lt_div_of_pos_left hLpos hv hv_lt
          linarith
        have ht0 : I.initFlyTime = I.initFlyDist / I.v₀ := I.initFlyTime_eq_div
        have hsub : (I.initFlyDist - L) / I.v₀ = I.initFlyDist / I.v₀ - L / I.v₀ := sub_div _ _ _
        simp only [sub_zero] at htc
        linarith
      -- By irrevocability, `V₁ ∈ alg.run [V₁, V₂]`; infeasibility of pairs forces `alg.run = [V₁]`.
      have hV₁_in : V₁ ∈ alg.run [V₁, V₂] := by
        have hirr := alg.irrevocable [V₁] [V₂] hstream.stream (List.cons_ne_nil _ _) V₁
          List.mem_cons_self
        exact hirr.mpr hacc
      have hfeas_alg := alg.feasible [V₁, V₂] hstream.stream
      have hV₂_not_in : V₂ ∉ alg.run [V₁, V₂] := by
        intro hV₂_in
        rcases eq_pair_or_swap_of_subperm hne hfeas_alg.subperm hV₁_in hV₂_in with heq | heq
        · exact hnot12 (heq ▸ hfeas_alg.feasible)
        · exact hnot21 (heq ▸ hfeas_alg.feasible)
      have halg_eq : alg.run [V₁, V₂] = [V₁] :=
        eq_singleton_of_subperm_pair_left hne hfeas_alg.subperm hV₁_in hV₂_not_in
      -- Lower bound on `arrivalTime I [V₁]`.
      have halg_ge : I.noRideArrivalTime - I.moveUnitTime ≤ arrivalTime I (alg.run [V₁, V₂]) := by
        rw [halg_eq, arrivalTime_singleton I hV₁.ho]
        have h1 : (V₁.o + (I.a - V₁.d)) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α =
            I.noRideArrivalTime - I.moveUnitTime := by
          rw [I.noRideArrivalTime_eq_mul, moveUnitTime_eq]
          simp only [V₁]
          ring
        rw [h1]
        exact le_max_left _ _
      -- Upper bound on `optArrivalTime I [V₁, V₂]` via `[V₂]`.
      have hV₂_feas : IsFeasible I [V₂] := by
        rw [isFeasible_singleton_iff]
        refine ⟨hV₂, ?_, ?_⟩
        · simp only [V₂, zero_div]
          exact le_of_lt hε_pos
        · simp only [V₂, zero_mul, zero_div, sub_zero]
          linarith [I.hP₀_nonneg, mul_pos hε_pos I.hα]
      have hopt_le : optArrivalTime I [V₁, V₂] ≤ arrivalTime I [V₂] :=
        optArrivalTime_le ⟨hV₂_feas, (List.Sublist.cons V₁ (List.Sublist.refl [V₂])).subperm⟩
      have hV₂_arr : arrivalTime I [V₂] = ε + L / v + (I.a - L) / I.v₀ := by
        rw [arrivalTime_singleton I hV₂.ho]
        simp only [V₂, zero_add, sub_zero]
        have h1 : (I.a - L) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α = L / v + (I.a - L) / I.v₀ := by
          rw [← moveUnitTime_eq]
          exact I.minSavedLength_arrival_eq hv
        rw [h1]
        exact max_eq_right (by linarith)
      have hopt_lt_denom : optArrivalTime I [V₁, V₂] ≤ denom := by
        have hstep : ε + L / v + (I.a - L) / I.v₀ ≤ denom := by
          have : denom = 1 / I.v₀ + (τ / v + (I.a - τ) / I.v₀) := by
            simp only [denom]
            ring
          linarith
        linarith
      have hopt_pos : 0 < optArrivalTime I [V₁, V₂] := optArrivalTime_pos I [V₁, V₂]
      simp only [generalLowerBound]
      calc (I.noRideArrivalTime - I.moveUnitTime) / denom
          ≤ (I.noRideArrivalTime - I.moveUnitTime) / optArrivalTime I [V₁, V₂] :=
            div_le_div_of_nonneg_left (le_of_lt hnum_pos) hopt_pos hopt_lt_denom
        _ ≤ arrivalTime I (alg.run [V₁, V₂]) / optArrivalTime I [V₁, V₂] :=
            div_le_div_of_nonneg_right halg_ge (le_of_lt hopt_pos)
    · -- Case 2: ALG rejects `V₁`. Release `V₂'` that OPT reaches with power 0, unreachable to ALG.
      set gapT := I.α / (v * (I.β - I.α))
      set t₂ := I.initFlyTime + 1 / v + gapT
      set o₂ := I.initFlyDist + 1 + gapT * I.v₀
      set d₂ := o₂ + (L - 1)
      have hgapT_pos : 0 < gapT := div_pos I.hα (mul_pos hv I.β_sub_α_pos)
      have ht₂_pos : 0 < t₂ := by
        have : 0 ≤ I.initFlyTime := I.initFlyTime_nonneg
        have : 0 < 1 / v := by positivity [hv]
        linarith
      have hd₂_lt_a : d₂ < I.a := by
        have ha_eq := I.a_eq_initFlyDist_add_minSavedLength hv
        have h1 : d₂ = I.initFlyDist + L + I.α * I.v₀ / (v * (I.β - I.α)) := by
          simp only [d₂, o₂, gapT]
          ring
        have h2 : I.α * I.v₀ / (v * (I.β - I.α)) <
            L * (I.α * I.v₀ / (v * (I.β - I.α))) := by
          have hc : 0 < I.α * I.v₀ / (v * (I.β - I.α)) :=
            div_pos (mul_pos I.hα I.hv₀) (mul_pos hv I.β_sub_α_pos)
          nlinarith
        linarith
      let V₂' : Ride := ⟨t₂, t₂, o₂, d₂, v⟩
      have hV₂' : V₂'.IsValid I := {
        hr := le_of_lt ht₂_pos
        hrt := le_rfl
        ho := by
          simp only [V₂', o₂]
          linarith [I.initFlyDist_nonneg, mul_pos hgapT_pos I.hv₀]
        hod := by
          simp only [V₂', d₂]
          linarith
        hda := le_of_lt hd₂_lt_a
        hv := hv
      }
      have hstream : FlexibleGapStream I v [V₁, V₂'] := {
        stream := {
          nonempty := List.cons_ne_nil _ _
          valid := fun W hW ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
            rcases hW with rfl | rfl <;> assumption
          release_mono := by
            refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
            intro W hW
            simp only [List.mem_singleton] at hW
            subst hW
            simp only [V₁, V₂']
            exact le_of_lt ht₂_pos
        }
        vel_eq := fun W hW ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with rfl | rfl <;> rfl
        gap_le := fun W hW ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with rfl | rfl
          · exact hV₁_gap
          · rw [Ride.timeGap_eq]
            simp only [V₂', sub_self]
            linarith [I.minRechargeTime_pos, I.initFlyTime_nonneg]
      }
      refine ⟨[V₁, V₂'], hstream, ?_⟩
      -- `[V₂']` alone is infeasible (power at `V₂'` is `-β / v₀ < 0`).
      have hnot2' : ¬ IsFeasible I [V₂'] := by
        intro h2'
        rw [isFeasible_singleton_iff] at h2'
        have hp := h2'.2.2
        simp only [V₂', t₂, o₂, gapT] at hp
        rw [initFlyTime_eq I, initFlyDist_eq_div I] at hp
        have hv' : v ≠ 0 := ne_of_gt hv
        have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
        have hβα : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
        have hcalc : I.P₀ + (I.P₀ / (I.β - I.α) + 1 / v + I.α / (v * (I.β - I.α))) * I.α -
            (I.P₀ * I.v₀ / (I.β - I.α) + 1 + I.α / (v * (I.β - I.α)) * I.v₀) * I.β / I.v₀ =
            - (I.β / I.v₀) := by
          field_simp [hv', hv₀, hβα]
          ring
        rw [hcalc] at hp
        have hβv₀ : 0 < I.β / I.v₀ := div_pos I.hβ I.hv₀
        linarith
      -- By irrevocability, `V₁ ∉ alg.run [V₁, V₂']`, so `alg.run [V₁, V₂'] = []`.
      have hV₁_not_in : V₁ ∉ alg.run [V₁, V₂'] := by
        have hirr := alg.irrevocable [V₁] [V₂'] hstream.stream (List.cons_ne_nil _ _) V₁
          List.mem_cons_self
        exact fun h ↦ hacc (hirr.mp h)
      have hfeas_alg := alg.feasible [V₁, V₂'] hstream.stream
      have halg_nil : alg.run [V₁, V₂'] = [] := by
        rcases eq_nil_or_singleton_of_subperm_not_mem_left hfeas_alg.subperm hV₁_not_in with
          heq | heq
        · exact heq
        · exact absurd (heq ▸ hfeas_alg.feasible) hnot2'
      have halg_arr : arrivalTime I (alg.run [V₁, V₂']) = I.noRideArrivalTime := by
        rw [halg_nil, arrivalTime_nil]
      -- Meanwhile OPT can take `[V₁, V₂']` with arrival time `L / v + (a - L) / v₀`.
      have h12'_feas : IsFeasible I [V₁, V₂'] := by
        have h : IsFeasible I ([V₁] ++ [V₂']) := by
          rw [isFeasible_append_singleton_iff]
          refine ⟨hV₁_feas, hV₂', ?_, ?_⟩
          · rw [timeCompat_iff, lastRide_singleton]
            simp only [V₁, V₂', t₂, o₂]
            have hsub : I.initFlyDist + 1 + gapT * I.v₀ - (I.initFlyDist + 1) = gapT * I.v₀ := by
              ring
            rw [hsub, abs_of_pos (mul_pos hgapT_pos I.hv₀),
              mul_div_cancel_right₀ _ (ne_of_gt I.hv₀)]
            have h1 : I.initFlyDist + 1 - I.initFlyDist = 1 := by ring
            rw [h1]
          · rw [powerCompat_iff, lastRide_singleton, powerAt_singleton I hV₁.ho, ptf_eq]
            simp only [V₁, V₂', t₂, o₂, gapT]
            rw [initFlyTime_eq I, initFlyDist_eq_div I]
            have hv' : v ≠ 0 := ne_of_gt hv
            have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
            have hβα : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
            have habs : |I.P₀ * I.v₀ / (I.β - I.α) + 1 +
                I.α / (v * (I.β - I.α)) * I.v₀ - (I.P₀ * I.v₀ / (I.β - I.α) + 1)| =
                I.α / (v * (I.β - I.α)) * I.v₀ := by
              have hsimp : I.P₀ * I.v₀ / (I.β - I.α) + 1 +
                  I.α / (v * (I.β - I.α)) * I.v₀ - (I.P₀ * I.v₀ / (I.β - I.α) + 1) =
                  I.α / (v * (I.β - I.α)) * I.v₀ := by ring
              rw [hsimp, abs_of_pos (mul_pos hgapT_pos I.hv₀)]
            rw [habs]
            have hzero :
                I.P₀ + I.P₀ / (I.β - I.α) * I.α - I.P₀ * I.v₀ / (I.β - I.α) * I.β / I.v₀ +
                  (I.P₀ / (I.β - I.α) + 1 / v + I.α / (v * (I.β - I.α)) -
                    I.P₀ / (I.β - I.α)) * I.α -
                  I.α / (v * (I.β - I.α)) * I.v₀ * I.β / I.v₀ = 0 := by
              field_simp [hv', hv₀, hβα]
              ring
            linarith
        simpa using h
      have hopt_le : optArrivalTime I [V₁, V₂'] ≤ arrivalTime I [V₁, V₂'] :=
        optArrivalTime_le ⟨h12'_feas, List.Subperm.refl _⟩
      have h12'_arr : arrivalTime I [V₁, V₂'] = L / v + (I.a - L) / I.v₀ := by
        rw [arrivalTime_pair I hV₁.ho]
        simp only [V₁, V₂', t₂, o₂, d₂]
        have habs : |I.initFlyDist + 1 + gapT * I.v₀ - (I.initFlyDist + 1)| = gapT * I.v₀ := by
          have : I.initFlyDist + 1 + gapT * I.v₀ - (I.initFlyDist + 1) = gapT * I.v₀ := by ring
          rw [this, abs_of_pos (mul_pos hgapT_pos I.hv₀)]
        rw [habs]
        have hfd : I.initFlyDist + gapT * I.v₀ +
            (I.a - (I.initFlyDist + 1 + gapT * I.v₀ + (L - 1))) = I.a - L := by ring
        rw [hfd]
        have hfirst : (I.a - L) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α =
            L / v + (I.a - L) / I.v₀ := by
          rw [← moveUnitTime_eq]
          exact I.minSavedLength_arrival_eq hv
        have hsecond : I.initFlyTime + 1 / v + gapT +
            (I.initFlyDist + 1 + gapT * I.v₀ + (L - 1) - (I.initFlyDist + 1 + gapT * I.v₀)) / v +
            (I.a - (I.initFlyDist + 1 + gapT * I.v₀ + (L - 1))) / I.v₀ =
            L / v + (I.a - L) / I.v₀ := by
          rw [I.initFlyTime_eq_div]
          have hv' : v ≠ 0 := ne_of_gt hv
          have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
          field_simp [hv', hv₀]
          ring
        rw [hfirst, hsecond, max_self]
      have hopt_le_denom : optArrivalTime I [V₁, V₂'] ≤ denom := by
        have hstep : L / v + (I.a - L) / I.v₀ ≤ denom := by
          have h1 : denom = 1 / I.v₀ + (τ / v + (I.a - τ) / I.v₀) := by
            simp only [denom]; ring
          have h2 : 0 < 1 / I.v₀ := by positivity [I.hv₀]
          linarith
        linarith
      have hopt_pos : 0 < optArrivalTime I [V₁, V₂'] := optArrivalTime_pos I [V₁, V₂']
      have halg_ge : I.noRideArrivalTime - I.moveUnitTime ≤ arrivalTime I (alg.run [V₁, V₂']) := by
        rw [halg_arr]
        linarith [I.moveUnitTime_pos]
      simp only [generalLowerBound]
      calc (I.noRideArrivalTime - I.moveUnitTime) / denom
          ≤ (I.noRideArrivalTime - I.moveUnitTime) / optArrivalTime I [V₁, V₂'] :=
            div_le_div_of_nonneg_left (le_of_lt hnum_pos) hopt_pos hopt_le_denom
        _ ≤ arrivalTime I (alg.run [V₁, V₂']) / optArrivalTime I [V₁, V₂'] :=
            div_le_div_of_nonneg_right halg_ge (le_of_lt hopt_pos)

/-- Corollary of Theorem 3 (`\label{genearllowerbound}`, `main.tex:292-298`):
no deterministic online algorithm is `ρ`-competitive for any `ρ < generalLowerBound I v`. -/
public theorem no_det_online_alg_beats_generalLowerBound (I : Instance) {v ρ : ℝ}
    (hv : 0 < v) (hv_lt : v < I.v₀) (hρ : ρ < generalLowerBound I v)
    (alg : DeterministicOnlineAlg I) :
    ¬ IsCompetitive I (FlexibleGapStream I v) alg ρ := by
  intro hcomp
  rcases general_lower_bound I hv hv_lt alg with ⟨S, hS, hge⟩
  have hle := hcomp S hS
  have hopt_pos : 0 < optArrivalTime I S := optArrivalTime_pos I S
  have hratio_le : arrivalTime I (alg.run S) / optArrivalTime I S ≤ ρ :=
    (div_le_iff₀ hopt_pos).mpr hle
  linarith

end Papers.arxiv_2108_09606
