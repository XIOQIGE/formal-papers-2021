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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Online Ride-Hitching in UAV Travelling: Problem Formulation and Basic Propositions

Formalizes Section 2 (`Problem Formulation`), the structural definitions and compatibility
proposition of Section 3 (`Offline Problem And Algorithm Design`), and the derived notation table
of Section 4 from Songhua Li, Minming Li, Lingjie Duan, and Victor C. S. Lee,
*Online Ride-Hitching in UAV Travelling* (`arXiv:2108.09606`).

## Main definitions

* `Papers.arxiv_2108_09606.Instance`: UAV travel parameters `(a, v₀, α, β, P₀)` satisfying the
  standing constraints `0 < a`, `0 < v₀`, `0 < α < β`, and `0 ≤ P₀ < (β - α) * a / v₀`.
* `Papers.arxiv_2108_09606.Ride`: A truck ride `(r, t, o, d, v)` with release time `r`,
  departure time `t`, origin `o`, destination `d`, and constant velocity `v`.
* `Papers.arxiv_2108_09606.ptf`: Power transfer function `PTF(P, V₁, V₂)` (`main.tex:164`).
* `Papers.arxiv_2108_09606.IsFeasible`, `Papers.arxiv_2108_09606.IsFeasibleFor`: Feasibility of
  a ride sequence under the time and power compatibility constraints (`main.tex:171-177`).
* `Papers.arxiv_2108_09606.arrivalTime`: UAV arrival time `ξ(U)` at destination `A`
  (`main.tex:185-186`).
* `Papers.arxiv_2108_09606.arrivalTimeFromLast`: Single-ride-state arrival time `ξ(V_|U|)`
  (`main.tex:197`, with the recharging-rate factor `α` matching `main.tex:328`).
* `Papers.arxiv_2108_09606.IsAdjacent`, `Papers.arxiv_2108_09606.IsSequentiallyTaken`:
  Definitions 1 and 2 (`main.tex:201-208`).
* `Papers.arxiv_2108_09606.compatible`: Proposition 2 compatibility predicate
  (`main.tex:210-218`).
* Derived notations (`Table 2`, `main.tex:259-274`): `rechargeUnitTime` (`T_ru`),
  `moveUnitTime` (`T_mu`), `initFlyTime` (`T_f0`), `initFlyDist` (`l_f`), `noRideArrivalTime`
  (`ξ(∅)`), `minRechargeTime` (`T_ra`), `minSavedLength` (`L_min`), `minSavedLengthAfter`
  (`Len(T)`).

## Main results

* `Papers.arxiv_2108_09606.powerAt_eq`: Telescoping formula for the UAV's power at the start of
  the last ride in a sequence.
* `Papers.arxiv_2108_09606.arrivalTime_eq_fromLast` (Proposition 1,
  `main.tex:181-189`): Exact equivalence between the physical stop-and-recharge arrival time from
  the last ride and the closed-form maximum formula `ξ(U)`.
* `Papers.arxiv_2108_09606.eq9_literal_ne_arrivalTime`: Witness showing that literal Eq. (9)
  (`main.tex:197`, which omits the factor `α` on `(d - o) / v`) disagrees with Eq. (8) when
  `α ≠ 1`.
* `isFeasible_append_singleton_iff` (Proposition 2, `main.tex:210-218`): Step-by-step
  feasibility characterization.
-/

public section

namespace Papers.arxiv_2108_09606

/-- Parameters of a UAV ride-hitching problem instance (Section 2, `main.tex:126-159`). -/
@[ext]
public structure Instance where
  /-- Length `a = |OA|` of the UAV's route `[0, a]`. -/
  a : ℝ
  /-- Maximum constant flying velocity `v₀` of the UAV. -/
  v₀ : ℝ
  /-- Recharging rate `α` per unit time. -/
  α : ℝ
  /-- Flying power-consumption rate `β` per unit time (`β > α`). -/
  β : ℝ
  /-- Initial stored energy `P₀` at time `0`. -/
  P₀ : ℝ
  /-- Route length is positive. -/
  ha : 0 < a
  /-- UAV flying velocity is positive. -/
  hv₀ : 0 < v₀
  /-- Recharging rate is positive. -/
  hα : 0 < α
  /-- Power consumption rate exceeds recharging rate. -/
  hαβ : α < β
  /-- Initial power is nonnegative. -/
  hP₀_nonneg : 0 ≤ P₀
  /-- Initial power is insufficient to fly nonstop to `A` (`P₀ < (β - α) * a / v₀`). -/
  hP₀_lt : P₀ < (β - α) * a / v₀

/-- A truck ride `V = (r, t, o, d, v)` (Section 2, Table 1, `main.tex:127-143`). -/
@[ext]
public structure Ride where
  /-- Release time `r_i` when the trip is announced to the UAV. -/
  r : ℝ
  /-- Departure time `t_i` from the truck's origin `o_i`. -/
  t : ℝ
  /-- Start location `o_i` along `[0, a]`. -/
  o : ℝ
  /-- End location `d_i` along `[0, a]`. -/
  d : ℝ
  /-- Constant velocity `v_i` of the truck. -/
  v : ℝ

namespace Ride

/-- Time gap `Δt_i = t_i - r_i` between departure and release (`main.tex:142`). -/
public def timeGap (V : Ride) : ℝ := V.t - V.r

/-- Ride length `d_i - o_i` saved along the route. -/
public def length (V : Ride) : ℝ := V.d - V.o

/-- Duration `(d_i - o_i) / v_i` spent riding truck `V`. -/
public noncomputable def duration (V : Ride) : ℝ := (V.d - V.o) / V.v

/-- Arrival time `t_i + (d_i - o_i) / v_i` when the UAV flies off truck `V`. -/
public noncomputable def endTime (V : Ride) : ℝ := V.t + V.duration

/-- A ride is valid for instance `I` if `0 ≤ r ≤ t`, `0 ≤ o ≤ d ≤ a`, and `0 < v`. -/
public structure IsValid (I : Instance) (V : Ride) : Prop where
  /-- Release time is nonnegative. -/
  hr : 0 ≤ V.r
  /-- Departure occurs no earlier than release. -/
  hrt : V.r ≤ V.t
  /-- Start location lies in `[0, a]`. -/
  ho : 0 ≤ V.o
  /-- Ride moves forward along `[0, a]`. -/
  hod : V.o ≤ V.d
  /-- End location lies in `[0, a]`. -/
  hda : V.d ≤ I.a
  /-- Truck velocity is positive. -/
  hv : 0 < V.v

public theorem timeGap_eq (V : Ride) : V.timeGap = V.t - V.r := by simp [timeGap]

public theorem length_eq (V : Ride) : V.length = V.d - V.o := by simp [length]

public theorem duration_eq (V : Ride) : V.duration = (V.d - V.o) / V.v := by simp [duration]

public theorem endTime_eq (V : Ride) : V.endTime = V.t + (V.d - V.o) / V.v := by
  simp [endTime, duration]

public theorem timeGap_nonneg {I : Instance} {V : Ride} (hV : V.IsValid I) : 0 ≤ V.timeGap :=
  sub_nonneg.mpr hV.hrt

public theorem length_nonneg {I : Instance} {V : Ride} (hV : V.IsValid I) : 0 ≤ V.length :=
  sub_nonneg.mpr hV.hod

public theorem duration_nonneg {I : Instance} {V : Ride} (hV : V.IsValid I) : 0 ≤ V.duration :=
  div_nonneg (sub_nonneg.mpr hV.hod) (le_of_lt hV.hv)

public theorem t_nonneg {I : Instance} {V : Ride} (hV : V.IsValid I) : 0 ≤ V.t :=
  le_trans hV.hr hV.hrt

end Ride

namespace Instance

/-- Net power-consumption rate `β - α` during flight (positive). -/
public theorem β_sub_α_pos (I : Instance) : 0 < I.β - I.α :=
  sub_pos.mpr I.hαβ

/-- Flying consumption rate `β` is positive. -/
public theorem hβ (I : Instance) : 0 < I.β :=
  lt_trans I.hα I.hαβ

/-- Virtual origin ride `V₀ = (0, 0, 0, 0, v₀)` representing `O` (`main.tex:231, 267`). -/
public def originRide (I : Instance) : Ride :=
  ⟨0, 0, 0, 0, I.v₀⟩

@[simp]
public theorem originRide_r (I : Instance) : I.originRide.r = 0 := by simp [originRide]

@[simp]
public theorem originRide_t (I : Instance) : I.originRide.t = 0 := by simp [originRide]

@[simp]
public theorem originRide_o (I : Instance) : I.originRide.o = 0 := by simp [originRide]

@[simp]
public theorem originRide_d (I : Instance) : I.originRide.d = 0 := by simp [originRide]

@[simp]
public theorem originRide_v (I : Instance) : I.originRide.v = I.v₀ := by simp [originRide]

@[simp]
public theorem originRide_duration (I : Instance) : I.originRide.duration = 0 := by
  simp [Ride.duration, originRide]

@[simp]
public theorem originRide_endTime (I : Instance) : I.originRide.endTime = 0 := by
  simp [Ride.endTime, originRide_duration]

public theorem originRide_isValid (I : Instance) : I.originRide.IsValid I where
  hr := by simp
  hrt := by simp
  ho := by simp
  hod := by simp
  hda := by simp [le_of_lt I.ha]
  hv := by simp [I.hv₀]

/-! ### Derived notations (Table 2, `main.tex:259-274`) -/

/-- `T_ru := (β - α) / (α * v₀)`: recharge time per unit distance (`main.tex:259`). -/
public noncomputable def rechargeUnitTime (I : Instance) : ℝ :=
  (I.β - I.α) / (I.α * I.v₀)

/-- `T_mu := β / (α * v₀)`: moving time per unit distance with zero initial power
(`main.tex:261`). -/
public noncomputable def moveUnitTime (I : Instance) : ℝ :=
  I.β / (I.α * I.v₀)

/-- `T_f0 := P₀ / (β - α)`: constant-flight duration from `t₀ = 0` (`main.tex:263`). -/
public noncomputable def initFlyTime (I : Instance) : ℝ :=
  I.P₀ / (I.β - I.α)

/-- `l_f := P₀ * v₀ / (β - α)`: furthest location reachable by constant flight from `t₀ = 0`
(`main.tex:265`). -/
public noncomputable def initFlyDist (I : Instance) : ℝ :=
  I.P₀ * I.v₀ / (I.β - I.α)

/-- `ξ(∅) := (β / α) * (a / v₀) - P₀ / α`: earliest arrival time without taking rides
(`main.tex:267`). -/
public noncomputable def noRideArrivalTime (I : Instance) : ℝ :=
  I.β / I.α * (I.a / I.v₀) - I.P₀ / I.α

/-- `T_ra := ((β - α) / α) * (a / v₀) - P₀ / α`: least stop-and-recharge time without rides
(`main.tex:269`). -/
public noncomputable def minRechargeTime (I : Instance) : ℝ :=
  (I.β - I.α) / I.α * (I.a / I.v₀) - I.P₀ / I.α

/-- `L_min := ((a * β - a * α - P₀ * v₀) * v) / (v₀ * α - v * α + v * β)`: minimum length to be
saved by rides of speed `v` to avoid stop-and-recharge (`main.tex:271`). -/
public noncomputable def minSavedLength (I : Instance) (v : ℝ) : ℝ :=
  (I.a * I.β - I.a * I.α - I.P₀ * I.v₀) * v / (I.v₀ * I.α - v * I.α + v * I.β)

/-- `Len(T) := max { ((a * β - a * α - P₀ * v₀ - v₀ * T * α) * v) / (v₀ * α - v * α + v * β), 0 }`:
minimum length to save after already stop-and-recharging for time `T` (`main.tex:274`). -/
public noncomputable def minSavedLengthAfter (I : Instance) (v T : ℝ) : ℝ :=
  max ((I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * T * I.α) * v /
    (I.v₀ * I.α - v * I.α + v * I.β)) 0

public theorem rechargeUnitTime_pos (I : Instance) : 0 < I.rechargeUnitTime :=
  div_pos I.β_sub_α_pos (mul_pos I.hα I.hv₀)

public theorem moveUnitTime_pos (I : Instance) : 0 < I.moveUnitTime :=
  div_pos I.hβ (mul_pos I.hα I.hv₀)

public theorem initFlyTime_nonneg (I : Instance) : 0 ≤ I.initFlyTime :=
  div_nonneg I.hP₀_nonneg (le_of_lt I.β_sub_α_pos)

public theorem initFlyDist_nonneg (I : Instance) : 0 ≤ I.initFlyDist :=
  div_nonneg (mul_nonneg I.hP₀_nonneg (le_of_lt I.hv₀)) (le_of_lt I.β_sub_α_pos)

public theorem initFlyDist_eq (I : Instance) : I.initFlyDist = I.initFlyTime * I.v₀ := by
  simp only [initFlyDist, initFlyTime]
  ring

public theorem initFlyTime_eq_div (I : Instance) : I.initFlyTime = I.initFlyDist / I.v₀ := by
  rw [I.initFlyDist_eq, mul_div_cancel_right₀ _ (ne_of_gt I.hv₀)]

public theorem initFlyDist_lt_a (I : Instance) : I.initFlyDist < I.a := by
  have h1 : I.P₀ * I.v₀ < (I.β - I.α) * I.a := (lt_div_iff₀ I.hv₀).mp I.hP₀_lt
  rw [initFlyDist, div_lt_iff₀ I.β_sub_α_pos]
  linarith

public theorem initFlyTime_lt_fly (I : Instance) : I.initFlyTime < I.a / I.v₀ := by
  rw [I.initFlyTime_eq_div]
  exact div_lt_div_of_pos_right I.initFlyDist_lt_a I.hv₀

public theorem minRechargeTime_eq_sub (I : Instance) :
    I.minRechargeTime = I.noRideArrivalTime - I.a / I.v₀ := by
  simp only [minRechargeTime, noRideArrivalTime]
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  field_simp [hα, hv₀]
  ring

public theorem minRechargeTime_pos (I : Instance) : 0 < I.minRechargeTime := by
  simp only [minRechargeTime]
  have h1 : I.P₀ < (I.β - I.α) * (I.a / I.v₀) := by
    simpa [mul_div_assoc] using I.hP₀_lt
  have h2 : I.P₀ / I.α < (I.β - I.α) / I.α * (I.a / I.v₀) := by
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right h1 I.hα
  linarith

public theorem noRideArrivalTime_gt_fly (I : Instance) : I.a / I.v₀ < I.noRideArrivalTime := by
  have h := I.minRechargeTime_pos
  rw [I.minRechargeTime_eq_sub] at h
  linarith

public theorem noRideArrivalTime_pos (I : Instance) : 0 < I.noRideArrivalTime :=
  lt_trans (div_pos I.ha I.hv₀) I.noRideArrivalTime_gt_fly

public theorem noRideArrivalTime_eq_mul (I : Instance) :
    I.noRideArrivalTime = I.a * I.moveUnitTime - I.P₀ / I.α := by
  simp only [noRideArrivalTime, moveUnitTime]
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  field_simp [hα, hv₀]

public theorem minRechargeTime_mul_α (I : Instance) :
    I.minRechargeTime * I.α = (I.a - I.initFlyDist) / I.v₀ * (I.β - I.α) := by
  simp only [minRechargeTime, initFlyDist]
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  have hβα : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
  field_simp [hα, hv₀, hβα]

public theorem minSavedLength_denom_pos (I : Instance) {v : ℝ} (hv : 0 < v) :
    0 < I.v₀ * I.α - v * I.α + v * I.β := by
  have h1 : 0 < I.v₀ * I.α := mul_pos I.hv₀ I.hα
  have h2 : 0 < v * (I.β - I.α) := mul_pos hv I.β_sub_α_pos
  linarith

public theorem minSavedLength_num_pos (I : Instance) :
    0 < I.a * I.β - I.a * I.α - I.P₀ * I.v₀ := by
  have h := (lt_div_iff₀ I.hv₀).mp I.hP₀_lt
  linarith

public theorem minSavedLength_pos (I : Instance) {v : ℝ} (hv : 0 < v) :
    0 < I.minSavedLength v :=
  div_pos (mul_pos I.minSavedLength_num_pos hv) (I.minSavedLength_denom_pos hv)

public theorem minSavedLengthAfter_zero (I : Instance) {v : ℝ} (hv : 0 < v) :
    I.minSavedLengthAfter v 0 = I.minSavedLength v := by
  simp only [minSavedLengthAfter, mul_zero, zero_mul, sub_zero]
  exact max_eq_left (le_of_lt (I.minSavedLength_pos hv))

public theorem minSavedLengthAfter_nonneg (I : Instance) (v T : ℝ) :
    0 ≤ I.minSavedLengthAfter v T :=
  le_max_right _ _

/-- Fundamental power-balance identity satisfied by `L_min`. -/
public theorem minSavedLength_power_balance (I : Instance) {v : ℝ} (hv : 0 < v) :
    I.P₀ + I.α * (I.minSavedLength v / v + (I.a - I.minSavedLength v) / I.v₀) -
      I.β * ((I.a - I.minSavedLength v) / I.v₀) = 0 := by
  set D := I.v₀ * I.α - v * I.α + v * I.β
  have hD : D ≠ 0 := ne_of_gt (I.minSavedLength_denom_pos hv)
  have hL : I.minSavedLength v * D = (I.a * I.β - I.a * I.α - I.P₀ * I.v₀) * v := by
    simp only [minSavedLength, D]
    exact div_mul_cancel₀ _ hD
  have hv' : v ≠ 0 := ne_of_gt hv
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hv' hv₀) hD)
  have hstep :
      (I.P₀ + I.α * (I.minSavedLength v / v + (I.a - I.minSavedLength v) / I.v₀) -
          I.β * ((I.a - I.minSavedLength v) / I.v₀)) * (v * I.v₀ * D) =
        I.P₀ * (v * I.v₀ * D) +
          I.α * (I.minSavedLength v * D * I.v₀ + (I.a * D - I.minSavedLength v * D) * v) -
          I.β * ((I.a * D - I.minSavedLength v * D) * v) := by
    field_simp [hv', hv₀]
  rw [hstep, hL]
  simp only [D]
  ring

/-- Equivalent arrival-time identity for `L_min`:
`(a - L_min) * T_mu - P₀ / α = L_min / v + (a - L_min) / v₀`. -/
public theorem minSavedLength_arrival_eq (I : Instance) {v : ℝ} (hv : 0 < v) :
    (I.a - I.minSavedLength v) * I.moveUnitTime - I.P₀ / I.α =
      I.minSavedLength v / v + (I.a - I.minSavedLength v) / I.v₀ := by
  have h := I.minSavedLength_power_balance hv
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  simp only [moveUnitTime]
  field_simp [hα, hv₀] at h ⊢
  linarith

/-- Decomposition `a = l_f + L_min + L_min * (α * v₀) / (v * (β - α))`. -/
public theorem a_eq_initFlyDist_add_minSavedLength (I : Instance) {v : ℝ} (hv : 0 < v) :
    I.a = I.initFlyDist + I.minSavedLength v +
      I.minSavedLength v * (I.α * I.v₀ / (v * (I.β - I.α))) := by
  set D := I.v₀ * I.α - v * I.α + v * I.β
  have hD : D ≠ 0 := ne_of_gt (I.minSavedLength_denom_pos hv)
  have hL : I.minSavedLength v * D = (I.a * I.β - I.a * I.α - I.P₀ * I.v₀) * v := by
    simp only [minSavedLength, D]
    exact div_mul_cancel₀ _ hD
  have hv' : v ≠ 0 := ne_of_gt hv
  have hβα : I.β - I.α ≠ 0 := ne_of_gt I.β_sub_α_pos
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hv' hβα) hD)
  have hstep :
      (I.initFlyDist + I.minSavedLength v +
          I.minSavedLength v * (I.α * I.v₀ / (v * (I.β - I.α)))) * (v * (I.β - I.α) * D) =
        I.P₀ * I.v₀ * v * D + I.minSavedLength v * D * (v * (I.β - I.α) + I.α * I.v₀) := by
    simp only [initFlyDist]
    field_simp [hv', hβα]
    ring
  rw [hstep, hL]
  simp only [D]
  ring

public theorem minSavedLength_lt_a (I : Instance) {v : ℝ} (hv : 0 < v) :
    I.minSavedLength v < I.a := by
  have h := I.a_eq_initFlyDist_add_minSavedLength hv
  have h1 : 0 ≤ I.initFlyDist := I.initFlyDist_nonneg
  have h2 : 0 < I.minSavedLength v * (I.α * I.v₀ / (v * (I.β - I.α))) :=
    mul_pos (I.minSavedLength_pos hv)
      (div_pos (mul_pos I.hα I.hv₀) (mul_pos hv I.β_sub_α_pos))
  linarith

public theorem initFlyDist_add_minSavedLength_lt_a (I : Instance) {v : ℝ} (hv : 0 < v) :
    I.initFlyDist + I.minSavedLength v < I.a := by
  have h := I.a_eq_initFlyDist_add_minSavedLength hv
  have h2 : 0 < I.minSavedLength v * (I.α * I.v₀ / (v * (I.β - I.α))) :=
    mul_pos (I.minSavedLength_pos hv)
      (div_pos (mul_pos I.hα I.hv₀) (mul_pos hv I.β_sub_α_pos))
  linarith

/-- Fundamental power-balance identity for `Len(T)` when `Len(T) > 0`. -/
public theorem minSavedLengthAfter_arrival_eq (I : Instance) {v T : ℝ} (hv : 0 < v)
    (hpos : 0 < I.minSavedLengthAfter v T) :
    (I.a - I.minSavedLengthAfter v T) * I.moveUnitTime - I.P₀ / I.α =
      T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v := by
  set D := I.v₀ * I.α - v * I.α + v * I.β
  have hD : D ≠ 0 := ne_of_gt (I.minSavedLength_denom_pos hv)
  have hmax : I.minSavedLengthAfter v T =
      (I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * T * I.α) * v / D := by
    simp only [minSavedLengthAfter, D] at hpos ⊢
    exact max_eq_left (le_of_lt (lt_max_iff.mp hpos |>.resolve_right (lt_irrefl 0)))
  have hL : I.minSavedLengthAfter v T * D =
      (I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * T * I.α) * v := by
    rw [hmax]
    exact div_mul_cancel₀ _ hD
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv' : v ≠ 0 := ne_of_gt hv
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hα hv') hv₀) hD)
  have hstep1 :
      ((I.a - I.minSavedLengthAfter v T) * I.moveUnitTime - I.P₀ / I.α) *
          (I.α * v * I.v₀ * D) =
        (I.a * D - I.minSavedLengthAfter v T * D) * I.β * v - I.P₀ * v * I.v₀ * D := by
    simp only [moveUnitTime]
    field_simp [hα, hv', hv₀]
  have hstep2 :
      (T + (I.a - I.minSavedLengthAfter v T) / I.v₀ + I.minSavedLengthAfter v T / v) *
          (I.α * v * I.v₀ * D) =
        T * I.α * v * I.v₀ * D +
          (I.a * D - I.minSavedLengthAfter v T * D) * I.α * v +
          I.minSavedLengthAfter v T * D * I.α * I.v₀ := by
    field_simp [hα, hv', hv₀]
  rw [hstep1, hstep2, hL]
  simp only [D]
  ring

/-- `Len(T) ≤ a` whenever `0 ≤ T` and `0 < v`. -/
public theorem minSavedLengthAfter_le_a (I : Instance) {v T : ℝ} (hv : 0 < v) (hT : 0 ≤ T) :
    I.minSavedLengthAfter v T ≤ I.a := by
  simp only [minSavedLengthAfter, max_le_iff]
  refine ⟨?_, le_of_lt I.ha⟩
  have h1 : (I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * T * I.α) * v /
      (I.v₀ * I.α - v * I.α + v * I.β) ≤ I.minSavedLength v := by
    simp only [minSavedLength]
    apply div_le_div_of_nonneg_right _ (le_of_lt (I.minSavedLength_denom_pos hv))
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hv)
    have : 0 ≤ I.v₀ * T * I.α := mul_nonneg (mul_nonneg (le_of_lt I.hv₀) hT) (le_of_lt I.hα)
    linarith
  exact le_trans h1 (le_of_lt (I.minSavedLength_lt_a hv))

end Instance

/-! ### Power Transfer Function, Compatibility, and Feasibility (`main.tex:163-218`) -/

/-- Power transfer function `PTF(P, V₁, V₂)` (Eq. (1), `main.tex:164`). -/
public noncomputable def ptf (I : Instance) (P : ℝ) (V₁ V₂ : Ride) : ℝ :=
  P + (V₂.t - V₁.t) * I.α - |V₂.o - V₁.d| * I.β / I.v₀

public theorem ptf_eq (I : Instance) (P : ℝ) (V₁ V₂ : Ride) :
    ptf I P V₁ V₂ = P + (V₂.t - V₁.t) * I.α - |V₂.o - V₁.d| * I.β / I.v₀ := by
  simp [ptf]

/-- `PTF(P, V₁, V₂)` is monotone in `P`. -/
@[gcongr]
public theorem ptf_mono_left {I : Instance} {P P' : ℝ} {V₁ V₂ : Ride} (h : P ≤ P') :
    ptf I P V₁ V₂ ≤ ptf I P' V₁ V₂ := by
  simp only [ptf]
  linarith

public theorem ptf_add_left (I : Instance) (P δ : ℝ) (V₁ V₂ : Ride) :
    ptf I (P + δ) V₁ V₂ = ptf I P V₁ V₂ + δ := by
  simp only [ptf]
  ring

/-- `PTF(P₀, V₀, V₁)` equals constraint (3): `P₀ + t₁ * α - |o₁| * β / v₀`. -/
public theorem ptf_origin (I : Instance) (V : Ride) (ho : 0 ≤ V.o) :
    ptf I I.P₀ I.originRide V = I.P₀ + V.t * I.α - V.o * I.β / I.v₀ := by
  simp only [ptf, Instance.originRide_t, Instance.originRide_d, sub_zero, abs_of_nonneg ho]

/-- Time compatibility between `V₁` and `V₂` (Eq. (6) / Eq. (10a), `main.tex:177, 214`). -/
public def timeCompat (I : Instance) (V₁ V₂ : Ride) : Prop :=
  V₁.t + (V₁.d - V₁.o) / V₁.v + |V₂.o - V₁.d| / I.v₀ ≤ V₂.t

public theorem timeCompat_iff (I : Instance) (V₁ V₂ : Ride) :
    timeCompat I V₁ V₂ ↔ V₁.t + (V₁.d - V₁.o) / V₁.v + |V₂.o - V₁.d| / I.v₀ ≤ V₂.t :=
  Iff.rfl

/-- Power compatibility between `V₁` (at power `P`) and `V₂` (Eq. (5) / Eq. (10b),
`main.tex:175, 215`). -/
public def powerCompat (I : Instance) (P : ℝ) (V₁ V₂ : Ride) : Prop :=
  0 ≤ ptf I P V₁ V₂

public theorem powerCompat_iff (I : Instance) (P : ℝ) (V₁ V₂ : Ride) :
    powerCompat I P V₁ V₂ ↔ 0 ≤ ptf I P V₁ V₂ :=
  Iff.rfl

/-- Combined time and power compatibility for transferring from `V₁` (at power `P`) to `V₂`. -/
public structure stepCompat (I : Instance) (P : ℝ) (V₁ V₂ : Ride) : Prop where
  /-- Time compatibility constraint (Eq. (10a)). -/
  time : timeCompat I V₁ V₂
  /-- Power compatibility constraint (Eq. (10b)). -/
  power : powerCompat I P V₁ V₂

/-- Proposition 2 compatibility predicate (`o₁ < o₂` together with time and power compatibility,
`main.tex:210-218`). -/
public structure compatible (I : Instance) (P : ℝ) (V₁ V₂ : Ride) : Prop where
  /-- Strictly increasing start locations (`o₁ < o₂`). -/
  origin_lt : V₁.o < V₂.o
  /-- Time and power compatibility. -/
  step : stepCompat I P V₁ V₂

public theorem timeCompat_origin_iff (I : Instance) {V : Ride} (ho : 0 ≤ V.o) :
    timeCompat I I.originRide V ↔ V.o / I.v₀ ≤ V.t := by
  simp only [timeCompat, Instance.originRide_t, Instance.originRide_d, Instance.originRide_o,
    sub_zero, zero_div, add_zero, zero_add, abs_of_nonneg ho]

public theorem powerCompat_mono {I : Instance} {P P' : ℝ} {V₁ V₂ : Ride}
    (hP : P ≤ P') (h : powerCompat I P V₁ V₂) : powerCompat I P' V₁ V₂ :=
  le_trans h (ptf_mono_left hP)

public theorem stepCompat_mono {I : Instance} {P P' : ℝ} {V₁ V₂ : Ride}
    (hP : P ≤ P') (h : stepCompat I P V₁ V₂) : stepCompat I P' V₁ V₂ :=
  ⟨h.1, powerCompat_mono hP h.2⟩

/-- Flying distance accumulated from `prev` through the remaining ride sequence `U`,
excluding the final leg `a - d_last`. -/
public def prefixFlyDistAux : Ride → List Ride → ℝ
  | _, [] => 0
  | prev, V :: rest => |V.o - prev.d| + prefixFlyDistAux V rest

/-- Flying distance accumulated before and between the rides in `U` (starting at `0`). -/
public def prefixFlyDist (I : Instance) (U : List Ride) : ℝ :=
  prefixFlyDistAux I.originRide U

/-- Last ride of `U`, or the virtual origin ride `I.originRide` when `U = []`. -/
public def lastRide (I : Instance) (U : List Ride) : Ride :=
  U.getLastD I.originRide

/-- Overall flying distance `λ = o₁ + ∑ |o_{i+1} - d_i| + (a - d_|U|)` (Eq. (7), `main.tex:178`). -/
public def flyingDist (I : Instance) (U : List Ride) : ℝ :=
  prefixFlyDist I U + (I.a - (lastRide I U).d)

/-- UAV power at the start of the last ride in `U` (starting from `(prev, P)`). -/
public noncomputable def powerAtAux (I : Instance) : Ride → ℝ → List Ride → ℝ
  | _, P, [] => P
  | prev, P, V :: rest => powerAtAux I V (ptf I P prev V) rest

/-- UAV power `P_|U|` at the start time `t_|U|` of the last ride in `U` (`P₀` if `U = []`). -/
public noncomputable def powerAt (I : Instance) (U : List Ride) : ℝ :=
  powerAtAux I I.originRide I.P₀ U

/-- Auxiliary step-feasibility starting from `(prev, P)`. -/
public def IsFeasibleAux (I : Instance) : Ride → ℝ → List Ride → Prop
  | _, _, [] => True
  | prev, P, V :: rest =>
      V.IsValid I ∧ stepCompat I P prev V ∧ IsFeasibleAux I V (ptf I P prev V) rest

/-- Feasibility of a ride sequence `U` under constraints (3)–(6) (`main.tex:171-177`). -/
public def IsFeasible (I : Instance) (U : List Ride) : Prop :=
  IsFeasibleAux I I.originRide I.P₀ U

/-- `U` is a feasible selection of distinct rides drawn from `S`. -/
public structure IsFeasibleFor (I : Instance) (S U : List Ride) : Prop where
  /-- The selected sequence satisfies time and power feasibility. -/
  feasible : IsFeasible I U
  /-- Every selected ride comes from `S` without exceeding multiplicity. -/
  subperm : U.Subperm S

private theorem getLastD_cons_eq {α : Type*} (x : α) (xs : List α) (d : α) :
    (x :: xs).getLastD d = xs.getLastD x := by
  induction xs generalizing x d with
  | nil => rfl
  | cons y ys ih => simp [List.getLastD]

private theorem getLastD_mem_cons {α : Type*} (x : α) (xs : List α) (d : α) :
    (x :: xs).getLastD d ∈ x :: xs := by
  induction xs generalizing x d with
  | nil => simp [List.getLastD]
  | cons y ys ih =>
    rw [getLastD_cons_eq]
    exact List.mem_cons_of_mem x (ih y x)

public theorem lastRide_eq_getLastD (I : Instance) (U : List Ride) :
    lastRide I U = U.getLastD I.originRide := by
  simp [lastRide]

@[simp]
public theorem lastRide_nil (I : Instance) : lastRide I [] = I.originRide := by
  simp [lastRide]

@[simp]
public theorem lastRide_singleton (I : Instance) (V : Ride) : lastRide I [V] = V := by
  simp [lastRide]

@[simp]
public theorem lastRide_append_singleton (I : Instance) (U : List Ride) (V : Ride) :
    lastRide I (U ++ [V]) = V := by
  simp [lastRide]

public theorem lastRide_append_of_ne_nil (I : Instance) (U₁ : List Ride) {U₂ : List Ride}
    (h : U₂ ≠ []) : lastRide I (U₁ ++ U₂) = lastRide I U₂ := by
  have aux : ∀ (d₁ d₂ : Ride) (L : List Ride), L ≠ [] → L.getLastD d₁ = L.getLastD d₂ := by
    intro d₁ d₂ L hL
    cases L with
    | nil => exact absurd rfl hL
    | cons x xs => rw [getLastD_cons_eq, getLastD_cons_eq]
  simp only [lastRide]
  induction U₁ with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, getLastD_cons_eq]
    cases xs with
    | nil => exact aux x I.originRide U₂ h
    | cons y ys => exact (aux x I.originRide ((y :: ys) ++ U₂) (by simp)).trans ih

@[simp]
public theorem prefixFlyDistAux_nil (prev : Ride) : prefixFlyDistAux prev [] = 0 := by
  simp [prefixFlyDistAux]

public theorem prefixFlyDistAux_cons (prev V : Ride) (rest : List Ride) :
    prefixFlyDistAux prev (V :: rest) = |V.o - prev.d| + prefixFlyDistAux V rest := by
  simp [prefixFlyDistAux]

@[simp]
public theorem prefixFlyDist_nil (I : Instance) : prefixFlyDist I [] = 0 := by
  simp [prefixFlyDist, prefixFlyDistAux]

public theorem prefixFlyDistAux_append (prev : Ride) (U₁ U₂ : List Ride) :
    prefixFlyDistAux prev (U₁ ++ U₂) =
      prefixFlyDistAux prev U₁ + prefixFlyDistAux (U₁.getLastD prev) U₂ := by
  induction U₁ generalizing prev with
  | nil => simp [prefixFlyDistAux]
  | cons V rest ih =>
    simp only [List.cons_append, prefixFlyDistAux, getLastD_cons_eq, ih]
    ring

public theorem prefixFlyDist_append (I : Instance) (U₁ U₂ : List Ride) :
    prefixFlyDist I (U₁ ++ U₂) =
      prefixFlyDist I U₁ + prefixFlyDistAux (lastRide I U₁) U₂ := by
  simp [prefixFlyDist, lastRide, prefixFlyDistAux_append]

public theorem prefixFlyDist_append_singleton (I : Instance) (U : List Ride) (V : Ride) :
    prefixFlyDist I (U ++ [V]) = prefixFlyDist I U + |V.o - (lastRide I U).d| := by
  simp only [prefixFlyDist, lastRide, prefixFlyDistAux_append, prefixFlyDistAux, add_zero]

public theorem flyingDist_eq (I : Instance) (U : List Ride) :
    flyingDist I U = prefixFlyDist I U + (I.a - (lastRide I U).d) := by
  simp [flyingDist]

public theorem flyingDist_nil (I : Instance) : flyingDist I [] = I.a := by
  simp [flyingDist]

public theorem flyingDist_singleton (I : Instance) {V : Ride} (ho : 0 ≤ V.o) :
    flyingDist I [V] = V.o + (I.a - V.d) := by
  simp [flyingDist, prefixFlyDist, prefixFlyDistAux, lastRide, abs_of_nonneg ho]

public theorem powerAtAux_append (I : Instance) (prev : Ride) (P : ℝ) (U₁ U₂ : List Ride) :
    powerAtAux I prev P (U₁ ++ U₂) =
      powerAtAux I (U₁.getLastD prev) (powerAtAux I prev P U₁) U₂ := by
  induction U₁ generalizing prev P with
  | nil => simp [powerAtAux]
  | cons V rest ih =>
    simp only [List.cons_append, powerAtAux, getLastD_cons_eq, ih]

@[simp]
public theorem powerAt_nil (I : Instance) : powerAt I [] = I.P₀ := by
  simp [powerAt, powerAtAux]

public theorem powerAt_append_singleton (I : Instance) (U : List Ride) (V : Ride) :
    powerAt I (U ++ [V]) = ptf I (powerAt I U) (lastRide I U) V := by
  simp only [powerAt, lastRide, powerAtAux_append, powerAtAux]

public theorem powerAt_singleton (I : Instance) {V : Ride} (ho : 0 ≤ V.o) :
    powerAt I [V] = I.P₀ + V.t * I.α - V.o * I.β / I.v₀ := by
  simpa [powerAt_nil, lastRide_nil, ptf_origin I V ho] using powerAt_append_singleton I [] V

public theorem powerAtAux_shift (I : Instance) (prev : Ride) (P δ : ℝ) (U : List Ride) :
    powerAtAux I prev (P + δ) U = powerAtAux I prev P U + δ := by
  induction U generalizing prev P with
  | nil => simp [powerAtAux]
  | cons V rest ih =>
    simp only [powerAtAux, ptf_add_left, ih]

/-- Telescoping formula for `powerAtAux`. -/
public theorem powerAtAux_eq (I : Instance) (prev : Ride) (P : ℝ) (U : List Ride) :
    powerAtAux I prev P U =
      P + ((U.getLastD prev).t - prev.t) * I.α - prefixFlyDistAux prev U * I.β / I.v₀ := by
  induction U generalizing prev P with
  | nil => simp [powerAtAux, prefixFlyDistAux]
  | cons V rest ih =>
    simp only [powerAtAux, prefixFlyDistAux, getLastD_cons_eq, ih, ptf]
    have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
    field_simp [hv₀]
    ring

/-- Telescoping identity for the UAV's power at the start of the last ride in `U`. -/
public theorem powerAt_eq (I : Instance) (U : List Ride) :
    powerAt I U = I.P₀ + (lastRide I U).t * I.α - prefixFlyDist I U * I.β / I.v₀ := by
  simpa [powerAt, lastRide, prefixFlyDist] using powerAtAux_eq I I.originRide I.P₀ U

public theorem isFeasibleAux_append (I : Instance) (prev : Ride) (P : ℝ) (U₁ U₂ : List Ride) :
    IsFeasibleAux I prev P (U₁ ++ U₂) ↔
      IsFeasibleAux I prev P U₁ ∧
        IsFeasibleAux I (U₁.getLastD prev) (powerAtAux I prev P U₁) U₂ := by
  induction U₁ generalizing prev P with
  | nil => simp [IsFeasibleAux, powerAtAux]
  | cons V rest ih =>
    simp only [List.cons_append, IsFeasibleAux, powerAtAux, getLastD_cons_eq, ih, and_assoc]

public theorem isFeasibleAux_mono (I : Instance) {prev : Ride} {P P' : ℝ} {U : List Ride}
    (hP : P ≤ P') (h : IsFeasibleAux I prev P U) : IsFeasibleAux I prev P' U := by
  induction U generalizing prev P P' with
  | nil => trivial
  | cons V rest ih =>
    rcases h with ⟨hV, hstep, hrest⟩
    exact ⟨hV, stepCompat_mono hP hstep, ih (ptf_mono_left hP) hrest⟩

@[simp]
public theorem isFeasible_nil (I : Instance) : IsFeasible I [] := trivial

/-- Proposition 2 (`\label{compatibilitycondition}`, `main.tex:210-218`):
appending a ride `V` to a feasible sequence `U` preserves feasibility iff `V` is valid and
satisfies time and power compatibility with the previous last ride at power `powerAt I U`. -/
public theorem isFeasible_append_singleton_iff (I : Instance) (U : List Ride) (V : Ride) :
    IsFeasible I (U ++ [V]) ↔
      IsFeasible I U ∧ V.IsValid I ∧ stepCompat I (powerAt I U) (lastRide I U) V := by
  simp only [IsFeasible, isFeasibleAux_append, IsFeasibleAux, powerAt, lastRide, and_true]

public theorem isFeasible_singleton_iff (I : Instance) (V : Ride) :
    IsFeasible I [V] ↔
      V.IsValid I ∧ V.o / I.v₀ ≤ V.t ∧ 0 ≤ I.P₀ + V.t * I.α - V.o * I.β / I.v₀ := by
  have h := isFeasible_append_singleton_iff I [] V
  simp only [List.nil_append, isFeasible_nil, true_and, powerAt_nil, lastRide_nil] at h
  rw [h]
  constructor
  · rintro ⟨hV, ⟨htc, hpc⟩⟩
    refine ⟨hV, (timeCompat_origin_iff I hV.ho).mp htc, ?_⟩
    simpa [powerCompat, ptf_origin I V hV.ho] using hpc
  · rintro ⟨hV, ht, hp⟩
    refine ⟨hV, ⟨(timeCompat_origin_iff I hV.ho).mpr ht, ?_⟩⟩
    simpa [powerCompat, ptf_origin I V hV.ho] using hp

public theorem isFeasible_mem_isValid {I : Instance} {U : List Ride}
    (hU : IsFeasible I U) {V : Ride} (hV : V ∈ U) : V.IsValid I := by
  have aux : ∀ prev P L, IsFeasibleAux I prev P L → ∀ W ∈ L, W.IsValid I := by
    intro prev P L
    induction L generalizing prev P with
    | nil => intro _ _ hW; cases hW
    | cons X rest ih =>
      rintro ⟨hX, _, hrest⟩ W hW
      rcases List.mem_cons.mp hW with rfl | hW'
      · exact hX
      · exact ih X (ptf I P prev X) hrest W hW'
  exact aux I.originRide I.P₀ U hU V hV

public theorem isFeasible_powerAt_nonneg {I : Instance} {U : List Ride} (hU : IsFeasible I U) :
    0 ≤ powerAt I U := by
  cases h : U.reverse with
  | nil =>
    have hnil : U = [] := List.reverse_eq_nil_iff.mp h
    subst hnil
    simpa using I.hP₀_nonneg
  | cons V revPref =>
    have hUeq : U = revPref.reverse ++ [V] := by
      simpa using congrArg List.reverse h
    rw [hUeq] at hU ⊢
    rw [isFeasible_append_singleton_iff] at hU
    rw [powerAt_append_singleton]
    exact hU.2.2.2

public theorem isFeasible_prefix {I : Instance} {U₁ U₂ : List Ride}
    (h : IsFeasible I (U₁ ++ U₂)) : IsFeasible I U₁ :=
  ((isFeasibleAux_append I I.originRide I.P₀ U₁ U₂).mp h).1

public theorem isFeasible_take {I : Instance} {U : List Ride} (h : IsFeasible I U) (k : ℕ) :
    IsFeasible I (U.take k) := by
  have hsplit : U.take k ++ U.drop k = U := List.take_append_drop k U
  rw [← hsplit] at h
  exact isFeasible_prefix h

public theorem isFeasible_iff_aux (I : Instance) (U : List Ride) :
    IsFeasible I U ↔ IsFeasibleAux I I.originRide I.P₀ U :=
  Iff.rfl

public theorem isFeasibleAux_cons_iff (I : Instance) (prev : Ride) (P : ℝ) (V : Ride)
    (rest : List Ride) :
    IsFeasibleAux I prev P (V :: rest) ↔
      V.IsValid I ∧ stepCompat I P prev V ∧ IsFeasibleAux I V (ptf I P prev V) rest :=
  Iff.rfl

public theorem isFeasible_append_iff (I : Instance) (U₁ U₂ : List Ride) :
    IsFeasible I (U₁ ++ U₂) ↔
      IsFeasible I U₁ ∧ IsFeasibleAux I (lastRide I U₁) (powerAt I U₁) U₂ := by
  simpa [IsFeasible, lastRide, powerAt] using isFeasibleAux_append I I.originRide I.P₀ U₁ U₂

public theorem isFeasibleFor_nil (I : Instance) (S : List Ride) : IsFeasibleFor I S [] :=
  ⟨isFeasible_nil I, List.nil_subperm⟩

/-! ### Arrival Time and Proposition 1 (`\label{objinlimittransfer}`, `main.tex:181-198`) -/

/-- Power remaining to the UAV upon leaving ride `V` (`\tilde{P}(V)` in `main.tex:328`). -/
public noncomputable def powerOnExit (I : Instance) (V : Ride) (P : ℝ) : ℝ :=
  P + V.duration * I.α

/-- Arrival time `ξ(U)` at destination `A` (Eq. (8), `main.tex:185-186`). -/
public noncomputable def arrivalTime (I : Instance) (U : List Ride) : ℝ :=
  max (flyingDist I U * (I.β / (I.α * I.v₀)) - I.P₀ / I.α)
    ((lastRide I U).endTime + (I.a - (lastRide I U).d) / I.v₀)

/-- Arrival time computed solely from the last ride `V` and arrival power `P` at `V.t`
(Eq. (9), `main.tex:197`, with recharging rate `α` on `V.duration` per `main.tex:328`). -/
public noncomputable def arrivalTimeFromLast (I : Instance) (V : Ride) (P : ℝ) : ℝ :=
  V.endTime + (I.a - V.d) / I.v₀ +
    max ((I.a - V.d) / I.v₀ * (I.β - I.α) - powerOnExit I V P) 0 / I.α

/-- Literal printed expression of Eq. (9) (`main.tex:197`), which omits the factor `α` on
`(d - o) / v` inside `max`. -/
public noncomputable def arrivalTimeFromLastLiteralEq9 (I : Instance) (V : Ride) (P : ℝ) : ℝ :=
  V.endTime + (I.a - V.d) / I.v₀ +
    max ((I.a - V.d) / I.v₀ * (I.β - I.α) - (P + V.duration)) 0 / I.α

/-- `arrivalTimeFromLast` is antitone in the remaining power `P`. -/
@[gcongr]
public theorem arrivalTimeFromLast_anti {I : Instance} {V : Ride} {P P' : ℝ} (h : P ≤ P') :
    arrivalTimeFromLast I V P' ≤ arrivalTimeFromLast I V P := by
  simp only [arrivalTimeFromLast, powerOnExit]
  have h1 : (I.a - V.d) / I.v₀ * (I.β - I.α) - (P' + V.duration * I.α) ≤
      (I.a - V.d) / I.v₀ * (I.β - I.α) - (P + V.duration * I.α) := by linarith
  have h2 : max ((I.a - V.d) / I.v₀ * (I.β - I.α) - (P' + V.duration * I.α)) 0 ≤
      max ((I.a - V.d) / I.v₀ * (I.β - I.α) - (P + V.duration * I.α)) 0 :=
    max_le_max_right 0 h1
  have h3 := div_le_div_of_nonneg_right h2 (le_of_lt I.hα)
  linarith

/-- Proposition 1 (`\label{objinlimittransfer}`, `main.tex:181-189`) and Eq. (9) equivalence:
for every ride sequence `U`, the physical arrival time from the last ride (including any
post-ride stop-and-recharge duration) equals the closed-form maximum `arrivalTime I U`. -/
public theorem arrivalTime_eq_fromLast (I : Instance) (U : List Ride) :
    arrivalTime I U = arrivalTimeFromLast I (lastRide I U) (powerAt I U) := by
  simp only [arrivalTime, arrivalTimeFromLast, powerOnExit, Ride.endTime, flyingDist]
  rw [powerAt_eq I U]
  set V := lastRide I U
  set pf := prefixFlyDist I U
  set gap := (I.a - V.d) / I.v₀ * (I.β - I.α) -
    (I.P₀ + V.t * I.α - pf * I.β / I.v₀ + V.duration * I.α)
  have hα : I.α ≠ 0 := ne_of_gt I.hα
  have hv₀ : I.v₀ ≠ 0 := ne_of_gt I.hv₀
  have hkey :
      V.t + V.duration + (I.a - V.d) / I.v₀ + gap / I.α =
        (pf + (I.a - V.d)) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α := by
    simp only [gap]
    field_simp [hα, hv₀]
    ring
  by_cases hgap : 0 ≤ gap
  · rw [max_eq_left hgap, hkey]
    have hdiv : 0 ≤ gap / I.α := div_nonneg hgap (le_of_lt I.hα)
    exact max_eq_left (by linarith)
  · push Not at hgap
    rw [max_eq_right (le_of_lt hgap), zero_div, add_zero]
    have hdiv : gap / I.α < 0 := div_neg_of_neg_of_pos hgap I.hα
    exact max_eq_right (by linarith)

/-- For the empty ride sequence `[]`, `arrivalTime I [] = ξ(∅)`. -/
@[simp]
public theorem arrivalTime_nil (I : Instance) :
    arrivalTime I [] = I.noRideArrivalTime := by
  simp only [arrivalTime, flyingDist_nil, lastRide_nil, Instance.originRide_endTime,
    Instance.originRide_d, sub_zero, zero_add]
  have h1 : I.a * (I.β / (I.α * I.v₀)) - I.P₀ / I.α = I.noRideArrivalTime := by
    rw [I.noRideArrivalTime_eq_mul, Instance.moveUnitTime]
  rw [h1]
  exact max_eq_left (le_of_lt I.noRideArrivalTime_gt_fly)

public theorem arrivalTime_eq_max (I : Instance) (U : List Ride) :
    arrivalTime I U =
      max (flyingDist I U * (I.β / (I.α * I.v₀)) - I.P₀ / I.α)
        ((lastRide I U).endTime + (I.a - (lastRide I U).d) / I.v₀) := by
  simp [arrivalTime]

public theorem powerOnExit_eq (I : Instance) (V : Ride) (P : ℝ) :
    powerOnExit I V P = P + V.duration * I.α := by
  simp [powerOnExit]

public theorem arrivalTimeFromLast_eq (I : Instance) (V : Ride) (P : ℝ) :
    arrivalTimeFromLast I V P =
      V.endTime + (I.a - V.d) / I.v₀ +
        max ((I.a - V.d) / I.v₀ * (I.β - I.α) - powerOnExit I V P) 0 / I.α := by
  simp [arrivalTimeFromLast]

public theorem noRideArrivalTime_eq (I : Instance) :
    I.noRideArrivalTime = I.β / I.α * (I.a / I.v₀) - I.P₀ / I.α := by
  simp [Instance.noRideArrivalTime]

public theorem minRechargeTime_eq (I : Instance) :
    I.minRechargeTime = (I.β - I.α) / I.α * (I.a / I.v₀) - I.P₀ / I.α := by
  simp [Instance.minRechargeTime]

public theorem initFlyTime_eq (I : Instance) :
    I.initFlyTime = I.P₀ / (I.β - I.α) := by
  simp [Instance.initFlyTime]

public theorem initFlyDist_eq_div (I : Instance) :
    I.initFlyDist = I.P₀ * I.v₀ / (I.β - I.α) := by
  simp [Instance.initFlyDist]

public theorem moveUnitTime_eq (I : Instance) :
    I.moveUnitTime = I.β / (I.α * I.v₀) := by
  simp [Instance.moveUnitTime]

public theorem minSavedLength_eq (I : Instance) (v : ℝ) :
    I.minSavedLength v =
      (I.a * I.β - I.a * I.α - I.P₀ * I.v₀) * v / (I.v₀ * I.α - v * I.α + v * I.β) := by
  simp [Instance.minSavedLength]

public theorem minSavedLengthAfter_eq (I : Instance) (v T : ℝ) :
    I.minSavedLengthAfter v T =
      max ((I.a * I.β - I.a * I.α - I.P₀ * I.v₀ - I.v₀ * T * I.α) * v /
        (I.v₀ * I.α - v * I.α + v * I.β)) 0 := by
  simp [Instance.minSavedLengthAfter]

public theorem arrivalTime_singleton (I : Instance) {V : Ride} (ho : 0 ≤ V.o) :
    arrivalTime I [V] =
      max ((V.o + (I.a - V.d)) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α)
        (V.t + (V.d - V.o) / V.v + (I.a - V.d) / I.v₀) := by
  rw [arrivalTime_eq_max, flyingDist_singleton I ho, lastRide_singleton, Ride.endTime_eq]

public theorem arrivalTime_pair (I : Instance) {V₁ V₂ : Ride} (ho : 0 ≤ V₁.o) :
    arrivalTime I [V₁, V₂] =
      max ((V₁.o + |V₂.o - V₁.d| + (I.a - V₂.d)) * (I.β / (I.α * I.v₀)) - I.P₀ / I.α)
        (V₂.t + (V₂.d - V₂.o) / V₂.v + (I.a - V₂.d) / I.v₀) := by
  rw [arrivalTime_eq_max]
  have hlast : lastRide I [V₁, V₂] = V₂ := by simp [lastRide]
  have hfd : flyingDist I [V₁, V₂] = V₁.o + |V₂.o - V₁.d| + (I.a - V₂.d) := by
    simp [flyingDist, prefixFlyDist, prefixFlyDistAux, hlast, abs_of_nonneg ho]
  rw [hfd, hlast, Ride.endTime_eq]

/-- `arrivalTimeFromLast` at the virtual origin `(originRide, P₀)` equals `ξ(∅)`. -/
public theorem arrivalTimeFromLast_origin (I : Instance) :
    arrivalTimeFromLast I I.originRide I.P₀ = I.noRideArrivalTime := by
  simpa using (arrivalTime_eq_fromLast I []).symm.trans (arrivalTime_nil I)

/-- Total ride length `∑ (d_i - o_i)` saved by the rides in `U`. -/
public def totalRideLength (U : List Ride) : ℝ :=
  (U.map Ride.length).sum

/-- Total time `∑ (d_i - o_i) / v_i` spent riding trucks in `U`. -/
public noncomputable def totalRideTime (U : List Ride) : ℝ :=
  (U.map Ride.duration).sum

/-- Total waiting (stop-and-recharge) time of sequence `U`, defined as the arrival time minus
ride time and flying time (`arrivalTime I U - totalRideTime U - flyingDist I U / I.v₀`). -/
public noncomputable def totalWaitTime (I : Instance) (U : List Ride) : ℝ :=
  arrivalTime I U - totalRideTime U - flyingDist I U / I.v₀

@[simp]
public theorem totalRideLength_nil : totalRideLength [] = 0 := by
  simp [totalRideLength]

@[simp]
public theorem totalRideTime_nil : totalRideTime [] = 0 := by
  simp [totalRideTime]

public theorem totalRideLength_cons (V : Ride) (rest : List Ride) :
    totalRideLength (V :: rest) = V.length + totalRideLength rest := by
  simp [totalRideLength]

public theorem totalRideTime_cons (V : Ride) (rest : List Ride) :
    totalRideTime (V :: rest) = V.duration + totalRideTime rest := by
  simp [totalRideTime]

public theorem totalRideLength_append (U₁ U₂ : List Ride) :
    totalRideLength (U₁ ++ U₂) = totalRideLength U₁ + totalRideLength U₂ := by
  simp [totalRideLength]

public theorem totalRideTime_append (U₁ U₂ : List Ride) :
    totalRideTime (U₁ ++ U₂) = totalRideTime U₁ + totalRideTime U₂ := by
  simp [totalRideTime]

public theorem prefixFlyDistAux_nonneg (prev : Ride) (U : List Ride) :
    0 ≤ prefixFlyDistAux prev U := by
  induction U generalizing prev with
  | nil => exact le_rfl
  | cons V rest ih =>
    simp only [prefixFlyDistAux]
    exact add_nonneg (abs_nonneg _) (ih V)

public theorem flyingDist_nonneg {I : Instance} {U : List Ride} (hU : IsFeasible I U) :
    0 ≤ flyingDist I U := by
  simp only [flyingDist, prefixFlyDist]
  have h1 : 0 ≤ prefixFlyDistAux I.originRide U := prefixFlyDistAux_nonneg _ _
  have h2 : (lastRide I U).d ≤ I.a := by
    cases U with
    | nil =>
      simp only [lastRide_nil, Instance.originRide_d]
      exact le_of_lt I.ha
    | cons V rest =>
      have hmem : lastRide I (V :: rest) ∈ V :: rest := getLastD_mem_cons V rest I.originRide
      exact (isFeasible_mem_isValid hU hmem).hda
  linarith

public theorem totalRideLength_nonneg {I : Instance} {U : List Ride} (hU : IsFeasible I U) :
    0 ≤ totalRideLength U := by
  have aux : ∀ L : List Ride, (∀ V ∈ L, V.IsValid I) → 0 ≤ totalRideLength L := by
    intro L hL
    induction L with
    | nil => simp
    | cons V rest ih =>
      rw [totalRideLength_cons]
      exact add_nonneg (Ride.length_nonneg (hL V List.mem_cons_self))
        (ih fun W hW ↦ hL W (List.mem_cons_of_mem _ hW))
  exact aux U (fun V hV ↦ isFeasible_mem_isValid hU hV)

public theorem totalRideTime_nonneg {I : Instance} {U : List Ride} (hU : IsFeasible I U) :
    0 ≤ totalRideTime U := by
  have aux : ∀ L : List Ride, (∀ V ∈ L, V.IsValid I) → 0 ≤ totalRideTime L := by
    intro L hL
    induction L with
    | nil => simp
    | cons V rest ih =>
      rw [totalRideTime_cons]
      exact add_nonneg (Ride.duration_nonneg (hL V List.mem_cons_self))
        (ih fun W hW ↦ hL W (List.mem_cons_of_mem _ hW))
  exact aux U (fun V hV ↦ isFeasible_mem_isValid hU hV)

/-- Triangle-inequality distance bound: flying distance plus ride length covers at least `a`. -/
public theorem a_le_flyingDist_add_totalRideLength (I : Instance) (U : List Ride) :
    I.a ≤ flyingDist I U + totalRideLength U := by
  have aux : ∀ (prev : Ride) (L : List Ride),
      (L.getLastD prev).d ≤ prev.d + prefixFlyDistAux prev L + totalRideLength L := by
    intro prev L
    induction L generalizing prev with
    | nil => simp [prefixFlyDistAux, totalRideLength]
    | cons V rest ih =>
      have hstep : V.d ≤ prev.d + |V.o - prev.d| + V.length := by
        simp only [Ride.length]
        have h1 : V.o - prev.d ≤ |V.o - prev.d| := le_abs_self _
        linarith
      have hrec := ih V
      rw [getLastD_cons_eq, prefixFlyDistAux, totalRideLength_cons]
      linarith
  have h := aux I.originRide U
  simp only [flyingDist, prefixFlyDist, lastRide, Instance.originRide_d, zero_add] at h ⊢
  linarith

/-- Time-compatibility lower bound on the last ride's exit time. -/
public theorem prefixFlyDist_div_add_totalRideTime_le_endTime {I : Instance} {U : List Ride}
    (hU : IsFeasible I U) :
    prefixFlyDist I U / I.v₀ + totalRideTime U ≤ (lastRide I U).endTime := by
  have aux : ∀ (prev : Ride) (P : ℝ) (L : List Ride), IsFeasibleAux I prev P L →
      prev.endTime + prefixFlyDistAux prev L / I.v₀ + totalRideTime L ≤
        (L.getLastD prev).endTime := by
    intro prev P L hL
    induction L generalizing prev P with
    | nil => simp [prefixFlyDistAux, totalRideTime]
    | cons V rest ih =>
      rcases hL with ⟨_, ⟨htc, _⟩, hrest⟩
      have hrec := ih V (ptf I P prev V) hrest
      have hstep : prev.endTime + |V.o - prev.d| / I.v₀ + V.duration ≤ V.endTime := by
        simp only [Ride.endTime, Ride.duration, timeCompat] at htc ⊢
        linarith
      rw [getLastD_cons_eq, prefixFlyDistAux, add_div, totalRideTime_cons]
      linarith
  have h := aux I.originRide I.P₀ U hU
  simp only [prefixFlyDist, lastRide, Instance.originRide_endTime, zero_add] at h ⊢
  exact h

/-- For any feasible ride sequence, total waiting time is nonnegative. -/
public theorem totalWaitTime_nonneg {I : Instance} {U : List Ride} (hU : IsFeasible I U) :
    0 ≤ totalWaitTime I U := by
  have h1 := prefixFlyDist_div_add_totalRideTime_le_endTime hU
  have h2 : (lastRide I U).endTime + (I.a - (lastRide I U).d) / I.v₀ ≤ arrivalTime I U :=
    le_max_right _ _
  simp only [totalWaitTime, flyingDist, add_div]
  linarith

/-- Decomposition `arrivalTime = totalWaitTime + totalRideTime + flyingDist / v₀`. -/
public theorem arrivalTime_eq_wait_add_ride_add_fly (I : Instance) (U : List Ride) :
    arrivalTime I U = totalWaitTime I U + totalRideTime U + flyingDist I U / I.v₀ := by
  simp only [totalWaitTime]
  ring

/-- Every feasible sequence has strictly positive arrival time. -/
public theorem arrivalTime_pos {I : Instance} {U : List Ride} (hU : IsFeasible I U) :
    0 < arrivalTime I U := by
  have hw := totalWaitTime_nonneg hU
  have hdecomp := arrivalTime_eq_wait_add_ride_add_fly I U
  have hdist := a_le_flyingDist_add_totalRideLength I U
  by_cases hf : 0 < flyingDist I U
  · have hrt := totalRideTime_nonneg hU
    have hfd : 0 < flyingDist I U / I.v₀ := div_pos hf I.hv₀
    linarith
  · push Not at hf
    have hrl : 0 < totalRideLength U := by linarith [I.ha]
    have hrt_pos : 0 < totalRideTime U := by
      have aux : ∀ L : List Ride, (∀ V ∈ L, V.IsValid I) →
          0 < totalRideLength L → 0 < totalRideTime L := by
        intro L hL hpos
        induction L with
        | nil => simp [totalRideLength] at hpos
        | cons V rest ih =>
          rw [totalRideLength_cons] at hpos
          rw [totalRideTime_cons]
          have hV := hL V List.mem_cons_self
          have hrest_v : ∀ W ∈ rest, W.IsValid I := fun W hW ↦ hL W (List.mem_cons_of_mem _ hW)
          by_cases hVl : 0 < V.length
          · have hVd : 0 < V.duration := div_pos hVl hV.hv
            have hrt_r : 0 ≤ totalRideTime rest := by
              clear ih hpos hVl hVd hL hV
              induction rest with
              | nil => simp
              | cons X xs ihr =>
                rw [totalRideTime_cons]
                exact add_nonneg (Ride.duration_nonneg (hrest_v X List.mem_cons_self))
                  (ihr fun W hW ↦ hrest_v W (List.mem_cons_of_mem X hW))
            linarith
          · push Not at hVl
            have hrl_r : 0 < totalRideLength rest := by linarith [Ride.length_nonneg hV]
            have hVd : 0 ≤ V.duration := Ride.duration_nonneg hV
            linarith [ih hrest_v hrl_r]
      exact aux U (fun V hV ↦ isFeasible_mem_isValid hU hV) hrl
    have hfd : 0 ≤ flyingDist I U / I.v₀ := div_nonneg (flyingDist_nonneg hU) (le_of_lt I.hv₀)
    linarith

/-- Witness for `## Formalization Notes`: the literal printed expression of Eq. (9)
(`main.tex:197`, omitting the recharging-rate factor `α` on `(d - o) / v`) disagrees with
Eq. (8) (`main.tex:185`) when `α ≠ 1` and `d > o`. -/
public theorem eq9_literal_ne_arrivalTime :
    ∃ (I : Instance) (V : Ride), IsFeasible I [V] ∧
      arrivalTimeFromLastLiteralEq9 I V (powerAt I [V]) ≠ arrivalTime I [V] := by
  let I : Instance := {
    a := 10
    v₀ := 1
    α := 2
    β := 10
    P₀ := 0
    ha := by norm_num
    hv₀ := by norm_num
    hα := by norm_num
    hαβ := by norm_num
    hP₀_nonneg := by norm_num
    hP₀_lt := by norm_num
  }
  let V : Ride := ⟨0, 0, 0, 2, 1⟩
  refine ⟨I, V, ?_, ?_⟩
  · rw [isFeasible_singleton_iff]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by norm_num, by norm_num⟩
  · simp [I, V, arrivalTimeFromLastLiteralEq9, arrivalTime, powerAt, powerAtAux, ptf,
      Ride.endTime, Ride.duration, flyingDist, prefixFlyDist, prefixFlyDistAux, lastRide]
    norm_num

/-! ### Definitions 1 and 2: Adjacent and Sequentially-Taken Rides (`main.tex:201-208`) -/

/-- `V_j` is the prior adjacent ride to `V_i` in `U` (Definition 1, `main.tex:201-205`):
`V_j ∈ U`, `o_j < o_i`, and no ride in `U` has origin strictly between `o_j` and `o_i`. -/
public def IsPriorAdjacent (U : List Ride) (V_j V_i : Ride) : Prop :=
  V_j ∈ U ∧ V_i ∈ U ∧ V_j.o < V_i.o ∧ ∀ V_x ∈ U, V_x.o < V_i.o → V_x.o ≤ V_j.o

/-- `V_j` is the following adjacent ride to `V_i` in `U` (Definition 1, `main.tex:201-205`):
`V_j ∈ U`, `o_i < o_j`, and no ride in `U` has origin strictly between `o_i` and `o_j`. -/
public def IsFollowingAdjacent (U : List Ride) (V_i V_j : Ride) : Prop :=
  V_i ∈ U ∧ V_j ∈ U ∧ V_i.o < V_j.o ∧ ∀ V_x ∈ U, V_i.o < V_x.o → V_j.o ≤ V_x.o

/-- Two rides `V_i` and `V_j` in `U` are adjacent (Definition 1, `main.tex:201-205`). -/
public def IsAdjacent (U : List Ride) (V_i V_j : Ride) : Prop :=
  IsPriorAdjacent U V_j V_i ∨ IsFollowingAdjacent U V_i V_j

/-- `V_i` (prior) and `V_j` (following) are sequentially-taken in the ride sequence `U`
(Definition 2, `main.tex:206-208`): they appear consecutively as adjacent entries of `U`. -/
public def IsSequentiallyTaken (U : List Ride) (V_i V_j : Ride) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < U.length), U[k] = V_i ∧ U[k + 1] = V_j

/-- In a sequence with strictly increasing origins, `V_i` is prior-adjacent to `V_j` iff
`V_i` and `V_j` are sequentially-taken. -/
public theorem isPriorAdjacent_iff_isSequentiallyTaken_of_pairwise_lt {U : List Ride}
    (hinc : U.Pairwise (fun V₁ V₂ ↦ V₁.o < V₂.o)) {V_i V_j : Ride} :
    IsPriorAdjacent U V_i V_j ↔ IsSequentiallyTaken U V_i V_j := by
  have hlt : ∀ {p q : ℕ} (hp : p < U.length) (hq : q < U.length),
      p < q → U[p].o < U[q].o := fun hp hq hpq ↦
    List.pairwise_iff_getElem.mp hinc _ _ hp hq hpq
  constructor
  · rintro ⟨hi, hj, hij, hmax⟩
    rcases List.getElem_of_mem hi with ⟨p, hp, rfl⟩
    rcases List.getElem_of_mem hj with ⟨q, hq, rfl⟩
    have hpq : p < q := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hqp | rfl
      · exact not_lt_of_gt (hlt hq hp hqp) hij
      · exact lt_irrefl _ hij
    have hq_eq : p + 1 = q := by
      by_contra hne
      have hp1q : p + 1 < q := lt_of_le_of_ne hpq hne
      have hp1 : p + 1 < U.length := lt_trans hp1q hq
      have h1 : U[p].o < U[p + 1].o := hlt hp hp1 (Nat.lt_succ_self p)
      have h2 : U[p + 1].o < U[q].o := hlt hp1 hq hp1q
      have h3 : U[p + 1].o ≤ U[p].o := hmax U[p + 1] (List.getElem_mem hp1) h2
      linarith
    exact ⟨p, hq_eq ▸ hq, rfl, by subst hq_eq; rfl⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    have hk0 : k < U.length := Nat.lt_of_succ_lt hk
    refine ⟨List.getElem_mem hk0, List.getElem_mem hk, hlt hk0 hk (Nat.lt_succ_self k), ?_⟩
    intro V_x hx hxo
    rcases List.getElem_of_mem hx with ⟨m, hm, rfl⟩
    have hmk : m ≤ k := by
      by_contra hgt
      push Not at hgt
      have hge : k + 1 ≤ m := hgt
      rcases lt_or_eq_of_le hge with hlt' | rfl
      · exact not_lt_of_gt (hlt hk hm hlt') hxo
      · exact lt_irrefl _ hxo
    rcases lt_or_eq_of_le hmk with hlt' | rfl
    · exact le_of_lt (hlt hm hk0 hlt')
    · exact le_rfl

end Papers.arxiv_2108_09606
