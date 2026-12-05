module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Yashina, A. G. Tatashev, M. J.
   Fomina, "Discrete two-contour system with co-directional movement", arXiv:2104.09544,
   https://arxiv.org/abs/2104.09544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_09544.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limit Cycles, Average Cluster Velocities, Lemma 1, and Lemma 3

This module proves the foundational cycle and velocity properties of the discrete two-contour
system (`arXiv:2104.09544`, Sections 3–4), together with Lemma 1 (impossibility of free movement
when `l₁ + l₂ > n`) and Lemma 3 (exact characterization of collapse states).

## Main declarations

- `Papers.«arxiv-2104.09544».exists_limitCycle`,
  `Papers.«arxiv-2104.09544».isLimitCycle_iff_isPeriodicPt`,
  `Papers.«arxiv-2104.09544».minimalPeriod_eq_of_isLimitCycle`: Eventual periodicity from any
  initial state, equivalence with `Function.IsPeriodicPt`, and minimal period characterization.
- `Papers.«arxiv-2104.09544».tendsto_avgVelocity1_of_isLimitCycle`,
  `Papers.«arxiv-2104.09544».tendsto_avgVelocity2_of_isLimitCycle`,
  `Papers.«arxiv-2104.09544».exists_avgVelocity_of_traj`: Convergence of `Hᵢ(t) / t` to `Aᵢ / T`
  on any limit cycle of period `T`, and unconditional existence of average velocities.
- `Papers.«arxiv-2104.09544».tendsto_avgVelocity_of_inFreeMovementFrom`,
  `Papers.«arxiv-2104.09544».tendsto_avgVelocity_of_resultsInFreeMovement`,
  `Papers.«arxiv-2104.09544».tendsto_avgVelocity_of_inCollapseFrom`,
  `Papers.«arxiv-2104.09544».tendsto_avgVelocity_of_resultsInCollapse`: Average velocities `vᵢ = 1`
  in free movement and `vᵢ = 0` in collapse.
- `Papers.«arxiv-2104.09544».lemma1_not_free_movement_of_add_gt`: Lemma 1 (`l₁ + l₂ > n` rules out
  free movement).
- `Papers.«arxiv-2104.09544».isCollapseState_iff`,
  `Papers.«arxiv-2104.09544».lemma3_exists_isCollapseState_iff`,
  `Papers.«arxiv-2104.09544».lemma3_exists_resultsInCollapse_iff`,
  `Papers.«arxiv-2104.09544».lemma3_exists_isCollapseState_of_gt_sub`: Exact characterization of
  collapse states and collapse trajectories (`d < l₁ ∧ n - d < l₂`), plus sufficiency of the
  source paper's condition `n - d < l₁`.

## Source correspondence

- Section 3 (`archiv-2-CM.tex:72-84`): eventual periodicity, Equation (1)
  `v_i = lim H_i(t)/t = A_i/T`, and zero velocity under collapse.
- Section 4, Lemma 1 (`archiv-2-CM.tex:89-93`): impossibility of free movement when `l₁ + l₂ > n`.
- Section 4, Lemma 3 (`archiv-2-CM.tex:99-104`): criterion for existence of collapse states.

## Formalization notes

Lemma 3 in `archiv-2-CM.tex:99-102` states `l₁ > n - d` as both necessary and sufficient for
collapse and writes `(0, d)` and `(d, 0)` for the collapse states. The exact necessary and
sufficient condition is `d < l₁ ∧ n - d < l₂`, and the collapse states are `(d - 1, -1)` (and
`(-1, d - 1)` when additionally `n - d < l₁`; see `## Formalization Notes` in
`Papers/arxiv-2104.09544/README.md`).
-/

namespace Papers.arxiv_2104_09544

public section

open Filter Topology

/-! ### Finite-state eventual periodicity -/

/-- Because the state space `ZMod n × ZMod n` has cardinality `n ^ 2`, every trajectory enters a
limit cycle of positive period `T ≤ n ^ 2` by time `t₀ ≤ n ^ 2`. -/
theorem exists_limitCycle {n : ℕ} (hn : 0 < n) (d l₁ l₂ : ℕ) (x₀ : State n) :
    ∃ t₀ T : ℕ, t₀ + T ≤ n ^ 2 ∧ IsLimitCycle d l₁ l₂ x₀ t₀ T := by
  have : NeZero n := ⟨by omega⟩
  let s : Finset ℕ := Finset.range (n ^ 2 + 1)
  have hcard : Fintype.card (State n) < s.card := by
    rw [Fintype.card_prod, ZMod.card, Finset.card_range]
    nlinarith
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun k _ ↦ Finset.mem_univ (traj d l₁ l₂ x₀ k))
  rw [Finset.mem_range] at ha hb
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b - a, by omega, (isLimitCycle_iff d l₁ l₂ x₀ a (b - a)).mpr ⟨by omega, ?_⟩⟩
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hstep : traj d l₁ l₂ x₀ (a + (b - a)) = traj d l₁ l₂ x₀ a := by
      rw [Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    calc
      traj d l₁ l₂ x₀ (a + k + (b - a)) =
          traj d l₁ l₂ (traj d l₁ l₂ x₀ (a + (b - a))) k := by
            rw [Nat.add_right_comm, traj_add]
      _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ a) k := by rw [hstep]
      _ = traj d l₁ l₂ x₀ (a + k) := (traj_add d l₁ l₂ x₀ a k).symm
  · refine ⟨b, a - b, by omega, (isLimitCycle_iff d l₁ l₂ x₀ b (a - b)).mpr ⟨by omega, ?_⟩⟩
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hstep : traj d l₁ l₂ x₀ (b + (a - b)) = traj d l₁ l₂ x₀ b := by
      rw [Nat.add_sub_of_le (le_of_lt hgt)]
      exact heq
    calc
      traj d l₁ l₂ x₀ (b + k + (a - b)) =
          traj d l₁ l₂ (traj d l₁ l₂ x₀ (b + (a - b))) k := by
            rw [Nat.add_right_comm, traj_add]
      _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ b) k := by rw [hstep]
      _ = traj d l₁ l₂ x₀ (b + k) := (traj_add d l₁ l₂ x₀ b k).symm

/-- `IsLimitCycle d l₁ l₂ x₀ t₀ T` holds if and only if `0 < T` and `traj d l₁ l₂ x₀ t₀` is
a periodic point of `step d l₁ l₂` of period `T`. -/
theorem isLimitCycle_iff_isPeriodicPt {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t₀ T : ℕ) :
    IsLimitCycle d l₁ l₂ x₀ t₀ T ↔
      0 < T ∧ Function.IsPeriodicPt (step d l₁ l₂) T (traj d l₁ l₂ x₀ t₀) := by
  rw [isLimitCycle_iff]
  constructor
  · rintro ⟨hT, hper⟩
    refine ⟨hT, ?_⟩
    change (step d l₁ l₂)^[T] (traj d l₁ l₂ x₀ t₀) = traj d l₁ l₂ x₀ t₀
    rw [← traj_def, ← traj_add]
    exact hper t₀ le_rfl
  · rintro ⟨hT, hper⟩
    refine ⟨hT, ?_⟩
    have hstep : traj d l₁ l₂ x₀ (t₀ + T) = traj d l₁ l₂ x₀ t₀ := by
      rw [traj_add, traj_def]
      exact hper
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    calc
      traj d l₁ l₂ x₀ (t₀ + k + T) =
          traj d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + T)) k := by
            rw [Nat.add_right_comm, traj_add]
      _ = traj d l₁ l₂ (traj d l₁ l₂ x₀ t₀) k := by rw [hstep]
      _ = traj d l₁ l₂ x₀ (t₀ + k) := (traj_add d l₁ l₂ x₀ t₀ k).symm

/-- If `T` is the smallest positive period of the limit cycle starting at `traj d l₁ l₂ x₀ t₀`,
then `Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) = T`. -/
theorem minimalPeriod_eq_of_isLimitCycle {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ T : ℕ}
    (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T)
    (hmin : ∀ k, 0 < k → k < T → traj d l₁ l₂ (traj d l₁ l₂ x₀ t₀) k ≠ traj d l₁ l₂ x₀ t₀) :
    Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) = T := by
  obtain ⟨hT, hper⟩ := (isLimitCycle_iff_isPeriodicPt d l₁ l₂ x₀ t₀ T).mp hc
  have hle : Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) ≤ T :=
    hper.minimalPeriod_le hT
  have hpos : 0 < Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) :=
    hper.minimalPeriod_pos hT
  by_contra hne
  have hlt : Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀) < T := by omega
  have hfix :
      traj d l₁ l₂ (traj d l₁ l₂ x₀ t₀)
          (Function.minimalPeriod (step d l₁ l₂) (traj d l₁ l₂ x₀ t₀)) =
        traj d l₁ l₂ x₀ t₀ := by
    rw [traj_def]
    exact Function.iterate_minimalPeriod
  exact hmin _ hpos hlt hfix

/-! ### Cycle distance and average velocity limit (Equation 1) -/

lemma dist1_le {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    dist1 d l₁ l₂ x₀ t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [dist1_succ]
    split_ifs <;> omega

lemma dist2_le {n : ℕ} (d l₁ l₂ : ℕ) (x₀ : State n) (t : ℕ) :
    dist2 d l₁ l₂ x₀ t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [dist2_succ]
    split_ifs <;> omega

lemma traj_add_mul_period {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ T : ℕ}
    (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T) (q : ℕ) :
    traj d l₁ l₂ x₀ (t₀ + q * T) = traj d l₁ l₂ x₀ t₀ := by
  have hper_step := ((isLimitCycle_iff d l₁ l₂ x₀ t₀ T).mp hc).2
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper_step _ (Nat.le_add_right t₀ (q * T)), ih]

private lemma dist1_mul_period {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ T : ℕ}
    (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T) (q : ℕ) :
    dist1 d l₁ l₂ x₀ (t₀ + q * T) =
      dist1 d l₁ l₂ x₀ t₀ + q * dist1 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : t₀ + (q + 1) * T = (t₀ + q * T) + T := by ring
    rw [h1, dist1_add, ih, traj_add_mul_period hc]
    ring

private lemma dist2_mul_period {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ T : ℕ}
    (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T) (q : ℕ) :
    dist2 d l₁ l₂ x₀ (t₀ + q * T) =
      dist2 d l₁ l₂ x₀ t₀ + q * dist2 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : t₀ + (q + 1) * T = (t₀ + q * T) + T := by ring
    rw [h1, dist2_add, ih, traj_add_mul_period hc]
    ring

private lemma tendsto_quotient_of_periodic_bounds (t₀ T A : ℕ) (hT : 0 < T) (hA : A ≤ T)
    (f : ℕ → ℕ)
    (hbounds : ∀ t ≥ t₀,
      ((t - t₀) / T) * A ≤ f t ∧ f t ≤ t₀ + ((t - t₀) / T) * A + T) :
    Tendsto (fun t : ℕ ↦ (f t : ℝ) / (t : ℝ)) atTop (nhds ((A : ℝ) / (T : ℝ))) := by
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTr_ne : (T : ℝ) ≠ 0 := ne_of_gt hTr
  have hnat_top : Tendsto (fun t : ℕ ↦ (t : ℝ)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
      ⟨Nat.ceil b, fun k hk ↦ le_trans (Nat.le_ceil b) (Nat.cast_le.mpr hk)⟩
  let C : ℝ := (t₀ : ℝ) + 2 * (T : ℝ) + (A : ℝ)
  have hlower : Tendsto (fun t : ℕ ↦ (A : ℝ) / (T : ℝ) - C / (t : ℝ)) atTop
      (nhds ((A : ℝ) / (T : ℝ))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hnat_top)
  have hupper : Tendsto (fun t : ℕ ↦ (A : ℝ) / (T : ℝ) + C / (t : ℝ)) atTop
      (nhds ((A : ℝ) / (T : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnat_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (max (t₀ + T) 1)] with t ht
    have ht₀ : t₀ ≤ t := le_trans (by omega) ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hlo, _⟩ := hbounds t ht₀
    have hdiv : t - t₀ ≤ ((t - t₀) / T) * T + T := by
      have hdm := Nat.div_add_mod (t - t₀) T
      have hml := Nat.mod_lt (t - t₀) hT
      have hmc := Nat.mul_comm ((t - t₀) / T) T
      omega
    have hdivR : (t : ℝ) - (t₀ : ℝ) ≤ (((t - t₀) / T : ℕ) : ℝ) * (T : ℝ) + (T : ℝ) := by
      have hcast : ((t - t₀ : ℕ) : ℝ) = (t : ℝ) - (t₀ : ℝ) := Nat.cast_sub ht₀
      rw [← hcast]
      exact_mod_cast hdiv
    have hloR : (((t - t₀) / T : ℕ) : ℝ) * (A : ℝ) ≤ (f t : ℝ) := by exact_mod_cast hlo
    have hAR : (A : ℝ) ≤ (T : ℝ) := by exact_mod_cast hA
    have hq_nonneg : 0 ≤ (((t - t₀) / T : ℕ) : ℝ) := Nat.cast_nonneg _
    have ht₀_nonneg : 0 ≤ (t₀ : ℝ) := Nat.cast_nonneg _
    have hA_nonneg : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
    rw [div_sub_div _ _ hTr_ne (ne_of_gt ht_pos), div_le_div_iff₀ (mul_pos hTr ht_pos) ht_pos]
    by_contra hlt
    push Not at hlt
    rw [← mul_assoc] at hlt
    have hlt' : (f t : ℝ) * (T : ℝ) < (A : ℝ) * (t : ℝ) - (T : ℝ) * C :=
      lt_of_mul_lt_mul_right hlt (le_of_lt ht_pos)
    dsimp [C] at hlt'
    nlinarith
  · filter_upwards [eventually_ge_atTop (max (t₀ + T) 1)] with t ht
    have ht₀ : t₀ ≤ t := le_trans (by omega) ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨_, hhi⟩ := hbounds t ht₀
    have hdiv : ((t - t₀) / T) * T ≤ t := by
      have hdm := Nat.div_add_mod (t - t₀) T
      have hmc := Nat.mul_comm ((t - t₀) / T) T
      omega
    have hdivR : (((t - t₀) / T : ℕ) : ℝ) * (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast hdiv
    have hhiR : (f t : ℝ) ≤ (t₀ : ℝ) + (((t - t₀) / T : ℕ) : ℝ) * (A : ℝ) + (T : ℝ) := by
      exact_mod_cast hhi
    have hAR : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
    have ht₀_nonneg : 0 ≤ (t₀ : ℝ) := Nat.cast_nonneg _
    rw [div_add_div _ _ hTr_ne (ne_of_gt ht_pos), div_le_div_iff₀ ht_pos (mul_pos hTr ht_pos)]
    by_contra hlt
    push Not at hlt
    rw [← mul_assoc] at hlt
    have hlt' : (A : ℝ) * (t : ℝ) + (T : ℝ) * C < (f t : ℝ) * (T : ℝ) :=
      lt_of_mul_lt_mul_right hlt (le_of_lt ht_pos)
    dsimp [C] at hlt'
    nlinarith

/-- On any limit cycle of period `T` starting at `t₀`, the average velocity of cluster 1 exists
and equals `A₁ / T`, where `A₁` is the distance traveled by cluster 1 over one period. -/
theorem tendsto_avgVelocity1_of_isLimitCycle {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ T : ℕ}
    (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T) :
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((dist1 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T : ℝ) / (T : ℝ))) := by
  have hT := ((isLimitCycle_iff d l₁ l₂ x₀ t₀ T).mp hc).1
  refine tendsto_quotient_of_periodic_bounds t₀ T (dist1 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T) hT
    (dist1_le d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T) (dist1 d l₁ l₂ x₀) ?_
  intro t ht
  have ht_eq : t = (t₀ + ((t - t₀) / T) * T) + ((t - t₀) % T) := by
    have hdm := Nat.div_add_mod (t - t₀) T
    have hmc := Nat.mul_comm ((t - t₀) / T) T
    omega
  have h1 : dist1 d l₁ l₂ x₀ t =
      dist1 d l₁ l₂ x₀ t₀ + ((t - t₀) / T) * dist1 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T +
        dist1 d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + ((t - t₀) / T) * T)) ((t - t₀) % T) := by
    conv_lhs => rw [ht_eq]
    rw [dist1_add, dist1_mul_period hc]
  have hr_lt : (t - t₀) % T < T := Nat.mod_lt (t - t₀) hT
  have hrem := dist1_le d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + ((t - t₀) / T) * T)) ((t - t₀) % T)
  have hinit := dist1_le d l₁ l₂ x₀ t₀
  omega

/-- On any limit cycle of period `T` starting at `t₀`, the average velocity of cluster 2 exists
and equals `A₂ / T`, where `A₂` is the distance traveled by cluster 2 over one period. -/
theorem tendsto_avgVelocity2_of_isLimitCycle {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ T : ℕ}
    (hc : IsLimitCycle d l₁ l₂ x₀ t₀ T) :
    Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((dist2 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T : ℝ) / (T : ℝ))) := by
  have hT := ((isLimitCycle_iff d l₁ l₂ x₀ t₀ T).mp hc).1
  refine tendsto_quotient_of_periodic_bounds t₀ T (dist2 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T) hT
    (dist2_le d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T) (dist2 d l₁ l₂ x₀) ?_
  intro t ht
  have ht_eq : t = (t₀ + ((t - t₀) / T) * T) + ((t - t₀) % T) := by
    have hdm := Nat.div_add_mod (t - t₀) T
    have hmc := Nat.mul_comm ((t - t₀) / T) T
    omega
  have h2 : dist2 d l₁ l₂ x₀ t =
      dist2 d l₁ l₂ x₀ t₀ + ((t - t₀) / T) * dist2 d l₁ l₂ (traj d l₁ l₂ x₀ t₀) T +
        dist2 d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + ((t - t₀) / T) * T)) ((t - t₀) % T) := by
    conv_lhs => rw [ht_eq]
    rw [dist2_add, dist2_mul_period hc]
  have hr_lt : (t - t₀) % T < T := Nat.mod_lt (t - t₀) hT
  have hrem := dist2_le d l₁ l₂ (traj d l₁ l₂ x₀ (t₀ + ((t - t₀) / T) * T)) ((t - t₀) % T)
  have hinit := dist2_le d l₁ l₂ x₀ t₀
  omega

/-- In a state of free movement from `t₀`, both clusters have average velocity `1`. -/
theorem tendsto_avgVelocity_of_inFreeMovementFrom {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ : ℕ}
    (hfree : InFreeMovementFrom d l₁ l₂ x₀ t₀) :
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) := by
  have hfree' := (inFreeMovementFrom_iff d l₁ l₂ x₀ t₀).mp hfree
  have hd1 : ∀ k, dist1 d l₁ l₂ x₀ (t₀ + k) = dist1 d l₁ l₂ x₀ t₀ + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, dist1_succ, ih]
      split_ifs with hd
      · exact False.elim ((hfree' _ (Nat.le_add_right t₀ k)).1 hd)
      · omega
  have hd2 : ∀ k, dist2 d l₁ l₂ x₀ (t₀ + k) = dist2 d l₁ l₂ x₀ t₀ + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, dist2_succ, ih]
      split_ifs with hd
      · exact False.elim ((hfree' _ (Nat.le_add_right t₀ k)).2 hd)
      · omega
  have h1 : Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((1 : ℕ) / (1 : ℕ))) := by
    refine tendsto_quotient_of_periodic_bounds t₀ 1 1 Nat.zero_lt_one (le_refl 1)
      (dist1 d l₁ l₂ x₀) ?_
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hsub : t₀ + k - t₀ = k := Nat.add_sub_cancel_left t₀ k
    rw [hsub, Nat.div_one, Nat.mul_one, hd1 k]
    have hinit := dist1_le d l₁ l₂ x₀ t₀
    omega
  have h2 : Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((1 : ℕ) / (1 : ℕ))) := by
    refine tendsto_quotient_of_periodic_bounds t₀ 1 1 Nat.zero_lt_one (le_refl 1)
      (dist2 d l₁ l₂ x₀) ?_
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hsub : t₀ + k - t₀ = k := Nat.add_sub_cancel_left t₀ k
    rw [hsub, Nat.div_one, Nat.mul_one, hd2 k]
    have hinit := dist2_le d l₁ l₂ x₀ t₀
    omega
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- In a state of collapse from `t₀`, both clusters have average velocity `0`. -/
theorem tendsto_avgVelocity_of_inCollapseFrom {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ : ℕ}
    (hcol : InCollapseFrom d l₁ l₂ x₀ t₀) :
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) := by
  have hcol' := (inCollapseFrom_iff d l₁ l₂ x₀ t₀).mp hcol
  have hd1 : ∀ k, dist1 d l₁ l₂ x₀ (t₀ + k) = dist1 d l₁ l₂ x₀ t₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, dist1_succ, ih]
      split_ifs with hd
      · omega
      · exact False.elim (hd (hcol' _ (Nat.le_add_right t₀ k)).1)
  have hd2 : ∀ k, dist2 d l₁ l₂ x₀ (t₀ + k) = dist2 d l₁ l₂ x₀ t₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, dist2_succ, ih]
      split_ifs with hd
      · omega
      · exact False.elim (hd (hcol' _ (Nat.le_add_right t₀ k)).2)
  have h1 : Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((0 : ℕ) / (1 : ℕ))) := by
    refine tendsto_quotient_of_periodic_bounds t₀ 1 0 Nat.zero_lt_one (Nat.zero_le 1)
      (dist1 d l₁ l₂ x₀) ?_
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hsub : t₀ + k - t₀ = k := Nat.add_sub_cancel_left t₀ k
    rw [hsub, Nat.div_one, Nat.mul_zero, hd1 k]
    have hinit := dist1_le d l₁ l₂ x₀ t₀
    omega
  have h2 : Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop
      (nhds ((0 : ℕ) / (1 : ℕ))) := by
    refine tendsto_quotient_of_periodic_bounds t₀ 1 0 Nat.zero_lt_one (Nat.zero_le 1)
      (dist2 d l₁ l₂ x₀) ?_
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hsub : t₀ + k - t₀ = k := Nat.add_sub_cancel_left t₀ k
    rw [hsub, Nat.div_one, Nat.mul_zero, hd2 k]
    have hinit := dist2_le d l₁ l₂ x₀ t₀
    omega
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- From any initial state on a ring of `n > 0` cells, the average velocities `H₁(t) / t` and
`H₂(t) / t` exist as limits as `t → ∞`. -/
theorem exists_avgVelocity_of_traj {n : ℕ} (hn : 0 < n) (d l₁ l₂ : ℕ) (x₀ : State n) :
    ∃ v₁ v₂ : ℝ,
      Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v₁) ∧
        Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds v₂) := by
  obtain ⟨_, _, _, hc⟩ := exists_limitCycle hn d l₁ l₂ x₀
  exact ⟨_, _, tendsto_avgVelocity1_of_isLimitCycle hc, tendsto_avgVelocity2_of_isLimitCycle hc⟩

/-- Whenever a trajectory results in free movement, both clusters have average velocity `1`. -/
theorem tendsto_avgVelocity_of_resultsInFreeMovement {n d l₁ l₂ : ℕ} {x₀ : State n}
    (hfree : ResultsInFreeMovement d l₁ l₂ x₀) :
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 1) := by
  obtain ⟨_, ht₀⟩ := (resultsInFreeMovement_iff d l₁ l₂ x₀).mp hfree
  exact tendsto_avgVelocity_of_inFreeMovementFrom ht₀

/-- Whenever a trajectory results in collapse, both clusters have average velocity `0`. -/
theorem tendsto_avgVelocity_of_resultsInCollapse {n d l₁ l₂ : ℕ} {x₀ : State n}
    (hcol : ResultsInCollapse d l₁ l₂ x₀) :
    Tendsto (fun t : ℕ ↦ (dist1 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun t : ℕ ↦ (dist2 d l₁ l₂ x₀ t : ℝ) / (t : ℝ)) atTop (nhds 0) := by
  obtain ⟨_, ht₀⟩ := (resultsInCollapse_iff d l₁ l₂ x₀).mp hcol
  exact tendsto_avgVelocity_of_inCollapseFrom ht₀

/-! ### Lemma 1: Impossibility of free movement when `l₁ + l₂ > n` -/

private lemma traj_eq_add_of_inFreeMovementFrom {n d l₁ l₂ : ℕ} {x₀ : State n} {t₀ : ℕ}
    (hfree : InFreeMovementFrom d l₁ l₂ x₀ t₀) (k : ℕ) :
    traj d l₁ l₂ x₀ (t₀ + k) =
      ((traj d l₁ l₂ x₀ t₀).1 + (k : ZMod n), (traj d l₁ l₂ x₀ t₀).2 + (k : ZMod n)) := by
  have hfree' := (inFreeMovementFrom_iff d l₁ l₂ x₀ t₀).mp hfree
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hfree' (t₀ + k) (Nat.le_add_right t₀ k)
    rw [← Nat.add_assoc, traj_succ]
    ext
    · rw [step_fst_of_not_delayed1 hstep.1, ih]
      push_cast
      ring
    · rw [step_snd_of_not_delayed2 hstep.2, ih]
      push_cast
      ring

private lemma card_shift_lt {n : ℕ} [NeZero n] (a : ZMod n) {l : ℕ} (hl : l ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ (a + (k.1 : ZMod n) + 1).val < l).card = l := by
  have hbij : (Finset.univ.filter fun k : Fin n ↦ (a + (k.1 : ZMod n) + 1).val < l).card =
      (Finset.range l).card := by
    refine Finset.card_bij
      (fun k _ ↦ (a + (k.1 : ZMod n) + 1).val)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun k₁ _ k₂ _ hval ↦ ?_)
      (fun m hm ↦ ?_)
    · have heq : a + (k₁.1 : ZMod n) + 1 = a + (k₂.1 : ZMod n) + 1 := ZMod.val_injective n hval
      have hk : ((k₁.1 : ZMod n)) = ((k₂.1 : ZMod n)) := add_left_cancel (add_right_cancel heq)
      have hkval := congrArg ZMod.val hk
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2, ZMod.val_natCast, Nat.mod_eq_of_lt k₂.2] at hkval
      exact Fin.ext hkval
    · have hm_lt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hl
      let k₀ : Fin n := ⟨((m : ZMod n) - a - 1).val, ZMod.val_lt _⟩
      have hk₀ : a + (k₀.1 : ZMod n) + 1 = (m : ZMod n) := by
        simp only [k₀]
        rw [ZMod.natCast_zmod_val]
        ring
      refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hk₀, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
        exact Finset.mem_range.mp hm
      · rw [hk₀, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
  rw [hbij, Finset.card_range]

/-- **Lemma 1** (`archiv-2-CM.tex:89-93`): If `l₁ + l₂ > n`, then from any admissible initial
state `x₀`, the system cannot enter a state of free movement. -/
theorem lemma1_not_free_movement_of_add_gt {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n < l₁ + l₂) {x₀ : State n} (hx₀ : IsAdmissible d l₁ l₂ x₀) :
    ¬ResultsInFreeMovement d l₁ l₂ x₀ := by
  have hn := hp.two_le_n
  have : NeZero n := ⟨hp.n_pos.ne'⟩
  have hl₁ : l₁ ≤ n := le_of_lt (lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n)
  have hl₂ : l₂ ≤ n := le_of_lt hp.l₂_lt_n
  rw [resultsInFreeMovement_iff]
  rintro ⟨t₀, hfree⟩
  have hfree' := (inFreeMovementFrom_iff d l₁ l₂ x₀ t₀).mp hfree
  let y := traj d l₁ l₂ x₀ t₀
  let S₁ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (y.1 + (k.1 : ZMod n) + 1).val < l₁
  let S₂ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ (y.2 + (k.1 : ZMod n) + 1).val < l₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have hadm := isAdmissible_traj hp hx₀ (t₀ + k.1)
    have hstep := hfree' (t₀ + k.1) (Nat.le_add_right t₀ k.1)
    have htraj := traj_eq_add_of_inFreeMovementFrom hfree k.1
    rw [htraj] at hadm hstep
    simp only [isAdmissible_iff, delayed1_iff, delayed2_iff, atNode1_iff,
      occupiesNode1_iff] at hadm hstep
    rw [zmod_val_add_one_lt_iff hn] at hk₁ hk₂
    rcases hk₁ with ⟨_, ha1⟩ | ho1 <;> rcases hk₂ with ⟨_, ha2⟩ | ho2
    · exact hstep.2 (Or.inl ⟨ha2, Or.inr ha1⟩)
    · exact hstep.1 (Or.inl ⟨ha1, ho2⟩)
    · exact hstep.2 (Or.inl ⟨ha2, Or.inl ho1⟩)
    · exact hadm.1 ⟨ho1, ho2⟩
  have hcard1 : S₁.card = l₁ := card_shift_lt y.1 hl₁
  have hcard2 : S₂.card = l₂ := card_shift_lt y.2 hl₂
  have hunion : (S₁ ∪ S₂).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, Fintype.card_fin] at hunion
  omega

/-! ### Lemma 3: Exact characterization of collapse states -/

lemma zmod_val_d_sub_one {n d : ℕ} (hd1 : 0 < d) (hd2 : d < n) :
    ((d : ZMod n) - 1).val = d - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hcast : (d : ZMod n) - 1 = ((d - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma zmod_val_neg_one_sub_d {n d : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n) :
    ((-1 : ZMod n) - (d : ZMod n)).val = n - d - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hcast : (-1 : ZMod n) - (d : ZMod n) = ((n - d - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
    ring
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma occupiesNode1_d_sub_one_iff {n d l : ℕ} (hd1 : 0 < d) (hd2 : d < n) :
    occupiesNode1 l ((d : ZMod n) - 1) ↔ d < l := by
  simp only [occupiesNode1_iff, zmod_val_d_sub_one hd1 hd2]
  omega

lemma occupiesNode2_neg_one_iff {n d l : ℕ} (hn : 2 ≤ n) (hd1 : 0 < d) (hd2 : d < n) :
    occupiesNode2 d l (-1 : ZMod n) ↔ n - d < l := by
  simp only [occupiesNode2_iff, zmod_val_neg_one_sub_d hn hd1 hd2]
  omega

lemma not_occupiesNode1_neg_one {n l : ℕ} (hn : 2 ≤ n) (hl : l < n) :
    ¬occupiesNode1 l (-1 : ZMod n) := by
  simp only [occupiesNode1_iff, zmod_val_neg_one hn]
  omega

lemma not_occupiesNode2_d_sub_one {n d l : ℕ} (hn : 2 ≤ n) (hl : l < n) :
    ¬occupiesNode2 d l ((d : ZMod n) - 1) := by
  have hsub : ((d : ZMod n) - 1) - (d : ZMod n) = -1 := by ring
  simp only [occupiesNode2_iff, hsub, zmod_val_neg_one hn]
  omega

/-- The state `(-1, d - 1)` is an admissible collapse state whenever `n - d < l₁` (since `d ≤ n - d`
and `l₁ ≤ l₂`, this also ensures `d < l₂`). -/
theorem isCollapseState_neg_one_d_sub_one {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hnd : n - d < l₁) :
    IsCollapseState d l₁ l₂ (-1, (d : ZMod n) - 1) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hl₁ : l₁ < n := lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n
  have hl₂ := hp.l₂_lt_n
  have hd_l₁ : d < l₁ := lt_of_le_of_lt hp.d_le_n_sub_d hnd
  have hl₂_d : d < l₂ := lt_of_lt_of_le hd_l₁ hp.l₁_le_l₂
  simp only [isCollapseState_def_iff, isAdmissible_iff, delayed1_iff, delayed2_iff,
    atNode1_iff, atNode2_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    exact not_occupiesNode1_neg_one hn hl₁ h1
  · rintro ⟨_, h2⟩
    exact not_occupiesNode2_d_sub_one hn hl₂ h2
  · exact Or.inl ⟨trivial, (occupiesNode1_d_sub_one_iff hd1 hd2).mpr hl₂_d⟩
  · exact Or.inr ⟨trivial, Or.inl ((occupiesNode2_neg_one_iff hn hd1 hd2).mpr hnd)⟩

/-- The state `(d - 1, -1)` is an admissible collapse state whenever `d < l₁` and `n - d < l₂`. -/
theorem isCollapseState_d_sub_one_neg_one {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hd : d < l₁) (hnd : n - d < l₂) :
    IsCollapseState d l₁ l₂ ((d : ZMod n) - 1, -1) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hl₁ : l₁ < n := lt_of_le_of_lt hp.l₁_le_l₂ hp.l₂_lt_n
  have hl₂ := hp.l₂_lt_n
  simp only [isCollapseState_def_iff, isAdmissible_iff, delayed1_iff, delayed2_iff,
    atNode1_iff, atNode2_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, h2⟩
    exact not_occupiesNode1_neg_one hn hl₂ h2
  · rintro ⟨h1, _⟩
    exact not_occupiesNode2_d_sub_one hn hl₁ h1
  · exact Or.inr ⟨trivial, (occupiesNode2_neg_one_iff hn hd1 hd2).mpr hnd⟩
  · exact Or.inl ⟨trivial, Or.inl ((occupiesNode1_d_sub_one_iff hd1 hd2).mpr hd)⟩

/-- Complete characterization of collapse states: `x` is an admissible collapse state iff either
`n - d < l₁` and `x = (-1, d - 1)`, or `d < l₁ ∧ n - d < l₂` and `x = (d - 1, -1)`. -/
theorem isCollapseState_iff {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) (x : State n) :
    IsCollapseState d l₁ l₂ x ↔
      (n - d < l₁ ∧ x = (-1, (d : ZMod n) - 1)) ∨
        ((d < l₁ ∧ n - d < l₂) ∧ x = ((d : ZMod n) - 1, -1)) := by
  have hn := hp.two_le_n
  have hd1 := hp.d_pos
  have hd2 := hp.d_lt_n
  have hl₂ := hp.l₂_lt_n
  constructor
  · intro hx
    obtain ⟨_, hd1x, hd2x⟩ := (isCollapseState_def_iff d l₁ l₂ x).mp hx
    simp only [delayed1_iff, delayed2_iff] at hd1x hd2x
    rcases hd1x with ⟨hx1, ho2⟩ | ⟨hx1, ho2⟩ <;> rcases hd2x with ⟨hx2, ho1⟩ | ⟨hx2, ho1⟩
    · rw [atNode1_iff] at hx1 hx2
      rw [hx2] at ho2
      exact False.elim (not_occupiesNode1_neg_one hn hl₂ ho2)
    · rw [atNode1_iff] at hx1
      rw [atNode2_iff] at hx2
      rw [hx1] at ho1
      have hl₁_nd : n - d < l₁ := by
        rcases ho1 with ho1 | h_eq
        · exact (occupiesNode2_neg_one_iff hn hd1 hd2).mp ho1
        · exact False.elim (not_atNode1_and_atNode2 hn hd1 hd2 (-1 : ZMod n)
            ⟨(atNode1_iff _).mpr rfl, h_eq⟩)
      refine Or.inl ⟨hl₁_nd, ?_⟩
      ext <;> simp [hx1, hx2]
    · rw [atNode2_iff] at hx1
      rw [atNode1_iff] at hx2
      rw [hx2] at ho2
      rw [hx1] at ho1
      have hl₂_nd : n - d < l₂ := (occupiesNode2_neg_one_iff hn hd1 hd2).mp ho2
      have hl₁_d : d < l₁ := by
        rcases ho1 with ho1 | h_eq
        · exact (occupiesNode1_d_sub_one_iff hd1 hd2).mp ho1
        · exact False.elim (not_atNode1_and_atNode2 hn hd1 hd2 ((d : ZMod n) - 1)
            ⟨h_eq, (atNode2_iff _ _).mpr rfl⟩)
      refine Or.inr ⟨⟨hl₁_d, hl₂_nd⟩, ?_⟩
      ext <;> simp [hx1, hx2]
    · rw [atNode2_iff] at hx1 hx2
      rw [hx2] at ho2
      exact False.elim (not_occupiesNode2_d_sub_one hn hl₂ ho2)
  · rintro (⟨hnd, rfl⟩ | ⟨⟨hd, hnd⟩, rfl⟩)
    · exact isCollapseState_neg_one_d_sub_one hp hnd
    · exact isCollapseState_d_sub_one_neg_one hp hd hnd

/-- **Lemma 3 (exact criterion)** (`archiv-2-CM.tex:99-104`, repaired at the `l₁ ≤ n - d < l₂`
boundary): an admissible collapse state exists if and only if `d < l₁` and `n - d < l₂`. -/
theorem lemma3_exists_isCollapseState_iff {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    (∃ x : State n, IsCollapseState d l₁ l₂ x) ↔ d < l₁ ∧ n - d < l₂ := by
  constructor
  · rintro ⟨x, hx⟩
    rcases (isCollapseState_iff hp x).mp hx with ⟨hnd, _⟩ | ⟨hcond, _⟩
    · exact ⟨lt_of_le_of_lt hp.d_le_n_sub_d hnd, lt_of_lt_of_le hnd hp.l₁_le_l₂⟩
    · exact hcond
  · rintro ⟨hd, hnd⟩
    exact ⟨((d : ZMod n) - 1, -1), isCollapseState_d_sub_one_neg_one hp hd hnd⟩

/-- **Lemma 3 (sufficiency of `l₁ > n - d`)** (`archiv-2-CM.tex:99-104`): whenever `l₁ > n - d`,
an admissible collapse state exists. -/
theorem lemma3_exists_isCollapseState_of_gt_sub {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂)
    (hgt : n - d < l₁) : ∃ x : State n, IsCollapseState d l₁ l₂ x := by
  have hd : d < l₁ := lt_of_le_of_lt hp.d_le_n_sub_d hgt
  have hnd : n - d < l₂ := lt_of_lt_of_le hgt hp.l₁_le_l₂
  exact (lemma3_exists_isCollapseState_iff hp).mpr ⟨hd, hnd⟩

/-- **Lemma 3 (trajectory collapse criterion)** (`archiv-2-CM.tex:99-104`, repaired at the
`l₁ ≤ n - d < l₂` boundary): there exists an admissible initial state whose trajectory eventually
collapses if and only if `d < l₁` and `n - d < l₂`. -/
theorem lemma3_exists_resultsInCollapse_iff {n d l₁ l₂ : ℕ} (hp : ValidParams n d l₁ l₂) :
    (∃ x₀ : State n, IsAdmissible d l₁ l₂ x₀ ∧ ResultsInCollapse d l₁ l₂ x₀) ↔
      d < l₁ ∧ n - d < l₂ := by
  constructor
  · rintro ⟨x₀, hx₀, hres⟩
    obtain ⟨t₀, hcol⟩ := (resultsInCollapse_iff d l₁ l₂ x₀).mp hres
    have hadm : IsAdmissible d l₁ l₂ (traj d l₁ l₂ x₀ t₀) := isAdmissible_traj hp hx₀ t₀
    have hdel := (inCollapseFrom_iff d l₁ l₂ x₀ t₀).mp hcol t₀ le_rfl
    have hcolState : IsCollapseState d l₁ l₂ (traj d l₁ l₂ x₀ t₀) :=
      (isCollapseState_def_iff d l₁ l₂ _).mpr ⟨hadm, hdel.1, hdel.2⟩
    exact (lemma3_exists_isCollapseState_iff hp).mp ⟨_, hcolState⟩
  · intro hcond
    obtain ⟨x₀, hx₀⟩ := (lemma3_exists_isCollapseState_iff hp).mpr hcond
    obtain ⟨hadm, hd1, hd2⟩ := (isCollapseState_def_iff d l₁ l₂ x₀).mp hx₀
    have hstep : step d l₁ l₂ x₀ = x₀ := by
      ext
      · exact step_fst_of_delayed1 hd1
      · exact step_snd_of_delayed2 hd2
    have htraj : ∀ t : ℕ, traj d l₁ l₂ x₀ t = x₀ := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [traj_succ, ih, hstep]
    refine ⟨x₀, hadm, (resultsInCollapse_iff d l₁ l₂ x₀).mpr ⟨0,
      (inCollapseFrom_iff _ _ _ _ _).mpr ?_⟩⟩
    intro t _
    rw [htraj t]
    exact ⟨hd1, hd2⟩

end

end Papers.arxiv_2104_09544
