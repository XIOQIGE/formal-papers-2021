module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Andreas A.
   Malikopoulos, "A Platoon Formation Framework in a Mixed Traffic Environment",
   arXiv:2103.03393, https://arxiv.org/abs/2103.03393. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2103_03393.Corridor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Vehicle Platoon Formation Control and Feasibility Analysis (`N > 2`)

Analytical CAV control law, transition-duration feasibility bounds, two-vehicle reduction, and
intended-domain numerical witnesses for mixed-traffic platoon formation (`arXiv:2103.03393v2`,
Section III-C and Section IV), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_03393.cumulativePlatoonGap`,
  `Papers.arxiv_2103_03393.cumulativePlatoonGap_eq_sum_platoonGap`: cumulative platoon gap
  `Δ(t) = p_1(t) - p_N(t) - ∑_{j=2}^N (s_j(t) + l_c)` and its telescoping identity as the sum of
  consecutive platoon gaps `∑_{j=2}^N δ_j(t)`.
- `Papers.arxiv_2103_03393.multiCumulativeTimeGap`,
  `Papers.arxiv_2103_03393.multiCavTransitionInput`,
  `Papers.arxiv_2103_03393.theorem3_short_duration_counterexample`,
  `Papers.arxiv_2103_03393.cumulativePlatoonGap_at_transition`,
  `Papers.arxiv_2103_03393.existsUnique_transitionInput_multiVehicle`: intermediate HDV
  time-gap sum `C_1 = ∑_{j=2}^{N-1} ρ_j`, unconstrained CAV deceleration law
  `u_p = -2 Δ(t^c) / (τ^t (τ^t - 2 C_1))`, impossibility when `τ^t ≤ 2 C_1`, transition-time
  cumulative-gap law, existence/uniqueness, converse parameterization, and explicit `N`-vehicle
  double-integrator trajectory realization.
- `Papers.arxiv_2103_03393.multiLowerBound`,
  `Papers.arxiv_2103_03393.multiControlZoneMargin`,
  `Papers.arxiv_2103_03393.multiPhi3`,
  `Papers.arxiv_2103_03393.multiPhi4`,
  `Papers.arxiv_2103_03393.multiUpperBound`,
  `Papers.arxiv_2103_03393.multiDiscriminant_pos`,
  `Papers.arxiv_2103_03393.feasible_transitionDuration_iff_multiVehicle`,
  `Papers.arxiv_2103_03393.multiBounds_twoVehicle_reduction`: exact feasibility equivalence for
  the transition duration `τ^t` under speed, acceleration, and control-zone length constraints,
  strict positivity of the quadratic discriminant even when `φ_4 < 0`, and reduction to `N = 2`
  at `C_1 = 0`.
- `Papers.arxiv_2103_03393.twoVehicle_nonvacuity_witness`,
  `Papers.arxiv_2103_03393.sectionFour_threeVehicle_witness`: non-degenerate `N = 2` and `N = 3`
  corridor trajectory witnesses verifying joint satisfiability of all hypotheses and conclusions.

## Source correspondence

- `LCSS_revision_FINAL.tex` (`arXiv:2103.03393v2`):
  - Section III-C: cumulative platoon gap (Definition 6, (16), `cumulativePlatoonGap`),
    unconstrained multi-vehicle CAV control law (Theorem 3, (17), `multiCavTransitionInput`,
    `existsUnique_transitionInput_multiVehicle`), and transition-duration feasibility (Theorem 4,
    (19), `multiLowerBound`, `multiUpperBound`, `feasible_transitionDuration_iff_multiVehicle`).
  - Section IV: three-vehicle numerical setup (`sectionFourCorridor`,
    `sectionFour_threeVehicle_witness`).

## Formalization notes

One statement discrepancy in Section III-C (Theorem 3) of `LCSS_revision_FINAL.tex`
(`arXiv:2103.03393v2`) is formalized with a compiling counterexample
(`theorem3_short_duration_counterexample`) and repaired statement
(`existsUnique_transitionInput_multiVehicle`); see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2103_03393

/-! ### 1. Cumulative Platoon Gap -/

/-- Cumulative platoon gap `Δ(t) = p_1(t) - p_N(t) - ∑_{j=2}^N (s_j(t) + l_c)` across an
`N`-vehicle mixed-traffic platoon (Definition 6, Eq. (16),
`LCSS_revision_FINAL.tex:406-411`). -/
def cumulativePlatoonGap (c : MixedTrafficCorridor) (N : ℕ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  p 1 t - p N t -
    ∑ j ∈ Finset.Icc 2 N, (dynamicSpacing (ρ j) c.standstillGap (v j) t + c.vehLength)

theorem cumulativePlatoonGap_def (c : MixedTrafficCorridor) (N : ℕ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) :
    cumulativePlatoonGap c N ρ p v = fun t ↦ p 1 t - p N t -
      ∑ j ∈ Finset.Icc 2 N, (dynamicSpacing (ρ j) c.standstillGap (v j) t + c.vehLength) :=
  by rfl

@[simp, grind =]
theorem cumulativePlatoonGap_apply (c : MixedTrafficCorridor) (N : ℕ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) (t : ℝ) :
    cumulativePlatoonGap c N ρ p v t =
      p 1 t - p N t -
        ∑ j ∈ Finset.Icc 2 N, (ρ j * v j t + c.standstillGap + c.vehLength) := by
  rw [cumulativePlatoonGap_def c]
  simp

private lemma sum_Icc_sub_pred {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 N, (f (j - 1) - f j) = f 1 - f N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : Finset.Icc 2 2 = {2} := by decide
    rw [h2, Finset.sum_singleton]
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem : k + 1 ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    rw [hIcc, Finset.sum_insert hmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Telescoping identity expressing the cumulative platoon gap as the sum of consecutive platoon
gaps `∑_{j=2}^N δ_j(t)` for `N ≥ 2`. -/
theorem cumulativePlatoonGap_eq_sum_platoonGap (c : MixedTrafficCorridor) {N : ℕ}
    (hN : 2 ≤ N) (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ) (t : ℝ) :
    cumulativePlatoonGap c N ρ p v t =
      ∑ j ∈ Finset.Icc 2 N,
        platoonGap c.vehLength (ρ j) c.standstillGap (p (j - 1)) (p j) (v j) t := by
  rw [cumulativePlatoonGap_apply]
  simp only [platoonGap_apply]
  have hsub : ∀ j : ℕ,
      p (j - 1) t - p j t - (ρ j * v j t + c.standstillGap) - c.vehLength =
        (p (j - 1) t - p j t) - (ρ j * v j t + c.standstillGap + c.vehLength) := fun j ↦ by
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_sub_distrib,
    sum_Icc_sub_pred hN (fun j ↦ p j t)]

/-! ### 2. Multi-Vehicle Unconstrained CAV Control Law -/

/-- Cumulative desired time gap `C_1 = ∑_{j=2}^{N-1} ρ_j` of intermediate HDVs. -/
def multiCumulativeTimeGap (N : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 (N - 1), ρ j

theorem multiCumulativeTimeGap_def (N : ℕ) (ρ : ℕ → ℝ) :
    multiCumulativeTimeGap N ρ = ∑ j ∈ Finset.Icc 2 (N - 1), ρ j := by rfl

@[simp]
theorem multiCumulativeTimeGap_two (ρ : ℕ → ℝ) :
    multiCumulativeTimeGap 2 ρ = 0 := by
  simp [multiCumulativeTimeGap_def]

/-- Unconstrained multi-vehicle CAV deceleration input
`u_p = -2 Δ(t^c) / (τ^t (τ^t - 2 C_1))`. -/
noncomputable def multiCavTransitionInput (Δ_tc τ_t C₁ : ℝ) : ℝ :=
  -2 * Δ_tc / (τ_t * (τ_t - 2 * C₁))

theorem multiCavTransitionInput_def (Δ_tc τ_t C₁ : ℝ) :
    multiCavTransitionInput Δ_tc τ_t C₁ = -2 * Δ_tc / (τ_t * (τ_t - 2 * C₁)) := by rfl

/-- Algebraic equivalence between the multi-vehicle transition relation and the explicit CAV
control formula when `τ^t ≠ 0` and `τ^t ≠ 2 C_1`. -/
theorem eq_multiCavTransitionInput_iff {Δ_tc τ_t C₁ u_p : ℝ}
    (hτ : τ_t ≠ 0) (hgap : τ_t ≠ 2 * C₁) :
    2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁ = 0 ↔
      u_p = multiCavTransitionInput Δ_tc τ_t C₁ := by
  rw [multiCavTransitionInput_def]
  have hne : τ_t * (τ_t - 2 * C₁) ≠ 0 := mul_ne_zero hτ (sub_ne_zero.mpr hgap)
  rw [eq_div_iff hne]
  constructor
  · intro h
    calc
      u_p * (τ_t * (τ_t - 2 * C₁))
          = (2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁) - 2 * Δ_tc := by ring
      _ = 0 - 2 * Δ_tc := by rw [h]
      _ = -2 * Δ_tc := by ring
  · intro h
    calc
      2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁
          = u_p * (τ_t * (τ_t - 2 * C₁)) + 2 * Δ_tc := by ring
      _ = -2 * Δ_tc + 2 * Δ_tc := by rw [h]
      _ = 0 := by ring

/-- When `0 < Δ(t^c)` and `0 < τ^t ≤ 2 C_1`, no negative deceleration `u_p < 0` can satisfy the
multi-vehicle transition equation (counterexample to unguarded Theorem 3, Eq. (17),
`LCSS_revision_FINAL.tex:422-434`). -/
theorem theorem3_short_duration_counterexample {Δ_tc τ_t C₁ : ℝ}
    (hΔ : 0 < Δ_tc) (hτ : 0 < τ_t) (hshort : τ_t ≤ 2 * C₁) :
    ¬ ∃ u_p : ℝ, u_p < 0 ∧ 2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁ = 0 := by
  rintro ⟨u_p, hu, heq⟩
  have h1 : 0 ≤ u_p * τ_t * (τ_t - 2 * C₁) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu.le hτ.le)
      (sub_nonpos.mpr hshort)
  linarith

private lemma pos_eq_of_const_vel {p v u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdi : DoubleIntegratorOn p v u a b) (hvel : ∀ t ∈ Icc a b, v t = v a) :
    p b = p a + v a * (b - a) := by
  rw [doubleIntegratorOn_iff] at hdi
  obtain ⟨hp_cont, hp_deriv, _, _⟩ := hdi
  let q : ℝ → ℝ := fun t ↦ p t - v a * t
  have hq_cont : ContinuousOn q (Icc a b) :=
    hp_cont.sub (continuousOn_const.mul continuousOn_id)
  have hq_deriv : ∀ t ∈ Ioo a b, HasDerivAt q 0 t := by
    intro t ht
    have hp_t := hp_deriv t ht
    rw [hvel t (Ioo_subset_Icc_self ht)] at hp_t
    have hlin : HasDerivAt (fun x : ℝ ↦ v a * x) (v a) t := by
      simpa using (hasDerivAt_id t).const_mul (v a)
    convert hp_t.sub hlin using 1
    ring
  have hle : q a ≤ q b :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hq_cont
      (fun t ht ↦ (hq_deriv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hge : q b ≤ q a :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hq_cont
      (fun t ht ↦ (hq_deriv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hqb : q b = q a := le_antisymm hge hle
  dsimp [q] at hqb
  linarith

/-- Exact cumulative platoon gap relation at the platoon transition instant `t^s = t^c + τ^t`
under constant CAV deceleration `u_p` and steady-state intermediate speed alignment. -/
theorem cumulativePlatoonGap_at_transition (c : MixedTrafficCorridor) {N : ℕ} (hN : 2 ≤ N)
    (ρ : ℕ → ℝ) (p v u : ℕ → ℝ → ℝ) {t_c t_s u_p : ℝ} {F₁ : Finset ℝ}
    (ht : t_c < t_s)
    (h1_di : DoubleIntegratorOn (p 1) (v 1) (u 1) t_c t_s)
    (h1_acc : ∀ t ∈ Ioo t_c t_s \ (F₁ : Set ℝ), u 1 t = u_p)
    (hN_di : DoubleIntegratorOn (p N) (v N) (u N) t_c t_s)
    (hN_vel : ∀ t ∈ Icc t_c t_s, v N t = v N t_c)
    (hinit : ∀ j ∈ Finset.Icc 1 N, v j t_c = v 1 t_c)
    (htrans : ∀ j ∈ Finset.Icc 2 (N - 1), v j t_s = v 1 t_s) :
    let τ_t := t_s - t_c
    2 * cumulativePlatoonGap c N ρ p v t_s =
      2 * cumulativePlatoonGap c N ρ p v t_c + u_p * τ_t ^ 2 -
        2 * u_p * τ_t * multiCumulativeTimeGap N ρ := by
  intro τ_t
  have hts_mem : t_s ∈ Icc t_c t_s := ⟨ht.le, le_rfl⟩
  have hv1_s : v 1 t_s = v 1 t_c + u_p * τ_t :=
    h1_di.vel_eq_of_const_acc h1_acc hts_mem
  have hp1_s : p 1 t_s = p 1 t_c + v 1 t_c * τ_t + (1 / 2) * u_p * τ_t ^ 2 :=
    h1_di.pos_eq_of_const_acc h1_acc hts_mem
  have hpN_s : p N t_s = p N t_c + v N t_c * τ_t :=
    pos_eq_of_const_vel ht.le hN_di hN_vel
  have hvN_s : v N t_s = v N t_c := hN_vel t_s hts_mem
  have hvN_c : v N t_c = v 1 t_c := hinit N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hIcc_eq : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hN_not_mem : N ∉ Finset.Icc 2 (N - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    omega
  have hsum_mid :
      ∑ j ∈ Finset.Icc 2 (N - 1), (ρ j * v j t_s + c.standstillGap + c.vehLength) =
        (∑ j ∈ Finset.Icc 2 (N - 1), (ρ j * v j t_c + c.standstillGap + c.vehLength)) +
          u_p * τ_t * multiCumulativeTimeGap N ρ := by
    have hterm : ∀ j ∈ Finset.Icc 2 (N - 1),
        ρ j * v j t_s + c.standstillGap + c.vehLength =
          (ρ j * v j t_c + c.standstillGap + c.vehLength) + u_p * τ_t * ρ j := by
      intro j hj
      have hj1 : j ∈ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      rw [htrans j hj, hv1_s, hinit j hj1]
      ring
    have hC₁ : ∑ j ∈ Finset.Icc 2 (N - 1), ρ j = multiCumulativeTimeGap N ρ := rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hC₁]
  rw [cumulativePlatoonGap_apply, cumulativePlatoonGap_apply, hIcc_eq,
    Finset.sum_insert hN_not_mem, Finset.sum_insert hN_not_mem, hsum_mid, hp1_s, hpN_s,
    hvN_s, hvN_c]
  ring

/-- Multi-vehicle unconstrained CAV control law: for `N > 2`, `Δ(t^c) > 0`, and
`τ^t > max(0, 2 C_1)` with `t^c + τ^t ≤ t^f`, there exists a unique CAV deceleration input `u_p`
solving the transition equation, `u_p < 0`, any `u_p < 0` yields a valid transition duration
`τ^t > 2 C_1`, and an explicit `N`-vehicle double-integrator trajectory achieves `Δ(t^s) = 0`
with positive uniform initial consecutive platoon gaps `δ_i(t^c) = Δ(t^c) / (N - 1)`
(amended Theorem 3, Eq. (17), `LCSS_revision_FINAL.tex:422-434`). -/
theorem existsUnique_transitionInput_multiVehicle (c : MixedTrafficCorridor) {N : ℕ}
    (hN : 2 < N) (ρ : ℕ → ℝ) {Δ_tc τ_t : ℝ} (hΔ : 0 < Δ_tc) (hτ_pos : 0 < τ_t)
    (hτ_gap : 2 * multiCumulativeTimeGap N ρ < τ_t)
    (hτ_end : c.entryControlTime + τ_t ≤ c.exitControlTime) :
    (∃! u_p : ℝ,
      2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * multiCumulativeTimeGap N ρ = 0) ∧
    multiCavTransitionInput Δ_tc τ_t (multiCumulativeTimeGap N ρ) < 0 ∧
    (∀ u_p : ℝ, u_p < 0 →
      let τ_t' := multiCumulativeTimeGap N ρ +
        Real.sqrt ((multiCumulativeTimeGap N ρ) ^ 2 - 2 * Δ_tc / u_p)
      2 * multiCumulativeTimeGap N ρ < τ_t' ∧
        2 * Δ_tc + u_p * τ_t' ^ 2 - 2 * u_p * τ_t' * multiCumulativeTimeGap N ρ = 0) ∧
    (∃ p v u : ℕ → ℝ → ℝ,
      (∀ i ∈ Finset.Icc 1 N,
        DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime) ∧
      (∀ i ∈ Finset.Icc 1 N, v i c.entryControlTime = c.vMax) ∧
      u 1 = bangCoastControl (c.entryControlTime + τ_t)
        (multiCavTransitionInput Δ_tc τ_t (multiCumulativeTimeGap N ρ)) ∧
      (∀ t, v N t = c.vMax) ∧
      (∀ i ∈ Finset.Icc 2 N,
        platoonGap c.vehLength (ρ i) c.standstillGap (p (i - 1)) (p i) (v i)
          c.entryControlTime = Δ_tc / ((N : ℝ) - 1)) ∧
      cumulativePlatoonGap c N ρ p v c.entryControlTime = Δ_tc ∧
      cumulativePlatoonGap c N ρ p v (c.entryControlTime + τ_t) = 0) := by
  set C₁ : ℝ := multiCumulativeTimeGap N ρ
  set u_p : ℝ := multiCavTransitionInput Δ_tc τ_t C₁
  have hτ_ne : τ_t ≠ 0 := hτ_pos.ne'
  have hgap_ne : τ_t ≠ 2 * C₁ := hτ_gap.ne'
  have huniq : ∃! x : ℝ, 2 * Δ_tc + x * τ_t ^ 2 - 2 * x * τ_t * C₁ = 0 := by
    refine ⟨u_p, (eq_multiCavTransitionInput_iff hτ_ne hgap_ne).mpr rfl, ?_⟩
    intro x hx
    exact (eq_multiCavTransitionInput_iff hτ_ne hgap_ne).mp hx
  have hu_neg : u_p < 0 := by
    dsimp only [u_p]
    rw [multiCavTransitionInput_def]
    have hden : 0 < τ_t * (τ_t - 2 * C₁) := mul_pos hτ_pos (sub_pos.mpr hτ_gap)
    exact div_neg_of_neg_of_pos (by linarith) hden
  refine ⟨huniq, hu_neg, ?_, ?_⟩
  · intro u_neg hu
    dsimp only
    set r : ℝ := Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / u_neg)
    have hdiv_neg : 2 * Δ_tc / u_neg < 0 := div_neg_of_pos_of_neg (by linarith) hu
    have hsq_nonneg : 0 ≤ C₁ ^ 2 := sq_nonneg C₁
    have hrad_nonneg : 0 ≤ C₁ ^ 2 - 2 * Δ_tc / u_neg := by linarith
    have hrad_gt : C₁ ^ 2 < C₁ ^ 2 - 2 * Δ_tc / u_neg := by linarith
    have hsqrt_gt : |C₁| < r := by
      rw [← Real.sqrt_sq_eq_abs C₁]
      exact Real.sqrt_lt_sqrt hsq_nonneg hrad_gt
    have hlt : 2 * C₁ < C₁ + r := by
      have habs : C₁ ≤ |C₁| := le_abs_self C₁
      linarith
    have hsq : r ^ 2 = C₁ ^ 2 - 2 * Δ_tc / u_neg := Real.sq_sqrt hrad_nonneg
    have heq : 2 * Δ_tc + u_neg * (C₁ + r) ^ 2 - 2 * u_neg * (C₁ + r) * C₁ = 0 := by
      have hu_ne : u_neg ≠ 0 := hu.ne
      calc
        2 * Δ_tc + u_neg * (C₁ + r) ^ 2 - 2 * u_neg * (C₁ + r) * C₁
            = 2 * Δ_tc + u_neg * (r ^ 2 - C₁ ^ 2) := by ring
        _ = 2 * Δ_tc + u_neg * (-2 * Δ_tc / u_neg) := by rw [hsq]; ring
        _ = 0 := by field_simp; ring
    exact ⟨hlt, heq⟩
  · set t_c := c.entryControlTime
    set t_s := t_c + τ_t
    set t_f := c.exitControlTime
    let baseSum : ℝ :=
      ∑ j ∈ Finset.Icc 2 N, (ρ j * c.vMax + c.standstillGap + c.vehLength)
    let gapStep : ℝ := Δ_tc / ((N : ℝ) - 1)
    let p₀ : ℕ → ℝ := fun i ↦
      ∑ j ∈ Finset.Icc (i + 1) N, (ρ j * c.vMax + c.standstillGap + c.vehLength + gapStep)
    let p : ℕ → ℝ → ℝ := fun i ↦
      if i < N then bangCoastPos t_c t_s (p₀ i) c.vMax u_p
      else bangCoastPos t_c t_s (p₀ N) c.vMax 0
    let v : ℕ → ℝ → ℝ := fun i ↦
      if i < N then bangCoastVel t_c t_s c.vMax u_p
      else bangCoastVel t_c t_s c.vMax 0
    let u : ℕ → ℝ → ℝ := fun i ↦
      if i < N then bangCoastControl t_s u_p
      else bangCoastControl t_s 0
    have hdi : ∀ i ∈ Finset.Icc 1 N, DoubleIntegratorOn (p i) (v i) (u i) t_c t_f := by
      intro i _
      dsimp only [p, v, u]
      split_ifs
      · exact doubleIntegratorOn_bangCoast t_c t_s (p₀ i) c.vMax u_p t_c t_f
      · exact doubleIntegratorOn_bangCoast t_c t_s (p₀ N) c.vMax 0 t_c t_f
    have htc_le_ts : t_c ≤ t_s := by linarith
    have hv_init : ∀ i ∈ Finset.Icc 1 N, v i t_c = c.vMax := by
      intro i _
      dsimp only [v]
      split_ifs
      · rw [bangCoastVel_apply_le htc_le_ts]
        ring
      · rw [bangCoastVel_apply_le htc_le_ts]
        ring
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have hN_cast : (2 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN
      linarith
    have hp0_one : p₀ 1 = Δ_tc + baseSum := by
      dsimp only [p₀, baseSum]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
      have hcard : N + 1 - 2 = N - 1 := by omega
      rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have hmul : ((N : ℝ) - 1) * gapStep = Δ_tc := mul_div_cancel₀ Δ_tc hN1_pos.ne'
      rw [hmul]
      ring
    have hp0_N : p₀ N = 0 := by
      dsimp only [p₀]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hp1_tc : p 1 t_c = Δ_tc + baseSum := by
      dsimp only [p]
      split_ifs with h1N
      · rw [bangCoastPos_apply_le htc_le_ts]
        simp [hp0_one]
      · omega
    have hpN_tc : p N t_c = 0 := by
      dsimp only [p]
      split_ifs with hNN
      · omega
      · rw [bangCoastPos_apply_le htc_le_ts]
        simp [hp0_N]
    have hgap_consec : ∀ i ∈ Finset.Icc 2 N,
        platoonGap c.vehLength (ρ i) c.standstillGap (p (i - 1)) (p i) (v i) t_c = gapStep := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hp_prev_tc : p (i - 1) t_c = p₀ (i - 1) := by
        dsimp only [p]
        rw [ite_eq_left (by omega), bangCoastPos_apply_le htc_le_ts]
        ring
      have hp_curr_tc : p i t_c = p₀ i := by
        dsimp only [p]
        rcases lt_or_eq_of_le hi.2 with hi_lt | rfl
        · rw [ite_eq_left hi_lt, bangCoastPos_apply_le htc_le_ts]
          ring
        · rw [ite_eq_right (Nat.lt_irrefl i), bangCoastPos_apply_le htc_le_ts]
          ring
      have hIcc_eq : Finset.Icc ((i - 1) + 1) N = insert i (Finset.Icc (i + 1) N) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hi_not_mem : i ∉ Finset.Icc (i + 1) N := by
        simp only [Finset.mem_Icc, not_and, not_le]
        omega
      have hp0_diff : p₀ (i - 1) - p₀ i =
          ρ i * c.vMax + c.standstillGap + c.vehLength + gapStep := by
        dsimp only [p₀]
        rw [hIcc_eq, Finset.sum_insert hi_not_mem]
        ring
      have hvi_tc : v i t_c = c.vMax := hv_init i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
      rw [platoonGap_apply, hp_prev_tc, hp_curr_tc, hvi_tc]
      linarith
    have hgap_tc : cumulativePlatoonGap c N ρ p v t_c = Δ_tc := by
      rw [cumulativePlatoonGap_apply, hp1_tc, hpN_tc]
      have hsum_eq :
          ∑ j ∈ Finset.Icc 2 N, (ρ j * v j t_c + c.standstillGap + c.vehLength) = baseSum := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j ∈ Finset.Icc 1 N := by
          simp only [Finset.mem_Icc] at hj ⊢
          omega
        rw [hv_init j hj1]
      rw [hsum_eq]
      ring
    have hsub : Icc t_c t_s ⊆ Icc t_c t_f := Icc_subset_Icc_right hτ_end
    have h1_di : DoubleIntegratorOn (p 1) (v 1) (u 1) t_c t_s :=
      (hdi 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).mono hsub
    have hN_di : DoubleIntegratorOn (p N) (v N) (u N) t_c t_s :=
      (hdi N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).mono hsub
    have h1_acc : ∀ t ∈ Ioo t_c t_s \ (({t_s} : Finset ℝ) : Set ℝ), u 1 t = u_p := by
      intro t ht
      dsimp only [u]
      split_ifs with h1N
      · exact bangCoastControl_apply_le (le_of_lt ht.1.2)
      · omega
    have hN_vel : ∀ t ∈ Icc t_c t_s, v N t = v N t_c := by
      intro t ht
      dsimp only [v]
      split_ifs with hNN
      · omega
      · rw [bangCoastVel_apply_le ht.2, bangCoastVel_apply_le htc_le_ts]
        ring
    have hinit' : ∀ j ∈ Finset.Icc 1 N, v j t_c = v 1 t_c := by
      intro j hj
      rw [hv_init j hj, hv_init 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    have htrans : ∀ j ∈ Finset.Icc 2 (N - 1), v j t_s = v 1 t_s := by
      intro j hj
      have hjN : j < N := by
        simp only [Finset.mem_Icc] at hj
        omega
      have h1N : 1 < N := by omega
      dsimp only [v]
      split_ifs
      rfl
    have htrans_eq := cumulativePlatoonGap_at_transition c hN.le ρ p v u
      (u_p := u_p) (F₁ := ({t_s} : Finset ℝ)) (by linarith : t_c < t_s)
      h1_di h1_acc hN_di hN_vel hinit' htrans
    have hts_sub : t_s - t_c = τ_t := by ring
    have heq0 : 2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁ = 0 :=
      (eq_multiCavTransitionInput_iff hτ_ne hgap_ne).mpr rfl
    have hgap_ts : cumulativePlatoonGap c N ρ p v t_s = 0 := by
      have h2 : 2 * cumulativePlatoonGap c N ρ p v t_s = 0 := by
        rw [htrans_eq, hts_sub, hgap_tc]
        exact heq0
      linarith
    have hu1_eq : u 1 = bangCoastControl (c.entryControlTime + τ_t)
        (multiCavTransitionInput Δ_tc τ_t (multiCumulativeTimeGap N ρ)) := by
      dsimp only [u]
      exact ite_eq_left (by omega)
    have hvN_const : ∀ t, v N t = c.vMax := by
      intro t
      dsimp only [v]
      rw [ite_eq_right (Nat.lt_irrefl N)]
      rcases le_or_gt t t_s with hle | hgt
      · rw [bangCoastVel_apply_le hle]
        ring
      · rw [bangCoastVel_apply_gt hgt]
        ring
    exact ⟨p, v, u, hdi, hv_init, hu1_eq, hvN_const, hgap_consec, hgap_tc, hgap_ts⟩

/-! ### 3. Feasibility of Platoon Transition Duration (`N > 2`) -/

/-- Lower bound on the feasible multi-vehicle platoon transition duration `τ^t` imposed by
acceleration and minimum-speed limits. -/
noncomputable def multiLowerBound (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) : ℝ :=
  max (C₁ + Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / c.uMin))
    (2 * C₁ + 2 * Δ_tc / (v₁_tc - c.vMin))

theorem multiLowerBound_def (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) :
    multiLowerBound c Δ_tc v₁_tc C₁ =
      max (C₁ + Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / c.uMin))
        (2 * C₁ + 2 * Δ_tc / (v₁_tc - c.vMin)) := by rfl

/-- Remaining control-zone distance margin `C_2 = L_c - v_1(t^c) τ^s`. -/
def multiControlZoneMargin (c : MixedTrafficCorridor) (v₁_tc : ℝ) : ℝ :=
  c.controlLength - v₁_tc * c.stabilizationDuration

theorem multiControlZoneMargin_def (c : MixedTrafficCorridor) (v₁_tc : ℝ) :
    multiControlZoneMargin c v₁_tc =
      c.controlLength - v₁_tc * c.stabilizationDuration := by rfl

/-- Linear coefficient `φ_3 = (2 C_1 v_1(t^c) + Δ(t^c) + C_2) / v_1(t^c)` in the multi-vehicle
control-zone length quadratic inequality. -/
noncomputable def multiPhi3 (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) : ℝ :=
  (2 * C₁ * v₁_tc + Δ_tc + multiControlZoneMargin c v₁_tc) / v₁_tc

theorem multiPhi3_def (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) :
    multiPhi3 c Δ_tc v₁_tc C₁ =
      (2 * C₁ * v₁_tc + Δ_tc + multiControlZoneMargin c v₁_tc) / v₁_tc := by rfl

/-- Constant coefficient `φ_4 = (2 Δ(t^c) τ^s - 2 C_1 C_2) / v_1(t^c)` in the multi-vehicle
control-zone length quadratic inequality. -/
noncomputable def multiPhi4 (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) : ℝ :=
  (2 * Δ_tc * c.stabilizationDuration - 2 * C₁ * multiControlZoneMargin c v₁_tc) / v₁_tc

theorem multiPhi4_def (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) :
    multiPhi4 c Δ_tc v₁_tc C₁ =
      (2 * Δ_tc * c.stabilizationDuration -
        2 * C₁ * multiControlZoneMargin c v₁_tc) / v₁_tc := by rfl

/-- Upper bound `(φ_3 + √(φ_3^2 + 4 φ_4)) / 2` on the feasible multi-vehicle platoon transition
duration `τ^t` imposed by the control-zone length `L_c`. -/
noncomputable def multiUpperBound (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) : ℝ :=
  (multiPhi3 c Δ_tc v₁_tc C₁ +
    Real.sqrt ((multiPhi3 c Δ_tc v₁_tc C₁) ^ 2 + 4 * multiPhi4 c Δ_tc v₁_tc C₁)) / 2

theorem multiUpperBound_def (c : MixedTrafficCorridor) (Δ_tc v₁_tc C₁ : ℝ) :
    multiUpperBound c Δ_tc v₁_tc C₁ =
      (multiPhi3 c Δ_tc v₁_tc C₁ +
        Real.sqrt ((multiPhi3 c Δ_tc v₁_tc C₁) ^ 2 +
          4 * multiPhi4 c Δ_tc v₁_tc C₁)) / 2 := by rfl

/-- Strict positivity of the quadratic discriminant `φ_3^2 + 4 φ_4 > 0` whenever `Δ(t^c) > 0`,
`v_1(t^c) > 0`, and `C_1 ≥ 0` (even when `φ_4 < 0`). -/
theorem multiDiscriminant_pos (c : MixedTrafficCorridor) {Δ_tc v₁_tc C₁ : ℝ}
    (hΔ : 0 < Δ_tc) (hv : 0 < v₁_tc) (hC₁ : 0 ≤ C₁) :
    0 < (multiPhi3 c Δ_tc v₁_tc C₁) ^ 2 + 4 * multiPhi4 c Δ_tc v₁_tc C₁ := by
  have hv_ne : v₁_tc ≠ 0 := hv.ne'
  set τ_s := c.stabilizationDuration
  set C₂ := multiControlZoneMargin c v₁_tc
  have hnum :
      (2 * C₁ * v₁_tc + Δ_tc + C₂) ^ 2 + 4 * v₁_tc * (2 * Δ_tc * τ_s - 2 * C₁ * C₂) =
        (2 * C₁ * v₁_tc + Δ_tc - C₂) ^ 2 + 4 * Δ_tc * (c.controlLength + v₁_tc * τ_s) := by
    dsimp only [C₂]
    rw [multiControlZoneMargin_def]
    ring
  have hpos :
      0 < (2 * C₁ * v₁_tc + Δ_tc + C₂) ^ 2 +
        4 * v₁_tc * (2 * Δ_tc * τ_s - 2 * C₁ * C₂) := by
    rw [hnum]
    have h1 : 0 ≤ (2 * C₁ * v₁_tc + Δ_tc - C₂) ^ 2 := sq_nonneg _
    have hlen : 0 < c.controlLength + v₁_tc * τ_s :=
      add_pos_of_pos_of_nonneg c.controlLength_pos
        (mul_nonneg hv.le c.stabilizationDuration_nonneg)
    have h2 : 0 < 4 * Δ_tc * (c.controlLength + v₁_tc * τ_s) := by
      have : 0 ≤ C₁ := hC₁
      positivity
    linarith
  have hdiv :
      (multiPhi3 c Δ_tc v₁_tc C₁) ^ 2 + 4 * multiPhi4 c Δ_tc v₁_tc C₁ =
        ((2 * C₁ * v₁_tc + Δ_tc + C₂) ^ 2 +
          4 * v₁_tc * (2 * Δ_tc * τ_s - 2 * C₁ * C₂)) / v₁_tc ^ 2 := by
    dsimp only [C₂, τ_s]
    rw [multiPhi3_def, multiPhi4_def]
    field_simp
  rw [hdiv]
  exact div_pos hpos (sq_pos_of_pos hv)

private lemma stateControlBoundsOn_bangCoast_iff (c : MixedTrafficCorridor)
    {t_c t_s t_p v₀ u_p : ℝ} (ht_cs : t_c < t_s) (ht_sp : t_s ≤ t_p)
    (hv_max : v₀ ≤ c.vMax) (hu_neg : u_p < 0) :
    StateControlBoundsOn c (bangCoastVel t_c t_s v₀ u_p) (bangCoastControl t_s u_p) t_c t_p ↔
      c.uMin ≤ u_p ∧ c.vMin ≤ v₀ + u_p * (t_s - t_c) := by
  rw [stateControlBoundsOn_def]
  constructor
  · rintro ⟨hv, hu⟩
    have htc_mem : t_c ∈ Icc t_c t_p := ⟨le_rfl, ht_cs.le.trans ht_sp⟩
    have hts_mem : t_s ∈ Icc t_c t_p := ⟨ht_cs.le, ht_sp⟩
    have hu_le := (hu t_c htc_mem).1
    rw [bangCoastControl_apply_le ht_cs.le] at hu_le
    have hv_le := (hv t_s hts_mem).1
    rw [bangCoastVel_apply_le le_rfl] at hv_le
    exact ⟨hu_le, hv_le⟩
  · rintro ⟨hu_min, hv_min⟩
    refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · rcases le_or_gt t t_s with hle | hgt
      · rw [bangCoastVel_apply_le hle]
        have h1 : u_p * (t_s - t_c) ≤ u_p * (t - t_c) :=
          mul_le_mul_of_nonpos_left (sub_le_sub_right hle t_c) hu_neg.le
        have h2 : u_p * (t - t_c) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hu_neg.le (sub_nonneg.mpr ht.1)
        exact ⟨by linarith, by linarith⟩
      · rw [bangCoastVel_apply_gt hgt]
        have h2 : u_p * (t_s - t_c) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hu_neg.le (sub_nonneg.mpr ht_cs.le)
        exact ⟨hv_min, by linarith⟩
    · rcases le_or_gt t t_s with hle | hgt
      · rw [bangCoastControl_apply_le hle]
        exact ⟨hu_min, hu_neg.le.trans c.uMax_pos.le⟩
      · rw [bangCoastControl_apply_gt hgt]
        exact ⟨c.uMin_neg.le, c.uMax_pos.le⟩

private lemma uMin_le_multiCavTransitionInput_iff {u_min Δ_tc τ_t C₁ : ℝ}
    (hu_min : u_min < 0) (hΔ : 0 < Δ_tc) (hC₁ : 0 ≤ C₁) (hτ_gap : 2 * C₁ < τ_t) :
    u_min ≤ multiCavTransitionInput Δ_tc τ_t C₁ ↔
      C₁ + Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / u_min) ≤ τ_t := by
  have hτ_pos : 0 < τ_t := by linarith
  have hgap_pos : 0 < τ_t - 2 * C₁ := sub_pos.mpr hτ_gap
  have hden_pos : 0 < τ_t * (τ_t - 2 * C₁) := mul_pos hτ_pos hgap_pos
  have hdiv_neg : 2 * Δ_tc / u_min < 0 := div_neg_of_pos_of_neg (by linarith) hu_min
  have hsq_nonneg : 0 ≤ C₁ ^ 2 := sq_nonneg C₁
  have hrad_nonneg : 0 ≤ C₁ ^ 2 - 2 * Δ_tc / u_min := by linarith
  have hu_ne : u_min ≠ 0 := hu_min.ne
  have hid :
      ((τ_t - C₁) ^ 2 - (C₁ ^ 2 - 2 * Δ_tc / u_min)) * (-u_min) =
        -2 * Δ_tc - u_min * (τ_t * (τ_t - 2 * C₁)) := by
    field_simp
    ring
  have hpos_neg_u : 0 < -u_min := neg_pos.mpr hu_min
  rw [multiCavTransitionInput_def, le_div_iff₀ hden_pos]
  constructor
  · intro h
    have hdiff : 0 ≤ -2 * Δ_tc - u_min * (τ_t * (τ_t - 2 * C₁)) := sub_nonneg.mpr h
    have hsq_diff : 0 ≤ (τ_t - C₁) ^ 2 - (C₁ ^ 2 - 2 * Δ_tc / u_min) := by
      by_contra hlt
      push Not at hlt
      have hmul : ((τ_t - C₁) ^ 2 - (C₁ ^ 2 - 2 * Δ_tc / u_min)) * (-u_min) < 0 :=
        mul_neg_of_neg_of_pos hlt hpos_neg_u
      linarith
    have hsqrt : Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / u_min) ≤ τ_t - C₁ := by
      calc
        Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / u_min)
            ≤ Real.sqrt ((τ_t - C₁) ^ 2) := Real.sqrt_le_sqrt (sub_nonneg.mp hsq_diff)
        _ = τ_t - C₁ := Real.sqrt_sq (by linarith)
    linarith
  · intro h
    have hsqrt : Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / u_min) ≤ τ_t - C₁ := by linarith
    have hsq : C₁ ^ 2 - 2 * Δ_tc / u_min ≤ (τ_t - C₁) ^ 2 := by
      calc
        C₁ ^ 2 - 2 * Δ_tc / u_min
            = (Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / u_min)) ^ 2 := (Real.sq_sqrt hrad_nonneg).symm
        _ ≤ (τ_t - C₁) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (C₁ ^ 2 - 2 * Δ_tc / u_min)]) hsqrt
    have hmul : 0 ≤ ((τ_t - C₁) ^ 2 - (C₁ ^ 2 - 2 * Δ_tc / u_min)) * (-u_min) :=
      mul_nonneg (sub_nonneg.mpr hsq) hpos_neg_u.le
    linarith

private lemma vMin_le_endVel_iff {v_min v₁_tc Δ_tc τ_t C₁ : ℝ}
    (hv : v_min < v₁_tc) (hC₁ : 0 ≤ C₁) (hτ_gap : 2 * C₁ < τ_t) :
    v_min ≤ v₁_tc + multiCavTransitionInput Δ_tc τ_t C₁ * τ_t ↔
      2 * C₁ + 2 * Δ_tc / (v₁_tc - v_min) ≤ τ_t := by
  have hτ_pos : 0 < τ_t := by linarith
  have hgap_pos : 0 < τ_t - 2 * C₁ := sub_pos.mpr hτ_gap
  have hv_pos : 0 < v₁_tc - v_min := sub_pos.mpr hv
  have hτ_ne : τ_t ≠ 0 := hτ_pos.ne'
  have hgap_ne : τ_t - 2 * C₁ ≠ 0 := hgap_pos.ne'
  have hv_ne : v₁_tc - v_min ≠ 0 := hv_pos.ne'
  rw [multiCavTransitionInput_def]
  have hid1 :
      (v₁_tc + -2 * Δ_tc / (τ_t * (τ_t - 2 * C₁)) * τ_t - v_min) * (τ_t - 2 * C₁) =
        (v₁_tc - v_min) * (τ_t - 2 * C₁) - 2 * Δ_tc := by
    field_simp
    ring
  have hid2 :
      (τ_t - (2 * C₁ + 2 * Δ_tc / (v₁_tc - v_min))) * (v₁_tc - v_min) =
        (v₁_tc - v_min) * (τ_t - 2 * C₁) - 2 * Δ_tc := by
    field_simp
    ring
  constructor
  · intro h
    have hmul : 0 ≤ (v₁_tc - v_min) * (τ_t - 2 * C₁) - 2 * Δ_tc := by
      rw [← hid1]
      exact mul_nonneg (sub_nonneg.mpr h) hgap_pos.le
    have hdiv : 0 ≤ τ_t - (2 * C₁ + 2 * Δ_tc / (v₁_tc - v_min)) := by
      by_contra hlt
      push Not at hlt
      have hneg : (τ_t - (2 * C₁ + 2 * Δ_tc / (v₁_tc - v_min))) * (v₁_tc - v_min) < 0 :=
        mul_neg_of_neg_of_pos hlt hv_pos
      linarith
    linarith
  · intro h
    have hmul : 0 ≤ (v₁_tc - v_min) * (τ_t - 2 * C₁) - 2 * Δ_tc := by
      rw [← hid2]
      exact mul_nonneg (sub_nonneg.mpr h) hv_pos.le
    have hdiv : 0 ≤ v₁_tc + -2 * Δ_tc / (τ_t * (τ_t - 2 * C₁)) * τ_t - v_min := by
      by_contra hlt
      push Not at hlt
      have hneg :
          (v₁_tc + -2 * Δ_tc / (τ_t * (τ_t - 2 * C₁)) * τ_t - v_min) * (τ_t - 2 * C₁) < 0 :=
        mul_neg_of_neg_of_pos hlt hgap_pos
      linarith
    linarith

private lemma bangCoastPos_sub_le_controlLength_iff (c : MixedTrafficCorridor)
    {Δ_tc v₁_tc C₁ τ_t : ℝ} (p₁_tc : ℝ)
    (hΔ : 0 < Δ_tc) (hC₁ : 0 ≤ C₁) (hv : 0 < v₁_tc) (hτ_gap : 2 * C₁ < τ_t) :
    let t_c := c.entryControlTime
    let t_s := t_c + τ_t
    let t_p := t_c + τ_t + c.stabilizationDuration
    let u_p := multiCavTransitionInput Δ_tc τ_t C₁
    bangCoastPos t_c t_s p₁_tc v₁_tc u_p t_p - p₁_tc ≤ c.controlLength ↔
      τ_t ≤ multiUpperBound c Δ_tc v₁_tc C₁ := by
  intro t_c t_s t_p u_p
  have hτ_pos : 0 < τ_t := by linarith
  have hgap_pos : 0 < τ_t - 2 * C₁ := sub_pos.mpr hτ_gap
  have hts_le_tp : t_s ≤ t_p := by
    dsimp only [t_s, t_p]
    linarith [c.stabilizationDuration_nonneg]
  rw [bangCoastPos_apply_ge hts_le_tp]
  have hts_tc : t_s - t_c = τ_t := by dsimp only [t_s]; ring
  have htp_ts : t_p - t_s = c.stabilizationDuration := by dsimp only [t_s, t_p]; ring
  rw [hts_tc, htp_ts]
  set phi3 := multiPhi3 c Δ_tc v₁_tc C₁
  set phi4 := multiPhi4 c Δ_tc v₁_tc C₁
  set D := phi3 ^ 2 + 4 * phi4
  have hD_pos : 0 < D := multiDiscriminant_pos c hΔ hv hC₁
  have hτ_ne : τ_t ≠ 0 := hτ_pos.ne'
  have hgap_ne : τ_t - 2 * C₁ ≠ 0 := hgap_pos.ne'
  have hv_ne : v₁_tc ≠ 0 := hv.ne'
  have hpoly :
      (p₁_tc + v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
          (v₁_tc + u_p * τ_t) * c.stabilizationDuration - p₁_tc - c.controlLength) *
          (τ_t - 2 * C₁) =
        v₁_tc * (τ_t ^ 2 - phi3 * τ_t - phi4) := by
    dsimp only [u_p, phi3, phi4]
    rw [multiCavTransitionInput_def, multiPhi3_def, multiPhi4_def, multiControlZoneMargin_def]
    field_simp
    ring
  have hquad_iff :
      p₁_tc + v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
          (v₁_tc + u_p * τ_t) * c.stabilizationDuration - p₁_tc ≤ c.controlLength ↔
        τ_t ^ 2 - phi3 * τ_t - phi4 ≤ 0 := by
    constructor
    · intro h
      have hmul :
          (p₁_tc + v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
              (v₁_tc + u_p * τ_t) * c.stabilizationDuration - p₁_tc - c.controlLength) *
              (τ_t - 2 * C₁) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hgap_pos.le
      rw [hpoly] at hmul
      by_contra hgt
      push Not at hgt
      have hpos : 0 < v₁_tc * (τ_t ^ 2 - phi3 * τ_t - phi4) := mul_pos hv hgt
      linarith
    · intro h
      have hmul : v₁_tc * (τ_t ^ 2 - phi3 * τ_t - phi4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hv.le h
      rw [← hpoly] at hmul
      by_contra hgt
      push Not at hgt
      have hpos :
          0 < (p₁_tc + v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
            (v₁_tc + u_p * τ_t) * c.stabilizationDuration - p₁_tc - c.controlLength) *
            (τ_t - 2 * C₁) :=
        mul_pos (sub_pos.mpr hgt) hgap_pos
      linarith
  set r_minus := (phi3 - Real.sqrt D) / 2
  set r_plus := (phi3 + Real.sqrt D) / 2
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hfact : τ_t ^ 2 - phi3 * τ_t - phi4 = (τ_t - r_minus) * (τ_t - r_plus) := by
    dsimp only [r_minus, r_plus]
    calc
      τ_t ^ 2 - phi3 * τ_t - phi4
          = (τ_t - phi3 / 2) ^ 2 - D / 4 := by dsimp only [D]; ring
      _ = (τ_t - phi3 / 2) ^ 2 - Real.sqrt D ^ 2 / 4 := by rw [hsqrt_sq]
      _ = (τ_t - (phi3 - Real.sqrt D) / 2) * (τ_t - (phi3 + Real.sqrt D) / 2) := by ring
  have hr_minus_le : r_minus ≤ 2 * C₁ := by
    have hsqrt_ge : phi3 - 4 * C₁ ≤ Real.sqrt D := by
      rcases le_or_gt (phi3 - 4 * C₁) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg D)
      · have hsq_diff :
            D - (phi3 - 4 * C₁) ^ 2 =
              8 * Δ_tc * (c.stabilizationDuration + C₁) / v₁_tc := by
          dsimp only [D, phi3, phi4]
          rw [multiPhi3_def, multiPhi4_def, multiControlZoneMargin_def]
          field_simp
          ring
        have hnonneg : 0 ≤ D - (phi3 - 4 * C₁) ^ 2 := by
          rw [hsq_diff]
          have hsum : 0 ≤ c.stabilizationDuration + C₁ :=
            add_nonneg c.stabilizationDuration_nonneg hC₁
          positivity
        have hle_sqrt := Real.sqrt_le_sqrt (sub_nonneg.mp hnonneg)
        rwa [Real.sqrt_sq hgt.le] at hle_sqrt
    dsimp only [r_minus]
    linarith
  have hleft_pos : 0 < τ_t - r_minus := by linarith
  rw [hquad_iff, hfact, multiUpperBound_def]
  change (τ_t - r_minus) * (τ_t - r_plus) ≤ 0 ↔ τ_t ≤ r_plus
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hpos : 0 < (τ_t - r_minus) * (τ_t - r_plus) := mul_pos hleft_pos (sub_pos.mpr hgt)
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hleft_pos.le (sub_nonpos.mpr h)

/-- Feasibility equivalence for the multi-vehicle platoon transition duration `τ^t`:
`multiLowerBound ≤ τ^t ≤ multiUpperBound` holds if and only if `τ^t > 2 C_1`, the bang-coast
CAV trajectory satisfies all speed and acceleration bounds on `[t^c, t^p]`, and the CAV completes
platoon formation within the control zone (`p_1(t^p) - p_1(t^c) ≤ L_c`;
Theorem 4, Eq. (19), `LCSS_revision_FINAL.tex:437-455`). -/
theorem feasible_transitionDuration_iff_multiVehicle (c : MixedTrafficCorridor)
    {Δ_tc v₁_tc C₁ τ_t : ℝ} (p₁_tc : ℝ)
    (hΔ : 0 < Δ_tc) (hC₁ : 0 ≤ C₁) (hv_min : c.vMin < v₁_tc) (hv_max : v₁_tc ≤ c.vMax)
    (hτ_pos : 0 < τ_t) :
    let u_p := multiCavTransitionInput Δ_tc τ_t C₁
    let t_p := c.entryControlTime + τ_t + c.stabilizationDuration
    (multiLowerBound c Δ_tc v₁_tc C₁ ≤ τ_t ∧ τ_t ≤ multiUpperBound c Δ_tc v₁_tc C₁) ↔
      (2 * C₁ < τ_t ∧
        StateControlBoundsOn c
          (bangCoastVel c.entryControlTime (c.entryControlTime + τ_t) v₁_tc u_p)
          (bangCoastControl (c.entryControlTime + τ_t) u_p)
          c.entryControlTime t_p ∧
        bangCoastPos c.entryControlTime (c.entryControlTime + τ_t) p₁_tc v₁_tc u_p t_p - p₁_tc ≤
          c.controlLength) := by
  intro u_p t_p
  set t_c := c.entryControlTime
  set t_s := t_c + τ_t
  have ht_cs : t_c < t_s := by dsimp only [t_s]; linarith
  have ht_sp : t_s ≤ t_p := by
    dsimp only [t_s, t_p]
    linarith [c.stabilizationDuration_nonneg]
  have hv_pos : 0 < v₁_tc := c.vMin_pos.trans hv_min
  have hts_tc : t_s - t_c = τ_t := by dsimp only [t_s]; ring
  constructor
  · rintro ⟨hlb, hub⟩
    have hgap : 2 * C₁ < τ_t := by
      have hterm2 : 2 * C₁ + 2 * Δ_tc / (v₁_tc - c.vMin) ≤ τ_t :=
        (le_max_right _ _).trans (by rwa [← multiLowerBound_def])
      have hdiv_pos : 0 < 2 * Δ_tc / (v₁_tc - c.vMin) :=
        div_pos (by linarith) (sub_pos.mpr hv_min)
      linarith
    have hu_neg : u_p < 0 := by
      dsimp only [u_p]
      rw [multiCavTransitionInput_def]
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hτ_pos (sub_pos.mpr hgap))
    rw [multiLowerBound_def, max_le_iff] at hlb
    have hu_min : c.uMin ≤ u_p :=
      (uMin_le_multiCavTransitionInput_iff c.uMin_neg hΔ hC₁ hgap).mpr hlb.1
    have hv_end : c.vMin ≤ v₁_tc + u_p * (t_s - t_c) := by
      rw [hts_tc]
      exact (vMin_le_endVel_iff hv_min hC₁ hgap).mpr hlb.2
    have hsc : StateControlBoundsOn c (bangCoastVel t_c t_s v₁_tc u_p)
        (bangCoastControl t_s u_p) t_c t_p :=
      (stateControlBoundsOn_bangCoast_iff c ht_cs ht_sp hv_max hu_neg).mpr ⟨hu_min, hv_end⟩
    have hpos_le : bangCoastPos t_c t_s p₁_tc v₁_tc u_p t_p - p₁_tc ≤ c.controlLength :=
      (bangCoastPos_sub_le_controlLength_iff c p₁_tc hΔ hC₁ hv_pos hgap).mpr hub
    exact ⟨hgap, hsc, hpos_le⟩
  · rintro ⟨hgap, hsc, hpos_le⟩
    have hu_neg : u_p < 0 := by
      dsimp only [u_p]
      rw [multiCavTransitionInput_def]
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hτ_pos (sub_pos.mpr hgap))
    obtain ⟨hu_min, hv_end⟩ :=
      (stateControlBoundsOn_bangCoast_iff c ht_cs ht_sp hv_max hu_neg).mp hsc
    rw [hts_tc] at hv_end
    have hlb1 : C₁ + Real.sqrt (C₁ ^ 2 - 2 * Δ_tc / c.uMin) ≤ τ_t :=
      (uMin_le_multiCavTransitionInput_iff c.uMin_neg hΔ hC₁ hgap).mp hu_min
    have hlb2 : 2 * C₁ + 2 * Δ_tc / (v₁_tc - c.vMin) ≤ τ_t :=
      (vMin_le_endVel_iff hv_min hC₁ hgap).mp hv_end
    have hlb : multiLowerBound c Δ_tc v₁_tc C₁ ≤ τ_t := by
      rw [multiLowerBound_def]
      exact max_le hlb1 hlb2
    have hub : τ_t ≤ multiUpperBound c Δ_tc v₁_tc C₁ :=
      (bangCoastPos_sub_le_controlLength_iff c p₁_tc hΔ hC₁ hv_pos hgap).mp hpos_le
    exact ⟨hlb, hub⟩

/-- Reduction of `multiLowerBound` at `C_1 = 0` to the two-vehicle transition duration lower
bound. -/
theorem multiLowerBound_zero (c : MixedTrafficCorridor) (Δ_tc v₁_tc : ℝ) :
    multiLowerBound c Δ_tc v₁_tc 0 =
      max (Real.sqrt (-2 * Δ_tc / c.uMin)) (2 * Δ_tc / (v₁_tc - c.vMin)) := by
  rw [multiLowerBound_def c]
  ring_nf

/-- Reduction of `multiUpperBound` at `C_1 = 0` to the two-vehicle transition duration upper
bound. -/
theorem multiUpperBound_zero (c : MixedTrafficCorridor) (Δ_tc v₁_tc : ℝ) :
    let phi1 := (c.controlLength + Δ_tc - v₁_tc * c.stabilizationDuration) / v₁_tc
    let phi2 := 2 * Δ_tc * c.stabilizationDuration / v₁_tc
    multiUpperBound c Δ_tc v₁_tc 0 =
      (phi1 + Real.sqrt (phi1 ^ 2 + 4 * phi2)) / 2 := by
  rw [multiUpperBound_def, multiPhi3_def, multiPhi4_def, multiControlZoneMargin_def]
  ring_nf

/-- Two-vehicle (`N = 2`, `C_1 = 0`) reduction of the multi-vehicle transition duration lower and
upper bounds. -/
theorem multiBounds_twoVehicle_reduction (c : MixedTrafficCorridor) (ρ : ℕ → ℝ)
    (Δ_tc v₁_tc : ℝ) :
    let C₁ := multiCumulativeTimeGap 2 ρ
    let phi1 := (c.controlLength + Δ_tc - v₁_tc * c.stabilizationDuration) / v₁_tc
    let phi2 := 2 * Δ_tc * c.stabilizationDuration / v₁_tc
    C₁ = 0 ∧
      multiLowerBound c Δ_tc v₁_tc C₁ =
        max (Real.sqrt (-2 * Δ_tc / c.uMin)) (2 * Δ_tc / (v₁_tc - c.vMin)) ∧
      multiUpperBound c Δ_tc v₁_tc C₁ =
        (phi1 + Real.sqrt (phi1 ^ 2 + 4 * phi2)) / 2 := by
  have hC₁ : multiCumulativeTimeGap 2 ρ = 0 := multiCumulativeTimeGap_two ρ
  refine ⟨hC₁, ?_, ?_⟩
  · rw [hC₁]
    exact multiLowerBound_zero c Δ_tc v₁_tc
  · rw [hC₁]
    exact multiUpperBound_zero c Δ_tc v₁_tc

/-! ### 4. Intended-Domain Non-Vacuity Witnesses (`N = 2` and Section IV `N = 3`) -/

/-- Non-degenerate two-vehicle (`N = 2`) intended-domain witness on `twoVehicleCorridor`
(`δ_2(t^c) = 50`, `τ^t = 20`, `u_p = -1/4`, `v_1(t^s) = 25`,
`p_1(t^p) - p_1(t^c) = 675 ≤ 1000`), verifying joint satisfiability of all dynamics,
state/control bounds, transition duration bounds, and platoon gap completion. -/
theorem twoVehicle_nonvacuity_witness :
    let c := twoVehicleCorridor
    let N : ℕ := 2
    let ρ : ℕ → ℝ := fun _ ↦ 1
    let t_c := c.entryControlTime
    let τ_t : ℝ := 20
    let t_s := t_c + τ_t
    let t_p := t_c + τ_t + c.stabilizationDuration
    let u_p := multiCavTransitionInput 50 τ_t (multiCumulativeTimeGap N ρ)
    let p : ℕ → ℝ → ℝ := fun i ↦
      if i = 1 then bangCoastPos t_c t_s 200 c.vMax u_p
      else bangCoastPos t_c t_s 114 c.vMax 0
    let v : ℕ → ℝ → ℝ := fun i ↦
      if i = 1 then bangCoastVel t_c t_s c.vMax u_p
      else bangCoastVel t_c t_s c.vMax 0
    let u : ℕ → ℝ → ℝ := fun i ↦
      if i = 1 then bangCoastControl t_s u_p
      else bangCoastControl t_s 0
    u_p = -1 / 4 ∧
      v 1 t_s = 25 ∧
      p 1 t_p - p 1 t_c = 675 ∧
      p 1 t_p - p 1 t_c ≤ c.controlLength ∧
      t_p ≤ c.exitControlTime ∧
      multiLowerBound c 50 c.vMax (multiCumulativeTimeGap N ρ) ≤ τ_t ∧
      τ_t ≤ multiUpperBound c 50 c.vMax (multiCumulativeTimeGap N ρ) ∧
      (∀ i ∈ Finset.Icc 1 N,
        DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime) ∧
      StateControlBoundsOn c (v 1) (u 1) c.entryControlTime t_p ∧
      cumulativePlatoonGap c N ρ p v t_c = 50 ∧
      cumulativePlatoonGap c N ρ p v t_s = 0 := by
  intro c N ρ t_c τ_t t_s t_p u_p p v u
  have htc : c.entryControlTime = 10 := rfl
  have hvmin : c.vMin = 24 := rfl
  have hvmax : c.vMax = 30 := rfl
  have humin : c.uMin = -3 := rfl
  have hlc : c.vehLength = 4 := rfl
  have hs0 : c.standstillGap = 2 := rfl
  have hLc : c.controlLength = 1000 := rfl
  have hτs : c.stabilizationDuration = 5 := by
    rw [MixedTrafficCorridor.stabilizationDuration_def]
    have h1 : c.maxDelay = 1 := rfl
    have h2 : c.responseTime = 4 := rfl
    rw [h1, h2]
    norm_num
  have hC₁ : multiCumulativeTimeGap N ρ = 0 := multiCumulativeTimeGap_two ρ
  have htc_le_ts : t_c ≤ t_s := by dsimp only [t_s]; linarith [show (0 : ℝ) ≤ τ_t by norm_num]
  have hu_p : u_p = -1 / 4 := by
    dsimp only [u_p]
    rw [hC₁, multiCavTransitionInput_def]
    norm_num [τ_t]
  have hv1_s : v 1 t_s = 25 := by
    dsimp only [v]
    split_ifs
    · rw [bangCoastVel_apply_le le_rfl, hu_p, hvmax]
      have hsub : t_s - t_c = τ_t := by dsimp only [t_s]; ring
      rw [hsub]
      norm_num [τ_t]
    · norm_num at *
  have hp1_diff : p 1 t_p - p 1 t_c = 675 := by
    dsimp only [p]
    have hts_le_tp : t_s ≤ t_p := by dsimp only [t_s, t_p]; linarith
    split_ifs
    · rw [bangCoastPos_apply_ge hts_le_tp, bangCoastPos_apply_le htc_le_ts, hu_p, hvmax]
      have h1 : t_s - t_c = τ_t := by dsimp only [t_s]; ring
      have h2 : t_p - t_s = c.stabilizationDuration := by dsimp only [t_s, t_p]; ring
      rw [h1, h2, hτs]
      norm_num [τ_t]
    · norm_num at *
  have hpos_le : p 1 t_p - p 1 t_c ≤ c.controlLength := by linarith
  have htp_le : t_p ≤ c.exitControlTime := by
    have htf : c.exitControlTime = 60 := rfl
    dsimp only [t_p]
    linarith
  have hlb : multiLowerBound c 50 c.vMax (multiCumulativeTimeGap N ρ) ≤ τ_t := by
    rw [hC₁, multiLowerBound_def, humin, hvmax, hvmin, max_le_iff]
    constructor
    · have hsqrt : Real.sqrt (0 ^ 2 - 2 * 50 / (-3 : ℝ)) ≤ 20 := by
        calc
          Real.sqrt (0 ^ 2 - 2 * 50 / (-3 : ℝ))
              ≤ Real.sqrt (20 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 20 := Real.sqrt_sq (by norm_num)
      linarith
    · norm_num [τ_t]
  have hub : τ_t ≤ multiUpperBound c 50 c.vMax (multiCumulativeTimeGap N ρ) := by
    rw [hC₁, multiUpperBound_def, multiPhi3_def, multiPhi4_def, multiControlZoneMargin_def,
      hLc, hvmax, hτs]
    have hphi3 : (2 * 0 * 30 + 50 + (1000 - 30 * 5)) / (30 : ℝ) = 30 := by norm_num
    have hphi4 : (2 * 50 * 5 - 2 * 0 * (1000 - 30 * 5)) / (30 : ℝ) = 50 / 3 := by norm_num
    rw [hphi3, hphi4]
    have hsqrt : (10 : ℝ) ≤ Real.sqrt (30 ^ 2 + 4 * (50 / 3)) := by
      calc
        (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (30 ^ 2 + 4 * (50 / 3)) := Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hdi : ∀ i ∈ Finset.Icc 1 N,
      DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime := by
    intro i _
    dsimp only [p, v, u]
    split_ifs
    · exact doubleIntegratorOn_bangCoast t_c t_s 200 c.vMax u_p c.entryControlTime c.exitControlTime
    · exact doubleIntegratorOn_bangCoast t_c t_s 114 c.vMax 0 c.entryControlTime c.exitControlTime
  have hsc : StateControlBoundsOn c (v 1) (u 1) c.entryControlTime t_p := by
    have hiff := (feasible_transitionDuration_iff_multiVehicle c 200 (by norm_num : (0 : ℝ) < 50)
      (by rw [hC₁]) (by linarith) le_rfl (by norm_num : 0 < τ_t)).mp ⟨hlb, hub⟩
    dsimp only [v, u]
    split_ifs
    · exact hiff.2.1
    · norm_num at *
  have hgap_tc : cumulativePlatoonGap c N ρ p v t_c = 50 := by
    rw [cumulativePlatoonGap_apply]
    have hIcc : Finset.Icc 2 2 = {2} := by decide
    have hp1_eq : p 1 = bangCoastPos t_c t_s 200 c.vMax u_p := rfl
    have hp2_eq : p 2 = bangCoastPos t_c t_s 114 c.vMax 0 := rfl
    have hv2_eq : v 2 = bangCoastVel t_c t_s c.vMax 0 := rfl
    have hρ2 : ρ 2 = 1 := rfl
    dsimp only [N]
    rw [hIcc, Finset.sum_singleton, hp1_eq, hp2_eq, hv2_eq, hρ2,
      bangCoastPos_apply_le htc_le_ts, bangCoastPos_apply_le htc_le_ts,
      bangCoastVel_apply_le htc_le_ts, hvmax, hs0, hlc]
    ring
  have hgap_ts : cumulativePlatoonGap c N ρ p v t_s = 0 := by
    have hsub : Icc t_c t_s ⊆ Icc c.entryControlTime c.exitControlTime :=
      Icc_subset_Icc_right (by dsimp only [t_s]; linarith)
    have h1_di : DoubleIntegratorOn (p 1) (v 1) (u 1) t_c t_s :=
      (hdi 1 (by decide)).mono hsub
    have h2_di : DoubleIntegratorOn (p 2) (v 2) (u 2) t_c t_s :=
      (hdi 2 (by decide)).mono hsub
    have hv1_eq : v 1 = bangCoastVel t_c t_s c.vMax u_p := rfl
    have hv2_eq : v 2 = bangCoastVel t_c t_s c.vMax 0 := rfl
    have hu1_eq : u 1 = bangCoastControl t_s u_p := rfl
    have h1_acc : ∀ t ∈ Ioo t_c t_s \ (({t_s} : Finset ℝ) : Set ℝ), u 1 t = u_p := by
      intro t ht
      rw [hu1_eq]
      exact bangCoastControl_apply_le ht.1.2.le
    have h2_vel : ∀ t ∈ Icc t_c t_s, v 2 t = v 2 t_c := by
      intro t ht
      rw [hv2_eq, bangCoastVel_apply_le ht.2, bangCoastVel_apply_le htc_le_ts]
      ring
    have hinit : ∀ j ∈ Finset.Icc 1 2, v j t_c = v 1 t_c := by
      intro j hj
      fin_cases hj
      · rfl
      · rw [hv2_eq, hv1_eq, bangCoastVel_apply_le htc_le_ts, bangCoastVel_apply_le htc_le_ts]
        ring
    have htrans : ∀ j ∈ Finset.Icc 2 (2 - 1), v j t_s = v 1 t_s := by
      intro j hj
      simp at hj
    have heq := cumulativePlatoonGap_at_transition c (by norm_num : 2 ≤ N) ρ p v u
      (u_p := u_p) (F₁ := ({t_s} : Finset ℝ))
      (by dsimp only [t_s]; linarith [show (0 : ℝ) ≤ τ_t by norm_num])
      h1_di h1_acc h2_di h2_vel hinit htrans
    have hsub_ts : t_s - t_c = τ_t := by dsimp only [t_s]; ring
    rw [hsub_ts, hgap_tc, hC₁, hu_p] at heq
    linarith
  exact ⟨hu_p, hv1_s, hp1_diff, hpos_le, htp_le, hlb, hub, hdi, hsc, hgap_tc, hgap_ts⟩

/-- Non-degenerate three-vehicle (`N = 3`) intended-domain witness on `sectionFourCorridor`
(`v_max = 30`, `v_min = 24`, `u_min = -3`, `u_max = 2`, `l_c = 4`, `s_0 = 2`, `τ^s = 5`,
`τ^t = 42.2`, `t^s = t^c + 42.2 = 52.2 ≤ 60`, `t^p = t^s + 5 = 57.2 ≤ 60`, `p_1(t^c) = 200`,
`p_2(t^c) = 100`, `p_3(t^c) = 0`, `ρ_2 = 1`, `ρ_3 = 1.5`, `Δ(t^c) = 113`, `C_1 = 1`, `C_2 = 1150`,
`φ_3 = 44.1`, `φ_4 = -39 < 0`), verifying joint satisfiability of all hypotheses and conclusions
of the multi-vehicle transition control law and feasibility bounds even when `φ_4 < 0`. -/
theorem sectionFour_threeVehicle_witness :
    let c := sectionFourCorridor
    let N : ℕ := 3
    let ρ : ℕ → ℝ := fun j ↦ if j = 2 then 1 else 3 / 2
    let t_c := c.entryControlTime
    let τ_t : ℝ := 422 / 10
    let t_s := t_c + τ_t
    let t_p := t_c + τ_t + c.stabilizationDuration
    let Δ_tc : ℝ := 113
    let C₁ := multiCumulativeTimeGap N ρ
    let C₂ := multiControlZoneMargin c c.vMax
    let phi3 := multiPhi3 c Δ_tc c.vMax C₁
    let phi4 := multiPhi4 c Δ_tc c.vMax C₁
    let u_p := multiCavTransitionInput Δ_tc τ_t C₁
    let p : ℕ → ℝ → ℝ := fun i ↦
      if i = 1 then bangCoastPos t_c t_s 200 c.vMax u_p
      else if i = 2 then bangCoastPos t_c t_s 100 c.vMax u_p
      else bangCoastPos t_c t_s 0 c.vMax 0
    let v : ℕ → ℝ → ℝ := fun i ↦
      if i = 1 then bangCoastVel t_c t_s c.vMax u_p
      else if i = 2 then bangCoastVel t_c t_s c.vMax u_p
      else bangCoastVel t_c t_s c.vMax 0
    let u : ℕ → ℝ → ℝ := fun i ↦
      if i = 1 then bangCoastControl t_s u_p
      else if i = 2 then bangCoastControl t_s u_p
      else bangCoastControl t_s 0
    C₁ = 1 ∧
      C₂ = 1150 ∧
      phi3 = 441 / 10 ∧
      phi4 = -39 ∧
      phi4 < 0 ∧
      0 < phi3 ^ 2 + 4 * phi4 ∧
      t_s = 522 / 10 ∧
      t_s ≤ c.exitControlTime ∧
      t_p ≤ c.exitControlTime ∧
      2 * C₁ < τ_t ∧
      u_p < 0 ∧
      multiLowerBound c Δ_tc c.vMax C₁ ≤ τ_t ∧
      τ_t ≤ multiUpperBound c Δ_tc c.vMax C₁ ∧
      (∀ i ∈ Finset.Icc 1 N,
        DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime) ∧
      StateControlBoundsOn c (v 1) (u 1) c.entryControlTime t_p ∧
      p 1 t_p - p 1 t_c ≤ c.controlLength ∧
      cumulativePlatoonGap c N ρ p v t_c = Δ_tc ∧
      cumulativePlatoonGap c N ρ p v t_s = 0 := by
  intro c N ρ t_c τ_t t_s t_p Δ_tc C₁ C₂ phi3 phi4 u_p p v u
  have htc : c.entryControlTime = 10 := rfl
  have hvmin : c.vMin = 24 := rfl
  have hvmax : c.vMax = 30 := rfl
  have humin : c.uMin = -3 := rfl
  have hlc : c.vehLength = 4 := rfl
  have hs0 : c.standstillGap = 2 := rfl
  have hLc : c.controlLength = 1300 := rfl
  have hτs : c.stabilizationDuration = 5 := by
    rw [MixedTrafficCorridor.stabilizationDuration_def]
    have h1 : c.maxDelay = 1 := rfl
    have h2 : c.responseTime = 4 := rfl
    rw [h1, h2]
    norm_num
  have htc_le_ts : t_c ≤ t_s := by dsimp only [t_s]; linarith [show (0 : ℝ) ≤ τ_t by norm_num]
  have hC₁ : C₁ = 1 := by
    dsimp only [C₁]
    rw [multiCumulativeTimeGap_def]
    have hIcc : Finset.Icc 2 (3 - 1) = {2} := by decide
    rw [hIcc, Finset.sum_singleton]
    simp [ρ]
  have hC₂ : C₂ = 1150 := by
    dsimp only [C₂]
    rw [multiControlZoneMargin_def, hLc, hvmax, hτs]
    norm_num
  have hphi3 : phi3 = 441 / 10 := by
    dsimp only [phi3]
    rw [multiPhi3_def, multiControlZoneMargin_def, hLc, hvmax, hτs, hC₁]
    norm_num [Δ_tc]
  have hphi4 : phi4 = -39 := by
    dsimp only [phi4]
    rw [multiPhi4_def, multiControlZoneMargin_def, hLc, hvmax, hτs, hC₁]
    norm_num [Δ_tc]
  have hphi4_neg : phi4 < 0 := by linarith
  have hdisc : 0 < phi3 ^ 2 + 4 * phi4 := by
    rw [hphi3, hphi4]
    norm_num
  have hts_eq : t_s = 522 / 10 := by
    dsimp only [t_s, t_c]
    rw [htc]
    norm_num [τ_t]
  have htf : c.exitControlTime = 60 := rfl
  have hts_le : t_s ≤ c.exitControlTime := by linarith
  have htp_le : t_p ≤ c.exitControlTime := by
    dsimp only [t_p]
    linarith
  have hgap : 2 * C₁ < τ_t := by
    rw [hC₁]
    norm_num [τ_t]
  have hu_neg : u_p < 0 := by
    dsimp only [u_p]
    rw [multiCavTransitionInput_def, hC₁]
    norm_num [Δ_tc, τ_t]
  have hlb : multiLowerBound c Δ_tc c.vMax C₁ ≤ τ_t := by
    rw [multiLowerBound_def, hC₁, humin, hvmax, hvmin, max_le_iff]
    constructor
    · have hsqrt : Real.sqrt (1 ^ 2 - 2 * Δ_tc / (-3 : ℝ)) ≤ 412 / 10 := by
        calc
          Real.sqrt (1 ^ 2 - 2 * Δ_tc / (-3 : ℝ))
              ≤ Real.sqrt ((412 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num [Δ_tc])
          _ = 412 / 10 := Real.sqrt_sq (by norm_num)
      linarith
    · norm_num [Δ_tc, τ_t]
  have hub : τ_t ≤ multiUpperBound c Δ_tc c.vMax C₁ := by
    rw [multiUpperBound_def]
    change τ_t ≤ (phi3 + Real.sqrt (phi3 ^ 2 + 4 * phi4)) / 2
    rw [hphi3, hphi4]
    have hsqrt : (403 / 10 : ℝ) ≤ Real.sqrt ((441 / 10 : ℝ) ^ 2 + 4 * (-39)) := by
      calc
        (403 / 10 : ℝ) = Real.sqrt ((403 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((441 / 10 : ℝ) ^ 2 + 4 * (-39)) := Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hdi : ∀ i ∈ Finset.Icc 1 N,
      DoubleIntegratorOn (p i) (v i) (u i) c.entryControlTime c.exitControlTime := by
    intro i _
    dsimp only [p, v, u]
    split_ifs
    · exact doubleIntegratorOn_bangCoast t_c t_s 200 c.vMax u_p c.entryControlTime c.exitControlTime
    · exact doubleIntegratorOn_bangCoast t_c t_s 100 c.vMax u_p c.entryControlTime c.exitControlTime
    · exact doubleIntegratorOn_bangCoast t_c t_s 0 c.vMax 0 c.entryControlTime c.exitControlTime
  have hp1_eq : p 1 = bangCoastPos t_c t_s 200 c.vMax u_p := rfl
  have hp3_eq : p 3 = bangCoastPos t_c t_s 0 c.vMax 0 := rfl
  have hv1_eq : v 1 = bangCoastVel t_c t_s c.vMax u_p := rfl
  have hv2_eq : v 2 = bangCoastVel t_c t_s c.vMax u_p := rfl
  have hv3_eq : v 3 = bangCoastVel t_c t_s c.vMax 0 := rfl
  have hu1_eq : u 1 = bangCoastControl t_s u_p := rfl
  have hiff := (feasible_transitionDuration_iff_multiVehicle c 200 (by norm_num : 0 < Δ_tc)
    (by linarith) (by linarith) le_rfl (by norm_num : 0 < τ_t)).mp ⟨hlb, hub⟩
  have hsc : StateControlBoundsOn c (v 1) (u 1) c.entryControlTime t_p := by
    rw [hv1_eq, hu1_eq]
    exact hiff.2.1
  have hpos_le : p 1 t_p - p 1 t_c ≤ c.controlLength := by
    have htc_self : p 1 t_c = 200 := by
      rw [hp1_eq, bangCoastPos_apply_le htc_le_ts]
      ring
    rw [htc_self, hp1_eq]
    exact hiff.2.2
  have hgap_tc : cumulativePlatoonGap c N ρ p v t_c = Δ_tc := by
    rw [cumulativePlatoonGap_apply]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    have hρ2 : ρ 2 = 1 := rfl
    have hρ3 : ρ 3 = 3 / 2 := rfl
    dsimp only [N]
    rw [hIcc, Finset.sum_pair (by norm_num), hp1_eq, hp3_eq, hv2_eq, hv3_eq, hρ2, hρ3,
      bangCoastPos_apply_le htc_le_ts, bangCoastPos_apply_le htc_le_ts,
      bangCoastVel_apply_le htc_le_ts, bangCoastVel_apply_le htc_le_ts, hvmax, hs0, hlc]
    norm_num [Δ_tc]
  have hgap_ts : cumulativePlatoonGap c N ρ p v t_s = 0 := by
    have hsub : Icc t_c t_s ⊆ Icc c.entryControlTime c.exitControlTime :=
      Icc_subset_Icc_right hts_le
    have h1_di : DoubleIntegratorOn (p 1) (v 1) (u 1) t_c t_s :=
      (hdi 1 (by decide)).mono hsub
    have h3_di : DoubleIntegratorOn (p 3) (v 3) (u 3) t_c t_s :=
      (hdi 3 (by decide)).mono hsub
    have h1_acc : ∀ t ∈ Ioo t_c t_s \ (({t_s} : Finset ℝ) : Set ℝ), u 1 t = u_p := by
      intro t ht
      rw [hu1_eq]
      exact bangCoastControl_apply_le ht.1.2.le
    have h3_vel : ∀ t ∈ Icc t_c t_s, v 3 t = v 3 t_c := by
      intro t ht
      rw [hv3_eq, bangCoastVel_apply_le ht.2, bangCoastVel_apply_le htc_le_ts]
      ring
    have hinit : ∀ j ∈ Finset.Icc 1 3, v j t_c = v 1 t_c := by
      intro j hj
      fin_cases hj
      · rfl
      · rw [hv2_eq, hv1_eq]
      · rw [hv3_eq, hv1_eq, bangCoastVel_apply_le htc_le_ts, bangCoastVel_apply_le htc_le_ts]
        ring
    have htrans : ∀ j ∈ Finset.Icc 2 (3 - 1), v j t_s = v 1 t_s := by
      intro j hj
      have hIcc : Finset.Icc 2 (3 - 1) = {2} := by decide
      rw [hIcc, Finset.mem_singleton] at hj
      subst hj
      rw [hv2_eq, hv1_eq]
    have heq := cumulativePlatoonGap_at_transition c (by norm_num : 2 ≤ N) ρ p v u
      (u_p := u_p) (F₁ := ({t_s} : Finset ℝ))
      (by dsimp only [t_s]; linarith [show (0 : ℝ) ≤ τ_t by norm_num])
      h1_di h1_acc h3_di h3_vel hinit htrans
    have hsub_ts : t_s - t_c = τ_t := by dsimp only [t_s]; ring
    have heq0 : 2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁ = 0 := by
      dsimp only [u_p]
      rw [hC₁, multiCavTransitionInput_def]
      norm_num [Δ_tc, τ_t]
    rw [hsub_ts, hgap_tc] at heq
    change 2 * cumulativePlatoonGap c N ρ p v t_s =
      2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁ at heq
    linarith
  exact ⟨hC₁, hC₂, hphi3, hphi4, hphi4_neg, hdisc, hts_eq, hts_le, htp_le, hgap, hu_neg,
    hlb, hub, hdi, hsc, hpos_le, hgap_tc, hgap_ts⟩

end Papers.arxiv_2103_03393
