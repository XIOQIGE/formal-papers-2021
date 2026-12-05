module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Vujanic, Andrew Hill,
   "Computationally Efficient Dynamic Traffic Optimization Of Railway Systems",
   arXiv:2105.03924, https://arxiv.org/abs/2105.03924. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03924.HorizonComputation
public import Papers.arxiv_2105_03924.StateEvolution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Schedule and Recursive Feasibility

Formalization of the time-shifted schedule `shiftSchedule`, its feasibility over elapsed time
`Δt ≥ 0`, and the recursive feasibility theorems (including warm-starting) in Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.evolveRem`, `Papers.arxiv_2105_03924.isSafeHorizon_evolveRem`:
  remaining safe horizon at the evolved state `evolveState`.
- `Papers.arxiv_2105_03924.shiftSchedule`,
  `Papers.arxiv_2105_03924.isFeasibleSchedule_shiftSchedule`: time-shifted schedule and proof of
  its feasibility for `\mathcal{P}(x', evolveRem x f x')`.
- `Papers.arxiv_2105_03924.recursive_feasibility_step`,
  `Papers.arxiv_2105_03924.recursive_feasibility_alg2`,
  `Papers.arxiv_2105_03924.recursive_feasibility_warmStart`: recursive feasibility across time
  steps for arbitrary non-regressive safe horizons, the safe-horizon algorithm, and warm-started
  adjustment passes.

## Source correspondence

- `main.tex`, Section 4.1 (``):
  Theorem 1 (``), and Section 5.1 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-- Remaining horizon `(x.posIdx i + f i) - x'.posIdx i` after evolution from `(x, f)` to
`x'`. -/
def evolveRem {I : Type*} (x : SystemState I) (f : I → ℕ) (x' : SystemState I) : I → ℕ :=
  fun i ↦ (x.posIdx i + f i) - x'.posIdx i

lemma evolveRem_add {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) (i : I) :
    (evolveState paths hsol Δt).posIdx i +
      evolveRem x f (evolveState paths hsol Δt) i = x.posIdx i + f i := by
  have hle := evolveState_posIdx_le paths hsol Δt i
  dsimp only [evolveRem]
  omega

/-- Remaining horizon `evolveRem x f (evolveState paths hsol Δt)` is a safe horizon for the
evolved state whenever `f` is safe for `x` and `0 ≤ Δt`. -/
theorem isSafeHorizon_evolveRem {I N E : Type*} [Fintype I] [DecidableEq N] [LT I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ}
    (hf : IsSafeHorizon paths x f) {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) :
    IsSafeHorizon paths (evolveState paths hsol Δt)
      (evolveRem x f (evolveState paths hsol Δt)) where
  horizon_valid i := by
    have hrem := (hf.horizon_valid i).1
    have hle := evolveState_posIdx_le paths hsol Δt i
    have hge := evolveState_posIdx_ge paths hsol Δt i
    rw [remLen_def] at hrem ⊢
    refine ⟨by dsimp [evolveRem]; omega, fun hat ↦ ?_⟩
    obtain ⟨hk, _, _, _⟩ := evolveState_onEdge_spec paths hsol hat
    dsimp [evolveRem]
    omega
  terminal_cap n hn := by
    have heq : Finset.univ.filter (fun i ↦ paths.nodeAt i
        ((evolveState paths hsol Δt).posIdx i +
          evolveRem x f (evolveState paths hsol Δt) i) = n) =
        Finset.univ.filter (fun i ↦ paths.nodeAt i (x.posIdx i + f i) = n) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      rw [evolveRem_add paths hsol Δt i]
    rw [heq]
    exact hf.terminal_cap n hn

/-- Time-shifted schedule on `x'` over elapsed time `Δt ≥ 0`. -/
noncomputable def shiftSchedule {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x x' : SystemState I)
    (sol : Schedule I N E) (Δt : ℝ) : Schedule I N E where
  y i r :=
    if r = 0 ∧ x'.atNode i = false then 0
    else sol.y i ((x'.posIdx i - x.posIdx i) + r) - Δt
  zEdge := sol.zEdge
  zNode i j n := by
    classical
    exact if x'.atNode i = true ∧ x'.currentNode paths i = n then true
      else if x'.atNode j = true ∧ x'.currentNode paths j = n then false
      else sol.zNode i j n
  zSlot := sol.zSlot

private lemma shiftSchedule_zNode_left {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x x' : SystemState I} {sol : Schedule I N E} {Δt : ℝ}
    {i j : I} {n : N} (hi : x'.atNode i = true ∧ x'.currentNode paths i = n) :
    (shiftSchedule paths x x' sol Δt).zNode i j n = true := by
  classical
  dsimp only [shiftSchedule]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma shiftSchedule_zNode_right {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x x' : SystemState I} {sol : Schedule I N E} {Δt : ℝ}
    {i j : I} {n : N} (hi : ¬ (x'.atNode i = true ∧ x'.currentNode paths i = n))
    (hj : x'.atNode j = true ∧ x'.currentNode paths j = n) :
    (shiftSchedule paths x x' sol Δt).zNode i j n = false := by
  classical
  dsimp only [shiftSchedule]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

private lemma shiftSchedule_zNode_neither {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x x' : SystemState I} {sol : Schedule I N E} {Δt : ℝ}
    {i j : I} {n : N} (hi : ¬ (x'.atNode i = true ∧ x'.currentNode paths i = n))
    (hj : ¬ (x'.atNode j = true ∧ x'.currentNode paths j = n)) :
    (shiftSchedule paths x x' sol Δt).zNode i j n = sol.zNode i j n := by
  classical
  dsimp only [shiftSchedule]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

private lemma evolveState_y_le_dt_of_atNode_false {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net} {x : SystemState I}
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {j : I}
    (hat : (evolveState paths hsol Δt).atNode j = false) :
    sol.y j ((evolveState paths hsol Δt).posIdx j - x.posIdx j) ≤ Δt := by
  obtain ⟨hk, hlo, _, _⟩ := evolveState_onEdge_spec paths hsol hat
  by_cases hk0 : (evolveState paths hsol Δt).posIdx j - x.posIdx j = 0 ∧ x.atNode j = false
  · have h0 := hk0.1
    rw [h0, hsol.init_y0 j hk0.2 (by omega)]
    exact hΔt
  · simp only [hk0, ↓reduceIte] at hlo
    exact hlo.le

private lemma shiftSchedule_y_ge {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I}
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (j : I) (r : ℕ) :
    sol.y j (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + r) - Δt ≤
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j r := by
  dsimp only [shiftSchedule]
  split_ifs with h0
  · rw [h0.1, Nat.add_zero]
    linarith [evolveState_y_le_dt_of_atNode_false hsol hΔt h0.2]
  · exact le_rfl

private lemma shiftSchedule_y_nonneg {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {j : I} {r : ℕ}
    (hr : r < evolveRem x f (evolveState paths hsol Δt) j) :
    0 ≤ (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j r := by
  dsimp only [shiftSchedule]
  split_ifs with h0
  · exact le_rfl
  · have hge := evolveState_posIdx_ge paths hsol Δt j
    have hadd := evolveRem_add paths hsol Δt j
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hat : (evolveState paths hsol Δt).atNode j = true :=
        Bool.eq_true_of_not_eq_false (fun hf ↦ h0 ⟨rfl, hf⟩)
      obtain ⟨_, _, _, _, hk0_lt, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hat
      simp only [Nat.add_zero]
      linarith [hk0_lt (by omega)]
    · exact sub_nonneg.mpr (evolveState_lt_y_of_pos paths hx hsol hΔt hr_pos (by omega)).le

private lemma stageTravelTime_of_eq_zero {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (i : I) {k : ℕ}
    (hk0 : k = 0) (hk : x.posIdx i + k < paths.len i) :
    stageTravelTime paths x i k hk =
      paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk) * (1 - x.edgeFrac i) := by
  subst hk0; exact stageTravelTime_zero paths x i hk

private lemma stageTravelTime_shift_eq {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {i : I} {r : ℕ}
    (hr' : (evolveState paths hsol Δt).posIdx i + r < paths.len i)
    (hk' : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) <
      paths.len i) :
    (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i r +
        stageTravelTime paths (evolveState paths hsol Δt) i r hr' =
      (sol.y i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) +
        stageTravelTime paths x i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) hk') -
        Δt := by
  have hge := evolveState_posIdx_ge paths hsol Δt i
  have hpi : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) =
      (evolveState paths hsol Δt).posIdx i + r := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.add_zero] at hk' hr' ⊢
    have hedge0 : paths.edgeAt i ((evolveState paths hsol Δt).posIdx i) hr' =
        paths.edgeAt i (x.posIdx i + ((evolveState paths hsol Δt).posIdx i - x.posIdx i)) hk' := by
      simp only [TrainPaths.edgeAt_def, show x.posIdx i +
        ((evolveState paths hsol Δt).posIdx i - x.posIdx i) =
        (evolveState paths hsol Δt).posIdx i from by omega]
    rcases Bool.eq_false_or_eq_true ((evolveState paths hsol Δt).atNode i) with hat' | hat'
    · obtain ⟨_, _, hefrac', hk0_zero, _, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hat'
      dsimp only [shiftSchedule]
      rw [ite_eq_right_iff.mpr (by simp [hat']), stageTravelTime_zero, hefrac', sub_zero, mul_one,
        hedge0]
      simp only [Nat.add_zero]
      by_cases hk0 : (evolveState paths hsol Δt).posIdx i - x.posIdx i = 0
      · obtain ⟨hatx, _⟩ := hk0_zero hk0
        have hxef := (hx.atNode_spec i hatx).1
        rw [stageTravelTime_of_edgeFrac_zero paths x i _ hxef hk']; ring
      · rw [stageTravelTime_of_pos _ _ _ (Nat.pos_of_ne_zero hk0) hk']; ring
    · obtain ⟨_, _, _, hefrac⟩ := evolveState_onEdge_spec paths hsol hat'
      dsimp only [shiftSchedule]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, hat'⟩)), zero_add, stageTravelTime_zero,
        hefrac, hedge0]
      set tt := paths.travelTime i
        (paths.edgeAt i (x.posIdx i + ((evolveState paths hsol Δt).posIdx i - x.posIdx i)) hk')
      have htt0 : tt ≠ 0 := (paths.travelTime_pos i _).ne'
      have hdiv : ∀ a : ℝ, tt * (a / tt) = a := fun a ↦ mul_div_cancel₀ a htt0
      by_cases hk0 : (evolveState paths hsol Δt).posIdx i - x.posIdx i = 0
      · rw [stageTravelTime_of_eq_zero paths x i hk0 hk']
        have htt_eq : tt = paths.travelTime i
            (paths.edgeAt i (x.posIdx i + 0) (by simpa [hk0] using hk')) := by
          dsimp only [tt]; simp only [TrainPaths.edgeAt_def, hk0]
        simp only [hk0, ↓reduceIte]
        rw [mul_sub, mul_add, hdiv, ← htt_eq]; ring
      · rw [stageTravelTime_of_pos _ _ _ (Nat.pos_of_ne_zero hk0) hk']
        simp only [hk0, ↓reduceIte, zero_add]
        rw [mul_sub, hdiv]; ring
  · have hedge : paths.edgeAt i ((evolveState paths hsol Δt).posIdx i + r) hr' =
        paths.edgeAt i (x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r))
          hk' := by
      simp only [TrainPaths.edgeAt_def, hpi]
    dsimp only [shiftSchedule]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hr_pos.ne'),
      stageTravelTime_of_pos _ _ _ hr_pos hr',
      stageTravelTime_of_pos _ _ _
        (by omega : 0 < ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) hk', hedge]
    ring

private lemma edgesConflict_shift {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ}
    {i j : I} {ki kj : ℕ} {e : E}
    (hki' : (evolveState paths hsol Δt).posIdx i + ki < paths.len i)
    (hkj' : (evolveState paths hsol Δt).posIdx j + kj < paths.len j)
    (hki₀' : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki) <
      paths.len i)
    (hkj₀' : x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) <
      paths.len j)
    (hc : paths.edgesConflict i ((evolveState paths hsol Δt).posIdx i + ki) hki'
      j ((evolveState paths hsol Δt).posIdx j + kj) hkj' e) :
    paths.edgesConflict i
      (x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki)) hki₀'
      j (x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj)) hkj₀' e := by
  have hgi := evolveState_posIdx_ge paths hsol Δt i
  have hgj := evolveState_posIdx_ge paths hsol Δt j
  have hpi : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki) =
      (evolveState paths hsol Δt).posIdx i + ki := by omega
  have hpj : x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) =
      (evolveState paths hsol Δt).posIdx j + kj := by omega
  rw [TrainPaths.edgesConflict_iff]
  have hce := (TrainPaths.edgesConflict_iff paths).mp hc
  refine ⟨?_, ?_, ?_⟩
  · simp only [TrainPaths.edgeAt_def, hpi]; exact hce.1
  · simp only [TrainPaths.edgeAt_def, hpj]; exact hce.2.1
  · rcases hce.2.2 with hd | ⟨h1, h2⟩
    · exact Or.inl hd
    · right; simp only [hpi, hpj]; exact ⟨h1, h2⟩

private lemma shiftSchedule_y_le_term {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {i j : I} (hfi_rem : 0 < evolveRem x f (evolveState paths hsol Δt) i)
    {kj : ℕ} (hkj : kj < evolveRem x f (evolveState paths hsol Δt) j)
    (hle_orig : sol.y j (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) ≤
      sol.y i (f i - 1)) :
    (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j kj ≤
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i
        (evolveRem x f (evolveState paths hsol Δt) i - 1) := by
  have hgi := evolveState_posIdx_ge paths hsol Δt i
  have hgj := evolveState_posIdx_ge paths hsol Δt j
  have hadd_i := evolveRem_add paths hsol Δt i
  have hadd_j := evolveRem_add paths hsol Δt j
  have hkj₀ : ((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj < f j := by
    dsimp [evolveRem] at *; omega
  have hsub : ((evolveState paths hsol Δt).posIdx i - x.posIdx i) +
      (evolveRem x f (evolveState paths hsol Δt) i - 1) = f i - 1 := by
    dsimp [evolveRem]; omega
  by_cases h1 : evolveRem x f (evolveState paths hsol Δt) i - 1 = 0 ∧
      (evolveState paths hsol Δt).atNode i = false
  · have heqi : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i
        (evolveRem x f (evolveState paths hsol Δt) i - 1) = 0 := by
      dsimp only [shiftSchedule]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
    have hyi_le : sol.y i (f i - 1) ≤ Δt := by
      have hk0_eq : (evolveState paths hsol Δt).posIdx i - x.posIdx i = f i - 1 := by
        dsimp [evolveRem] at *; omega
      rw [← hk0_eq]
      exact evolveState_y_le_dt_of_atNode_false hsol hΔt h1.2
    rw [heqi]
    rcases Nat.eq_zero_or_pos kj with rfl | hkj_pos
    · rcases Bool.eq_false_or_eq_true ((evolveState paths hsol Δt).atNode j) with hatj | hatj
      · obtain ⟨_, _, _, _, hk0j_lt, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hatj
        have hle_j : Δt ≤ sol.y j ((evolveState paths hsol Δt).posIdx j - x.posIdx j) :=
          hk0j_lt (by omega)
        have heqj : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j 0 =
            sol.y j ((evolveState paths hsol Δt).posIdx j - x.posIdx j) - Δt := by
          dsimp only [shiftSchedule]; exact ite_eq_right_iff.mpr (by simp [hatj])
        rw [heqj]; simp only [Nat.add_zero] at hle_orig; linarith
      · dsimp only [shiftSchedule]
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hatj⟩)]
    · exfalso
      have := evolveState_lt_y_of_pos paths hx hsol hΔt hkj_pos hkj₀
      linarith
  · have heqi : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i
        (evolveRem x f (evolveState paths hsol Δt) i - 1) = sol.y i (f i - 1) - Δt := by
      dsimp only [shiftSchedule]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), hsub]
    rw [heqi]
    rcases Nat.eq_zero_or_pos kj with rfl | hkj_pos
    · rcases Bool.eq_false_or_eq_true ((evolveState paths hsol Δt).atNode j) with hatj | hatj
      · have heqj : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j 0 =
            sol.y j ((evolveState paths hsol Δt).posIdx j - x.posIdx j) - Δt := by
          dsimp only [shiftSchedule]; exact ite_eq_right_iff.mpr (by simp [hatj])
        rw [heqj]; simp only [Nat.add_zero] at hle_orig; linarith
      · have heqj : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j 0 = 0 := by
          dsimp only [shiftSchedule]
          exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hatj⟩)
        rw [heqj]
        have := shiftSchedule_y_nonneg paths hx hsol hΔt
          (by omega : evolveRem x f (evolveState paths hsol Δt) i - 1 <
            evolveRem x f (evolveState paths hsol Δt) i)
        rwa [heqi] at this
    · have heqj : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j kj =
          sol.y j (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) - Δt := by
        dsimp only [shiftSchedule]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hkj_pos.ne'
      rw [heqj]; linarith

private lemma isHorizonFor_evolveRem {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) :
    IsHorizonFor paths (evolveState paths hsol Δt)
      (evolveRem x f (evolveState paths hsol Δt)) := fun i ↦ by
  have hrem := (hsol.horizon_valid i).1
  have hle := evolveState_posIdx_le paths hsol Δt i
  have hge := evolveState_posIdx_ge paths hsol Δt i
  rw [remLen_def] at hrem ⊢
  refine ⟨by dsimp [evolveRem]; omega, fun hat ↦ ?_⟩
  obtain ⟨hk, _, _, _⟩ := evolveState_onEdge_spec paths hsol hat
  dsimp [evolveRem]; omega

private lemma shiftSchedule_edge_conflicts {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt T : ℝ} (hΔt : 0 ≤ Δt)
    (hT : ∀ i k (hk : k < f i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      sol.y i k + stageTravelTime paths x i k hk' ≤ T)
    {i j : I} (hij : i < j) {ki kj : ℕ}
    (hki : ki < evolveRem x f (evolveState paths hsol Δt) i)
    (hkj : kj < evolveRem x f (evolveState paths hsol Δt) j) (e : E)
    (hki' : (evolveState paths hsol Δt).posIdx i + ki < paths.len i)
    (hkj' : (evolveState paths hsol Δt).posIdx j + kj < paths.len j)
    (hc : paths.edgesConflict i ((evolveState paths hsol Δt).posIdx i + ki) hki'
      j ((evolveState paths hsol Δt).posIdx j + kj) hkj' e) :
    ((shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zEdge i j e = true →
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i ki +
          stageTravelTime paths (evolveState paths hsol Δt) i ki hki' ≤
        (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j kj) ∧
    ((shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zEdge i j e = false →
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j kj +
          stageTravelTime paths (evolveState paths hsol Δt) j kj hkj' ≤
        (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i ki) ∧
    (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j kj +
      stageTravelTime paths (evolveState paths hsol Δt) j kj hkj' ≤ T ∧
    (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i ki +
      stageTravelTime paths (evolveState paths hsol Δt) i ki hki' ≤ T := by
  have hgi := evolveState_posIdx_ge paths hsol Δt i
  have hgj := evolveState_posIdx_ge paths hsol Δt j
  have hadd_i := evolveRem_add paths hsol Δt i
  have hadd_j := evolveRem_add paths hsol Δt j
  have hki₀ : ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki < f i := by
    dsimp [evolveRem] at *; omega
  have hkj₀ : ((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj < f j := by
    dsimp [evolveRem] at *; omega
  have hki₀' : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki) <
      paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have hkj₀' : x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) <
      paths.len j := by
    have := (hsol.horizon_valid j).1; rw [remLen_def] at this; omega
  obtain ⟨hec1, hec2⟩ :=
    hsol.edge_conflicts i j hij _ hki₀ _ hkj₀ e (edgesConflict_shift hsol hki' hkj' hki₀' hkj₀' hc)
  have hsti := stageTravelTime_shift_eq paths hx hsol hΔt hki' hki₀'
  have hstj := stageTravelTime_shift_eq paths hx hsol hΔt hkj' hkj₀'
  have hyi := shiftSchedule_y_ge paths hsol hΔt i ki
  have hyj := shiftSchedule_y_ge paths hsol hΔt j kj
  have hTi := hT i _ hki₀
  have hTj := hT j _ hkj₀
  have hz : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zEdge i j e =
      sol.zEdge i j e := rfl
  refine ⟨fun hzt ↦ ?_, fun hzf ↦ ?_, by linarith, by linarith⟩
  · rw [hz] at hzt
    rw [hzt, boolToReal_def] at hec2
    simp only [↓reduceIte, sub_self, mul_zero, sub_zero] at hec2; linarith
  · rw [hz] at hzf
    rw [hzf, boolToReal_def] at hec1
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hec1; linarith

private lemma shiftSchedule_init_edge_left {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hx' : IsValidState paths (evolveState paths hsol Δt))
    {i j : I} (hij : i < j) (hat : (evolveState paths hsol Δt).atNode i = false)
    (hfi : 0 < evolveRem x f (evolveState paths hsol Δt) i)
    {kj : ℕ} (hkj : kj < evolveRem x f (evolveState paths hsol Δt) j) (e : E)
    (hi' : (evolveState paths hsol Δt).posIdx i < paths.len i)
    (hj' : (evolveState paths hsol Δt).posIdx j + kj < paths.len j)
    (hc : paths.edgesConflict i ((evolveState paths hsol Δt).posIdx i) hi'
      j ((evolveState paths hsol Δt).posIdx j + kj) hj' e) :
    (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zEdge i j e = true := by
  have hgi := evolveState_posIdx_ge paths hsol Δt i
  have hgj := evolveState_posIdx_ge paths hsol Δt j
  have hadd_i := evolveRem_add paths hsol Δt i
  have hadd_j := evolveRem_add paths hsol Δt j
  have hki₀ : (evolveState paths hsol Δt).posIdx i - x.posIdx i < f i := by
    dsimp [evolveRem] at *; omega
  have hkj₀ : ((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj < f j := by
    dsimp [evolveRem] at *; omega
  have hki₀' : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + 0) <
      paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have hkj₀' : x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) <
      paths.len j := by
    have := (hsol.horizon_valid j).1; rw [remLen_def] at this; omega
  have hc₀ := edgesConflict_shift hsol (by simpa only [Nat.add_zero] using hi') hj' hki₀' hkj₀'
    (by simpa only [Nat.add_zero] using hc)
  simp only [Nat.add_zero] at hc₀
  obtain ⟨hec1, _⟩ := hsol.edge_conflicts i j hij _ hki₀ _ hkj₀ e hc₀
  have hyi_le := evolveState_y_le_dt_of_atNode_false hsol hΔt hat
  have hyj_ge : Δt ≤ sol.y j (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) := by
    rcases Nat.eq_zero_or_pos kj with rfl | hkj_pos
    · rcases Bool.eq_false_or_eq_true ((evolveState paths hsol Δt).atNode j) with hatj | hatj
      · obtain ⟨_, _, _, _, hk0j_lt, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hatj
        simp only [Nat.add_zero]; exact hk0j_lt (by omega)
      · exfalso; simp only [Nat.add_zero] at hc
        exact hx'.edges_disjoint i j hat hatj hij.ne e hc
    · exact (evolveState_lt_y_of_pos paths hx hsol hΔt hkj_pos hkj₀).le
  have hposj := stageTravelTime_pos hx hkj₀'
  by_contra hzf
  have hz : sol.zEdge i j e = false := Bool.eq_false_iff.mpr hzf
  simp only [hz, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hec1
  linarith

private lemma shiftSchedule_init_edge_right {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hx' : IsValidState paths (evolveState paths hsol Δt))
    {i j : I} (hij : i < j) (hat : (evolveState paths hsol Δt).atNode j = false)
    (hfj : 0 < evolveRem x f (evolveState paths hsol Δt) j)
    {ki : ℕ} (hki : ki < evolveRem x f (evolveState paths hsol Δt) i) (e : E)
    (hi' : (evolveState paths hsol Δt).posIdx i + ki < paths.len i)
    (hj' : (evolveState paths hsol Δt).posIdx j < paths.len j)
    (hc : paths.edgesConflict i ((evolveState paths hsol Δt).posIdx i + ki) hi'
      j ((evolveState paths hsol Δt).posIdx j) hj' e) :
    (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zEdge i j e = false := by
  have hgi := evolveState_posIdx_ge paths hsol Δt i
  have hgj := evolveState_posIdx_ge paths hsol Δt j
  have hadd_i := evolveRem_add paths hsol Δt i
  have hadd_j := evolveRem_add paths hsol Δt j
  have hki₀ : ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki < f i := by
    dsimp [evolveRem] at *; omega
  have hkj₀ : (evolveState paths hsol Δt).posIdx j - x.posIdx j < f j := by
    dsimp [evolveRem] at *; omega
  have hki₀' : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki) <
      paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have hkj₀' : x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + 0) <
      paths.len j := by
    have := (hsol.horizon_valid j).1; rw [remLen_def] at this; omega
  have hc₀ := edgesConflict_shift hsol hi' (by simpa only [Nat.add_zero] using hj') hki₀' hkj₀'
    (by simpa only [Nat.add_zero] using hc)
  simp only [Nat.add_zero] at hc₀
  obtain ⟨_, hec2⟩ := hsol.edge_conflicts i j hij _ hki₀ _ hkj₀ e hc₀
  have hyj_le := evolveState_y_le_dt_of_atNode_false hsol hΔt hat
  have hyi_ge : Δt ≤ sol.y i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki) := by
    rcases Nat.eq_zero_or_pos ki with rfl | hki_pos
    · rcases Bool.eq_false_or_eq_true ((evolveState paths hsol Δt).atNode i) with hati | hati
      · obtain ⟨_, _, _, _, hk0i_lt, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hati
        simp only [Nat.add_zero]; exact hk0i_lt (by omega)
      · exfalso; simp only [Nat.add_zero] at hc
        exact hx'.edges_disjoint i j hati hat hij.ne e hc
    · exact (evolveState_lt_y_of_pos paths hx hsol hΔt hki_pos hki₀).le
  have hposi := stageTravelTime_pos hx hki₀'
  by_contra hzt
  have hz : sol.zEdge i j e = true := Bool.eq_true_of_not_eq_false hzt
  simp only [hz, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hec2
  linarith

private lemma evolve_add_sub {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ)
    (i : I) (r : ℕ) :
    x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) =
      (evolveState paths hsol Δt).posIdx i + r ∧
    ((evolveState paths hsol Δt).posIdx i - x.posIdx i) +
      evolveRem x f (evolveState paths hsol Δt) i = f i := by
  have hge := evolveState_posIdx_ge paths hsol Δt i
  have hadd := evolveRem_add paths hsol Δt i
  dsimp [evolveRem] at hadd ⊢
  exact ⟨by omega, by omega⟩

private lemma shiftSchedule_node_conflicts {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt T : ℝ} (hΔt : 0 ≤ Δt)
    (hT : ∀ i k (hk : k < f i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      sol.y i k + stageTravelTime paths x i k hk' ≤ T)
    (hx' : IsValidState paths (evolveState paths hsol Δt))
    (hvalid : IsHorizonFor paths (evolveState paths hsol Δt)
      (evolveRem x f (evolveState paths hsol Δt)))
    {i j : I} (hij : i < j) {ki kj : ℕ}
    (hki_pos : 0 < ki) (hki : ki < evolveRem x f (evolveState paths hsol Δt) i)
    (hkj_pos : 0 < kj) (hkj : kj < evolveRem x f (evolveState paths hsol Δt) j)
    (hnode : paths.nodeAt j ((evolveState paths hsol Δt).posIdx j + kj) =
      paths.nodeAt i ((evolveState paths hsol Δt).posIdx i + ki))
    (hnt : net.isTerminal (paths.nodeAt i ((evolveState paths hsol Δt).posIdx i + ki)) = false)
    {l : ℕ} (hl : l < net.slotCount (paths.nodeAt i ((evolveState paths hsol Δt).posIdx i + ki))) :
    let x' := evolveState paths hsol Δt
    let sol' := shiftSchedule paths x x' sol Δt
    let n := paths.nodeAt i (x'.posIdx i + ki)
    (sol'.zSlot i n l = true → sol'.zSlot j n l = true →
      (sol'.zNode i j n = true → sol'.y i ki ≤ sol'.y j (kj - 1)) ∧
      (sol'.zNode i j n = false → sol'.y j kj ≤ sol'.y i (ki - 1))) ∧
    sol'.y i ki ≤ T ∧ sol'.y j kj ≤ T := by
  intro x' sol' n
  obtain ⟨hpi, hrem_i⟩ := evolve_add_sub hsol Δt i ki
  obtain ⟨hpj, hrem_j⟩ := evolve_add_sub hsol Δt j kj
  set k₀i := (evolveState paths hsol Δt).posIdx i - x.posIdx i
  set k₀j := (evolveState paths hsol Δt).posIdx j - x.posIdx j
  dsimp only [evolveRem] at hrem_i hrem_j hki hkj
  have hnode₀ : paths.nodeAt j (x.posIdx j + (k₀j + kj)) =
      paths.nodeAt i (x.posIdx i + (k₀i + ki)) := by rw [hpi, hpj]; exact hnode
  have hnt₀ : net.isTerminal (paths.nodeAt i (x.posIdx i + (k₀i + ki))) = false := by
    rw [hpi]; exact hnt
  have hnc := hsol.node_conflicts i j hij (k₀i + ki) (by omega)
    (by omega) (k₀j + kj) (by omega)
    (by omega) hnode₀ hnt₀ l (by rw [hpi]; exact hl)
  have hnei : ¬ (x'.atNode i = true ∧ x'.currentNode paths i = n) := by
    rintro ⟨_, hcur⟩; rw [SystemState.currentNode_def] at hcur
    have hinj := paths.nodeAt_inj (hx'.posIdx_le i)
      (by have hrem := (hvalid i).1; rw [remLen_def] at hrem
          dsimp [x', evolveRem] at *; omega) hcur
    dsimp only [x'] at hinj; omega
  have hnej : ¬ (x'.atNode j = true ∧ x'.currentNode paths j = n) := by
    rintro ⟨_, hcur⟩; rw [SystemState.currentNode_def] at hcur
    have hcur' : paths.nodeAt j (x'.posIdx j) = paths.nodeAt j (x'.posIdx j + kj) := by
      dsimp only [n] at hcur; rw [← hnode] at hcur; exact hcur
    have hinj := paths.nodeAt_inj (hx'.posIdx_le j)
      (by have hrem := (hvalid j).1; rw [remLen_def] at hrem; dsimp [x', evolveRem] at *; omega)
      hcur'
    dsimp only [x'] at hinj; omega
  have hzn_eq : sol'.zNode i j n = sol.zNode i j (paths.nodeAt i (x.posIdx i + (k₀i + ki))) := by
    rw [shiftSchedule_zNode_neither hnei hnej, hpi]
  have hyi_eq : sol'.y i ki = sol.y i (k₀i + ki) - Δt := by
    dsimp only [sol', shiftSchedule]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hki_pos.ne'
  have hyj_eq : sol'.y j kj = sol.y j (k₀j + kj) - Δt := by
    dsimp only [sol', shiftSchedule]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hkj_pos.ne'
  have hyi_ge := shiftSchedule_y_ge paths hsol hΔt i (ki - 1)
  have hyj_ge := shiftSchedule_y_ge paths hsol hΔt j (kj - 1)
  have hTi := hT i (k₀i + ki) (by omega)
  have hTj := hT j (k₀j + kj) (by omega)
  have hki'_pos : x.posIdx i + (k₀i + ki) < paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have hkj'_pos : x.posIdx j + (k₀j + kj) < paths.len j := by
    have := (hsol.horizon_valid j).1; rw [remLen_def] at this; omega
  have hpi_dur := stageTravelTime_pos hx hki'_pos
  have hpj_dur := stageTravelTime_pos hx hkj'_pos
  refine ⟨fun hzi hzj ↦ ⟨fun hzn ↦ ?_, fun hzn ↦ ?_⟩, by linarith, by linarith⟩
  · rw [hzn_eq] at hzn
    change sol.zSlot i n l = true at hzi; change sol.zSlot j n l = true at hzj
    dsimp only [n] at hzi hzj; rw [← hpi] at hzi hzj
    simp only [hzi, hzj, hzn, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hnc
    have hsub : k₀j + kj - 1 = k₀j + (kj - 1) := by omega
    rw [hsub] at hnc; linarith
  · rw [hzn_eq] at hzn
    change sol.zSlot i n l = true at hzi; change sol.zSlot j n l = true at hzj
    dsimp only [n] at hzi hzj; rw [← hpi] at hzi hzj
    simp only [hzi, hzj, hzn, boolToReal_def, Bool.false_eq_true, ↓reduceIte, sub_self,
      mul_zero, sub_zero] at hnc
    have hsub : k₀i + ki - 1 = k₀i + (ki - 1) := by omega
    rw [hsub] at hnc; linarith

private lemma shiftSchedule_node_init_left {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {i j : I} (hij : i < j)
    (hati : (evolveState paths hsol Δt).atNode i = true)
    (hnt : net.isTerminal ((evolveState paths hsol Δt).currentNode paths i) = false)
    {kj : ℕ} (hkj_pos : 0 < kj) (hkj : kj < evolveRem x f (evolveState paths hsol Δt) j)
    (hnode : paths.nodeAt j ((evolveState paths hsol Δt).posIdx j + kj) =
      (evolveState paths hsol Δt).currentNode paths i)
    {l : ℕ} (hl : l < net.slotCount ((evolveState paths hsol Δt).currentNode paths i))
    (hzi : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zSlot i
      ((evolveState paths hsol Δt).currentNode paths i) l = true)
    (hzj : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zSlot j
      ((evolveState paths hsol Δt).currentNode paths i) l = true) :
    0 < evolveRem x f (evolveState paths hsol Δt) i ∧
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i 0 ≤
        (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j (kj - 1) := by
  obtain ⟨hpi0, hrem_i⟩ := evolve_add_sub hsol Δt i 0
  obtain ⟨hpj, hrem_j⟩ := evolve_add_sub hsol Δt j kj
  set k₀i := (evolveState paths hsol Δt).posIdx i - x.posIdx i
  set k₀j := (evolveState paths hsol Δt).posIdx j - x.posIdx j
  have hpi : x.posIdx i + k₀i = (evolveState paths hsol Δt).posIdx i := by simpa using hpi0
  dsimp only [evolveRem] at hrem_i hrem_j hkj
  have hnode₀ : paths.nodeAt j (x.posIdx j + (k₀j + kj)) = paths.nodeAt i (x.posIdx i + k₀i) := by
    rw [hpj, hpi, ← SystemState.currentNode_def]; exact hnode
  have hk₀j_lt : k₀j + kj < f j := by omega
  have hyj_gt := evolveState_lt_y_of_pos paths hx hsol hΔt hkj_pos hk₀j_lt
  have hk₀i_lt : k₀i < f i := by
    by_contra hge
    have hk₀i_eq : k₀i = f i := by
      have := evolveState_posIdx_le paths hsol Δt i; omega
    have hfi_pos : 0 < f i := by
      by_contra hfi0
      have hk0 : k₀i = 0 := by omega
      obtain ⟨_, _, _, hk0_zero, _, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hati
      have hnil := hsol.node_init_left i j hij (hk0_zero hk0).1
        (by simpa [SystemState.currentNode_def, ← hpi, hk0] using hnt) (k₀j + kj) (by omega)
        hk₀j_lt (by simpa [SystemState.currentNode_def, ← hpi, hk0] using hnode₀) l
        (by simpa [SystemState.currentNode_def, ← hpi, hk0] using hl)
        (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpi, hk0] using hzi)
        (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpi, hk0] using hzj)
      omega
    change sol.zSlot i ((evolveState paths hsol Δt).currentNode paths i) l = true at hzi
    change sol.zSlot j ((evolveState paths hsol Δt).currentNode paths i) l = true at hzj
    have hntl := hsol.node_term_left i j hij hfi_pos
      (by rw [← hk₀i_eq, hpi, ← SystemState.currentNode_def]; exact hnt) (k₀j + kj) hk₀j_lt
      (by rw [← hk₀i_eq]; exact hnode₀) l
      (by rw [← hk₀i_eq, hpi, ← SystemState.currentNode_def]; exact hl)
      (by rw [← hk₀i_eq, hpi, ← SystemState.currentNode_def]; exact hzi)
      (by rw [← hk₀i_eq, hpi, ← SystemState.currentNode_def]; exact hzj)
    obtain ⟨_, _, _, _, _, hk0_prev, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hati
    obtain ⟨hk', hprev⟩ := hk0_prev (by omega)
    have hpos := stageTravelTime_pos hx hk'
    have hlt_prev : sol.y i (k₀i - 1) < Δt := by linarith
    rw [hk₀i_eq] at hlt_prev; linarith
  refine ⟨by dsimp [evolveRem]; omega, ?_⟩
  have hyi_eq : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i 0 =
      sol.y i k₀i - Δt := by
    dsimp only [shiftSchedule]; exact ite_eq_right_iff.mpr (by simp [hati])
  have hyj_ge := shiftSchedule_y_ge paths hsol hΔt j (kj - 1)
  have hsub : k₀j + kj - 1 = k₀j + (kj - 1) := by omega
  rcases Nat.eq_zero_or_pos k₀i with hk0 | hk0_pos
  · obtain ⟨_, _, _, hk0_zero, _, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hati
    have hnil := hsol.node_init_left i j hij (hk0_zero hk0).1
      (by simpa [SystemState.currentNode_def, ← hpi, hk0] using hnt) (k₀j + kj) (by omega)
      hk₀j_lt (by simpa [SystemState.currentNode_def, ← hpi, hk0] using hnode₀) l
      (by simpa [SystemState.currentNode_def, ← hpi, hk0] using hl)
      (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpi, hk0] using hzi)
      (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpi, hk0] using hzj)
    rw [hsub] at hnil; rw [hyi_eq, hk0]; linarith
  · have hnc := hsol.node_conflicts i j hij k₀i hk0_pos hk₀i_lt (k₀j + kj) (by omega) hk₀j_lt
      hnode₀ (by rw [hpi, ← SystemState.currentNode_def]; exact hnt) l
      (by rw [hpi, ← SystemState.currentNode_def]; exact hl)
    change sol.zSlot i ((evolveState paths hsol Δt).currentNode paths i) l = true at hzi
    change sol.zSlot j ((evolveState paths hsol Δt).currentNode paths i) l = true at hzj
    rw [SystemState.currentNode_def, ← hpi] at hzi hzj
    have hz_eq : sol.zNode i j (paths.nodeAt i (x.posIdx i + k₀i)) = true := by
      by_contra hznf
      have hzn := Bool.eq_false_iff.mpr hznf
      simp only [hzi, hzj, hzn, boolToReal_def, Bool.false_eq_true, ↓reduceIte,
        mul_zero, sub_zero] at hnc
      obtain ⟨_, _, _, _, _, hk0_prev, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hati
      obtain ⟨hk', hprev⟩ := hk0_prev hk0_pos
      have hpos := stageTravelTime_pos hx hk'
      linarith
    simp only [hzi, hzj, hz_eq, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hnc
    rw [hsub] at hnc; linarith

private lemma shiftSchedule_node_init_right {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {i j : I} (hij : i < j)
    (hatj : (evolveState paths hsol Δt).atNode j = true)
    (hnt : net.isTerminal ((evolveState paths hsol Δt).currentNode paths j) = false)
    {ki : ℕ} (hki_pos : 0 < ki) (hki : ki < evolveRem x f (evolveState paths hsol Δt) i)
    (hnode : paths.nodeAt i ((evolveState paths hsol Δt).posIdx i + ki) =
      (evolveState paths hsol Δt).currentNode paths j)
    {l : ℕ} (hl : l < net.slotCount ((evolveState paths hsol Δt).currentNode paths j))
    (hzi : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zSlot i
      ((evolveState paths hsol Δt).currentNode paths j) l = true)
    (hzj : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zSlot j
      ((evolveState paths hsol Δt).currentNode paths j) l = true) :
    0 < evolveRem x f (evolveState paths hsol Δt) j ∧
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j 0 ≤
        (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i (ki - 1) := by
  obtain ⟨hpi, hrem_i⟩ := evolve_add_sub hsol Δt i ki
  obtain ⟨hpj0, hrem_j⟩ := evolve_add_sub hsol Δt j 0
  set k₀i := (evolveState paths hsol Δt).posIdx i - x.posIdx i
  set k₀j := (evolveState paths hsol Δt).posIdx j - x.posIdx j
  have hpj : x.posIdx j + k₀j = (evolveState paths hsol Δt).posIdx j := by simpa using hpj0
  dsimp only [evolveRem] at hrem_i hrem_j hki
  have hnode₀ : paths.nodeAt i (x.posIdx i + (k₀i + ki)) = paths.nodeAt j (x.posIdx j + k₀j) := by
    rw [hpi, hpj, ← SystemState.currentNode_def]; exact hnode
  have hk₀i_lt : k₀i + ki < f i := by omega
  have hyi_gt := evolveState_lt_y_of_pos paths hx hsol hΔt hki_pos hk₀i_lt
  have hk₀j_lt : k₀j < f j := by
    by_contra hge
    have hk₀j_eq : k₀j = f j := by
      have := evolveState_posIdx_le paths hsol Δt j; omega
    have hfj_pos : 0 < f j := by
      by_contra hfj0
      have hk0 : k₀j = 0 := by omega
      obtain ⟨_, _, _, hk0_zero, _, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hatj
      have hnir := hsol.node_init_right i j hij (hk0_zero hk0).1
        (by simpa [SystemState.currentNode_def, ← hpj, hk0] using hnt) (k₀i + ki) (by omega)
        hk₀i_lt (by simpa [SystemState.currentNode_def, ← hpj, hk0] using hnode₀) l
        (by simpa [SystemState.currentNode_def, ← hpj, hk0] using hl)
        (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpj, hk0] using hzi)
        (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpj, hk0] using hzj)
      omega
    change sol.zSlot i ((evolveState paths hsol Δt).currentNode paths j) l = true at hzi
    change sol.zSlot j ((evolveState paths hsol Δt).currentNode paths j) l = true at hzj
    have hntr := hsol.node_term_right i j hij hfj_pos
      (by rw [← hk₀j_eq, hpj, ← SystemState.currentNode_def]; exact hnt) (k₀i + ki) hk₀i_lt
      (by rw [← hk₀j_eq]; exact hnode₀) l
      (by rw [← hk₀j_eq, hpj, ← SystemState.currentNode_def]; exact hl)
      (by rw [← hk₀j_eq, hpj, ← SystemState.currentNode_def]; exact hzi)
      (by rw [← hk₀j_eq, hpj, ← SystemState.currentNode_def]; exact hzj)
    obtain ⟨_, _, _, _, _, hk0_prev, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hatj
    obtain ⟨hk', hprev⟩ := hk0_prev (by omega)
    have hpos := stageTravelTime_pos hx hk'
    have hlt_prev : sol.y j (k₀j - 1) < Δt := by linarith
    rw [hk₀j_eq] at hlt_prev; linarith
  refine ⟨by dsimp [evolveRem]; omega, ?_⟩
  have hyj_eq : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y j 0 =
      sol.y j k₀j - Δt := by
    dsimp only [shiftSchedule]; exact ite_eq_right_iff.mpr (by simp [hatj])
  have hyi_ge := shiftSchedule_y_ge paths hsol hΔt i (ki - 1)
  have hsub : k₀i + ki - 1 = k₀i + (ki - 1) := by omega
  rcases Nat.eq_zero_or_pos k₀j with hk0 | hk0_pos
  · obtain ⟨_, _, _, hk0_zero, _, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hatj
    have hnir := hsol.node_init_right i j hij (hk0_zero hk0).1
      (by simpa [SystemState.currentNode_def, ← hpj, hk0] using hnt) (k₀i + ki) (by omega)
      hk₀i_lt (by simpa [SystemState.currentNode_def, ← hpj, hk0] using hnode₀) l
      (by simpa [SystemState.currentNode_def, ← hpj, hk0] using hl)
      (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpj, hk0] using hzi)
      (by simpa [shiftSchedule, SystemState.currentNode_def, ← hpj, hk0] using hzj)
    rw [hsub] at hnir; rw [hyj_eq, hk0]; linarith
  · have hnt₀ : net.isTerminal (paths.nodeAt i (x.posIdx i + (k₀i + ki))) = false := by
      rw [SystemState.currentNode_def, ← hpj, ← hnode₀] at hnt; exact hnt
    have hl₀ : l < net.slotCount (paths.nodeAt i (x.posIdx i + (k₀i + ki))) := by
      rw [SystemState.currentNode_def, ← hpj, ← hnode₀] at hl; exact hl
    have hnc := hsol.node_conflicts i j hij (k₀i + ki) (by omega) hk₀i_lt k₀j hk0_pos hk₀j_lt
      hnode₀.symm hnt₀ l hl₀
    change sol.zSlot i ((evolveState paths hsol Δt).currentNode paths j) l = true at hzi
    change sol.zSlot j ((evolveState paths hsol Δt).currentNode paths j) l = true at hzj
    rw [SystemState.currentNode_def, ← hpj, ← hnode₀] at hzi hzj
    have hz_eq : sol.zNode i j (paths.nodeAt i (x.posIdx i + (k₀i + ki))) = false := by
      by_contra hznt
      have hzn := Bool.eq_true_of_not_eq_false hznt
      simp only [hzi, hzj, hzn, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hnc
      obtain ⟨_, _, _, _, _, hk0_prev, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hatj
      obtain ⟨hk', hprev⟩ := hk0_prev hk0_pos
      have hpos := stageTravelTime_pos hx hk'
      linarith
    simp only [hzi, hzj, hz_eq, boolToReal_def, Bool.false_eq_true, ↓reduceIte, sub_self,
      mul_zero, sub_zero] at hnc
    rw [hsub] at hnc; linarith

/-- The shifted schedule `shiftSchedule paths x (evolveState paths hsol Δt) sol Δt` is feasible
for `\mathcal{P}(x', evolveRem x f x')` whenever `x` is valid, `hsol` is feasible, and `0 ≤ Δt`. -/
theorem isFeasibleSchedule_shiftSchedule {I N E : Type*} [Finite I] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ∃ M' : ℝ, IsFeasibleSchedule paths (evolveState paths hsol Δt)
      (evolveRem x f (evolveState paths hsol Δt)) M'
      (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt) := by
  classical
  have hx' := evolveState_valid paths hx hsol hΔt
  have hvalid := isHorizonFor_evolveRem paths hsol Δt
  obtain ⟨T, hT0, hT⟩ := y_le_arr_of_isFeasible hx hsol
  refine ⟨T, isFeasibleSchedule_of_bigM_bound hvalid
    (fun i k hk ↦ shiftSchedule_y_nonneg paths hx hsol hΔt hk)
    (fun i hat hi ↦ by
      dsimp only [shiftSchedule]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hat⟩))
    (fun i k hk ↦ by
      have hgi := evolveState_posIdx_ge paths hsol Δt i
      have hlt' : (evolveState paths hsol Δt).posIdx i + k < paths.len i := by
        have := (hvalid i).1; rw [remLen_def] at this; omega
      have hk0_lt : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + k) <
          paths.len i := by
        have hrem := (hsol.horizon_valid i).1; rw [remLen_def] at hrem; omega
      have hadd := evolveRem_add paths hsol Δt i
      have hseq := hsol.sequentiality i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + k)
        (by dsimp [evolveRem] at hk; omega)
      have hst := stageTravelTime_shift_eq paths hx hsol hΔt hlt' hk0_lt
      have heq_y : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).y i (k + 1) =
          sol.y i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + (k + 1)) - Δt := by
        dsimp only [shiftSchedule]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.succ_ne_zero k)
      have hadd_k : ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + (k + 1) =
          ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + k + 1 := by omega
      rw [hadd_k] at heq_y
      linarith)
    (fun i j hij ki hki kj hkj e hc ↦
      shiftSchedule_edge_conflicts paths hx hsol hΔt hT hij hki hkj e _ _ hc)
    (fun i j hij hat hfi kj hkj e hc ↦
      shiftSchedule_init_edge_left paths hx hsol hΔt hx' hij hat hfi hkj e _ _ hc)
    (fun i j hij hat hfj ki hki e hc ↦
      shiftSchedule_init_edge_right paths hx hsol hΔt hx' hij hat hfj hki e _ _ hc)
    (fun i k hk hn ↦ by
      have hgi := evolveState_posIdx_ge paths hsol Δt i
      have hadd := evolveRem_add paths hsol Δt i
      have hk₀ : x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + k) =
          (evolveState paths hsol Δt).posIdx i + k := by omega
      have hk_le : ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + k ≤ f i := by
        dsimp [evolveRem] at *; omega
      dsimp only [shiftSchedule]
      rw [← hk₀] at hn ⊢
      exact hsol.slot_unique i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + k) hk_le hn)
    (fun i hat hn ↦ (evolveState_atNode_spec paths hx hsol hΔt hat).2.2.2.2.2.2 hn |>.2)
    (fun i j hij hati _ _ _ _ _ ↦ shiftSchedule_zNode_left ⟨hati, rfl⟩)
    (fun i j hij hatj _ ki hki_pos hki hnode ↦ by
      have hne : ¬ ((evolveState paths hsol Δt).atNode i = true ∧
          (evolveState paths hsol Δt).currentNode paths i =
          (evolveState paths hsol Δt).currentNode paths j) := by
        rintro ⟨_, hcur⟩; rw [← hnode, SystemState.currentNode_def] at hcur
        have := paths.nodeAt_inj (hx'.posIdx_le i)
          (by have := (hvalid i).1; rw [remLen_def] at this; omega) hcur
        omega
      exact shiftSchedule_zNode_right hne ⟨hatj, rfl⟩)
    (fun i j hij ki hki_pos hki kj hkj_pos hkj hnode hnt l hl ↦
      shiftSchedule_node_conflicts paths hx hsol hΔt hT hx' hvalid hij hki_pos hki hkj_pos hkj
        hnode hnt hl)
    hT0
    (fun i j hij hati hnt kj hkj_pos hkj hnode l hl hzi hzj ↦
      shiftSchedule_node_init_left paths hx hsol hΔt hij hati hnt hkj_pos hkj hnode hl hzi hzj)
    (fun i j hij hatj hnt ki hki_pos hki hnode l hl hzi hzj ↦
      shiftSchedule_node_init_right paths hx hsol hΔt hij hatj hnt hki_pos hki hnode hl hzi hzj)
    (fun i j hij hfi_rem hnt kj hkj hnode l hl hzi hzj ↦ by
      have hgi := evolveState_posIdx_ge paths hsol Δt i
      have hgj := evolveState_posIdx_ge paths hsol Δt j
      have hpi := evolveRem_add paths hsol Δt i
      have hadd_j := evolveRem_add paths hsol Δt j
      have hpj : (evolveState paths hsol Δt).posIdx j + kj =
          x.posIdx j + (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj) := by omega
      change sol.zSlot i _ l = true at hzi
      change sol.zSlot j _ l = true at hzj
      have hntl := hsol.node_term_left i j hij (by dsimp [evolveRem] at *; omega)
        (by rw [← hpi]; exact hnt) (((evolveState paths hsol Δt).posIdx j - x.posIdx j) + kj)
        (by dsimp [evolveRem] at *; omega) (by rw [← hpj, ← hpi]; exact hnode) l
        (by rw [← hpi]; exact hl) (by rw [← hpi]; exact hzi) (by rw [← hpi]; exact hzj)
      have hnei : ¬ ((evolveState paths hsol Δt).atNode i = true ∧
          (evolveState paths hsol Δt).currentNode paths i =
          paths.nodeAt i ((evolveState paths hsol Δt).posIdx i +
            evolveRem x f (evolveState paths hsol Δt) i)) := by
        rintro ⟨_, hcur⟩; rw [SystemState.currentNode_def] at hcur
        have := paths.nodeAt_inj (hx'.posIdx_le i)
          (by have := (hvalid i).1; rw [remLen_def] at this; omega) hcur
        dsimp [evolveRem] at *; omega
      have hzn : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zNode i j
          (paths.nodeAt i ((evolveState paths hsol Δt).posIdx i +
            evolveRem x f (evolveState paths hsol Δt) i)) = false := by
        by_cases hcj : (evolveState paths hsol Δt).atNode j = true ∧
            (evolveState paths hsol Δt).currentNode paths j =
            paths.nodeAt i ((evolveState paths hsol Δt).posIdx i +
              evolveRem x f (evolveState paths hsol Δt) i)
        · exact shiftSchedule_zNode_right hnei hcj
        · rw [shiftSchedule_zNode_neither hnei hcj, hpi]; exact hntl.1
      exact ⟨hzn, shiftSchedule_y_le_term paths hx hsol hΔt hfi_rem hkj hntl.2⟩)
    (fun i j hij hfj_rem hnt ki hki hnode l hl hzi hzj ↦ by
      have hgi := evolveState_posIdx_ge paths hsol Δt i
      have hgj := evolveState_posIdx_ge paths hsol Δt j
      have hpj := evolveRem_add paths hsol Δt j
      have hadd_i := evolveRem_add paths hsol Δt i
      have hpi : (evolveState paths hsol Δt).posIdx i + ki =
          x.posIdx i + (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki) := by omega
      change sol.zSlot i _ l = true at hzi
      change sol.zSlot j _ l = true at hzj
      have hntr := hsol.node_term_right i j hij (by dsimp [evolveRem] at *; omega)
        (by rw [← hpj]; exact hnt) (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + ki)
        (by dsimp [evolveRem] at *; omega) (by rw [← hpi, ← hpj]; exact hnode) l
        (by rw [← hpj]; exact hl) (by rw [← hpj]; exact hzi) (by rw [← hpj]; exact hzj)
      have hnej : ¬ ((evolveState paths hsol Δt).atNode j = true ∧
          (evolveState paths hsol Δt).currentNode paths j =
          paths.nodeAt j ((evolveState paths hsol Δt).posIdx j +
            evolveRem x f (evolveState paths hsol Δt) j)) := by
        rintro ⟨_, hcur⟩; rw [SystemState.currentNode_def] at hcur
        have := paths.nodeAt_inj (hx'.posIdx_le j)
          (by have := (hvalid j).1; rw [remLen_def] at this; omega) hcur
        dsimp [evolveRem] at *; omega
      have hzn : (shiftSchedule paths x (evolveState paths hsol Δt) sol Δt).zNode i j
          (paths.nodeAt j ((evolveState paths hsol Δt).posIdx j +
            evolveRem x f (evolveState paths hsol Δt) j)) = true := by
        by_cases hci : (evolveState paths hsol Δt).atNode i = true ∧
            (evolveState paths hsol Δt).currentNode paths i =
            paths.nodeAt j ((evolveState paths hsol Δt).posIdx j +
              evolveRem x f (evolveState paths hsol Δt) j)
        · exact shiftSchedule_zNode_left hci
        · rw [shiftSchedule_zNode_neither hci hnej, hpj]; exact hntr.1
      exact ⟨hzn, shiftSchedule_y_le_term paths hx hsol hΔt hfj_rem hki hntr.2⟩)
    (fun i j hij hnode hnt l hl ↦ by
      have hpi := evolveRem_add paths hsol Δt i
      have hpj := evolveRem_add paths hsol Δt j
      rw [hpi] at hnode hl hnt ⊢
      rw [hpj] at hnode
      exact hsol.node_term_both i j hij hnode hnt l hl)⟩

/-- Step characterization of recursive feasibility: starting from a valid state `x`, safe
horizon `f`, and feasible schedule `sol` for `\mathcal{P}(x, f)`, after any elapsed time
`Δt ≥ 0` the evolved state `x' = evolveState paths hsol Δt` is deadlock-free, and for every
non-regressive safe horizon `f'` at `x'` there exists a feasible schedule `sol'` for
`\mathcal{P}(x', f')` agreeing with `shiftSchedule` on all stages `< evolveRem x f x' i` and
all prefix binary variables. -/
theorem recursive_feasibility_step {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} (hf : IsSafeHorizon paths x f)
    {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    let x' := evolveState paths hsol Δt
    let f_rem := evolveRem x f x'
    let sol_shift := shiftSchedule paths x x' sol Δt
    IsNotDeadlocked paths x' ∧
      ∀ f' : I → ℕ, IsSafeHorizon paths x' f' → NonRegressiveHorizon x f x' f' →
        ∃ M' : ℝ, ∃ sol' : Schedule I N E,
          IsFeasibleSchedule paths x' f' M' sol' ∧
          (∀ i k, k < f_rem i → sol'.y i k = sol_shift.y i k) ∧
          (∀ i j e,
            (∃ k < f_rem i, ∃ hk : x'.posIdx i + k < paths.len i,
              paths.edgeAt i (x'.posIdx i + k) hk = e) →
            (∃ k < f_rem j, ∃ hk : x'.posIdx j + k < paths.len j,
              paths.edgeAt j (x'.posIdx j + k) hk = e) →
            sol'.zEdge i j e = sol_shift.zEdge i j e) ∧
          (∀ i j n,
            (∃ k ≤ f_rem i, paths.nodeAt i (x'.posIdx i + k) = n) →
            (∃ k ≤ f_rem j, paths.nodeAt j (x'.posIdx j + k) = n) →
            sol'.zNode i j n = sol_shift.zNode i j n) ∧
          (∀ i n l,
            (∃ k ≤ f_rem i, paths.nodeAt i (x'.posIdx i + k) = n) →
            sol'.zSlot i n l = sol_shift.zSlot i n l) := by
  intro x' f_rem sol_shift
  have hx' : IsValidState paths x' := evolveState_valid paths hx hsol hΔt
  have hf_rem : IsSafeHorizon paths x' f_rem := isSafeHorizon_evolveRem paths hf hsol Δt
  obtain ⟨M₀, hfeas₀⟩ := isFeasibleSchedule_shiftSchedule paths hx hsol hΔt
  refine ⟨isNotDeadlocked_of_safeHorizon_feasible paths hx' hf_rem ⟨M₀, sol_shift, hfeas₀⟩,
    fun f' hf' hnr ↦ ?_⟩
  have hle : ∀ i, f_rem i ≤ f' i := fun i ↦ by
    have := hnr i
    have := evolveState_posIdx_ge paths hsol Δt i
    dsimp [f_rem, evolveRem]
    omega
  exact isFeasible_of_safeHorizon_le paths hx' hf_rem hf' hle hfeas₀

/-- Recursive feasibility for `computeSafeHorizon`: for any horizon `f'` produced by the
safe-horizon algorithm from any valid lower bound `f₀` at the evolved state
`x' = evolveState paths hsol Δt`, `\mathcal{P}(x', f')` is feasible. -/
theorem recursive_feasibility_alg2 {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} (hf : IsSafeHorizon paths x f)
    {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {f₀ : I → ℕ}
    (hf₀ : IsHorizonFor paths (evolveState paths hsol Δt) f₀) :
    IsFeasible paths (evolveState paths hsol Δt)
      (computeSafeHorizon paths (evolveState paths hsol Δt) f₀) := by
  have hx' := evolveState_valid paths hx hsol hΔt
  have hnd := (recursive_feasibility_step paths hx hf hsol hΔt).1
  exact (computeSafeHorizon_feasible_iff paths hx' hf₀).mp hnd

/-- Warm-starting recursive feasibility: when the warm-start lower bound `f₀` satisfies
`NonRegressiveHorizon x f x' f₀`, the single adjustment pass `adjustToSafeHorizon paths x' f₀`
already produces a feasible safe horizon at `x'`, and
`computeSafeHorizon paths x' f₀ = adjustToSafeHorizon paths x' f₀`. -/
theorem recursive_feasibility_warmStart {I N E : Type*} [Fintype I] [DecidableEq N] [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} (hf : IsSafeHorizon paths x f)
    {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {f₀ : I → ℕ}
    (hf₀ : IsHorizonFor paths (evolveState paths hsol Δt) f₀)
    (hnr : NonRegressiveHorizon x f (evolveState paths hsol Δt) f₀) :
    IsFeasible paths (evolveState paths hsol Δt)
        (adjustToSafeHorizon paths (evolveState paths hsol Δt) f₀) ∧
      computeSafeHorizon paths (evolveState paths hsol Δt) f₀ =
        adjustToSafeHorizon paths (evolveState paths hsol Δt) f₀ := by
  set x' := evolveState paths hsol Δt
  have hx' := evolveState_valid paths hx hsol hΔt
  have hf_adj := isSafeHorizon_adjustToSafeHorizon paths hx' hf₀
  have hnr_adj : NonRegressiveHorizon x f x' (adjustToSafeHorizon paths x' f₀) := fun i ↦
    (hnr i).trans (Nat.add_le_add_left (adjustToSafeHorizon_ge paths x' f₀ i) _)
  obtain ⟨M', sol', hfeas, _⟩ :=
    (recursive_feasibility_step paths hx hf hsol hΔt).2 (adjustToSafeHorizon paths x' f₀)
      hf_adj hnr_adj
  have hfe : IsFeasible paths x' (adjustToSafeHorizon paths x' f₀) := ⟨M', sol', hfeas⟩
  refine ⟨hfe, computeSafeHorizon_eq_of_feasible paths x' f₀ (fun i ↦ (hf₀ i).1) hfe⟩

end Papers.arxiv_2105_03924
