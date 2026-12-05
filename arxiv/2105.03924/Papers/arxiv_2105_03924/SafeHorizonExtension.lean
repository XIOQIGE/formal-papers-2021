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

public import Papers.arxiv_2105_03924.ScheduleExtension

import Mathlib.Data.Fintype.EquivFin

/-!
# Horizon Extension Feasibility and Deadlock Soundness

Formalization of Remark 1 (``), time-wise horizon
monotonicity preserving prefix schedule variables, and soundness of safe horizons for
deadlock freedom in Vujanic–Hill, *Computationally Efficient Dynamic Traffic Optimization Of
Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.isFeasible_of_safeHorizon_le`: Remark 1
  (``), monotonicity of feasibility from any safe
  horizon `f` to any non-regressive safe horizon `f' ≥ f`, preserving `sol₁` on `[0, f)`.
- `Papers.arxiv_2105_03924.isNotDeadlocked_of_safeHorizon_feasible`: soundness of safe
  horizons for deadlock freedom (`IsFeasible paths x f → IsNotDeadlocked paths x`).

## Source correspondence

- `main.tex`, Section 4.1 (``):
  Remark 1 (``), Theorem 1 part (a) soundness, and
  Section 5.3 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-- **Remark 1** (``): if `f` is a safe horizon for
valid state `x` with feasible schedule `sol₁`, and `f'` is any safe horizon extending `f`
(`∀ i, f i ≤ f' i`), then `\mathcal{P}(x, f')` admits a feasible schedule extending `sol₁` on all
stages `k < f i` and all prefix binary decisions. -/
theorem isFeasible_of_safeHorizon_le {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x)
    {f f' : I → ℕ} (hf : IsSafeHorizon paths x f) (hf' : IsSafeHorizon paths x f')
    (hle : ∀ i, f i ≤ f' i) {M₁ : ℝ} {sol₁ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f M₁ sol₁) :
    ∃ M : ℝ, ∃ sol : Schedule I N E,
      IsFeasibleSchedule paths x f' M sol ∧
      (∀ i k, k < f i → sol.y i k = sol₁.y i k) ∧
      (∀ i j e, (∃ k < f i, ∃ hk : x.posIdx i + k < paths.len i,
          paths.edgeAt i (x.posIdx i + k) hk = e) →
        (∃ k < f j, ∃ hk : x.posIdx j + k < paths.len j,
          paths.edgeAt j (x.posIdx j + k) hk = e) →
        sol.zEdge i j e = sol₁.zEdge i j e) ∧
      (∀ i j n, (∃ k ≤ f i, paths.nodeAt i (x.posIdx i + k) = n) →
        (∃ k ≤ f j, paths.nodeAt j (x.posIdx j + k) = n) →
        sol.zNode i j n = sol₁.zNode i j n) ∧
      (∀ i n l, (∃ k ≤ f i, paths.nodeAt i (x.posIdx i + k) = n) →
        sol.zSlot i n l = sol₁.zSlot i n l) := by
  classical
  set x' := terminalStateOfSchedule paths x f sol₁
  have hx'_safe : IsSafeState paths x' := isSafeState_terminalStateOfSchedule hx hf hsol₁
  let f₂ : I → ℕ := fun i ↦ f' i - f i
  have hf₂_safe : IsSafeHorizon paths x' f₂ := {
    horizon_valid := fun i ↦ by
      have hrem := (hf'.horizon_valid i).1
      rw [remLen_def] at hrem ⊢
      simp only [x', terminalStateOfSchedule_posIdx]
      exact ⟨by dsimp [f₂]; have := hle i; omega,
        fun h ↦ by simp only [terminalStateOfSchedule_atNode] at h; cases h⟩
    terminal_cap := fun n hn ↦ by
      have hcap := hf'.terminal_cap n hn
      have heq : Finset.univ.filter (fun i ↦ paths.nodeAt i (x'.posIdx i + f₂ i) = n) =
          Finset.univ.filter (fun i ↦ paths.nodeAt i (x.posIdx i + f' i) = n) := by
        refine Finset.filter_congr fun i _ ↦ ?_
        have heq_i : x'.posIdx i + f₂ i = x.posIdx i + f' i := by
          simp only [x', terminalStateOfSchedule_posIdx, f₂]
          have := hle i; omega
        rw [heq_i]
      rw [heq]
      exact hcap
  }
  obtain ⟨M₂, sol₂, hsol₂⟩ := exists_schedule_safe_to_safe paths hx'_safe hf₂_safe
  obtain ⟨M, shift, _, _, hfeas⟩ := isFeasibleSchedule_extendSchedule hx hsol₁ hsol₂
  have hf_eq : (fun i ↦ f i + f₂ i) = f' := funext fun i ↦ by
    dsimp [f₂]; have := hle i; omega
  rw [hf_eq] at hfeas
  refine ⟨M, extendSchedule paths x f sol₁ sol₂ shift, hfeas,
    fun i k hk ↦ extendSchedule_y_lt _ _ _ _ _ _ hk,
    fun i j e hi hj ↦ extendSchedule_zEdge_both_prefix _ _ _ _ _ _ hi hj,
    fun i j n hi hj ↦ extendSchedule_zNode_both_prefix _ _ _ _ _ _ hi hj,
    fun i n l hi ↦ extendSchedule_zSlot_prefix _ _ _ _ _ _ hi⟩

/-- **Soundness of Safe Horizons (Theorem 1a, forward direction)**: if `f` is a safe horizon
for valid state `x` and `\mathcal{P}(x, f)` is feasible, then `x` is not deadlocked. -/
theorem isNotDeadlocked_of_safeHorizon_feasible {I N E : Type*} [Fintype I] [DecidableEq N]
    [LinearOrder I] {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} (hf : IsSafeHorizon paths x f)
    (hfeas : IsFeasible paths x f) :
    IsNotDeadlocked paths x := by
  obtain ⟨M₁, sol₁, hsol₁⟩ := hfeas
  have hfull := isSafeHorizon_remLen paths hx
  obtain ⟨M, sol, hfeas', _⟩ :=
    isFeasible_of_safeHorizon_le paths hx hf hfull (fun i ↦ (hf.horizon_valid i).1) hsol₁
  exact ⟨M, sol, hfeas'⟩

end Papers.arxiv_2105_03924
