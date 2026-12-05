module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_12929.Witness

/-!
# Formalization Notes Counterexamples

Compiling Lean 4 counterexamples on genuine intended-domain objects (satisfying all standing and
local assumptions of `arXiv:2110.12929`) documenting the discrepancies between the compiled LaTeX
statements and the verified mathematical theorems in this formalization:

1. `errata_localLagrangian_ne`: sign inconsistency in `algo.tex` (``).
2. `errata_zero_notMem_occupancySet`: zero occupancy initialization in `algo.tex` line 101.
3. `errata_occupancy_decrement_mismatch`: `μ̄^t` / `r_a` vs `μ̃_i^t` / `r^i_a` in `appendix.tex`
   (``, line 99).
4. `errata_primalGrad_second_moment_gt_four_alpha_sq`: omitted `1 / η` factor in
   `appendix.tex` lines 315–322 (`4 α^2` vs `(2 / η) α^2`).
5. `errata_geom_sum_index_mismatch`, `errata_frobenius_norm_gt_one`: geometric-sum index and
   Frobenius-norm projection steps in `appendix.tex` (``,
   ``, lines 53, 67, 398–403, 418, 518).
6. `errata_value_decrement_coeff_mismatch`: mismatched `2 α / n^2` coefficient and `‖v̄ - v*‖^2`
   form in `appendix.tex` (``, lines 125–126, 737–769).
7. `errata_dualityGap_sign_mismatch`, `errata_markov_three_halves`: sign error `+ r_a` in `𝒟_t`
   (`conv_analysis.tex` lines 67, 99; `appendix.tex` line 263) and `3 / 2` Markov factor in
   `appendix.tex` line 1025.
8. `errata_unrounded_trials`: unrounded `K = log_{1/3}(δ / 2)` in `conv_analysis.tex` line 156 and
   `appendix.tex` line 1077.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_12929

private lemma sum_jointAction_fin3 (f : JointAction (fun _ : Fin 3 ↦ Bool) → ℝ) :
    ∑ a : JointAction (fun _ : Fin 3 ↦ Bool), f a =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : Bool × Bool × Bool ≃ JointAction (fun _ : Fin 3 ↦ Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun a ↦ (a 0, a 1, a 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2.1, p.2.2]) f (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma vec3_eq_iff {α : Type*} (x0 x1 x2 y0 y1 y2 : α) :
    ![x0, x1, x2] = ![y0, y1, y2] ↔ x0 = y0 ∧ x1 = y1 ∧ x2 = y2 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h0, h1, h2⟩ ↦ by
    ext i; fin_cases i <;> assumption⟩

section Errata1To3

/-- Printed local Lagrangian from `algo.tex` line 39 (`(I - P_a) v + r^i(a)`). -/
noncomputable def printedLocalLagrangian {ι S : Type*} {A : ι → Type*} [Fintype S]
    [Fintype (JointAction A)] (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (i : ι) (μ : S × JointAction A → ℝ) (v : S → ℝ) : ℝ :=
  ∑ s : S, ∑ a : JointAction A,
    μ (s, a) * (v s - ∑ s' : S, P s a s' * v s' + localReward P rStep i s a)

/-- **Erratum 1 (`algo.tex:39`, ``)**: with `(I - P_a) v + r^i(a)` in
`L_i`, the node-separability identity `L(μ, v) = ∑ i, L_i(μ, v)` fails on `(witnessMDP,
witnessRewards)` at feasible `(uniformOccupancy, v) ∈ occupancySet 4 × valueBoundSet 1`.
Repaired in `globalLagrangian_eq_sum_localLagrangian`. -/
theorem errata_localLagrangian_ne :
    let μ : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) → ℝ := uniformOccupancy
    let v : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
    μ ∈ occupancySet 4 ∧ v ∈ valueBoundSet 1 ∧
      globalLagrangian witnessMDP witnessRewards μ v ≠
        ∑ i : Fin 3, printedLocalLagrangian witnessMDP witnessRewards i μ v := by
  intro μ v
  refine ⟨uniformOccupancy_mem_occupancySet (by norm_num), fun s ↦ ?_, ?_⟩
  · dsimp only [v]; split_ifs <;> norm_num
  · intro heq
    have hdiff :
        globalLagrangian witnessMDP witnessRewards μ v -
          ∑ i : Fin 3, printedLocalLagrangian witnessMDP witnessRewards i μ v =
        2 * 3 * ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μ (s, a) * (∑ s' : Fin 2, witnessMDP s a s' * v s' - v s) := by
      have hsub :
          globalLagrangian witnessMDP witnessRewards μ v -
            ∑ i : Fin 3, printedLocalLagrangian witnessMDP witnessRewards i μ v =
          ∑ _i : Fin 3, 2 * ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
            μ (s, a) * (∑ s' : Fin 2, witnessMDP s a s' * v s' - v s) := by
        rw [globalLagrangian_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [printedLocalLagrangian, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hsub, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hw0 (b0 b1 b2 : Bool) : ![b0, b1, b2] 0 = b0 := rfl
    have hw1 (b0 b1 b2 : Bool) : ![b0, b1, b2] 1 = b1 := rfl
    have hw2 (b0 b1 b2 : Bool) : ![b0, b1, b2] 2 = b2 := rfl
    have hval :
        ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μ (s, a) * (∑ s' : Fin 2, witnessMDP s a s' * v s' - v s) = -(3 / 128 : ℝ) := by
      simp only [μ, uniformOccupancy_apply, Fin.sum_univ_two, sum_jointAction_fin3,
        witnessMDP_def, v, Fin.isValue, hw0, hw1, hw2, Bool.false_and, Bool.true_and,
        Bool.false_or, Bool.true_or, ↓reduceIte, h10]
      norm_num
    rw [heq, sub_self, hval] at hdiff
    norm_num at hdiff

/-- **Erratum 2 (`algo.tex:101`)**: zero occupancy `0` is not in `occupancySet τ` (unit-mass and
positive-marginal constraints fail). Repaired via `uniformOccupancy_mem_occupancySet` and
`rmapdOccupancy_mem_occupancySet`. -/
theorem errata_zero_notMem_occupancySet :
    (0 : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) → ℝ) ∉ occupancySet 4 := by
  intro h
  have h1 := h.2.1
  simp at h1

/-- **Erratum 3 (`appendix.tex:99`, ``)**: using `(μ̄ - μ*)` and
team reward `r` differs from the actual conditional expectation identity using consensus `μ̃_i` and
local rewards `r^i` (`occupancy_decrement`). Witnessed on `witnessMDP`, `witnessRewards`,
`Matrix.lazyPeriodicFinThree 0`, and feasible occupancies in `occupancySet 4`. -/
theorem errata_occupancy_decrement_mismatch :
    let a0 : JointAction (fun _ : Fin 3 ↦ Bool) := ![false, false, false]
    let a1 : JointAction (fun _ : Fin 3 ↦ Bool) := ![true, false, false]
    let μ : Fin 3 → Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) → ℝ := fun i sa ↦
      if i = 0 then
        if sa = (0, a0) then 3 / 32 else if sa = (0, a1) then 1 / 32 else 1 / 16
      else uniformOccupancy sa
    let μtilde := consensusVec (Matrix.lazyPeriodicFinThree 0) μ
    let μbar := agentMean μ
    let μstar := optOccupancy isErgodicMDP_witnessMDP.isUnichain witnessRewards
    let v : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
    (∀ i, μ i ∈ occupancySet 4) ∧ (∀ i, v i ∈ valueBoundSet 1) ∧
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          (μtilde i (s, a) - μstar (s, a)) *
            (∑ s' : Fin 2, witnessMDP s a s' * v i s' - v i s +
              localReward witnessMDP witnessRewards i s a) ≠
        (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          (μbar (s, a) - μstar (s, a)) *
            (∑ s' : Fin 2, witnessMDP s a s' * v i s' - v i s +
              teamReward witnessMDP witnessRewards s a) := by
  intro a0 a1 μ μtilde μbar μstar v
  have h10_2 : (1 : Fin 2) ≠ 0 := by decide
  have hμ_mem : ∀ i, μ i ∈ occupancySet 4 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨fun sa ↦ ?_, ?_, fun s ↦ ?_⟩
      · dsimp only [μ]; split_ifs <;> norm_num
      · rw [Fintype.sum_prod_type]
        simp only [μ, ↓reduceIte, Fin.sum_univ_two, sum_jointAction_fin3, a0, a1,
          Prod.mk.injEq, h10_2, false_and, true_and, vec3_eq_iff, Fin.isValue]
        norm_num
      · have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt4]
        fin_cases s <;>
          simp only [μ, ↓reduceIte, sum_jointAction_fin3, Fin.isValue, a0, a1,
            Prod.mk.injEq, true_and, vec3_eq_iff] <;>
          norm_num
    · simp only [μ, hi, ↓reduceIte]; exact uniformOccupancy_mem_occupancySet (by norm_num)
  refine ⟨hμ_mem, fun _ _ ↦ by simp [v], fun heq ↦ ?_⟩
  have hcancel1 :
      ∑ i : Fin 3, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μstar (s, a) * localReward witnessMDP witnessRewards i s a =
        (3 : ℝ) * ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μstar (s, a) * teamReward witnessMDP witnessRewards s a := by
    rw [Finset.sum_comm]
    have hswap :
        ∑ s : Fin 2, ∑ i : Fin 3, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
            μstar (s, a) * localReward witnessMDP witnessRewards i s a =
          ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool), ∑ i : Fin 3,
            μstar (s, a) * localReward witnessMDP witnessRewards i s a :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm, ← card_mul_teamReward witnessMDP witnessRewards s a]
    norm_num
  have hzero :
      (∑ i : Fin 3, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μtilde i (s, a) * localReward witnessMDP witnessRewards i s a) -
        3 * ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μbar (s, a) * teamReward witnessMDP witnessRewards s a = 0 := by
    have hmul3 := congrArg (3 * ·) heq
    simp only [v, mul_zero, Finset.sum_const_zero, sub_zero, zero_add] at hmul3
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hmul3
    ring_nf at hmul3
    linarith [hcancel1]
  have h10_3 : (1 : Fin 3) ≠ 0 := by decide
  have h20_3 : (2 : Fin 3) ≠ 0 := by decide
  have h01_2 : (0 : Fin 2) ≠ 1 := by decide
  have hev0 : Even (0 : ℕ) := by decide
  have hw0 (b0 b1 b2 : Bool) : ![b0, b1, b2] 0 = b0 := rfl
  have hw1 (b0 b1 b2 : Bool) : ![b0, b1, b2] 1 = b1 := rfl
  have hw2 (b0 b1 b2 : Bool) : ![b0, b1, b2] 2 = b2 := rfl
  have hnum :
      (∑ i : Fin 3, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μtilde i (s, a) * localReward witnessMDP witnessRewards i s a) -
        3 * ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μbar (s, a) * teamReward witnessMDP witnessRewards s a = -(1 / 768 : ℝ) := by
    simp only [μtilde, μbar, consensusVec_apply, agentMean_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, sum_jointAction_fin3, localReward_apply, teamReward_apply,
      Matrix.lazyPeriodicFinThree_def, hev0, μ, uniformOccupancy_apply, witnessMDP_def,
      witnessRewards_def, a0, a1, Prod.mk.injEq, h10_2, h01_2, h10_3, h20_3, vec3_eq_iff,
      Fin.isValue, hw0, hw1, hw2, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
      ↓reduceIte, false_and, true_and, Fintype.card_fin, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  rw [hnum] at hzero
  norm_num at hzero

end Errata1To3

section Errata4To6

/-- Symmetric 3-agent doubly stochastic network with diagonal `η = 1 / 20`. -/
noncomputable def etaSmallW : ℕ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ Matrix.of fun i j ↦ if i = j then 1 / 20 else 19 / 40

lemma isPeriodicNetwork_etaSmallW : IsPeriodicNetwork etaSmallW 1 (1 / 20) := by
  refine ⟨le_rfl, by norm_num, by norm_num, fun _ ↦ ?_, fun _ i j ↦ ?_, fun _ i ↦ ?_,
    fun _ i j hij ↦ ?_, fun _ u v ↦ ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [etaSmallW, Matrix.of_apply]; split_ifs <;> norm_num
    · fin_cases i <;> simp [etaSmallW, Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> simp [etaSmallW, Fin.sum_univ_three] <;> norm_num
  · simp only [etaSmallW, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
  · simp [etaSmallW]
  · simp only [etaSmallW, Matrix.of_apply] at hij ⊢; split_ifs <;> norm_num
  · refine Relation.ReflTransGen.single ?_
    simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq]
    refine ⟨0, by norm_num, ?_⟩
    simp only [etaSmallW, Matrix.of_apply]; split_ifs <;> norm_num

/-- **Erratum 4 (`appendix.tex:315–322`)**: omitting the `1 / η` factor yields `E[‖d_i‖^2 | F_t] ≤
4 α^2`, which fails on `(etaSmallW, witnessMDP)` with `η = 1 / 20`, `α = 1`, and feasible
occupancies in `occupancySet 4` (where the second moment exceeds `4 * α^2 = 4`, while obeying the
repaired `(2 / η) α^2 = 40` bound in `condExp_sum_sq_rmapdPrimalGrad_le`). -/
theorem errata_primalGrad_second_moment_gt_four_alpha_sq :
    let a1 : JointAction (fun _ : Fin 3 ↦ Bool) := ![true, true, true]
    let μ : Fin 3 → Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) → ℝ := fun i sa ↦
      if i = 0 then
        if sa = (0, a1) then 1 / 2 else 1 / 30
      else
        if sa = (0, a1) then 1 / 100 else 33 / 500
    let μtilde := consensusVec (etaSmallW 0) μ
    (∀ i, μ i ∈ occupancySet 4) ∧
      4 * (1 : ℝ) ^ 2 <
        ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool), μtilde 0 (s, a) *
          ∑ s' : Fin 2, witnessMDP s a s' *
            ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (s, a, s')) 0)‖ ^ 2 := by
  intro a1 μ μtilde
  have h10_2 : (1 : Fin 2) ≠ 0 := by decide
  have h01_2 : (0 : Fin 2) ≠ 1 := by decide
  have hμ_mem : ∀ i, μ i ∈ occupancySet 4 := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨fun sa ↦ ?_, ?_, fun s ↦ ?_⟩
      · dsimp only [μ]; split_ifs <;> norm_num
      · rw [Fintype.sum_prod_type]
        simp only [μ, ↓reduceIte, Fin.sum_univ_two, sum_jointAction_fin3, a1,
          Prod.mk.injEq, h10_2, false_and, true_and, vec3_eq_iff, Fin.isValue]
        norm_num
      · rw [hsqrt4]
        fin_cases s <;>
          simp only [μ, ↓reduceIte, sum_jointAction_fin3, Fin.isValue, a1,
            Prod.mk.injEq, vec3_eq_iff] <;>
          norm_num
    · refine ⟨fun sa ↦ ?_, ?_, fun s ↦ ?_⟩
      · dsimp only [μ]; split_ifs <;> norm_num
      · rw [Fintype.sum_prod_type]
        simp only [μ, hi, ↓reduceIte, Fin.sum_univ_two, sum_jointAction_fin3, a1,
          Prod.mk.injEq, h10_2, false_and, true_and, vec3_eq_iff, Fin.isValue]
        norm_num
      · rw [hsqrt4]
        fin_cases s <;>
          simp only [μ, hi, ↓reduceIte, sum_jointAction_fin3, Fin.isValue, a1,
            Prod.mk.injEq, vec3_eq_iff] <;>
          norm_num
  refine ⟨hμ_mem, ?_⟩
  have hterm_ge :
      (4 : ℝ) * 1 ^ 2 <
        μtilde 0 (0, a1) * (witnessMDP 0 a1 1 *
          ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a1, 1)) 0)‖ ^ 2) := by
    have hμ0 : μ 0 (0, a1) = 1 / 2 := by simp [μ]
    have hμt : μtilde 0 (0, a1) = 69 / 2000 := by
      have h10_3 : (1 : Fin 3) ≠ 0 := by decide
      have h20_3 : (2 : Fin 3) ≠ 0 := by decide
      simp only [μtilde, consensusVec_apply, Fin.sum_univ_three, etaSmallW, Matrix.of_apply, μ,
        Fin.isValue, ↓reduceIte, h10_3, h20_3]
      norm_num
    have hP01 : witnessMDP 0 a1 1 = 5 / 8 := by
      simp [witnessMDP_def, a1, Matrix.cons_val_zero, Matrix.cons_val_one, h10_2]
    have hnorm :
        ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a1, 1)) 0)‖ ^ 2 =
          2 * (μ 0 (0, a1) / μtilde 0 (0, a1)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, primalGrad_apply,
        Fin.isValue, ↓reduceIte, h01_2, h10_2, mul_one]
      ring
    rw [hnorm, hμ0, hμt, hP01]
    norm_num
  have h_eta_nn (i j : Fin 3) : 0 ≤ etaSmallW 0 i j := by
    simp only [etaSmallW, Matrix.of_apply]; split_ifs <;> norm_num
  have hnn : ∀ s : Fin 2, ∀ a : JointAction (fun _ : Fin 3 ↦ Bool), ∀ s' : Fin 2,
      0 ≤ μtilde 0 (s, a) * (witnessMDP s a s' *
        ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (s, a, s')) 0)‖ ^ 2) := by
    intro s a s'
    have hμt_nn : 0 ≤ μtilde 0 (s, a) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (h_eta_nn 0 j) ((hμ_mem j).1 (s, a))
    exact mul_nonneg hμt_nn
      (mul_nonneg (isMDPTransitionKernel_witnessMDP.nonneg s a s') (sq_nonneg _))
  have hs' :
      μtilde 0 (0, a1) * (witnessMDP 0 a1 1 *
          ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a1, 1)) 0)‖ ^ 2) ≤
        ∑ s' : Fin 2, μtilde 0 (0, a1) * (witnessMDP 0 a1 s' *
          ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a1, s')) 0)‖ ^ 2) :=
    Finset.single_le_sum (f := fun s' ↦ μtilde 0 (0, a1) * (witnessMDP 0 a1 s' *
      ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a1, s')) 0)‖ ^ 2))
      (fun s' _ ↦ hnn 0 a1 s') (Finset.mem_univ 1)
  have ha :
      (∑ s' : Fin 2, μtilde 0 (0, a1) * (witnessMDP 0 a1 s' *
          ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a1, s')) 0)‖ ^ 2)) ≤
        ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          ∑ s' : Fin 2, μtilde 0 (0, a) * (witnessMDP 0 a s' *
            ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a, s')) 0)‖ ^ 2) :=
    Finset.single_le_sum (f := fun a ↦ ∑ s' : Fin 2, μtilde 0 (0, a) * (witnessMDP 0 a s' *
      ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a, s')) 0)‖ ^ 2))
      (fun a _ ↦ Finset.sum_nonneg fun s' _ ↦ hnn 0 a s') (Finset.mem_univ a1)
  have hs :
      (∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          ∑ s' : Fin 2, μtilde 0 (0, a) * (witnessMDP 0 a s' *
            ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (0, a, s')) 0)‖ ^ 2)) ≤
        ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          μtilde 0 (s, a) * ∑ s' : Fin 2, witnessMDP s a s' *
            ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (s, a, s')) 0)‖ ^ 2 := by
    have hpush := Finset.single_le_sum (f := fun s : Fin 2 ↦
      ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
        ∑ s' : Fin 2, μtilde 0 (s, a) * (witnessMDP s a s' *
          ‖WithLp.toLp 2 (primalGrad 1 μ μtilde (fun _ ↦ (s, a, s')) 0)‖ ^ 2))
      (fun s _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s' _ ↦ hnn s a s')
      (Finset.mem_univ 0)
    refine hpush.trans_eq (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [Finset.mul_sum]
  exact lt_of_lt_of_le hterm_ge (hs'.trans (ha.trans hs))

/-- **Erratum 5a (`appendix.tex:53,67,418,518`, ``)**: the finite geometric sum
`∑ u < t, ρ ^ u` equals `(1 - ρ ^ t) / (1 - ρ)`, not `(1 - ρ ^ (t - 1)) / (1 - ρ)`. At `t = 1`
and `ρ = rhoConst (Fin 3) 2 (1 / 2) ∈ (0, 1)`, the two sides evaluate to `1` and `0`. -/
theorem errata_geom_sum_index_mismatch :
    let ρ := rhoConst (Fin 3) 2 (1 / 2)
    ∑ u ∈ Finset.range 1, ρ ^ u ≠ (1 - ρ ^ (1 - 1)) / (1 - ρ) := by
  intro ρ
  simp

/-- **Erratum 5b (`appendix.tex:398–403`, ``)**: the Frobenius norm of
`(I_n - completeConsensus n) ⊗ I_d` is `√((n - 1) * d)` (equal to `2 > 1` for `n = 3, d = 2`),
whereas the operator `L²` norm is `≤ 1` (`norm_kronIdMap_one_sub_completeConsensus_le`). -/
theorem errata_frobenius_norm_gt_one :
    1 < ∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 2, ∑ s' : Fin 2,
      (((if i = j then (1 : ℝ) else 0) - 1 / 3) * (if s = s' then (1 : ℝ) else 0)) ^ 2 := by
  simp [Fin.sum_univ_three]
  norm_num

/-- Toy 2-state, 3-agent MDP with uniform `1 / 2` transitions used for `Erratum 6`. -/
noncomputable def errataMDP : Fin 2 → JointAction (fun _ : Fin 3 ↦ Bool) → Fin 2 → ℝ :=
  fun _ _ _ ↦ 1 / 2

/-- State-dependent `[0, 1]` reward for `errataMDP` yielding explicit exact bias
`v*(0) = 1 / 2`, `v*(1) = -(1 / 2)`. -/
def errataRewards : Fin 3 → Fin 2 → JointAction (fun _ : Fin 3 ↦ Bool) → Fin 2 → ℝ :=
  fun _ s _ _ ↦ if s = 0 then 1 else 0

lemma isErgodicMDP_errataMDP : IsErgodicMDP errataMDP 4 := by
  have hP : IsMDPTransitionKernel errataMDP := by
    rw [isMDPTransitionKernel_iff]
    refine fun _ ↦ ⟨fun _ _ ↦ by norm_num [errataMDP], fun _ ↦ ?_⟩
    simp [errataMDP]
  have hU : IsUnichainMDP errataMDP := by
    rw [isUnichainMDP_iff]
    refine ⟨hP, fun d ↦ ?_⟩
    have hd := isStochasticMatrix_deterministicPolicyMatrix d
    have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hd
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hM]
    refine ⟨0, fun s ↦ ⟨1, ?_⟩⟩
    rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    norm_num [errataMDP]
  refine ⟨hU, by norm_num, fun π hπ s ↦ ?_⟩
  have hPπ := hU.isUnichain_stochastic hπ
  have hstat_eq : policyStationary hPπ = fun _ ↦ 1 / 2 := by
    symm
    refine eq_policyStationary hPπ ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun _ ↦ by norm_num, by simp⟩
    · rw [isStationaryMeasure_iff]
      ext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mdpPolicyTransitionMatrix_apply,
        errataMDP]
      have hs0 := hπ.row_sum 0
      have hs1 := hπ.row_sum 1
      rw [← Finset.mul_sum, hs0, ← Finset.mul_sum, hs1]
      ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hstat_eq, hsqrt4]
  norm_num

lemma errataMDP_optAvgReward_and_optBias :
    let hU := isErgodicMDP_errataMDP.isUnichain
    optAvgReward hU errataRewards = 1 / 2 ∧
      optBias hU errataRewards = fun s : Fin 2 ↦ if s = 0 then 1 / 2 else -(1 / 2) := by
  intro hU
  let dstar := optGreedyRule hU errataRewards
  let hPd := hU.isUnichain_deterministic dstar
  have hstat_eq : policyStationary hPd = fun _ ↦ 1 / 2 := by
    symm
    refine eq_policyStationary hPd ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun _ ↦ by norm_num, by simp⟩
    · rw [isStationaryMeasure_iff]
      ext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix, errataMDP]
      ring
  have hteam (s : Fin 2) (a : JointAction (fun _ : Fin 3 ↦ Bool)) :
      teamReward errataMDP errataRewards s a = if s = 0 then 1 else 0 := by
    simp only [teamReward_apply, localReward_apply, errataMDP, errataRewards]
    fin_cases s <;> simp
  have hopt : optAvgReward hU errataRewards = 1 / 2 := by
    rw [← policyAvgReward_optGreedyRule hU errataRewards, policyAvgReward_eq_dotProduct, dotProduct,
      Fin.sum_univ_two, hstat_eq]
    simp only [mdpPolicyCost_deterministicPolicyMatrix, hteam]
    norm_num
  have hdot := optStationary_dotProduct_optBias hU errataRewards
  rw [hstat_eq, dotProduct, Fin.sum_univ_two] at hdot
  have hp0 := optBias_poisson hU errataRewards 0
  have hp1 := optBias_poisson hU errataRewards 1
  simp_rw [hopt, hteam] at hp0 hp1
  simp only [errataMDP, Fin.sum_univ_two] at hp0 hp1
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h01] at hp0 hp1
  have hv0 : optBias hU errataRewards 0 = 1 / 2 := by linarith
  have hv1 : optBias hU errataRewards 1 = -(1 / 2) := by linarith
  refine ⟨hopt, ?_⟩
  ext s
  fin_cases s
  · simpa using hv0
  · simpa [h01] using hv1

/-- **Erratum 6 (`appendix.tex:125–126,769`, ``)**: the linear-in-`α`
cross term in the average-value recursion uses `(2 α / n^2)` instead of `2 α`, and line 769 claims
the pointwise/expected bound with `n⁻¹ O(α^2) ≤ (2 / n) α^2`. On `(errataMDP, errataRewards)`
with `n = 3`, `v_i = 0`, `μ_i ∈ occupancySet 4`, and `α = 1 / 10`, Jensen's inequality gives
`E[‖v̄^{t+1} - v*‖₂²]` strictly larger than the printed right-hand side. -/
theorem errata_value_decrement_coeff_mismatch :
    let hU := isErgodicMDP_errataMDP.isUnichain
    let vstar := optBias hU errataRewards
    let α : ℝ := 1 / 10
    let μ : Fin 3 → Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) → ℝ := fun _ sa ↦
      if sa.1 = 0 then 1 / 32 else 3 / 32
    let μtilde := consensusVec (Matrix.lazyPeriodicFinThree 0) μ
    let v : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
    let vbar : Fin 2 → ℝ := agentMean v
    let nextBar (z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) : Fin 2 → ℝ :=
      agentMean fun i ↦ projValueSet 1 (consensusVec (Matrix.lazyPeriodicFinThree 0) v i +
        primalGrad α μ μtilde z i)
    let prob (z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) : ℝ :=
      ∏ i : Fin 3, μtilde i ((z i).1, (z i).2.1) * errataMDP (z i).1 (z i).2.1 (z i).2.2
    (∀ i, μ i ∈ occupancySet 4) ∧
      (∑ s : Fin 2, (vbar s - vstar s) ^ 2) +
          (2 * α / 3) * (1 / 3) * ∑ s : Fin 2, (vbar s - vstar s) *
            ∑ i : Fin 3, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
              (μtilde i (s, a) - ∑ s' : Fin 2, errataMDP s' a s * μtilde i (s', a)) +
          (1 / 9 : ℝ) * ∑ _i : Fin 3, (2 * α ^ 2) <
        ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * ∑ s : Fin 2, (nextBar z s - vstar s) ^ 2 := by
  intro hU vstar α μ μtilde v vbar nextBar prob
  have h10_2 : (1 : Fin 2) ≠ 0 := by decide
  have h01_2 : (0 : Fin 2) ≠ 1 := by decide
  have hμ_mem : ∀ i, μ i ∈ occupancySet 4 := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    intro i
    refine ⟨fun sa ↦ ?_, ?_, fun s ↦ ?_⟩
    · dsimp only [μ]; split_ifs <;> norm_num
    · rw [Fintype.sum_prod_type]
      simp only [μ, Fin.sum_univ_two, sum_jointAction_fin3]
      norm_num
    · rw [hsqrt4]
      fin_cases s <;> simp only [μ, sum_jointAction_fin3, Fin.isValue] <;> norm_num
  have hvstar_eq : vstar = fun s : Fin 2 ↦ if s = 0 then 1 / 2 else -(1 / 2) :=
    errataMDP_optAvgReward_and_optBias.2
  have hμtilde_eq (i : Fin 3) (sa : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool)) :
      μtilde i sa = μ 0 sa := by
    simp only [μtilde, consensusVec_apply]
    have hconst : ∀ j : Fin 3, μ j sa = μ 0 sa := fun _ ↦ rfl
    simp_rw [hconst, ← Finset.sum_mul,
      sum_row_of_mem_doublyStochastic (isPeriodicNetwork_lazyPeriodicFinThree.doublyStochastic 0) i,
      one_mul]
  have hv_zero : ∀ i : Fin 3, consensusVec (Matrix.lazyPeriodicFinThree 0) v i = 0 := fun i ↦ by
    ext s; simp [consensusVec_apply, v]
  have hno_clip (z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) (i : Fin 3) :
      projValueSet 1 (consensusVec (Matrix.lazyPeriodicFinThree 0) v i +
          primalGrad α μ μtilde z i) =
        primalGrad α μ μtilde z i := by
    ext s
    rw [projValueSet_apply, hv_zero, Pi.add_apply, Pi.zero_apply, zero_add]
    have hbound : |primalGrad α μ μtilde z i s| ≤ 2 * ((1 : ℕ) : ℝ) := by
      simp only [primalGrad_apply, hμtilde_eq i]
      have hpos : 0 < μ 0 ((z i).1, (z i).2.1) := by dsimp only [μ]; split_ifs <;> norm_num
      rw [div_self hpos.ne', one_mul, abs_mul, abs_of_nonneg (by norm_num [α] : (0 : ℝ) ≤ α)]
      have hdiff : |(if s = (z i).1 then (1 : ℝ) else 0) -
          (if s = (z i).2.2 then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
      dsimp only [α]
      nlinarith
    obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
    norm_num at hlo hhi ⊢
    rw [min_eq_right hhi, max_eq_right hlo]
  let pStep (i : Fin 3) (u : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) × Fin 2) : ℝ :=
    μtilde i (u.1, u.2.1) * errataMDP u.1 u.2.1 u.2.2
  have hpStep_nn (i : Fin 3) (u : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) × Fin 2) :
      0 ≤ pStep i u := by
    dsimp only [pStep]
    rw [hμtilde_eq i]
    exact mul_nonneg ((hμ_mem 0).1 (u.1, u.2.1)) (by norm_num [errataMDP])
  have hpStep_sum (i : Fin 3) :
      ∑ u : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) × Fin 2, pStep i u = 1 := by
    simp only [pStep, hμtilde_eq i, Fintype.sum_prod_type]
    have hinner (s : Fin 2) (a : JointAction (fun _ : Fin 3 ↦ Bool)) :
        ∑ s' : Fin 2, μ 0 (s, a) * errataMDP s a s' = μ 0 (s, a) := by
      simp [errataMDP]; ring
    simp_rw [hinner]
    simpa only [Fintype.sum_prod_type] using (hμ_mem 0).2.1
  have hprob_nn (z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) : 0 ≤ prob z :=
    Finset.prod_nonneg fun i _ ↦ hpStep_nn i (z i)
  have hprob_sum : ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool), prob z = 1 := by
    have hps := Fintype.prod_sum (fun i u ↦ pStep i u)
    simp_rw [hpStep_sum, Finset.prod_const_one] at hps
    exact hps.symm
  have hagent_mean (i : Fin 3) (s : Fin 2) :
      ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * primalGrad α μ μtilde z i s =
        if s = 0 then -(1 / 40 : ℝ) else 1 / 40 := by
    let g (u : Fin 2 × JointAction (fun _ : Fin 3 ↦ Bool) × Fin 2) : ℝ :=
      α * ((if s = u.1 then (1 : ℝ) else 0) - (if s = u.2.2 then 1 else 0))
    have hterm (z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) :
        prob z * primalGrad α μ μtilde z i s =
          ∏ j : Fin 3, (if j = i then pStep j (z j) * g (z j) else pStep j (z j)) := by
      have hpg : primalGrad α μ μtilde z i s = g (z i) := by
        simp only [primalGrad_apply, hμtilde_eq i]
        have hpos : 0 < μ 0 ((z i).1, (z i).2.1) := by dsimp only [μ]; split_ifs <;> norm_num
        rw [div_self hpos.ne', one_mul]
      rw [hpg]
      have hprod_split :
          (∏ j : Fin 3, (if j = i then pStep j (z j) * g (z j) else pStep j (z j))) =
            (pStep i (z i) * g (z i)) *
              ∏ j ∈ Finset.univ.erase i, pStep j (z j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        refine congrArg ((pStep i (z i) * g (z i)) * ·)
          (Finset.prod_congr rfl fun j hj ↦ ?_)
        simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      have hprob_split :
          prob z = pStep i (z i) * ∏ j ∈ Finset.univ.erase i, pStep j (z j) := by
        dsimp only [prob]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ pStep j (z j)) (Finset.mem_univ i)]
      rw [hprod_split, hprob_split]
      ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun j u ↦ if j = i then pStep j u * g u else pStep j u)]
    have hprod_one :
        (∏ j : Fin 3, ∑ u, (if j = i then pStep j u * g u else pStep j u)) =
          ∑ u, pStep i u * g u := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hsingle : (∑ u, (if i = i then pStep i u * g u else pStep i u)) =
          ∑ u, pStep i u * g u := by simp
      have hrest :
          (∏ j ∈ Finset.univ.erase i, ∑ u, (if j = i then pStep j u * g u else pStep j u)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
          exact hpStep_sum j
      rw [hsingle, hrest, mul_one]
    rw [hprod_one]
    simp only [pStep, hμtilde_eq i, g, Fintype.sum_prod_type]
    fin_cases s <;>
      simp only [Fin.sum_univ_two, sum_jointAction_fin3, μ, errataMDP, α, Fin.isValue,
        ↓reduceIte, h10_2] <;>
      norm_num
  have hmean_nextBar (s : Fin 2) :
      ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool), prob z * nextBar z s =
        if s = 0 then -(1 / 40 : ℝ) else 1 / 40 := by
    have hnb (z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) :
        nextBar z s = (3 : ℝ)⁻¹ * ∑ i : Fin 3, primalGrad α μ μtilde z i s := by
      dsimp only [nextBar, agentMean_apply]
      simp_rw [hno_clip z]
      norm_num
    calc
      ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool), prob z * nextBar z s
          = ∑ z, (3 : ℝ)⁻¹ * ∑ i : Fin 3, prob z * primalGrad α μ μtilde z i s := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [hnb z, ← mul_assoc, mul_comm (prob z), mul_assoc, Finset.mul_sum]
      _ = (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ z, prob z * primalGrad α μ μtilde z i s := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (3 : ℝ)⁻¹ * ((3 : ℝ) * (if s = 0 then -(1 / 40 : ℝ) else 1 / 40)) := by
            have hsum_i :
                ∑ i : Fin 3, ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
                    prob z * primalGrad α μ μtilde z i s =
                  (3 : ℝ) * (if s = 0 then -(1 / 40 : ℝ) else 1 / 40) := by
              simp_rw [hagent_mean _ s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              norm_num
            rw [hsum_i]
      _ = if s = 0 then -(1 / 40 : ℝ) else 1 / 40 := by ring
  have hjensen (s : Fin 2) :
      (∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * (nextBar z s - vstar s)) ^ 2 ≤
        ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * (nextBar z s - vstar s) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)))
      (fun z ↦ Real.sqrt (prob z))
      (fun z ↦ Real.sqrt (prob z) * (nextBar z s - vstar s))
    have hleft :
        (∑ z, Real.sqrt (prob z) * (Real.sqrt (prob z) * (nextBar z s - vstar s))) =
          ∑ z, prob z * (nextBar z s - vstar s) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hprob_nn z)]
    have hright1 : ∑ z, (Real.sqrt (prob z)) ^ 2 = 1 := by
      rw [← hprob_sum]
      exact Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (hprob_nn z)
    have hright2 :
        ∑ z, (Real.sqrt (prob z) * (nextBar z s - vstar s)) ^ 2 =
          ∑ z, prob z * (nextBar z s - vstar s) ^ 2 :=
      Finset.sum_congr rfl fun z _ ↦ by rw [mul_pow, Real.sq_sqrt (hprob_nn z)]
    rw [hleft, hright1, hright2, one_mul] at hcs
    exact hcs
  have hlhs_ge :
      (441 / 800 : ℝ) ≤
        ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * ∑ s : Fin 2, (nextBar z s - vstar s) ^ 2 := by
    have hswap :
        (∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
            prob z * ∑ s : Fin 2, (nextBar z s - vstar s) ^ 2) =
          ∑ s : Fin 2, ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
            prob z * (nextBar z s - vstar s) ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hexp (s : Fin 2) :
        ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool), prob z * (nextBar z s - vstar s) =
          (if s = 0 then -(1 / 40 : ℝ) else 1 / 40) - vstar s := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul,
        hmean_nextBar s]
    rw [hswap]
    have hge0 : (441 / 1600 : ℝ) ≤
        ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * (nextBar z 0 - vstar 0) ^ 2 := by
      refine le_trans ?_ (hjensen 0)
      rw [hexp 0, hvstar_eq]
      norm_num
    have hge1 : (441 / 1600 : ℝ) ≤
        ∑ z : AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool),
          prob z * (nextBar z 1 - vstar 1) ^ 2 := by
      refine le_trans ?_ (hjensen 1)
      rw [hexp 1, hvstar_eq]
      norm_num [h10_2]
    rw [Fin.sum_univ_two]
    linarith
  have hrhs_eq :
      (∑ s : Fin 2, (vbar s - vstar s) ^ 2) +
          (2 * α / 3) * (1 / 3) * ∑ s : Fin 2, (vbar s - vstar s) *
            ∑ i : Fin 3, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
              (μtilde i (s, a) - ∑ s' : Fin 2, errataMDP s' a s * μtilde i (s', a)) +
          (1 / 9 : ℝ) * ∑ _i : Fin 3, (2 * α ^ 2) =
        157 / 300 := by
    have hvbar0 : ∀ s, vbar s = 0 := fun s ↦ by simp [vbar, agentMean_apply, v]
    simp_rw [hvbar0, zero_sub, neg_sq, hvstar_eq, hμtilde_eq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, sum_jointAction_fin3, μ, errataMDP, α,
      Fin.isValue, ↓reduceIte, h10_2]
    norm_num
  refine ⟨hμ_mem, ?_⟩
  rw [hrhs_eq]
  linarith

end Errata4To6

section Errata7And8

/-- Constant unit reward `rStep ≡ 1` (`IsLocalStepRewards`) witnessing Theorem 1 sign mismatch. -/
def constOneRewards : Fin 3 → Fin 2 → JointAction (fun _ : Fin 3 ↦ Bool) → Fin 2 → ℝ :=
  fun _ _ _ _ ↦ 1

lemma isLocalStepRewards_constOneRewards : IsLocalStepRewards constOneRewards :=
  fun _ _ _ _ ↦ ⟨by norm_num [constOneRewards], by norm_num [constOneRewards]⟩

/-- Printed duality gap from `conv_analysis.tex:67,99` (`+ r_a` instead of `- r_a`). -/
noncomputable def printedDualityGap {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (P : S → JointAction A → S → ℝ) (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (μ : S × JointAction A → ℝ) : ℝ :=
  optAvgReward hU rStep + ∑ s : S, ∑ a : JointAction A,
    μ (s, a) * (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' +
      teamReward P rStep s a)

/-- **Erratum 7a (`conv_analysis.tex:67,99`, `appendix.tex:263`, ``)**:
with `+ r_a` instead of `- r_a`, `printedDualityGap` equals `2 * optAvgReward` at optimality
(never vanishing when `λ* > 0`). On `(witnessMDP, constOneRewards)` with `T = 10 ^ 9`,
`E[printedDualityGap μ̂] = 2` strictly exceeds Theorem 1's `O(T^{-1/2})` right-hand side.
Repaired in `dualityGapFn`, `duality_gap_rate`, and `duality_gap_rate_avgOccupancy`. -/
theorem errata_dualityGap_sign_mismatch :
    let hU := isErgodicMDP_witnessMDP.isUnichain
    let hτ := isErgodicMDP_witnessMDP.one_lt_tau
    let T : ℕ := 10 ^ 9
    let β := rmapdBeta (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let α := rmapdAlpha (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) 2 (1 / 2) 1 T
    let law := rmapdLaw witnessMDP hU.isMDPTransitionKernel constOneRewards
      isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β
    (8 * shiftParam 1 * Real.sqrt (Real.sqrt (Fintype.card (Fin 3) : ℝ) *
        rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) *
        (Fintype.card (Fin 2) : ℝ) *
        (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) *
        networkConst (Fin 3) 2 (1 / 2) / (T : ℝ))) <
      ∫ ω, printedDualityGap witnessMDP hU constOneRewards
        (rmapdTimeAvgOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β T ω) ∂law := by
  intro hU hτ T β α law
  have hP := hU.isMDPTransitionKernel
  have hteam (s : Fin 2) (a : JointAction (fun _ : Fin 3 ↦ Bool)) :
      teamReward witnessMDP constOneRewards s a = 1 := by
    simp only [teamReward_apply, localReward_apply, constOneRewards, mul_one]
    have hsum : ∑ s' : Fin 2, witnessMDP s a s' = 1 := hP.sum_eq_one s a
    rw [hsum]
    norm_num
  let dstar := optGreedyRule hU constOneRewards
  let hPd := hU.isUnichain_deterministic dstar
  have hcost (s : Fin 2) : mdpPolicyCost (-teamReward witnessMDP constOneRewards)
      (deterministicPolicyMatrix dstar) s = -1 := by
    rw [mdpPolicyCost_deterministicPolicyMatrix, Pi.neg_apply, Pi.neg_apply, hteam]
  have hPoiss0 : IsPolicyPoisson witnessMDP (-teamReward witnessMDP constOneRewards)
      (deterministicPolicyMatrix dstar) (-1) 0 := by
    rw [isPolicyPoisson_iff]
    intro s
    rw [hcost s]
    simp
  have hopt_eq : optAvgReward hU constOneRewards = 1 := by
    have hg := eq_policyAverageCost_of_isPolicyPoisson hPd hPoiss0
    rw [optAvgReward_def, ← policyAverageCost_optimalAvgGreedyRule hU
      (-teamReward witnessMDP constOneRewards)]
    have hd_eq : optimalAvgGreedyRule hU (-teamReward witnessMDP constOneRewards) = dstar := rfl
    change -policyAverageCost (-teamReward witnessMDP constOneRewards)
      (hU.isUnichain_deterministic
        (optimalAvgGreedyRule hU (-teamReward witnessMDP constOneRewards))) = 1
    simp_rw [hd_eq]
    linarith [hg]
  have hbias_eq : optBias hU constOneRewards = 0 := by
    have hpb := eq_policyBias_add_dotProduct_of_isPolicyPoisson hPd hPoiss0
    simp only [dotProduct_zero, zero_smul, add_zero] at hpb
    rw [optBias_def, ← hpb, neg_zero]
  have hpt (ω : ℕ → AgentStep (Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool)) :
      printedDualityGap witnessMDP hU constOneRewards
        (rmapdTimeAvgOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β T ω) = 2 := by
    rw [printedDualityGap, hopt_eq, hbias_eq]
    simp_rw [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self, zero_add, hteam, mul_one]
    have hsum_occ :
        ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
          rmapdTimeAvgOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β T ω (s, a) =
            1 := by
      simp_rw [rmapdTimeAvgOccupancy_def]
      rw [← Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _, ← Finset.mul_sum]
      have hstep (t : ℕ) :
          ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
              rmapdMeanOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β t ω (s, a) =
            1 := by
        rw [← Fintype.sum_prod_type]
        exact (rmapdMeanOccupancy_mem_occupancySet
          isPeriodicNetwork_lazyPeriodicFinThree hτ 1 α β t ω).2.1
      have hswap :
          (∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool), ∑ t ∈ Finset.range T,
              rmapdMeanOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β t ω (s, a)) =
            ∑ t ∈ Finset.range T, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
              rmapdMeanOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β t ω (s, a) :=
          by
        calc ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool), ∑ t ∈ Finset.range T,
              rmapdMeanOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β t ω (s, a)
            = ∑ s : Fin 2, ∑ t ∈ Finset.range T, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
                rmapdMeanOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β t ω (s, a) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ t ∈ Finset.range T, ∑ s : Fin 2, ∑ a : JointAction (fun _ : Fin 3 ↦ Bool),
                rmapdMeanOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β t ω (s, a) :=
              Finset.sum_comm
      rw [hswap]
      simp_rw [hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by norm_num [T])
    rw [hsum_occ]; norm_num
  have hint :
      ∫ ω, printedDualityGap witnessMDP hU constOneRewards
        (rmapdTimeAvgOccupancy constOneRewards Matrix.lazyPeriodicFinThree 4 1 α β T ω) ∂law =
          2 := by
    simp_rw [hpt]
    simp
  rw [hint]
  have hM : shiftParam 1 = 5 := by rw [shiftParam_def]; norm_num
  have hsqrt3 : Real.sqrt (Fintype.card (Fin 3) : ℝ) < 2 := by
    rw [show (Fintype.card (Fin 3) : ℝ) = 3 by norm_num, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hinit : rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) < 18 := by
    rw [rmapdInitBound_def]
    have hc : (Fintype.card (Fin 2) : ℝ) * (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) =
        16 := by norm_num
    rw [hc]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)]
  have hD : networkConst (Fin 3) 2 (1 / 2) < 500 := by
    rw [networkConst_def, gammaConst_def, rhoConst_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hbase : (1 : ℝ) - (1 / 2 : ℝ) / (4 * (3 : ℝ) ^ 2) = 71 / 72 := by norm_num
    rw [hbase]
    have hgam_le : (71 / 72 : ℝ)⁻¹ ^ 2 < 2 := by norm_num
    have hrho_sq : (71 / 72 : ℝ) ^ ((2 : ℝ)⁻¹) < 143 / 144 := by
      rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
      norm_num
    have hden_pos : (0 : ℝ) < 1 - (71 / 72 : ℝ) ^ ((2 : ℝ)⁻¹) := by linarith
    calc (1 + (71 / 72 : ℝ)⁻¹ ^ 2) / (1 - (71 / 72 : ℝ) ^ ((2 : ℝ)⁻¹))
        < 3 / (1 - (71 / 72 : ℝ) ^ ((2 : ℝ)⁻¹)) :=
          div_lt_div_of_pos_right (by linarith) hden_pos
      _ < 3 / (1 / 144) := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      _ = 432 := by norm_num
      _ < 500 := by norm_num
  have hS : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  have hA : (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) = 8 := by norm_num
  have hrad : Real.sqrt (Fintype.card (Fin 3) : ℝ) *
      rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) *
      (Fintype.card (Fin 2) : ℝ) *
      (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) *
      networkConst (Fin 3) 2 (1 / 2) / (T : ℝ) < 1 / 400 := by
    have h0 : 0 ≤ Real.sqrt (Fintype.card (Fin 3) : ℝ) := Real.sqrt_nonneg _
    have h1 : 0 < rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) :=
      lt_of_lt_of_le (by norm_num) (two_le_rmapdInitBound (ι := Fin 3))
    have h2 : 0 < networkConst (Fin 3) 2 (1 / 2) :=
      zero_lt_networkConst (ι := Fin 3) (B := 2) (by norm_num) (by norm_num) (by norm_num)
    have h01 : Real.sqrt (Fintype.card (Fin 3) : ℝ) *
        rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) < 2 * 18 :=
      mul_lt_mul hsqrt3 hinit.le h1 (by norm_num)
    have h012 : Real.sqrt (Fintype.card (Fin 3) : ℝ) *
        rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) *
        (Fintype.card (Fin 2) : ℝ) *
        (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) *
        networkConst (Fin 3) 2 (1 / 2) < (2 * 18 * 2 * 8) * 500 := by
      rw [hS, hA]
      exact mul_lt_mul (by linarith) hD.le h2 (by norm_num)
    have hT_eq : (T : ℝ) = 10 ^ 9 := by norm_num [T]
    rw [hT_eq]
    linarith
  have hroot : Real.sqrt (Real.sqrt (Fintype.card (Fin 3) : ℝ) *
      rmapdInitBound (ι := Fin 3) (Fin 2) (fun _ : Fin 3 ↦ Bool) *
      (Fintype.card (Fin 2) : ℝ) *
      (Fintype.card (JointAction (fun _ : Fin 3 ↦ Bool)) : ℝ) *
      networkConst (Fin 3) 2 (1 / 2) / (T : ℝ)) < 1 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  rw [hM]
  linarith

/-- **Erratum 7b (`appendix.tex:1025`, ``)**: Markov's inequality yields
`ℙ(X ≤ c * E[X]) ≥ 2 / 3` only for `c ≥ 3`, not `c = 3 / 2`. Under the fair coin distribution
on `Bool` with `X true = 2`, `X false = 0`, we have `E[X] = 1` and `ℙ(X ≤ 3 / 2) = 1 / 2 < 2 / 3`.
Repaired in `rmapd_convergence_in_probability` using `c = 3`. -/
theorem errata_markov_three_halves :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let hp : IsProbDist p := isProbDist_iff.mpr
      ⟨fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; dsimp only [p]; norm_num⟩
    let μ : Measure Bool := hp.toPMF.toMeasure
    let X : Bool → ℝ := fun b ↦ if b then 2 else 0
    (∀ b, 0 ≤ X b) ∧
      μ.real {b | X b ≤ (3 / 2 : ℝ) * ∫ y, X y ∂μ} < (2 / 3 : ℝ) := by
  intro p hp μ X
  refine ⟨fun b ↦ by dsimp only [X]; split_ifs <;> norm_num, ?_⟩
  have hint : ∫ y, X y ∂μ = 1 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [μ, smul_eq_mul, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), p, X]
    norm_num
  rw [hint, mul_one]
  have hset : {b : Bool | X b ≤ (3 / 2 : ℝ)} = {false} := by
    ext b; cases b <;> simp [X] <;> norm_num
  rw [hset, Measure.real_def]
  simp only [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), p]
  norm_num

/-- **Erratum 8 (`conv_analysis.tex:156`, `appendix.tex:1077`,
``)**: at `δ = 1 / 2`, the unrounded expression
`log_{1/3}(δ / 2) = log 4 / log 3` is strictly between `1` and `2` (not an integer trial count),
and truncating to `⌊log 4 / log 3⌋ = 1` violates `(1 / 3)^K ≤ δ / 2`. Repaired via ceiling rounding
`mrmapdTrials` in `SampleComplexity.lean`. -/
theorem errata_unrounded_trials :
    let δ : ℝ := 1 / 2
    δ ∈ Set.Ioc (0 : ℝ) 1 ∧
      1 < Real.log (2 / δ) / Real.log 3 ∧
      Real.log (2 / δ) / Real.log 3 < 2 ∧
      δ / 2 < (1 / 3 : ℝ) ^ Nat.floor (Real.log (2 / δ) / Real.log 3) ∧
      (1 / 3 : ℝ) ^ mrmapdTrials δ ≤ δ / 2 := by
  intro δ
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2δ : (2 / δ : ℝ) = 4 := by norm_num [δ]
  have hgt1 : 1 < Real.log 4 / Real.log 3 := by
    rw [one_lt_div hlog3]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hlt2 : Real.log 4 / Real.log 3 < 2 := by
    rw [div_lt_iff₀ hlog3, ← Real.log_rpow (by norm_num : (0 : ℝ) < 3) 2]
    norm_num
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hfl : Nat.floor (Real.log (2 / δ) / Real.log 3) = 1 := by
    rw [h2δ, Nat.floor_eq_iff (by positivity)]
    exact ⟨by exact_mod_cast hgt1.le, by norm_num; exact hlt2⟩
  have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num [δ], by norm_num [δ]⟩
  refine ⟨hδ_mem, h2δ ▸ hgt1, h2δ ▸ hlt2, ?_,
    pow_one_third_le_half_mul_of_mrmapdTrials_le hδ_mem le_rfl⟩
  rw [hfl, pow_one]
  norm_num [δ]

end Errata7And8

end Papers.arxiv_2110_12929
