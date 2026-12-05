module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Butler, Ciyuan Zhang, Ian Walter,
   Nishant Nair, Raphael Stern, Philip E. Paré, "The Effect of Population Flow on Epidemic
   Spread: Analysis and Control", arXiv:2104.07600 (v1), https://arxiv.org/abs/2104.07600.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07600.SubthresholdStability

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section III (continued): Counterexamples to Literal Theorem 1 Hypotheses

Explicit counterexamples on well-posed balanced SEIR trajectories showing the sharpness of each
repaired hypothesis in `Papers/arxiv_2104_07600/ConsensusAnalysis.lean` and
`Papers/arxiv_2104_07600/SubthresholdStability.lean` for Section III (``) of
Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, and Philip E. Paré,
*"The Effect of Population Flow on Epidemic Spread: Analysis and Control"* (`arXiv:2104.07600v1`),
under standard Lean axioms.

## Main declarations

1. `counterexample_theorem1_superthreshold_instability`: super-threshold `β > δ` violates Lyapunov
   stability of the healthy equilibrium manifold.
2. `counterexample_theorem1_vanishing_rates`: summable `β, σ, δ ∼ 1 / (k + 2)^2` prevents
   `e_i^k → 0` despite `σ, δ > 0` for all `k`.
3. `counterexample_theorem1_vanishing_coupling`: summable `F_{ij}^k ∼ 1 / (8 (k + 2)^2)` prevents
   susceptible consensus despite `1`-strong connectivity at every step.
4. `counterexample_unweighted_susceptible_sum_step`: unweighted network summation in
   `\eqref{eq:flows_ind_node_disc_sum_simplified}` fails for heterogeneous sub-population sizes
   `N = ![100, 200]`, whereas `weightedSusceptible_seirFlowStep` conserves `weightedSusceptible`.

## Source correspondence (`arXiv2021.tex`, `arXiv:2104.07600v1`)

- `` (lines 692–860), `\eqref{eq:flows_ind_node_disc_sum_simplified}`
  (lines 720–726): `counterexample_theorem1_superthreshold_instability`,
  `counterexample_theorem1_vanishing_rates`, `counterexample_theorem1_vanishing_coupling`,
  `counterexample_unweighted_susceptible_sum_step`

## Formalization Notes

Documents and formalizes the failure modes of literal `` and
`\eqref{eq:flows_ind_node_disc_sum_simplified}` when the sub-threshold condition, uniform positive
rate/coupling lower bounds, or population weights $N_i$ are omitted.
-/

@[expose] public section

namespace Papers.arxiv_2104_07600

section TheoremOneCounterexamples

private lemma two_node_outflow_and_routing {N : Fin 2 → ℝ} (hN : ∀ i, N i = 1)
    {c : ℝ} (hc : 0 < c) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : F = Matrix.of fun i j ↦ if i = j then 0 else c) :
    (∀ i, outflowRate N F i = c) ∧
      routingWeight F 0 1 = 1 ∧ routingWeight F 1 0 = 1 := by
  subst hF
  exact ⟨fun i ↦ by fin_cases i <;> simp [outflowRate_apply, hN],
    by rw [routingWeight_of_ne _ (by decide)]; simp [hc.ne'],
    by rw [routingWeight_of_ne _ (by decide)]; simp [hc.ne']⟩

private lemma two_node_inflow_zero {N : Fin 2 → ℝ} (hN : ∀ i, N i = 1)
    {F : Matrix (Fin 2) (Fin 2) ℝ} (hw : routingWeight F 0 1 = 1) (p q : Fin 2 → ℝ) :
    ∑ j ∈ Finset.univ.erase (0 : Fin 2), (N j / N 0) * routingWeight F 0 j * p j * q j =
      p 1 * q 1 := by
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton, hN 1, hN 0, hw]
  ring

private lemma two_node_inflow_one {N : Fin 2 → ℝ} (hN : ∀ i, N i = 1)
    {F : Matrix (Fin 2) (Fin 2) ℝ} (hw : routingWeight F 1 0 = 1) (p q : Fin 2 → ℝ) :
    ∑ j ∈ Finset.univ.erase (1 : Fin 2), (N j / N 1) * routingWeight F 1 j * p j * q j =
      p 0 * q 0 := by
  rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton, hN 0, hN 1, hw]
  ring

private lemma two_node_sym_step (h : ℝ) {N β σ δ px : Fin 2 → ℝ}
    {F : Matrix (Fin 2) (Fin 2) ℝ} {z : PopulationProportions 2}
    (hN : ∀ i, N i = 1) (hβ : β 0 = β 1) (hσ : σ 0 = σ 1) (hδ : δ 0 = δ 1)
    (hpx : px 0 = px 1) (hγ : outflowRate N F 0 = outflowRate N F 1)
    (hw01 : routingWeight F 0 1 = 1) (hw10 : routingWeight F 1 0 = 1)
    (hs : z.s 0 = z.s 1) (he : z.e 0 = z.e 1) (hx : z.x 0 = z.x 1) (hr : z.r 0 = z.r 1) :
    let w := seirFlowStep h N β σ δ F px z
    w.s 0 = w.s 1 ∧ w.e 0 = w.e 1 ∧ w.x 0 = w.x 1 ∧ w.r 0 = w.r 1 := by
  have hp : nonInfectedTravelProb N F px z 0 = nonInfectedTravelProb N F px z 1 := by
    rw [nonInfectedTravelProb_apply, nonInfectedTravelProb_apply, hγ, hpx,
      nonInfectedMass_apply, nonInfectedMass_apply, hs, he, hr, hx]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [seirFlowStep_s, seirFlowStep_e, seirFlowStep_x,
    seirFlowStep_r, two_node_inflow_zero hN hw01, two_node_inflow_one hN hw10,
    hβ, hσ, hδ, hpx, hp, hs, he, hx, hr]

private lemma two_node_1stronglyConnected {N : Fin 2 → ℝ} (hN : ∀ i, 0 < N i)
    {F : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (hF_nn : ∀ k i j, 0 ≤ F k i j)
    (hpos01 : ∀ k, 0 < F k 0 1) (hpos10 : ∀ k, 0 < F k 1 0) :
    IsKStronglyConnectedNetwork N F 1 := by
  rw [isKStronglyConnectedNetwork_iff_pos_flow hN hF_nn]
  refine ⟨le_rfl, fun k ↦ Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun u v ↦ ?_⟩
  have hadj : ∀ a b : Fin 2, a ≠ b →
      (Digraph.ofArcSet {p : Fin 2 × Fin 2 |
        p.2 ≠ p.1 ∧ ∃ t ∈ Finset.Ico k (k + 1), 0 < F t p.2 p.1}).Adj a b := fun a b hab ↦ by
    rw [Digraph.ofArcSet_adj, Set.mem_ofPred_eq]
    refine ⟨hab.symm, k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self k⟩, ?_⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | exact hpos10 k | exact hpos01 k
  fin_cases u <;> fin_cases v <;> first
    | exact Relation.ReflTransGen.refl
    | exact Relation.ReflTransGen.single (hadj _ _ (by decide))

private lemma two_node_sym_setup {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (N : Fin 2 → ℝ) (hN : ∀ i, N i = 1) (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (hF : ∀ k, F k = Matrix.of fun i j ↦ if i = j then 0 else c k) :
    (∀ k i j, 0 ≤ F k i j) ∧ (∀ k i, F k i i = 0) ∧ IsFlowBalanced F ∧
      IsKStronglyConnectedNetwork N F 1 ∧
      ∀ k, (∀ i, outflowRate N (F k) i = c k) ∧
        routingWeight (F k) 0 1 = 1 ∧ routingWeight (F k) 1 0 = 1 := by
  have hF_nn : ∀ k i j, 0 ≤ F k i j := fun k i j ↦ by
    rw [hF k]; fin_cases i <;> fin_cases j <;> simp [(hc k).le]
  refine ⟨hF_nn, fun k i ↦ by rw [hF k]; fin_cases i <;> simp,
    (isFlowBalanced_iff F).mpr fun k i ↦ by rw [hF k]; fin_cases i <;> simp,
    two_node_1stronglyConnected (fun i ↦ by rw [hN i]; exact zero_lt_one) hF_nn
      (fun k ↦ by rw [hF k]; simp [hc k]) (fun k ↦ by rw [hF k]; simp [hc k]),
    fun k ↦ two_node_outflow_and_routing hN (hc k) (F k) (hF k)⟩

private lemma geom_eight_ninths_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (8 / 9 : ℝ) ^ j ≤ 9 := by
  have hmul : (1 - (8 / 9 : ℝ)) * ∑ j ∈ Finset.range k, (8 / 9 : ℝ) ^ j = 1 - (8 / 9 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  have hpow_nn : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ k := pow_nonneg (by norm_num) k
  linarith

private lemma telescoping_inv_sq_sum_le (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 : ℝ) / (4 * ((m : ℝ) + 2) ^ 2) ≤ 1 / 4 := by
  have htel : ∑ m ∈ Finset.range k, ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
      1 - 1 / ((k : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have hterm : ∀ m ∈ Finset.range k,
      (1 : ℝ) / (4 * ((m : ℝ) + 2) ^ 2) ≤ (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) :=
    fun m _ ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [div_sub_div _ _ hm1.ne' hm2.ne', mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have h1 := (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, htel])
  have hinv_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- **Super-threshold instability counterexample**: With `n = 2`, `h = 1`, `N = ![1, 1]`, symmetric
coupling `F_{ij} = 1 / 4`, and super-threshold infection rate `β = 3 / 4 > δ = 1 / 8 = σ`, flows
are balanced and `1`-strongly connected, and `IsWellPosedParams` holds for every
`η ∈ (0, 1 / 2)` with initial state `z₀ = (1 - η, 1; 0, 0; η, 0; 0, 0)` arbitrarily close to
`(1, 1; 0, 0; 0, 0; 0, 0)`, yet some future step `k₁ ≥ 1` satisfies
`max (max e₀ e₁) (max x₀ x₁) > 1 / 36`. -/
theorem counterexample_theorem1_superthreshold_instability :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ),
      IsFlowBalanced F ∧ IsKStronglyConnectedNetwork N F 1 ∧
      ∀ η : ℝ, η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        let z₀ : PopulationProportions 2 :=
          { s := ![1 - η, 1], e := ![0, 0], x := ![η, 0], r := ![0, 0] }
        IsSimplexState z₀ ∧ (z₀.x 0 ∈ Set.Ioc 0 1) ∧
          IsWellPosedParams h N β σ δ F px z₀ ∧
          ∃ k₁ : ℕ, 1 ≤ k₁ ∧ (1 / 36 : ℝ) <
            max (max ((seirFlowTraj h N β σ δ F px z₀ k₁).e 0)
                     ((seirFlowTraj h N β σ δ F px z₀ k₁).e 1))
                (max ((seirFlowTraj h N β σ δ F px z₀ k₁).x 0)
                     ((seirFlowTraj h N β σ δ F px z₀ k₁).x 1)) := by
  let h : ℝ := 1; let N : Fin 2 → ℝ := fun _ ↦ 1
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1 / 4
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 3 / 4; let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 8
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 8; let px : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  obtain ⟨hF_nn, hdiag, hbal, hconn, hprop⟩ :=
    two_node_sym_setup (c := fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num) N (fun _ ↦ rfl) F
      (fun _ ↦ rfl)
  refine ⟨h, N, β, σ, δ, F, px, hbal, hconn, fun η ⟨hη0, hη1⟩ ↦ ?_⟩
  let z₀ : PopulationProportions 2 := { s := ![1 - η, 1], e := ![0, 0], x := ![η, 0], r := ![0, 0] }
  have hz₀ : IsSimplexState z₀ := by
    rw [isSimplexState_iff]; intro i; fin_cases i
    · dsimp [nodeMass_apply, z₀]
      exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ⟨hη0.le, by linarith⟩,
        ⟨le_rfl, zero_le_one⟩, by ring⟩
    · simp [nodeMass_apply, z₀]
  have hwp : IsWellPosedParams h N β σ δ F px z₀ :=
    (isWellPosedParams_of_eq_outflowRate zero_lt_one (fun _ ↦ zero_lt_one) hF_nn hdiag
      hbal (fun k i ↦ by rw [(hprop k).1 i]) (fun k i ↦ by rw [(hprop k).1 i]; norm_num)
      (fun _ _ ↦ ⟨by norm_num [β], by norm_num [δ], by norm_num [σ]⟩)
      (fun k i ↦ by rw [(hprop k).1 i]; norm_num [h, β, σ, δ]) hz₀).2
  refine ⟨hz₀, ⟨hη0, by dsimp [z₀]; linarith⟩, hwp, ?_⟩
  let z := seirFlowTraj h N β σ δ F px z₀
  have hzk := fun k ↦ (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k)
  by_cases hη_big : (1 / 12 : ℝ) < η
  · refine ⟨1, le_rfl, ?_⟩
    have hx10 : (seirFlowTraj h N β σ δ F px z₀ 1).x 0 = (5 / 8) * η := by
      rw [seirFlowTraj_succ, seirFlowTraj_zero, seirFlowStep_x,
        two_node_inflow_zero (fun _ ↦ rfl) (hprop 0).2.1]
      simp [h, σ, δ, px, z₀]; ring
    exact lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
  · push Not at hη_big
    let S : ℕ → ℝ := fun k ↦ (z k).s 0 + (z k).s 1
    let E : ℕ → ℝ := fun k ↦ (z k).e 0 + (z k).e 1
    let X : ℕ → ℝ := fun k ↦ (z k).x 0 + (z k).x 1
    let L : ℕ → ℝ := fun k ↦ E k + 2 * X k
    have hEX_step : ∀ m, E (m + 1) = (7 / 8) * E m +
          (3 / 4) * ((z m).x 0 * (z m).s 0 + (z m).x 1 * (z m).s 1) ∧
        X (m + 1) = (1 / 8) * E m + (7 / 8) * X m ∧
        S (m + 1) + E (m + 1) + X (m + 1) = S m + E m + X m - (1 / 8) * X m := fun m ↦ by
      have hpxm : ∀ i, 0 ≤ px m i := fun _ ↦ by norm_num [px]
      have hlem : ∀ i, px m i * (z m).x i ≤ outflowRate N (F m) i := fun i ↦ by
        rw [(hprop m).1 i]; simp only [px]; linarith [(hzk m i).2.2.1.2]
      have hE := weightedExposed_seirFlowStep (h := h) (β := β m) (σ := σ m) (δ := δ m)
        (fun _ ↦ one_ne_zero) (hF_nn m) hpxm (fun i ↦ (hzk m i).2.2.1.1) hlem
      have hX := weightedInfected_seirFlowStep (h := h) (β := β m) (σ := σ m) (δ := δ m)
        (fun _ ↦ one_ne_zero) (hF_nn m) hpxm (fun i ↦ (hzk m i).2.2.1.1) hlem
      have hA := weightedActive_seirFlowStep (h := h) (β := β m) (σ := σ m) (δ := δ m)
        (fun _ ↦ one_ne_zero) (hF_nn m) hpxm (fun i ↦ (hzk m i).2.2.1.1) hlem
      rw [← seirFlowTraj_succ] at hE hX hA
      simp only [weightedSusceptible_apply, weightedExposed_apply, weightedInfected_apply,
        Fin.sum_univ_two, h, N, β, σ, δ, one_mul] at hE hX hA
      exact ⟨by linarith, by linarith, by linarith⟩
    have hS_tel : ∀ k, S 0 - S k = (E k - E 0) + (X k - X 0) +
        (1 / 8) * ∑ m ∈ Finset.range k, X m := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ]; linarith [(hEX_step k).2.2]
    have hpT_lt : ∀ m i, (z m).x i < 1 → nonInfectedTravelProb N (F m) (px m) (z m) i = 1 / 4 :=
      fun m i hxi ↦ by
        have hm := (hzk m i).2.2.2.2; rw [nodeMass_apply] at hm
        have hmi : nonInfectedMass (z m) i = 1 - (z m).x i := by
          rw [nonInfectedMass_apply]; linarith
        have hne : nonInfectedMass (z m) i ≠ 0 := by linarith
        have hpxm : px m i = 1 / 4 := rfl
        rw [nonInfectedTravelProb_apply, (hprop m).1 i, hmi, hpxm]; field_simp
    have hs_diff_step : ∀ m, (z m).x 0 < 1 → (z m).x 1 < 1 →
        |(z (m + 1)).s 0 - (z (m + 1)).s 1| ≤
          (1 / 2) * |(z m).s 0 - (z m).s 1| + (3 / 4) * X m := fun m hx0 hx1 ↦ by
      have hp0 := hpT_lt m 0 hx0; have hp1 := hpT_lt m 1 hx1
      have hs0 : (z (m + 1)).s 0 = (3 / 4 - (3 / 4) * (z m).x 0) * (z m).s 0 +
          (1 / 4) * (z m).s 1 := by
        change (seirFlowTraj h N β σ δ F px z₀ (m + 1)).s 0 = _
        rw [seirFlowTraj_succ, seirFlowStep_s, two_node_inflow_zero (fun _ ↦ rfl) (hprop m).2.1]
        change (z m).s 0 + h * (-(β m 0 * (z m).x 0 +
          nonInfectedTravelProb N (F m) (px m) (z m) 0) * (z m).s 0 +
          nonInfectedTravelProb N (F m) (px m) (z m) 1 * (z m).s 1) = _
        rw [hp0, hp1]; simp [h, β]; ring
      have hs1 : (z (m + 1)).s 1 = (1 / 4) * (z m).s 0 +
          (3 / 4 - (3 / 4) * (z m).x 1) * (z m).s 1 := by
        change (seirFlowTraj h N β σ δ F px z₀ (m + 1)).s 1 = _
        rw [seirFlowTraj_succ, seirFlowStep_s, two_node_inflow_one (fun _ ↦ rfl) (hprop m).2.2]
        change (z m).s 1 + h * (-(β m 1 * (z m).x 1 +
          nonInfectedTravelProb N (F m) (px m) (z m) 1) * (z m).s 1 +
          nonInfectedTravelProb N (F m) (px m) (z m) 0 * (z m).s 0) = _
        rw [hp0, hp1]; simp [h, β]; ring
      have habs_prod : |(z m).x 0 * (z m).s 0 - (z m).x 1 * (z m).s 1| ≤ X m := by
        have h0 := mul_nonneg (hzk m 0).2.2.1.1 (hzk m 0).1.1
        have h1 := mul_nonneg (hzk m 1).2.2.1.1 (hzk m 1).1.1
        have h0_le := mul_le_of_le_one_right (hzk m 0).2.2.1.1 (hzk m 0).1.2
        have h1_le := mul_le_of_le_one_right (hzk m 1).2.2.1.1 (hzk m 1).1.2
        rw [abs_le]; constructor <;> linarith
      rw [show (z (m + 1)).s 0 - (z (m + 1)).s 1 = (1 / 2) * ((z m).s 0 - (z m).s 1) -
        (3 / 4) * ((z m).x 0 * (z m).s 0 - (z m).x 1 * (z m).s 1) by linarith]
      have hsub_abs := abs_sub ((1 / 2 : ℝ) * ((z m).s 0 - (z m).s 1))
        ((3 / 4 : ℝ) * ((z m).x 0 * (z m).s 0 - (z m).x 1 * (z m).s 1))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at hsub_abs
      have hmul_abs := mul_le_mul_of_nonneg_left habs_prod (by norm_num : (0 : ℝ) ≤ 3 / 4)
      linarith
    have hL_step : ∀ m, (7 / 10 : ℝ) ≤ (z m).s 0 → (7 / 10 : ℝ) ≤ (z m).s 1 →
        (9 / 8 : ℝ) * L m ≤ L (m + 1) := fun m hs0 hs1 ↦ by
      have hinc : (7 / 10 : ℝ) * X m ≤ (z m).x 0 * (z m).s 0 + (z m).x 1 * (z m).s 1 := by
        linarith [mul_le_mul_of_nonneg_left hs0 (hzk m 0).2.2.1.1,
          mul_le_mul_of_nonneg_left hs1 (hzk m 1).2.2.1.1]
      linarith [(hEX_step m).1, (hEX_step m).2.1,
        add_nonneg (hzk m 0).2.2.1.1 (hzk m 1).2.2.1.1]
    have hL0_eq : L 0 = 2 * η := by simp [L, E, X, z, z₀]
    have hL0_pos : 0 < L 0 := by linarith
    have h_exit : ∃ k₁ : ℕ, 1 ≤ k₁ ∧ (1 / 6 : ℝ) < L k₁ := by
      by_contra hno; push Not at hno
      have hL_le : ∀ k, L k ≤ 1 / 6 := fun k ↦ by
        rcases k with _ | k
        · linarith
        · exact hno (k + 1) (Nat.succ_pos k)
      have hind : ∀ k : ℕ, (∀ m ≤ k, (9 / 8 : ℝ) ^ m * L 0 ≤ L m) ∧
          (∀ m < k, (9 / 8 : ℝ) * L m ≤ L (m + 1)) ∧
          |(z k).s 0 - (z k).s 1| ≤ 1 / 6 := fun k ↦ by
        induction k with
        | zero =>
          refine ⟨fun m hm ↦ ?_, fun m hm ↦ absurd hm (Nat.not_lt_zero m), ?_⟩
          · obtain rfl : m = 0 := Nat.le_zero.mp hm; simp
          · have h0 : (z 0).s 0 - (z 0).s 1 = -η := by simp [z, z₀]
            rw [h0, abs_neg, abs_of_pos hη0]; linarith
        | @succ k ih =>
          obtain ⟨ih_pow, ih_step, ih_diff⟩ := ih
          have hL_rev : ∀ j < k, L (k - 1 - j) ≤ (8 / 9 : ℝ) ^ j * L (k - 1) := fun j hj ↦ by
            induction j with
            | zero => simp
            | succ j ihj =>
              have hstep_j := ih_step (k - 1 - (j + 1)) (by omega)
              rw [show k - 1 - (j + 1) + 1 = k - 1 - j by omega] at hstep_j
              rw [pow_succ']; linarith [ihj (by omega)]
          have hsum_X : ∑ m ∈ Finset.range k, X m ≤ 3 / 4 := by
            rcases k with _ | k'
            · norm_num
            · have hsum_re : ∑ m ∈ Finset.range (k' + 1), X m ≤
                  (1 / 2) * ∑ j ∈ Finset.range (k' + 1), L ((k' + 1) - 1 - j) := by
                rw [Finset.sum_range_reflect (fun m ↦ L m) (k' + 1), Finset.mul_sum]
                refine Finset.sum_le_sum fun m _ ↦ ?_
                have hEm := add_nonneg (hzk m 0).2.1.1 (hzk m 1).2.1.1
                simp only [L]; linarith
              have hsum_bd : ∑ j ∈ Finset.range (k' + 1), L ((k' + 1) - 1 - j) ≤
                  (∑ j ∈ Finset.range (k' + 1), (8 / 9 : ℝ) ^ j) * L k' := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun j hj ↦ hL_rev j (Finset.mem_range.mp hj)
              have hLk'_nn : 0 ≤ L k' := add_nonneg
                (add_nonneg (hzk k' 0).2.1.1 (hzk k' 1).2.1.1)
                (mul_nonneg two_pos.le (add_nonneg (hzk k' 0).2.2.1.1 (hzk k' 1).2.2.1.1))
              have h1 := mul_le_mul (geom_eight_ninths_sum_le (k' + 1)) (hL_le k')
                hLk'_nn (by norm_num); linarith
          have hS0 : S 0 = 2 - η := by simp [S, z, z₀]; ring
          have hE0 : E 0 = 0 := by simp [E, z, z₀]
          have hX0 : X 0 = η := by simp [X, z, z₀]
          have hXk_nn : 0 ≤ X k := add_nonneg (hzk k 0).2.2.1.1 (hzk k 1).2.2.1.1
          have hSk_gt : (19 / 12 : ℝ) < S k := by linarith [hS_tel k, hL_le k]
          have hdiff := abs_le.mp ih_diff
          have hstep_k := hL_step k (by linarith) (by linarith)
          refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, ?_⟩
          · rcases Nat.eq_or_lt_of_le hm with rfl | hm'
            · rw [pow_succ']; linarith [ih_pow k le_rfl]
            · exact ih_pow m (Nat.lt_succ_iff.mp hm')
          · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hm'
            · exact hstep_k
            · exact ih_step m hm'
          · have hEk_nn := add_nonneg (hzk k 0).2.1.1 (hzk k 1).2.1.1
            have hXk_le : X k ≤ 1 / 12 := by linarith [hL_le k]
            linarith [hs_diff_step k (by linarith [(hzk k 1).2.2.1.1])
              (by linarith [(hzk k 0).2.2.1.1])]
      obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (1 / (6 * L 0)) (by norm_num : (1 : ℝ) < 9 / 8)
      have h2 := mul_lt_mul_of_pos_right hN₁ hL0_pos
      have h3 : 1 / (6 * L 0) * L 0 = 1 / 6 := by field_simp
      linarith [(hind N₁).1 N₁ le_rfl, hL_le N₁]
    obtain ⟨k₁, hk₁, hLk₁⟩ := h_exit
    refine ⟨k₁, hk₁, ?_⟩
    simp only [L, E, X] at hLk₁
    linarith [le_trans (le_max_left ((z k₁).e 0) ((z k₁).e 1))
        (le_max_left _ (max ((z k₁).x 0) ((z k₁).x 1))),
      le_trans (le_max_right ((z k₁).e 0) ((z k₁).e 1))
        (le_max_left _ (max ((z k₁).x 0) ((z k₁).x 1))),
      le_trans (le_max_left ((z k₁).x 0) ((z k₁).x 1))
        (le_max_right (max ((z k₁).e 0) ((z k₁).e 1)) _),
      le_trans (le_max_right ((z k₁).x 0) ((z k₁).x 1))
        (le_max_right (max ((z k₁).e 0) ((z k₁).e 1)) _)]

/-- **Vanishing progression/recovery rates counterexample**: With `n = 2`, `h = 1`, `N = ![1, 1]`,
symmetric coupling `F_{ij} = 1 / 4`, and summable time-varying rates
`β k i = σ k i = δ k i = 1 / (k + 2) ^ 2`, all standing assumptions, simplex invariants, balanced
flows, `1`-strong connectivity, and `IsWellPosedParams` hold on
`z₀ = (0, 0; 1, 1; 0, 0; 0, 0)`, yet `1 < (z k).e 0 + (z k).e 1` for all `k : ℕ`, so
`(z k).e 0` does not converge to `0`. -/
theorem counterexample_theorem1_vanishing_rates :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      IsSimplexState z₀ ∧ (z₀.e 0 ∈ Set.Ioc 0 1) ∧ IsFlowBalanced F ∧
      IsKStronglyConnectedNetwork N F 1 ∧ IsWellPosedParams h N β σ δ F px z₀ ∧
      (∀ k : ℕ, (1 : ℝ) < (seirFlowTraj h N β σ δ F px z₀ k).e 0 +
        (seirFlowTraj h N β σ δ F px z₀ k).e 1) ∧
      ¬ Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).e 0) Filter.atTop (nhds 0) := by
  let h : ℝ := 1; let N : Fin 2 → ℝ := fun _ ↦ 1
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i = j then 0 else 1 / 4
  let β : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 2) ^ 2
  let σ : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 2) ^ 2
  let δ : ℕ → Fin 2 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 2) ^ 2
  let px : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let z₀ : PopulationProportions 2 := { s := ![0, 0], e := ![1, 1], x := ![0, 0], r := ![0, 0] }
  obtain ⟨hF_nn, hdiag, hbal, hconn, hprop⟩ :=
    two_node_sym_setup (c := fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num) N (fun _ ↦ rfl) F
      (fun _ ↦ rfl)
  have hz₀ : IsSimplexState z₀ := by
    rw [isSimplexState_iff]; intro i; fin_cases i <;> simp [nodeMass_apply, z₀]
  have hrate_le : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 2 ≤ 1 / 4 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hwp : IsWellPosedParams h N β σ δ F px z₀ :=
    (isWellPosedParams_of_eq_outflowRate zero_lt_one (fun _ ↦ zero_lt_one) hF_nn hdiag
      hbal (fun k i ↦ by rw [(hprop k).1 i]) (fun k i ↦ by rw [(hprop k).1 i]; norm_num)
      (fun k _ ↦ ⟨by positivity, by positivity, by positivity⟩)
      (fun k i ↦ by rw [(hprop k).1 i]; have hr := hrate_le k; simp only [β, σ, δ]
                    exact ⟨by linarith, by linarith, by linarith⟩) hz₀).2
  set z := seirFlowTraj h N β σ δ F px z₀
  have hzk := fun k ↦ (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k)
  have hE_ge : ∀ k : ℕ, ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ (z k).e 0 + (z k).e 1 := fun k ↦ by
    induction k with
    | zero => simp [z, z₀]; norm_num
    | succ k ih =>
      have hE := weightedExposed_seirFlowStep (N := N) (F := F k) (px := px k) (z := z k)
        (h := h) (β := β k) (σ := σ k) (δ := δ k) (fun _ ↦ one_ne_zero) (hF_nn k)
        (fun _ ↦ by norm_num [px]) (fun i ↦ (hzk k i).2.2.1.1)
        (fun i ↦ by rw [(hprop k).1 i]; simp only [px]; linarith [(hzk k i).2.2.1.2])
      rw [← seirFlowTraj_succ h N β σ δ F px z₀ k] at hE
      simp only [weightedExposed_apply, Fin.sum_univ_two, h, N, β, σ, one_mul] at hE
      have hinc_nn : 0 ≤ (1 / ((k : ℝ) + 2) ^ 2) * (z k).x 0 * (z k).s 0 +
          (1 / ((k : ℝ) + 2) ^ 2) * (z k).x 1 * (z k).s 1 := add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (hzk k 0).2.2.1.1) (hzk k 0).1.1)
        (mul_nonneg (mul_nonneg (by positivity) (hzk k 1).2.2.1.1) (hzk k 1).1.1)
      have hstep_ge : (1 - 1 / ((k : ℝ) + 2) ^ 2) * ((z k).e 0 + (z k).e 1) ≤
          (z (k + 1)).e 0 + (z (k + 1)).e 1 := by linarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have htel : (1 - 1 / ((k : ℝ) + 2) ^ 2) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
          (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_succ]; field_simp; ring
      exact htel ▸ (mul_le_mul_of_nonneg_left ih (by linarith [hrate_le k])).trans hstep_ge
  have hE_gt1 : ∀ k : ℕ, (1 : ℝ) < (z k).e 0 + (z k).e 1 := fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    linarith [hE_ge k, (one_lt_div hk1).mpr (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)]
  have hsym : ∀ k : ℕ, (z k).s 0 = (z k).s 1 ∧ (z k).e 0 = (z k).e 1 ∧
      (z k).x 0 = (z k).x 1 ∧ (z k).r 0 = (z k).r 1 := fun k ↦ by
    induction k with
    | zero => simp [z, z₀]
    | succ k ih =>
      simp only [z, seirFlowTraj_succ]
      exact two_node_sym_step h (fun _ ↦ rfl) rfl rfl rfl rfl
        (by rw [(hprop k).1 0, (hprop k).1 1]) (hprop k).2.1 (hprop k).2.2
        ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  refine ⟨h, N, β, σ, δ, F, px, z₀, hz₀, by simp [z₀], hbal, hconn, hwp, hE_gt1, fun hlim ↦ ?_⟩
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) ≤ (z k).e 0 := fun k ↦ by linarith [hE_gt1 k, (hsym k).2.1]
  linarith [ge_of_tendsto hlim (Filter.Eventually.of_forall hge)]

/-- **Vanishing network coupling counterexample**: With `n = 2`, `h = 1`, `N = ![1, 1]`,
`β = 1 / 8`, `σ = δ = 1 / 4`, and summable coupling `F k i j = 1 / (8 * (k + 2) ^ 2)` (`i ≠ j`),
all standing assumptions, simplex invariants, balanced flows, `1`-strong connectivity, and
`IsWellPosedParams` hold on `z₀ = (63 / 64, 0; 0, 0; 1 / 64, 0; 0, 1)`, yet
`23 / 32 ≤ (z k).s 0 - (z k).s 1` for all `k : ℕ`, so the susceptible proportions never reach
consensus. -/
theorem counterexample_theorem1_vanishing_coupling :
    ∃ (h : ℝ) (N : Fin 2 → ℝ) (β σ δ : ℕ → Fin 2 → ℝ)
      (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (px : ℕ → Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      IsSimplexState z₀ ∧ (z₀.x 0 ∈ Set.Ioc 0 1) ∧ IsFlowBalanced F ∧
      IsKStronglyConnectedNetwork N F 1 ∧ IsWellPosedParams h N β σ δ F px z₀ ∧
      (∀ k : ℕ, (23 / 32 : ℝ) ≤ (seirFlowTraj h N β σ δ F px z₀ k).s 0 -
        (seirFlowTraj h N β σ δ F px z₀ k).s 1) ∧
      ¬ ∃ α : ℝ,
        Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).s 0) Filter.atTop (nhds α) ∧
        Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).s 1) Filter.atTop
          (nhds α) := by
  let h : ℝ := 1; let N : Fin 2 → ℝ := fun _ ↦ 1
  let c : ℕ → ℝ := fun k ↦ 1 / (8 * ((k : ℝ) + 2) ^ 2)
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ Matrix.of fun i j ↦ if i = j then 0 else c k
  let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 8; let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let δ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4; let px : ℕ → Fin 2 → ℝ := fun k _ ↦ c k
  let z₀ : PopulationProportions 2 :=
    { s := ![63 / 64, 0], e := ![0, 0], x := ![1 / 64, 0], r := ![0, 1] }
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by positivity
  have hc_le : ∀ k, c k ≤ 1 / 32 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  obtain ⟨hF_nn, hdiag, hbal, hconn, hprop⟩ :=
    two_node_sym_setup hc_pos N (fun _ ↦ rfl) F (fun _ ↦ rfl)
  have hz₀ : IsSimplexState z₀ :=
    (isSimplexState_iff _).mpr fun i ↦ by fin_cases i <;> simp [nodeMass_apply, z₀]; norm_num
  have hwp : IsWellPosedParams h N β σ δ F px z₀ :=
    (isWellPosedParams_of_eq_outflowRate zero_lt_one (fun _ ↦ zero_lt_one) hF_nn hdiag
      hbal (fun k i ↦ by rw [(hprop k).1 i]) (fun k i ↦ by rw [(hprop k).1 i]; linarith [hc_le k])
      (fun _ _ ↦ ⟨by norm_num [β], by norm_num [δ], by norm_num [σ]⟩)
      (fun k i ↦ by rw [(hprop k).1 i]; have hc := hc_le k; simp only [β, σ, δ]
                    exact ⟨by linarith, by linarith, by linarith⟩) hz₀).2
  set z := seirFlowTraj h N β σ δ F px z₀
  have hzk := fun k ↦ (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k)
  have hV_step : ∀ m, (z (m + 1)).e 0 + (z (m + 1)).e 1 + (z (m + 1)).x 0 + (z (m + 1)).x 1 ≤
      (z m).e 0 + (z m).e 1 + (z m).x 0 + (z m).x 1 - (1 / 8) * (z m).x 0 := fun m ↦ by
    have hV := weightedActiveInfection_step_le (h := h) (β := β m) (σ := σ m) (δ := δ m)
      zero_le_one (fun _ ↦ zero_lt_one) (hF_nn m) (fun _ ↦ (hc_pos m).le)
      (fun i ↦ (hzk m i).2.2.1.1) (fun i ↦ (hzk m i).1.2)
      (fun i ↦ by rw [(hprop m).1 i]; exact mul_le_of_le_one_right (hc_pos m).le (hzk m i).2.2.1.2)
      (fun _ ↦ by norm_num [β]) (η := 1 / 2) (fun _ ↦ by norm_num [β, δ])
    rw [← seirFlowTraj_succ h N β σ δ F px z₀ m] at hV
    simp only [weightedExposed_apply, weightedInfected_apply, Fin.sum_univ_two, h, N, δ,
      one_mul] at hV
    linarith [(hzk m 1).2.2.1.1]
  have hsum_x0 : ∀ k : ℕ, (1 / 8 : ℝ) * ∑ m ∈ Finset.range k, (z m).x 0 ≤ 1 / 64 := fun k ↦ by
    have htel : (1 / 8 : ℝ) * ∑ m ∈ Finset.range k, (z m).x 0 ≤
        ((z 0).e 0 + (z 0).e 1 + (z 0).x 0 + (z 0).x 1) -
        ((z k).e 0 + (z k).e 1 + (z k).x 0 + (z k).x 1) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, mul_add]; linarith [hV_step k]
    linarith [(hzk k 0).2.1.1, (hzk k 1).2.1.1, (hzk k 0).2.2.1.1, (hzk k 1).2.2.1.1,
      (by simp [z, z₀] : (z 0).e 0 + (z 0).e 1 + (z 0).x 0 + (z 0).x 1 = 1 / 64)]
  have hs_diff_step : ∀ m, (z m).s 0 - (z m).s 1 - (1 / 8) * (z m).x 0 - 2 * c m ≤
      (z (m + 1)).s 0 - (z (m + 1)).s 1 := fun m ↦ by
    have hp_nn : ∀ i, 0 ≤ nonInfectedTravelProb N (F m) (px m) (z m) i := fun i ↦
      nonInfectedTravelProb_nonneg (N := N) (F := F m) (px := px m) (z := z m) (i := i)
        (by rw [(hprop m).1 i]; exact mul_le_of_le_one_right (hc_pos m).le (hzk m i).2.2.1.2)
        (by rw [nonInfectedMass_apply]
            linarith [(hzk m i).1.1, (hzk m i).2.1.1, (hzk m i).2.2.2.1.1])
    have hp_le : ∀ i, nonInfectedTravelProb N (F m) (px m) (z m) i ≤ c m := fun i ↦ by
      rw [nonInfectedTravelProb_apply, (hprop m).1 i]
      by_cases hm0 : nonInfectedMass (z m) i = 0
      · rw [hm0, div_zero]; exact (hc_pos m).le
      · have hm_eq : nonInfectedMass (z m) i = 1 - (z m).x i := by
          have hm := (hzk m i).2.2.2.2; rw [nodeMass_apply] at hm
          rw [nonInfectedMass_apply]; linarith
        rw [show c m - px m i * (z m).x i = c m * nonInfectedMass (z m) i by
          rw [hm_eq]; simp only [px]; ring, mul_div_cancel_right₀ _ hm0]
    have hp0_bd : nonInfectedTravelProb N (F m) (px m) (z m) 0 * (z m).s 0 ≤ c m :=
      (mul_le_mul (hp_le 0) (hzk m 0).1.2 (hzk m 0).1.1 (hc_pos m).le).trans_eq (mul_one _)
    have hs0_ge : (z m).s 0 - (1 / 8) * (z m).x 0 - c m ≤ (z (m + 1)).s 0 := by
      change _ ≤ (seirFlowTraj h N β σ δ F px z₀ (m + 1)).s 0
      rw [seirFlowTraj_succ, seirFlowStep_s, two_node_inflow_zero (fun _ ↦ rfl) (hprop m).2.1]
      simp only [h, β]
      linarith [hp0_bd, mul_le_of_le_one_right (hzk m 0).2.2.1.1 (hzk m 0).1.2,
        mul_nonneg (hp_nn 1) (hzk m 1).1.1]
    have hs1_le : (z (m + 1)).s 1 ≤ (z m).s 1 + c m := by
      change (seirFlowTraj h N β σ δ F px z₀ (m + 1)).s 1 ≤ _
      rw [seirFlowTraj_succ, seirFlowStep_s, two_node_inflow_one (fun _ ↦ rfl) (hprop m).2.2]
      have h1 := mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (hzk m 1).2.2.1.1) (hp_nn 1)) (hzk m 1).1.1
      change (z m).s 1 + 1 * (-((1 / 8 : ℝ) * (z m).x 1 +
        nonInfectedTravelProb N (F m) (px m) (z m) 1) * (z m).s 1 +
        nonInfectedTravelProb N (F m) (px m) (z m) 0 * (z m).s 0) ≤ (z m).s 1 + c m
      linarith [hp0_bd]
    linarith
  have hs_diff_ge : ∀ k : ℕ, (23 / 32 : ℝ) ≤ (z k).s 0 - (z k).s 1 := fun k ↦ by
    have htel : (z 0).s 0 - (z 0).s 1 - (1 / 8) * ∑ m ∈ Finset.range k, (z m).x 0 -
        ∑ m ∈ Finset.range k, 2 * c m ≤ (z k).s 0 - (z k).s 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]; linarith [hs_diff_step k]
    have hsum_c : ∑ m ∈ Finset.range k, 2 * c m ≤ 1 / 4 := by
      rw [show ∑ m ∈ Finset.range k, 2 * c m =
          ∑ m ∈ Finset.range k, (1 : ℝ) / (4 * ((m : ℝ) + 2) ^ 2) from
        Finset.sum_congr rfl fun m _ ↦ by
          have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          change 2 * (1 / (8 * ((m : ℝ) + 2) ^ 2)) = _; field_simp; ring]
      exact telescoping_inv_sq_sum_le k
    linarith [hsum_x0 k, (by simp [z, z₀] : (z 0).s 0 - (z 0).s 1 = 63 / 64)]
  refine ⟨h, N, β, σ, δ, F, px, z₀, hz₀, by simp [z₀]; norm_num, hbal, hconn, hwp, hs_diff_ge, ?_⟩
  rintro ⟨α, hs0, hs1⟩
  have hsub_lim : Filter.Tendsto (fun k ↦ (z k).s 0 - (z k).s 1) Filter.atTop (nhds 0) :=
    sub_self α ▸ hs0.sub hs1
  linarith [ge_of_tendsto hsub_lim (Filter.Eventually.of_forall hs_diff_ge)]

/-- **Unweighted network sum counterexample**: With heterogeneous population sizes
`N = ![100, 200]` and balanced flows `F_{01} = F_{10} = 20`, the unweighted susceptible sum drops
from `1` to `9 / 10` in one step even when `x₀ = 0`, whereas `weightedSusceptible_seirFlowStep`
conserves `weightedSusceptible N z = 100`. -/
theorem counterexample_unweighted_susceptible_sum_step :
    ∃ (h : ℝ) (N β σ δ : Fin 2 → ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) (px : Fin 2 → ℝ)
      (z₀ : PopulationProportions 2),
      0 < h ∧ (∀ i, 0 < N i) ∧ (∀ i j, 0 ≤ F i j) ∧ (∀ i, F i i = 0) ∧
      (∑ j ∈ Finset.univ.erase 0, F 0 j = ∑ j ∈ Finset.univ.erase 0, F j 0) ∧
      (∑ j ∈ Finset.univ.erase 1, F 1 j = ∑ j ∈ Finset.univ.erase 1, F j 1) ∧
      IsSimplexState z₀ ∧
      (∑ i : Fin 2, (seirFlowStep h N β σ δ F px z₀).s i ≠
        ∑ i : Fin 2, z₀.s i - h * ∑ i : Fin 2, β i * z₀.x i * z₀.s i) ∧
      (weightedSusceptible N (seirFlowStep h N β σ δ F px z₀) =
        weightedSusceptible N z₀ - h * ∑ i : Fin 2, N i * β i * z₀.x i * z₀.s i) := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 20
  let px : Fin 2 → ℝ := ![1 / 5, 1 / 10]
  let z₀ : PopulationProportions 2 := { s := ![1, 0], e := ![0, 0], x := ![0, 0], r := ![0, 1] }
  have hpT0 : nonInfectedTravelProb ![100, 200] F px z₀ 0 = 1 / 5 := by
    rw [nonInfectedTravelProb_apply, outflowRate_apply, nonInfectedMass_apply]
    simp [F, px, z₀]; norm_num
  have hpT1 : nonInfectedTravelProb ![100, 200] F px z₀ 1 = 1 / 10 := by
    rw [nonInfectedTravelProb_apply, outflowRate_apply, nonInfectedMass_apply]
    simp [F, px, z₀]; norm_num
  have hw10 : routingWeight F 1 0 = 1 := by rw [routingWeight_of_ne F (by decide)]; simp [F]
  have hs0 : (seirFlowStep 1 ![100, 200] (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1 / 2) F px z₀).s 0 = 4 / 5 := by
    rw [seirFlowStep_s, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
      Finset.sum_singleton, hpT0]; simp [z₀]; norm_num
  have hs1 : (seirFlowStep 1 ![100, 200] (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1 / 2) F px z₀).s 1 = 1 / 10 := by
    rw [seirFlowStep_s, show (Finset.univ.erase (1 : Fin 2)) = {0} by decide,
      Finset.sum_singleton, hw10, hpT0, hpT1]; simp [z₀]; norm_num
  have hwt := weightedSusceptible_seirFlowStep (N := ![100, 200]) (F := F) (px := px) (z := z₀)
    (h := 1) (β := fun _ ↦ 1 / 2) (σ := fun _ ↦ 1 / 2) (δ := fun _ ↦ 1 / 2)
    (fun i ↦ by fin_cases i <;> norm_num) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [F])
    (fun i ↦ by fin_cases i <;> simp [px]) (fun i ↦ by fin_cases i <;> simp [z₀])
    (fun i ↦ by fin_cases i <;> simp [outflowRate_apply, F, px, z₀] <;> norm_num)
  refine ⟨1, ![100, 200], fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, F, px, z₀, zero_lt_one,
    fun i ↦ by fin_cases i <;> norm_num, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [F],
    fun i ↦ by fin_cases i <;> simp [F], by simp [F], by simp [F],
    (isSimplexState_iff _).mpr fun i ↦ by fin_cases i <;> simp [nodeMass_apply, z₀], ?_, hwt⟩
  simp only [Fin.sum_univ_two, hs0, hs1, z₀, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, sub_zero]; norm_num

end TheoremOneCounterexamples

end Papers.arxiv_2104_07600
