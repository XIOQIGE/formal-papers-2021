module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_07643.Motifs
public import Papers.arxiv_2111_07643.NetworkCTMC
public import Papers.arxiv_2111_07643.SISMasterODEs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feedback Control, Conserved Contact Process, and Time-Averaged Infection Rate

Formalization of Appendix `\ref{sec:feedback}` (`\eqref{eq:control}`, `\eqref{eq:sis:control}`,
and `\eqref{eq:beteff_tav}`) of Bert Wuyts and Jan Sieber, *"Mean-field models of dynamics on
networks via moment closure: an automated procedure"* (`arXiv:2111.07643`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Feedback control (`\eqref{eq:control}`, `\eqref{eq:sis:control}`)**: `feedbackRate`,
   fixed-point evaluation at `m = m*`, and equilibrium branch preservation for stationary CTMC laws
   and SIS infected-node balance.
2. **Conserved contact process CTMC (Tomé–de Oliveira 2001)**: `conservedContactRate` on arbitrary
   finite simple graphs via `infectedNeighbors` and `swapInfected`, off-diagonal nonnegativity,
   Gillespie total exit rate `γ [I]`, probability simplex preservation under `jumpSemigroup`, exact
   `[I]`-conservation under `jumpGenerator` and `jumpSemigroup`, absence of absorbing states on
   connected graphs (`0 < [I] < |V|`), and contrast with standard SIS (`sisRates`) absorption at `0`
   for `t > 0`, `γ > 0`.
3. **Effective infection rate & time-average estimator (`\eqref{eq:beteff_tav}`)**:
   `conservedEffectiveBeta`, `conservedEffectiveBetaTimeAvg`, microscopic site-infection
   equivalence (`sum_conservedContactRate_site_eq_sis`), steady-state balance `β̃ ⟨[IS]⟩ = γ [I]`,
   convergence as `T → ∞`, and explicit Lipschitz and `O(1 / T)` error bounds.
4. **Non-vacuity witness**: explicit instantiation on `SimpleGraph.cycleGraph 4` (`γ = 1`,
   `X₀ = ![1, 0, 0, 0]`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-! ### 1. Motif Count Combinatorics for `[I]` and `[IS]` -/

section MotifCombinatorics

variable {V : Type*} [Fintype V]

/-- Total ordered count `[c^{K₁}]` equals the number of vertices in state `c`. -/
theorem motifCount_nodeMotif_eq_card (G : SimpleGraph V) (X : V → Fin 2) (c : Fin 2) :
    motifCount G X (nodeMotif c) = (Finset.univ.filter fun v : V ↦ X v = c).card := by
  let _ := Classical.decPred (motifOccursAt G X (nodeMotif c))
  rw [motifCount_def]
  refine Finset.card_bij (fun ι _ ↦ ι 0) (fun ι hι ↦ ?_) (fun ι₁ _ ι₂ _ h ↦ ?_) (fun v hv ↦ ?_)
  · rw [Finset.mem_filter, motifOccursAt_iff] at hι
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι.2.2 0⟩
  · ext p; rw [Subsingleton.elim p 0]; exact h
  · rw [Finset.mem_filter] at hv
    refine ⟨⟨fun _ ↦ v, fun p q _ ↦ Subsingleton.elim p q⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (motifOccursAt_iff _ _ _ _).mpr ⟨fun p q ↦ by rw [Subsingleton.elim p q]; simp,
          fun _ ↦ hv.2⟩⟩, rfl⟩

/-- Real-valued sum representation of `[c^{K₁}]`. -/
theorem motifCount_nodeMotif_eq_sum (G : SimpleGraph V) (X : V → Fin 2) (c : Fin 2) :
    (motifCount G X (nodeMotif c) : ℝ) = ∑ v : V, if X v = c then (1 : ℝ) else 0 := by
  rw [motifCount_nodeMotif_eq_card, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Single-site update change of `[I]`. -/
theorem motifCount_nodeMotif_update_sub [DecidableEq V] (G : SimpleGraph V) (X : V → Fin 2)
    (i : V) (k : Fin 2) :
    (motifCount G (Function.update X i k) (nodeMotif 1) : ℝ) -
        (motifCount G X (nodeMotif 1) : ℝ) =
      (if k = 1 then (1 : ℝ) else 0) - (if X i = 1 then 1 else 0) := by
  simp_rw [motifCount_nodeMotif_eq_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i (fun v _ hvi ↦ by simp [Function.update_of_ne hvi]) (by simp)]
  simp

/-- Number of infected neighbors (`X u = 1`) of vertex `j` in `G`. -/
def infectedNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → Fin 2) (j : V) : ℕ :=
  ∑ u : V, if G.Adj j u ∧ X u = 1 then 1 else 0

/-- Definitional expansion of `infectedNeighbors`. -/
theorem infectedNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → Fin 2) (j : V) :
    infectedNeighbors G X j = ∑ u : V, if G.Adj j u ∧ X u = 1 then 1 else 0 := rfl

/-- Summing `infectedNeighbors G X j` over susceptible nodes `X j = 0` yields `[IS]`. -/
theorem sum_infectedNeighbors_eq_motifCount_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → Fin 2) :
    (∑ j : V, if X j = 0 then infectedNeighbors G X j else 0) =
      motifCount G X (edgeMotif 1 0) := by
  let _ := Classical.decPred (motifOccursAt G X (edgeMotif 1 0))
  have hcard : motifCount G X (edgeMotif 1 0) =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ X p.2 = 1 ∧ X p.1 = 0).card := by
    rw [motifCount_def]
    refine Finset.card_bij (fun ι _ ↦ (ι 1, ι 0)) ?_ ?_ ?_
    · intro ι hι; rw [Finset.mem_filter, motifOccursAt_iff] at hι
      have h01 : (edgeMotif (1 : Fin 2) 0).a.Adj 0 1 := by simp [edgeMotif_a]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hι.2.1 0 1).mpr h01).symm, hι.2.2 0, hι.2.2 1⟩
    · intro ι₁ _ ι₂ _ heq; ext a; fin_cases a
      · exact congrArg Prod.snd heq
      · exact congrArg Prod.fst heq
    · rintro ⟨j, u⟩ hp; rcases Finset.mem_filter.mp hp with ⟨-, hadj, hu1, hj0⟩
      refine ⟨⟨![u, j], fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
        · exact absurd hab hadj.ne'
        · exact absurd hab hadj.ne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (motifOccursAt_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩, rfl⟩
      · intro a b; fin_cases a <;> fin_cases b <;> dsimp
        · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
        · exact iff_of_true hadj.symm (by simp)
        · exact iff_of_true hadj (by simp)
        · exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
      · intro a; fin_cases a <;> dsimp <;> assumption
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : X j = 0 <;> simp [hj, infectedNeighbors_def]

/-- Any adjacent `(1, 0)` pair witnesses `0 < [IS]` and `0 < infectedNeighbors`. -/
theorem motifCount_edgeMotif_pos_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : V → Fin 2} {i j : V} (hadj : G.Adj i j) (hi : X i = 1) (hj : X j = 0) :
    0 < motifCount G X (edgeMotif 1 0) ∧ 0 < infectedNeighbors G X j := by
  have hin : 0 < infectedNeighbors G X j := by
    rw [infectedNeighbors_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
    exact ⟨i, Finset.mem_univ _, by simp [hadj.symm, hi]⟩
  refine ⟨?_, hin⟩
  rw [← sum_infectedNeighbors_eq_motifCount_edge]
  exact lt_of_lt_of_le (by simpa [hj] using hin)
    (Finset.single_le_sum (f := fun v : V ↦ if X v = 0 then infectedNeighbors G X v else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))

end MotifCombinatorics

/-! ### 2. Feedback Control Law and Equilibrium Branch Preservation -/

section FeedbackControl

/-- Proportional feedback control law `r = r₀ + g ([x^a] - [x^a]_ref)` (`\eqref{eq:control}`). -/
def feedbackRate (r0 g mRef m : ℝ) : ℝ := r0 + g * (m - mRef)

/-- Definitional expansion of `feedbackRate`. -/
theorem feedbackRate_def (r0 g mRef m : ℝ) :
    feedbackRate r0 g mRef m = r0 + g * (m - mRef) := rfl

/-- At `m = mRef`, `feedbackRate` equals the nominal rate `r0`. -/
theorem feedbackRate_eq_of_eq {r0 g mRef m : ℝ} (hm : m = mRef) :
    feedbackRate r0 g mRef m = r0 := by subst hm; simp [feedbackRate_def]

/-- Self-evaluation of `feedbackRate` at `m`. -/
@[simp]
theorem feedbackRate_self (r0 g m : ℝ) : feedbackRate r0 g m m = r0 :=
  feedbackRate_eq_of_eq rfl

/-- Equilibrium branch preservation: if `μ` is stationary for the feedback-controlled kernel at
`mStar = ∫ X, obs X ∂μ`, then `(rStar, μ)` lies on the uncontrolled equilibrium branch and agrees
with the nominal parameter `r0` when `mStar = mRef`. -/
theorem feedbackRate_equilibrium_branch {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    [MeasurableSpace (V → Fin n)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rCtrl : ℝ → ReactionRates n) (μ : Measure (V → Fin n)) (obs : (V → Fin n) → ℝ)
    {r0 g mRef mStar : ℝ} (hm : ∫ X, obs X ∂μ = mStar)
    (hstat : IsJumpInvariant μ
      (networkRate G (rCtrl (feedbackRate r0 g mRef (∫ X, obs X ∂μ))))) :
    let rStar := feedbackRate r0 g mRef mStar
    IsJumpInvariant μ (networkRate G (rCtrl rStar)) ∧
      (mStar = mRef → rStar = r0 ∧ IsJumpInvariant μ (networkRate G (rCtrl r0))) ∧
      (∀ g' : ℝ, IsJumpInvariant μ
        (networkRate G (rCtrl (feedbackRate rStar g' mStar mStar)))) := by
  rw [hm] at hstat
  refine ⟨hstat, fun heq ↦ ?_, fun g' ↦ by simpa [feedbackRate_self] using hstat⟩
  have hr := feedbackRate_eq_of_eq (r0 := r0) (g := g) heq
  exact ⟨hr, hr ▸ hstat⟩

/-- Exact generator of standard SIS `sisRates β γ` on `[I]`: `(L [I])(X) = -γ [I] + β [IS]`. -/
theorem jumpGenerator_sisRates_nodeMotif_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (X : V → Fin 2) :
    jumpGenerator (networkRate G (sisRates β γ))
        (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)) X =
      -γ * (motifCount G X (nodeMotif 1) : ℝ) + β * (motifCount G X (edgeMotif 1 0) : ℝ) := by
  rw [jumpGenerator_networkRate_eq]
  have hterm : ∀ i : V, (∑ k : Fin 2, singleFlipRate G (sisRates β γ) X i k *
      ((motifCount G (Function.update X i k) (nodeMotif 1) : ℝ) -
        (motifCount G X (nodeMotif 1) : ℝ))) =
      (if X i = 1 then -γ else 0) +
        (if X i = 0 then β * (infectedNeighbors G X i : ℝ) else 0) := fun i ↦ by
    rw [Fin.sum_univ_two]
    rcases fin2_cases (X i) with hXi | hXi
    · rw [singleFlipRate_sisRates_infect G β γ hXi, motifCount_nodeMotif_update_sub,
        motifCount_nodeMotif_update_sub, hXi, infectedNeighbors_def]
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte, sub_zero, mul_one, sub_self, mul_zero,
        zero_add, Nat.cast_sum]
      exact congrArg (β * ·) (Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : G.Adj i j ∧ X j = 1 <;> simp [h])
    · rw [singleFlipRate_sisRates_recover G β γ hXi, motifCount_nodeMotif_update_sub,
        motifCount_nodeMotif_update_sub, hXi]
      simp [Fin.isValue]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hrec : (∑ i : V, if X i = 1 then -γ else 0) = -γ * (motifCount G X (nodeMotif 1) : ℝ) := by
    rw [motifCount_nodeMotif_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hinf : (∑ i : V, if X i = 0 then β * (infectedNeighbors G X i : ℝ) else 0) =
      β * (motifCount G X (edgeMotif 1 0) : ℝ) := by
    rw [← sum_infectedNeighbors_eq_motifCount_edge, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hrec, hinf]

/-- SIS feedback equilibrium branch preservation (`\eqref{eq:sis:control}`). -/
theorem sis_feedback_equilibrium_branch {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (V → Fin 2)] [MeasurableSingletonClass (V → Fin 2)]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : Measure (V → Fin 2)} [IsFiniteMeasure μ]
    {β₀ g iRef iStar γ : ℝ}
    (hstat : IsJumpInvariant μ (networkRate G (sisRates (feedbackRate β₀ g iRef iStar) γ)))
    (hmean : ∫ X, (motifCount G X (nodeMotif 1) : ℝ) ∂μ = iStar) :
    let βStar := feedbackRate β₀ g iRef iStar
    IsJumpInvariant μ (networkRate G (sisRates βStar γ)) ∧
      βStar * (∫ X, (motifCount G X (edgeMotif 1 0) : ℝ) ∂μ) = γ * iStar ∧
      (∀ g' : ℝ, IsJumpInvariant μ
        (networkRate G (sisRates (feedbackRate βStar g' iStar iStar) γ))) := by
  have h0 := hstat (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ))
  simp_rw [jumpGenerator_sisRates_nodeMotif_one] at h0
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, hmean] at h0
  exact ⟨hstat, by linarith, fun g' ↦ by simpa [feedbackRate_self] using hstat⟩

end FeedbackControl

/-! ### 3. Conserved Contact Process CTMC, `[I]`-Conservation, and Non-Absorption -/

section ConservedContactProcess

section Swap

variable {V : Type*} [DecidableEq V]

/-- Simultaneous recovery at `i` (`↦ 0`) and infection at `j` (`↦ 1`). -/
def swapInfected (X : V → Fin 2) (i j : V) : V → Fin 2 :=
  Function.update (Function.update X i 0) j 1

/-- Definitional expansion of `swapInfected`. -/
theorem swapInfected_def (X : V → Fin 2) (i j : V) :
    swapInfected X i j = Function.update (Function.update X i 0) j 1 := rfl

private lemma swapInfected_apply_left (X : V → Fin 2) {i j : V} (hij : i ≠ j) :
    swapInfected X i j i = 0 := by
  rw [swapInfected_def, Function.update_of_ne hij, Function.update_self]

private lemma swapInfected_apply_of_ne (X : V → Fin 2) {i j v : V} (hvi : v ≠ i) (hvj : v ≠ j) :
    swapInfected X i j v = X v := by
  rw [swapInfected_def, Function.update_of_ne hvj, Function.update_of_ne hvi]

/-- Swapping `i` (`X i = 1`) and `j` (`X j = 0`) strictly changes the configuration. -/
theorem swapInfected_ne_self {X : V → Fin 2} {i j : V} (hi : X i = 1) (hj : X j = 0) :
    swapInfected X i j ≠ X := fun h ↦ by
  have hij : i ≠ j := fun heq ↦ by subst heq; simp [hi] at hj
  have hv := congrFun h i
  rw [swapInfected_apply_left X hij, hi] at hv
  exact zero_ne_one hv

/-- Injectivity of `swapInfected X` on `(infected, susceptible)` pairs `(i, j)`. -/
theorem swapInfected_inj {X : V → Fin 2} {i₁ j₁ i₂ j₂ : V}
    (hi₁ : X i₁ = 1) (hj₁ : X j₁ = 0) (hi₂ : X i₂ = 1) (hj₂ : X j₂ = 0)
    (heq : swapInfected X i₁ j₁ = swapInfected X i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hij₁ : i₁ ≠ j₁ := fun h ↦ by subst h; simp [hi₁] at hj₁
  refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
  · have h1j2 : i₁ ≠ j₂ := fun h ↦ by subst h; simp [hi₁] at hj₂
    have hv := congrFun heq i₁
    rw [swapInfected_apply_left X hij₁, swapInfected_apply_of_ne X hne h1j2, hi₁] at hv
    exact zero_ne_one hv
  · have hj1i2 : j₁ ≠ i₂ := fun h ↦ by subst h; simp [hj₁] at hi₂
    have hv := congrFun heq j₁
    rw [swapInfected_def, Function.update_self, swapInfected_apply_of_ne X hj1i2 hne, hj₁] at hv
    exact one_ne_zero hv

end Swap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact `[I]`-conservation under `swapInfected`**: `[I](swapInfected X i j) = [I](X)`
whenever `X i = 1` and `X j = 0`. -/
theorem motifCount_swapInfected_nodeMotif_one (G : SimpleGraph V) {X : V → Fin 2} {i j : V}
    (hi : X i = 1) (hj : X j = 0) :
    motifCount G (swapInfected X i j) (nodeMotif 1) = motifCount G X (nodeMotif 1) := by
  have hij : i ≠ j := fun h ↦ by subst h; simp [hi] at hj
  have hsum : (motifCount G (swapInfected X i j) (nodeMotif 1) : ℝ) =
      (motifCount G X (nodeMotif 1) : ℝ) := by
    rw [motifCount_nodeMotif_eq_sum, motifCount_nodeMotif_eq_sum,
      ← Equiv.sum_comp (Equiv.swap i j : V ≃ V)
        (fun v ↦ if swapInfected X i j v = 1 then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvi : v = i
    · subst hvi; simp [swapInfected_def, hi]
    · by_cases hvj : v = j
      · subst hvj; simp [Equiv.swap_apply_right, swapInfected_apply_left X hij, hj]
      · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj, swapInfected_apply_of_ne X hvi hvj]
  exact Nat.cast_injective hsum

/-- Conserved contact process CTMC transition rate kernel (Tomé–de Oliveira 2001). -/
noncomputable def conservedContactRate (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    (X X' : V → Fin 2) : ℝ :=
  let _ := Classical.decEq (V → Fin 2)
  ∑ i : V, ∑ j : V,
    if X i = 1 ∧ X j = 0 ∧ X' = swapInfected X i j then
      γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ)
    else 0

/-- Definitional expansion of `conservedContactRate`. -/
theorem conservedContactRate_def (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    (X X' : V → Fin 2) [DecidableEq (V → Fin 2)] :
    conservedContactRate G γ X X' =
      ∑ i : V, ∑ j : V,
        if X i = 1 ∧ X j = 0 ∧ X' = swapInfected X i j then
          γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ)
        else 0 := by
  unfold conservedContactRate
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  exact congrArg (fun d ↦ @ite ℝ _ d _ 0) (Subsingleton.elim _ _)

/-- Off-diagonal nonnegativity of `conservedContactRate G γ` for `0 ≤ γ`. -/
theorem hasNonnegOffDiag_conservedContactRate (G : SimpleGraph V) [DecidableRel G.Adj]
    {γ : ℝ} (hγ : 0 ≤ γ) : HasNonnegOffDiag (conservedContactRate G γ) := fun X X' _ ↦ by
  let _ := Classical.decEq (V → Fin 2)
  rw [conservedContactRate_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Diagonal vanishing of `conservedContactRate`. -/
@[simp]
theorem conservedContactRate_diag (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    (X : V → Fin 2) : conservedContactRate G γ X X = 0 := by
  let _ := Classical.decEq (V → Fin 2)
  rw [conservedContactRate_def]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    ite_eq_right_iff.mpr fun ⟨hi, hj, heq⟩ ↦ absurd heq.symm (swapInfected_ne_self hi hj)

/-- Exact transition rate from `X` to `swapInfected X i j` when `X i = 1` and `X j = 0`. -/
theorem conservedContactRate_swapInfected (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    {X : V → Fin 2} {i j : V} (hi : X i = 1) (hj : X j = 0) :
    conservedContactRate G γ X (swapInfected X i j) =
      γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ) := by
  let _ := Classical.decEq (V → Fin 2)
  rw [conservedContactRate_def, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [hi, hj]
  · exact fun j' _ hj' ↦ ite_eq_right_iff.mpr fun ⟨hi', hj'', heq⟩ ↦
      absurd (swapInfected_inj hi hj hi' hj'' heq).2.symm hj'
  · simp
  · exact fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr
      fun ⟨hi'', hj'', heq⟩ ↦ absurd (swapInfected_inj hi hj hi'' hj'' heq).1.symm hi'
  · simp

/-- **Gillespie total exit rate**: whenever `0 < [IS](X)`, the total outgoing rate out of `X`
equals `γ * [I](X)`, matching step 4 (`Δt ~ Exp(γ [I])`). -/
theorem sum_erase_conservedContactRate (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    {X : V → Fin 2} (hIS : 0 < motifCount G X (edgeMotif 1 0)) :
    ∑ X' ∈ Finset.univ.erase X, conservedContactRate G γ X X' =
      γ * (motifCount G X (nodeMotif 1) : ℝ) := by
  have hdiag : ∑ X' ∈ Finset.univ.erase X, conservedContactRate G γ X X' =
      ∑ X' : V → Fin 2, conservedContactRate G γ X X' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ X), conservedContactRate_diag, zero_add]
  rw [hdiag]
  let _ := Classical.decEq (V → Fin 2)
  simp_rw [conservedContactRate_def]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (V → Fin 2)))]
  have hinner : ∀ i j : V,
      (∑ X' : V → Fin 2, if X i = 1 ∧ X j = 0 ∧ X' = swapInfected X i j then
          γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ) else 0) =
        (if X i = 1 then (1 : ℝ) else 0) * (if X j = 0 then
          γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ) else 0) :=
    fun i j ↦ by
      by_cases hi : X i = 1 <;> by_cases hj : X j = 0
      · rw [Finset.sum_eq_single (swapInfected X i j) (fun X' _ hX' ↦ by simp [hX']) (by simp)]
        simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, ← motifCount_nodeMotif_eq_sum G]
  have hIS_sum : (∑ j : V, if X j = 0 then (infectedNeighbors G X j : ℝ) else 0) =
      (motifCount G X (edgeMotif 1 0) : ℝ) := by
    rw [← sum_infectedNeighbors_eq_motifCount_edge, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have hnum : (∑ j : V, if X j = 0 then
      γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ) else 0) = γ := by
    rw [show (∑ j : V, if X j = 0 then
        γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ) else 0) =
        γ * (∑ j : V, if X j = 0 then (infectedNeighbors G X j : ℝ) else 0) /
          (motifCount G X (edgeMotif 1 0) : ℝ) from by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    rw [hIS_sum, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hIS).ne']
  rw [hnum, mul_comm]

/-- Forward evolved distribution `P(X, t)` under the conserved contact process. -/
noncomputable def conservedProbDistAt (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    (P₀ : (V → Fin 2) → ℝ) (t : ℝ) (X : V → Fin 2) : ℝ :=
  ∑ Y : V → Fin 2, P₀ Y * jumpSemigroup (conservedContactRate G γ) t
    (fun Z ↦ if Z = X then 1 else 0) Y

/-- Definitional expansion of `conservedProbDistAt`. -/
theorem conservedProbDistAt_def (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    (P₀ : (V → Fin 2) → ℝ) (t : ℝ) (X : V → Fin 2) :
    conservedProbDistAt G γ P₀ t X =
      ∑ Y : V → Fin 2, P₀ Y * jumpSemigroup (conservedContactRate G γ) t
        (fun Z ↦ if Z = X then 1 else 0) Y := rfl

/-- At `t = 0`, `conservedProbDistAt G γ P₀ 0` equals `P₀`. -/
@[simp]
theorem conservedProbDistAt_zero (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ)
    (P₀ : (V → Fin 2) → ℝ) (X : V → Fin 2) :
    conservedProbDistAt G γ P₀ 0 X = P₀ X := by
  rw [conservedProbDistAt_def, Finset.sum_eq_single X]
  · simp
  · intro Y _ hYX; simp [hYX]
  · simp

/-- Probability simplex preservation for `jumpSemigroup (conservedContactRate G γ)` rows and
`conservedProbDistAt` under `0 ≤ γ` and `0 ≤ t`. -/
theorem isProbDist_conservedProbDistAt (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hγ : 0 ≤ γ) {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) :
    (∀ Y : V → Fin 2, IsProbDist (fun X ↦ jumpSemigroup (conservedContactRate G γ) t
        (fun Z ↦ if Z = X then 1 else 0) Y)) ∧
      IsProbDist (conservedProbDistAt G γ P₀ t) := by
  have hrow : ∀ Y : V → Fin 2, IsProbDist (fun X ↦ jumpSemigroup (conservedContactRate G γ) t
      (fun Z ↦ if Z = X then 1 else 0) Y) := fun Y ↦ by
    rw [isProbDist_iff]
    refine ⟨fun X ↦ jumpSemigroup_nonneg (hasNonnegOffDiag_conservedContactRate G hγ) ht
      (fun Z ↦ by split_ifs <;> norm_num) Y, ?_⟩
    have hsum : (∑ X : V → Fin 2, (fun Z : V → Fin 2 ↦ if Z = X then (1 : ℝ) else 0)) =
        fun _ ↦ 1 := by
      ext Z; rw [Finset.sum_apply, Finset.sum_eq_single Z (fun X _ h ↦ by simp [h.symm]) (by simp)]
      simp
    have h1 := congrArg (fun f ↦ jumpSemigroup (conservedContactRate G γ) t f Y) hsum
    rw [map_sum, jumpSemigroup_const] at h1; simpa using h1
  refine ⟨hrow, isProbDist_iff.mpr ⟨fun X ↦ Finset.sum_nonneg fun Y _ ↦
    mul_nonneg (hP₀.nonneg Y) ((hrow Y).nonneg X), ?_⟩⟩
  simp_rw [conservedProbDistAt_def]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun Y ↦ (hrow Y).sum_eq_one, mul_one, hP₀.sum_eq_one]

/-- **Exact `[I]`-conservation under the generator**:
`jumpGenerator (conservedContactRate G γ) [I] X = 0`. -/
theorem jumpGenerator_conservedContactRate_nodeMotif_one (G : SimpleGraph V)
    [DecidableRel G.Adj] (γ : ℝ) (X : V → Fin 2) :
    jumpGenerator (conservedContactRate G γ)
        (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)) X = 0 := by
  let _ := Classical.decEq (V → Fin 2)
  rw [jumpGenerator_apply]
  refine Finset.sum_eq_zero fun X' _ ↦ ?_
  by_cases hrate : conservedContactRate G γ X X' = 0
  · simp [hrate]
  · rw [conservedContactRate_def] at hrate
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrate
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    by_cases hcond : X i = 1 ∧ X j = 0 ∧ X' = swapInfected X i j
    · rw [hcond.2.2, motifCount_swapInfected_nodeMotif_one G hcond.1 hcond.2.1, sub_self, mul_zero]
    · simp [hcond] at hj

/-- **Exact `[I]`-conservation under the semigroup**: `(P_t [I])(X) = [I](X)` for all `t`. -/
theorem jumpSemigroup_conservedContactRate_nodeMotif_one (G : SimpleGraph V)
    [DecidableRel G.Adj] (γ : ℝ) (t : ℝ) (X : V → Fin 2) :
    jumpSemigroup (conservedContactRate G γ) t
        (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)) X =
      (motifCount G X (nodeMotif 1) : ℝ) := by
  let f : (V → Fin 2) → ℝ := fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)
  have hgen0 : jumpGenerator (conservedContactRate G γ) f = 0 := by
    ext Y; exact jumpGenerator_conservedContactRate_nodeMotif_one G γ Y
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ jumpSemigroup (conservedContactRate G γ) u f X) 0 s :=
    fun s ↦ (hasDerivAt_jumpSemigroup_backward (conservedContactRate G γ) f X s).congr_deriv
      (by simp [hgen0])
  simpa [f] using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

private lemma exists_adj_of_walk {W : Type*} (G : SimpleGraph W) {u v : W} {X : W → Fin 2}
    (w : G.Walk u v) (hu : X u = 1) (hv : X v = 0) :
    ∃ i j : W, G.Adj i j ∧ X i = 1 ∧ X j = 0 := by
  induction w with
  | nil => simp [hu] at hv
  | @cons u' m' v' hadj w' ih =>
    rcases fin2_cases (X m') with hm' | hm'
    · exact ⟨u', m', hadj, hu, hm'⟩
    · exact ih hm' hv

/-- **Absence of absorbing states**: on any connected graph with `0 < γ` and `0 < [I] < |V|`,
`[IS] > 0` and there exists `X' ≠ X` with `0 < conservedContactRate G γ X X'`. -/
theorem conservedContactRate_no_absorbing_state (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {γ : ℝ} (hγ : 0 < γ) {X : V → Fin 2}
    (hpos : 0 < motifCount G X (nodeMotif 1))
    (hlt : motifCount G X (nodeMotif 1) < Fintype.card V) :
    0 < motifCount G X (edgeMotif 1 0) ∧
      ∃ X' : V → Fin 2, X' ≠ X ∧ 0 < conservedContactRate G γ X X' := by
  rw [motifCount_nodeMotif_eq_card, Finset.card_pos] at hpos
  obtain ⟨u, hu⟩ := hpos
  have hu1 : X u = 1 := (Finset.mem_filter.mp hu).2
  have hex0 : ∃ v : V, X v = 0 := by
    by_contra! hne
    have hfull : (Finset.univ.filter fun v : V ↦ X v = 1) = Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (fin2_cases (X v)).resolve_left (hne v)
    rw [motifCount_nodeMotif_eq_card, hfull, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨v, hv0⟩ := hex0
  obtain ⟨w⟩ := hconn u v
  obtain ⟨i, j, hadj, hi, hj⟩ := exists_adj_of_walk G w hu1 hv0
  obtain ⟨hIS, hin⟩ := motifCount_edgeMotif_pos_of_adj G hadj hi hj
  refine ⟨hIS, swapInfected X i j, swapInfected_ne_self hi hj, ?_⟩
  rw [conservedContactRate_swapInfected G γ hi hj]; positivity

/-- **Standard SIS absorbing state `0`**: all flip rates and `networkRate` entries vanish at `0`,
making `0` invariant for all `t`. -/
theorem sisRates_absorbing_zero (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) :
    (∀ (i : V) (k : Fin 2), singleFlipRate G (sisRates β γ) 0 i k = 0) ∧
      (∀ X' : V → Fin 2, networkRate G (sisRates β γ) 0 X' = 0) ∧
      (∀ t : ℝ, jumpSemigroup (networkRate G (sisRates β γ)) t
        (fun Y ↦ if Y = (0 : V → Fin 2) then 1 else 0) 0 = 1) := by
  have hflip : ∀ (i : V) (k : Fin 2), singleFlipRate G (sisRates β γ) 0 i k = 0 := fun i k ↦ by
    rcases fin2_cases k with rfl | rfl
    · rw [singleFlipRate_eq]; simp
    · rw [singleFlipRate_sisRates_infect G β γ rfl]; simp
  have hnet : ∀ X' : V → Fin 2, networkRate G (sisRates β γ) 0 X' = 0 := fun X' ↦ by
    rw [networkRate_def]; exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp [hflip]
  refine ⟨hflip, hnet, fun t ↦ ?_⟩
  let f : (V → Fin 2) → ℝ := fun Y ↦ if Y = (0 : V → Fin 2) then 1 else 0
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u ↦ jumpSemigroup (networkRate G (sisRates β γ)) u f 0) 0 s := fun s ↦
    (hasDerivAt_jumpSemigroup (networkRate G (sisRates β γ)) f 0 s).congr_deriv
      (by rw [jumpGenerator_apply]; exact Finset.sum_eq_zero fun X' _ ↦ by simp [hnet X'])
  simpa [f] using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- **Positive extinction probability at all `t > 0` in standard SIS**: when `0 ≤ β`, `0 < γ`,
and `0 < t`, every initial distribution reaches `0` with
`0 < probDistAt G (sisRates β γ) P₀ t 0`. -/
theorem sisRates_absorption_pos (G : SimpleGraph V) [DecidableRel G.Adj] {β γ t : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 < γ) (ht : 0 < t) {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) :
    0 < probDistAt G (sisRates β γ) P₀ t 0 := by
  let q := networkRate G (sisRates β γ)
  let f : (V → Fin 2) → ℝ := fun Z ↦ if Z = (0 : V → Fin 2) then 1 else 0
  have hq : HasNonnegOffDiag q := (hasNonnegOffDiag_sisRates hβ hγ.le).networkRate G
  let Λ := unifClockRate q
  have hΛ : 0 < Λ := unifClockRate_pos q
  have hf_nonneg : ∀ Z : V → Fin 2, 0 ≤ f Z := fun Z ↦ by dsimp [f]; split_ifs <;> norm_num
  have hK_pow : ∀ k : ℕ, ∀ X : V → Fin 2, motifCount G X (nodeMotif 1) = k →
      0 < (unifStepCLM q ^ k) f X := by
    intro k; induction k with
    | zero =>
      intro X hX
      have hX0 : X = 0 := by
        ext v; by_contra hv
        have hv1 : X v = 1 := (fin2_cases (X v)).resolve_left (by simpa using hv)
        have hpos : 0 < motifCount G X (nodeMotif 1) := by
          rw [motifCount_nodeMotif_eq_card, Finset.card_pos]
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
        omega
      subst hX0; simp [f]
    | succ k ih =>
      intro X hX
      have hpos : 0 < motifCount G X (nodeMotif 1) := by omega
      rw [motifCount_nodeMotif_eq_card, Finset.card_pos] at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi1 : X i = 1 := (Finset.mem_filter.mp hi).2
      let X' := Function.update X i 0
      have hX'k : motifCount G X' (nodeMotif 1) = k := by
        have hsub := motifCount_nodeMotif_update_sub G X i 0
        simp only [Fin.isValue, zero_ne_one, ↓reduceIte, hi1, zero_sub] at hsub
        exact Nat.cast_injective (show (motifCount G X' (nodeMotif 1) : ℝ) = (k : ℝ) by
          rw [hX] at hsub; push_cast at hsub; linarith)
      have hih := ih X' hX'k
      have hg_nonneg : ∀ Y, 0 ≤ (unifStepCLM q ^ k) f Y := unifStepCLM_pow_nonneg hq k hf_nonneg
      let h : (V → Fin 2) → ℝ := fun Y ↦ if Y = X' then 0 else (unifStepCLM q ^ k) f Y
      let δ : (V → Fin 2) → ℝ := fun Y ↦ if Y = X' then (unifStepCLM q ^ k) f X' else 0
      have hsum_hd : (unifStepCLM q ^ k) f = h + δ := by
        ext Y; by_cases hY : Y = X' <;> simp [h, δ, hY]
      have hh_nonneg : 0 ≤ unifStepCLM q h X := unifStepCLM_nonneg hq
        (fun Y ↦ by dsimp [h]; split_ifs <;> [exact le_rfl; exact hg_nonneg Y]) X
      have hX'ne : X' ≠ X := fun h0 ↦ by have hv := congrFun h0 i; simp [X', hi1] at hv
      have hqXX' : q X X' = γ := by
        dsimp [q, X']
        rw [networkRate_update_of_ne G (sisRates β γ) X (by simp [hi1]),
          singleFlipRate_sisRates_recover G β γ hi1]
      have hδ_pos : 0 < unifStepCLM q δ X := by
        rw [unifStepCLM_apply, jumpGenerator_apply,
          Finset.sum_eq_single X' (fun Y _ hY ↦ by simp [δ, hX'ne.symm, hY]) (by simp)]
        simp only [δ, ↓reduceIte, hX'ne.symm, zero_add, sub_zero, hqXX']; positivity
      rw [show (unifStepCLM q ^ (k + 1)) f X = unifStepCLM q ((unifStepCLM q ^ k) f) X from by
        rw [pow_succ', mul_apply_eq_comp], hsum_hd, map_add, Pi.add_apply]
      linarith
  have hjpos : ∀ X : V → Fin 2, 0 < jumpSemigroup q t f X := fun X ↦ by
    let k := motifCount G X (nodeMotif 1)
    rw [jumpSemigroup_eq_tsum_unif]
    refine lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos (mul_pos hΛ ht) k)
      (Nat.cast_pos.mpr k.factorial_pos))) (hK_pow k X rfl))
      ((summable_jumpSemigroup_unif q t f X).le_tsum k fun n _ ↦ mul_nonneg (mul_nonneg
        (Real.exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg hΛ.le ht.le) n)
          (Nat.cast_nonneg _))) (unifStepCLM_pow_nonneg hq n hf_nonneg X))
  obtain ⟨X₀, hX₀⟩ := hP₀.exists_pos
  rw [probDistAt_def]
  exact lt_of_lt_of_le (mul_pos hX₀ (hjpos X₀)) (Finset.single_le_sum (fun Y _ ↦
    mul_nonneg (hP₀.nonneg Y) (jumpSemigroup_nonneg hq ht.le hf_nonneg Y)) (Finset.mem_univ X₀))

end ConservedContactProcess

/-! ### 4. Effective Infection Rate and Time-Average Convergence (`\eqref{eq:beteff_tav}`) -/

section EffectiveBeta

/-- Steady-state effective infection rate `β̃ = γ [I] / ⟨[IS]⟩` (Tomé–de Oliveira 2001). -/
noncomputable def conservedEffectiveBeta (γ I_cnt mean_IS : ℝ) : ℝ := γ * I_cnt / mean_IS

/-- Definitional expansion of `conservedEffectiveBeta`. -/
theorem conservedEffectiveBeta_def (γ I_cnt mean_IS : ℝ) :
    conservedEffectiveBeta γ I_cnt mean_IS = γ * I_cnt / mean_IS := rfl

/-- Time-averaged effective infection rate estimator `\eqref{eq:beteff_tav}` over `[t_e, t_e + T]`.
-/
noncomputable def conservedEffectiveBetaTimeAvg (γ I_cnt : ℝ) (isObs : ℝ → ℝ)
    (t_e T : ℝ) : ℝ := γ * I_cnt / ((∫ t in t_e..(t_e + T), isObs t) / T)

/-- Definitional expansion of `conservedEffectiveBetaTimeAvg`. -/
theorem conservedEffectiveBetaTimeAvg_def (γ I_cnt : ℝ) (isObs : ℝ → ℝ) (t_e T : ℝ) :
    conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T =
      γ * I_cnt / ((∫ t in t_e..(t_e + T), isObs t) / T) := rfl

/-- Exact steady-state balance `β̃ ⟨[IS]⟩ = γ [I]` whenever `mean_IS ≠ 0`. -/
theorem conservedEffectiveBeta_mul_mean (γ I_cnt : ℝ) {mean_IS : ℝ} (hmean : mean_IS ≠ 0) :
    conservedEffectiveBeta γ I_cnt mean_IS * mean_IS = γ * I_cnt := by
  rw [conservedEffectiveBeta_def, div_mul_cancel₀ _ hmean]

/-- Microscopic site-infection equivalence: summing `conservedContactRate` transitions that infect
a susceptible site `j` (`X j = 0`) over all recovering sites `i` (`X i = 1`) yields the SIS
single-site infection rate at `β_eff(X) = conservedEffectiveBeta γ [I](X) [IS](X)`. -/
theorem sum_conservedContactRate_site_eq_sis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) {X : V → Fin 2} {j : V} (hj : X j = 0) :
    (∑ i : V, if X i = 1 then conservedContactRate G γ X (swapInfected X i j) else 0) =
      singleFlipRate G (sisRates
        (conservedEffectiveBeta γ (motifCount G X (nodeMotif 1) : ℝ)
          (motifCount G X (edgeMotif 1 0) : ℝ)) γ) X j 1 := by
  have hterm : ∀ i : V,
      (if X i = 1 then conservedContactRate G γ X (swapInfected X i j) else 0) =
        (if X i = 1 then (1 : ℝ) else 0) *
          (γ * (infectedNeighbors G X j : ℝ) / (motifCount G X (edgeMotif 1 0) : ℝ)) := fun i ↦ by
    by_cases hi : X i = 1
    · simp [hi, conservedContactRate_swapInfected G γ hi hj]
    · simp [hi]
  simp_rw [hterm, ← Finset.sum_mul, ← motifCount_nodeMotif_eq_sum G,
    singleFlipRate_sisRates_infect G _ γ hj, conservedEffectiveBeta_def, infectedNeighbors_def,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

/-- Under an invariant measure `μ` of `conservedContactRate G γ` with mean `⟨[I]⟩_μ = I_cnt` and
`⟨[IS]⟩_μ ≠ 0`, `β̃ = conservedEffectiveBeta γ I_cnt ⟨[IS]⟩_μ` satisfies `β̃ ⟨[IS]⟩_μ = γ I_cnt`,
keeps `⟨[IS]⟩_μ` stationary under `jumpSemigroup (conservedContactRate G γ) t`, and annihilates
expected SIS `[I]`-drift `∫ L_{sis(β̃, γ)} [I] dμ = 0`. -/
theorem conservedContact_effectiveBeta_balance {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (V → Fin 2)] [MeasurableSingletonClass (V → Fin 2)]
    (G : SimpleGraph V) [DecidableRel G.Adj] {γ : ℝ} {μ : Measure (V → Fin 2)}
    [IsFiniteMeasure μ] (hinv : IsJumpInvariant μ (conservedContactRate G γ))
    (I_cnt : ℝ) (hI : ∫ X, (motifCount G X (nodeMotif 1) : ℝ) ∂μ = I_cnt)
    (hIS : ∫ X, (motifCount G X (edgeMotif 1 0) : ℝ) ∂μ ≠ 0) :
    let mean_IS := ∫ X, (motifCount G X (edgeMotif 1 0) : ℝ) ∂μ
    let βtilde := conservedEffectiveBeta γ I_cnt mean_IS
    βtilde * mean_IS = γ * I_cnt ∧
      (∀ t : ℝ, ∫ X, jumpSemigroup (conservedContactRate G γ) t
        (fun Y ↦ (motifCount G Y (edgeMotif 1 0) : ℝ)) X ∂μ = mean_IS) ∧
      ∫ X, jumpGenerator (networkRate G (sisRates βtilde γ))
        (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)) X ∂μ = 0 := by
  intro mean_IS βtilde
  refine ⟨conservedEffectiveBeta_mul_mean γ I_cnt hIS, fun t ↦ hinv.integral_jumpSemigroup t _, ?_⟩
  simp_rw [jumpGenerator_sisRates_nodeMotif_one]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, hI]
  have hbal := conservedEffectiveBeta_mul_mean γ I_cnt hIS
  change -γ * I_cnt + βtilde * mean_IS = 0
  linarith

private lemma timeAvg_sub_eq (isObs : ℝ → ℝ) {t_e T mean_IS : ℝ} (hT : T ≠ 0)
    (hint : IntervalIntegrable isObs volume t_e (t_e + T)) :
    (∫ t in t_e..(t_e + T), isObs t) / T - mean_IS =
      (∫ t in t_e..(t_e + T), (isObs t - mean_IS)) / T := by
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_div]
  field_simp [hT]; ring

/-- Convergence of `conservedEffectiveBetaTimeAvg` as `T → ∞` when the time average of `isObs`
converges to `mean_IS ≠ 0`. -/
theorem tendsto_conservedEffectiveBetaTimeAvg (γ I_cnt : ℝ) (isObs : ℝ → ℝ) (t_e : ℝ)
    {mean_IS : ℝ} (hmean : mean_IS ≠ 0)
    (havg : Tendsto (fun T ↦ (∫ t in t_e..(t_e + T), isObs t) / T) atTop (𝓝 mean_IS)) :
    Tendsto (fun T ↦ conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T) atTop
      (𝓝 (conservedEffectiveBeta γ I_cnt mean_IS)) := by
  simp_rw [conservedEffectiveBetaTimeAvg_def, conservedEffectiveBeta_def]
  exact tendsto_const_nhds.div havg hmean

/-- Cesàro-type convergence of `conservedEffectiveBetaTimeAvg` whenever `isObs t → mean_IS ≠ 0`
and `isObs` is locally interval-integrable from `t_e`. -/
theorem tendsto_conservedEffectiveBetaTimeAvg_of_tendsto (γ I_cnt : ℝ) (isObs : ℝ → ℝ)
    (t_e : ℝ) {mean_IS : ℝ} (hmean : mean_IS ≠ 0)
    (hint : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable isObs volume t_e (t_e + T))
    (hlim : Tendsto isObs atTop (𝓝 mean_IS)) :
    Tendsto (fun T ↦ conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T) atTop
      (𝓝 (conservedEffectiveBeta γ I_cnt mean_IS)) := by
  refine tendsto_conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e hmean (Metric.tendsto_atTop.mpr
    fun ε hε ↦ ?_)
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  let tCut := max t_e t₁
  have htCut_ge : t_e ≤ tCut := le_max_left _ _
  let M₀ : ℝ := |∫ t in t_e..tCut, (isObs t - mean_IS)|
  refine ⟨max (tCut - t_e) (2 * M₀ / ε) + 1, fun T hT ↦ ?_⟩
  have h1 : 0 ≤ tCut - t_e := sub_nonneg.mpr htCut_ge
  have h2 : 0 ≤ 2 * M₀ / ε := by positivity
  have hTpos : 0 < T :=
    by linarith [le_max_left (tCut - t_e) (2 * M₀ / ε), le_max_right (tCut - t_e) (2 * M₀ / ε)]
  have hTge : tCut ≤ t_e + T := by linarith [le_max_left (tCut - t_e) (2 * M₀ / ε)]
  have hint_full : IntervalIntegrable (fun t ↦ isObs t - mean_IS) volume t_e (t_e + T) :=
    (hint T hTpos.le).sub intervalIntegrable_const
  have hint1 : IntervalIntegrable (fun t ↦ isObs t - mean_IS) volume t_e tCut := by
    simpa only [add_sub_cancel] using (hint (tCut - t_e) h1).sub intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t ↦ isObs t - mean_IS) volume tCut (t_e + T) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨htCut_ge, hTge⟩))
      Set.right_mem_uIcc)
  have htail : |∫ t in tCut..(t_e + T), (isObs t - mean_IS)| ≤ (ε / 2) * T := by
    have hbd : ∀ t ∈ Set.uIoc tCut (t_e + T), ‖isObs t - mean_IS‖ ≤ ε / 2 := fun t ht ↦ by
      rw [Set.uIoc_of_le hTge, Set.mem_Ioc] at ht
      have hd := ht₁ t ((le_max_right t_e t₁).trans ht.1.le)
      rw [Real.dist_eq] at hd; exact hd.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hTge)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le)
  have hM0_div : M₀ / T < ε / 2 := by
    have hgt : 2 * M₀ / ε < T := by linarith [le_max_right (tCut - t_e) (2 * M₀ / ε)]
    rw [div_lt_iff₀ hTpos]
    have := mul_lt_mul_of_pos_left hgt (half_pos hε)
    field_simp [hε.ne'] at this ⊢; linarith
  rw [Real.dist_eq, timeAvg_sub_eq isObs hTpos.ne' (hint T hTpos.le), abs_div, abs_of_pos hTpos,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hle_num : |(∫ t in t_e..tCut, (isObs t - mean_IS)) +
      ∫ t in tCut..(t_e + T), (isObs t - mean_IS)| ≤ M₀ + (ε / 2) * T :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  exact (div_le_div_of_nonneg_right hle_num hTpos.le).trans_lt
    (by rw [add_div, mul_div_cancel_right₀ _ hTpos.ne']; linarith)

/-- Explicit Lipschitz error bound on `conservedEffectiveBetaTimeAvg` when the time average lies
within `|mean_IS| / 2` of `mean_IS`. -/
theorem abs_conservedEffectiveBetaTimeAvg_sub_le (γ I_cnt : ℝ) (isObs : ℝ → ℝ) (t_e T : ℝ)
    {mean_IS : ℝ} (hmean : mean_IS ≠ 0)
    (hclose : |(∫ t in t_e..(t_e + T), isObs t) / T - mean_IS| ≤ |mean_IS| / 2) :
    |conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T -
        conservedEffectiveBeta γ I_cnt mean_IS| ≤
      (2 * |γ * I_cnt| / mean_IS ^ 2) *
        |(∫ t in t_e..(t_e + T), isObs t) / T - mean_IS| := by
  set avg := (∫ t in t_e..(t_e + T), isObs t) / T
  have hrev : |mean_IS| - |avg| ≤ |avg - mean_IS| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub mean_IS avg
  have havg_lb : |mean_IS| / 2 ≤ |avg| := by linarith
  have havg_ne : avg ≠ 0 := abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hmean)) havg_lb)
  have hsub : conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T -
      conservedEffectiveBeta γ I_cnt mean_IS =
      (γ * I_cnt) * (mean_IS - avg) / (avg * mean_IS) := by
    rw [conservedEffectiveBetaTimeAvg_def, conservedEffectiveBeta_def]
    change γ * I_cnt / avg - γ * I_cnt / mean_IS = _; field_simp [havg_ne, hmean]
  rw [hsub, abs_div, abs_mul (γ * I_cnt), abs_mul avg mean_IS, abs_sub_comm mean_IS avg]
  have hdiv : |γ * I_cnt| * |avg - mean_IS| / (|avg| * |mean_IS|) ≤
      |γ * I_cnt| * |avg - mean_IS| / ((|mean_IS| / 2) * |mean_IS|) :=
    div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_pos (half_pos (abs_pos.mpr hmean)) (abs_pos.mpr hmean))
      (mul_le_mul_of_nonneg_right havg_lb (abs_nonneg _))
  refine hdiv.trans_eq ?_
  have hsq : |mean_IS| ^ 2 = mean_IS ^ 2 := sq_abs mean_IS
  field_simp [hmean]; rw [hsq]; ring

/-- Explicit `O(1 / T)` error-bar decay bound on `conservedEffectiveBetaTimeAvg` when the cumulative
integral fluctuation `|∫ (isObs - mean_IS)| ≤ C`. -/
theorem abs_conservedEffectiveBetaTimeAvg_sub_le_of_bound (γ I_cnt : ℝ) (isObs : ℝ → ℝ)
    (t_e T C : ℝ) {mean_IS : ℝ} (hmean : mean_IS ≠ 0) (hT : 0 < T)
    (hT_large : 2 * C / |mean_IS| ≤ T) (hint : IntervalIntegrable isObs volume t_e (t_e + T))
    (hbound : |∫ t in t_e..(t_e + T), (isObs t - mean_IS)| ≤ C) :
    |conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T -
        conservedEffectiveBeta γ I_cnt mean_IS| ≤
      (2 * |γ * I_cnt| * C) / (mean_IS ^ 2 * T) := by
  have havg_bd : |(∫ t in t_e..(t_e + T), isObs t) / T - mean_IS| ≤ C / T := by
    rw [timeAvg_sub_eq isObs hT.ne' hint, abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hbound hT.le
  have hclose : |(∫ t in t_e..(t_e + T), isObs t) / T - mean_IS| ≤ |mean_IS| / 2 := by
    refine havg_bd.trans ?_
    rw [div_le_div_iff₀ hT zero_lt_two]; rw [div_le_iff₀ (abs_pos.mpr hmean)] at hT_large; linarith
  refine (abs_conservedEffectiveBetaTimeAvg_sub_le γ I_cnt isObs t_e T hmean hclose).trans
    ((mul_le_mul_of_nonneg_left havg_bd (by positivity)).trans_eq ?_)
  field_simp [hmean, hT.ne']

/-- Error bars of `conservedEffectiveBetaTimeAvg` become `< ε` for large `T` when the
time-average deviation decays as `C / T`. -/
theorem exists_conservedEffectiveBetaTimeAvg_sub_lt (γ I_cnt : ℝ) (isObs : ℝ → ℝ)
    (t_e T₀ C : ℝ) {mean_IS : ℝ} (hmean : mean_IS ≠ 0) (hC : 0 ≤ C)
    (hdecay : ∀ T, T₀ ≤ T → |(∫ t in t_e..(t_e + T), isObs t) / T - mean_IS| ≤ C / T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T, T₁ ≤ T →
      |conservedEffectiveBetaTimeAvg γ I_cnt isObs t_e T -
        conservedEffectiveBeta γ I_cnt mean_IS| < ε := by
  let L := 2 * |γ * I_cnt| / mean_IS ^ 2
  let M := max (2 * C / |mean_IS| + 1) (L * C / ε + 1)
  have hL_nonneg : 0 ≤ L := by dsimp [L]; positivity
  have h1 : 0 ≤ 2 * C / |mean_IS| := div_nonneg (mul_nonneg zero_le_two hC) (abs_nonneg _)
  refine ⟨max T₀ M, ?_, fun T hT ↦ ?_⟩
  · linarith [le_max_left (2 * C / |mean_IS| + 1) (L * C / ε + 1), le_max_right T₀ M]
  have hT1 : 2 * C / |mean_IS| < T := by
    linarith [le_max_left (2 * C / |mean_IS| + 1) (L * C / ε + 1), le_max_right T₀ M]
  have hT2 : L * C / ε < T := by
    linarith [le_max_right (2 * C / |mean_IS| + 1) (L * C / ε + 1), le_max_right T₀ M]
  have hTpos : 0 < T := by linarith
  have hbd := hdecay T ((le_max_left _ _).trans hT)
  have hclose : |(∫ t in t_e..(t_e + T), isObs t) / T - mean_IS| ≤ |mean_IS| / 2 := by
    refine hbd.trans ?_
    rw [div_le_div_iff₀ hTpos zero_lt_two]; rw [div_lt_iff₀ (abs_pos.mpr hmean)] at hT1; linarith
  have hLC_lt : L * (C / T) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hTpos]; rw [div_lt_iff₀ hε] at hT2; linarith
  exact lt_of_le_of_lt ((abs_conservedEffectiveBetaTimeAvg_sub_le γ I_cnt isObs t_e T hmean
    hclose).trans (mul_le_mul_of_nonneg_left hbd hL_nonneg)) hLC_lt

end EffectiveBeta

/-! ### 5. Concrete Non-Vacuity Witness on `cycleGraph 4` -/

section Witness

/-- Concrete non-vacuity witness on `SimpleGraph.cycleGraph 4` (`γ = 1`, `X₀ = ![1, 0, 0, 0]`). -/
theorem conservedContact_cycleGraph_four_witness :
    let G := SimpleGraph.cycleGraph 4
    let X₀ : Fin 4 → Fin 2 := ![1, 0, 0, 0]
    let P₀ : (Fin 4 → Fin 2) → ℝ := fun X ↦ if X = X₀ then 1 else 0
    G.Connected ∧ HasNonnegOffDiag (conservedContactRate G 1) ∧
      motifCount G X₀ (nodeMotif 1) = 1 ∧ motifCount G X₀ (edgeMotif 1 0) = 2 ∧
      ∑ X' ∈ Finset.univ.erase X₀, conservedContactRate G 1 X₀ X' = 1 ∧
      conservedContactRate G 1 X₀ (swapInfected X₀ 0 1) = 1 / 2 ∧
      swapInfected X₀ 0 1 ≠ X₀ ∧ conservedContactRate G 1 X₀ (swapInfected X₀ 0 2) = 0 ∧
      jumpGenerator (conservedContactRate G 1)
        (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)) X₀ = 0 ∧
      jumpSemigroup (conservedContactRate G 1) 1
        (fun Y ↦ (motifCount G Y (nodeMotif 1) : ℝ)) X₀ = 1 ∧
      IsProbDist (conservedProbDistAt G 1 P₀ 1) ∧
      conservedEffectiveBeta 1 (motifCount G X₀ (nodeMotif 1) : ℝ)
        (motifCount G X₀ (edgeMotif 1 0) : ℝ) = 1 / 2 := by
  intro G X₀ P₀
  have hI : motifCount G X₀ (nodeMotif 1) = 1 := by
    have hr := motifCount_nodeMotif_eq_sum G X₀ 1; rw [Fin.sum_univ_four] at hr
    have hcast : (motifCount G X₀ (nodeMotif 1) : ℝ) = ((1 : ℕ) : ℝ) := by
      simpa [X₀] using hr
    exact Nat.cast_injective hcast
  have hin1 : infectedNeighbors G X₀ 1 = 1 := by
    rw [infectedNeighbors_def, Fin.sum_univ_four]
    simp [X₀, show G.Adj 1 0 by decide, show G.Adj 1 2 by decide, show ¬ G.Adj 1 3 by decide]
  have hin2 : infectedNeighbors G X₀ 2 = 0 := by
    rw [infectedNeighbors_def, Fin.sum_univ_four]; simp [X₀, show ¬ G.Adj 2 0 by decide]
  have hin3 : infectedNeighbors G X₀ 3 = 1 := by
    rw [infectedNeighbors_def, Fin.sum_univ_four]
    simp [X₀, show G.Adj 3 0 by decide, show ¬ G.Adj 3 1 by decide, show G.Adj 3 2 by decide]
  have hIS : motifCount G X₀ (edgeMotif 1 0) = 2 := by
    rw [← sum_infectedNeighbors_eq_motifCount_edge, Fin.sum_univ_four]
    simp [show X₀ 0 = 1 from rfl, show X₀ 1 = 0 from rfl, show X₀ 2 = 0 from rfl,
      show X₀ 3 = 0 from rfl, hin1, hin2, hin3]
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 3),
    hasNonnegOffDiag_conservedContactRate G zero_le_one, hI, hIS, ?_, ?_,
    swapInfected_ne_self (by decide) (by decide), ?_,
    jumpGenerator_conservedContactRate_nodeMotif_one G 1 X₀, ?_,
    (isProbDist_conservedProbDistAt G zero_le_one (isProbDist_ite_eq X₀) zero_le_one).2, ?_⟩
  · rw [sum_erase_conservedContactRate G 1 (by omega), hI]; norm_num
  · rw [conservedContactRate_swapInfected G 1 (by decide) (by decide), hin1, hIS]; norm_num
  · rw [conservedContactRate_swapInfected G 1 (by decide) (by decide), hin2, hIS]; norm_num
  · rw [jumpSemigroup_conservedContactRate_nodeMotif_one, hI]; norm_num
  · rw [conservedEffectiveBeta_def, hI, hIS]; norm_num

end Witness

end Papers.arxiv_2111_07643
