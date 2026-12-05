module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Andriushchenko, Milan Ceska,
   Sebastian Junges, Joost-Pieter Katoen, "Inductive Synthesis for Probabilistic Programs
   Reaches New Horizons", arXiv:2101.12683, https://arxiv.org/abs/2101.12683. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12683.OptimalSynthesis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

This module formalizes the motivating examples from Section 4 of `arXiv:2101.12683` and provides
unconditional non-degenerate intended-domain witnesses for all headline synthesis theorems:

## Main definitions

* `ExState`, `ExParam`, `exampleFamily`, `exR0`, `exR1`, `exR2`, `exR3`, `examplePhi`:
  the 5-state, 4-realization Markov-chain family from Figure 3 (`fig:my_label`, `main.tex:504-555`)
  and Example 1 (`ex:improve-cegis-2`, `main.tex:613-626`).

## Main results

* `exampleFamily_realizations_eq`, `example_reachProbReal_r0`–`r3`, `example_unique_solution`:
  the four family members have reachability probabilities `0.8, 0.6, 0.4, 0.2`, and only `r₃`
  satisfies `ℙ_{≤ 0.3}[♢{t}]` (`main.tex:529-534`).
* `example_quotientLB_eq`: exact quotient-MDP lower bounds
  `lb = [s₀ ↦ 0.2, s₁ ↦ 0.6, s₂ ↦ 0.2, t ↦ 1, f ↦ 0]` (`main.tex:616`).
* `example1_step0_not_ce`, `example1_step1_is_ce`, `example1_greedyCE_eq_X`:
  exact verification of Example 1 (`main.tex:613-626`) — rerouting with `lb` yields CE `{s₀}`
  of probability `0.6 > 0.3` and conflict `{X}` generalizing to `{r₀, r₁}`, while Algorithm 1
  returns `{X}`.
* `example_naive_subMC_ce`: naive sub-MC CE `{s₀, s₁, t}` has probability `0.8` and nontrivial
  conflict `{X, Y}` generalizing only to `{r₀}`, whereas `{s₀}` is not a sub-MC CE
  (`main.tex:535-538, 617`).
* `smaller_ce_larger_conflict_example`: separation illustrating Figure 2 (`fig:expansion`,
  `main.tex:497-501`) — an inclusion-minimal counterexample `C₁` with strictly fewer states than an
  inclusion-minimal counterexample `C₂` can induce a strictly larger conflict `|K_{C₂}| < |K_{C₁}|`.
* `nonvacuity_all_synthesis_frameworks`: unconditional joint witness inhabiting `greedyCE`,
  `cegisLoop`, `hybridSynthesis`, `arSynthesis`, `optimalMaxSynthesis`, `optimalMinSynthesis`,
  and `epsOptimalMaxSynthesis` on the non-degenerate 5-state family.

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval

namespace Papers.arxiv_2101_12683

/-! ### Figure 3 (`fig:my_label`) and Example 1 (`ex:improve-cegis-2`, `main.tex:504-626`) -/

/-- The five states `S = {s₀, s₁, s₂, t, f}` of Figure 3 (`main.tex:504`). -/
inductive ExState where
  | s0 | s1 | s2 | t | f
  deriving DecidableEq

/-- The four parameters `K' = {X, Y, T', F'}` of Figure 3 (`main.tex:504`). -/
inductive ExParam where
  | X | Y | T' | F'
  deriving DecidableEq

namespace ExState

/-- Equivalence `ExState ≃ Fin 5`. -/
def equivFin : ExState ≃ Fin 5 where
  toFun
    | .s0 => 0
    | .s1 => 1
    | .s2 => 2
    | .t => 3
    | .f => 4
  invFun
    | ⟨0, _⟩ => .s0
    | ⟨1, _⟩ => .s1
    | ⟨2, _⟩ => .s2
    | ⟨3, _⟩ => .t
    | ⟨4, _⟩ => .f
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintype : Fintype ExState := Fintype.ofEquiv (Fin 5) equivFin.symm

end ExState

namespace ExParam

/-- Equivalence `ExParam ≃ Fin 4`. -/
def equivFin : ExParam ≃ Fin 4 where
  toFun
    | .X => 0
    | .Y => 1
    | .T' => 2
    | .F' => 3
  invFun
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .T'
    | ⟨3, _⟩ => .F'
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance instFintype : Fintype ExParam := Fintype.ofEquiv (Fin 4) equivFin.symm

end ExParam

private noncomputable def pmfThree (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : PMF ExParam :=
  PMF.ofFintype
    (fun k : ExParam => match k with
      | .X => 0
      | .Y => ENNReal.ofReal b
      | .T' => ENNReal.ofReal a
      | .F' => ENNReal.ofReal c)
    (by
      have hfin : (Finset.univ : Finset ExParam) = {.X, .Y, .T', .F'} := by
        ext k; cases k <;> simp
      rw [hfin]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, zero_add]
      rw [← ENNReal.ofReal_add ha hc, ← ENNReal.ofReal_add hb (add_nonneg ha hc)]
      have h' : b + (a + c) = 1 := by linarith
      rw [h', ENNReal.ofReal_one])

/-- The family `𝒟` of four Markov chains from Figure 3 (`main.tex:504-519`). -/
noncomputable def exampleFamily : MCFamily ExState ExParam where
  init := .s0
  domain
    | .X => {.s1, .s2}
    | .Y => {.t, .f}
    | .T' => {.t}
    | .F' => {.f}
  trans
    | .s0 => PMF.pure .X
    | .s1 => pmfThree (3 / 5) (1 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | .s2 => pmfThree (1 / 5) (1 / 5) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    | .t => PMF.pure .T'
    | .f => PMF.pure .F'

private lemma exampleFamily_trans_s0 : exampleFamily.trans .s0 = PMF.pure .X := rfl

private lemma exampleFamily_trans_s1_apply (k : ExParam) :
    exampleFamily.trans .s1 k = match k with
      | .X => 0
      | .Y => ENNReal.ofReal (1 / 5)
      | .T' => ENNReal.ofReal (3 / 5)
      | .F' => ENNReal.ofReal (1 / 5) := by
  cases k <;> simp [exampleFamily, pmfThree]

private lemma exampleFamily_trans_s2_apply (k : ExParam) :
    exampleFamily.trans .s2 k = match k with
      | .X => 0
      | .Y => ENNReal.ofReal (1 / 5)
      | .T' => ENNReal.ofReal (1 / 5)
      | .F' => ENNReal.ofReal (3 / 5) := by
  cases k <;> simp [exampleFamily, pmfThree]

/-- Realization `r₀`: `X ↦ s₁, Y ↦ t` (`ℙ[𝒟_{r₀} ⊨ ♢{t}] = 0.8`). -/
def exR0 : ExParam → ExState
  | .X => .s1
  | .Y => .t
  | .T' => .t
  | .F' => .f

/-- Realization `r₁`: `X ↦ s₁, Y ↦ f` (`ℙ[𝒟_{r₁} ⊨ ♢{t}] = 0.6`). -/
def exR1 : ExParam → ExState
  | .X => .s1
  | .Y => .f
  | .T' => .t
  | .F' => .f

/-- Realization `r₂`: `X ↦ s₂, Y ↦ t` (`ℙ[𝒟_{r₂} ⊨ ♢{t}] = 0.4`). -/
def exR2 : ExParam → ExState
  | .X => .s2
  | .Y => .t
  | .T' => .t
  | .F' => .f

/-- Realization `r₃`: `X ↦ s₂, Y ↦ f` (`ℙ[𝒟_{r₃} ⊨ ♢{t}] = 0.2`, unique solution). -/
def exR3 : ExParam → ExState
  | .X => .s2
  | .Y => .f
  | .T' => .t
  | .F' => .f

/-- Safety property `φ ≡ ℙ_{≤ 0.3}[♢{t}]` (`main.tex:531, 615`). -/
noncomputable def examplePhi : ReachProp ExState :=
  ReachProp.safety ⟨3 / 10, by norm_num, by norm_num⟩ {ExState.t}

/-- The finite set `{r₀, r₁, r₂, r₃}` of all realizations of `exampleFamily`. -/
def exampleRealizationFinset : Finset (ExParam → ExState) :=
  {exR0, exR1, exR2, exR3}

/-- Exact enumeration of all 4 realizations of Figure 3 (`main.tex:529`). -/
theorem exampleFamily_realizations_eq :
    exampleFamily.realizations = {exR0, exR1, exR2, exR3} := by
  ext r
  rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hr
    have hX : r .X = .s1 ∨ r .X = .s2 := hr .X
    have hY : r .Y = .t ∨ r .Y = .f := hr .Y
    have hT : r .T' = .t := hr .T'
    have hF : r .F' = .f := hr .F'
    rcases hX with hX | hX <;> rcases hY with hY | hY
    · left; funext k; cases k <;> simp [exR0, hX, hY, hT, hF]
    · right; left; funext k; cases k <;> simp [exR1, hX, hY, hT, hF]
    · right; right; left; funext k; cases k <;> simp [exR2, hX, hY, hT, hF]
    · right; right; right; funext k; cases k <;> simp [exR3, hX, hY, hT, hF]
  · rintro (rfl | rfl | rfl | rfl) <;>
      (intro k; cases k <;> simp [exampleFamily, exR0, exR1, exR2, exR3])

theorem exampleRealizationFinset_coe :
    (exampleRealizationFinset : Set (ExParam → ExState)) = exampleFamily.realizations := by
  rw [exampleFamily_realizations_eq]
  simp [exampleRealizationFinset]

theorem exampleRealizationFinset_card : exampleRealizationFinset.card = 4 := by
  have h01 : exR0 ≠ exR1 := fun h => by have := congrFun h .Y; simp [exR0, exR1] at this
  have h02 : exR0 ≠ exR2 := fun h => by have := congrFun h .X; simp [exR0, exR2] at this
  have h03 : exR0 ≠ exR3 := fun h => by have := congrFun h .X; simp [exR0, exR3] at this
  have h12 : exR1 ≠ exR2 := fun h => by have := congrFun h .X; simp [exR1, exR2] at this
  have h13 : exR1 ≠ exR3 := fun h => by have := congrFun h .X; simp [exR1, exR3] at this
  have h23 : exR2 ≠ exR3 := fun h => by have := congrFun h .Y; simp [exR2, exR3] at this
  simp [exampleRealizationFinset, h01, h02, h03, h12, h13, h23]

private lemma tsum_exState_map (p : PMF ExParam) (r : ExParam → ExState)
    (g : ExState → ℝ≥0∞) :
    ∑' s : ExState, p.map r s * g s =
      p .X * g (r .X) + p .Y * g (r .Y) + p .T' * g (r .T') + p .F' * g (r .F') := by
  classical
  have h1 : ∑' s : ExState, p.map r s * g s = ∑' k : ExParam, p k * g (r k) := by
    have hstep : ∀ s : ExState,
        p.map r s * g s = ∑' k : ExParam, if s = r k then p k * g s else 0 := by
      intro s
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun k => by split_ifs <;> simp
    simp_rw [hstep]
    rw [tsum_comm]
    refine tsum_congr fun k => ?_
    rw [tsum_eq_single (r k) (fun s hs => by simp [hs])]
    simp
  rw [h1, tsum_fintype]
  have hfin : (Finset.univ : Finset ExParam) = {.X, .Y, .T', .F'} := by
    ext k; cases k <;> simp
  rw [hfin]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

private lemma example_reachProb_t (r : ExParam → ExState) :
    reachProb (exampleFamily.induce r) {ExState.t} .t = 1 :=
  reachProb_of_mem_target _ (Set.mem_singleton _)

private lemma example_reachProb_f {r : ExParam → ExState} (hr : r ∈ exampleFamily.realizations) :
    reachProb (exampleFamily.induce r) {ExState.t} .f = 0 := by
  rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff] at hr
  have hF : r .F' = .f := hr .F'
  refine reachProb_of_absorbing_notMem (exampleFamily.induce r) ?_ (by simp)
  exact MC.IsAbsorbing.of_step_eq_pure
    (by simp [MCFamily.induce_chain_apply, exampleFamily, hF, PMF.pure_map])

private lemma example_reachProb_s1 {r : ExParam → ExState} (hr : r ∈ exampleFamily.realizations) :
    reachProb (exampleFamily.induce r) {ExState.t} .s1 =
      if r .Y = .t then ENNReal.ofReal (4 / 5) else ENNReal.ofReal (3 / 5) := by
  have hr' := (MCFamily.isRealization_iff _ _).mp ((MCFamily.mem_realizations_iff _ _).mp hr)
  have hT : r .T' = .t := hr' .T'
  have hF : r .F' = .f := hr' .F'
  have hY : r .Y = .t ∨ r .Y = .f := hr' .Y
  rw [reachProb_of_notMem_target _ (by simp), MCFamily.induce_chain_apply, tsum_exState_map]
  simp only [exampleFamily_trans_s1_apply, zero_mul, zero_add, hT, hF,
    example_reachProb_t, example_reachProb_f hr, mul_one, mul_zero, add_zero]
  rcases hY with hYt | hYf
  · simp only [hYt, ↓reduceIte, example_reachProb_t, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [hYf, reduceCtorEq, ↓reduceIte, example_reachProb_f hr, mul_zero, zero_add]

private lemma example_reachProb_s2 {r : ExParam → ExState} (hr : r ∈ exampleFamily.realizations) :
    reachProb (exampleFamily.induce r) {ExState.t} .s2 =
      if r .Y = .t then ENNReal.ofReal (2 / 5) else ENNReal.ofReal (1 / 5) := by
  have hr' := (MCFamily.isRealization_iff _ _).mp ((MCFamily.mem_realizations_iff _ _).mp hr)
  have hT : r .T' = .t := hr' .T'
  have hF : r .F' = .f := hr' .F'
  have hY : r .Y = .t ∨ r .Y = .f := hr' .Y
  rw [reachProb_of_notMem_target _ (by simp), MCFamily.induce_chain_apply, tsum_exState_map]
  simp only [exampleFamily_trans_s2_apply, zero_mul, zero_add, hT, hF,
    example_reachProb_t, example_reachProb_f hr, mul_one, mul_zero, add_zero]
  rcases hY with hYt | hYf
  · simp only [hYt, ↓reduceIte, example_reachProb_t, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [hYf, reduceCtorEq, ↓reduceIte, example_reachProb_f hr, mul_zero, zero_add]

private lemma example_reachProb_s0 (r : ExParam → ExState) :
    reachProb (exampleFamily.induce r) {ExState.t} .s0 =
      reachProb (exampleFamily.induce r) {ExState.t} (r .X) := by
  rw [reachProb_of_notMem_target _ (by simp), MCFamily.induce_chain_apply,
    exampleFamily_trans_s0, PMF.pure_map]
  rw [tsum_eq_single (r .X) (fun s hs => by simp [PMF.pure_apply, hs])]
  simp

theorem exR0_mem : exR0 ∈ exampleFamily.realizations := by
  rw [exampleFamily_realizations_eq]; simp

theorem exR1_mem : exR1 ∈ exampleFamily.realizations := by
  rw [exampleFamily_realizations_eq]; simp

theorem exR2_mem : exR2 ∈ exampleFamily.realizations := by
  rw [exampleFamily_realizations_eq]; simp

theorem exR3_mem : exR3 ∈ exampleFamily.realizations := by
  rw [exampleFamily_realizations_eq]; simp

/-- Exact initial reachability probabilities for the 4 family members (`main.tex:531, 534`):
`r₀ ↦ 0.8`, `r₁ ↦ 0.6`, `r₂ ↦ 0.4`, `r₃ ↦ 0.2`. -/
theorem example_reachProbReal_r0 :
    reachProbReal (exampleFamily.induce exR0) {ExState.t} .s0 = 4 / 5 := by
  rw [reachProbReal_eq_toReal, example_reachProb_s0]
  simp [exR0, example_reachProb_s1 exR0_mem, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 5)]

theorem example_reachProbReal_r1 :
    reachProbReal (exampleFamily.induce exR1) {ExState.t} .s0 = 3 / 5 := by
  rw [reachProbReal_eq_toReal, example_reachProb_s0]
  simp [exR1, example_reachProb_s1 exR1_mem, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 5)]

theorem example_reachProbReal_r2 :
    reachProbReal (exampleFamily.induce exR2) {ExState.t} .s0 = 2 / 5 := by
  rw [reachProbReal_eq_toReal, example_reachProb_s0]
  simp [exR2, example_reachProb_s2 exR2_mem, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 5)]

theorem example_reachProbReal_r3 :
    reachProbReal (exampleFamily.induce exR3) {ExState.t} .s0 = 1 / 5 := by
  rw [reachProbReal_eq_toReal, example_reachProb_s0]
  simp [exR3, example_reachProb_s2 exR3_mem]

/-- **Figure 3 feasibility characterization (`main.tex:531`)**:
only realization `r₃` satisfies `φ ≡ ℙ_{≤ 0.3}[♢{t}]`. -/
theorem example_unique_solution {r : ExParam → ExState} (hr : r ∈ exampleFamily.realizations) :
    (exampleFamily.induce r).Satisfies examplePhi ↔ r = exR3 := by
  rw [exampleFamily_realizations_eq] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · constructor
    · intro h
      rw [MC.satisfies_iff, MCFamily.induce_init, examplePhi, MC.satisfiesAt_safety_iff] at h
      change reachProbReal (exampleFamily.induce exR0) {ExState.t} .s0 ≤ 3 / 10 at h
      linarith [example_reachProbReal_r0]
    · intro h; have := congrFun h .X; simp [exR0, exR3] at this
  · constructor
    · intro h
      rw [MC.satisfies_iff, MCFamily.induce_init, examplePhi, MC.satisfiesAt_safety_iff] at h
      change reachProbReal (exampleFamily.induce exR1) {ExState.t} .s0 ≤ 3 / 10 at h
      linarith [example_reachProbReal_r1]
    · intro h; have := congrFun h .X; simp [exR1, exR3] at this
  · constructor
    · intro h
      rw [MC.satisfies_iff, MCFamily.induce_init, examplePhi, MC.satisfiesAt_safety_iff] at h
      change reachProbReal (exampleFamily.induce exR2) {ExState.t} .s0 ≤ 3 / 10 at h
      linarith [example_reachProbReal_r2]
    · intro h; have := congrFun h .Y; simp [exR2, exR3] at this
  · constructor
    · intro _; rfl
    · intro _
      rw [MC.satisfies_iff, MCFamily.induce_init, examplePhi, MC.satisfiesAt_safety_iff]
      change reachProbReal (exampleFamily.induce exR3) {ExState.t} .s0 ≤ 3 / 10
      linarith [example_reachProbReal_r3]

/-- **Exact quotient-MDP lower bounds of Example 1 (`main.tex:616`)**:
`lb = [s₀ ↦ 0.2, s₁ ↦ 0.6, s₂ ↦ 0.2, t ↦ 1, f ↦ 0]`. -/
theorem example_quotientLB_eq (hR : exampleFamily.realizations.Nonempty := ⟨exR0, exR0_mem⟩) :
    (quotientLB exampleFamily exampleFamily.realizations hR {ExState.t} .s0 : ℝ) = 1 / 5 ∧
    (quotientLB exampleFamily exampleFamily.realizations hR {ExState.t} .s1 : ℝ) = 3 / 5 ∧
    (quotientLB exampleFamily exampleFamily.realizations hR {ExState.t} .s2 : ℝ) = 1 / 5 ∧
    (quotientLB exampleFamily exampleFamily.realizations hR {ExState.t} .t : ℝ) = 1 ∧
    (quotientLB exampleFamily exampleFamily.realizations hR {ExState.t} .f : ℝ) = 0 := by
  set M := exampleFamily.quotientMDP exampleFamily.realizations
  have hx_t : mdpMinReachProb M {ExState.t} .t = 1 :=
    mdpMinReachProb_of_mem M (Set.mem_singleton _)
  have hx_f : mdpMinReachProb M {ExState.t} .f = 0 := by
    have hle := (quotientBounds_sound exampleFamily _ hR {ExState.t} exR0_mem .f).1
    rw [quotientLB_val, reachProbReal_eq_toReal, example_reachProb_f exR0_mem,
      ENNReal.toReal_zero] at hle
    have h0 : (mdpMinReachProb M {ExState.t} .f).toReal = 0 :=
      le_antisymm hle ENNReal.toReal_nonneg
    have _ : Nonempty exampleFamily.realizations := hR.to_subtype
    exact (ENNReal.toReal_eq_zero_iff (mdpMinReachProb M {ExState.t} .f)).mp h0 |>.resolve_right
      (mdpMinReachProb_ne_top M {ExState.t} .f)
  have hx_s1 : mdpMinReachProb M {ExState.t} .s1 = ENNReal.ofReal (3 / 5) := by
    apply le_antisymm
    · rw [mdpMinReachProb_of_notMem M (by simp)]
      have hle := iInf_le (fun r : exampleFamily.realizations =>
        ∑' u, M.step .s1 r u * mdpMinReachProb M {ExState.t} u) ⟨exR1, exR1_mem⟩
      refine hle.trans_eq ?_
      rw [MCFamily.quotientMDP_step, tsum_exState_map]
      simp [exampleFamily_trans_s1_apply, exR1, hx_t, hx_f]
    · rw [mdpMinReachProb_of_notMem M (by simp)]
      refine le_iInf fun ⟨r, hr⟩ => ?_
      have hr' := (MCFamily.isRealization_iff _ _).mp ((MCFamily.mem_realizations_iff _ _).mp hr)
      have hT : r .T' = .t := hr' .T'
      have hF : r .F' = .f := hr' .F'
      rw [MCFamily.quotientMDP_step, tsum_exState_map]
      simp only [exampleFamily_trans_s1_apply, zero_mul, zero_add, hT, hF,
        hx_t, hx_f, mul_one, mul_zero, add_zero]
      exact le_add_self
  have hx_s2 : mdpMinReachProb M {ExState.t} .s2 = ENNReal.ofReal (1 / 5) := by
    apply le_antisymm
    · rw [mdpMinReachProb_of_notMem M (by simp)]
      have hle := iInf_le (fun r : exampleFamily.realizations =>
        ∑' u, M.step .s2 r u * mdpMinReachProb M {ExState.t} u) ⟨exR3, exR3_mem⟩
      refine hle.trans_eq ?_
      rw [MCFamily.quotientMDP_step, tsum_exState_map]
      simp [exampleFamily_trans_s2_apply, exR3, hx_t, hx_f]
    · rw [mdpMinReachProb_of_notMem M (by simp)]
      refine le_iInf fun ⟨r, hr⟩ => ?_
      have hr' := (MCFamily.isRealization_iff _ _).mp ((MCFamily.mem_realizations_iff _ _).mp hr)
      have hT : r .T' = .t := hr' .T'
      have hF : r .F' = .f := hr' .F'
      rw [MCFamily.quotientMDP_step, tsum_exState_map]
      simp only [exampleFamily_trans_s2_apply, zero_mul, zero_add, hT, hF,
        hx_t, hx_f, mul_one, mul_zero, add_zero]
      exact le_add_self
  have hx_s0 : mdpMinReachProb M {ExState.t} .s0 = ENNReal.ofReal (1 / 5) := by
    apply le_antisymm
    · rw [mdpMinReachProb_of_notMem M (by simp)]
      have hle := iInf_le (fun r : exampleFamily.realizations =>
        ∑' u, M.step .s0 r u * mdpMinReachProb M {ExState.t} u) ⟨exR3, exR3_mem⟩
      refine hle.trans_eq ?_
      rw [MCFamily.quotientMDP_step, tsum_exState_map]
      simp [exampleFamily_trans_s0, exR3, hx_s2]
    · rw [mdpMinReachProb_of_notMem M (by simp)]
      refine le_iInf fun ⟨r, hr⟩ => ?_
      have hr' := (MCFamily.isRealization_iff _ _).mp ((MCFamily.mem_realizations_iff _ _).mp hr)
      have hX : r .X = .s1 ∨ r .X = .s2 := hr' .X
      rw [MCFamily.quotientMDP_step, tsum_exState_map]
      simp only [exampleFamily_trans_s0, PMF.pure_apply_self, one_mul,
        show PMF.pure ExParam.X .Y = 0 by simp, show PMF.pure ExParam.X .T' = 0 by simp,
        show PMF.pure ExParam.X .F' = 0 by simp, zero_mul, add_zero]
      rcases hX with hX | hX
      · rw [hX, hx_s1]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [hX, hx_s2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [quotientLB_val]
    exact (congrArg ENNReal.toReal hx_s0).trans (ENNReal.toReal_ofReal (by norm_num))
  · rw [quotientLB_val]
    exact (congrArg ENNReal.toReal hx_s1).trans (ENNReal.toReal_ofReal (by norm_num))
  · rw [quotientLB_val]
    exact (congrArg ENNReal.toReal hx_s2).trans (ENNReal.toReal_ofReal (by norm_num))
  · rw [quotientLB_val]
    exact (congrArg ENNReal.toReal hx_t).trans ENNReal.toReal_one
  · rw [quotientLB_val]
    exact (congrArg ENNReal.toReal hx_f).trans ENNReal.toReal_zero

/-- **Example 1, Step 0 (`main.tex:620-621`)**:
with `γ = lb` and `C^{(0)} = ∅`, `ℙ[D^{(0)}, s₀ ⊨ ♢(T ∪ {s_⊤})] = 0.2 ≤ 0.3`, so `∅` is not a CE. -/
theorem example1_step0_not_ce (hR : exampleFamily.realizations.Nonempty := ⟨exR0, exR0_mem⟩) :
    let γ := quotientLB exampleFamily exampleFamily.realizations hR {ExState.t}
    reachProbReal ((exampleFamily.induce exR0).reroute ∅ γ)
        (RerouteState.targetSet {ExState.t}) (.state .s0) = 1 / 5 ∧
      ¬ (exampleFamily.induce exR0).IsRerouteCounterexample ∅ γ examplePhi := by
  dsimp only
  set γ := quotientLB exampleFamily exampleFamily.realizations hR {ExState.t}
  have hlb := example_quotientLB_eq hR
  have hval : reachProbReal ((exampleFamily.induce exR0).reroute ∅ γ)
      (RerouteState.targetSet {ExState.t}) (.state .s0) = 1 / 5 := by
    rw [reroute_reachProbReal_of_notMem _ γ (by simp) (Set.notMem_empty _)]
    exact hlb.1
  refine ⟨hval, ?_⟩
  rw [examplePhi, MC.isRerouteCounterexample_safety_iff, MCFamily.induce_init]
  change ¬ ((3 / 10 : ℝ) < reachProbReal ((exampleFamily.induce exR0).reroute ∅ γ)
    (RerouteState.targetSet {ExState.t}) (.state .s0))
  linarith

/-- **Example 1, Step 1 (`main.tex:622-625, 551-553`)**:
expanding `C^{(1)} = {s₀}` with `γ = lb` yields `ℙ[D^{(1)}, s₀ ⊨ ♢(T ∪ {s_⊤})] = 0.6 > 0.3`,
certifying `{s₀}` as a CE with conflict `{X}` and generalization `{r₀, r₁}`. -/
theorem example1_step1_is_ce (hR : exampleFamily.realizations.Nonempty := ⟨exR0, exR0_mem⟩) :
    let γ := quotientLB exampleFamily exampleFamily.realizations hR {ExState.t}
    reachProbReal ((exampleFamily.induce exR0).reroute {.s0} γ)
        (RerouteState.targetSet {ExState.t}) (.state .s0) = 3 / 5 ∧
      (exampleFamily.induce exR0).IsRerouteCounterexample {.s0} γ examplePhi ∧
      exampleFamily.conflict {.s0} = {.X} ∧
      exampleFamily.generalize exR0 {.X} = {exR0, exR1} := by
  dsimp only
  set γ := quotientLB exampleFamily exampleFamily.realizations hR {ExState.t}
  have hlb := example_quotientLB_eq hR
  have hval : reachProbReal ((exampleFamily.induce exR0).reroute {.s0} γ)
      (RerouteState.targetSet {ExState.t}) (.state .s0) = 3 / 5 := by
    rw [reachProbReal_eq_toReal,
      reroute_reachProb_of_mem_expanded _ γ (by simp) (Set.mem_singleton _)]
    have hstep : (exampleFamily.induce exR0).chain .s0 = PMF.pure .s1 := by
      simp [MCFamily.induce_chain_apply, exampleFamily_trans_s0, exR0, PMF.pure_map]
    rw [hstep, tsum_eq_single ExState.s1 (fun s hs => by simp [PMF.pure_apply, hs])]
    simp only [PMF.pure_apply_self, one_mul]
    rw [reroute_reachProb_of_notMem _ γ (by simp) (by simp)]
    rw [ENNReal.toReal_ofReal (γ .s1).2.1]
    exact hlb.2.1
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [examplePhi, MC.isRerouteCounterexample_safety_iff, MCFamily.induce_init]
    change (3 / 10 : ℝ) < reachProbReal ((exampleFamily.induce exR0).reroute {.s0} γ)
      (RerouteState.targetSet {ExState.t}) (.state .s0)
    linarith
  · ext k
    rw [MCFamily.mem_conflict_iff]
    simp [exampleFamily]
  · ext r
    rw [MCFamily.mem_generalize_iff, exampleFamily_realizations_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), h⟩
      · left; rfl
      · right; rfl
      · exfalso; have := h .X rfl; simp [exR0, exR2] at this
      · exfalso; have := h .X rfl; simp [exR0, exR3] at this
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun k hk => by rw [hk]⟩
      · exact ⟨Or.inr (Or.inl rfl), fun k hk => by rw [hk]; rfl⟩

/-- **Algorithm 1 on Example 1 (`main.tex:624, 634-658`)**:
running `greedyCE` on `r₀`, `φ = ℙ_{≤ 0.3}[♢{t}]`, and `γ = lb` returns conflict `{X}` in 1 step. -/
theorem example1_greedyCE_eq_X (hR : exampleFamily.realizations.Nonempty := ⟨exR0, exR0_mem⟩) :
    let γ := quotientLB exampleFamily exampleFamily.realizations hR {ExState.t}
    greedyCE exampleFamily exR0 examplePhi γ = {.X} ∧
      greedyCEExpansions exampleFamily exR0 examplePhi γ = 1 := by
  dsimp only
  set γ := quotientLB exampleFamily exampleFamily.realizations hR {ExState.t}
  have hstep0 := (example1_step0_not_ce hR).2
  have hstep1 := (example1_step1_is_ce hR).2.1
  have hC0 : allowedReachable exampleFamily exR0 ((∅ : Finset ExParam) : Set ExParam) = ∅ := by
    ext s
    rw [mem_allowedReachable_iff]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hinit, _⟩
    rw [isAllowed_iff] at hinit
    have hX : ExParam.X ∈ (exampleFamily.trans .s0).support := by
      simp [exampleFamily_trans_s0]
    exact Finset.notMem_empty _ (hinit hX)
  have hH0 : horizon exampleFamily exR0 ((∅ : Finset ExParam) : Set ExParam) = {.s0} := by
    ext s
    rw [mem_horizon_iff]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl | ⟨u, hu, _⟩⟩
      · rfl
      · rw [hC0] at hu; exact hu.elim
    · rintro rfl
      refine ⟨fun h => ?_, Or.inl rfl⟩
      rw [isAllowed_iff] at h
      have hX : ExParam.X ∈ (exampleFamily.trans .s0).support := by
        simp [exampleFamily_trans_s0]
      exact Finset.notMem_empty _ (h hX)
  have hC1 : allowedReachable exampleFamily exR0 (({ExParam.X} : Finset ExParam) : Set ExParam) =
      {.s0} := by
    ext s
    rw [mem_allowedReachable_iff]
    simp only [Set.mem_singleton_iff]
    have hinit : IsAllowed exampleFamily (({ExParam.X} : Finset ExParam) : Set ExParam) .s0 := by
      rw [isAllowed_iff]
      intro k hk
      rw [exampleFamily_trans_s0, PMF.support_pure, Set.mem_singleton_iff] at hk
      subst hk
      simp
    have hnot1 :
        ¬ IsAllowed exampleFamily (({ExParam.X} : Finset ExParam) : Set ExParam) .s1 := by
      intro hall
      rw [isAllowed_iff] at hall
      have hT : ExParam.T' ∈ (exampleFamily.trans .s1).support := by
        rw [PMF.mem_support_iff]
        simp [exampleFamily_trans_s1_apply]
      have := hall hT
      simp at this
    have hstep0' : (exampleFamily.induce exR0).chain .s0 = PMF.pure .s1 := by
      simp [MCFamily.induce_chain_apply, exampleFamily_trans_s0, exR0, PMF.pure_map]
    constructor
    · rintro ⟨_, hpath⟩
      have hu_or : ∀ a, Relation.ReflTransGen
          (fun x y => (exampleFamily.induce exR0).chain x y ≠ 0 ∧
            IsAllowed exampleFamily (({ExParam.X} : Finset ExParam) : Set ExParam) y) .s0 a →
          a = .s0 := by
        intro a ha
        induction ha with
        | refl => rfl
        | @tail _ c _ hst iha =>
          subst iha
          rw [hstep0', PMF.pure_apply] at hst
          have hbe : c = ExState.s1 := by
            by_contra hne
            exact hst.1 (by simp [hne])
          exact (hnot1 (hbe ▸ hst.2)).elim
      exact hu_or s hpath
    · rintro rfl
      exact ⟨hinit, Relation.ReflTransGen.refl⟩
  have haux1 : greedyCEAux exampleFamily exR0 examplePhi γ {.X} = ({.X}, 0) :=
    greedyCEAux_of_isRerouteCE exampleFamily exR0 examplePhi γ {.X} (by rwa [hC1])
  have hH0ne : (horizon exampleFamily exR0 ((∅ : Finset ExParam) : Set ExParam)).Nonempty := by
    rw [hH0]; exact Set.singleton_nonempty _
  have haux0 : greedyCEAux exampleFamily exR0 examplePhi γ ∅ = ({.X}, 1) := by
    rw [greedyCEAux_step exampleFamily exR0 examplePhi γ ∅ (by rwa [hC0]) hH0ne]
    have hsbar : chooseToExpand exampleFamily ∅ _ hH0ne = .s0 := by
      have hm : chooseToExpand exampleFamily ∅ _ hH0ne ∈ ({ExState.s0} : Set ExState) := by
        simpa only [← hH0] using chooseToExpand_mem exampleFamily ∅ _ hH0ne
      exact hm
    have hsupp : supportFinset exampleFamily .s0 = {.X} := by
      ext k
      rw [mem_supportFinset_iff]
      simp [exampleFamily_trans_s0]
    simp only [hsbar, hsupp, Finset.empty_union, haux1]
  rw [greedyCE_eq_aux_fst, greedyCEExpansions_eq_aux_snd, haux0]
  exact ⟨rfl, rfl⟩

/-- **Naive CEGIS on Figure 3 (`main.tex:535-538, 617`)**:
without bounds (sub-MC Def. 4), `C = {s₀, s₁, t}` is a CE for `r₀` with probability `0.8` and
nontrivial conflict `{X, Y}` generalizing only to `{r₀}`, whereas `{s₀}` is not a sub-MC CE. -/
theorem example_naive_subMC_ce :
    (exampleFamily.induce exR0).IsSubMCCounterexample {.s0, .s1, .t}
      ⟨3 / 10, by norm_num, by norm_num⟩ {ExState.t} ∧
    ¬ (exampleFamily.induce exR0).IsSubMCCounterexample {.s0}
      ⟨3 / 10, by norm_num, by norm_num⟩ {ExState.t} ∧
    exampleFamily.generalize exR0 (exampleFamily.conflict {.s0, .s1, .t}) = {exR0} := by
  let C : Set ExState := {.s0, .s1, .t}
  have hTcap : ({ExState.t} : Set ExState) ∩ (C ∪ {ExState.s0}) = {ExState.t} := by
    ext s; simp [C]
  have hp_t :
      reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) (some .t) = 1 :=
    reachProb_of_mem_target _ ⟨.t, rfl, rfl⟩
  have hp_f :
      reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) (some .f) = 0 := by
    rw [reachProb_of_notMem_target _ (by simp), MC.subMC_chain_some_of_notMem _ (by simp [C])]
    rw [tsum_eq_single none (fun o ho => by simp [PMF.pure_apply, ho])]
    simp only [PMF.pure_apply_self, one_mul, subMC_reachProb_none]
  have hp_s1 :
      reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) (some .s1) =
        ENNReal.ofReal (4 / 5) := by
    rw [reachProb_of_notMem_target _ (by simp), MC.subMC_chain_some_of_mem _ (by simp [C])]
    rw [MCFamily.induce_chain_apply, PMF.map_comp]
    have hsum : ∑' o : Option ExState,
        ((exampleFamily.trans .s1).map (some ∘ exR0)) o *
          reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) o =
        ∑' k : ExParam, exampleFamily.trans .s1 k *
          reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t})
            (some (exR0 k)) := by
      classical
      have h1 : ∀ o : Option ExState,
          ((exampleFamily.trans .s1).map (some ∘ exR0)) o *
            reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) o =
          ∑' k : ExParam, if o = some (exR0 k) then
            exampleFamily.trans .s1 k *
              reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) o
          else 0 := by
        intro o
        rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun k => by
          by_cases ho : o = some (exR0 k) <;> simp [ho]
      simp_rw [h1]
      rw [tsum_comm]
      refine tsum_congr fun k => ?_
      rw [tsum_eq_single (some (exR0 k)) (fun o ho => by simp [ho])]
      simp
    rw [hsum, tsum_fintype]
    have hfin : (Finset.univ : Finset ExParam) = {.X, .Y, .T', .F'} := by
      ext k; cases k <;> simp
    rw [hfin]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true,
      exampleFamily_trans_s1_apply, exR0, zero_mul, zero_add, hp_t, hp_f, mul_one, mul_zero,
      add_zero]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hp_s0 :
      reachProb ((exampleFamily.induce exR0).subMC C) (some '' {ExState.t}) (some .s0) =
        ENNReal.ofReal (4 / 5) := by
    rw [reachProb_of_notMem_target _ (by simp), MC.subMC_chain_some_of_mem _ (by simp [C])]
    have hstep : ((exampleFamily.induce exR0).chain .s0).map some = PMF.pure (some .s1) := by
      simp [MCFamily.induce_chain_apply, exampleFamily_trans_s0, exR0, PMF.pure_map]
    rw [hstep, tsum_eq_single (some .s1) (fun o ho => by simp [PMF.pure_apply, ho])]
    simp only [PMF.pure_apply_self, one_mul, hp_s1]
  refine ⟨?_, ?_, ?_⟩
  · rw [MC.isSubMCCounterexample_iff, MCFamily.induce_init]
    change (3 / 10 : ℝ) < reachProbReal ((exampleFamily.induce exR0).subMC C)
      (some '' ({ExState.t} ∩ (C ∪ {ExState.s0}))) (some .s0)
    rw [hTcap, reachProbReal_eq_toReal, hp_s0, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · rw [MC.isSubMCCounterexample_iff, MCFamily.induce_init]
    have hemp : ({ExState.t} : Set ExState) ∩ ({ExState.s0} ∪ {ExState.s0}) = ∅ := by
      ext s; simp
    change ¬ ((3 / 10 : ℝ) < reachProbReal ((exampleFamily.induce exR0).subMC {.s0})
      (some '' ({ExState.t} ∩ ({ExState.s0} ∪ {ExState.s0}))) (some .s0))
    rw [hemp, Set.image_empty, reachProbReal_eq_toReal]
    have h0 : reachProb ((exampleFamily.induce exR0).subMC {.s0}) ∅ (some .s0) = 0 :=
      reachProb_of_closed_disjoint _ (A := Set.univ) (fun _ _ _ _ => trivial)
        (Set.disjoint_empty _) trivial
    rw [h0, ENNReal.toReal_zero]
    norm_num
  · ext r
    rw [MCFamily.mem_generalize_iff, exampleFamily_realizations_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hX : ExParam.X ∈ exampleFamily.conflict C :=
      (MCFamily.mem_conflict_iff _ _ _).mpr ⟨.s0, by simp [C], by simp [exampleFamily_trans_s0]⟩
    have hY : ExParam.Y ∈ exampleFamily.conflict C :=
      (MCFamily.mem_conflict_iff _ _ _).mpr ⟨.s1, by simp [C], by
        rw [PMF.mem_support_iff]; simp [exampleFamily_trans_s1_apply]⟩
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl), h⟩
      · rfl
      · exfalso; have := h .Y hY; simp [exR0, exR1] at this
      · exfalso; have := h .X hX; simp [exR0, exR2] at this
      · exfalso; have := h .X hX; simp [exR0, exR3] at this
    · rintro rfl
      exact ⟨Or.inl rfl, fun _ _ => rfl⟩

/-! ### Figure 2 (`fig:expansion`, `main.tex:497-501`): smaller CE ≠ smaller conflict -/

/-- **Figure 2 separation (`main.tex:497-501`)**:
an inclusion-minimal counterexample `C₁` with strictly fewer states than an inclusion-minimal
counterexample `C₂` can still induce a strictly larger conflict `|K_{C₂}| < |K_{C₁}|` (hence a
strictly smaller generalization). -/
theorem smaller_ce_larger_conflict_example :
    ∃ (F : MCFamily (Fin 5) (Fin 5)) (r : Fin 5 → Fin 5)
      (C₁ C₂ : Finset (Fin 5)) (K₁ K₂ : Finset (Fin 5))
      (lam : unitInterval) (T : Set (Fin 5)),
      r ∈ F.realizations ∧
      (F.induce r).IsSubMCCounterexample (C₁ : Set (Fin 5)) lam T ∧
      (∀ s ∈ C₁, ¬ (F.induce r).IsSubMCCounterexample ((C₁.erase s : Finset (Fin 5)) : Set (Fin 5))
        lam T) ∧
      (F.induce r).IsSubMCCounterexample (C₂ : Set (Fin 5)) lam T ∧
      (∀ s ∈ C₂, ¬ (F.induce r).IsSubMCCounterexample ((C₂.erase s : Finset (Fin 5)) : Set (Fin 5))
        lam T) ∧
      C₁.card < C₂.card ∧
      (K₁ : Set (Fin 5)) = F.conflict (C₁ : Set (Fin 5)) ∧
      (K₂ : Set (Fin 5)) = F.conflict (C₂ : Set (Fin 5)) ∧
      K₂.card < K₁.card := by
  classical
  -- States: `0 = s₀, 1 = s₁, 2 = s₂, 3 = s₃, 4 = t`, target `T = {4}`, threshold `λ = 1/3`.
  -- Two disjoint paths from `s₀`: short path `C₁ = {0, 3, 4}` (prob `3/8 > 1/3`, conflict all 5
  -- params) vs. longer path `C₂ = {0, 1, 2, 4}` (prob `1/2 > 1/3`, conflict `{0, 1, 2, 3}`).
  let p0 : PMF (Fin 5) :=
    PMF.ofFintype (fun k : Fin 5 =>
      if k = 0 ∨ k = 1 then ENNReal.ofReal (1 / 2) else 0)
      (by
        rw [Fin.sum_univ_five]
        simp only [Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, add_zero]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
  let p3 : PMF (Fin 5) :=
    PMF.ofFintype (fun k : Fin 5 =>
      if k = 3 then ENNReal.ofReal (1 / 2)
      else if k = 2 ∨ k = 4 then ENNReal.ofReal (1 / 4)
      else 0)
      (by
        rw [Fin.sum_univ_five]
        simp only [Fin.reduceEq, or_self, or_false, or_true, ↓reduceIte, zero_add]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num)
  let F : MCFamily (Fin 5) (Fin 5) :=
    { init := 0
      domain := fun _ => Set.univ
      trans := fun s =>
        if s = 0 then p0
        else if s = 1 then PMF.pure 2
        else if s = 2 then PMF.pure 3
        else if s = 3 then p3
        else PMF.pure 0 }
  let r : Fin 5 → Fin 5 := fun k =>
    if k = 0 then 1
    else if k = 1 then 3
    else if k = 2 then 2
    else 4
  let C₁ : Finset (Fin 5) := {0, 3, 4}
  let C₂ : Finset (Fin 5) := {0, 1, 2, 4}
  let K₁ : Finset (Fin 5) := Finset.univ
  let K₂ : Finset (Fin 5) := {0, 1, 2, 3}
  let lam : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let T : Set (Fin 5) := {4}
  have hr : r ∈ F.realizations := by
    rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff]
    intro k; simp [F]
  have hmap_some : ∀ s x : Fin 5,
      ((F.induce r).chain s).map some (some x) = (F.induce r).chain s x := by
    intro s x
    rw [PMF.map_apply, tsum_eq_single x (fun y hy => by simp [hy.symm])]
    simp
  have hstep0 : (F.induce r).chain 0 1 = ENNReal.ofReal (1 / 2) ∧
      (F.induce r).chain 0 3 = ENNReal.ofReal (1 / 2) ∧
      ∀ s : Fin 5, s ≠ 1 → s ≠ 3 → (F.induce r).chain 0 s = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [MCFamily.induce_chain_apply, PMF.map_apply, tsum_fintype, Fin.sum_univ_five]
      simp [F, r, p0]
    · rw [MCFamily.induce_chain_apply, PMF.map_apply, tsum_fintype, Fin.sum_univ_five]
      simp [F, r, p0]
    · intro s hs1 hs3
      rw [MCFamily.induce_chain_apply, PMF.map_apply, tsum_fintype, Fin.sum_univ_five]
      fin_cases s <;> simp_all [F, r, p0]
  have hstep1 : (F.induce r).chain 1 = PMF.pure 2 := by
    simp [MCFamily.induce_chain_apply, F, r, PMF.pure_map]
  have hstep2 : (F.induce r).chain 2 = PMF.pure 4 := by
    simp [MCFamily.induce_chain_apply, F, r, PMF.pure_map]
  have hstep3_4 : (F.induce r).chain 3 4 = ENNReal.ofReal (3 / 4) := by
    rw [MCFamily.induce_chain_apply, PMF.map_apply, tsum_fintype, Fin.sum_univ_five]
    simp only [F, r, p3, PMF.ofFintype_apply, Fin.reduceEq, or_true, ↓reduceIte, zero_add]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsub_zero_of_notMem : ∀ (C : Set (Fin 5)) (s : Fin 5), s ∉ C → s ≠ 4 →
      reachProb ((F.induce r).subMC C) (some '' (T ∩ (C ∪ {0}))) (some s) = 0 := by
    intro C s hsC hs4
    have hnotT : some s ∉ some '' (T ∩ (C ∪ {0})) := by
      rintro ⟨x, ⟨hxT, _⟩, hx⟩
      cases hx
      exact hs4 hxT
    rw [reachProb_of_notMem_target _ hnotT, MC.subMC_chain_some_of_notMem _ hsC,
      tsum_eq_single none (fun o ho => by simp [PMF.pure_apply, ho])]
    simp only [PMF.pure_apply_self, one_mul, subMC_reachProb_none]
  have hsub_zero_of_notMem4 : ∀ (C : Set (Fin 5)), (4 : Fin 5) ∉ C →
      reachProb ((F.induce r).subMC C) (some '' (T ∩ (C ∪ {0}))) (some 0) = 0 := by
    intro C h4C
    have hemp : T ∩ (C ∪ {0}) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and, not_or]
      intro hxT
      rw [show x = 4 from hxT]
      exact ⟨h4C, by decide⟩
    rw [hemp, Set.image_empty]
    exact reachProb_of_closed_disjoint _ (A := Set.univ) (fun _ _ _ _ => trivial)
      (Set.disjoint_empty _) trivial
  have hnotCE_of_zero : ∀ (C : Set (Fin 5)),
      reachProb ((F.induce r).subMC C) (some '' (T ∩ (C ∪ {0}))) (some 0) = 0 →
      ¬ (F.induce r).IsSubMCCounterexample C lam T := by
    intro C h0
    rw [MC.isSubMCCounterexample_iff, MCFamily.induce_init]
    change ¬ ((1 / 3 : ℝ) < reachProbReal ((F.induce r).subMC C)
      (some '' (T ∩ (C ∪ {0}))) (some 0))
    rw [reachProbReal_eq_toReal, h0, ENNReal.toReal_zero]
    norm_num
  have hce1 : (F.induce r).IsSubMCCounterexample (C₁ : Set (Fin 5)) lam T := by
    rw [MC.isSubMCCounterexample_iff, MCFamily.induce_init]
    change (1 / 3 : ℝ) < reachProbReal ((F.induce r).subMC (C₁ : Set (Fin 5)))
      (some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0}))) (some 0)
    have h4T : some (4 : Fin 5) ∈ some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0})) :=
      ⟨4, ⟨rfl, Or.inl (by simp [C₁])⟩, rfl⟩
    have h3ge : ENNReal.ofReal (3 / 4) ≤
        reachProb ((F.induce r).subMC (C₁ : Set (Fin 5)))
          (some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0}))) (some 3) := by
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₁])]
      refine le_trans ?_ (le_tsum (fun o => ((F.induce r).chain 3).map some o *
        reachProb ((F.induce r).subMC (C₁ : Set (Fin 5)))
          (some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0}))) o) (some 4))
      rw [reachProb_of_mem_target _ h4T, mul_one, hmap_some, hstep3_4]
    have h0ge : ENNReal.ofReal (3 / 8) ≤
        reachProb ((F.induce r).subMC (C₁ : Set (Fin 5)))
          (some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0}))) (some 0) := by
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₁])]
      refine le_trans ?_ (le_tsum (fun o => ((F.induce r).chain 0).map some o *
        reachProb ((F.induce r).subMC (C₁ : Set (Fin 5)))
          (some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0}))) o) (some 3))
      rw [hmap_some, hstep0.2.1]
      calc ENNReal.ofReal (3 / 8)
          = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (3 / 4) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal (1 / 2) * _ := by gcongr
    rw [reachProbReal_eq_toReal]
    have hreal : (3 / 8 : ℝ) ≤ (reachProb ((F.induce r).subMC (C₁ : Set (Fin 5)))
        (some '' (T ∩ ((C₁ : Set (Fin 5)) ∪ {0}))) (some 0)).toReal := by
      rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      exact ENNReal.toReal_mono (reachProb_ne_top _ _ _) h0ge
    linarith
  have hmin1 : ∀ s ∈ C₁,
      ¬ (F.induce r).IsSubMCCounterexample ((C₁.erase s : Finset (Fin 5)) : Set (Fin 5)) lam T := by
    intro s hs
    have hs' : s = 0 ∨ s = 3 ∨ s = 4 := by simpa [C₁] using hs
    rcases hs' with rfl | rfl | rfl
    · exact hnotCE_of_zero _ (hsub_zero_of_notMem _ 0 (by simp) (by decide))
    · apply hnotCE_of_zero
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₁])]
      refine tsum_eq_zero_iff.mpr fun o => ?_
      cases o with
      | none => simp only [subMC_reachProb_none, mul_zero]
      | some x =>
        by_cases hx1 : x = 1
        · subst hx1; rw [hsub_zero_of_notMem _ 1 (by simp [C₁]) (by decide), mul_zero]
        · by_cases hx3 : x = 3
          · subst hx3; rw [hsub_zero_of_notMem _ 3 (by simp) (by decide), mul_zero]
          · rw [hmap_some, hstep0.2.2 x hx1 hx3, zero_mul]
    · exact hnotCE_of_zero _ (hsub_zero_of_notMem4 _ (by simp))
  have hce2 : (F.induce r).IsSubMCCounterexample (C₂ : Set (Fin 5)) lam T := by
    rw [MC.isSubMCCounterexample_iff, MCFamily.induce_init]
    change (1 / 3 : ℝ) < reachProbReal ((F.induce r).subMC (C₂ : Set (Fin 5)))
      (some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0}))) (some 0)
    have h4T : some (4 : Fin 5) ∈ some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0})) :=
      ⟨4, ⟨rfl, Or.inl (by simp [C₂])⟩, rfl⟩
    have h2eq : reachProb ((F.induce r).subMC (C₂ : Set (Fin 5)))
        (some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0}))) (some 2) = 1 := by
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₂]), hstep2, PMF.pure_map,
        tsum_eq_single (some 4) (fun o ho => by simp [PMF.pure_apply, ho])]
      simp only [PMF.pure_apply_self, one_mul, reachProb_of_mem_target _ h4T]
    have h1eq : reachProb ((F.induce r).subMC (C₂ : Set (Fin 5)))
        (some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0}))) (some 1) = 1 := by
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₂]), hstep1, PMF.pure_map,
        tsum_eq_single (some 2) (fun o ho => by simp [PMF.pure_apply, ho])]
      simp only [PMF.pure_apply_self, one_mul, h2eq]
    have h0ge : ENNReal.ofReal (1 / 2) ≤
        reachProb ((F.induce r).subMC (C₂ : Set (Fin 5)))
          (some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0}))) (some 0) := by
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₂])]
      refine le_trans ?_ (le_tsum (fun o => ((F.induce r).chain 0).map some o *
        reachProb ((F.induce r).subMC (C₂ : Set (Fin 5)))
          (some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0}))) o) (some 1))
      rw [h1eq, mul_one, hmap_some, hstep0.1]
    rw [reachProbReal_eq_toReal]
    have hreal : (1 / 2 : ℝ) ≤ (reachProb ((F.induce r).subMC (C₂ : Set (Fin 5)))
        (some '' (T ∩ ((C₂ : Set (Fin 5)) ∪ {0}))) (some 0)).toReal := by
      rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.toReal_mono (reachProb_ne_top _ _ _) h0ge
    linarith
  have hmin2 : ∀ s ∈ C₂,
      ¬ (F.induce r).IsSubMCCounterexample ((C₂.erase s : Finset (Fin 5)) : Set (Fin 5)) lam T := by
    intro s hs
    have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 := by simpa [C₂] using hs
    rcases hs' with rfl | rfl | rfl | rfl
    · exact hnotCE_of_zero _ (hsub_zero_of_notMem _ 0 (by simp) (by decide))
    · apply hnotCE_of_zero
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₂])]
      refine tsum_eq_zero_iff.mpr fun o => ?_
      cases o with
      | none => simp only [subMC_reachProb_none, mul_zero]
      | some x =>
        by_cases hx1 : x = 1
        · subst hx1; rw [hsub_zero_of_notMem _ 1 (by simp) (by decide), mul_zero]
        · by_cases hx3 : x = 3
          · subst hx3; rw [hsub_zero_of_notMem _ 3 (by simp [C₂]) (by decide), mul_zero]
          · rw [hmap_some, hstep0.2.2 x hx1 hx3, zero_mul]
    · apply hnotCE_of_zero
      have hp1 : reachProb ((F.induce r).subMC ((C₂.erase 2 : Finset (Fin 5)) : Set (Fin 5)))
          (some '' (T ∩ (((C₂.erase 2 : Finset (Fin 5)) : Set (Fin 5)) ∪ {0}))) (some 1) = 0 := by
        rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
          MC.subMC_chain_some_of_mem _ (by simp [C₂]), hstep1, PMF.pure_map,
          tsum_eq_single (some 2) (fun o ho => by simp [PMF.pure_apply, ho])]
        simp only [PMF.pure_apply_self, one_mul]
        exact hsub_zero_of_notMem _ 2 (by simp) (by decide)
      rw [reachProb_of_notMem_target _ (by rintro ⟨x, ⟨hxT, _⟩, hx⟩; cases hx; cases hxT),
        MC.subMC_chain_some_of_mem _ (by simp [C₂])]
      refine tsum_eq_zero_iff.mpr fun o => ?_
      cases o with
      | none => simp only [subMC_reachProb_none, mul_zero]
      | some x =>
        by_cases hx1 : x = 1
        · subst hx1; rw [hp1, mul_zero]
        · by_cases hx3 : x = 3
          · subst hx3; rw [hsub_zero_of_notMem _ 3 (by simp [C₂]) (by decide), mul_zero]
          · rw [hmap_some, hstep0.2.2 x hx1 hx3, zero_mul]
    · exact hnotCE_of_zero _ (hsub_zero_of_notMem4 _ (by simp))
  have hK1 : (K₁ : Set (Fin 5)) = F.conflict (C₁ : Set (Fin 5)) := by
    ext k
    simp only [K₁, Finset.coe_univ, Set.mem_univ, true_iff, MCFamily.mem_conflict_iff]
    fin_cases k
    · exact ⟨0, by simp [C₁], by rw [PMF.mem_support_iff]; simp [F, p0]⟩
    · exact ⟨0, by simp [C₁], by rw [PMF.mem_support_iff]; simp [F, p0]⟩
    · exact ⟨3, by simp [C₁], by rw [PMF.mem_support_iff]; simp [F, p3]⟩
    · exact ⟨3, by simp [C₁], by rw [PMF.mem_support_iff]; simp [F, p3]⟩
    · exact ⟨3, by simp [C₁], by rw [PMF.mem_support_iff]; simp [F, p3]⟩
  have hK2 : (K₂ : Set (Fin 5)) = F.conflict (C₂ : Set (Fin 5)) := by
    ext k
    simp only [K₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, MCFamily.mem_conflict_iff]
    fin_cases k
    · exact ⟨fun _ => ⟨0, by simp [C₂], by rw [PMF.mem_support_iff]; simp [F, p0]⟩,
        fun _ => Or.inl rfl⟩
    · exact ⟨fun _ => ⟨0, by simp [C₂], by rw [PMF.mem_support_iff]; simp [F, p0]⟩,
        fun _ => Or.inr (Or.inl rfl)⟩
    · exact ⟨fun _ => ⟨1, by simp [C₂], by simp [F]⟩, fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨fun _ => ⟨2, by simp [C₂], by simp [F]⟩, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
    · constructor
      · rintro (h | h | h | h) <;> cases h
      · rintro ⟨s, hsC, hks⟩
        simp only [C₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hsC
        rcases hsC with rfl | rfl | rfl | rfl <;>
          (rw [PMF.mem_support_iff] at hks; simp [F, p0] at hks)
  exact ⟨F, r, C₁, C₂, K₁, K₂, lam, T, hr, hce1, hmin1, hce2, hmin2, by decide, hK1, hK2,
    by decide⟩

/-! ### Unconditional joint non-vacuity witness for all headline synthesis theorems -/

/-- **Joint non-vacuity witness**: on the concrete 5-state, 4-realization Figure 3 family
(`exampleFamily`), every headline synthesis routine (`hybridSynthesis`, `arSynthesis`,
`cegisLoop` with `smartCEGISOracle`, `optimalMaxSynthesis`, `optimalMinSynthesis`, and
`epsOptimalMaxSynthesis`) terminates with exact verified results on non-degenerate inputs. -/
theorem nonvacuity_all_synthesis_frameworks :
    let R := exampleRealizationFinset
    let hRreal : (R : Set (ExParam → ExState)) ⊆ exampleFamily.realizations :=
      exampleRealizationFinset_coe.le
    let hRne : exampleFamily.realizations.Nonempty := ⟨exR0, exR0_mem⟩
    let Splt := defaultSplitter (ExParam → ExState)
    let O := smartCEGISOracle exampleFamily exampleFamily.realizations Set.Subset.rfl examplePhi
      (quotientBound exampleFamily exampleFamily.realizations hRne examplePhi)
      (validBound_quotientBound exampleFamily exampleFamily.realizations hRne examplePhi)
    let Φ : Unit → ReachProp ExState := fun _ => examplePhi
    (hybridSynthesis exampleFamily R hRreal examplePhi Splt (fun _ => 2)).1 = some exR3 ∧
    (arSynthesis exampleFamily R hRreal examplePhi Splt).1 = some exR3 ∧
    (cegisLoop exampleFamily exampleFamily.realizations examplePhi O R hRreal).1 = some exR3 ∧
    (optimalMaxSynthesis exampleFamily Φ {ExState.t}).1 = some exR3 ∧
    (optimalMinSynthesis exampleFamily Φ {ExState.t}).1 = some exR3 ∧
    epsOptimalMaxSynthesis exampleFamily Φ {ExState.t} (1 / 20) (by norm_num) = some exR3 := by
  dsimp only
  set R := exampleRealizationFinset
  have hRreal : (R : Set (ExParam → ExState)) ⊆ exampleFamily.realizations :=
    exampleRealizationFinset_coe.le
  have hRne : exampleFamily.realizations.Nonempty := ⟨exR0, exR0_mem⟩
  set Splt := defaultSplitter (ExParam → ExState)
  set O := smartCEGISOracle exampleFamily exampleFamily.realizations Set.Subset.rfl examplePhi
    (quotientBound exampleFamily exampleFamily.realizations hRne examplePhi)
    (validBound_quotientBound exampleFamily exampleFamily.realizations hRne examplePhi)
  let Φ : Unit → ReachProp ExState := fun _ => examplePhi
  have hr3_memR : exR3 ∈ R := by simp [R, exampleRealizationFinset]
  have hr3_sat : (exampleFamily.induce exR3).Satisfies examplePhi :=
    (example_unique_solution exR3_mem).mpr rfl
  have hr3_spec : (exampleFamily.induce exR3).SatisfiesSpec Φ :=
    (MC.satisfiesSpec_iff _ _).mpr fun _ => hr3_sat
  have hfeas : exampleFamily.Feasible Φ :=
    (MCFamily.feasible_iff _ _).mpr ⟨exR3, exR3_mem, hr3_spec⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h : (hybridSynthesis exampleFamily R hRreal examplePhi Splt (fun _ => 2)).1 with
    | none =>
      exact (hybridSynthesis_complete exampleFamily R hRreal examplePhi Splt (fun _ => 2)
        h exR3 hr3_memR hr3_sat).elim
    | some r =>
      have ⟨hrR, hrsat⟩ :=
        hybridSynthesis_sound exampleFamily R hRreal examplePhi Splt (fun _ => 2) h
      have heq := (example_unique_solution (hRreal hrR)).mp hrsat
      rw [heq]
  · cases h : (arSynthesis exampleFamily R hRreal examplePhi Splt).1 with
    | none =>
      exact ((ar_worst_case_bound exampleFamily R hRreal examplePhi Splt).2.1
        h exR3 hr3_memR hr3_sat).elim
    | some r =>
      have ⟨hrR, hrsat⟩ := (ar_worst_case_bound exampleFamily R hRreal examplePhi Splt).1 r h
      have heq := (example_unique_solution (hRreal hrR)).mp hrsat
      rw [heq]
  · cases h : (cegisLoop exampleFamily exampleFamily.realizations examplePhi O R hRreal).1 with
    | none =>
      exact (cegisLoop_complete exampleFamily exampleFamily.realizations examplePhi O R hRreal
        h exR3 hr3_memR hr3_sat).elim
    | some r =>
      have ⟨hrR, hrsat⟩ :=
        cegisLoop_sound exampleFamily exampleFamily.realizations examplePhi O R hRreal h
      have heq := (example_unique_solution (hRreal hrR)).mp hrsat
      rw [heq]
  · cases h : (optimalMaxSynthesis exampleFamily Φ {ExState.t}).1 with
    | none =>
      exact ((optimalMaxSynthesis_complete exampleFamily Φ {ExState.t}).mp h hfeas).elim
    | some r =>
      have hsol := optimalMaxSynthesis_sound exampleFamily Φ {ExState.t} h
      rw [MCFamily.isMaximalSolution_iff] at hsol
      have heq := (example_unique_solution hsol.1).mp ((MC.satisfiesSpec_iff _ _).mp hsol.2.1 ())
      rw [heq]
  · cases h : (optimalMinSynthesis exampleFamily Φ {ExState.t}).1 with
    | none =>
      exact ((optimalMinSynthesis_complete exampleFamily Φ {ExState.t}).mp h hfeas).elim
    | some r =>
      have hsol := optimalMinSynthesis_sound exampleFamily Φ {ExState.t} h
      rw [MCFamily.isMinimalSolution_iff] at hsol
      have heq := (example_unique_solution hsol.1).mp ((MC.satisfiesSpec_iff _ _).mp hsol.2.1 ())
      rw [heq]
  · cases h : epsOptimalMaxSynthesis exampleFamily Φ {ExState.t} (1 / 20) (by norm_num) with
    | none =>
      exact ((epsOptimalMaxSynthesis_complete exampleFamily Φ {ExState.t} (1 / 20)
        (by norm_num)).mp h hfeas).elim
    | some r =>
      have hsol :=
        epsOptimalMaxSynthesis_sound exampleFamily Φ {ExState.t} (1 / 20) (by norm_num) h
      have heq := (example_unique_solution hsol.1).mp ((MC.satisfiesSpec_iff _ _).mp hsol.2.1 ())
      rw [heq]

end Papers.arxiv_2101_12683
