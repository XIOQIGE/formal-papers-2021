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

public import Papers.arxiv_2101_12683.Reachability

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# Sub-MC Counterexamples, Conflicts, and Rerouting Soundness

This module formalizes the mathematical properties of sub-MC counterexamples, conflicts,
generalizations, and rerouting Markov chains from Sections 3–4 of `arXiv:2101.12683`.

## Main results

* `subMC_reachProb_le`, `subMC_counterexample_sound`: soundness of sub-MC counterexamples and
  conflict generalization for safety properties (Definitions 4–5, `main.tex:432-459`).
* `generalize_eq_generalize_nontrivial`: singleton-domain parameters can be omitted from conflicts
  without changing the generalized subfamily (`main.tex:528`).
* `reroute_reachProb_of_notMem`, `reroute_reachProb_univ`, `reroute_reachProb_eq_of_closed`:
  exact evaluation of rerouted MCs on unexpanded states, full expansion `D ↓ S[γ] ≡ D`,
  and closed expanded sets (`main.tex:582-597`).
* `reroute_reachProb_le_of_lowerBound`, `reachProb_le_reroute_of_upperBound`: soundness of
  rerouting for both safety (lower-bound vector) and liveness (upper-bound vector) properties
  (`main.tex:585-588, 666`).
* `reroute_counterexample_sound_safety`, `reroute_counterexample_sound_liveness`: soundness of
  CE-modulo-`ℛ` conflict pruning for safety and liveness (`main.tex:586-588, 666`).
* `reroute_reachProb_mono_gamma`: monotonicity in the rerouting vector `γ` (`main.tex:724`).
* `reroute_reachProb_mono_set_of_subharmonic`, `reroute_reachProb_anti_set_of_superharmonic`:
  monotonicity of state expansion under Bellman-subharmonic lower bounds (e.g., quotient MDP
  lower bounds) and superharmonic upper bounds (`main.tex:595`).
* `not_reroute_mono_of_pointwise_lowerBound`: explicit counterexample showing that mere pointwise
  validity `γ ≤ ℙ[𝒟_r, · ⊨ ♢T]` (even for the exact family minimum) without subharmonicity does
  not guarantee monotonicity under state expansion (`main.tex:563, 595`).

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval

namespace Papers.arxiv_2101_12683

/-! ### Helper lemma for `tsum` over `PMF.map` -/

private lemma tsum_pmf_map {α β : Type*} (f : α → β) (p : PMF α) (g : β → ℝ≥0∞) :
    ∑' y : β, p.map f y * g y = ∑' x : α, p x * g (f x) := by
  classical
  have h1 : ∀ y : β, p.map f y * g y = ∑' x : α, if y = f x then p x * g y else 0 := by
    intro y
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x) (fun y hy => by simp [hy])]
  simp

/-! ### Section 3: Sub-MC counterexamples and conflicts -/

section SubMC

variable {S K : Type*}

theorem subMC_none_absorbing (D : MC S) (C : Set S) : (D.subMC C).IsAbsorbing none :=
  MC.IsAbsorbing.of_step_eq_pure (MC.subMC_chain_none D C)

theorem subMC_reachProb_none [Countable S] (D : MC S) (C : Set S) (T' : Set S) :
    reachProb (D.subMC C) (some '' T') none = 0 := by
  refine reachProb_of_absorbing_notMem (D.subMC C) (subMC_none_absorbing D C) ?_
  simp

/-- Reachability in `D ↓ C` to `T' ⊆ T` is bounded above by reachability in `D` to `T`. -/
theorem subMC_reachProb_le [Countable S] (D : MC S) (C : Set S) {T' T : Set S} (hT : T' ⊆ T)
    (s : S) :
    reachProb (D.subMC C) (some '' T') (some s) ≤ reachProb D T s := by
  let v : Option S → ℝ≥0∞ := fun o => match o with
    | some u => reachProb D T u
    | none => 0
  have hle : ∀ o, reachProb (D.subMC C) (some '' T') o ≤ v o := by
    refine reachProb_le_of_superharmonic (D.subMC C) (some '' T') ?_ ?_
    · rintro o ⟨u, hu, rfl⟩
      simp [v, reachProb_of_mem_target D (hT hu)]
    · intro o ho
      cases o with
      | none =>
        rw [MC.subMC_chain_none, tsum_eq_single none (fun x hx => by simp [PMF.pure_apply, hx])]
        simp [v]
      | some u =>
        by_cases huC : u ∈ C
        · rw [MC.subMC_chain_some_of_mem D huC,
            tsum_pmf_map some]
          by_cases huT : u ∈ T
          · simp only [v, reachProb_of_mem_target D huT]
            calc
              ∑' t, D.chain u t * reachProb D T t ≤ ∑' t, D.chain u t * 1 :=
                tsum_le_tsum fun t => mul_le_mul_right (reachProb_le_one D T t) _
              _ = 1 := by simp [(D.chain u).tsum_coe]
          · simp only [v]
            rw [reachProb_of_notMem_target D huT]
        · rw [MC.subMC_chain_some_of_notMem D huC,
            tsum_eq_single none (fun x hx => by simp [PMF.pure_apply, hx])]
          simp [v]
  exact hle (some s)

theorem subMC_reachProbReal_le [Countable S] (D : MC S) (C : Set S) {T' T : Set S} (hT : T' ⊆ T)
    (s : S) :
    reachProbReal (D.subMC C) (some '' T') (some s) ≤ reachProbReal D T s :=
  (reachProbReal_le_iff _ _ _ _ _ _).mpr (subMC_reachProb_le D C hT s)

/-- Any sub-MC counterexample certifies violation of the safety property on `D`. -/
theorem subMC_counterexample_implies_violates [Countable S] (D : MC S) (C : Set S)
    (lam : unitInterval) (T : Set S) (hce : D.IsSubMCCounterexample C lam T) :
    ¬ D.Satisfies (.safety lam T) := by
  rw [MC.isSubMCCounterexample_iff] at hce
  rw [MC.satisfies_iff, MC.satisfiesAt_safety_iff]
  have hle :
      reachProbReal (D.subMC C) (some '' (T ∩ (C ∪ {D.init}))) (some D.init) ≤
        reachProbReal D T D.init :=
    subMC_reachProbReal_le D C Set.inter_subset_left D.init
  linarith

/-- If two realizations agree on `supp(ℬ(s))`, they induce the same transition distribution
at state `s`. -/
theorem induce_chain_eq_of_agree_on_support (F : MCFamily S K) {r r' : K → S} {s : S}
    (hagree : ∀ k ∈ (F.trans s).support, r' k = r k) :
    (F.induce r').chain s = (F.induce r).chain s := by
  classical
  ext t
  simp only [MCFamily.induce_chain_apply, PMF.map_apply]
  refine tsum_congr fun k => ?_
  by_cases hk : F.trans s k = 0
  · simp [hk]
  · have hmem : k ∈ (F.trans s).support := (PMF.mem_support_iff _ _).mpr hk
    rw [hagree k hmem]

/-- If two realizations agree on the conflict `K_C`, they induce identical sub-MCs `𝒟_r ↓ C`. -/
theorem subMC_eq_of_agree_on_conflict (F : MCFamily S K) (C : Set S) {r r' : K → S}
    (hagree : ∀ k ∈ F.conflict C, r' k = r k) :
    (F.induce r').subMC C = (F.induce r).subMC C := by
  refine MC.ext (by simp) ?_
  ext o : 1
  cases o with
  | none => simp
  | some s =>
    by_cases hs : s ∈ C
    · rw [MC.subMC_chain_some_of_mem _ hs, MC.subMC_chain_some_of_mem _ hs]
      have hstep : (F.induce r').chain s = (F.induce r).chain s :=
        induce_chain_eq_of_agree_on_support F fun k hk =>
          hagree k ((MCFamily.mem_conflict_iff F C k).mpr ⟨s, hs, hk⟩)
      rw [hstep]
    · rw [MC.subMC_chain_some_of_notMem _ hs, MC.subMC_chain_some_of_notMem _ hs]

/-- **Soundness of CEGIS conflict generalization (Section 3, `main.tex:446-457`)**:
if `C` is a sub-MC counterexample for `𝒟_r` and safety property `ℙ_{≤ λ}[♢T]`, then every
realization `r' ∈ r ↑ K_C` violates `ℙ_{≤ λ}[♢T]`. -/
theorem subMC_counterexample_sound [Countable S] (F : MCFamily S K) (r : K → S) (C : Set S)
    (lam : unitInterval) (T : Set S)
    (hce : (F.induce r).IsSubMCCounterexample C lam T) :
    ∀ r' ∈ F.generalize r (F.conflict C), ¬ (F.induce r').Satisfies (.safety lam T) := by
  intro r' hr'
  have hr'' := (MCFamily.mem_generalize_iff F r r' (F.conflict C)).mp hr'
  have hagree : ∀ k ∈ F.conflict C, r' k = r k := fun k hk => (hr''.2 k hk).symm
  have hsub : (F.induce r').subMC C = (F.induce r).subMC C :=
    subMC_eq_of_agree_on_conflict F C hagree
  have hce' : (F.induce r').IsSubMCCounterexample C lam T := by
    rw [MC.isSubMCCounterexample_iff] at hce ⊢
    simpa [hsub] using hce
  exact subMC_counterexample_implies_violates (F.induce r') C lam T hce'

/-- Singleton-domain parameters (such as `T', F'` in Figure 3, `main.tex:528`) can be dropped
from a conflict without changing its generalization inside `ℛ^𝒟`. -/
theorem generalize_eq_generalize_nontrivial (F : MCFamily S K) {r : K → S}
    (hr : r ∈ F.realizations) (K' : Set K) :
    F.generalize r {k ∈ K' | ¬ (F.domain k).Subsingleton} = F.generalize r K' := by
  rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff] at hr
  ext r'
  simp only [MCFamily.mem_generalize_iff, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hr'
  rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff] at hr'
  constructor
  · intro h k hk
    by_cases hsub : (F.domain k).Subsingleton
    · exact hsub (hr k) (hr' k)
    · exact h k ⟨hk, hsub⟩
  · intro h k hk
    exact h k hk.1

end SubMC

/-! ### Section 4: Rerouting Markov chains -/

section Reroute

variable {S K : Type*}

theorem reroute_top_absorbing (D : MC S) (C : Set S) (γ : S → unitInterval) :
    (D.reroute C γ).IsAbsorbing .top :=
  MC.IsAbsorbing.of_step_eq_pure (MC.reroute_chain_top D C γ)

theorem reroute_bot_absorbing (D : MC S) (C : Set S) (γ : S → unitInterval) :
    (D.reroute C γ).IsAbsorbing .bot :=
  MC.IsAbsorbing.of_step_eq_pure (MC.reroute_chain_bot D C γ)

theorem reroute_reachProb_top [Countable S] (D : MC S) (C : Set S) (γ : S → unitInterval)
    (T : Set S) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) .top = 1 :=
  reachProb_of_mem_target _ (RerouteState.mem_targetSet_top T)

theorem reroute_reachProb_bot [Countable S] (D : MC S) (C : Set S) (γ : S → unitInterval)
    (T : Set S) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) .bot = 0 :=
  reachProb_of_absorbing_notMem _
    (reroute_bot_absorbing D C γ) (RerouteState.notMem_targetSet_bot T)

theorem reroute_reachProb_of_mem_target [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) {T : Set S} {s : S} (hs : s ∈ T) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) = 1 :=
  reachProb_of_mem_target _ ((RerouteState.mem_targetSet_state T s).mpr hs)

/-- At a non-target unexpanded state `s ∈ S \ (T ∪ C)`, the rerouted reachability probability
is exactly the shortcut weight `γ(s)` (`main.tex:582-584, 621`). -/
theorem reroute_reachProb_of_notMem [Countable S] (D : MC S) {C T : Set S} (γ : S → unitInterval)
    {s : S} (hsT : s ∉ T) (hsC : s ∉ C) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) =
      ENNReal.ofReal (γ s : ℝ) := by
  have hs' : RerouteState.state s ∉ RerouteState.targetSet T := by
    simpa [RerouteState.mem_targetSet_state] using hsT
  rw [reachProb_of_notMem_target _ hs', MC.reroute_chain_state_of_notMem D γ hsC]
  rw [tsum_eq_single RerouteState.top]
  · rw [RerouteState.sinkPMF_apply_top, reroute_reachProb_top, mul_one]
  · intro x hx
    cases x with
    | state u => simp
    | top => exact (hx rfl).elim
    | bot => rw [reroute_reachProb_bot, mul_zero]

theorem reroute_reachProbReal_of_notMem [Countable S] (D : MC S) {C T : Set S}
    (γ : S → unitInterval) {s : S} (hsT : s ∉ T) (hsC : s ∉ C) :
    reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state s) = (γ s : ℝ) := by
  rw [reachProbReal_eq_toReal, reroute_reachProb_of_notMem D γ hsT hsC,
    ENNReal.toReal_ofReal (γ s).2.1]

/-- At a non-target expanded state `s ∈ C \ T`, the rerouted reachability probability satisfies
the original Bellman equation of `D`. -/
theorem reroute_reachProb_of_mem_expanded [Countable S] (D : MC S) {C T : Set S}
    (γ : S → unitInterval) {s : S} (hsT : s ∉ T) (hsC : s ∈ C) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) =
      ∑' t, D.chain s t * reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state t) := by
  have hs' : RerouteState.state s ∉ RerouteState.targetSet T := by
    simpa [RerouteState.mem_targetSet_state] using hsT
  rw [reachProb_of_notMem_target _ hs', MC.reroute_chain_state_of_mem D γ hsC]
  exact tsum_pmf_map RerouteState.state (D.chain s) _

/-- If `C` is closed under positive transitions of `D`, then on every `s ∈ C` the rerouted MC
`D ↓ C[γ]` has the exact same reachability probability as `D`. -/
theorem reroute_reachProb_eq_of_closed [Countable S] (D : MC S) {C : Set S}
    (hclosed : ∀ s ∈ C, ∀ t, D.chain s t ≠ 0 → t ∈ C)
    (γ : S → unitInterval) (T : Set S) :
    ∀ s ∈ C, reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) =
      reachProb D T s := by
  have hwithin : ∀ n s, s ∈ C →
      reachProbWithin (D.reroute C γ) (RerouteState.targetSet T) n (.state s) =
        reachProbWithin D T n s := by
    intro n
    induction n with
    | zero =>
      intro s _
      by_cases hs : s ∈ T
      · rw [reachProbWithin_zero_of_mem _ ((RerouteState.mem_targetSet_state T s).mpr hs),
          reachProbWithin_zero_of_mem _ hs]
      · have hs' : RerouteState.state s ∉ RerouteState.targetSet T := by
          simpa [RerouteState.mem_targetSet_state] using hs
        rw [reachProbWithin_zero_of_notMem _ hs', reachProbWithin_zero_of_notMem _ hs]
    | succ n ih =>
      intro s hsC
      by_cases hs : s ∈ T
      · rw [reachProbWithin_succ_of_mem _ ((RerouteState.mem_targetSet_state T s).mpr hs),
          reachProbWithin_succ_of_mem _ hs]
      · have hs' : RerouteState.state s ∉ RerouteState.targetSet T := by
          simpa [RerouteState.mem_targetSet_state] using hs
        rw [reachProbWithin_succ_of_notMem _ hs', reachProbWithin_succ_of_notMem _ hs,
          MC.reroute_chain_state_of_mem D γ hsC,
          tsum_pmf_map RerouteState.state]
        refine tsum_congr fun t => ?_
        by_cases ht : D.chain s t = 0
        · simp [ht]
        · rw [ih t (hclosed s hsC t ht)]
  intro s hsC
  rw [reachProb_eq_iSup_within, reachProb_eq_iSup_within]
  exact iSup_congr fun n => hwithin n s hsC

/-- Expanding all states recovers the original reachability probability (`main.tex:597`):
`D ↓ S[γ] ≡ D`. -/
theorem reroute_reachProb_univ [Countable S] (D : MC S) (γ : S → unitInterval) (T : Set S)
    (s : S) :
    reachProb (D.reroute Set.univ γ) (RerouteState.targetSet T) (.state s) =
      reachProb D T s :=
  reroute_reachProb_eq_of_closed D (fun _ _ _ _ => trivial) γ T s trivial

theorem reroute_reachProbReal_univ [Countable S] (D : MC S) (γ : S → unitInterval) (T : Set S)
    (s : S) :
    reachProbReal (D.reroute Set.univ γ) (RerouteState.targetSet T) (.state s) =
      reachProbReal D T s :=
  (reachProbReal_eq_iff _ _ _ _ _ _).mpr (reroute_reachProb_univ D γ T s)

/-- **Safety soundness of rerouting (`main.tex:585-588`)**:
if `γ(s) ≤ ℙ[D, s ⊨ ♢T]` for all `s`, then `ℙ[D ↓ C[γ], s ⊨ ♢(T ∪ {s_⊤})] ≤ ℙ[D, s ⊨ ♢T]`. -/
theorem reroute_reachProb_le_of_lowerBound [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (T : Set S)
    (hlb : ∀ s, (γ s : ℝ) ≤ reachProbReal D T s) (s : S) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) ≤ reachProb D T s := by
  let v : RerouteState S → ℝ≥0∞ := fun x => match x with
    | .state u => reachProb D T u
    | .top => 1
    | .bot => 0
  have hle : ∀ x, reachProb (D.reroute C γ) (RerouteState.targetSet T) x ≤ v x := by
    refine reachProb_le_of_superharmonic (D.reroute C γ) (RerouteState.targetSet T) ?_ ?_
    · intro x hx
      cases x with
      | state u =>
        have hu : u ∈ T := (RerouteState.mem_targetSet_state T u).mp hx
        simp [v, reachProb_of_mem_target D hu]
      | top => simp [v]
      | bot => exact (RerouteState.notMem_targetSet_bot T hx).elim
    · intro x hx
      cases x with
      | top => exact (hx (RerouteState.mem_targetSet_top T)).elim
      | bot =>
        rw [MC.reroute_chain_bot, tsum_eq_single .bot (fun y hy => by simp [PMF.pure_apply, hy])]
        simp [v]
      | state u =>
        have huT : u ∉ T := fun h => hx ((RerouteState.mem_targetSet_state T u).mpr h)
        by_cases huC : u ∈ C
        · rw [MC.reroute_chain_state_of_mem D γ huC,
            tsum_pmf_map RerouteState.state]
          simp only [v]
          rw [reachProb_of_notMem_target D huT]
        · rw [MC.reroute_chain_state_of_notMem D γ huC]
          rw [tsum_eq_single .top]
          · rw [RerouteState.sinkPMF_apply_top]
            simp only [v, mul_one]
            rw [← ofReal_reachProbReal D T u]
            exact ENNReal.ofReal_le_ofReal (hlb u)
          · intro y hy
            cases y with
            | state w => simp
            | top => exact (hy rfl).elim
            | bot => simp [v]
  exact hle (.state s)

theorem reroute_reachProbReal_le_of_lowerBound [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (T : Set S)
    (hlb : ∀ s, (γ s : ℝ) ≤ reachProbReal D T s) (s : S) :
    reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state s) ≤
      reachProbReal D T s :=
  (reachProbReal_le_iff _ _ _ _ _ _).mpr (reroute_reachProb_le_of_lowerBound D C γ T hlb s)

/-- **Liveness soundness of rerouting (`main.tex:666`)**:
if `ℙ[D, s ⊨ ♢T] ≤ γ(s)` for all `s`, then `ℙ[D, s ⊨ ♢T] ≤ ℙ[D ↓ C[γ], s ⊨ ♢(T ∪ {s_⊤})]`.
This holds unconditionally for all Markov chains (including those with loops). -/
theorem reachProb_le_reroute_of_upperBound [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (T : Set S)
    (hub : ∀ s, reachProbReal D T s ≤ (γ s : ℝ)) (s : S) :
    reachProb D T s ≤ reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) := by
  have hwithin : ∀ n u, reachProbWithin D T n u ≤
      reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state u) := by
    intro n
    induction n with
    | zero =>
      intro u
      by_cases hu : u ∈ T
      · rw [reachProbWithin_zero_of_mem D hu, reroute_reachProb_of_mem_target D C γ hu]
      · rw [reachProbWithin_zero_of_notMem D hu]; exact zero_le
    | succ n ih =>
      intro u
      by_cases huT : u ∈ T
      · rw [reachProbWithin_succ_of_mem D huT, reroute_reachProb_of_mem_target D C γ huT]
      · by_cases huC : u ∈ C
        · rw [reachProbWithin_succ_of_notMem D huT,
            reroute_reachProb_of_mem_expanded D γ huT huC]
          exact tsum_le_tsum fun t => mul_le_mul_right (ih t) (D.chain u t)
        · rw [reroute_reachProb_of_notMem D γ huT huC]
          calc
            reachProbWithin D T (n + 1) u ≤ reachProb D T u := by
              rw [reachProb_eq_iSup_within]
              exact le_iSup (fun m => reachProbWithin D T m u) (n + 1)
            _ = ENNReal.ofReal (reachProbReal D T u) := (ofReal_reachProbReal D T u).symm
            _ ≤ ENNReal.ofReal (γ u : ℝ) := ENNReal.ofReal_le_ofReal (hub u)
  rw [reachProb_eq_iSup_within]
  exact iSup_le fun n => hwithin n s

theorem reachProbReal_le_reroute_of_upperBound [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (T : Set S)
    (hub : ∀ s, reachProbReal D T s ≤ (γ s : ℝ)) (s : S) :
    reachProbReal D T s ≤
      reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state s) :=
  (reachProbReal_le_iff _ _ _ _ _ _).mpr (reachProb_le_reroute_of_upperBound D C γ T hub s)

/-- **Monotonicity in the rerouting vector (`main.tex:724`)**:
pointwise larger rerouting vectors yield pointwise larger rerouted reachability probabilities.
Hence tighter lower bounds (for safety) and tighter upper bounds (for liveness) strengthen
counterexample checks. -/
theorem reroute_reachProb_mono_gamma [Countable S] (D : MC S) (C : Set S)
    {γ₁ γ₂ : S → unitInterval} (hγ : ∀ s, (γ₁ s : ℝ) ≤ (γ₂ s : ℝ)) (T : Set S) (s : S) :
    reachProb (D.reroute C γ₁) (RerouteState.targetSet T) (.state s) ≤
      reachProb (D.reroute C γ₂) (RerouteState.targetSet T) (.state s) := by
  let v : RerouteState S → ℝ≥0∞ :=
    fun x => reachProb (D.reroute C γ₂) (RerouteState.targetSet T) x
  have hle : ∀ x, reachProb (D.reroute C γ₁) (RerouteState.targetSet T) x ≤ v x := by
    refine reachProb_le_of_superharmonic (D.reroute C γ₁) (RerouteState.targetSet T) ?_ ?_
    · intro x hx; simp [v, reachProb_of_mem_target _ hx]
    · intro x hx
      cases x with
      | top => exact (hx (RerouteState.mem_targetSet_top T)).elim
      | bot =>
        rw [MC.reroute_chain_bot, tsum_eq_single .bot (fun y hy => by simp [PMF.pure_apply, hy])]
        simp [v, reroute_reachProb_bot]
      | state u =>
        have huT : u ∉ T := fun h => hx ((RerouteState.mem_targetSet_state T u).mpr h)
        by_cases huC : u ∈ C
        · rw [MC.reroute_chain_state_of_mem D γ₁ huC,
            tsum_pmf_map RerouteState.state]
          simp only [v]
          rw [reroute_reachProb_of_mem_expanded D γ₂ huT huC]
        · rw [MC.reroute_chain_state_of_notMem D γ₁ huC, tsum_eq_single .top]
          · rw [RerouteState.sinkPMF_apply_top]
            simp only [v, reroute_reachProb_top, mul_one,
              reroute_reachProb_of_notMem D γ₂ huT huC]
            exact ENNReal.ofReal_le_ofReal (hγ u)
          · intro y hy
            cases y with
            | state w => simp
            | top => exact (hy rfl).elim
            | bot => simp [v, reroute_reachProb_bot]
  exact hle (.state s)

theorem reroute_reachProbReal_mono_gamma [Countable S] (D : MC S) (C : Set S)
    {γ₁ γ₂ : S → unitInterval} (hγ : ∀ s, (γ₁ s : ℝ) ≤ (γ₂ s : ℝ)) (T : Set S) (s : S) :
    reachProbReal (D.reroute C γ₁) (RerouteState.targetSet T) (.state s) ≤
      reachProbReal (D.reroute C γ₂) (RerouteState.targetSet T) (.state s) :=
  (reachProbReal_le_iff _ _ _ _ _ _).mpr (reroute_reachProb_mono_gamma D C hγ T s)

/-- If two realizations agree on the conflict `K_C`, they induce identical rerouting MCs. -/
theorem reroute_eq_of_agree_on_conflict (F : MCFamily S K) (C : Set S) (γ : S → unitInterval)
    {r r' : K → S} (hagree : ∀ k ∈ F.conflict C, r' k = r k) :
    (F.induce r').reroute C γ = (F.induce r).reroute C γ := by
  refine MC.ext (by simp) ?_
  ext x : 1
  cases x with
  | state s =>
    by_cases hs : s ∈ C
    · rw [MC.reroute_chain_state_of_mem _ γ hs, MC.reroute_chain_state_of_mem _ γ hs]
      have hstep : (F.induce r').chain s = (F.induce r).chain s :=
        induce_chain_eq_of_agree_on_support F fun k hk =>
          hagree k ((MCFamily.mem_conflict_iff F C k).mpr ⟨s, hs, hk⟩)
      rw [hstep]
    · rw [MC.reroute_chain_state_of_notMem _ γ hs, MC.reroute_chain_state_of_notMem _ γ hs]
  | top => simp
  | bot => simp

/-- **CE-modulo-`ℛ` soundness for safety properties (`main.tex:585-588`)**:
if `γ` is a valid pointwise lower bound across `R` and `𝒟_r ↓ C[γ]` violates
`ℙ_{≤ λ}[♢(T ∪ {s_⊤})]`, then every realization `r' ∈ (r ↑ K_C) ∩ R` violates `ℙ_{≤ λ}[♢T]`. -/
theorem reroute_counterexample_sound_safety [Countable S] (F : MCFamily S K)
    (R : Set (K → S)) (r : K → S) (C : Set S) (γ : S → unitInterval)
    (lam : unitInterval) (T : Set S)
    (hlb : ∀ r' ∈ R, ∀ s, (γ s : ℝ) ≤ reachProbReal (F.induce r') T s)
    (hce : (F.induce r).IsRerouteCounterexample C γ (.safety lam T)) :
    ∀ r' ∈ F.generalize r (F.conflict C) ∩ R, ¬ (F.induce r').Satisfies (.safety lam T) := by
  rintro r' ⟨hr'gen, hr'R⟩
  have hr'' := (MCFamily.mem_generalize_iff F r r' (F.conflict C)).mp hr'gen
  have hagree : ∀ k ∈ F.conflict C, r' k = r k := fun k hk => (hr''.2 k hk).symm
  have hrer : (F.induce r').reroute C γ = (F.induce r).reroute C γ :=
    reroute_eq_of_agree_on_conflict F C γ hagree
  rw [MC.isRerouteCounterexample_safety_iff, MCFamily.induce_init] at hce
  rw [MC.satisfies_iff, MCFamily.induce_init, MC.satisfiesAt_safety_iff]
  have hle := reroute_reachProbReal_le_of_lowerBound (F.induce r') C γ T (hlb r' hr'R) F.init
  rw [hrer] at hle
  linarith

/-- **CE-modulo-`ℛ` soundness for liveness properties (`main.tex:666`)**:
if `γ` is a valid pointwise upper bound across `R` and `𝒟_r ↓ C[γ]` violates
`ℙ_{≥ λ}[♢(T ∪ {s_⊤})]`, then every realization `r' ∈ (r ↑ K_C) ∩ R` violates `ℙ_{≥ λ}[♢T]`. -/
theorem reroute_counterexample_sound_liveness [Countable S] (F : MCFamily S K)
    (R : Set (K → S)) (r : K → S) (C : Set S) (γ : S → unitInterval)
    (lam : unitInterval) (T : Set S)
    (hub : ∀ r' ∈ R, ∀ s, reachProbReal (F.induce r') T s ≤ (γ s : ℝ))
    (hce : (F.induce r).IsRerouteCounterexample C γ (.liveness lam T)) :
    ∀ r' ∈ F.generalize r (F.conflict C) ∩ R, ¬ (F.induce r').Satisfies (.liveness lam T) := by
  rintro r' ⟨hr'gen, hr'R⟩
  have hr'' := (MCFamily.mem_generalize_iff F r r' (F.conflict C)).mp hr'gen
  have hagree : ∀ k ∈ F.conflict C, r' k = r k := fun k hk => (hr''.2 k hk).symm
  have hrer : (F.induce r').reroute C γ = (F.induce r).reroute C γ :=
    reroute_eq_of_agree_on_conflict F C γ hagree
  rw [MC.isRerouteCounterexample_liveness_iff, MCFamily.induce_init] at hce
  rw [MC.satisfies_iff, MCFamily.induce_init, MC.satisfiesAt_liveness_iff]
  have hle := reachProbReal_le_reroute_of_upperBound (F.induce r') C γ T (hub r' hr'R) F.init
  rw [hrer] at hle
  linarith

/-- Connection between Definition 4 (`subMC`) and Definition 6 (`reroute` with `γ = 0`):
sub-MC reachability is bounded above by zero-rerouted reachability. -/
theorem subMC_reachProb_le_reroute_zero [Countable S] (D : MC S) (C : Set S) (T : Set S) (s : S) :
    reachProb (D.subMC C) (some '' (T ∩ (C ∪ {D.init}))) (some s) ≤
      reachProb (D.reroute C (fun _ => 0)) (RerouteState.targetSet T) (.state s) := by
  let v : Option S → ℝ≥0∞ := fun o => match o with
    | some u => reachProb (D.reroute C (fun _ => 0)) (RerouteState.targetSet T) (.state u)
    | none => 0
  have hle : ∀ o, reachProb (D.subMC C) (some '' (T ∩ (C ∪ {D.init}))) o ≤ v o := by
    refine reachProb_le_of_superharmonic _ _ ?_ ?_
    · rintro o ⟨u, hu, rfl⟩
      simp [v, reroute_reachProb_of_mem_target D C _ hu.1]
    · intro o _
      cases o with
      | none =>
        rw [MC.subMC_chain_none, tsum_eq_single none (fun x hx => by simp [PMF.pure_apply, hx])]
        simp [v]
      | some u =>
        by_cases huC : u ∈ C
        · rw [MC.subMC_chain_some_of_mem D huC,
            tsum_pmf_map some]
          by_cases huT : u ∈ T
          · simp only [v, reroute_reachProb_of_mem_target D C _ huT]
            calc
              ∑' t, D.chain u t *
                  reachProb (D.reroute C (fun _ => 0)) (RerouteState.targetSet T) (.state t)
                  ≤ ∑' t, D.chain u t * 1 :=
                tsum_le_tsum fun t => mul_le_mul_right (reachProb_le_one _ _ _) _
              _ = 1 := by simp [(D.chain u).tsum_coe]
          · simp only [v]
            rw [reroute_reachProb_of_mem_expanded D _ huT huC]
        · rw [MC.subMC_chain_some_of_notMem D huC,
            tsum_eq_single none (fun x hx => by simp [PMF.pure_apply, hx])]
          simp [v]
  exact hle (some s)

/-! ### State-expansion monotonicity and sharpness (`main.tex:595`) -/

/-- Bellman subharmonicity of a rerouting vector `γ` with respect to `D` and `T`:
for every `s ∉ T`, `γ(s) ≤ ∑_t P(s, t) γ(t)`. Automatically satisfied by quotient-MDP lower
bounds `lb^ℛ` and by `γ = 0`. -/
def MC.IsSubharmonic (D : MC S) (T : Set S) (γ : S → unitInterval) : Prop :=
  ∀ s, s ∉ T → ENNReal.ofReal (γ s : ℝ) ≤ ∑' t, D.chain s t * ENNReal.ofReal (γ t : ℝ)

theorem MC.isSubharmonic_iff (D : MC S) (T : Set S) (γ : S → unitInterval) :
    D.IsSubharmonic T γ ↔
      ∀ s, s ∉ T → ENNReal.ofReal (γ s : ℝ) ≤ ∑' t, D.chain s t * ENNReal.ofReal (γ t : ℝ) := by
  rfl

/-- Bellman superharmonicity of a rerouting vector `γ` with respect to `D` and `T`:
for every `s ∉ T`, `∑_t P(s, t) γ(t) ≤ γ(s)`. Automatically satisfied by quotient-MDP upper
bounds `ub^ℛ` and by `γ = 1`. -/
def MC.IsSuperharmonic (D : MC S) (T : Set S) (γ : S → unitInterval) : Prop :=
  ∀ s, s ∉ T → ∑' t, D.chain s t * ENNReal.ofReal (γ t : ℝ) ≤ ENNReal.ofReal (γ s : ℝ)

theorem MC.isSuperharmonic_iff (D : MC S) (T : Set S) (γ : S → unitInterval) :
    D.IsSuperharmonic T γ ↔
      ∀ s, s ∉ T → ∑' t, D.chain s t * ENNReal.ofReal (γ t : ℝ) ≤ ENNReal.ofReal (γ s : ℝ) := by
  rfl

theorem MC.isSubharmonic_zero (D : MC S) (T : Set S) : D.IsSubharmonic T (fun _ => 0) := by
  intro s _
  simp

theorem MC.isSuperharmonic_one (D : MC S) (T : Set S) : D.IsSuperharmonic T (fun _ => 1) := by
  intro s _
  simp [(D.chain s).tsum_coe]

/-- Maximum-principle domination lemma: on a finite MC, if `γ` is a valid lower bound and
subharmonic, then `γ(s) ≤ ℙ[D ↓ C[γ], s ⊨ ♢(T ∪ {s_⊤})]` for every expanded set `C`. -/
theorem reroute_reachProb_ge_of_subharmonic [Finite S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (T : Set S)
    (hlb : ∀ s, (γ s : ℝ) ≤ reachProbReal D T s)
    (hsub : D.IsSubharmonic T γ) (s : S) :
    (γ s : ℝ) ≤ reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state s) := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  set q : S → ℝ := fun u =>
    reachProbReal (D.reroute C γ) (RerouteState.targetSet T) (.state u)
  set d : S → ℝ := fun u => (γ u : ℝ) - q u
  by_contra hlt
  have hpos : 0 < d s := sub_pos.mpr (lt_of_not_ge hlt)
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ d ⟨s, Finset.mem_univ s⟩
  set M : ℝ := d smax
  have hMpos : 0 < M := lt_of_lt_of_le hpos (hsmax s (Finset.mem_univ s))
  let A : Set S := {u : S | d u = M}
  have hsmaxA : smax ∈ A := rfl
  have hdisj : Disjoint A T := by
    rw [Set.disjoint_left]
    intro u huA huT
    have hqu : q u = 1 := by
      simp [q, reachProbReal_eq_toReal, reroute_reachProb_of_mem_target D C γ huT]
    have hdu : d u ≤ 0 := by
      have : (γ u : ℝ) ≤ 1 := (γ u).2.2
      linarith [show d u = (γ u : ℝ) - q u from rfl]
    have : M ≤ 0 := huA ▸ hdu
    linarith
  have hAC : A ⊆ C := by
    intro u huA
    by_contra huC
    have huT : u ∉ T := Set.disjoint_left.mp hdisj huA
    have hqu : q u = (γ u : ℝ) := reroute_reachProbReal_of_notMem D γ huT huC
    have hdu : d u = 0 := sub_eq_zero.mpr hqu.symm
    have : M = 0 := huA ▸ hdu
    linarith
  have hclosed : ∀ u ∈ A, ∀ t, D.chain u t ≠ 0 → t ∈ A := by
    intro u huA t hut
    have huT : u ∉ T := Set.disjoint_left.mp hdisj huA
    have huC : u ∈ C := hAC huA
    have hsub_real : (γ u : ℝ) ≤ ∑ v : S, (D.chain u v).toReal * (γ v : ℝ) := by
      have h := hsub u huT
      rw [tsum_fintype] at h
      have hne : ∀ v ∈ (Finset.univ : Finset S),
          D.chain u v * ENNReal.ofReal (γ v : ℝ) ≠ ∞ :=
        fun v _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
      have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) h
      rw [ENNReal.toReal_ofReal (γ u).2.1, ENNReal.toReal_sum hne] at htr
      refine htr.trans_eq (Finset.sum_congr rfl fun v _ => ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (γ v).2.1]
    have hq_real : q u = ∑ v : S, (D.chain u v).toReal * q v := by
      simp only [q, reachProbReal_eq_toReal]
      rw [reroute_reachProb_of_mem_expanded D γ huT huC, tsum_fintype,
        ENNReal.toReal_sum (fun v _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (reachProb_ne_top _ _ _))]
      exact Finset.sum_congr rfl fun v _ => ENNReal.toReal_mul
    have hsum1 : ∑ v : S, (D.chain u v).toReal = 1 := by
      have h1 := (D.chain u).tsum_coe
      rw [tsum_fintype] at h1
      have htr := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_sum (fun v _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at htr
      exact htr
    have hdiff_le : ∑ v : S, (D.chain u v).toReal * (M - d v) ≤ 0 := by
      have hexp :
          ∑ v : S, (D.chain u v).toReal * (M - d v) =
            (∑ v : S, (D.chain u v).toReal) * M -
              (∑ v : S, (D.chain u v).toReal * (γ v : ℝ) -
                ∑ v : S, (D.chain u v).toReal * q v) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [d]
        ring
      rw [hexp, hsum1, one_mul, ← hq_real]
      have hduM : (γ u : ℝ) - q u = M := huA
      linarith
    have hnonneg : ∀ v ∈ (Finset.univ : Finset S), 0 ≤ (D.chain u v).toReal * (M - d v) := by
      intro v _
      exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hsmax v (Finset.mem_univ v)))
    have hsum_zero : ∑ v : S, (D.chain u v).toReal * (M - d v) = 0 :=
      le_antisymm hdiff_le (Finset.sum_nonneg hnonneg)
    have ht_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero t (Finset.mem_univ t)
    have ht_pos : 0 < (D.chain u t).toReal :=
      ENNReal.toReal_pos hut (PMF.apply_ne_top _ _)
    have hMd : M - d t = 0 := (mul_eq_zero.mp ht_zero).resolve_left (ne_of_gt ht_pos)
    exact (sub_eq_zero.mp hMd).symm
  have hzero : reachProb D T smax = 0 :=
    reachProb_of_closed_disjoint D hclosed hdisj hsmaxA
  have hzeroReal : reachProbReal D T smax = 0 := by
    rw [reachProbReal_eq_toReal, hzero, ENNReal.toReal_zero]
  have hγle : (γ smax : ℝ) ≤ 0 := hzeroReal ▸ hlb smax
  have hqnonneg : 0 ≤ q smax := reachProbReal_nonneg _ _ _
  have hMle : M ≤ 0 := by
    have : M = (γ smax : ℝ) - q smax := rfl
    linarith
  linarith

/-- **State-expansion monotonicity for safety under subharmonic lower bounds (`main.tex:595`)**:
expanding states `C₁ ⊆ C₂` never decreases the rerouted reachability probability when `γ` is a
valid subharmonic lower bound (such as the quotient-MDP lower bound `lb^ℛ` or `γ = 0`). -/
theorem reroute_reachProb_mono_set_of_subharmonic [Finite S] (D : MC S)
    {C₁ C₂ : Set S} (hC : C₁ ⊆ C₂) (γ : S → unitInterval) (T : Set S)
    (hlb : ∀ s, (γ s : ℝ) ≤ reachProbReal D T s)
    (hsub : D.IsSubharmonic T γ) (s : S) :
    reachProb (D.reroute C₁ γ) (RerouteState.targetSet T) (.state s) ≤
      reachProb (D.reroute C₂ γ) (RerouteState.targetSet T) (.state s) := by
  let v : RerouteState S → ℝ≥0∞ :=
    fun x => reachProb (D.reroute C₂ γ) (RerouteState.targetSet T) x
  have hle : ∀ x, reachProb (D.reroute C₁ γ) (RerouteState.targetSet T) x ≤ v x := by
    refine reachProb_le_of_superharmonic (D.reroute C₁ γ) (RerouteState.targetSet T) ?_ ?_
    · intro x hx; simp [v, reachProb_of_mem_target _ hx]
    · intro x hx
      cases x with
      | top => exact (hx (RerouteState.mem_targetSet_top T)).elim
      | bot =>
        rw [MC.reroute_chain_bot, tsum_eq_single .bot (fun y hy => by simp [PMF.pure_apply, hy])]
        simp [v, reroute_reachProb_bot]
      | state u =>
        have huT : u ∉ T := fun h => hx ((RerouteState.mem_targetSet_state T u).mpr h)
        by_cases huC₁ : u ∈ C₁
        · rw [MC.reroute_chain_state_of_mem D γ huC₁,
            tsum_pmf_map RerouteState.state]
          simp only [v]
          rw [reroute_reachProb_of_mem_expanded D γ huT (hC huC₁)]
        · rw [MC.reroute_chain_state_of_notMem D γ huC₁, tsum_eq_single .top]
          · rw [RerouteState.sinkPMF_apply_top]
            simp only [v, reroute_reachProb_top, mul_one]
            rw [← ofReal_reachProbReal (D.reroute C₂ γ) (RerouteState.targetSet T) (.state u)]
            exact ENNReal.ofReal_le_ofReal (reroute_reachProb_ge_of_subharmonic D C₂ γ T hlb hsub u)
          · intro y hy
            cases y with
            | state w => simp
            | top => exact (hy rfl).elim
            | bot => simp [v, reroute_reachProb_bot]
  exact hle (.state s)

theorem reroute_reachProbReal_mono_set_of_subharmonic [Finite S] (D : MC S)
    {C₁ C₂ : Set S} (hC : C₁ ⊆ C₂) (γ : S → unitInterval) (T : Set S)
    (hlb : ∀ s, (γ s : ℝ) ≤ reachProbReal D T s)
    (hsub : D.IsSubharmonic T γ) (s : S) :
    reachProbReal (D.reroute C₁ γ) (RerouteState.targetSet T) (.state s) ≤
      reachProbReal (D.reroute C₂ γ) (RerouteState.targetSet T) (.state s) :=
  (reachProbReal_le_iff _ _ _ _ _ _).mpr
    (reroute_reachProb_mono_set_of_subharmonic D hC γ T hlb hsub s)

/-- Dual domination lemma for superharmonic upper bounds:
if `γ` is a valid upper bound and superharmonic, then `ℙ[D ↓ C[γ], s ⊨ ♢(T ∪ {s_⊤})] ≤ γ(s)`. -/
theorem reroute_reachProb_le_of_superharmonic [Countable S] (D : MC S) (C : Set S)
    (γ : S → unitInterval) (T : Set S)
    (hub : ∀ s, reachProbReal D T s ≤ (γ s : ℝ))
    (hsup : D.IsSuperharmonic T γ) (s : S) :
    reachProb (D.reroute C γ) (RerouteState.targetSet T) (.state s) ≤
      ENNReal.ofReal (γ s : ℝ) := by
  let v : RerouteState S → ℝ≥0∞ := fun x => match x with
    | .state u => ENNReal.ofReal (γ u : ℝ)
    | .top => 1
    | .bot => 0
  have hle : ∀ x, reachProb (D.reroute C γ) (RerouteState.targetSet T) x ≤ v x := by
    refine reachProb_le_of_superharmonic (D.reroute C γ) (RerouteState.targetSet T) ?_ ?_
    · intro x hx
      cases x with
      | state u =>
        have hu : u ∈ T := (RerouteState.mem_targetSet_state T u).mp hx
        have h1 : (1 : ℝ) ≤ (γ u : ℝ) := by
          have := hub u
          rw [reachProbReal_of_mem_target D hu] at this
          exact this
        simp only [v]
        exact ENNReal.one_le_ofReal.mpr h1
      | top => simp [v]
      | bot => exact (RerouteState.notMem_targetSet_bot T hx).elim
    · intro x hx
      cases x with
      | top => exact (hx (RerouteState.mem_targetSet_top T)).elim
      | bot =>
        rw [MC.reroute_chain_bot, tsum_eq_single .bot (fun y hy => by simp [PMF.pure_apply, hy])]
        simp [v]
      | state u =>
        have huT : u ∉ T := fun h => hx ((RerouteState.mem_targetSet_state T u).mpr h)
        by_cases huC : u ∈ C
        · rw [MC.reroute_chain_state_of_mem D γ huC,
            tsum_pmf_map RerouteState.state]
          exact hsup u huT
        · rw [MC.reroute_chain_state_of_notMem D γ huC, tsum_eq_single .top]
          · simp [v]
          · intro y hy
            cases y with
            | state w => simp
            | top => exact (hy rfl).elim
            | bot => simp [v]
  exact hle (.state s)

/-- **State-expansion antitonicity for liveness under superharmonic upper bounds**:
expanding states `C₁ ⊆ C₂` never increases the rerouted reachability probability when `γ` is a
valid superharmonic upper bound (such as the quotient-MDP upper bound `ub^ℛ` or `γ = 1`). -/
theorem reroute_reachProb_anti_set_of_superharmonic [Countable S] (D : MC S)
    {C₁ C₂ : Set S} (hC : C₁ ⊆ C₂) (γ : S → unitInterval) (T : Set S)
    (hub : ∀ s, reachProbReal D T s ≤ (γ s : ℝ))
    (hsup : D.IsSuperharmonic T γ) (s : S) :
    reachProb (D.reroute C₂ γ) (RerouteState.targetSet T) (.state s) ≤
      reachProb (D.reroute C₁ γ) (RerouteState.targetSet T) (.state s) := by
  let v : RerouteState S → ℝ≥0∞ :=
    fun x => reachProb (D.reroute C₁ γ) (RerouteState.targetSet T) x
  have hle : ∀ x, reachProb (D.reroute C₂ γ) (RerouteState.targetSet T) x ≤ v x := by
    refine reachProb_le_of_superharmonic (D.reroute C₂ γ) (RerouteState.targetSet T) ?_ ?_
    · intro x hx; simp [v, reachProb_of_mem_target _ hx]
    · intro x hx
      cases x with
      | top => exact (hx (RerouteState.mem_targetSet_top T)).elim
      | bot =>
        rw [MC.reroute_chain_bot, tsum_eq_single .bot (fun y hy => by simp [PMF.pure_apply, hy])]
        simp [v, reroute_reachProb_bot]
      | state u =>
        have huT : u ∉ T := fun h => hx ((RerouteState.mem_targetSet_state T u).mpr h)
        by_cases huC₁ : u ∈ C₁
        · rw [MC.reroute_chain_state_of_mem D γ (hC huC₁),
            tsum_pmf_map RerouteState.state]
          simp only [v]
          rw [reroute_reachProb_of_mem_expanded D γ huT huC₁]
        · by_cases huC₂ : u ∈ C₂
          · rw [MC.reroute_chain_state_of_mem D γ huC₂,
              tsum_pmf_map RerouteState.state]
            simp only [v, reroute_reachProb_of_notMem D γ huT huC₁]
            calc
              ∑' t, D.chain u t *
                  reachProb (D.reroute C₁ γ) (RerouteState.targetSet T) (.state t)
                  ≤ ∑' t, D.chain u t * ENNReal.ofReal (γ t : ℝ) :=
                tsum_le_tsum fun t =>
                  mul_le_mul_right (reroute_reachProb_le_of_superharmonic D C₁ γ T hub hsup t) _
              _ ≤ ENNReal.ofReal (γ u : ℝ) := hsup u huT
          · rw [MC.reroute_chain_state_of_notMem D γ huC₂, tsum_eq_single .top]
            · simp [v, reroute_reachProb_top, reroute_reachProb_of_notMem D γ huT huC₁]
            · intro y hy
              cases y with
              | state w => simp
              | top => exact (hy rfl).elim
              | bot => simp [v, reroute_reachProb_bot]
  exact hle (.state s)

/-! ### Sharpness counterexample for `main.tex:595` without subharmonicity -/

/-- **Counterexample (`main.tex:563, 595` sharpness)**:
Mere pointwise validity `∀ r ∈ R, ∀ s, γ s ≤ ℙ[𝒟_r, s ⊨ ♢T]` (even when `γ` is the exact
pointwise minimum over `R` and every realization in `R` violates the safety property) does NOT
guarantee that expanding a state preserves or increases the rerouted reachability probability.
Bellman subharmonicity (as guaranteed by the quotient-MDP lower bound) is strictly necessary. -/
theorem not_reroute_mono_of_pointwise_lowerBound :
    ∃ (F : MCFamily (Fin 4) (Fin 3)) (R : Set (Fin 3 → Fin 4))
      (r₀ : Fin 3 → Fin 4) (T : Set (Fin 4)) (γ : Fin 4 → unitInterval)
      (C₁ C₂ : Set (Fin 4)),
      R ⊆ F.realizations ∧
      r₀ ∈ R ∧
      C₁ ⊆ C₂ ∧
      (∀ s, ∀ r ∈ R, (γ s : ℝ) ≤ reachProbReal (F.induce r) T s) ∧
      (∀ s, ∃ r ∈ R, (γ s : ℝ) = reachProbReal (F.induce r) T s) ∧
      reachProbReal ((F.induce r₀).reroute C₂ γ) (RerouteState.targetSet T) (.state F.init) <
        reachProbReal ((F.induce r₀).reroute C₁ γ) (RerouteState.targetSet T) (.state F.init) := by
  -- States: 0 = s₀, 1 = s₁, 2 = s₂, 3 = t. Target T = {3}.
  -- Parameters: 0 = X (domain {1, 2}), 1 = Y (domain {3, 1}), 2 = T' (domain {3}).
  -- Transitions: s₀ ↦ [X ↦ 1], s₁ ↦ [Y ↦ 1], s₂ ↦ [T' ↦ 1], t ↦ [T' ↦ 1].
  let F : MCFamily (Fin 4) (Fin 3) :=
    { init := 0
      domain := fun k => match k with
        | ⟨0, _⟩ => {1, 2}
        | ⟨1, _⟩ => {3, 1}
        | ⟨2, _⟩ => {3}
      trans := fun s => match s with
        | ⟨0, _⟩ => PMF.pure 0
        | ⟨1, _⟩ => PMF.pure 1
        | ⟨2, _⟩ => PMF.pure 2
        | ⟨3, _⟩ => PMF.pure 2 }
  -- r₀: X ↦ 1, Y ↦ 3, T' ↦ 3 (s₀ → s₁ → t, s₂ → t).
  let r₀ : Fin 3 → Fin 4 := fun k => match k with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 3
  -- r₁: X ↦ 2, Y ↦ 1, T' ↦ 3 (s₀ → s₂ → t, s₁ → s₁).
  let r₁ : Fin 3 → Fin 4 := fun k => match k with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 3
  let R : Set (Fin 3 → Fin 4) := {r₀, r₁}
  let T : Set (Fin 4) := {3}
  -- Exact pointwise minimum over R: γ = [0 ↦ 1, 1 ↦ 0, 2 ↦ 1, 3 ↦ 1].
  let γ : Fin 4 → unitInterval := fun s => match s with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
  have hr₀_real : r₀ ∈ F.realizations := by
    rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff]
    intro k; fin_cases k <;> simp [F, r₀]
  have hr₁_real : r₁ ∈ F.realizations := by
    rw [MCFamily.mem_realizations_iff, MCFamily.isRealization_iff]
    intro k; fin_cases k <;> simp [F, r₁]
  have hR_sub : R ⊆ F.realizations := by
    rintro r (rfl | rfl)
    · exact hr₀_real
    · exact hr₁_real
  -- Helper: compute reachability probabilities for r₀ and r₁.
  have hp0_3 : reachProb (F.induce r₀) T 3 = 1 :=
    reachProb_of_mem_target _ (Set.mem_singleton 3)
  have hp0_1 : reachProb (F.induce r₀) T 1 = 1 := by
    rw [reachProb_of_notMem_target _ (by simp [T])]
    have hs : (F.induce r₀).chain 1 = PMF.pure 3 := by
      simp [MCFamily.induce_chain_apply, F, r₀, PMF.pure_map]
    rw [hs, tsum_eq_single (3 : Fin 4) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp [hp0_3]
  have hp0_2 : reachProb (F.induce r₀) T 2 = 1 := by
    rw [reachProb_of_notMem_target _ (by simp [T])]
    have hs : (F.induce r₀).chain 2 = PMF.pure 3 := by
      simp [MCFamily.induce_chain_apply, F, r₀, PMF.pure_map]
    rw [hs, tsum_eq_single (3 : Fin 4) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp [hp0_3]
  have hp0_0 : reachProb (F.induce r₀) T 0 = 1 := by
    rw [reachProb_of_notMem_target _ (by simp [T])]
    have hs : (F.induce r₀).chain 0 = PMF.pure 1 := by
      simp [MCFamily.induce_chain_apply, F, r₀, PMF.pure_map]
    rw [hs, tsum_eq_single (1 : Fin 4) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp [hp0_1]
  have hp1_3 : reachProb (F.induce r₁) T 3 = 1 :=
    reachProb_of_mem_target _ (Set.mem_singleton 3)
  have hp1_1 : reachProb (F.induce r₁) T 1 = 0 := by
    refine reachProb_of_absorbing_notMem (F.induce r₁) ?_ (by simp [T])
    exact MC.IsAbsorbing.of_step_eq_pure
      (by simp [MCFamily.induce_chain_apply, F, r₁, PMF.pure_map])
  have hp1_2 : reachProb (F.induce r₁) T 2 = 1 := by
    rw [reachProb_of_notMem_target _ (by simp [T])]
    have hs : (F.induce r₁).chain 2 = PMF.pure 3 := by
      simp [MCFamily.induce_chain_apply, F, r₁, PMF.pure_map]
    rw [hs, tsum_eq_single (3 : Fin 4) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp [hp1_3]
  have hp1_0 : reachProb (F.induce r₁) T 0 = 1 := by
    rw [reachProb_of_notMem_target _ (by simp [T])]
    have hs : (F.induce r₁).chain 0 = PMF.pure 2 := by
      simp [MCFamily.induce_chain_apply, F, r₁, PMF.pure_map]
    rw [hs, tsum_eq_single (2 : Fin 4) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp [hp1_2]
  have hq_empty :
      reachProbReal ((F.induce r₀).reroute ∅ γ) (RerouteState.targetSet T) (.state 0) = 1 := by
    rw [reroute_reachProbReal_of_notMem _ γ (by simp [T]) (Set.notMem_empty 0)]
    simp [γ]
  have hq_single :
      reachProbReal ((F.induce r₀).reroute {0} γ) (RerouteState.targetSet T) (.state 0) = 0 := by
    rw [reachProbReal_eq_toReal,
      reroute_reachProb_of_mem_expanded _ γ (by simp [T]) (Set.mem_singleton 0)]
    have hstep : (F.induce r₀).chain 0 = PMF.pure 1 := by
      simp [MCFamily.induce_chain_apply, F, r₀, PMF.pure_map]
    rw [hstep, tsum_eq_single (1 : Fin 4) (fun x hx => by simp [PMF.pure_apply, hx])]
    simp only [PMF.pure_apply_self, one_mul]
    rw [reroute_reachProb_of_notMem _ γ (by simp [T]) (by simp)]
    simp [γ]
  refine ⟨F, R, r₀, T, γ, ∅, {0}, hR_sub, Or.inl rfl, Set.empty_subset _, ?_, ?_, ?_⟩
  · intro s r hr
    rcases hr with rfl | rfl
    · fin_cases s <;>
        simp [γ, reachProbReal_eq_toReal, hp0_0, hp0_1, hp0_2, hp0_3]
    · fin_cases s <;>
        simp [γ, reachProbReal_eq_toReal, hp1_0, hp1_1, hp1_2, hp1_3]
  · intro s
    fin_cases s
    · exact ⟨r₀, Or.inl rfl, by simp [γ, reachProbReal_eq_toReal, hp0_0]⟩
    · exact ⟨r₁, Or.inr rfl, by simp [γ, reachProbReal_eq_toReal, hp1_1]⟩
    · exact ⟨r₀, Or.inl rfl, by simp [γ, reachProbReal_eq_toReal, hp0_2]⟩
    · exact ⟨r₀, Or.inl rfl, by simp [γ, reachProbReal_eq_toReal, hp0_3]⟩
  · change reachProbReal ((F.induce r₀).reroute {0} γ) (RerouteState.targetSet T) (.state 0) <
      reachProbReal ((F.induce r₀).reroute ∅ γ) (RerouteState.targetSet T) (.state 0)
    rw [hq_empty, hq_single]
    norm_num

end Reroute

end Papers.arxiv_2101_12683
