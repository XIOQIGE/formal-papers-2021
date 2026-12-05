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

public import Papers.arxiv_2101_12683.Counterexample

import CslibFrontier.Foundations.Analysis.ENNRealTsum
import Mathlib.Tactic.Linarith

/-!
# Quotient MDP Abstraction and Reachability Bounds

This module formalizes Markov decision process (MDP) minimum and maximum reachability
probabilities via Bellman fixed points, proves soundness over all memoryless deterministic
schedulers, and establishes all required properties of quotient-MDP bounds `lb^ℛ` and `ub^ℛ`
from Section 4 ("Computing bounds", `main.tex:669-685`) and Section 5 (`main.tex:707-726`).

## Main definitions

* `mdpMinOp`, `mdpMaxOp`, `mdpMinReachProb`, `mdpMaxReachProb`: Bellman operators and least
  fixed points for minimum and maximum reachability probabilities in an `MDP`.
* `quotientLB`, `quotientUB`: quotient-MDP lower and upper bound vectors `lb^ℛ, ub^ℛ : S → [0, 1]`
  for a nonempty subfamily `R` of realizations (`main.tex:674-680`).
* `QuotientVerdict`, `quotientCheck`: deductive abstraction-oracle classification (`allSat`,
  `allUnsat`, `undecided`) of a subfamily `R` against a reachability property `φ`.

## Main results

* `mdpMinReachProb_le_scheduler`, `scheduler_le_mdpMaxReachProb`, `exists_optimal_min_scheduler`:
  MDP reachability bounds over all memoryless schedulers and attainment of the minimum.
* `quotientBounds_sound`, `quotientBounds_min_max`:
  `lb^ℛ(s) ≤ min_{r ∈ ℛ} ℙ[𝒟_r, s ⊨ ♢T] ≤ max_{r ∈ ℛ} ℙ[𝒟_r, s ⊨ ♢T] ≤ ub^ℛ(s)`
  (`main.tex:675-680`).
* `quotientBounds_mono_refinement`:
  `ℛ' ⊆ ℛ → lb^ℛ ≤ lb^{ℛ'} ∧ ub^{ℛ'} ≤ ub^ℛ` (`main.tex:682`, Property 1).
* `quotientBounds_singleton`:
  `lb^{{r}} = ub^{{r}} = (s ↦ ℙ[𝒟_r, s ⊨ ♢T])` (`main.tex:682`, Property 2).
* `quotientLB_subharmonic`, `quotientUB_superharmonic`, `reroute_reachProb_mono_set_quotientLB`,
  `reroute_reachProb_anti_set_quotientUB`: quotient-MDP bounds are Bellman sub- and superharmonic,
  making state expansion monotonically non-decreasing (safety) / non-increasing (liveness)
  (`main.tex:595`).
* `quotientCheck_allSat_sound`, `quotientCheck_allUnsat_sound`,
  `quotientCheck_undecided_nontrivial`: soundness of the abstraction oracle and guaranteed
  splittability of undecided subfamilies.

## References

* Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen,
  *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*, `arXiv:2101.12683` (2021).
-/

public section

open scoped ENNReal unitInterval

namespace Papers.arxiv_2101_12683

section MDPReachability

variable {S Act : Type*}

/-- Minimum Bellman operator for reachability to `T` in an MDP `M`. -/
noncomputable def mdpMinOp (M : MDP S Act) (T : Set S) : (S → ℝ≥0∞) →o (S → ℝ≥0∞) where
  toFun v s := by classical exact if s ∈ T then 1 else ⨅ a : Act, ∑' t, M.step s a t * v t
  monotone' _ _ huv s := by
    classical
    dsimp only
    split_ifs
    · exact le_rfl
    · exact iInf_mono fun a => tsum_le_tsum fun t => mul_le_mul_right (huv t) (M.step s a t)

/-- Maximum Bellman operator for reachability to `T` in an MDP `M`. -/
noncomputable def mdpMaxOp (M : MDP S Act) (T : Set S) : (S → ℝ≥0∞) →o (S → ℝ≥0∞) where
  toFun v s := by classical exact if s ∈ T then 1 else ⨆ a : Act, ∑' t, M.step s a t * v t
  monotone' _ _ huv s := by
    classical
    dsimp only
    split_ifs
    · exact le_rfl
    · exact iSup_mono fun a => tsum_le_tsum fun t => mul_le_mul_right (huv t) (M.step s a t)

theorem mdpMinOp_of_mem (M : MDP S Act) {T : Set S} (v : S → ℝ≥0∞) {s : S} (hs : s ∈ T) :
    mdpMinOp M T v s = 1 := by
  classical
  change (if s ∈ T then 1 else ⨅ a : Act, ∑' t, M.step s a t * v t) = 1
  simp [hs]

theorem mdpMinOp_of_notMem (M : MDP S Act) {T : Set S} (v : S → ℝ≥0∞) {s : S} (hs : s ∉ T) :
    mdpMinOp M T v s = ⨅ a : Act, ∑' t, M.step s a t * v t := by
  classical
  change (if s ∈ T then 1 else ⨅ a : Act, ∑' t, M.step s a t * v t) = _
  simp [hs]

theorem mdpMaxOp_of_mem (M : MDP S Act) {T : Set S} (v : S → ℝ≥0∞) {s : S} (hs : s ∈ T) :
    mdpMaxOp M T v s = 1 := by
  classical
  change (if s ∈ T then 1 else ⨆ a : Act, ∑' t, M.step s a t * v t) = 1
  simp [hs]

theorem mdpMaxOp_of_notMem (M : MDP S Act) {T : Set S} (v : S → ℝ≥0∞) {s : S} (hs : s ∉ T) :
    mdpMaxOp M T v s = ⨆ a : Act, ∑' t, M.step s a t * v t := by
  classical
  change (if s ∈ T then 1 else ⨆ a : Act, ∑' t, M.step s a t * v t) = _
  simp [hs]

/-- Minimum reachability probability in MDP `M`, defined as the least fixed point of `mdpMinOp`. -/
noncomputable def mdpMinReachProb (M : MDP S Act) (T : Set S) : S → ℝ≥0∞ :=
  OrderHom.lfp (mdpMinOp M T)

/-- Maximum reachability probability in MDP `M`, defined as the least fixed point of `mdpMaxOp`. -/
noncomputable def mdpMaxReachProb (M : MDP S Act) (T : Set S) : S → ℝ≥0∞ :=
  OrderHom.lfp (mdpMaxOp M T)

theorem mdpMinReachProb_bellman (M : MDP S Act) (T : Set S) :
    mdpMinOp M T (mdpMinReachProb M T) = mdpMinReachProb M T :=
  OrderHom.isFixedPt_lfp (mdpMinOp M T)

theorem mdpMaxReachProb_bellman (M : MDP S Act) (T : Set S) :
    mdpMaxOp M T (mdpMaxReachProb M T) = mdpMaxReachProb M T :=
  OrderHom.isFixedPt_lfp (mdpMaxOp M T)

theorem mdpMinReachProb_of_mem (M : MDP S Act) {T : Set S} {s : S} (hs : s ∈ T) :
    mdpMinReachProb M T s = 1 := by
  have h := congrFun (mdpMinReachProb_bellman M T) s
  rw [mdpMinOp_of_mem M _ hs] at h
  exact h.symm

theorem mdpMinReachProb_of_notMem (M : MDP S Act) {T : Set S} {s : S} (hs : s ∉ T) :
    mdpMinReachProb M T s = ⨅ a : Act, ∑' t, M.step s a t * mdpMinReachProb M T t := by
  have h := congrFun (mdpMinReachProb_bellman M T) s
  rw [mdpMinOp_of_notMem M _ hs] at h
  exact h.symm

theorem mdpMaxReachProb_of_mem (M : MDP S Act) {T : Set S} {s : S} (hs : s ∈ T) :
    mdpMaxReachProb M T s = 1 := by
  have h := congrFun (mdpMaxReachProb_bellman M T) s
  rw [mdpMaxOp_of_mem M _ hs] at h
  exact h.symm

theorem mdpMaxReachProb_of_notMem (M : MDP S Act) {T : Set S} {s : S} (hs : s ∉ T) :
    mdpMaxReachProb M T s = ⨆ a : Act, ∑' t, M.step s a t * mdpMaxReachProb M T t := by
  have h := congrFun (mdpMaxReachProb_bellman M T) s
  rw [mdpMaxOp_of_notMem M _ hs] at h
  exact h.symm

theorem mdpMinReachProb_le_one [Nonempty Act] (M : MDP S Act) (T : Set S) (s : S) :
    mdpMinReachProb M T s ≤ 1 := by
  have hle : mdpMinOp M T (fun _ => 1) ≤ fun _ => 1 := by
    intro u
    by_cases hu : u ∈ T
    · rw [mdpMinOp_of_mem M _ hu]
    · rw [mdpMinOp_of_notMem M _ hu]
      obtain ⟨a⟩ := ‹Nonempty Act›
      calc
        ⨅ b : Act, ∑' t, M.step u b t * 1 ≤ ∑' t, M.step u a t * 1 := iInf_le _ a
        _ = 1 := by simp [(M.step u a).tsum_coe]
  exact OrderHom.lfp_le (mdpMinOp M T) hle s

theorem mdpMaxReachProb_le_one (M : MDP S Act) (T : Set S) (s : S) :
    mdpMaxReachProb M T s ≤ 1 := by
  have hle : mdpMaxOp M T (fun _ => 1) ≤ fun _ => 1 := by
    intro u
    by_cases hu : u ∈ T
    · rw [mdpMaxOp_of_mem M _ hu]
    · rw [mdpMaxOp_of_notMem M _ hu]
      refine iSup_le fun a => ?_
      simp [(M.step u a).tsum_coe]
  exact OrderHom.lfp_le (mdpMaxOp M T) hle s

theorem mdpMinReachProb_ne_top [Nonempty Act] (M : MDP S Act) (T : Set S) (s : S) :
    mdpMinReachProb M T s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mdpMinReachProb_le_one M T s)

theorem mdpMaxReachProb_ne_top (M : MDP S Act) (T : Set S) (s : S) :
    mdpMaxReachProb M T s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mdpMaxReachProb_le_one M T s)

/-- `mdpMinReachProb` lower-bounds the reachability probability of every memoryless scheduler. -/
theorem mdpMinReachProb_le_scheduler [Countable S] (M : MDP S Act) (T : Set S)
    (sched : S → Act) (s : S) :
    mdpMinReachProb M T s ≤ reachProb (M.induceScheduler sched) T s := by
  have hpost : mdpMinOp M T (reachProb (M.induceScheduler sched) T) ≤
      reachProb (M.induceScheduler sched) T := by
    intro u
    by_cases hu : u ∈ T
    · rw [mdpMinOp_of_mem M _ hu, reachProb_of_mem_target _ hu]
    · rw [mdpMinOp_of_notMem M _ hu, reachProb_of_notMem_target _ hu]
      simpa [MDP.induceScheduler_chain] using
        iInf_le (fun a : Act => ∑' t, M.step u a t * reachProb (M.induceScheduler sched) T t)
          (sched u)
  exact OrderHom.lfp_le (mdpMinOp M T) hpost s

/-- `mdpMaxReachProb` upper-bounds the reachability probability of every memoryless scheduler. -/
theorem scheduler_le_mdpMaxReachProb [Countable S] (M : MDP S Act) (T : Set S)
    (sched : S → Act) (s : S) :
    reachProb (M.induceScheduler sched) T s ≤ mdpMaxReachProb M T s := by
  refine reachProb_le_of_superharmonic (M.induceScheduler sched) T ?_ ?_ s
  · intro u hu; rw [mdpMaxReachProb_of_mem M hu]
  · intro u hu
    rw [MDP.induceScheduler_chain, mdpMaxReachProb_of_notMem M hu]
    exact le_iSup (fun a : Act => ∑' t, M.step u a t * mdpMaxReachProb M T t) (sched u)

/-- On a finite nonempty action set, there exists a memoryless deterministic scheduler attaining
`mdpMinReachProb` simultaneously at every state. -/
theorem exists_optimal_min_scheduler [Countable S] [Finite Act] [Nonempty Act]
    (M : MDP S Act) (T : Set S) :
    ∃ sched : S → Act, ∀ s, reachProb (M.induceScheduler sched) T s = mdpMinReachProb M T s := by
  classical
  have _ : Fintype Act := Fintype.ofFinite Act
  have hex : ∀ s : S, ∃ a : Act,
      ∑' t, M.step s a t * mdpMinReachProb M T t =
        ⨅ b : Act, ∑' t, M.step s b t * mdpMinReachProb M T t := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun b : Act => ∑' t, M.step s b t * mdpMinReachProb M T t) Finset.univ_nonempty
    refine ⟨a, le_antisymm ?_ (iInf_le _ a)⟩
    exact le_iInf fun b => ha b (Finset.mem_univ b)
  choose sched hsched using hex
  refine ⟨sched, fun s => le_antisymm ?_ (mdpMinReachProb_le_scheduler M T sched s)⟩
  refine reachProb_le_of_superharmonic (M.induceScheduler sched) T ?_ ?_ s
  · intro u hu; rw [mdpMinReachProb_of_mem M hu]
  · intro u hu
    rw [MDP.induceScheduler_chain, mdpMinReachProb_of_notMem M hu, hsched u]

/-- Finite-action `ω`-continuity of `mdpMinOp` (value iteration converges to `mdpMinReachProb`). -/
theorem mdpMinOp_iSup [Finite Act] (M : MDP S Act) (T : Set S) {f : ℕ → S → ℝ≥0∞}
    (hf : Monotone f) :
    mdpMinOp M T (⨆ n, f n) = ⨆ n, mdpMinOp M T (f n) := by
  classical
  have _ : Fintype Act := Fintype.ofFinite Act
  funext s
  rw [iSup_apply]
  by_cases hs : s ∈ T
  · simp [mdpMinOp_of_mem M _ hs]
  · rw [mdpMinOp_of_notMem M _ hs]
    simp_rw [mdpMinOp_of_notMem M _ hs, iSup_apply]
    have hcomm : ∀ a : Act,
        ∑' t, M.step s a t * (⨆ n, f n t) = ⨆ n, ∑' t, M.step s a t * f n t := by
      intro a
      simp_rw [ENNReal.mul_iSup]
      exact ENNReal.tsum_iSup_of_monotone fun t _ _ hmn => mul_le_mul_right (hf hmn t) _
    simp_rw [hcomm]
    apply le_antisymm
    · refine le_of_forall_lt fun y hy => ?_
      by_cases hne : Nonempty Act
      · have hact : ∀ a : Act, ∃ n : ℕ, y < ∑' t, M.step s a t * f n t := fun a =>
          lt_iSup_iff.mp (lt_of_lt_of_le hy (iInf_le _ a))
        choose idx hidx using hact
        let N : ℕ := Finset.univ.sup idx
        have hlt : y < ⨅ a : Act, ∑' t, M.step s a t * f N t := by
          obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ
            (fun a : Act => ∑' t, M.step s a t * f N t) Finset.univ_nonempty
          have hinf : (⨅ a : Act, ∑' t, M.step s a t * f N t) =
              ∑' t, M.step s a₀ t * f N t :=
            le_antisymm (iInf_le _ a₀) (le_iInf fun a => ha₀ a (Finset.mem_univ a))
          rw [hinf]
          have hleN : idx a₀ ≤ N := Finset.le_sup (f := idx) (Finset.mem_univ a₀)
          exact lt_of_lt_of_le (hidx a₀)
            (tsum_le_tsum fun t => mul_le_mul_right (hf hleN t) _)
        exact lt_of_lt_of_le hlt (le_iSup (fun n => ⨅ a : Act, ∑' t, M.step s a t * f n t) N)
      · have _ : IsEmpty Act := not_nonempty_iff.mp hne
        simpa using hy
    · exact iSup_le fun n => iInf_mono fun a =>
        le_iSup (fun m => ∑' t, M.step s a t * f m t) n

/-- `ω`-continuity of `mdpMaxOp` (value iteration converges to `mdpMaxReachProb`). -/
theorem mdpMaxOp_iSup (M : MDP S Act) (T : Set S) {f : ℕ → S → ℝ≥0∞} (hf : Monotone f) :
    mdpMaxOp M T (⨆ n, f n) = ⨆ n, mdpMaxOp M T (f n) := by
  funext s
  rw [iSup_apply]
  by_cases hs : s ∈ T
  · simp [mdpMaxOp_of_mem M _ hs]
  · rw [mdpMaxOp_of_notMem M _ hs]
    simp_rw [mdpMaxOp_of_notMem M _ hs, iSup_apply]
    have hcomm : ∀ a : Act,
        ∑' t, M.step s a t * (⨆ n, f n t) = ⨆ n, ∑' t, M.step s a t * f n t := by
      intro a
      simp_rw [ENNReal.mul_iSup]
      exact ENNReal.tsum_iSup_of_monotone fun t _ _ hmn => mul_le_mul_right (hf hmn t) _
    simp_rw [hcomm]
    exact iSup_comm

end MDPReachability

/-! ### Quotient MDP bounds `lb^ℛ` and `ub^ℛ` (`main.tex:669-685`) -/

section QuotientBounds

variable {S K : Type*}

/-- Quotient-MDP lower bound vector `lb^ℛ : S → [0, 1]` for a nonempty subfamily `R`
(`main.tex:674-680`). -/
noncomputable def quotientLB (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) (s : S) : unitInterval :=
  have _ : Nonempty R := hR.to_subtype
  ⟨(mdpMinReachProb (F.quotientMDP R) T s).toReal,
    ENNReal.toReal_nonneg,
    by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (mdpMinReachProb_le_one _ T s)⟩

/-- Quotient-MDP upper bound vector `ub^ℛ : S → [0, 1]` for a nonempty subfamily `R`
(`main.tex:674-680`). -/
noncomputable def quotientUB (F : MCFamily S K) (R : Set (K → S)) (_hR : R.Nonempty)
    (T : Set S) (s : S) : unitInterval :=
  ⟨(mdpMaxReachProb (F.quotientMDP R) T s).toReal,
    ENNReal.toReal_nonneg,
    by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (mdpMaxReachProb_le_one _ T s)⟩

theorem quotientLB_val (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) (s : S) :
    (quotientLB F R hR T s : ℝ) = (mdpMinReachProb (F.quotientMDP R) T s).toReal := by rfl

theorem quotientUB_val (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) (s : S) :
    (quotientUB F R hR T s : ℝ) = (mdpMaxReachProb (F.quotientMDP R) T s).toReal := by rfl

theorem ofReal_quotientLB (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) (s : S) :
    ENNReal.ofReal (quotientLB F R hR T s : ℝ) = mdpMinReachProb (F.quotientMDP R) T s := by
  have _ : Nonempty R := hR.to_subtype
  rw [quotientLB_val]
  exact ENNReal.ofReal_toReal (mdpMinReachProb_ne_top _ T s)

theorem ofReal_quotientUB (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) (s : S) :
    ENNReal.ofReal (quotientUB F R hR T s : ℝ) = mdpMaxReachProb (F.quotientMDP R) T s := by
  rw [quotientUB_val]
  exact ENNReal.ofReal_toReal (mdpMaxReachProb_ne_top _ T s)

/-- **Soundness of quotient-MDP bounds (`main.tex:675-680`)**:
for every realization `r ∈ R` and every state `s ∈ S`,
`lb^ℛ(s) ≤ ℙ[𝒟_r, s ⊨ ♢T] ≤ ub^ℛ(s)`. -/
theorem quotientBounds_sound [Countable S] (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) {r : K → S} (hr : r ∈ R) (s : S) :
    (quotientLB F R hR T s : ℝ) ≤ reachProbReal (F.induce r) T s ∧
      reachProbReal (F.induce r) T s ≤ (quotientUB F R hR T s : ℝ) := by
  have _ : Nonempty R := hR.to_subtype
  have hconst : (F.quotientMDP R).induceScheduler (fun _ => ⟨r, hr⟩) = F.induce r :=
    F.quotientMDP_induceScheduler_const R ⟨r, hr⟩
  constructor
  · rw [quotientLB_val, reachProbReal_eq_toReal]
    refine ENNReal.toReal_mono (reachProb_ne_top _ _ _) ?_
    simpa [hconst] using mdpMinReachProb_le_scheduler (F.quotientMDP R) T (fun _ => ⟨r, hr⟩) s
  · rw [quotientUB_val, reachProbReal_eq_toReal]
    refine ENNReal.toReal_mono (mdpMaxReachProb_ne_top _ _ _) ?_
    simpa [hconst] using scheduler_le_mdpMaxReachProb (F.quotientMDP R) T (fun _ => ⟨r, hr⟩) s

/-- Explicit min/max chain (`main.tex:675-680`) for any finite nonempty subfamily `R`:
`lb^ℛ(s) ≤ min_{r ∈ ℛ} ℙ[𝒟_r, s ⊨ ♢T] ≤ max_{r ∈ ℛ} ℙ[𝒟_r, s ⊨ ♢T] ≤ ub^ℛ(s)`. -/
theorem quotientBounds_min_max [Countable S] (F : MCFamily S K) (R : Finset (K → S))
    (hR : R.Nonempty) (T : Set S) (s : S) :
    (quotientLB F (R : Set (K → S)) hR.to_set T s : ℝ) ≤
      R.inf' hR (fun r => reachProbReal (F.induce r) T s) ∧
    R.inf' hR (fun r => reachProbReal (F.induce r) T s) ≤
      R.sup' hR (fun r => reachProbReal (F.induce r) T s) ∧
    R.sup' hR (fun r => reachProbReal (F.induce r) T s) ≤
      (quotientUB F (R : Set (K → S)) hR.to_set T s : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.le_inf' hR _ fun r hr => (quotientBounds_sound F _ hR.to_set T hr s).1
  · obtain ⟨r₀, hr₀⟩ := hR
    exact le_trans (Finset.inf'_le (fun r => reachProbReal (F.induce r) T s) hr₀)
      (Finset.le_sup' (fun r => reachProbReal (F.induce r) T s) hr₀)
  · exact Finset.sup'_le hR _ fun r hr => (quotientBounds_sound F _ hR.to_set T hr s).2

/-- **Refinement monotonicity (`main.tex:682`, Property 1)**:
for nonempty `ℛ' ⊆ ℛ`, `lb^ℛ ≤ lb^{ℛ'}` and `ub^{ℛ'} ≤ ub^ℛ` pointwise on `S`. -/
theorem quotientBounds_mono_refinement (F : MCFamily S K) {R' R : Set (K → S)}
    (hsub : R' ⊆ R) (hR' : R'.Nonempty) (hR : R.Nonempty) (T : Set S) (s : S) :
    (quotientLB F R hR T s : ℝ) ≤ (quotientLB F R' hR' T s : ℝ) ∧
      (quotientUB F R' hR' T s : ℝ) ≤ (quotientUB F R hR T s : ℝ) := by
  have _ : Nonempty R := hR.to_subtype
  have _ : Nonempty R' := hR'.to_subtype
  have hlb_le : mdpMinReachProb (F.quotientMDP R) T ≤ mdpMinReachProb (F.quotientMDP R') T := by
    refine OrderHom.lfp_le (mdpMinOp (F.quotientMDP R) T) fun u => ?_
    by_cases hu : u ∈ T
    · rw [mdpMinOp_of_mem _ _ hu, mdpMinReachProb_of_mem _ hu]
    · rw [mdpMinOp_of_notMem _ _ hu, mdpMinReachProb_of_notMem _ hu]
      refine le_iInf fun ⟨r', hr'⟩ => ?_
      simpa [MCFamily.quotientMDP_step] using
        iInf_le (fun a : R => ∑' t, (F.quotientMDP R).step u a t *
          mdpMinReachProb (F.quotientMDP R') T t) ⟨r', hsub hr'⟩
  have hub_le : mdpMaxReachProb (F.quotientMDP R') T ≤ mdpMaxReachProb (F.quotientMDP R) T := by
    refine OrderHom.lfp_le (mdpMaxOp (F.quotientMDP R') T) fun u => ?_
    by_cases hu : u ∈ T
    · rw [mdpMaxOp_of_mem _ _ hu, mdpMaxReachProb_of_mem _ hu]
    · rw [mdpMaxOp_of_notMem _ _ hu, mdpMaxReachProb_of_notMem _ hu]
      refine iSup_le fun ⟨r', hr'⟩ => ?_
      simpa [MCFamily.quotientMDP_step] using
        le_iSup (fun a : R => ∑' t, (F.quotientMDP R).step u a t *
          mdpMaxReachProb (F.quotientMDP R) T t) ⟨r', hsub hr'⟩
  constructor
  · rw [quotientLB_val, quotientLB_val]
    exact ENNReal.toReal_mono (mdpMinReachProb_ne_top _ _ _) (hlb_le s)
  · rw [quotientUB_val, quotientUB_val]
    exact ENNReal.toReal_mono (mdpMaxReachProb_ne_top _ _ _) (hub_le s)

/-- **Singleton exactness (`main.tex:682`, Property 2)**:
for any realization `r`, `lb^{{r}} = ub^{{r}} = (s ↦ ℙ[𝒟_r, s ⊨ ♢T])`. -/
theorem quotientBounds_singleton [Countable S] (F : MCFamily S K) (r : K → S) (T : Set S)
    (s : S) :
    (quotientLB F {r} (Set.singleton_nonempty r) T s : ℝ) = reachProbReal (F.induce r) T s ∧
      (quotientUB F {r} (Set.singleton_nonempty r) T s : ℝ) = reachProbReal (F.induce r) T s := by
  have hsound := quotientBounds_sound F {r} (Set.singleton_nonempty r) T (Set.mem_singleton r) s
  have hmin_ge : reachProb (F.induce r) T s ≤ mdpMinReachProb (F.quotientMDP {r}) T s := by
    refine reachProb_le_of_superharmonic (F.induce r) T ?_ ?_ s
    · intro u hu; rw [mdpMinReachProb_of_mem _ hu]
    · intro u hu
      rw [mdpMinReachProb_of_notMem _ hu]
      refine le_iInf fun ⟨r', hr'⟩ => ?_
      have hr'eq : r' = r := Set.mem_singleton_iff.mp hr'
      subst hr'eq
      simp [MCFamily.quotientMDP_step, MCFamily.induce_chain_apply]
  have hmax_le : mdpMaxReachProb (F.quotientMDP {r}) T s ≤ reachProb (F.induce r) T s := by
    refine OrderHom.lfp_le (mdpMaxOp (F.quotientMDP {r}) T) (fun u => ?_) s
    by_cases hu : u ∈ T
    · rw [mdpMaxOp_of_mem _ _ hu, reachProb_of_mem_target _ hu]
    · rw [mdpMaxOp_of_notMem _ _ hu, reachProb_of_notMem_target _ hu]
      refine iSup_le fun ⟨r', hr'⟩ => ?_
      have hr'eq : r' = r := Set.mem_singleton_iff.mp hr'
      subst hr'eq
      simp [MCFamily.quotientMDP_step, MCFamily.induce_chain_apply]
  constructor
  · refine le_antisymm hsound.1 ?_
    rw [quotientLB_val, reachProbReal_eq_toReal]
    have _ : Nonempty ({r} : Set (K → S)) := (Set.singleton_nonempty r).to_subtype
    exact ENNReal.toReal_mono (mdpMinReachProb_ne_top _ _ _) hmin_ge
  · refine le_antisymm ?_ hsound.2
    rw [quotientUB_val, reachProbReal_eq_toReal]
    exact ENNReal.toReal_mono (reachProb_ne_top _ _ _) hmax_le

theorem quotientLB_eq_quotientUB_singleton [Countable S] (F : MCFamily S K) (r : K → S)
    (T : Set S) :
    quotientLB F {r} (Set.singleton_nonempty r) T =
      quotientUB F {r} (Set.singleton_nonempty r) T := by
  funext s
  apply Subtype.ext
  have h := quotientBounds_singleton F r T s
  exact h.1.trans h.2.symm

/-- Quotient-MDP lower bounds are Bellman subharmonic for every realization `r ∈ R`. -/
theorem quotientLB_subharmonic (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) {r : K → S} (hr : r ∈ R) :
    (F.induce r).IsSubharmonic T (quotientLB F R hR T) := by
  rw [MC.isSubharmonic_iff]
  intro s hsT
  simp_rw [ofReal_quotientLB]
  rw [mdpMinReachProb_of_notMem _ hsT]
  simpa [MCFamily.quotientMDP_step, MCFamily.induce_chain_apply] using
    iInf_le (fun a : R => ∑' t, (F.quotientMDP R).step s a t *
      mdpMinReachProb (F.quotientMDP R) T t) ⟨r, hr⟩

/-- Quotient-MDP upper bounds are Bellman superharmonic for every realization `r ∈ R`. -/
theorem quotientUB_superharmonic (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (T : Set S) {r : K → S} (hr : r ∈ R) :
    (F.induce r).IsSuperharmonic T (quotientUB F R hR T) := by
  rw [MC.isSuperharmonic_iff]
  intro s hsT
  simp_rw [ofReal_quotientUB]
  rw [mdpMaxReachProb_of_notMem _ hsT]
  simpa [MCFamily.quotientMDP_step, MCFamily.induce_chain_apply] using
    le_iSup (fun a : R => ∑' t, (F.quotientMDP R).step s a t *
      mdpMaxReachProb (F.quotientMDP R) T t) ⟨r, hr⟩

/-- **State-expansion monotonicity for quotient-MDP lower bounds (`main.tex:595`)**:
expanding states `C₁ ⊆ C₂` never decreases rerouted reachability probability when using `lb^ℛ`. -/
theorem reroute_reachProb_mono_set_quotientLB [Finite S] (F : MCFamily S K)
    (R : Set (K → S)) (hR : R.Nonempty) {r : K → S} (hr : r ∈ R)
    {C₁ C₂ : Set S} (hC : C₁ ⊆ C₂) (T : Set S) (s : S) :
    reachProbReal ((F.induce r).reroute C₁ (quotientLB F R hR T))
        (RerouteState.targetSet T) (.state s) ≤
      reachProbReal ((F.induce r).reroute C₂ (quotientLB F R hR T))
        (RerouteState.targetSet T) (.state s) :=
  reroute_reachProbReal_mono_set_of_subharmonic (F.induce r) hC (quotientLB F R hR T) T
    (fun u => (quotientBounds_sound F R hR T hr u).1) (quotientLB_subharmonic F R hR T hr) s

/-- **State-expansion antitonicity for quotient-MDP upper bounds**:
expanding states `C₁ ⊆ C₂` never increases rerouted reachability probability when using `ub^ℛ`. -/
theorem reroute_reachProb_anti_set_quotientUB [Countable S] (F : MCFamily S K)
    (R : Set (K → S)) (hR : R.Nonempty) {r : K → S} (hr : r ∈ R)
    {C₁ C₂ : Set S} (hC : C₁ ⊆ C₂) (T : Set S) (s : S) :
    reachProbReal ((F.induce r).reroute C₂ (quotientUB F R hR T))
        (RerouteState.targetSet T) (.state s) ≤
      reachProbReal ((F.induce r).reroute C₁ (quotientUB F R hR T))
        (RerouteState.targetSet T) (.state s) :=
  (reachProbReal_le_iff _ _ _ _ _ _).mpr
    (reroute_reachProb_anti_set_of_superharmonic (F.induce r) hC (quotientUB F R hR T) T
      (fun u => (quotientBounds_sound F R hR T hr u).2) (quotientUB_superharmonic F R hR T hr) s)

/-- Refining `R' ⊆ R` tightens the quotient-MDP bounds and thus strengthens safety/liveness
rerouting counterexample checks (`main.tex:724-726`). -/
theorem reroute_reachProb_mono_refinement_LB [Countable S] (F : MCFamily S K)
    {R' R : Set (K → S)} (hsub : R' ⊆ R) (hR' : R'.Nonempty) (hR : R.Nonempty)
    (r : K → S) (C : Set S) (T : Set S) (s : S) :
    reachProbReal ((F.induce r).reroute C (quotientLB F R hR T))
        (RerouteState.targetSet T) (.state s) ≤
      reachProbReal ((F.induce r).reroute C (quotientLB F R' hR' T))
        (RerouteState.targetSet T) (.state s) :=
  reroute_reachProbReal_mono_gamma (F.induce r) C
    (fun u => (quotientBounds_mono_refinement F hsub hR' hR T u).1) T s

theorem reroute_reachProb_anti_refinement_UB [Countable S] (F : MCFamily S K)
    {R' R : Set (K → S)} (hsub : R' ⊆ R) (hR' : R'.Nonempty) (hR : R.Nonempty)
    (r : K → S) (C : Set S) (T : Set S) (s : S) :
    reachProbReal ((F.induce r).reroute C (quotientUB F R' hR' T))
        (RerouteState.targetSet T) (.state s) ≤
      reachProbReal ((F.induce r).reroute C (quotientUB F R hR T))
        (RerouteState.targetSet T) (.state s) :=
  reroute_reachProbReal_mono_gamma (F.induce r) C
    (fun u => (quotientBounds_mono_refinement F hsub hR' hR T u).2) T s

/-! ### Deductive abstraction-oracle classification (`main.tex:707-711`) -/

/-- Outcome of the deductive quotient-MDP abstraction oracle on a subfamily `R`. -/
inductive QuotientVerdict where
  /-- Every realization `r ∈ R` satisfies `φ`. -/
  | allSat
  /-- No realization `r ∈ R` satisfies `φ` (`R` can be pruned). -/
  | allUnsat
  /-- Bounds straddle the threshold; `R` must be split or handed to CEGIS. -/
  | undecided
  deriving DecidableEq

/-- Deductive abstraction check of a nonempty subfamily `R` against property `φ` using
`quotientLB` and `quotientUB` at the initial state `F.init`. -/
noncomputable def quotientCheck (F : MCFamily S K) (R : Set (K → S)) (hR : R.Nonempty)
    (φ : ReachProp S) : QuotientVerdict := by
  classical
  exact match φ.dir with
    | .le =>
      if (quotientUB F R hR φ.target F.init : ℝ) ≤ (φ.threshold : ℝ) then .allSat
      else if (φ.threshold : ℝ) < (quotientLB F R hR φ.target F.init : ℝ) then .allUnsat
      else .undecided
    | .ge =>
      if (φ.threshold : ℝ) ≤ (quotientLB F R hR φ.target F.init : ℝ) then .allSat
      else if (quotientUB F R hR φ.target F.init : ℝ) < (φ.threshold : ℝ) then .allUnsat
      else .undecided

/-- Soundness of `allSat`: every realization in `R` satisfies `φ` (`main.tex:711`). -/
theorem quotientCheck_allSat_sound [Countable S] (F : MCFamily S K) (R : Set (K → S))
    (hR : R.Nonempty) (φ : ReachProp S) (h : quotientCheck F R hR φ = .allSat) :
    ∀ r ∈ R, (F.induce r).Satisfies φ := by
  classical
  intro r hr
  have hsound := quotientBounds_sound F R hR φ.target hr F.init
  rw [MC.satisfies_iff, MCFamily.induce_init, MC.satisfiesAt_iff]
  unfold quotientCheck at h
  cases hdir : φ.dir with
  | le =>
    rw [hdir] at h
    dsimp only at h
    rw [ReachProp.holdsReal_le hdir]
    split_ifs at h with h1 h2
    exact le_trans hsound.2 h1
  | ge =>
    rw [hdir] at h
    dsimp only at h
    rw [ReachProp.holdsReal_ge hdir]
    split_ifs at h with h1 h2
    exact le_trans h1 hsound.1

/-- Soundness of `allUnsat`: no realization in `R` satisfies `φ` (`main.tex:707`). -/
theorem quotientCheck_allUnsat_sound [Countable S] (F : MCFamily S K) (R : Set (K → S))
    (hR : R.Nonempty) (φ : ReachProp S) (h : quotientCheck F R hR φ = .allUnsat) :
    ∀ r ∈ R, ¬ (F.induce r).Satisfies φ := by
  classical
  intro r hr hsat
  have hsound := quotientBounds_sound F R hR φ.target hr F.init
  rw [MC.satisfies_iff, MCFamily.induce_init, MC.satisfiesAt_iff] at hsat
  unfold quotientCheck at h
  cases hdir : φ.dir with
  | le =>
    rw [hdir] at h
    dsimp only at h
    rw [ReachProp.holdsReal_le hdir] at hsat
    split_ifs at h with h1 h2
    linarith [hsound.1]
  | ge =>
    rw [hdir] at h
    dsimp only at h
    rw [ReachProp.holdsReal_ge hdir] at hsat
    split_ifs at h with h1 h2
    linarith [hsound.2]

/-- By singleton exactness (`main.tex:682`), any `undecided` subfamily has at least two distinct
realizations and can therefore always be refined by splitting. -/
theorem quotientCheck_undecided_nontrivial [Countable S] (F : MCFamily S K) (R : Set (K → S))
    (hR : R.Nonempty) (φ : ReachProp S) (h : quotientCheck F R hR φ = .undecided) :
    R.Nontrivial := by
  classical
  by_contra hnot
  obtain ⟨r, hr⟩ := hR
  have hsub : R = {r} := by
    ext r'
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hr'
      by_contra hne
      exact hnot ⟨r', hr', r, hr, hne⟩
    · rintro rfl; exact hr
  subst hsub
  have heq := quotientBounds_singleton F r φ.target F.init
  unfold quotientCheck at h
  cases hdir : φ.dir with
  | le =>
    rw [hdir] at h
    dsimp only at h
    split_ifs at h with h1 h2
    linarith [heq.1, heq.2]
  | ge =>
    rw [hdir] at h
    dsimp only at h
    split_ifs at h with h1 h2
    linarith [heq.1, heq.2]

end QuotientBounds

end Papers.arxiv_2101_12683
