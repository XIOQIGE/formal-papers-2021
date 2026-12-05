module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, George Christodoulou,
   Nicos Protopapas, "Impartial selection with prior information", arXiv:2102.09002v1,
   https://arxiv.org/abs/2102.09002v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09002.Defs
public import Papers.arxiv_2102_09002.TailInequalities
import Papers.arxiv_2102_09002.ConstantMechanism
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Section 6, Appendix A, and Joint Non-Vacuity Witnesses

This module formalizes Section 6 and Appendix A of Caragiannis, Christodoulou, and Protopapas
(`arXiv:2102.09002`, `main.tex:986-1068`), together with non-degenerate joint non-vacuity witnesses:

- **Theorem 21 (`\label{thm:lb-opinion-poll}`, `avd_opinionPoll_lower_bound`)**: Via a
  twin-doubling construction over `n + 1` nodes (`n ≥ 161`, both even and odd sizes), AVD has
  expected additive approximation `Ω(√(n ln n))` on opinion poll instances for every choice of
  default node.
- **Theorem 22 (Appendix A, `impartial_approx_ratio_lower_bound`)**: For every `ε > 0`, no
  impartial (possibly randomized, possibly non-selecting) mechanism achieves multiplicative
  approximation ratio better than `2 - ε` against all uniform priors.
- **Appendix A Example 1 (`\label{ex:1}`)**:
  - `example1_literal_avd_approx_eq_zero`: Disproof showing that on the literal `(8k + 2)`-node
    correlated instance of `main.tex:1065-1067`, AVD achieves expected additive approximation `0`
    (not `k`) for every `k ≥ 1` and every default node `t`.
  - `example1_repaired_avd_approx_ge` & `example1_repaired_avd_approx_eq`: Repaired `(8k + 4)`-node
    twin-candidate correlated instance where AVD always returns the default node `t` and has
    expected additive approximation at least `k` (and exactly `k` for an optimal default node).
- **Non-vacuity witnesses**: Explicit non-degenerate (`|V| ≥ 4`) instances satisfying all
  preconditions of our main mechanisms and theorems.
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace Papers.arxiv_2102_09002

public section

/-! ### Section 6: `Ω(√(n ln n))` lower bound for AVD on opinion poll instances -/

/-- The empty outgoing vote set approving no candidate. -/
private def emptyOutVotes {V : Type*} (u : V) : OutVotes V u where
  approves := fun _ ↦ False
  not_self := id

/-- Lifts an outgoing vote set of original voter `i : Fin m` into `Fin (n + 1)` by approving
both twins `2 * j` and `2 * j + 1` whenever `i` approves `j`. -/
private def twinLiftOutVotes {n m : ℕ} (u : Fin (n + 1)) (hu : u.val < 2 * m)
    (x : OutVotes (Fin m) ⟨u.val / 2, by omega⟩) : OutVotes (Fin (n + 1)) u where
  approves v := ∃ hv : v.val < 2 * m, x.approves ⟨v.val / 2, by omega⟩
  not_self := by
    rintro ⟨_, hx⟩
    exact x.not_self hx

private theorem twinLiftOutVotes_injective {n m : ℕ} (hm : 2 * m ≤ n + 1) (u : Fin (n + 1))
    (hu : u.val < 2 * m) :
    Function.Injective (twinLiftOutVotes u hu) := by
  intro x₁ x₂ h
  ext j
  have hv : 2 * j.val < 2 * m := by omega
  let v : Fin (n + 1) := ⟨2 * j.val, by omega⟩
  have heq := iff_of_eq (congrArg (fun y : OutVotes (Fin (n + 1)) u ↦ y.approves v) h)
  have hv_lt : v.val < 2 * m := hv
  have hdiv : (⟨v.val / 2, by omega⟩ : Fin m) = j := by
    ext; simp [v]
  simpa [twinLiftOutVotes, hv_lt, hdiv] using heq

/-- Twin-doubling profile lift from `Fin m` to `Fin (n + 1)`:
voter `2 * i` approves both `2 * j` and `2 * j + 1` iff `G.Adj i j`, while odd voters `2 * i + 1`
and any leftover dummy node `≥ 2 * m` have no outgoing edges (`main.tex:994-1001`). -/
private def twinLiftProfile {n m : ℕ} (G : NominationProfile (Fin m)) :
    NominationProfile (Fin (n + 1)) where
  Adj u v := ∃ (hu : u.val < 2 * m) (hv : v.val < 2 * m),
    u.val % 2 = 0 ∧ G.Adj ⟨u.val / 2, by omega⟩ ⟨v.val / 2, by omega⟩
  loopless u := by
    rintro ⟨_, _, _, hadj⟩
    exact G.loopless _ hadj

private theorem twinLiftProfile_injective {n m : ℕ} (hm : 2 * m ≤ n + 1) :
    Function.Injective (twinLiftProfile (n := n) (m := m)) := by
  intro G₁ G₂ h
  ext i j
  let u : Fin (n + 1) := ⟨2 * i.val, by omega⟩
  let v : Fin (n + 1) := ⟨2 * j.val, by omega⟩
  have heq := iff_of_eq (congrArg (fun H : NominationProfile (Fin (n + 1)) ↦ H.Adj u v) h)
  have hu : u.val < 2 * m := by simp [u]
  have hv : v.val < 2 * m := by simp [v]
  have heven : u.val % 2 = 0 := by simp [u]
  have hdiv_u : (⟨u.val / 2, by omega⟩ : Fin m) = i := by ext; simp [u]
  have hdiv_v : (⟨v.val / 2, by omega⟩ : Fin m) = j := by ext; simp [v]
  simpa [twinLiftProfile, hu, hv, heven, hdiv_u, hdiv_v] using heq

/-- Per-voter opinion poll distribution for the twin-doubling construction on `Fin (n + 1)`. -/
private noncomputable def twinPollVoter (n : ℕ) :
    ∀ u : Fin (n + 1), Measure (OutVotes (Fin (n + 1)) u) := fun u ↦
  let m : ℕ := (n + 1) / 2
  if h : u.val < 2 * m ∧ u.val % 2 = 0 then
    (aprioriVoterMeasure (V := Fin m) (fun _ ↦ halfI) ⟨u.val / 2, by omega⟩).map
      (twinLiftOutVotes u h.1)
  else
    Measure.dirac (emptyOutVotes u)

/-- Every voter distribution in `twinPollVoter n` is a probability measure. -/
private theorem isProbabilityMeasure_twinPollVoter (n : ℕ) (u : Fin (n + 1)) :
    IsProbabilityMeasure (twinPollVoter n u) := by
  unfold twinPollVoter
  dsimp only
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  · infer_instance

/-- The twin-doubling opinion poll measure equals the pushforward of `uniformMeasure halfI` on
`Fin ((n + 1) / 2)` under `twinLiftProfile`. -/
private theorem opinionPollMeasure_twinPollVoter_eq_map (n : ℕ) :
    opinionPollMeasure (twinPollVoter n) =
      (uniformMeasure (V := Fin ((n + 1) / 2)) halfI).map
        (twinLiftProfile (n := n) (m := (n + 1) / 2)) := by
  set m : ℕ := (n + 1) / 2
  have hm : 2 * m ≤ n + 1 := Nat.mul_div_le (n + 1) 2
  have : ∀ u, IsProbabilityMeasure (twinPollVoter n u) := isProbabilityMeasure_twinPollVoter n
  refine Measure.ext_of_singleton fun H ↦ ?_
  rw [opinionPollMeasure_singleton,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton H)]
  by_cases hmem : ∃ G : NominationProfile (Fin m), twinLiftProfile (n := n) G = H
  · obtain ⟨G, rfl⟩ := hmem
    have hpre : twinLiftProfile (n := n) ⁻¹' {twinLiftProfile (n := n) G} = {G} := by
      ext G'
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (twinLiftProfile_injective hm).eq_iff
    rw [hpre, uniformMeasure_eq_apriori, aprioriPopularityMeasure_eq_opinionPoll,
      opinionPollMeasure_singleton]
    have hfactor : ∀ u : Fin (n + 1),
        twinPollVoter n u {(twinLiftProfile (n := n) G).outVotes u} =
          if h : u.val < 2 * m ∧ u.val % 2 = 0 then
            aprioriVoterMeasure (V := Fin m) (fun _ ↦ halfI) ⟨u.val / 2, by omega⟩
              {G.outVotes _}
          else 1 := by
      intro u
      unfold twinPollVoter
      dsimp only
      split_ifs with hu
      · rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
        have hout : (twinLiftProfile (n := n) G).outVotes u =
            twinLiftOutVotes u hu.1 (G.outVotes ⟨u.val / 2, by omega⟩) := by
          ext v
          rw [NominationProfile.outVotes_approves]
          dsimp only [m]
          simp only [twinLiftProfile, twinLiftOutVotes, NominationProfile.outVotes_approves,
            hu.1, hu.2, true_and, exists_true_left]
        rw [hout]
        have hpre_u : twinLiftOutVotes u hu.1 ⁻¹'
            {twinLiftOutVotes u hu.1 (G.outVotes _)} =
            {G.outVotes _} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact (twinLiftOutVotes_injective hm u hu.1).eq_iff
        rw [hpre_u]
      · have hempty : (twinLiftProfile (n := n) G).outVotes u = emptyOutVotes u := by
          ext v
          rw [NominationProfile.outVotes_approves]
          simp only [twinLiftProfile, emptyOutVotes, iff_false]
          rintro ⟨hu1, _, hu2, _⟩
          exact hu ⟨hu1, hu2⟩
        rw [hempty, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
    simp_rw [hfactor]
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun u : Fin (n + 1) ↦ u.val < 2 * m ∧ u.val % 2 = 0
    have hprod_S :
        (∏ u : Fin (n + 1),
          if h : u.val < 2 * m ∧ u.val % 2 = 0 then
            aprioriVoterMeasure (V := Fin m) (fun _ ↦ halfI) ⟨u.val / 2, by omega⟩
              {G.outVotes _}
          else 1) =
        ∏ u ∈ S,
          if h : u.val < 2 * m ∧ u.val % 2 = 0 then
            aprioriVoterMeasure (V := Fin m) (fun _ ↦ halfI) ⟨u.val / 2, by omega⟩
              {G.outVotes _}
          else 1 := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      intro u _ huS
      have hnot : ¬ (u.val < 2 * m ∧ u.val % 2 = 0) := by
        simpa [S] using huS
      exact dite_eq_right_of_eq_false (eq_false hnot)
    rw [hprod_S]
    refine Finset.prod_bij
      (fun (u : Fin (n + 1)) (hu : u ∈ S) ↦
        (⟨u.val / 2, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          omega⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have hval : u₁.val / 2 = u₂.val / 2 := congrArg Fin.val heq
      ext; omega
    · intro i _
      let u : Fin (n + 1) := ⟨2 * i.val, by omega⟩
      have huS : u ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, u]
        omega
      refine ⟨u, huS, by ext; simp [u]⟩
    · intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact dite_eq_left_of_eq_true (eq_true hu)
  · have hpre_empty : twinLiftProfile (n := n) (m := m) ⁻¹' {H} = ∅ := by
      ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hmem ⟨G, h⟩
    rw [hpre_empty, measure_empty]
    -- Some voter `u` has `H.outVotes u` outside the support of `twinPollVoter n u`
    suffices hzero : ∃ u : Fin (n + 1), twinPollVoter n u {H.outVotes u} = 0 by
      obtain ⟨u, hu⟩ := hzero
      exact Finset.prod_eq_zero (Finset.mem_univ u) hu
    by_contra hall
    push Not at hall
    -- Reconstruct `G` from `H`'s even voters in `< 2 * m`
    have hrec : ∀ u : Fin (n + 1),
        (∀ hu : u.val < 2 * m ∧ u.val % 2 = 0,
          ∃ x : OutVotes (Fin m) ⟨u.val / 2, by omega⟩,
            twinLiftOutVotes u hu.1 x = H.outVotes u) ∧
        (¬ (u.val < 2 * m ∧ u.val % 2 = 0) → H.outVotes u = emptyOutVotes u) := by
      intro u
      have hne := hall u
      unfold twinPollVoter at hne
      dsimp only at hne
      constructor
      · intro hu
        rw [dite_eq_left_of_eq_true (eq_true hu),
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)] at hne
        have hne_set : (twinLiftOutVotes u hu.1 ⁻¹' {H.outVotes u}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hne
          exact hne rfl
        obtain ⟨x, hx⟩ := hne_set
        exact ⟨x, hx⟩
      · intro hnot
        rw [dite_eq_right_of_eq_false (eq_false hnot),
          Measure.dirac_apply' _ (measurableSet_singleton _)] at hne
        by_contra hdiff
        have : emptyOutVotes u ∉ ({H.outVotes u} : Set (OutVotes (Fin (n + 1)) u)) := fun h ↦
          hdiff (Set.mem_singleton_iff.mp h).symm
        simp [Set.indicator_of_notMem this] at hne
    let G : NominationProfile (Fin m) :=
      { Adj := fun i j ↦ H.Adj ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩
        loopless := fun i ↦ H.loopless ⟨2 * i.val, by omega⟩ }
    apply hmem
    refine ⟨G, ?_⟩
    ext u v
    by_cases hu : u.val < 2 * m ∧ u.val % 2 = 0
    · obtain ⟨x, hx⟩ := (hrec u).1 hu
      have hxu : ∀ w : Fin (n + 1), H.Adj u w ↔
          ∃ hw : w.val < 2 * m, x.approves ⟨w.val / 2, by omega⟩ := fun w ↦ by
        have h1 := iff_of_eq (congrArg (fun y : OutVotes (Fin (n + 1)) u ↦ y.approves w) hx)
        rw [NominationProfile.outVotes_approves] at h1
        exact h1.symm
      rw [hxu v]
      simp only [twinLiftProfile, hu.1, hu.2, true_and, exists_true_left, G]
      have heq_u : (⟨2 * (u.val / 2), by omega⟩ : Fin (n + 1)) = u := by
        ext; dsimp only; omega
      constructor
      · rintro ⟨hv, hG⟩
        refine ⟨hv, ?_⟩
        rw [heq_u, hxu ⟨2 * (v.val / 2), by omega⟩] at hG
        obtain ⟨_, hxv⟩ := hG
        have hdiv : (⟨2 * (v.val / 2) / 2, by omega⟩ : Fin m) = ⟨v.val / 2, by omega⟩ := by
          ext; simp
        rwa [hdiv] at hxv
      · rintro ⟨hv, hxv⟩
        refine ⟨hv, ?_⟩
        rw [heq_u, hxu ⟨2 * (v.val / 2), by omega⟩]
        refine ⟨by dsimp only; omega, ?_⟩
        have hdiv : (⟨2 * (v.val / 2) / 2, by omega⟩ : Fin m) = ⟨v.val / 2, by omega⟩ := by
          ext; simp
        rwa [hdiv]
    · have hempty := (hrec u).2 hu
      have hfalse : ¬ H.Adj u v := by
        have h1 := iff_of_eq (congrArg (fun y : OutVotes (Fin (n + 1)) u ↦ y.approves v) hempty)
        rw [NominationProfile.outVotes_approves] at h1
        exact h1.mp
      simp only [twinLiftProfile, hfalse, iff_false]
      rintro ⟨hu1, _, hu2, _⟩
      exact hu ⟨hu1, hu2⟩

/-- In any twin-lifted profile, no node beats all other nodes, so AVD returns `t` for every `t`. -/
private theorem avd_twinLiftProfile_eq_default {n m : ℕ} (hm : 2 * m ≤ n + 1) (hm1 : 1 ≤ m)
    (G : NominationProfile (Fin m)) (t : Fin (n + 1)) :
    avd t (twinLiftProfile (n := n) G) = t := by
  classical
  apply avd_eq_default_of_not_exists_beatsAll
  rintro ⟨w, hw⟩
  by_cases hwm : w.val < 2 * m
  · -- Compare `w` against its twin `w'`
    let w' : Fin (n + 1) :=
      if h : w.val % 2 = 0 then ⟨w.val + 1, by omega⟩ else ⟨w.val - 1, by omega⟩
    have hw'_ne : w' ≠ w := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [w'] at hval
      split_ifs at hval <;> simp only at hval <;> omega
    have hw'_lt : w'.val < 2 * m := by
      dsimp only [w']; split_ifs <;> simp only <;> omega
    have hw'_div : w'.val / 2 = w.val / 2 := by
      dsimp only [w']; split_ifs <;> simp only <;> omega
    have hbeat := (beatsAll_iff t (twinLiftProfile (n := n) G) w).mp hw w' hw'_ne
    rw [beats_iff] at hbeat
    have hdeg_eq :
        inDegreeOn (twinLiftProfile (n := n) G) (Finset.univ \ {w, w', t}) w =
        inDegreeOn (twinLiftProfile (n := n) G) (Finset.univ \ {w, w', t}) w' := by
      rw [inDegreeOn_eq_card_filter, inDegreeOn_eq_card_filter]
      congr 1
      refine Finset.filter_congr fun u _ ↦ ?_
      simp only [twinLiftProfile, hwm, hw'_lt, exists_true_left]
      have hfin : (⟨w.val / 2, by omega⟩ : Fin m) = ⟨w'.val / 2, by omega⟩ := by
        ext; exact hw'_div.symm
      rw [hfin]
    omega
  · -- `w` is an isolated dummy node with in-degree `0`, so it cannot beat `⟨0, _⟩`
    let v₀ : Fin (n + 1) := ⟨0, by omega⟩
    have hv₀_ne : v₀ ≠ w := by
      intro heq; have hval := congrArg Fin.val heq; simp only [v₀] at hval; omega
    have hbeat := (beatsAll_iff t (twinLiftProfile (n := n) G) w).mp hw v₀ hv₀_ne
    rw [beats_iff] at hbeat
    have hw_zero : inDegreeOn (twinLiftProfile (n := n) G) (Finset.univ \ {w, v₀, t}) w = 0 := by
      rw [inDegreeOn_eq_card_filter]
      have hempty : ((Finset.univ \ ({w, v₀, t} : Finset (Fin (n + 1)))).filter
          fun u ↦ (twinLiftProfile (n := n) G).Adj u w) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; rintro ⟨_, hw_lt, _⟩; exact hwm hw_lt
      simp [hempty]
    omega

/-- In-degree of any node `v` with `v.val < 2 * m` in `twinLiftProfile G` equals
`inDegree G ⟨v.val / 2, _⟩`. -/
private theorem inDegree_twinLiftProfile_of_lt {n m : ℕ} (hm : 2 * m ≤ n + 1)
    (G : NominationProfile (Fin m)) (v : Fin (n + 1)) (hv : v.val < 2 * m) :
    inDegree (twinLiftProfile (n := n) G) v = inDegree G ⟨v.val / 2, by omega⟩ := by
  classical
  rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
  refine Finset.card_bij
    (fun (u : Fin (n + 1))
      (hu : u ∈ Finset.univ.filter fun u ↦ (twinLiftProfile (n := n) G).Adj u v) ↦
      (⟨u.val / 2, by
        have h' : (twinLiftProfile (n := n) G).Adj u v := (Finset.mem_filter.mp hu).2
        obtain ⟨hu_lt, _⟩ := h'
        omega⟩ : Fin m)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twinLiftProfile, hv,
      exists_true_left] at hu ⊢
    obtain ⟨_, _, hadj⟩ := hu
    exact hadj
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twinLiftProfile, hv,
      exists_true_left] at hu₁ hu₂
    obtain ⟨_, h1e, _⟩ := hu₁
    obtain ⟨_, h2e, _⟩ := hu₂
    have hval : u₁.val / 2 = u₂.val / 2 := by simpa using congrArg Fin.val heq
    ext; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let u : Fin (n + 1) := ⟨2 * i.val, by omega⟩
    have hu_lt : u.val < 2 * m := by simp [u]
    have hu_mem : u ∈ Finset.univ.filter fun u ↦ (twinLiftProfile (n := n) G).Adj u v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, twinLiftProfile, hv,
        exists_true_left]
      refine ⟨hu_lt, by simp [u], ?_⟩
      have hdiv : (⟨u.val / 2, by omega⟩ : Fin m) = i := by ext; simp [u]
      rwa [hdiv]
    refine ⟨u, hu_mem, by ext; simp [u]⟩

/-- **Theorem 21 (`\label{thm:lb-opinion-poll}`, `main.tex:994-1009`)**:
When applied on opinion poll instances over `n + 1` nodes (`n ≥ 161`), AVD has expected additive
approximation `Ω(√(n ln n))` (explicitly at least `(1 / 12) √(n ln n)`) for every choice of
default winner `t`. -/
theorem avd_opinionPoll_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∃ (P : ∀ i : Fin (n + 1), Measure (OutVotes (Fin (n + 1)) i)),
        (∀ i, IsProbabilityMeasure (P i)) ∧
        ∀ (t : Fin (n + 1)),
          c * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
            expectedAdditiveApprox (opinionPollMeasure P) (avd t) := by
  refine ⟨1 / 12, by norm_num, 161, fun n hn ↦
    ⟨twinPollVoter n, isProbabilityMeasure_twinPollVoter n, fun t ↦ ?_⟩⟩
  set m : ℕ := (n + 1) / 2
  have hm : 2 * m ≤ n + 1 := Nat.mul_div_le (n + 1) 2
  have hm81 : 81 ≤ m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let t₀ : Fin m := if h : t.val < 2 * m then ⟨t.val / 2, by omega⟩ else ⟨0, by omega⟩
  have hpt : ∀ G : NominationProfile (Fin m),
      (additiveApprox (constMech t₀) G : ℝ) ≤
        (additiveApprox (avd t) (twinLiftProfile (n := n) G) : ℝ) := by
    intro G
    rw [additiveApprox_eq_sub, additiveApprox_eq_sub, constMech_apply,
      avd_twinLiftProfile_eq_default hm (by omega) G t]
    have hmax_ge : maxInDegree G ≤ maxInDegree (twinLiftProfile (n := n) G) := by
      obtain ⟨j, hj⟩ := exists_inDegree_eq_maxInDegree G
      let v : Fin (n + 1) := ⟨2 * j.val, by omega⟩
      have hv : v.val < 2 * m := by simp [v]
      have hdeg := inDegree_twinLiftProfile_of_lt hm G v hv
      have hdiv : (⟨v.val / 2, by omega⟩ : Fin m) = j := by ext; simp [v]
      rw [hdiv, hj] at hdeg
      exact hdeg ▸ inDegree_le_maxInDegree (twinLiftProfile (n := n) G) v
    have ht_le : inDegree (twinLiftProfile (n := n) G) t ≤ inDegree G t₀ := by
      by_cases htm : t.val < 2 * m
      · have ht₀ : t₀ = ⟨t.val / 2, by omega⟩ := dite_eq_left_of_eq_true (eq_true htm)
        rw [ht₀, inDegree_twinLiftProfile_of_lt hm G t htm]
      · have hzero : inDegree (twinLiftProfile (n := n) G) t = 0 := by
          classical
          rw [inDegree_eq_card_filter]
          have hempty : (Finset.univ.filter fun u ↦ (twinLiftProfile (n := n) G).Adj u t) = ∅ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨_, ht_lt, _⟩; exact htm ht_lt
          simp [hempty]
        rw [hzero]; exact Nat.zero_le _
    exact Nat.cast_le.mpr (by omega)
  have hred : expectedAdditiveApprox (uniformMeasure (V := Fin m) halfI) (constMech t₀) ≤
      expectedAdditiveApprox (opinionPollMeasure (twinPollVoter n)) (avd t) := by
    rw [expectedAdditiveApprox_eq_integral, expectedAdditiveApprox_eq_integral,
      opinionPollMeasure_twinPollVoter_eq_map n,
      integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hconst_lb := constantMechanism_uniform_expectedAdditiveApprox_ge (V := Fin m)
    (by simp; omega) t₀
  simp only [Fintype.card_fin] at hconst_lb
  set k : ℕ := m - 1
  have hk80 : 80 ≤ k := by omega
  have hkr : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk80
  have hnr : (161 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkn : (n : ℝ) ≤ 2 * (k : ℝ) + 2 := by
    have : n ≤ 2 * k + 2 := by omega
    exact_mod_cast this
  have hlog_cmp : (3 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (k : ℝ) := by
    have hpow : (n : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
      have h1 : (n : ℝ) ≤ (81 / 40 : ℝ) * (k : ℝ) := by linarith
      calc (n : ℝ) ^ 3 ≤ ((81 / 40 : ℝ) * (k : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by linarith) h1 3
        _ = (81 / 40 : ℝ) ^ 3 * (k : ℝ) ^ 3 := by ring
        _ ≤ 80 * (k : ℝ) ^ 3 := by
            refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hkr (by positivity)
        _ = (k : ℝ) ^ 4 := by ring
    have hlog_pow : Real.log ((n : ℝ) ^ 3) ≤ Real.log ((k : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  have hprod_cmp : (1 / 4 : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ) * Real.log (k : ℝ) := by
    have hk_ge : (40 / 81 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    calc (1 / 4 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))
        ≤ ((40 / 81 : ℝ) * (n : ℝ)) * ((3 / 4 : ℝ) * Real.log (n : ℝ)) := by nlinarith
      _ ≤ (k : ℝ) * Real.log (k : ℝ) :=
          mul_le_mul hk_ge hlog_cmp (by positivity) (by positivity)
  have hsqrt_cmp : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
    calc (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
        = Real.sqrt ((1 / 4 : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num), ← Real.sqrt_mul (by norm_num)]
          norm_num
      _ ≤ Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := Real.sqrt_le_sqrt hprod_cmp
  linarith [hconst_lb, hred, hsqrt_cmp]

/-! ### Appendix A, Part 1: Multiplicative approximation ratio lower bound (`main.tex:1042-1061`) -/

/-- Expected in-degree `E_{G ~ P}[d_{f(G)}(G)]` of a randomized selection mechanism `f`
(possibly returning `none`, contributing `0` to the expected in-degree; `main.tex:1046, 1060`). -/
noncomputable def randomizedExpectedInDegree {V : Type*} [Fintype V]
    (P : Measure (NominationProfile V)) (f : RandomizedMechanism V) : ℝ :=
  ∫ G, (∑ v : V, (f G (some v)).toReal * (inDegree G v : ℝ)) ∂P

/-- Multiplicative approximation ratio `ρ = E[Δ(G)] / E[d_{f(G)}(G)]` (`main.tex:1046`). -/
noncomputable def approxRatio {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) (f : RandomizedMechanism V) : ℝ :=
  (∫ G, (maxInDegree G : ℝ) ∂P) / randomizedExpectedInDegree P f

/-- Semantic characterization of `approxRatio`. -/
theorem approxRatio_eq_div {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) (f : RandomizedMechanism V) :
    approxRatio P f = (∫ G, (maxInDegree G : ℝ) ∂P) / randomizedExpectedInDegree P f := by
  unfold approxRatio; rfl

/-- For a deterministic mechanism `f`, `randomizedExpectedInDegree P f.toRandomized` equals
`∫ G, (inDegree G (f G) : ℝ) ∂P`. -/
theorem randomizedExpectedInDegree_toRandomized {V : Type*} [Fintype V]
    (P : Measure (NominationProfile V)) (f : SelectionMechanism V) :
    randomizedExpectedInDegree P f.toRandomized = ∫ G, (inDegree G (f G) : ℝ) ∂P := by
  classical
  unfold randomizedExpectedInDegree
  refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  have hterm : ∀ v : V, (f.toRandomized G (some v)).toReal * (inDegree G v : ℝ) =
      if v = f G then (inDegree G v : ℝ) else 0 := fun v ↦ by
    rw [SelectionMechanism.toRandomized_apply_some]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Helper constructing the 4 profiles on `Fin 2` by Boolean flags `(e01, e10)` for edges
`0 → 1` and `1 → 0`. -/
private def twoNodeProfile (e01 e10 : Bool) : NominationProfile (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1 ∧ e01 = true) ∨ (u = 1 ∧ v = 0 ∧ e10 = true)
  loopless u := by
    rintro (⟨h0, h1, _⟩ | ⟨h1, h0, _⟩) <;> (rw [h0] at h1; exact absurd h1 (by decide))

private theorem twoNodeProfile_surj (G : NominationProfile (Fin 2)) :
    ∃ e01 e10 : Bool, twoNodeProfile e01 e10 = G := by
  classical
  refine ⟨decide (G.Adj 0 1), decide (G.Adj 1 0), ?_⟩
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [twoNodeProfile, G.loopless (0 : Fin 2), G.loopless (1 : Fin 2)]

private theorem twoNodeProfile_inj :
    Function.Injective (fun p : Bool × Bool ↦ twoNodeProfile p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (fun G : NominationProfile (Fin 2) ↦ G.Adj 0 1) h
  have h2 := congrArg (fun G : NominationProfile (Fin 2) ↦ G.Adj 1 0) h
  simp only [twoNodeProfile, true_and, eq_iff_iff] at h1 h2
  have ha : a₁ = a₂ := by cases a₁ <;> cases a₂ <;> simp_all
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
  exact Prod.ext ha hb

private theorem uniformMeasure_twoNodeProfile_real (p : I) (e01 e10 : Bool) :
    (uniformMeasure (V := Fin 2) p).real {twoNodeProfile e01 e10} =
      (if e01 then (p : ℝ) else 1 - (p : ℝ)) * (if e10 then (p : ℝ) else 1 - (p : ℝ)) := by
  classical
  rw [uniformMeasure_eq_apriori, aprioriPopularityMeasure_real_singleton]
  rw [Fin.prod_univ_two]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  have h01 : (twoNodeProfile e01 e10).Adj 0 1 ↔ e01 = true := by
    simp [twoNodeProfile]
  have h10 : (twoNodeProfile e01 e10).Adj 1 0 ↔ e10 = true := by
    simp [twoNodeProfile]
  cases e01 <;> cases e10 <;> simp [h01, h10]

private theorem integral_fin2_profiles (p : I) (g : NominationProfile (Fin 2) → ℝ) :
    (∫ G, g G ∂uniformMeasure (V := Fin 2) p) =
      g (twoNodeProfile false false) * ((1 - (p : ℝ)) * (1 - (p : ℝ))) +
      g (twoNodeProfile true false) * ((p : ℝ) * (1 - (p : ℝ))) +
      g (twoNodeProfile false true) * ((1 - (p : ℝ)) * (p : ℝ)) +
      g (twoNodeProfile true true) * ((p : ℝ) * (p : ℝ)) := by
  rw [integral_fintype Integrable.of_finite]
  have hbij : (∑ G : NominationProfile (Fin 2),
        (uniformMeasure (V := Fin 2) p).real {G} • g G) =
      ∑ ab : Bool × Bool,
        (uniformMeasure (V := Fin 2) p).real {twoNodeProfile ab.1 ab.2} *
          g (twoNodeProfile ab.1 ab.2) := by
    symm
    refine Finset.sum_nbij (fun ab : Bool × Bool ↦ twoNodeProfile ab.1 ab.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact twoNodeProfile_inj h
    · intro G _
      obtain ⟨e01, e10, rfl⟩ := twoNodeProfile_surj G
      exact ⟨(e01, e10), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro _ _; simp [smul_eq_mul]
  rw [hbij, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, uniformMeasure_twoNodeProfile_real, ite_true, Bool.false_eq_true,
    ite_false]
  ring

/-- Core two-node computation for Appendix A (`main.tex:1053-1060`): on uniform instances over
`Fin 2` with popularity `p`, `E[Δ] = 2p - p²` and every impartial randomized mechanism `f` has
`E[d_{f(x)}(x)] ≤ p`. -/
theorem impartial_two_node_expected_winner_le (p : I) (f : RandomizedMechanism (Fin 2))
    (hf : IsRandomizedImpartial f) :
    (∫ G, (maxInDegree G : ℝ) ∂uniformMeasure (V := Fin 2) p) = 2 * (p : ℝ) - (p : ℝ) ^ 2 ∧
      randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f ≤ (p : ℝ) := by
  have hd00_0 : inDegree (twoNodeProfile false false) 0 = 0 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile false false).Adj u 0) = ∅ := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd00_1 : inDegree (twoNodeProfile false false) 1 = 0 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile false false).Adj u 1) = ∅ := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd10_0 : inDegree (twoNodeProfile true false) 0 = 0 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile true false).Adj u 0) = ∅ := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd10_1 : inDegree (twoNodeProfile true false) 1 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile true false).Adj u 1) = {0} := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd01_0 : inDegree (twoNodeProfile false true) 0 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile false true).Adj u 0) = {1} := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd01_1 : inDegree (twoNodeProfile false true) 1 = 0 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile false true).Adj u 1) = ∅ := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd11_0 : inDegree (twoNodeProfile true true) 0 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile true true).Adj u 0) = {1} := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hd11_1 : inDegree (twoNodeProfile true true) 1 = 1 := by
    classical
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 2 ↦ (twoNodeProfile true true).Adj u 1) = {0} := by
      ext u; fin_cases u <;> simp [twoNodeProfile]
    simp [h]
  have hmax : ∀ e01 e10 : Bool, maxInDegree (twoNodeProfile e01 e10) =
      max (inDegree (twoNodeProfile e01 e10) 0) (inDegree (twoNodeProfile e01 e10) 1) := by
    intro e01 e10
    apply le_antisymm
    · rw [maxInDegree_le_iff]
      intro j; fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (inDegree_le_maxInDegree _ 0) (inDegree_le_maxInDegree _ 1)
  constructor
  · rw [integral_fin2_profiles]
    simp only [hmax, hd00_0, hd00_1, hd10_0, hd10_1, hd01_0, hd01_1, hd11_0, hd11_1]
    norm_num
    ring
  · unfold randomizedExpectedInDegree
    rw [integral_fin2_profiles]
    simp only [Fin.sum_univ_two, hd00_0, hd00_1, hd10_0, hd10_1, hd01_0, hd01_1, hd11_0, hd11_1,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, add_zero]
    have himp0 : f (twoNodeProfile false true) (some 0) = f (twoNodeProfile true true) (some 0) :=
      hf.eq_of_agree 0 fun u v hu ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [twoNodeProfile]
    have himp1 : f (twoNodeProfile true false) (some 1) = f (twoNodeProfile true true) (some 1) :=
      hf.eq_of_agree 1 fun u v hu ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [twoNodeProfile]
    rw [himp0, himp1]
    set q₀ : ℝ := (f (twoNodeProfile true true) (some 0)).toReal
    set q₁ : ℝ := (f (twoNodeProfile true true) (some 1)).toReal
    have hq_sum : q₀ + q₁ ≤ 1 := by
      have htsum := (f (twoNodeProfile true true)).tsum_coe
      rw [tsum_fintype, Fintype.sum_option, Fin.sum_univ_two] at htsum
      have hle_enn : f (twoNodeProfile true true) (some 0) +
          f (twoNodeProfile true true) (some 1) ≤ 1 := by
        rw [← htsum]; exact le_add_self
      have h0_ne : f (twoNodeProfile true true) (some 0) ≠ ⊤ :=
        (f (twoNodeProfile true true)).apply_ne_top _
      have h1_ne : f (twoNodeProfile true true) (some 1) ≠ ⊤ :=
        (f (twoNodeProfile true true)).apply_ne_top _
      rw [show q₀ + q₁ = (f (twoNodeProfile true true) (some 0) +
          f (twoNodeProfile true true) (some 1)).toReal from
        (ENNReal.toReal_add h0_ne h1_ne).symm]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle_enn)
    have hsimp :
        0 * ((1 - (p : ℝ)) * (1 - (p : ℝ))) +
        q₁ * ((p : ℝ) * (1 - (p : ℝ))) +
        q₀ * ((1 - (p : ℝ)) * (p : ℝ)) +
        (q₀ + q₁) * ((p : ℝ) * (p : ℝ)) = (q₀ + q₁) * (p : ℝ) := by ring
    rw [hsimp]
    calc (q₀ + q₁) * (p : ℝ) ≤ 1 * (p : ℝ) := mul_le_mul_of_nonneg_right hq_sum p.2.1
      _ = (p : ℝ) := one_mul _

/-- **Theorem 22 (Appendix A, `main.tex:1049-1061`)**:
For every `ε > 0`, there exists a uniform prior `p ∈ (0, 1]` on `Fin 2` against which no impartial
(possibly randomized, possibly non-selecting) mechanism achieves multiplicative approximation ratio
better than `2 - ε`. Both the unguarded multiplicative inequality and the guarded ratio form
(requiring `0 < E[d_{f(x)}(x)]`) are provided. -/
theorem impartial_approx_ratio_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ p : I, 0 < (p : ℝ) ∧ ∀ (f : RandomizedMechanism (Fin 2)), IsRandomizedImpartial f →
      (2 - ε) * randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f ≤
        (∫ G, (maxInDegree G : ℝ) ∂uniformMeasure (V := Fin 2) p) ∧
      (0 < randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f →
        2 - ε ≤ approxRatio (uniformMeasure (V := Fin 2) p) f) := by
  let pval : ℝ := min ε (1 / 2)
  have hp_pos : 0 < pval := lt_min hε (by norm_num)
  have hp_le1 : pval ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hp_le_ε : pval ≤ ε := min_le_left _ _
  let p : I := ⟨pval, hp_pos.le, hp_le1⟩
  refine ⟨p, hp_pos, fun f hf ↦ ?_⟩
  obtain ⟨hmax, hwin⟩ := impartial_two_node_expected_winner_le p f hf
  have hmul : (2 - ε) * randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f ≤
      ∫ G, (maxInDegree G : ℝ) ∂uniformMeasure (V := Fin 2) p := by
    rw [hmax]
    have hwin_nn : 0 ≤ randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f := by
      unfold randomizedExpectedInDegree
      exact integral_nonneg fun G ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hpv : (p : ℝ) = pval := rfl
    rw [hpv] at hwin ⊢
    by_cases h2ε : 0 ≤ 2 - ε
    · calc (2 - ε) * randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f
          ≤ (2 - ε) * pval := mul_le_mul_of_nonneg_left hwin h2ε
        _ ≤ (2 - pval) * pval := mul_le_mul_of_nonneg_right (by linarith) hp_pos.le
        _ = 2 * pval - pval ^ 2 := by ring
    · have hlhs : (2 - ε) * randomizedExpectedInDegree (uniformMeasure (V := Fin 2) p) f ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hwin_nn
      have hrhs : 0 ≤ 2 * pval - pval ^ 2 := by nlinarith [hp_pos, hp_le1]
      linarith
  refine ⟨hmul, fun hpos ↦ ?_⟩
  rw [approxRatio_eq_div, le_div_iff₀ hpos]
  exact hmul

/-- Deterministic specialization of the Appendix A multiplicative ratio lower bound
(`main.tex:1049-1061`). -/
theorem impartial_det_approx_ratio_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ p : I, 0 < (p : ℝ) ∧ ∀ (f : SelectionMechanism (Fin 2)), IsImpartial f →
      (2 - ε) * (∫ G, (inDegree G (f G) : ℝ) ∂uniformMeasure (V := Fin 2) p) ≤
        (∫ G, (maxInDegree G : ℝ) ∂uniformMeasure (V := Fin 2) p) ∧
      (0 < (∫ G, (inDegree G (f G) : ℝ) ∂uniformMeasure (V := Fin 2) p) →
        2 - ε ≤ approxRatio (uniformMeasure (V := Fin 2) p) f.toRandomized) := by
  obtain ⟨p, hp, hbound⟩ := impartial_approx_ratio_lower_bound hε
  refine ⟨p, hp, fun f hf ↦ ?_⟩
  have h := hbound f.toRandomized ((isImpartial_iff_toRandomized f).mp hf)
  rwa [randomizedExpectedInDegree_toRandomized] at h

/-! ### Appendix A, Part 2: Example 1 (`\label{ex:1}`, `main.tex:1065-1067`) -/

/-- Vertex type for the literal `(8k + 2)`-node Example 1 (`main.tex:1065-1067`):
sets `A` (`Fin (4k)`), `B` (`Fin (4k)`), and two single candidates `a` (`false`), `b` (`true`). -/
abbrev Ex1LitV (k : ℕ) := Fin (4 * k) ⊕ Fin (4 * k) ⊕ Bool

/-- Cardinality of `Ex1LitV k` is `8k + 2`. -/
theorem card_ex1LitV (k : ℕ) : Fintype.card (Ex1LitV k) = 8 * k + 2 := by
  simp [Ex1LitV]; omega

/-- Profile on `Ex1LitV k` parameterized by correlated coin flips `(c_a, c_b)`:
all `4k` voters in `A` approve `a` iff `c_a`, and all `4k` voters in `B` approve `b` iff `c_b`. -/
def ex1LitProfile (k : ℕ) (ca cb : Bool) : NominationProfile (Ex1LitV k) where
  Adj u v :=
    (match u, v with
    | Sum.inl _, Sum.inr (Sum.inr false) => ca = true
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr true) => cb = true
    | _, _ => False)
  loopless u := by cases u with | inl _ => simp | inr x => cases x <;> simp

/-- Correlated distribution on `Ex1LitV k` assigning probability `1/4` to each of the four
independent coin-flip outcomes `(ca, cb) ∈ Bool × Bool`. -/
noncomputable def ex1LitMeasure (k : ℕ) : Measure (NominationProfile (Ex1LitV k)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1LitProfile k false false) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1LitProfile k true false) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1LitProfile k false true) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1LitProfile k true true)

/-- Helper: Bochner integral against a uniform 4-point Dirac mixture. -/
private theorem integral_quarter_dirac_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x₁ x₂ x₃ x₄ : α) (f : α → ℝ) :
    (∫ x, f x ∂((1 / 4 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 4 : ℝ≥0∞) • Measure.dirac x₂ +
      (1 / 4 : ℝ≥0∞) • Measure.dirac x₃ + (1 / 4 : ℝ≥0∞) • Measure.dirac x₄)) =
      (1 / 4 : ℝ) * f x₁ + (1 / 4 : ℝ) * f x₂ + (1 / 4 : ℝ) * f x₃ + (1 / 4 : ℝ) * f x₄ := by
  have hq : (1 / 4 : ℝ≥0∞) < ⊤ := by
    rw [one_div]; exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hfin : ∀ a : α, IsFiniteMeasure ((1 / 4 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    ⟨by simp [smul_apply, smul_eq_mul]⟩
  have h1 := hfin x₁
  have h2 := hfin x₂
  have h3 := hfin x₃
  have h4 := hfin x₄
  have h12 : IsFiniteMeasure ((1 / 4 : ℝ≥0∞) • Measure.dirac x₁ +
      (1 / 4 : ℝ≥0∞) • Measure.dirac x₂) := inferInstance
  have h123 : IsFiniteMeasure ((1 / 4 : ℝ≥0∞) • Measure.dirac x₁ +
      (1 / 4 : ℝ≥0∞) • Measure.dirac x₂ + (1 / 4 : ℝ≥0∞) • Measure.dirac x₃) := inferInstance
  have hint : ∀ a : α, Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by simp)).smul_measure hq.ne
  rw [integral_add_measure (((hint x₁).add_measure (hint x₂)).add_measure (hint x₃)) (hint x₄),
      integral_add_measure ((hint x₁).add_measure (hint x₂)) (hint x₃),
      integral_add_measure (hint x₁) (hint x₂)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- `ex1LitMeasure k` is a probability measure. -/
theorem isProbabilityMeasure_ex1LitMeasure (k : ℕ) :
    IsProbabilityMeasure (ex1LitMeasure k) := by
  refine ⟨?_⟩
  unfold ex1LitMeasure
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one]
  rw [show (1 / 4 : ℝ≥0∞) + 1 / 4 + 1 / 4 + 1 / 4 = 4 * (1 / 4 : ℝ≥0∞) by ring, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem inDegreeOn_ex1Lit_a (k : ℕ) (ca cb : Bool) (S : Finset (Ex1LitV k)) :
    inDegreeOn (ex1LitProfile k ca cb) S (Sum.inr (Sum.inr false)) =
      if ca then (S.filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card else 0 := by
  classical
  rw [inDegreeOn_eq_card_filter]
  cases ca
  · simp only [Bool.false_eq_true, ite_false]
    have hemp : (S.filter fun u ↦
        (ex1LitProfile k false cb).Adj u (Sum.inr (Sum.inr false))) = ∅ := by
      ext u
      cases u with
      | inl _ => simp [ex1LitProfile]
      | inr x => cases x <;> simp [ex1LitProfile]
    simp [hemp]
  · simp only [ite_true]
    congr 1
    refine Finset.filter_congr fun u _ ↦ ?_
    cases u with
    | inl i => simp [ex1LitProfile]
    | inr x => cases x <;> simp [ex1LitProfile]

private theorem inDegreeOn_ex1Lit_b (k : ℕ) (ca cb : Bool) (S : Finset (Ex1LitV k)) :
    inDegreeOn (ex1LitProfile k ca cb) S (Sum.inr (Sum.inr true)) =
      if cb then (S.filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card else 0 := by
  classical
  rw [inDegreeOn_eq_card_filter]
  cases cb
  · simp only [Bool.false_eq_true, ite_false]
    have hemp : (S.filter fun u ↦
        (ex1LitProfile k ca false).Adj u (Sum.inr (Sum.inr true))) = ∅ := by
      ext u
      cases u with
      | inl _ => simp [ex1LitProfile]
      | inr x => cases x <;> simp [ex1LitProfile]
    simp [hemp]
  · simp only [ite_true]
    congr 1
    refine Finset.filter_congr fun u _ ↦ ?_
    cases u with
    | inl _ => simp [ex1LitProfile]
    | inr x => cases x <;> simp [ex1LitProfile]

private theorem inDegreeOn_ex1Lit_other (k : ℕ) (ca cb : Bool) (S : Finset (Ex1LitV k))
    (v : Ex1LitV k) (hva : v ≠ Sum.inr (Sum.inr false)) (hvb : v ≠ Sum.inr (Sum.inr true)) :
    inDegreeOn (ex1LitProfile k ca cb) S v = 0 := by
  classical
  rw [inDegreeOn_eq_card_filter]
  have hemp : (S.filter fun u ↦ (ex1LitProfile k ca cb).Adj u v) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _
    cases v with
    | inl _ =>
      cases u with
      | inl _ => simp [ex1LitProfile]
      | inr x => cases x <;> simp [ex1LitProfile]
    | inr x =>
      cases x with
      | inl _ =>
        cases u with
        | inl _ => simp [ex1LitProfile]
        | inr y => cases y <;> simp [ex1LitProfile]
      | inr b => cases b <;> [exact absurd rfl hva; exact absurd rfl hvb]
  simp [hemp]

private theorem card_filter_inl_ex1Lit (k : ℕ) :
    (Finset.univ.filter fun u : Ex1LitV k ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card = 4 * k := by
  classical
  have hbij : (Finset.univ.filter fun u : Ex1LitV k ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card =
      (Finset.univ : Finset (Fin (4 * k))).card := by
    symm
    refine Finset.card_nbij (fun i : Fin (4 * k) ↦ (Sum.inl i : Ex1LitV k)) ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact Sum.inl.inj h
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, rfl⟩ := hu
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_inrinl_ex1Lit (k : ℕ) :
    (Finset.univ.filter fun u : Ex1LitV k ↦
      ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card = 4 * k := by
  classical
  have hbij : (Finset.univ.filter fun u : Ex1LitV k ↦
        ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card =
      (Finset.univ : Finset (Fin (4 * k))).card := by
    symm
    refine Finset.card_nbij (fun i : Fin (4 * k) ↦ (Sum.inr (Sum.inl i) : Ex1LitV k)) ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact Sum.inl.inj (Sum.inr.inj h)
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨i, rfl⟩ := hu
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Disproof of literal Example 1 (`\label{ex:1}`, `main.tex:1065-1067`)**:
On the literal `(8k + 2)`-node instance with single candidates `a` and `b`, for EVERY `k ≥ 1` and
EVERY choice of default node `t`, AVD achieves expected additive approximation **literally `0`**
(not `k`): on `(1, 0)` and `(0, 1)` the approved candidate beats all others, and on `(1, 1)` if
`t ∈ A` then ignoring `t` gives `b` degree `4k > 4k - 1` so `b` beats all and wins with degree
`4k = Δ` (symmetrically `a` wins if `t ∈ B`, while if `t ∈ {a, b}` then `t` already has degree
`4k = Δ`). -/
theorem example1_literal_avd_approx_eq_zero {k : ℕ} (hk : 1 ≤ k) (t : Ex1LitV k) :
    expectedAdditiveApprox (ex1LitMeasure k) (avd t) = 0 := by
  classical
  have hpt : ∀ ca cb : Bool, additiveApprox (avd t) (ex1LitProfile k ca cb) = 0 := by
    intro ca cb
    let a : Ex1LitV k := Sum.inr (Sum.inr false)
    let b : Ex1LitV k := Sum.inr (Sum.inr true)
    have hda : inDegree (ex1LitProfile k ca cb) a = if ca then 4 * k else 0 := by
      rw [← inDegreeOn_univ]
      have h := inDegreeOn_ex1Lit_a k ca cb Finset.univ
      rw [card_filter_inl_ex1Lit] at h
      exact h
    have hdb : inDegree (ex1LitProfile k ca cb) b = if cb then 4 * k else 0 := by
      rw [← inDegreeOn_univ]
      have h := inDegreeOn_ex1Lit_b k ca cb Finset.univ
      rw [card_filter_inrinl_ex1Lit] at h
      exact h
    have hd_other : ∀ v : Ex1LitV k, v ≠ a → v ≠ b → inDegree (ex1LitProfile k ca cb) v = 0 :=
      fun v hva hvb ↦ by
        rw [← inDegreeOn_univ]
        exact inDegreeOn_ex1Lit_other k ca cb Finset.univ v hva hvb
    have hmax_le : maxInDegree (ex1LitProfile k ca cb) ≤
        max (if ca then 4 * k else 0) (if cb then 4 * k else 0) := by
      rw [maxInDegree_le_iff]
      intro v
      by_cases hva : v = a
      · rw [hva, hda]; exact le_max_left _ _
      · by_cases hvb : v = b
        · rw [hvb, hdb]; exact le_max_right _ _
        · rw [hd_other v hva hvb]; exact Nat.zero_le _
    -- Helper: cardinality of `A ∩ (univ \ {w, v, t})`
    have hcard_A_sdiff : ∀ S : Finset (Ex1LitV k),
        4 * k - S.card ≤
          ((Finset.univ \ S).filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card := by
      intro S
      have h1 : (Finset.univ.filter fun u : Ex1LitV k ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card ≤
          ((Finset.univ \ S).filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card + S.card := by
        calc (Finset.univ.filter fun u : Ex1LitV k ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card
            ≤ (((Finset.univ \ S).filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inl i) ∪ S).card := by
              refine Finset.card_le_card fun u hu ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              by_cases huS : u ∈ S
              · exact Finset.mem_union_right _ huS
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩, hu⟩)
          _ ≤ ((Finset.univ \ S).filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inl i).card + S.card :=
              Finset.card_union_le _ _
      rw [card_filter_inl_ex1Lit] at h1
      omega
    have hcard_B_sdiff : ∀ S : Finset (Ex1LitV k),
        4 * k - S.card ≤
          ((Finset.univ \ S).filter fun u ↦ ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card := by
      intro S
      have h1 : (Finset.univ.filter fun u : Ex1LitV k ↦
            ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card ≤
          ((Finset.univ \ S).filter fun u ↦
            ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card + S.card := by
        calc (Finset.univ.filter fun u : Ex1LitV k ↦
                ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card
            ≤ (((Finset.univ \ S).filter fun u ↦
                ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)) ∪ S).card := by
              refine Finset.card_le_card fun u hu ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              by_cases huS : u ∈ S
              · exact Finset.mem_union_right _ huS
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩, hu⟩)
          _ ≤ ((Finset.univ \ S).filter fun u ↦
                ∃ i : Fin (4 * k), u = Sum.inr (Sum.inl i)).card + S.card :=
              Finset.card_union_le _ _
      rw [card_filter_inrinl_ex1Lit] at h1
      omega
    rw [additiveApprox_eq_sub]
    cases ca <;> cases cb
    · -- `(false, false)`: max degree is `0`
      simp only [Bool.false_eq_true, ite_false, max_self, Nat.le_zero] at hmax_le
      rw [hmax_le]; simp
    · -- `(false, true)`: `b` beats all other nodes and has degree `4k = Δ`
      have hb_all : BeatsAll t (ex1LitProfile k false true) b := by
        rw [beatsAll_iff]
        intro v hvb
        rw [beats_iff, inDegreeOn_ex1Lit_b]
        simp only [ite_true]
        have hv0 : inDegreeOn (ex1LitProfile k false true) (Finset.univ \ {b, v, t}) v = 0 := by
          by_cases hva : v = a
          · rw [hva, inDegreeOn_ex1Lit_a]; simp
          · exact inDegreeOn_ex1Lit_other k false true _ v hva hvb
        rw [hv0]
        have hcard3 : ({b, v, t} : Finset (Ex1LitV k)).card ≤ 3 := by
          calc ({b, v, t} : Finset (Ex1LitV k)).card
              ≤ ({v, t} : Finset (Ex1LitV k)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({t} : Finset (Ex1LitV k)).card + 1 + 1 := by
                have := Finset.card_insert_le v ({t} : Finset (Ex1LitV k)); omega
            _ = 3 := by simp
        have hge := hcard_B_sdiff ({b, v, t} : Finset (Ex1LitV k))
        omega
      rw [avd_eq_of_beatsAll hb_all, hdb]
      simp only [Bool.false_eq_true, ite_false, ite_true, max_eq_right (Nat.zero_le _)] at hmax_le ⊢
      omega
    · -- `(true, false)`: `a` beats all other nodes and has degree `4k = Δ`
      have ha_all : BeatsAll t (ex1LitProfile k true false) a := by
        rw [beatsAll_iff]
        intro v hva
        rw [beats_iff, inDegreeOn_ex1Lit_a]
        simp only [ite_true]
        have hv0 : inDegreeOn (ex1LitProfile k true false) (Finset.univ \ {a, v, t}) v = 0 := by
          by_cases hvb : v = b
          · rw [hvb, inDegreeOn_ex1Lit_b]; simp
          · exact inDegreeOn_ex1Lit_other k true false _ v hva hvb
        rw [hv0]
        have hcard3 : ({a, v, t} : Finset (Ex1LitV k)).card ≤ 3 := by
          calc ({a, v, t} : Finset (Ex1LitV k)).card
              ≤ ({v, t} : Finset (Ex1LitV k)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({t} : Finset (Ex1LitV k)).card + 1 + 1 := by
                have := Finset.card_insert_le v ({t} : Finset (Ex1LitV k)); omega
            _ = 3 := by simp
        have hge := hcard_A_sdiff ({a, v, t} : Finset (Ex1LitV k))
        omega
      rw [avd_eq_of_beatsAll ha_all, hda]
      simp only [Bool.false_eq_true, ite_false, ite_true, max_eq_left (Nat.zero_le _)] at hmax_le ⊢
      omega
    · -- `(true, true)`: case split on `t`
      simp only [ite_true, max_self] at hmax_le
      cases ht_case : t with
      | inl i =>
        -- `t ∈ A`: `b` beats every other node (including `a`, since `t` is excluded from `A`)
        have hb_all : BeatsAll (Sum.inl i) (ex1LitProfile k true true) b := by
          rw [beatsAll_iff]
          intro v hvb
          rw [beats_iff, inDegreeOn_ex1Lit_b]
          simp only [ite_true]
          by_cases hva : v = a
          · subst hva
            rw [inDegreeOn_ex1Lit_a]; simp only [ite_true]
            have hB_full : ((Finset.univ \ ({b, a, Sum.inl i} : Finset (Ex1LitV k))).filter
                fun u ↦ ∃ j : Fin (4 * k), u = Sum.inr (Sum.inl j)).card = 4 * k := by
              refine (congrArg Finset.card ?_).trans (card_filter_inrinl_ex1Lit k)
              ext u
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                Finset.mem_singleton, true_and, not_or]
              constructor
              · exact fun h ↦ h.2
              · rintro ⟨j, rfl⟩
                exact ⟨⟨by simp [b], by simp [a], by simp⟩, ⟨j, rfl⟩⟩
            have hA_drop : ((Finset.univ \ ({b, a, Sum.inl i} : Finset (Ex1LitV k))).filter
                fun u ↦ ∃ j : Fin (4 * k), u = Sum.inl j).card = 4 * k - 1 := by
              have hsub : ((Finset.univ \ ({b, a, Sum.inl i} : Finset (Ex1LitV k))).filter
                    fun u ↦ ∃ j : Fin (4 * k), u = Sum.inl j) =
                  (Finset.univ.filter fun u : Ex1LitV k ↦
                    ∃ j : Fin (4 * k), u = Sum.inl j).erase (Sum.inl i) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, Finset.mem_erase, true_and, not_or]
                constructor
                · rintro ⟨⟨_, _, h3⟩, h4⟩; exact ⟨h3, h4⟩
                · rintro ⟨h3, ⟨j, rfl⟩⟩; exact ⟨⟨by simp [b], by simp [a], h3⟩, ⟨j, rfl⟩⟩
              rw [hsub, Finset.card_erase_of_mem (by simp), card_filter_inl_ex1Lit]
            rw [hB_full, hA_drop]; omega
          · rw [inDegreeOn_ex1Lit_other k true true _ v hva hvb]
            have hcard3 : ({b, v, Sum.inl i} : Finset (Ex1LitV k)).card ≤ 3 := by
              calc ({b, v, Sum.inl i} : Finset (Ex1LitV k)).card
                  ≤ ({v, Sum.inl i} : Finset (Ex1LitV k)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({Sum.inl i} : Finset (Ex1LitV k)).card + 1 + 1 := by
                    have := Finset.card_insert_le v ({Sum.inl i} : Finset (Ex1LitV k)); omega
                _ = 3 := by simp
            have hge := hcard_B_sdiff ({b, v, Sum.inl i} : Finset (Ex1LitV k))
            omega
        rw [avd_eq_of_beatsAll hb_all, hdb]
        simp only [ite_true]; omega
      | inr x =>
        cases x with
        | inl i =>
          -- `t ∈ B`: `a` beats every other node
          have ha_all : BeatsAll (Sum.inr (Sum.inl i)) (ex1LitProfile k true true) a := by
            rw [beatsAll_iff]
            intro v hva
            rw [beats_iff, inDegreeOn_ex1Lit_a]
            simp only [ite_true]
            by_cases hvb : v = b
            · subst hvb
              rw [inDegreeOn_ex1Lit_b]; simp only [ite_true]
              have hA_full :
                  ((Finset.univ \ ({a, b, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k))).filter
                    fun u ↦ ∃ j : Fin (4 * k), u = Sum.inl j).card = 4 * k := by
                refine (congrArg Finset.card ?_).trans (card_filter_inl_ex1Lit k)
                ext u
                simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or]
                constructor
                · exact fun h ↦ h.2
                · rintro ⟨j, rfl⟩
                  exact ⟨⟨by simp [a], by simp [b], by simp⟩, ⟨j, rfl⟩⟩
              have hB_drop :
                  ((Finset.univ \ ({a, b, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k))).filter
                    fun u ↦ ∃ j : Fin (4 * k), u = Sum.inr (Sum.inl j)).card = 4 * k - 1 := by
                have hsub :
                    ((Finset.univ \ ({a, b, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k))).filter
                      fun u ↦ ∃ j : Fin (4 * k), u = Sum.inr (Sum.inl j)) =
                    (Finset.univ.filter fun u : Ex1LitV k ↦
                      ∃ j : Fin (4 * k), u = Sum.inr (Sum.inl j)).erase (Sum.inr (Sum.inl i)) := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
                    Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, true_and, not_or]
                  constructor
                  · rintro ⟨⟨_, _, h3⟩, h4⟩; exact ⟨h3, h4⟩
                  · rintro ⟨h3, ⟨j, rfl⟩⟩; exact ⟨⟨by simp [a], by simp [b], h3⟩, ⟨j, rfl⟩⟩
                rw [hsub, Finset.card_erase_of_mem (by simp), card_filter_inrinl_ex1Lit]
              rw [hA_full, hB_drop]; omega
            · rw [inDegreeOn_ex1Lit_other k true true _ v hva hvb]
              have hcard3 : ({a, v, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k)).card ≤ 3 := by
                calc ({a, v, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k)).card
                    ≤ ({v, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k)).card + 1 :=
                      Finset.card_insert_le _ _
                  _ ≤ ({Sum.inr (Sum.inl i)} : Finset (Ex1LitV k)).card + 1 + 1 := by
                      have := Finset.card_insert_le v ({Sum.inr (Sum.inl i)} : Finset (Ex1LitV k))
                      omega
                  _ = 3 := by simp
              have hge := hcard_A_sdiff ({a, v, Sum.inr (Sum.inl i)} : Finset (Ex1LitV k))
              omega
          rw [avd_eq_of_beatsAll ha_all, hda]
          simp only [ite_true]; omega
        | inr c =>
          -- `t ∈ {a, b}`: `inDegree (avd t) ≥ inDegree t = 4k ≥ maxInDegree`
          have hge := inDegree_default_le_inDegree_avd (Sum.inr (Sum.inr c))
            (ex1LitProfile k true true)
          have hdt : inDegree (ex1LitProfile k true true) (Sum.inr (Sum.inr c)) = 4 * k := by
            cases c
            · simpa [a] using hda
            · simpa [b] using hdb
          omega
  rw [expectedAdditiveApprox_eq_integral]
  unfold ex1LitMeasure
  rw [integral_quarter_dirac_sum]
  simp [hpt]

/-- Vertex type for the repaired `(8k + 4)`-node Example 1: sets `A`, `B` of size `4k` each, plus
twin candidates `{a₁, a₂}` (`(false, false)`, `(false, true)`) and `{b₁, b₂}` (`(true, false)`,
`(true, true)`). -/
abbrev Ex1RepV (k : ℕ) := Fin (4 * k) ⊕ Fin (4 * k) ⊕ (Bool × Bool)

/-- Cardinality of `Ex1RepV k` is `8k + 4`. -/
theorem card_ex1RepV (k : ℕ) : Fintype.card (Ex1RepV k) = 8 * k + 4 := by
  simp [Ex1RepV]; omega

/-- Repaired Example 1 profile on `Ex1RepV k`: all `4k` voters in `A` approve both `a₁, a₂` iff
`ca`, and all `4k` voters in `B` approve both `b₁, b₂` iff `cb`. -/
def ex1RepProfile (k : ℕ) (ca cb : Bool) : NominationProfile (Ex1RepV k) where
  Adj u v :=
    (match u, v with
    | Sum.inl _, Sum.inr (Sum.inr (false, _)) => ca = true
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (true, _)) => cb = true
    | _, _ => False)
  loopless u := by
    cases u with
    | inl _ => simp
    | inr x =>
      cases x with
      | inl _ => simp
      | inr p => rcases p with ⟨b, c⟩; cases b <;> simp

/-- Correlated distribution on `Ex1RepV k` assigning probability `1/4` to each coin-flip outcome. -/
noncomputable def ex1RepMeasure (k : ℕ) : Measure (NominationProfile (Ex1RepV k)) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1RepProfile k false false) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1RepProfile k true false) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1RepProfile k false true) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (ex1RepProfile k true true)

/-- `ex1RepMeasure k` is a probability measure. -/
theorem isProbabilityMeasure_ex1RepMeasure (k : ℕ) :
    IsProbabilityMeasure (ex1RepMeasure k) := by
  refine ⟨?_⟩
  unfold ex1RepMeasure
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _), mul_one]
  rw [show (1 / 4 : ℝ≥0∞) + 1 / 4 + 1 / 4 + 1 / 4 = 4 * (1 / 4 : ℝ≥0∞) by ring, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem avd_ex1Rep_eq_default (k : ℕ) (ca cb : Bool) (t : Ex1RepV k) :
    avd t (ex1RepProfile k ca cb) = t := by
  classical
  apply avd_eq_default_of_not_exists_beatsAll
  rintro ⟨w, hw⟩
  cases w with
  | inl i =>
    let v₀ : Ex1RepV k := Sum.inr (Sum.inr (false, false))
    have hbeat := (beatsAll_iff t (ex1RepProfile k ca cb) (Sum.inl i)).mp hw v₀ (by simp [v₀])
    rw [beats_iff] at hbeat
    have h0 :
        inDegreeOn (ex1RepProfile k ca cb) (Finset.univ \ {Sum.inl i, v₀, t}) (Sum.inl i) = 0 := by
      rw [inDegreeOn_eq_card_filter]
      have hemp : ((Finset.univ \ ({Sum.inl i, v₀, t} : Finset (Ex1RepV k))).filter
          fun u ↦ (ex1RepProfile k ca cb).Adj u (Sum.inl i)) = ∅ := by
        ext u
        cases u with
        | inl _ => simp [ex1RepProfile]
        | inr x => cases x <;> simp [ex1RepProfile]
      simp [hemp]
    omega
  | inr x =>
    cases x with
    | inl i =>
      let v₀ : Ex1RepV k := Sum.inr (Sum.inr (false, false))
      have hbeat := (beatsAll_iff t (ex1RepProfile k ca cb) (Sum.inr (Sum.inl i))).mp hw v₀
        (by simp [v₀])
      rw [beats_iff] at hbeat
      have h0 : inDegreeOn (ex1RepProfile k ca cb)
          (Finset.univ \ {Sum.inr (Sum.inl i), v₀, t}) (Sum.inr (Sum.inl i)) = 0 := by
        rw [inDegreeOn_eq_card_filter]
        have hemp : ((Finset.univ \ ({Sum.inr (Sum.inl i), v₀, t} : Finset (Ex1RepV k))).filter
            fun u ↦ (ex1RepProfile k ca cb).Adj u (Sum.inr (Sum.inl i))) = ∅ := by
          ext u
          cases u with
          | inl _ => simp [ex1RepProfile]
          | inr y => cases y <;> simp [ex1RepProfile]
        simp [hemp]
      omega
    | inr bc =>
      rcases bc with ⟨b, c⟩
      let w' : Ex1RepV k := Sum.inr (Sum.inr (b, !c))
      have hne : w' ≠ Sum.inr (Sum.inr (b, c)) := by
        simp [w']
      have hbeat := (beatsAll_iff t (ex1RepProfile k ca cb) (Sum.inr (Sum.inr (b, c)))).mp hw w' hne
      rw [beats_iff] at hbeat
      have heq :
          inDegreeOn (ex1RepProfile k ca cb) (Finset.univ \ {Sum.inr (Sum.inr (b, c)), w', t})
            (Sum.inr (Sum.inr (b, c))) =
          inDegreeOn (ex1RepProfile k ca cb)
            (Finset.univ \ {Sum.inr (Sum.inr (b, c)), w', t}) w' := by
        rw [inDegreeOn_eq_card_filter, inDegreeOn_eq_card_filter]
        congr 1
        refine Finset.filter_congr fun u _ ↦ ?_
        cases u with
        | inl _ => cases b <;> simp [ex1RepProfile, w']
        | inr y =>
          cases y with
          | inl _ => cases b <;> simp [ex1RepProfile, w']
          | inr _ => cases b <;> simp [ex1RepProfile, w']
      omega

private theorem inDegree_ex1Rep (k : ℕ) (ca cb : Bool) (v : Ex1RepV k) :
    inDegree (ex1RepProfile k ca cb) v =
      match v with
      | Sum.inr (Sum.inr (false, _)) => if ca then 4 * k else 0
      | Sum.inr (Sum.inr (true, _)) => if cb then 4 * k else 0
      | _ => 0 := by
  classical
  rw [inDegree_eq_card_filter]
  cases v with
  | inl i =>
    have hemp :
        (Finset.univ.filter fun u : Ex1RepV k ↦ (ex1RepProfile k ca cb).Adj u (Sum.inl i)) = ∅ := by
      ext u
      cases u with
      | inl _ => simp [ex1RepProfile]
      | inr x => cases x <;> simp [ex1RepProfile]
    simp [hemp]
  | inr x =>
    cases x with
    | inl i =>
      have hemp : (Finset.univ.filter fun u : Ex1RepV k ↦
          (ex1RepProfile k ca cb).Adj u (Sum.inr (Sum.inl i))) = ∅ := by
        ext u
        cases u with
        | inl _ => simp [ex1RepProfile]
        | inr y => cases y <;> simp [ex1RepProfile]
      simp [hemp]
    | inr bc =>
      rcases bc with ⟨b, c⟩
      cases b
      · cases ca
        · have hemp : (Finset.univ.filter fun u : Ex1RepV k ↦
              (ex1RepProfile k false cb).Adj u (Sum.inr (Sum.inr (false, c)))) = ∅ := by
            ext u
            cases u with
            | inl _ => simp [ex1RepProfile]
            | inr y => cases y <;> simp [ex1RepProfile]
          simp [hemp]
        · have hbij : (Finset.univ.filter fun u : Ex1RepV k ↦
              (ex1RepProfile k true cb).Adj u (Sum.inr (Sum.inr (false, c)))).card =
              (Finset.univ : Finset (Fin (4 * k))).card := by
            symm
            refine Finset.card_nbij (fun i : Fin (4 * k) ↦ (Sum.inl i : Ex1RepV k)) ?_ ?_ ?_
            · intro i _; simp [ex1RepProfile]
            · intro i₁ _ i₂ _ h; exact Sum.inl.inj h
            · intro u hu
              cases u with
              | inl i => exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
              | inr y => cases y <;> simp [ex1RepProfile] at hu
          simpa using hbij
      · cases cb
        · have hemp : (Finset.univ.filter fun u : Ex1RepV k ↦
              (ex1RepProfile k ca false).Adj u (Sum.inr (Sum.inr (true, c)))) = ∅ := by
            ext u
            cases u with
            | inl _ => simp [ex1RepProfile]
            | inr y => cases y <;> simp [ex1RepProfile]
          simp [hemp]
        · have hbij : (Finset.univ.filter fun u : Ex1RepV k ↦
              (ex1RepProfile k ca true).Adj u (Sum.inr (Sum.inr (true, c)))).card =
              (Finset.univ : Finset (Fin (4 * k))).card := by
            symm
            refine Finset.card_nbij (fun i : Fin (4 * k) ↦ (Sum.inr (Sum.inl i) : Ex1RepV k))
              ?_ ?_ ?_
            · intro i _; simp [ex1RepProfile]
            · intro i₁ _ i₂ _ h; exact Sum.inl.inj (Sum.inr.inj h)
            · intro u hu
              cases u with
              | inl _ => simp [ex1RepProfile] at hu
              | inr y =>
                cases y with
                | inl i => exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
                | inr _ => simp [ex1RepProfile] at hu
          simpa using hbij

private theorem maxInDegree_ex1Rep (k : ℕ) (ca cb : Bool) :
    maxInDegree (ex1RepProfile k ca cb) = if ca || cb then 4 * k else 0 := by
  apply le_antisymm
  · rw [maxInDegree_le_iff]
    intro v
    rw [inDegree_ex1Rep]
    cases v with
    | inl _ => exact Nat.zero_le _
    | inr x =>
      cases x with
      | inl _ => exact Nat.zero_le _
      | inr bc => rcases bc with ⟨b, _⟩; cases b <;> cases ca <;> cases cb <;> simp
  · cases ca <;> cases cb
    · exact Nat.zero_le _
    · have h := inDegree_le_maxInDegree (ex1RepProfile k false true)
        (Sum.inr (Sum.inr (true, false)))
      rw [inDegree_ex1Rep] at h; simpa using h
    · have h := inDegree_le_maxInDegree (ex1RepProfile k true false)
        (Sum.inr (Sum.inr (false, false)))
      rw [inDegree_ex1Rep] at h; simpa using h
    · have h := inDegree_le_maxInDegree (ex1RepProfile k true true)
        (Sum.inr (Sum.inr (false, false)))
      rw [inDegree_ex1Rep] at h; simpa using h

/-- **Repaired Example 1 (`\label{ex:1}`, `main.tex:1065-1067`)**:
On the repaired `(8k + 4)`-node twin-candidate correlated instance (`Ex1RepV k`), AVD always
returns the default node `t` and has expected additive approximation at least `k` for EVERY
choice of default node `t` (linear in the number of nodes `8k + 4`). -/
theorem example1_repaired_avd_approx_ge (k : ℕ) (t : Ex1RepV k) :
    (k : ℝ) ≤ expectedAdditiveApprox (ex1RepMeasure k) (avd t) := by
  rw [expectedAdditiveApprox_eq_integral]
  unfold ex1RepMeasure
  rw [integral_quarter_dirac_sum]
  simp only [additiveApprox_eq_sub, avd_ex1Rep_eq_default, maxInDegree_ex1Rep, inDegree_ex1Rep]
  cases t with
  | inl _ => simp
  | inr x =>
    cases x with
    | inl _ => simp
    | inr bc =>
      rcases bc with ⟨b, _⟩
      cases b <;> simp

/-- On the repaired `(8k + 4)`-node Example 1 instance, choosing an optimal default candidate
`a₁ = Sum.inr (Sum.inr (false, false))` gives expected additive approximation equal to `k`. -/
theorem example1_repaired_avd_approx_eq (k : ℕ) :
    expectedAdditiveApprox (ex1RepMeasure k)
      (avd (Sum.inr (Sum.inr (false, false)))) = (k : ℝ) := by
  rw [expectedAdditiveApprox_eq_integral]
  unfold ex1RepMeasure
  rw [integral_quarter_dirac_sum]
  simp only [additiveApprox_eq_sub, avd_ex1Rep_eq_default, maxInDegree_ex1Rep, inDegree_ex1Rep]
  simp

/-! ### Joint non-vacuity witnesses on non-degenerate (`|V| ≥ 4`) instances -/

/-- Non-degenerate joint non-vacuity witness: on `Fin 4`, there exists a non-constant nomination
profile `G` with strict maximum in-degree `3`, where `avd 0` is impartial, selects node `3 ≠ 0`
(strictly beating the constant mechanism `constMech 0`), and achieves additive approximation `0`
while `constMech 0` has additive approximation `3`. -/
theorem nonvacuity_avd_vs_constMech :
    ∃ (G : NominationProfile (Fin 4)),
      IsImpartial (avd (0 : Fin 4)) ∧
      IsImpartial (constMech (0 : Fin 4)) ∧
      avd (0 : Fin 4) G = 3 ∧
      additiveApprox (avd (0 : Fin 4)) G = 0 ∧
      additiveApprox (constMech (0 : Fin 4)) G = 3 := by
  classical
  let G : NominationProfile (Fin 4) :=
    { Adj := fun u v ↦ u ≠ 3 ∧ v = 3
      loopless := fun u h ↦ h.1 h.2 }
  have hd0 : inDegree G 0 = 0 := by
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 4 ↦ G.Adj u 0) = ∅ := by
      ext u; fin_cases u <;> simp [G]
    simp [h]
  have hd1 : inDegree G 1 = 0 := by
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 4 ↦ G.Adj u 1) = ∅ := by
      ext u; fin_cases u <;> simp [G]
    simp [h]
  have hd2 : inDegree G 2 = 0 := by
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 4 ↦ G.Adj u 2) = ∅ := by
      ext u; fin_cases u <;> simp [G]
    simp [h]
  have hd3 : inDegree G 3 = 3 := by
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 4 ↦ G.Adj u 3) = {0, 1, 2} := by
      ext u; fin_cases u <;> simp [G]
    simp [h]
  have hmax : maxInDegree G = 3 := by
    apply le_antisymm
    · rw [maxInDegree_le_iff]; intro j; fin_cases j <;> simp [hd0, hd1, hd2, hd3]
    · calc (3 : ℕ) = inDegree G 3 := hd3.symm
        _ ≤ maxInDegree G := inDegree_le_maxInDegree G 3
  have hbeats : BeatsAll (0 : Fin 4) G 3 := by
    rw [beatsAll_iff]
    intro v hv
    rw [beats_iff]
    fin_cases v
    · have h3 : inDegreeOn G (Finset.univ \ {3, 0, 0}) 3 = 2 := by
        rw [inDegreeOn_eq_card_filter]
        have h : ((Finset.univ \ ({3, 0, 0} : Finset (Fin 4))).filter fun u ↦ G.Adj u 3) =
            {1, 2} := by
          ext u; fin_cases u <;> simp [G]
        rw [h]; decide
      have h0 : inDegreeOn G (Finset.univ \ {3, 0, 0}) 0 = 0 := by
        rw [inDegreeOn_eq_card_filter]
        have h : ((Finset.univ \ ({3, 0, 0} : Finset (Fin 4))).filter fun u ↦ G.Adj u 0) = ∅ := by
          ext u; fin_cases u <;> simp [G]
        rw [h]; decide
      change inDegreeOn G (Finset.univ \ {3, 0, 0}) 0 < inDegreeOn G (Finset.univ \ {3, 0, 0}) 3
      omega
    · have h3 : inDegreeOn G (Finset.univ \ {3, 1, 0}) 3 = 1 := by
        rw [inDegreeOn_eq_card_filter]
        have h : ((Finset.univ \ ({3, 1, 0} : Finset (Fin 4))).filter fun u ↦ G.Adj u 3) = {2} := by
          ext u; fin_cases u <;> simp [G]
        rw [h]; decide
      have h1 : inDegreeOn G (Finset.univ \ {3, 1, 0}) 1 = 0 := by
        rw [inDegreeOn_eq_card_filter]
        have h : ((Finset.univ \ ({3, 1, 0} : Finset (Fin 4))).filter fun u ↦ G.Adj u 1) = ∅ := by
          ext u; fin_cases u <;> simp [G]
        rw [h]; decide
      change inDegreeOn G (Finset.univ \ {3, 1, 0}) 1 < inDegreeOn G (Finset.univ \ {3, 1, 0}) 3
      omega
    · have h3 : inDegreeOn G (Finset.univ \ {3, 2, 0}) 3 = 1 := by
        rw [inDegreeOn_eq_card_filter]
        have h : ((Finset.univ \ ({3, 2, 0} : Finset (Fin 4))).filter fun u ↦ G.Adj u 3) = {1} := by
          ext u; fin_cases u <;> simp [G]
        rw [h]; decide
      have h2 : inDegreeOn G (Finset.univ \ {3, 2, 0}) 2 = 0 := by
        rw [inDegreeOn_eq_card_filter]
        have h : ((Finset.univ \ ({3, 2, 0} : Finset (Fin 4))).filter fun u ↦ G.Adj u 2) = ∅ := by
          ext u; fin_cases u <;> simp [G]
        rw [h]; decide
      change inDegreeOn G (Finset.univ \ {3, 2, 0}) 2 < inDegreeOn G (Finset.univ \ {3, 2, 0}) 3
      omega
    · exact absurd rfl hv
  refine ⟨G, avd_isImpartial 0, constMech_isImpartial 0, avd_eq_of_beatsAll hbeats, ?_, ?_⟩
  · rw [additiveApprox_eq_sub, avd_eq_of_beatsAll hbeats, hmax, hd3]
  · rw [additiveApprox_eq_sub, constMech_apply, hmax, hd0]

end

end Papers.arxiv_2102_09002
