module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Yokoi's Characterization and Exact Min-EP HRLQ Algorithm (Section 3.1)

Proves Yokoi's (2020) characterization of envy-free feasible matchings in HRLQ under standard Lean
axioms (built on `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance.deferredAcceptance`),
establishes the edge-deletion lemmas, proves correctness of the exact Min-EP HRLQ algorithm of
Section 3.1 (`main.tex:241-252`), and provides the hospital-proposing Deferred Acceptance soundness
theorem used by our linear-time Word-RAM implementation.

## Main definitions

- `Papers.arxiv_2110_15559.HRLQInstance.lowerQuotaInstance`: the modified HR instance `I*` whose
  upper quotas equal the lower quotas `l_h` of `I`.
- `Papers.arxiv_2110_15559.HRLQInstance.yokoiEnvyFree`: computable algorithm deciding and
  constructing an envy-free feasible matching of `I`.
- `Papers.arxiv_2110_15559.HRLQInstance.deleteEdges`: modified HRLQ instance `I' = I \ B`
  obtained by deleting acceptable pairs `B`.
- `Papers.arxiv_2110_15559.HRLQInstance.solveMinEP`: computable exact Min-EP HRLQ solver
  searching over deleted edge subsets `B` of size `k = 0, 1, ..., |E|`.
- `Papers.arxiv_2110_15559.HRLQInstance.HospDAInv`: invariant of hospital-proposing Deferred
  Acceptance on `I \ B` with lower-quota capacities.

## Main results

- `Papers.arxiv_2110_15559.HRLQInstance.yokoi_exists_envyFree_iff`: Yokoi's characterization —
  `I` admits an envy-free feasible matching iff `I*.deferredAcceptance` fills every lower quota.
- `Papers.arxiv_2110_15559.HRLQInstance.envyPairCount_le_of_deleteEdges_isEnvyFree`: any
  envy-free feasible matching of `I \ B` is feasible in `I` with at most `|B|` envy-pairs.
- `Papers.arxiv_2110_15559.HRLQInstance.isEnvyFree_deleteEdges_envyPairs`: deleting all
  envy-pairs of a feasible matching `M` yields an instance in which `M` is feasible and envy-free.
- `Papers.arxiv_2110_15559.HRLQInstance.solveMinEP_isSome_iff`,
  `Papers.arxiv_2110_15559.HRLQInstance.solveMinEP_isMinEPMatching`: exactness of `solveMinEP`.
- `Papers.arxiv_2110_15559.HRLQInstance.HospDAInv.not_exists_envyFree_of_exhausted`,
  `Papers.arxiv_2110_15559.HRLQInstance.HospDAInv.isFeasible_and_isEnvyFree_of_filled`:
  soundness and completeness of hospital-proposing DA with early abort.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching

namespace HRLQInstance

variable {m n : ℕ} (I : HRLQInstance m n)

/-! ### 1. Yokoi's Characterization of Envy-Free Feasible Matchings -/

/-- The modified Hospitals/Residents instance `I*` associated with an HRLQ instance `I`: identical
preference lists, with hospital capacities equal to the lower quotas `I.lower`. -/
@[expose] def lowerQuotaInstance : ManyToOneInstance m n where
  resPref := I.resPref
  hospPref := I.hospPref
  quota := I.lower

/-- Every stable matching of `I.lowerQuotaInstance` that fills all lower quotas is an envy-free
feasible matching of `I`. -/
theorem isFeasible_and_isEnvyFree_of_isStable_lowerQuota {M : ManyToOneMatching m n}
    (hstab : I.lowerQuotaInstance.IsStable M)
    (hfull : ∀ h, (M.residents h).card = I.lower h) :
    I.IsFeasibleMatching M ∧ I.IsEnvyFree M := by
  refine ⟨?_, ?_⟩
  · rw [I.isFeasibleMatching_iff]
    refine ⟨hstab.2.1, fun h ↦ ?_⟩
    rw [hfull h]
    exact ⟨le_rfl, I.lower_le_upper h⟩
  · intro r h henv
    exact hstab.2.2 r h ⟨henv.1, (I.mem_resPref_iff r h).1 henv.acceptable, Or.inr henv.2⟩

/-- Core cardinality argument for Yokoi's theorem: if a matching `M*` of `I` satisfies
individual rationality, `|M*(h)| ≤ l_h` for all `h`, and the hospital-proposing / stability
blocking condition relative to a set of exhausted hospitals `H_ex`, then whenever some hospital in
`H_ex` has `|M*(h)| < l_h`, NO envy-free feasible matching of `I` can exist. -/
private theorem not_exists_envyFree_of_partial_blocking {Mstar : ManyToOneMatching m n}
    (hir_star : I.IsIndividuallyRational Mstar)
    (hcap_star : ∀ h, (Mstar.residents h).card ≤ I.lower h)
    (Hex : Finset (Fin n))
    (hHex_ex : ∃ h ∈ Hex, (Mstar.residents h).card < I.lower h)
    (hHex_block : ∀ h ∈ Hex, ∀ r, I.Acceptable r h →
      I.resRank r (Mstar.hospital r) ≤ I.resRank r (some h))
    (hH_block : ∀ h, ∀ r ∈ Mstar.residents h, ∀ r', I.Acceptable r' h →
      I.hospRank h r' < I.hospRank h r →
      I.resRank r' (Mstar.hospital r') ≤ I.resRank r' (some h)) :
    ¬ ∃ M, I.IsFeasibleMatching M ∧ I.IsEnvyFree M := by
  classical
  rintro ⟨M, hM_feas, hM_ef⟩
  let A : Finset (Fin m) := Finset.univ.filter fun r ↦
    I.resRank r (Mstar.hospital r) < I.resRank r (M.hospital r)
  let HA : Finset (Fin n) := Finset.univ.filter fun h ↦
    ∃ r ∈ A, Mstar.hospital r = some h
  let H0 : Finset (Fin n) := HA ∪ Hex
  -- Show every resident `r'` matched to `h ∈ H0` in `M` is also matched to some `h' ∈ H0` in `M*`.
  have hsub_res : H0.biUnion M.residents ⊆ H0.biUnion Mstar.residents := by
    intro r' hr'
    rcases Finset.mem_biUnion.1 hr' with ⟨h, hh0, hr'_h⟩
    have hMr' : M.hospital r' = some h := ManyToOneMatching.mem_residents.1 hr'_h
    have hacc' : I.Acceptable r' h := ((I.isFeasibleMatching_iff.1 hM_feas).1 r' h hMr').1
    -- Step 1: `r'` weakly prefers `M*(r')` to `h`.
    have hle : I.resRank r' (Mstar.hospital r') ≤ I.resRank r' (some h) := by
      rcases Finset.mem_union.1 hh0 with hhA | hhEx
      · rcases (Finset.mem_filter.1 hhA).2 with ⟨r, hrA, hMr⟩
        have hr_lt : I.resRank r (some h) < I.resRank r (M.hospital r) := by
          have := (Finset.mem_filter.1 hrA).2
          rwa [hMr] at this
        have hne : r ≠ r' := by
          intro heq
          subst heq
          rw [hMr'] at hr_lt
          exact lt_irrefl _ hr_lt
        have hr_hosp : r ∈ I.hospPref h := (hir_star r h hMr).2
        have hr'_hosp : r' ∈ I.hospPref h := (I.mem_resPref_iff r' h).1 hacc'
        have hrk_ne : I.hospRank h r ≠ I.hospRank h r' := by
          intro heq
          exact hne ((List.idxOf_inj hr_hosp).1 heq)
        have hrk_not_lt : ¬ I.hospRank h r < I.hospRank h r' := fun hlt ↦
          hM_ef r h ⟨hr_lt, r', hr'_h, hlt⟩
        have hrk_lt : I.hospRank h r' < I.hospRank h r := by omega
        exact hH_block h r (ManyToOneMatching.mem_residents.2 hMr) r' hacc' hrk_lt
      · exact hHex_block h hhEx r' hacc'
    -- Step 2: `M*(r')` cannot be `none`, and its hospital lies in `H0`.
    have hlt_none : I.resRank r' (Mstar.hospital r') < I.resRank r' none :=
      lt_of_le_of_lt hle ((I.resRank_some_lt_none_iff r' h).2 hacc')
    cases hMstar : Mstar.hospital r' with
    | none =>
      rw [hMstar] at hlt_none
      exact absurd hlt_none (lt_irrefl _)
    | some h' =>
      rw [hMstar] at hle
      refine Finset.mem_biUnion.2 ⟨h', ?_, ManyToOneMatching.mem_residents.2 hMstar⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, r', ?_, hMstar⟩)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hMstar, hMr']
        exact hlt
      · have hh'_eq : h' = h := Option.some.inj (I.eq_of_resRank_eq hacc' heq.symm)
        exact hh'_eq ▸ hh0
  -- Disjointness of `residents` across hospitals.
  have hdisj_M : (H0 : Set (Fin n)).PairwiseDisjoint M.residents := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.2 fun r hr₁ hr₂ ↦ ?_
    rw [ManyToOneMatching.mem_residents] at hr₁ hr₂
    exact hne (Option.some.inj (hr₁.symm.trans hr₂))
  have hdisj_Mstar : (H0 : Set (Fin n)).PairwiseDisjoint Mstar.residents := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.2 fun r hr₁ hr₂ ↦ ?_
    rw [ManyToOneMatching.mem_residents] at hr₁ hr₂
    exact hne (Option.some.inj (hr₁.symm.trans hr₂))
  -- Cardinality contradiction on `H0`.
  have hsum_le : ∑ h ∈ H0, I.lower h ≤ ∑ h ∈ H0, (Mstar.residents h).card := by
    calc ∑ h ∈ H0, I.lower h
        ≤ ∑ h ∈ H0, (M.residents h).card := Finset.sum_le_sum fun h _ ↦ hM_feas.lower_le_card h
      _ = (H0.biUnion M.residents).card := (Finset.card_biUnion hdisj_M).symm
      _ ≤ (H0.biUnion Mstar.residents).card := Finset.card_le_card hsub_res
      _ = ∑ h ∈ H0, (Mstar.residents h).card := Finset.card_biUnion hdisj_Mstar
  rcases hHex_ex with ⟨h₀, hh₀_ex, hh₀_lt⟩
  have hsum_lt : ∑ h ∈ H0, (Mstar.residents h).card < ∑ h ∈ H0, I.lower h :=
    Finset.sum_lt_sum (fun h _ ↦ hcap_star h) ⟨h₀, Finset.mem_union_right _ hh₀_ex, hh₀_lt⟩
  omega

/-- If `I` admits an envy-free feasible matching, then every stable matching `M*` of
`I.lowerQuotaInstance` fills every hospital's lower quota. -/
theorem card_residents_eq_lower_of_isStable_of_exists_envyFree {Mstar : ManyToOneMatching m n}
    (hstab : I.lowerQuotaInstance.IsStable Mstar)
    (hex : ∃ M, I.IsFeasibleMatching M ∧ I.IsEnvyFree M) (h : Fin n) :
    (Mstar.residents h).card = I.lower h := by
  by_contra hne
  have hle : (Mstar.residents h).card ≤ I.lower h := hstab.1 h
  have hlt : (Mstar.residents h).card < I.lower h := lt_of_le_of_ne hle hne
  let Hex : Finset (Fin n) := Finset.univ.filter fun h' ↦ (Mstar.residents h').card < I.lower h'
  have hno := I.not_exists_envyFree_of_partial_blocking hstab.2.1 hstab.1 Hex
    ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, hlt⟩
    (fun h' hh' r hacc ↦ by
      by_contra hgt
      push Not at hgt
      exact hstab.2.2 r h' ⟨hgt, (I.mem_resPref_iff r h').1 hacc,
        Or.inl (Finset.mem_filter.1 hh').2⟩)
    (fun h' r hr r' hacc hrk ↦ by
      by_contra hgt
      push Not at hgt
      exact hstab.2.2 r' h' ⟨hgt, (I.mem_resPref_iff r' h').1 hacc,
        Or.inr ⟨r, hr, hrk⟩⟩)
  exact hno hex

/-- **Yokoi's Characterization (2020)** (`main.tex:85, 242`): an HRLQ instance `I` admits an
envy-free feasible matching if and only if resident-proposing deferred acceptance on
`I.lowerQuotaInstance` fills every hospital's lower quota. -/
theorem yokoi_exists_envyFree_iff :
    (∃ M, I.IsFeasibleMatching M ∧ I.IsEnvyFree M) ↔
      ∀ h, (I.lowerQuotaInstance.deferredAcceptance.residents h).card = I.lower h :=
  ⟨fun hex h ↦ I.card_residents_eq_lower_of_isStable_of_exists_envyFree
      I.lowerQuotaInstance.isStable_deferredAcceptance hex h,
   fun hfull ↦ ⟨I.lowerQuotaInstance.deferredAcceptance,
      I.isFeasible_and_isEnvyFree_of_isStable_lowerQuota
        I.lowerQuotaInstance.isStable_deferredAcceptance hfull⟩⟩

/-- Computable Yokoi algorithm: runs deferred acceptance on `I.lowerQuotaInstance` and returns it
iff every hospital fills its lower quota. -/
@[expose] def yokoiEnvyFree : Option (ManyToOneMatching m n) :=
  let M := I.lowerQuotaInstance.deferredAcceptance
  if ∀ h, (M.residents h).card = I.lower h then some M else none

/-- `I.yokoiEnvyFree` succeeds iff `I` admits an envy-free feasible matching. -/
theorem yokoiEnvyFree_isSome_iff :
    I.yokoiEnvyFree.isSome ↔ ∃ M, I.IsFeasibleMatching M ∧ I.IsEnvyFree M := by
  dsimp only [yokoiEnvyFree]
  split_ifs with h
  · simp [I.yokoi_exists_envyFree_iff.2 h]
  · simp [I.yokoi_exists_envyFree_iff, h]

/-- Whenever `I.yokoiEnvyFree = some M`, `M` is an envy-free feasible matching of `I`. -/
theorem isFeasible_and_isEnvyFree_of_yokoiEnvyFree_eq_some {M : ManyToOneMatching m n}
    (hM : I.yokoiEnvyFree = some M) : I.IsFeasibleMatching M ∧ I.IsEnvyFree M := by
  dsimp only [yokoiEnvyFree] at hM
  split_ifs at hM with hfull
  cases hM
  exact I.isFeasible_and_isEnvyFree_of_isStable_lowerQuota
    I.lowerQuotaInstance.isStable_deferredAcceptance hfull

/-! ### 2. Edge Deletion Lemmas (`I' = I \ B`) -/

private lemma idxOf_filter_lt_iff {α : Type*} [DecidableEq α] {l : List α} (hnodup : l.Nodup)
    {p : α → Bool} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true) :
    (l.filter p).idxOf a < (l.filter p).idxOf b ↔ l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [hpa, ↓reduceIte, List.idxOf_cons_self]
      by_cases hEq : x = b
      · subst hEq; simp
      · have hne : (x == b) = false := beq_false_of_ne hEq
        simp only [List.idxOf_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_succ]
    · by_cases hxb : x = b
      · subst hxb
        have hne : (x == a) = false := beq_false_of_ne hxa
        simp only [hpb, ↓reduceIte, List.idxOf_cons, hne, Bool.false_eq_true, beq_self_eq_true,
          Nat.not_lt_zero]
      · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm hxa)
        have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left (Ne.symm hxb)
        have hnea : (x == a) = false := beq_false_of_ne hxa
        have hneb : (x == b) = false := beq_false_of_ne hxb
        simp only [List.idxOf_cons, hnea, hneb, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simp only [List.idxOf_cons, hnea, hneb, Bool.false_eq_true, ↓reduceIte,
            Nat.succ_lt_succ_iff]
          exact ih hnodup.2 ha' hb'
        · rw [Nat.succ_lt_succ_iff]
          exact ih hnodup.2 ha' hb'

/-- Modified HRLQ instance `I' = I \ B` obtained by deleting every resident–hospital pair in `B`
from both preference lists while preserving relative preferences and all quotas (`main.tex:242`). -/
@[expose] def deleteEdges (B : Finset (Fin m × Fin n)) : HRLQInstance m n where
  resPref r := (I.resPref r).filter fun h ↦ decide ((r, h) ∉ B)
  hospPref h := (I.hospPref h).filter fun r ↦ decide ((r, h) ∉ B)
  quota := I.quota
  lower := I.lower
  lower_le_upper := I.lower_le_upper
  resPref_nodup r := (I.resPref_nodup r).filter _
  hospPref_nodup h := (I.hospPref_nodup h).filter _
  mem_resPref_iff r h := by
    simp only [List.mem_filter, decide_eq_true_eq, I.mem_resPref_iff]

/-- Deleting the empty edge set leaves an HRLQ instance unchanged. -/
theorem deleteEdges_empty : I.deleteEdges ∅ = I := by
  cases I
  simp [deleteEdges]

/-- Every feasible matching of `I.deleteEdges B` is feasible in `I`. -/
theorem isFeasibleMatching_of_deleteEdges {B : Finset (Fin m × Fin n)}
    {M : ManyToOneMatching m n} (hM : (I.deleteEdges B).IsFeasibleMatching M) :
    I.IsFeasibleMatching M := by
  rw [I.isFeasibleMatching_iff]
  rw [(I.deleteEdges B).isFeasibleMatching_iff] at hM
  refine ⟨fun r h hMr ↦ ?_, hM.2⟩
  have h1 := hM.1 r h hMr
  exact ⟨(List.mem_filter.1 h1.1).1, (List.mem_filter.1 h1.2).1⟩

/-- Every envy-pair of an individually rational matching `M` in `I` that is not in `B` remains an
envy-pair of `M` in `I.deleteEdges B` (provided `M` uses no edges of `B`). -/
theorem isEnvyPair_deleteEdges_of_notMem {B : Finset (Fin m × Fin n)}
    {M : ManyToOneMatching m n} (hirB : (I.deleteEdges B).IsIndividuallyRational M)
    {r : Fin m} {h : Fin n} (he : I.IsEnvyPair M r h) (hnotB : (r, h) ∉ B) :
    (I.deleteEdges B).IsEnvyPair M r h := by
  have hacc : h ∈ I.resPref r := he.acceptable
  have hacc' : h ∈ (I.deleteEdges B).resPref r :=
    List.mem_filter.2 ⟨hacc, decide_eq_true hnotB⟩
  have hres_lt : (I.deleteEdges B).resRank r (some h) <
      (I.deleteEdges B).resRank r (M.hospital r) := by
    cases hMr : M.hospital r with
    | none => exact ((I.deleteEdges B).resRank_some_lt_none_iff r h).2 hacc'
    | some h₀ =>
      have hh₀' := List.mem_filter.1 (hirB r h₀ hMr).1
      rw [ManyToOneInstance.resRank_some, ManyToOneInstance.resRank_some]
      have horig : (I.resPref r).idxOf h < (I.resPref r).idxOf h₀ := by
        simpa [hMr] using he.1
      exact (idxOf_filter_lt_iff (I.resPref_nodup r) hacc hh₀'.1
        (decide_eq_true hnotB) hh₀'.2).2 horig
  rcases he.2 with ⟨r', hr', hhosp_lt⟩
  have hMr' : M.hospital r' = some h := ManyToOneMatching.mem_residents.1 hr'
  have hr'_mem := List.mem_filter.1 (hirB r' h hMr').2
  have hr_mem : r ∈ I.hospPref h := (I.mem_resPref_iff r h).1 hacc
  refine ⟨hres_lt, r', hr', ?_⟩
  exact (idxOf_filter_lt_iff (I.hospPref_nodup h) hr_mem hr'_mem.1
    (decide_eq_true hnotB) hr'_mem.2).2 hhosp_lt

/-- **Forward deletion lemma (`main.tex:249`)**: if `M` is feasible and envy-free in
`I.deleteEdges B`, then `M` is feasible in `I` and `I.envyPairCount M ≤ B.card`. -/
theorem envyPairCount_le_of_deleteEdges_isEnvyFree {B : Finset (Fin m × Fin n)}
    {M : ManyToOneMatching m n} (hM : (I.deleteEdges B).IsFeasibleMatching M)
    (hef : (I.deleteEdges B).IsEnvyFree M) :
    I.IsFeasibleMatching M ∧ I.envyPairCount M ≤ B.card := by
  refine ⟨I.isFeasibleMatching_of_deleteEdges hM, ?_⟩
  have hsub : I.envyPairs M ⊆ B := by
    intro ⟨r, h⟩ hp
    rw [mem_envyPairs] at hp
    by_contra hnotB
    exact hef r h
      (I.isEnvyPair_deleteEdges_of_notMem ((I.deleteEdges B).isFeasibleMatching_iff.1 hM).1
        hp hnotB)
  exact Finset.card_le_card hsub

/-- **Backward deletion lemma (`main.tex:249`)**: deleting all envy-pairs `I.envyPairs M` of a
feasible matching `M` yields an instance in which `M` is feasible and envy-free. -/
theorem isFeasible_and_isEnvyFree_deleteEdges_envyPairs {M : ManyToOneMatching m n}
    (hM : I.IsFeasibleMatching M) :
    (I.deleteEdges (I.envyPairs M)).IsFeasibleMatching M ∧
      (I.deleteEdges (I.envyPairs M)).IsEnvyFree M := by
  set B := I.envyPairs M
  rw [(I.deleteEdges B).isFeasibleMatching_iff]
  rw [I.isFeasibleMatching_iff] at hM
  refine ⟨⟨?_, hM.2⟩, ?_⟩
  · intro r h hMr
    have hir := hM.1 r h hMr
    have hnotB : (r, h) ∉ B := by
      rw [mem_envyPairs]
      exact I.not_isEnvyPair_of_hospital_eq hMr
    exact ⟨List.mem_filter.2 ⟨hir.1, decide_eq_true hnotB⟩,
      List.mem_filter.2 ⟨hir.2, decide_eq_true hnotB⟩⟩
  · intro r h henv'
    have hacc' : h ∈ (I.deleteEdges B).resPref r := henv'.acceptable
    have hfilt := List.mem_filter.1 hacc'
    have hacc : h ∈ I.resPref r := hfilt.1
    have hnotB : (r, h) ∉ B := of_decide_eq_true hfilt.2
    -- Show `(r, h)` is also an envy-pair in `I`, contradicting `hnotB`!
    have hres_lt : I.resRank r (some h) < I.resRank r (M.hospital r) := by
      cases hMr : M.hospital r with
      | none => exact (I.resRank_some_lt_none_iff r h).2 hacc
      | some h₀ =>
        have hh₀ : h₀ ∈ I.resPref r := (hM.1 r h₀ hMr).1
        have hnotB₀ : (r, h₀) ∉ B := by
          rw [mem_envyPairs]; exact I.not_isEnvyPair_of_hospital_eq hMr
        have hlt' : ((I.resPref r).filter fun x ↦ decide ((r, x) ∉ B)).idxOf h <
            ((I.resPref r).filter fun x ↦ decide ((r, x) ∉ B)).idxOf h₀ := by
          simpa [hMr, deleteEdges] using henv'.1
        exact (idxOf_filter_lt_iff (I.resPref_nodup r) hacc hh₀
          (decide_eq_true hnotB) (decide_eq_true hnotB₀)).1 hlt'
    rcases henv'.2 with ⟨r', hr', hhosp_lt'⟩
    have hMr' : M.hospital r' = some h := ManyToOneMatching.mem_residents.1 hr'
    have hr'_mem : r' ∈ I.hospPref h := (hM.1 r' h hMr').2
    have hnotB' : (r', h) ∉ B := by
      rw [mem_envyPairs]; exact I.not_isEnvyPair_of_hospital_eq hMr'
    have hr_mem : r ∈ I.hospPref h := (I.mem_resPref_iff r h).1 hacc
    have hhosp_lt : I.hospRank h r < I.hospRank h r' :=
      (idxOf_filter_lt_iff (I.hospPref_nodup h) hr_mem hr'_mem
        (decide_eq_true hnotB) (decide_eq_true hnotB')).1 hhosp_lt'
    exact hnotB ((I.mem_envyPairs).2 ⟨hres_lt, r', hr', hhosp_lt⟩)

/-! ### 3. High-Level Exact Min-EP Algorithm (`main.tex:241-252`) -/

/-- Search all `k`-element edge subsets `B ⊆ I.edges` via Yokoi's algorithm. -/
noncomputable def trySizeK (k : ℕ) : Option (ManyToOneMatching m n) :=
  ((I.edges.powersetCard k).toList).findSome? fun B ↦ (I.deleteEdges B).yokoiEnvyFree

/-- High-level exact Min-EP HRLQ algorithm (`main.tex:241-252`, starting from `k = 0` so that
instances with `t = 0` envy-pairs are handled optimally). -/
noncomputable def solveMinEP : Option (ManyToOneMatching m n) :=
  (List.range (I.edges.card + 1)).findSome? fun k ↦ I.trySizeK k

private theorem trySizeK_eq_some_iff {k : ℕ} {M : ManyToOneMatching m n} :
    I.trySizeK k = some M →
      ∃ B ⊆ I.edges, B.card = k ∧ (I.deleteEdges B).yokoiEnvyFree = some M := by
  intro h
  unfold trySizeK at h
  obtain ⟨B, hB_mem, hByok⟩ := List.exists_of_findSome?_eq_some h
  rw [Finset.mem_toList, Finset.mem_powersetCard] at hB_mem
  exact ⟨B, hB_mem.1, hB_mem.2, hByok⟩

private theorem trySizeK_isSome_of_exists {k : ℕ} {B : Finset (Fin m × Fin n)}
    (hB_sub : B ⊆ I.edges) (hB_card : B.card = k)
    (hex : ∃ M, (I.deleteEdges B).IsFeasibleMatching M ∧ (I.deleteEdges B).IsEnvyFree M) :
    (I.trySizeK k).isSome := by
  unfold trySizeK
  rw [Option.isSome_iff_exists]
  have hByok : ((I.deleteEdges B).yokoiEnvyFree).isSome :=
    (I.deleteEdges B).yokoiEnvyFree_isSome_iff.2 hex
  obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hByok
  have hB_in : B ∈ (I.edges.powersetCard k).toList := by
    rw [Finset.mem_toList, Finset.mem_powersetCard]
    exact ⟨hB_sub, hB_card⟩
  by_contra hnone
  push Not at hnone
  have hnil : ((I.edges.powersetCard k).toList).findSome?
      (fun B ↦ (I.deleteEdges B).yokoiEnvyFree) = none := by
    cases h : ((I.edges.powersetCard k).toList).findSome?
      (fun B ↦ (I.deleteEdges B).yokoiEnvyFree) with
    | none => rfl
    | some M' => exact absurd h (hnone M')
  have := (List.findSome?_eq_none_iff.1 hnil) B hB_in
  rw [hM] at this
  cases this

/-- `I.solveMinEP` outputs a matching iff `I` admits a feasible matching. -/
theorem solveMinEP_isSome_iff :
    I.solveMinEP.isSome ↔ I.HasFeasibleMatching := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 h
    unfold solveMinEP at hM
    obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some hM
    obtain ⟨B, _, _, hByok⟩ := I.trySizeK_eq_some_iff hk
    obtain ⟨hfeasB, hefB⟩ :=
      (I.deleteEdges B).isFeasible_and_isEnvyFree_of_yokoiEnvyFree_eq_some hByok
    exact ⟨M, (I.envyPairCount_le_of_deleteEdges_isEnvyFree hfeasB hefB).1⟩
  · intro ⟨M, hM⟩
    set B := I.envyPairs M
    have hB_sub : B ⊆ I.edges := I.envyPairs_subset_edges M
    have hB_le : B.card ≤ I.edges.card := Finset.card_le_card hB_sub
    have htry := I.trySizeK_isSome_of_exists hB_sub rfl
      ⟨M, I.isFeasible_and_isEnvyFree_deleteEdges_envyPairs hM⟩
    obtain ⟨M', hM'⟩ := Option.isSome_iff_exists.1 htry
    unfold solveMinEP
    rw [Option.isSome_iff_exists]
    by_contra hnone
    push Not at hnone
    have hnil : (List.range (I.edges.card + 1)).findSome? (fun k ↦ I.trySizeK k) = none := by
      cases h : (List.range (I.edges.card + 1)).findSome? (fun k ↦ I.trySizeK k) with
      | none => rfl
      | some M'' => exact absurd h (hnone M'')
    have := (List.findSome?_eq_none_iff.1 hnil) B.card (List.mem_range.2 (by omega))
    rw [hM'] at this
    cases this

/-- **Exactness of `solveMinEP` (`main.tex:248-250`)**: whenever `I.solveMinEP = some M`, `M` is
a feasible matching of `I` minimizing the number of envy-pairs. -/
theorem solveMinEP_isMinEPMatching {M : ManyToOneMatching m n} (hM : I.solveMinEP = some M) :
    I.IsMinEPMatching M := by
  unfold solveMinEP at hM
  -- Find the FIRST `k` in `List.range (I.edges.card + 1)` with `I.trySizeK k = some M`.
  have hfirst : ∃ k < I.edges.card + 1,
      I.trySizeK k = some M ∧ ∀ j < k, I.trySizeK j = none := by
    suffices ∀ L : List ℕ, L.findSome? (fun k ↦ I.trySizeK k) = some M →
        ∃ (i : ℕ) (hi : i < L.length), I.trySizeK (L[i]'hi) = some M ∧
          ∀ j (hj : j < i), I.trySizeK (L[j]'(lt_trans hj hi)) = none by
      obtain ⟨i, hi, heq, hprev⟩ := this (List.range (I.edges.card + 1)) hM
      rw [List.length_range] at hi
      rw [List.getElem_range] at heq
      refine ⟨i, hi, heq, fun j hj ↦ ?_⟩
      simpa [List.getElem_range] using hprev j hj
    intro L
    induction L with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro h
      rw [List.findSome?_cons] at h
      cases hx : I.trySizeK x with
      | some M' =>
        rw [hx] at h
        cases h
        exact ⟨0, Nat.zero_lt_succ _, hx, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | none =>
        rw [hx] at h
        obtain ⟨i, hi, heq, hprev⟩ := ih h
        refine ⟨i + 1, Nat.succ_lt_succ hi, heq, fun j hj ↦ ?_⟩
        cases j with
        | zero => exact hx
        | succ j' => exact hprev j' (Nat.lt_of_succ_lt_succ hj)
  obtain ⟨k, _, hk_some, hk_min⟩ := hfirst
  obtain ⟨B, _, hB_card, hByok⟩ := I.trySizeK_eq_some_iff hk_some
  obtain ⟨hfeasB, hefB⟩ :=
    (I.deleteEdges B).isFeasible_and_isEnvyFree_of_yokoiEnvyFree_eq_some hByok
  obtain ⟨hfeas, hle_B⟩ := I.envyPairCount_le_of_deleteEdges_isEnvyFree hfeasB hefB
  refine ⟨hfeas, fun M' hM' ↦ ?_⟩
  have hle_k : I.envyPairCount M ≤ k := hB_card ▸ hle_B
  by_contra hgt
  push Not at hgt
  have hlt_k : (I.envyPairs M').card < k := by rw [I.envyPairCount_eq_card] at hgt; omega
  have htry := I.trySizeK_isSome_of_exists (I.envyPairs_subset_edges M') rfl
    ⟨M', I.isFeasible_and_isEnvyFree_deleteEdges_envyPairs hM'⟩
  rw [hk_min _ hlt_k] at htry
  simp at htry

/-! ### 4. Hospital-Proposing Deferred Acceptance Soundness (for Linear-Time Word-RAM) -/

/-- State invariant of hospital-proposing Deferred Acceptance on `I \ B` with lower-quota
capacities `I.lower`:
- `M` only uses acceptable edges outside `B`;
- every hospital holds at most `I.lower h` residents;
- every hospital `h` has a proposal pointer `ptr h ≤ (I.hospPref h).length` such that every
  resident currently held by `h` lies before `ptr h` in `I.hospPref h`, and every acceptable
  non-deleted resident before `ptr h` in `I.hospPref h` currently holds a match at least as good
  as `h`. -/
structure HospDAInv (B : Finset (Fin m × Fin n)) (M : ManyToOneMatching m n)
    (ptr : Fin n → ℕ) : Prop where
  /-- Every matched pair is mutually acceptable and not deleted. -/
  ir : (I.deleteEdges B).IsIndividuallyRational M
  /-- No hospital exceeds its lower quota capacity. -/
  cap : ∀ h, (M.residents h).card ≤ I.lower h
  /-- Proposal pointers stay within hospital preference list lengths. -/
  ptr_le : ∀ h, ptr h ≤ (I.hospPref h).length
  /-- Every resident currently held by `h` has already been proposed to by `h`. -/
  held_lt_ptr : ∀ h r, M.hospital r = some h → I.hospRank h r < ptr h
  /-- Every non-deleted resident proposed to by `h` holds a partner at least as good as `h`. -/
  proposed_le : ∀ h r, r ∈ I.hospPref h → (r, h) ∉ B → I.hospRank h r < ptr h →
    I.resRank r (M.hospital r) ≤ I.resRank r (some h)

/-- Early-abort soundness of hospital-proposing DA: if the invariant holds and some hospital `h`
exhausted its preference list (`ptr h = (I.hospPref h).length`) while still below `I.lower h`,
then `I.deleteEdges B` admits NO envy-free feasible matching. -/
theorem HospDAInv.not_exists_envyFree_of_exhausted {B : Finset (Fin m × Fin n)}
    {M : ManyToOneMatching m n} {ptr : Fin n → ℕ} (hinv : I.HospDAInv B M ptr)
    {h₀ : Fin n} (hptr : ptr h₀ = (I.hospPref h₀).length)
    (hlt : (M.residents h₀).card < I.lower h₀) :
    ¬ ∃ M', (I.deleteEdges B).IsFeasibleMatching M' ∧ (I.deleteEdges B).IsEnvyFree M' := by
  let I' := I.deleteEdges B
  let Hex : Finset (Fin n) := Finset.univ.filter fun h ↦ ptr h = (I.hospPref h).length
  -- Translate `I.resRank r (M.hospital r) ≤ I.resRank r (some h)` to `I'`.
  have hres_trans : ∀ r h, I'.Acceptable r h →
      I.resRank r (M.hospital r) ≤ I.resRank r (some h) →
      I'.resRank r (M.hospital r) ≤ I'.resRank r (some h) := by
    intro r h hacc' hle
    have hfilt := List.mem_filter.1 hacc'
    have hacc : h ∈ I.resPref r := hfilt.1
    have hnotB : (r, h) ∉ B := of_decide_eq_true hfilt.2
    cases hMr : M.hospital r with
    | none =>
      have hlt_n : I.resRank r (some h) < I.resRank r none :=
        (I.resRank_some_lt_none_iff r h).2 hacc
      rw [hMr] at hle
      omega
    | some h₁ =>
      rw [hMr] at hle
      have hh₁' := List.mem_filter.1 (hinv.ir r h₁ hMr).1
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact ((idxOf_filter_lt_iff (I.resPref_nodup r) hh₁'.1 hacc hh₁'.2
          (decide_eq_true hnotB)).2 hlt').le
      · have hh₁_eq : h₁ = h := Option.some.inj (I.eq_of_resRank_eq hacc heq'.symm)
        subst hh₁_eq
        exact le_rfl
  exact I'.not_exists_envyFree_of_partial_blocking hinv.ir hinv.cap Hex
    ⟨h₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hptr⟩, hlt⟩
    (fun h hh r hacc' ↦ by
      have hfilt := List.mem_filter.1 hacc'
      have hacc : h ∈ I.resPref r := hfilt.1
      have hnotB : (r, h) ∉ B := of_decide_eq_true hfilt.2
      have hr_hosp : r ∈ I.hospPref h := (I.mem_resPref_iff r h).1 hacc
      have hrk_lt : I.hospRank h r < ptr h := by
        rw [(Finset.mem_filter.1 hh).2]
        exact List.idxOf_lt_length_of_mem hr_hosp
      exact hres_trans r h hacc' (hinv.proposed_le h r hr_hosp hnotB hrk_lt))
    (fun h r hr r' hacc' hrk' ↦ by
      have hMr : M.hospital r = some h := ManyToOneMatching.mem_residents.1 hr
      have hfilt := List.mem_filter.1 hacc'
      have hacc : h ∈ I.resPref r' := hfilt.1
      have hnotB : (r', h) ∉ B := of_decide_eq_true hfilt.2
      have hr'_hosp : r' ∈ I.hospPref h := (I.mem_resPref_iff r' h).1 hacc
      have hr_filt := List.mem_filter.1 (hinv.ir r h hMr).2
      have hrk : I.hospRank h r' < I.hospRank h r :=
        (idxOf_filter_lt_iff (I.hospPref_nodup h) hr'_hosp hr_filt.1
          (decide_eq_true hnotB) hr_filt.2).1 hrk'
      have hrk_lt : I.hospRank h r' < ptr h := lt_trans hrk (hinv.held_lt_ptr h r hMr)
      exact hres_trans r' h hacc' (hinv.proposed_le h r' hr'_hosp hnotB hrk_lt))

/-- Success soundness of hospital-proposing DA: if the invariant holds and every hospital reaches
its lower quota (`(M.residents h).card = I.lower h`), then `M` is an envy-free feasible matching
of `I.deleteEdges B` (and hence feasible in `I` with at most `B.card` envy-pairs). -/
theorem HospDAInv.isFeasible_and_isEnvyFree_of_filled {B : Finset (Fin m × Fin n)}
    {M : ManyToOneMatching m n} {ptr : Fin n → ℕ} (hinv : I.HospDAInv B M ptr)
    (hfull : ∀ h, (M.residents h).card = I.lower h) :
    (I.deleteEdges B).IsFeasibleMatching M ∧ (I.deleteEdges B).IsEnvyFree M := by
  let I' := I.deleteEdges B
  refine ⟨?_, ?_⟩
  · rw [I'.isFeasibleMatching_iff]
    refine ⟨hinv.ir, fun h ↦ ?_⟩
    rw [hfull h]
    exact ⟨le_rfl, I.lower_le_upper h⟩
  · intro r h henv
    have hfilt := List.mem_filter.1 henv.acceptable
    have hacc : h ∈ I.resPref r := hfilt.1
    have hnotB : (r, h) ∉ B := of_decide_eq_true hfilt.2
    have hr_hosp : r ∈ I.hospPref h := (I.mem_resPref_iff r h).1 hacc
    rcases henv.2 with ⟨r', hr', hhosp_lt'⟩
    have hMr' : M.hospital r' = some h := ManyToOneMatching.mem_residents.1 hr'
    have hr'_filt := List.mem_filter.1 (hinv.ir r' h hMr').2
    have hhosp_lt : I.hospRank h r < I.hospRank h r' :=
      (idxOf_filter_lt_iff (I.hospPref_nodup h) hr_hosp hr'_filt.1
        (decide_eq_true hnotB) hr'_filt.2).1 hhosp_lt'
    have hle := hinv.proposed_le h r hr_hosp hnotB (lt_trans hhosp_lt (hinv.held_lt_ptr h r' hMr'))
    cases hMr : M.hospital r with
    | none =>
      rw [hMr] at hle
      have := (I.resRank_some_lt_none_iff r h).2 hacc
      omega
    | some h₁ =>
      have hh₁' := List.mem_filter.1 (hinv.ir r h₁ hMr).1
      rw [hMr] at hle
      have hlt' : (I'.resPref r).idxOf h < (I'.resPref r).idxOf h₁ := by
        simpa [hMr] using henv.1
      have hlt : I.resRank r (some h) < I.resRank r (some h₁) :=
        (idxOf_filter_lt_iff (I.resPref_nodup r) hacc hh₁'.1
          (decide_eq_true hnotB) hh₁'.2).1 hlt'
      omega

end HRLQInstance

end Papers.arxiv_2110_15559
