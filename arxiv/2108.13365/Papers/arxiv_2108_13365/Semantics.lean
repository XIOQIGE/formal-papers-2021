module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manolis Pitsikalis, Alexei Lisitsa, Shan
   Luo, "Representation and Processing of Instantaneous and Durative Temporal Phenomena",
   arXiv:2108.13365, https://arxiv.org/abs/2108.13365. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13365.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Semantic Invariants, Allen's Interval Algebra, Figure 2, and Discrepancy Witnesses

This module proves the core semantic theorems of Section 2 (`sec:language`, `sec:semantics`) and
Section 4.2 (`sec:processing`, `fig:tempops`) of *Representation and Processing of Instantaneous
and Durative Temporal Phenomena* (`arXiv:2108.13365`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2108_13365.evalState_isDisjointMaximal`: every state formula `φ ∈ Φ⁻` evaluated
  in a well-formed model holds on pairwise strictly separated (disjoint maximal) intervals
  (lines 191, 695).
* `Papers.arxiv_2108_13365.maxRangeSet_inertia_dichotomy`: commonsense law of inertia for
  `φ ↣ ψ` (line 305).
* `Papers.arxiv_2108_13365.mem_tUnionSet_finite_iff_coalescingChain`,
  `Papers.arxiv_2108_13365.mem_tInterSet_iff_subinterval`,
  `Papers.arxiv_2108_13365.mem_tDiffSet_iff_subinterval`: equivalence between point-set maximal
  intervals and the paper's coalescing-chain and subinterval characterizations (lines 306–318).
* `Papers.arxiv_2108_13365.exists_evalDynamic_not_isDisjointMaximal`: separation theorem showing
  `Φ^=` formulae can hold on strictly overlapping intervals in well-formed models (line 191).
* `Papers.arxiv_2108_13365.allenRel_exhaustive` and
  `Papers.arxiv_2108_13365.allenRel_unique`: pairwise disjointness and joint exhaustiveness of
  Allen's 13 interval relations on finite intervals (`Allen_1983`).
* `Papers.arxiv_2108_13365.fig2_tUnion`, `Papers.arxiv_2108_13365.fig2_tInter`,
  `Papers.arxiv_2108_13365.fig2_tDiff`: exact verification of Figure 2 (`fig:tempops`,
  lines 703–772).
* `Papers.arxiv_2108_13365.maxRangeSetLiteral_not_mem_of_pos`,
  `Papers.arxiv_2108_13365.tUnionSetLiteral_eq_empty`, and
  `Papers.arxiv_2108_13365.tDiffSetClosed_fig2_counterexample`: formal counterexamples to the
  three literal wording discrepancies in Section 2.3 (lines 301, 312–314, 317).
-/

public section

namespace Papers.arxiv_2108_13365

universe u v w

/-! ### Disjointness & Maximality Invariant for `Φ⁻` (lines 191, 695) -/

/-- Maximal range `φ ↣ ψ` always produces pairwise strictly separated (hence disjoint) maximal
intervals. -/
theorem isDisjointMaximal_maxRangeSet (P Q : Set ℕ) :
    IsDisjointMaximal (maxRangeSet P Q) := by
  rw [isDisjointMaximal_iff]
  intro i j hi hj hne
  rw [mem_maxRangeSet_iff] at hi hj
  rw [strictlySeparated_iff]
  rcases hi with ⟨hi_ts, hi_prev, hi_end⟩
  rcases hj with ⟨hj_ts, hj_prev, hj_end⟩
  rcases lt_trichotomy i.ts j.ts with hlt | heq | hgt
  · left
    obtain ⟨te', hts_te', hte'_j, hte'Q, hte'nP⟩ := hj_prev i.ts hlt hi_ts
    cases hite : i.te with
    | top =>
      rw [hite] at hi_end
      exact absurd ⟨hte'Q, hte'nP⟩ (hi_end te' hts_te')
    | coe n =>
      rw [hite] at hi_end
      have hle : n ≤ te' := by
        by_contra hgt_n
        exact hi_end.2.2 te' hts_te' (by omega) ⟨hte'Q, hte'nP⟩
      exact ENat.natCast_lt_natCast.mpr (lt_of_le_of_lt hle hte'_j)
  · exfalso
    cases hite : i.te with
    | top =>
      cases hjte : j.te with
      | top => exact hne (TimeInterval.ext heq (hite.trans hjte.symm))
      | coe m =>
        rw [hite] at hi_end
        rw [hjte] at hj_end
        have hlt_m : i.ts < m := heq ▸ TimeInterval.ts_lt_of_te_eq hjte
        exact hi_end m hlt_m ⟨hj_end.1, hj_end.2.1⟩
    | coe n =>
      cases hjte : j.te with
      | top =>
        rw [hite] at hi_end
        rw [hjte] at hj_end
        have hlt_n : j.ts < n := heq.symm ▸ TimeInterval.ts_lt_of_te_eq hite
        exact hj_end n hlt_n ⟨hi_end.1, hi_end.2.1⟩
      | coe m =>
        rw [hite] at hi_end
        rw [hjte] at hj_end
        rcases lt_trichotomy n m with hnm | hnm | hnm
        · have hlt_n : j.ts < n := heq.symm ▸ TimeInterval.ts_lt_of_te_eq hite
          exact hj_end.2.2 n hlt_n hnm ⟨hi_end.1, hi_end.2.1⟩
        · exact hne (TimeInterval.ext heq (by rw [hite, hjte, hnm]))
        · have hlt_m : i.ts < m := heq ▸ TimeInterval.ts_lt_of_te_eq hjte
          exact hi_end.2.2 m hlt_m hnm ⟨hj_end.1, hj_end.2.1⟩
  · right
    obtain ⟨te', hts_te', hte'_i, hte'Q, hte'nP⟩ := hi_prev j.ts hgt hj_ts
    cases hjte : j.te with
    | top =>
      rw [hjte] at hj_end
      exact absurd ⟨hte'Q, hte'nP⟩ (hj_end te' hts_te')
    | coe m =>
      rw [hjte] at hj_end
      have hle : m ≤ te' := by
        by_contra hgt_m
        exact hj_end.2.2 te' hts_te' (by omega) ⟨hte'Q, hte'nP⟩
      exact ENat.natCast_lt_natCast.mpr (lt_of_le_of_lt hle hte'_i)

/-- Temporal union `φ ⊔ ψ` always produces pairwise strictly separated maximal intervals. -/
theorem isDisjointMaximal_tUnionSet (A B : Set TimeInterval) :
    IsDisjointMaximal (tUnionSet A B) := by
  rw [isDisjointMaximal_iff]
  intro i j hi hj hne
  rw [mem_tUnionSet_iff] at hi hj
  exact (isDisjointMaximal_iff _).mp
    (isDisjointMaximal_isMaximalInterval (pointsOf A ∪ pointsOf B)) hi hj hne

/-- Temporal intersection `φ ⊓ ψ` always produces pairwise strictly separated maximal intervals. -/
theorem isDisjointMaximal_tInterSet (A B : Set TimeInterval) :
    IsDisjointMaximal (tInterSet A B) := by
  rw [isDisjointMaximal_iff]
  intro i j hi hj hne
  rw [mem_tInterSet_iff] at hi hj
  exact (isDisjointMaximal_iff _).mp
    (isDisjointMaximal_isMaximalInterval (pointsOf A ∩ pointsOf B)) hi hj hne

/-- Temporal complement `φ \ ψ` always produces pairwise strictly separated maximal intervals. -/
theorem isDisjointMaximal_tDiffSet (A B : Set TimeInterval) :
    IsDisjointMaximal (tDiffSet A B) := by
  rw [isDisjointMaximal_iff]
  intro i j hi hj hne
  rw [mem_tDiffSet_iff] at hi hj
  exact (isDisjointMaximal_iff _).mp
    (isDisjointMaximal_isMaximalInterval (pointsOf A \ pointsOf B)) hi hj hne

/-- **Fundamental State Invariant** (lines 191, 695): in every well-formed model, every state
formula `φ ∈ Φ⁻` holds on a family of pairwise strictly separated (disjoint maximal) intervals. -/
theorem evalState_isDisjointMaximal {E : Type u} {S : Type v} {D : Type w}
    (M : Model E S D) (hM : M.IsWellFormed) (φ : StateFormula E S) :
    IsDisjointMaximal (evalState M φ) := by
  cases φ with
  | atom p =>
    rw [evalState_atom]
    exact (Model.isWellFormed_iff M).mp hM p
  | maxRange φ ψ =>
    rw [evalState_maxRange]
    exact isDisjointMaximal_maxRangeSet (evalInstant M φ) (evalInstant M ψ)
  | tUnion φ ψ =>
    rw [evalState_tUnion]
    exact isDisjointMaximal_tUnionSet (evalState M φ) (evalState M ψ)
  | tInter φ ψ =>
    rw [evalState_tInter]
    exact isDisjointMaximal_tInterSet (evalState M φ) (evalState M ψ)
  | tDiff φ ψ =>
    rw [evalState_tDiff]
    exact isDisjointMaximal_tDiffSet (evalState M φ) (evalState M ψ)

/-- **Commonsense Law of Inertia Dichotomy** (line 305): whenever `ts ∈ P` is an active initiation
instant (every earlier `ts' ∈ P` is terminated before `ts`), `φ ↣ ψ` holds either on `[ts, ∞)`
(if no later `te > ts` satisfies `ψ ∧ ¬φ`) or on `[ts, te]` for a unique least terminating
instant `te > ts`. -/
theorem maxRangeSet_inertia_dichotomy (P Q : Set ℕ) (ts : ℕ)
    (hts : ts ∈ P)
    (hprev : ∀ ts' : ℕ, ts' < ts → ts' ∈ P →
      ∃ te' : ℕ, ts' < te' ∧ te' < ts ∧ te' ∈ Q ∧ te' ∉ P) :
    (TimeInterval.infinite ts ∈ maxRangeSet P Q ∧
      ∀ (te : ℕ) (h : ts < te), TimeInterval.finite ts te h ∉ maxRangeSet P Q) ∨
    (∃ (te : ℕ) (h : ts < te),
      TimeInterval.finite ts te h ∈ maxRangeSet P Q ∧
      TimeInterval.infinite ts ∉ maxRangeSet P Q ∧
      ∀ (te' : ℕ) (h' : ts < te'),
        TimeInterval.finite ts te' h' ∈ maxRangeSet P Q → te' = te) := by
  classical
  by_cases hex : ∃ te : ℕ, ts < te ∧ te ∈ Q ∧ te ∉ P
  · right
    let te0 := Nat.find hex
    have hspec := Nat.find_spec hex
    have hlt : ts < te0 := hspec.1
    refine ⟨te0, hlt, ?_, ?_, ?_⟩
    · rw [mem_maxRangeSet_iff]
      refine ⟨hts, hprev, hspec.2.1, hspec.2.2, fun te'' h1 h2 hqnp => ?_⟩
      exact Nat.find_min hex h2 ⟨h1, hqnp.1, hqnp.2⟩
    · intro hinf
      rw [mem_maxRangeSet_iff] at hinf
      exact hinf.2.2 te0 hlt ⟨hspec.2.1, hspec.2.2⟩
    · intro te' h' hmem
      rw [mem_maxRangeSet_iff] at hmem
      have hge : te0 ≤ te' := Nat.find_min' hex ⟨h', hmem.2.2.1, hmem.2.2.2.1⟩
      by_contra hne
      have hgt : te0 < te' := lt_of_le_of_ne hge (Ne.symm hne)
      exact hmem.2.2.2.2 te0 hlt hgt ⟨hspec.2.1, hspec.2.2⟩
  · left
    push Not at hex
    refine ⟨?_, ?_⟩
    · rw [mem_maxRangeSet_iff]
      exact ⟨hts, hprev, fun te hlt ⟨hQ, hnP⟩ => hnP (hex te hlt hQ)⟩
    · intro te hlt hmem
      rw [mem_maxRangeSet_iff] at hmem
      exact hmem.2.2.2.1 (hex te hlt hmem.2.2.1)

/-! ### Equivalence with Coalescing-Chain and Subinterval Formulations (lines 306–318) -/

/-- Helper: if a family `A` is `IsDisjointMaximal`, any time interval whose half-open points lie
inside `pointsOf A` is contained in a single member of `A`. -/
theorem exists_mem_of_subset_pointsOf {A : Set TimeInterval} (hA : IsDisjointMaximal A)
    {i : TimeInterval} (hsub : i.toHalfOpenSet ⊆ pointsOf A) :
    ∃ a ∈ A, i.toHalfOpenSet ⊆ a.toHalfOpenSet := by
  obtain ⟨a, haA, hts_a⟩ := mem_pointsOf_iff.mp (hsub i.ts_mem_toHalfOpenSet)
  refine ⟨a, haA, fun t ht => ?_⟩
  rw [TimeInterval.mem_toHalfOpenSet_iff] at ht hts_a ⊢
  refine ⟨le_trans hts_a.1 ht.1, ?_⟩
  by_contra hge
  have hle : a.te ≤ (t : ℕ∞) := not_lt.mp hge
  cases hate : a.te with
  | top =>
    rw [hate] at hle
    exact absurd (lt_of_lt_of_le (WithTop.coe_lt_top t) hle) (lt_irrefl _)
  | coe n =>
    rw [hate] at hle
    have hn_le_t : n ≤ t := ENat.natCast_le_natCast.mp hle
    have hts_lt_n : i.ts < n := ENat.natCast_lt_natCast.mp (hate ▸ hts_a.2)
    have hn_in_i : n ∈ i.toHalfOpenSet :=
      (TimeInterval.mem_toHalfOpenSet_iff i n).mpr
        ⟨le_of_lt hts_lt_n, lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hn_le_t) ht.2⟩
    obtain ⟨b, hbA, hn_b⟩ := mem_pointsOf_iff.mp (hsub hn_in_i)
    rw [TimeInterval.mem_toHalfOpenSet_iff] at hn_b
    have hne : a ≠ b := by
      rintro rfl
      exact lt_irrefl (n : ℕ∞) (hate ▸ hn_b.2)
    have hsep := (strictlySeparated_iff a b).mp ((isDisjointMaximal_iff A).mp hA haA hbA hne)
    rcases hsep with hsep | hsep
    · rw [hate] at hsep
      exact absurd (ENat.natCast_lt_natCast.mp hsep) (not_lt_of_ge hn_b.1)
    · have hts_a_lt_n : a.ts < n := TimeInterval.ts_lt_of_te_eq hate
      have hb_lt_n : b.te < (n : ℕ∞) := lt_trans hsep (ENat.natCast_lt_natCast.mpr hts_a_lt_n)
      exact absurd (lt_trans hb_lt_n hn_b.2) (lt_irrefl _)

/-- **Subinterval Equivalence for Temporal Intersection** (line 318): when `A` and `B` are
`IsDisjointMaximal`, `i ∈ tInterSet A B` holds iff `i` is a maximal subinterval contained in some
`iA ∈ A` and some `iB ∈ B`. -/
theorem mem_tInterSet_iff_subinterval {A B : Set TimeInterval}
    (hA : IsDisjointMaximal A) (hB : IsDisjointMaximal B) (i : TimeInterval) :
    i ∈ tInterSet A B ↔
      (∃ iA ∈ A, ∃ iB ∈ B,
        i.toHalfOpenSet ⊆ iA.toHalfOpenSet ∧ i.toHalfOpenSet ⊆ iB.toHalfOpenSet) ∧
      ∀ k : TimeInterval,
        (∃ iA ∈ A, ∃ iB ∈ B,
          k.toHalfOpenSet ⊆ iA.toHalfOpenSet ∧ k.toHalfOpenSet ⊆ iB.toHalfOpenSet) →
        i.toHalfOpenSet ⊆ k.toHalfOpenSet → k = i := by
  rw [mem_tInterSet_iff, isMaximalInterval_iff_maximal]
  have hiff : ∀ j : TimeInterval,
      j.toHalfOpenSet ⊆ pointsOf A ∩ pointsOf B ↔
        ∃ iA ∈ A, ∃ iB ∈ B,
          j.toHalfOpenSet ⊆ iA.toHalfOpenSet ∧ j.toHalfOpenSet ⊆ iB.toHalfOpenSet := by
    intro j
    constructor
    · intro hsub
      obtain ⟨iA, hiA, hjA⟩ :=
        exists_mem_of_subset_pointsOf hA (hsub.trans Set.inter_subset_left)
      obtain ⟨iB, hiB, hjB⟩ :=
        exists_mem_of_subset_pointsOf hB (hsub.trans Set.inter_subset_right)
      exact ⟨iA, hiA, iB, hiB, hjA, hjB⟩
    · rintro ⟨iA, hiA, iB, hiB, hjA, hjB⟩ t ht
      exact ⟨mem_pointsOf_iff.mpr ⟨iA, hiA, hjA ht⟩, mem_pointsOf_iff.mpr ⟨iB, hiB, hjB ht⟩⟩
  simp only [hiff]

/-- **Subinterval Equivalence for Temporal Complement** (line 317): when `A` is
`IsDisjointMaximal`, `i ∈ tDiffSet A B` holds iff `i` is a maximal half-open subinterval of some
`iA ∈ A` that is half-open disjoint from every `j ∈ B`. -/
theorem mem_tDiffSet_iff_subinterval {A B : Set TimeInterval}
    (hA : IsDisjointMaximal A) (i : TimeInterval) :
    i ∈ tDiffSet A B ↔
      (∃ iA ∈ A, i.toHalfOpenSet ⊆ iA.toHalfOpenSet) ∧
      (∀ j ∈ B, Disjoint i.toHalfOpenSet j.toHalfOpenSet) ∧
      ∀ k : TimeInterval,
        (∃ iA ∈ A, k.toHalfOpenSet ⊆ iA.toHalfOpenSet) →
        (∀ j ∈ B, Disjoint k.toHalfOpenSet j.toHalfOpenSet) →
        i.toHalfOpenSet ⊆ k.toHalfOpenSet → k = i := by
  rw [mem_tDiffSet_iff, isMaximalInterval_iff_maximal]
  have hiff : ∀ j : TimeInterval,
      j.toHalfOpenSet ⊆ pointsOf A \ pointsOf B ↔
        (∃ iA ∈ A, j.toHalfOpenSet ⊆ iA.toHalfOpenSet) ∧
        (∀ b ∈ B, Disjoint j.toHalfOpenSet b.toHalfOpenSet) := by
    intro j
    constructor
    · intro hsub
      obtain ⟨iA, hiA, hjA⟩ := exists_mem_of_subset_pointsOf hA (hsub.trans Set.sdiff_subset)
      refine ⟨⟨iA, hiA, hjA⟩, fun b hb => Set.disjoint_left.mpr fun t htj htb => ?_⟩
      exact (hsub htj).2 (mem_pointsOf_iff.mpr ⟨b, hb, htb⟩)
    · rintro ⟨⟨iA, hiA, hjA⟩, hdisj⟩ t ht
      refine ⟨mem_pointsOf_iff.mpr ⟨iA, hiA, hjA ht⟩, ?_⟩
      rw [mem_pointsOf_iff]
      rintro ⟨b, hb, htb⟩
      exact Set.disjoint_left.mp (hdisj b hb) ht htb
  simp only [hiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun k hk1 hk2 hsub => h3 k ⟨hk1, hk2⟩ hsub⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun k ⟨hk1, hk2⟩ hsub => h3 k hk1 hk2 hsub⟩

/-- Repaired coalescing-chain characterization of temporal union `φ ⊔ ψ` for finite intervals
(lines 306–316): a non-empty strictly increasing touching/overlapping sequence `i₁, ..., iₖ` in
`A ∪ B` spanning `[i.ts, i.te]` such that no interval in `A ∪ B` extends left past `i.ts` or right
past `i.te`. -/
def IsRepairedCoalescingChain (A B : Set TimeInterval) (i : TimeInterval) : Prop :=
  ∃ (k : ℕ) (hk : 0 < k) (seq : Fin k → TimeInterval),
    (seq ⟨0, hk⟩).ts = i.ts ∧
    (seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).te = i.te ∧
    (∀ α : ℕ, (hα : α + 1 < k) →
      ∃ teα : ℕ, (seq ⟨α, by omega⟩).te = teα ∧
        (seq ⟨α + 1, hα⟩).ts ≤ teα ∧
        (seq ⟨α, by omega⟩).ts < (seq ⟨α + 1, hα⟩).ts ∧
        (seq ⟨α, by omega⟩).te < (seq ⟨α + 1, hα⟩).te) ∧
    (∀ β : Fin k, seq β ∈ A ∨ seq β ∈ B) ∧
    (¬ ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ j.ts < i.ts ∧ (i.ts : ℕ∞) ≤ j.te) ∧
    (¬ ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ (j.ts : ℕ∞) ≤ i.te ∧ i.te < j.te)

private lemma exists_best_cover {A B : Set TimeInterval} {te t : ℕ}
    (hcover : ∀ j : TimeInterval, (j ∈ A ∨ j ∈ B) → t ∈ j.toHalfOpenSet → j.te ≤ te)
    (ht : t ∈ pointsOf A ∪ pointsOf B) :
    ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧
      ∀ j' : TimeInterval, (j' ∈ A ∨ j' ∈ B) → t ∈ j'.toHalfOpenSet → j'.te ≤ j.te := by
  classical
  have hne : ∃ n : ℕ, n ≤ te ∧
      ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧ j.te = (n : ℕ∞) := by
    rcases ht with hA | hB
    · obtain ⟨j, hjA, htj⟩ := mem_pointsOf_iff.mp hA
      have hle := hcover j (Or.inl hjA) htj
      cases hjte : j.te with
      | top => rw [hjte] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top te))
      | coe n =>
        rw [hjte] at hle
        exact ⟨n, ENat.natCast_le_natCast.mp hle, j, Or.inl hjA, htj, hjte⟩
    · obtain ⟨j, hjB, htj⟩ := mem_pointsOf_iff.mp hB
      have hle := hcover j (Or.inr hjB) htj
      cases hjte : j.te with
      | top => rw [hjte] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top te))
      | coe n =>
        rw [hjte] at hle
        exact ⟨n, ENat.natCast_le_natCast.mp hle, j, Or.inr hjB, htj, hjte⟩
  have hmax : ∀ m : ℕ, (∃ n ≤ m,
      ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧ j.te = (n : ℕ∞)) →
      ∃ n ≤ m, (∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧ j.te = (n : ℕ∞)) ∧
        ∀ n' ≤ m, (∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧ j.te = (n' : ℕ∞)) →
          n' ≤ n := by
    intro m
    induction m with
    | zero =>
      rintro ⟨n, hn, hj⟩
      exact ⟨0, le_rfl, (Nat.eq_zero_of_le_zero hn) ▸ hj, fun n' hn' _ => hn'⟩
    | succ m ih =>
      intro hex
      by_cases htop : ∃ j : TimeInterval,
          (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧ j.te = ((m + 1 : ℕ) : ℕ∞)
      · exact ⟨m + 1, le_rfl, htop, fun n' hn' _ => hn'⟩
      · have hex' : ∃ n ≤ m,
            ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ t ∈ j.toHalfOpenSet ∧ j.te = (n : ℕ∞) := by
          rcases hex with ⟨n, hn, hj⟩
          by_cases hne' : n = m + 1
          · exact absurd (hne' ▸ hj) htop
          · exact ⟨n, by omega, hj⟩
        obtain ⟨n, hnm, hj, hbest⟩ := ih hex'
        refine ⟨n, Nat.le_succ_of_le hnm, hj, fun n' hn' hj' => ?_⟩
        by_cases hne' : n' = m + 1
        · exact absurd (hne' ▸ hj') htop
        · exact hbest n' (by omega) hj'
  obtain ⟨n, _, ⟨j, hjAB, htj, hjte⟩, hbest⟩ := hmax te hne
  refine ⟨j, hjAB, htj, fun j' hj'AB htj' => ?_⟩
  have hle := hcover j' hj'AB htj'
  cases hj'te : j'.te with
  | top => rw [hj'te] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top te))
  | coe n' =>
    rw [hj'te] at hle
    rw [hjte]
    exact ENat.natCast_le_natCast.mpr
      (hbest n' (ENat.natCast_le_natCast.mp hle) ⟨j', hj'AB, htj', hj'te⟩)

/-- **Coalescing-Chain Equivalence for Temporal Union** (lines 306–316): for every finite interval
`i`, `i ∈ tUnionSet A B` holds if and only if `i` is witnessed by a repaired coalescing chain in
`A ∪ B`. -/
theorem mem_tUnionSet_finite_iff_coalescingChain (A B : Set TimeInterval)
    {i : TimeInterval} (hfin : i.IsFinite) :
    i ∈ tUnionSet A B ↔ IsRepairedCoalescingChain A B i := by
  obtain ⟨te, hite⟩ := (TimeInterval.isFinite_iff i).mp hfin
  have hts_lt_te : i.ts < te := TimeInterval.ts_lt_of_te_eq hite
  constructor
  · intro hmem
    rw [mem_tUnionSet_iff, isMaximalInterval_iff] at hmem
    rcases hmem with ⟨hsub, hleft, hright⟩
    have hno_left : ¬ ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ j.ts < i.ts ∧ (i.ts : ℕ∞) ≤ j.te := by
      rintro ⟨j, hjAB, hlt, hle⟩
      have hpred : i.ts - 1 ∈ j.toHalfOpenSet := by
        rw [TimeInterval.mem_toHalfOpenSet_iff]
        exact ⟨by omega, lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hle⟩
      apply hleft (by omega)
      rcases hjAB with hjA | hjB
      · exact Or.inl (mem_pointsOf_iff.mpr ⟨j, hjA, hpred⟩)
      · exact Or.inr (mem_pointsOf_iff.mpr ⟨j, hjB, hpred⟩)
    have hno_right : ¬ ∃ j : TimeInterval, (j ∈ A ∨ j ∈ B) ∧ (j.ts : ℕ∞) ≤ i.te ∧ i.te < j.te := by
      rintro ⟨j, hjAB, hle, hlt⟩
      rw [hite] at hle hlt
      have hte_mem : te ∈ j.toHalfOpenSet :=
        (TimeInterval.mem_toHalfOpenSet_iff j te).mpr ⟨ENat.natCast_le_natCast.mp hle, hlt⟩
      apply hright te hite
      rcases hjAB with hjA | hjB
      · exact Or.inl (mem_pointsOf_iff.mpr ⟨j, hjA, hte_mem⟩)
      · exact Or.inr (mem_pointsOf_iff.mpr ⟨j, hjB, hte_mem⟩)
    have hcover : ∀ t : ℕ, t ∈ i.toHalfOpenSet →
        ∀ j : TimeInterval, (j ∈ A ∨ j ∈ B) → t ∈ j.toHalfOpenSet → j.te ≤ te := by
      intro t ht j hjAB htj
      rw [TimeInterval.mem_toHalfOpenSet_iff] at ht htj
      by_contra hgt
      have hlt : (te : ℕ∞) < j.te := not_le.mp hgt
      have hjts_le : j.ts ≤ te :=
        le_trans htj.1 (le_of_lt (ENat.natCast_lt_natCast.mp (hite ▸ ht.2)))
      exact hno_right ⟨j, hjAB, hite ▸ ENat.natCast_le_natCast.mpr hjts_le, hite ▸ hlt⟩
    have hbuild : ∀ d : ℕ, ∀ (k : ℕ) (hk : 0 < k) (seq : Fin k → TimeInterval) (curTe : ℕ),
        (seq ⟨0, hk⟩).ts = i.ts →
        (seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).te = curTe →
        curTe ≤ te →
        te - curTe = d →
        (∀ α : ℕ, (hα : α + 1 < k) →
          ∃ teα : ℕ, (seq ⟨α, by omega⟩).te = teα ∧
            (seq ⟨α + 1, hα⟩).ts ≤ teα ∧
            (seq ⟨α, by omega⟩).ts < (seq ⟨α + 1, hα⟩).ts ∧
            (seq ⟨α, by omega⟩).te < (seq ⟨α + 1, hα⟩).te) →
        (∀ β : Fin k, seq β ∈ A ∨ seq β ∈ B) →
        (∀ j' : TimeInterval, (j' ∈ A ∨ j' ∈ B) →
          j'.ts ≤ (seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).ts →
          ((seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).ts : ℕ∞) < j'.te → j'.te ≤ curTe) →
        IsRepairedCoalescingChain A B i := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro k hk seq curTe hstart hend hle hd hstep hmemS hmaxLast
        by_cases hdone : curTe = te
        · exact ⟨k, hk, seq, hstart, by rw [hend, hdone, hite], hstep, hmemS, hno_left, hno_right⟩
        · have hcur_lt : curTe < te := lt_of_le_of_ne hle hdone
          have hcur_ge : i.ts ≤ curTe := by
            have hmono : ∀ a b : ℕ, (ha : a < k) → (hb : b < k) → a ≤ b →
                (seq ⟨a, ha⟩).ts ≤ (seq ⟨b, hb⟩).ts := by
              intro a b ha hb hab
              induction b with
              | zero =>
                have : a = 0 := by omega
                subst this; exact le_rfl
              | succ b ihb =>
                by_cases heq : a = b + 1
                · subst heq; exact le_rfl
                · have hab' : a ≤ b := by omega
                  obtain ⟨_, _, _, hts_lt, _⟩ := hstep b hb
                  exact le_trans (ihb (by omega) hab') (le_of_lt hts_lt)
            have h0le := hmono 0 (k - 1) hk (Nat.sub_lt hk Nat.one_pos) (by omega)
            rw [hstart] at h0le
            have hlast_lt := TimeInterval.ts_lt_of_te_eq hend
            omega
          have hcur_in : curTe ∈ i.toHalfOpenSet :=
            (TimeInterval.mem_toHalfOpenSet_iff i curTe).mpr
              ⟨hcur_ge, hite ▸ ENat.natCast_lt_natCast.mpr hcur_lt⟩
          obtain ⟨jNext, hjNextAB, hcur_jNext, hbest⟩ :=
            exists_best_cover (hcover curTe hcur_in) (hsub hcur_in)
          have hcur_jNext' := (TimeInterval.mem_toHalfOpenSet_iff jNext curTe).mp hcur_jNext
          have hjNext_le_te : jNext.te ≤ te := hcover curTe hcur_in jNext hjNextAB hcur_jNext
          cases hjNext_te : jNext.te with
          | top =>
            rw [hjNext_te] at hjNext_le_te
            exact absurd hjNext_le_te (not_le_of_gt (WithTop.coe_lt_top te))
          | coe nextTe =>
            have hcur_lt_next : curTe < nextTe :=
              ENat.natCast_lt_natCast.mp (hjNext_te ▸ hcur_jNext'.2)
            have hnext_le_te : nextTe ≤ te :=
              ENat.natCast_le_natCast.mp (hjNext_te ▸ hjNext_le_te)
            have hlast_ts_lt : (seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).ts < jNext.ts := by
              by_contra hnot
              have hle_ts : jNext.ts ≤ (seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).ts :=
                not_lt.mp hnot
              have hlast_lt_cur : (seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).ts < curTe :=
                TimeInterval.ts_lt_of_te_eq hend
              have hlt_jte :
                  ((seq ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).ts : ℕ∞) < jNext.te :=
                lt_trans (ENat.natCast_lt_natCast.mpr hlast_lt_cur) hcur_jNext'.2
              have hle_cur := hmaxLast jNext hjNextAB hle_ts hlt_jte
              exact absurd (lt_of_lt_of_le hcur_jNext'.2 hle_cur) (lt_irrefl _)
            let seq' : Fin (k + 1) → TimeInterval := fun idx =>
              if h : idx.val < k then seq ⟨idx.val, h⟩ else jNext
            have hstart' : (seq' ⟨0, Nat.succ_pos k⟩).ts = i.ts := by
              simp only [seq', hk, dite_true, hstart]
            have hend' : (seq' ⟨k, Nat.lt_succ_self k⟩).te = nextTe := by
              simp only [seq', lt_irrefl, dite_false, hjNext_te]
            have hstep' : ∀ α : ℕ, (hα : α + 1 < k + 1) →
                ∃ teα : ℕ, (seq' ⟨α, by omega⟩).te = teα ∧
                  (seq' ⟨α + 1, hα⟩).ts ≤ teα ∧
                  (seq' ⟨α, by omega⟩).ts < (seq' ⟨α + 1, hα⟩).ts ∧
                  (seq' ⟨α, by omega⟩).te < (seq' ⟨α + 1, hα⟩).te := by
              intro α hα
              by_cases hαk : α + 1 < k
              · have hαlt : α < k := by omega
                simp only [seq', hαlt, hαk, dite_true]
                exact hstep α hαk
              · have hαeq : α = k - 1 := by omega
                have hαlt : α < k := by omega
                have hnotlt : ¬ α + 1 < k := hαk
                simp only [seq', hαlt, hnotlt, dite_true, dite_false]
                have hidx : (⟨α, hαlt⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
                  Fin.ext hαeq
                rw [hidx]
                refine ⟨curTe, hend, hcur_jNext'.1, hlast_ts_lt, ?_⟩
                rw [hend, hjNext_te]
                exact ENat.natCast_lt_natCast.mpr hcur_lt_next
            have hmemS' : ∀ β : Fin (k + 1), seq' β ∈ A ∨ seq' β ∈ B := by
              intro β
              by_cases hβ : β.val < k
              · simp only [seq', hβ, dite_true]; exact hmemS ⟨β.val, hβ⟩
              · simp only [seq', hβ, dite_false]; exact hjNextAB
            have hmaxNext : ∀ j' : TimeInterval, (j' ∈ A ∨ j' ∈ B) →
                j'.ts ≤ (seq' ⟨k, Nat.lt_succ_self k⟩).ts →
                ((seq' ⟨k, Nat.lt_succ_self k⟩).ts : ℕ∞) < j'.te → j'.te ≤ nextTe := by
              intro j' hj'AB hts' hte'
              simp only [seq', lt_irrefl, dite_false] at hts' hte'
              by_cases hcur_lt' : (curTe : ℕ∞) < j'.te
              · have hmem_cur' : curTe ∈ j'.toHalfOpenSet :=
                  (TimeInterval.mem_toHalfOpenSet_iff j' curTe).mpr
                    ⟨le_trans hts' hcur_jNext'.1, hcur_lt'⟩
                exact hjNext_te ▸ hbest j' hj'AB hmem_cur'
              · exact le_trans (not_lt.mp hcur_lt')
                  (ENat.natCast_le_natCast.mpr (le_of_lt hcur_lt_next))
            exact ih (te - nextTe) (by omega) (k + 1) (Nat.succ_pos k) seq' nextTe
              hstart' hend' hnext_le_te rfl hstep' hmemS' hmaxNext
    obtain ⟨j0, hj0AB, hts_j0, hbest0⟩ :=
      exists_best_cover (hcover i.ts i.ts_mem_toHalfOpenSet) (hsub i.ts_mem_toHalfOpenSet)
    have hts_j0' := (TimeInterval.mem_toHalfOpenSet_iff j0 i.ts).mp hts_j0
    have hj0_ts : j0.ts = i.ts := by
      by_contra hne
      have hlt : j0.ts < i.ts := lt_of_le_of_ne hts_j0'.1 hne
      exact hno_left ⟨j0, hj0AB, hlt, le_of_lt hts_j0'.2⟩
    have hj0_le_te : j0.te ≤ te := hcover i.ts i.ts_mem_toHalfOpenSet j0 hj0AB hts_j0
    cases hj0_te : j0.te with
    | top =>
      rw [hj0_te] at hj0_le_te
      exact absurd hj0_le_te (not_le_of_gt (WithTop.coe_lt_top te))
    | coe te0 =>
      have hte0_le : te0 ≤ te := ENat.natCast_le_natCast.mp (hj0_te ▸ hj0_le_te)
      refine hbuild (te - te0) 1 Nat.one_pos (fun _ => j0) te0 hj0_ts hj0_te hte0_le rfl
        (fun α hα => by omega) (fun _ => hj0AB) ?_
      intro j' hj'AB hts' hte'
      rw [hj0_ts] at hts' hte'
      exact hj0_te ▸ hbest0 j' hj'AB
        ((TimeInterval.mem_toHalfOpenSet_iff j' i.ts).mpr ⟨hts', hte'⟩)
  · rintro ⟨k, hk, seq, hstart, hend, hstep, hmemS, hno_left, hno_right⟩
    rw [mem_tUnionSet_iff, isMaximalInterval_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [TimeInterval.mem_toHalfOpenSet_iff] at ht
      rcases ht with ⟨ht1, ht2⟩
      have hreach : ∀ m : ℕ, (hm : m < k) →
          ∀ x : ℕ, i.ts ≤ x → (x : ℕ∞) < (seq ⟨m, hm⟩).te → x ∈ pointsOf A ∪ pointsOf B := by
        intro m
        induction m with
        | zero =>
          intro hm x hx1 hx2
          have hx_in : x ∈ (seq ⟨0, hm⟩).toHalfOpenSet :=
            (TimeInterval.mem_toHalfOpenSet_iff _ x).mpr ⟨hstart.symm ▸ hx1, hx2⟩
          rcases hmemS ⟨0, hm⟩ with hA | hB
          · exact Or.inl (mem_pointsOf_iff.mpr ⟨seq ⟨0, hm⟩, hA, hx_in⟩)
          · exact Or.inr (mem_pointsOf_iff.mpr ⟨seq ⟨0, hm⟩, hB, hx_in⟩)
        | succ m ihm =>
          intro hm x hx1 hx2
          obtain ⟨teM, hteM, hleM, _, _⟩ := hstep m hm
          by_cases hxM : x < teM
          · exact ihm (by omega) x hx1 (hteM ▸ ENat.natCast_lt_natCast.mpr hxM)
          · have hx_in : x ∈ (seq ⟨m + 1, hm⟩).toHalfOpenSet :=
              (TimeInterval.mem_toHalfOpenSet_iff _ x).mpr ⟨by omega, hx2⟩
            rcases hmemS ⟨m + 1, hm⟩ with hA | hB
            · exact Or.inl (mem_pointsOf_iff.mpr ⟨seq ⟨m + 1, hm⟩, hA, hx_in⟩)
            · exact Or.inr (mem_pointsOf_iff.mpr ⟨seq ⟨m + 1, hm⟩, hB, hx_in⟩)
      exact hreach (k - 1) (Nat.sub_lt hk Nat.one_pos) t ht1 (by rw [hend]; exact ht2)
    · intro hpos hpred
      rcases hpred with hA | hB
      · obtain ⟨j, hjA, hmemj⟩ := mem_pointsOf_iff.mp hA
        rw [TimeInterval.mem_toHalfOpenSet_iff] at hmemj
        have hlt_j : j.ts < i.ts := by omega
        have hle_j : (i.ts : ℕ∞) ≤ j.te := by
          cases hjte : j.te with
          | top => exact le_top
          | coe n =>
            rw [hjte] at hmemj
            have : i.ts - 1 < n := ENat.natCast_lt_natCast.mp hmemj.2
            exact ENat.natCast_le_natCast.mpr (by omega)
        exact hno_left ⟨j, Or.inl hjA, hlt_j, hle_j⟩
      · obtain ⟨j, hjB, hmemj⟩ := mem_pointsOf_iff.mp hB
        rw [TimeInterval.mem_toHalfOpenSet_iff] at hmemj
        have hlt_j : j.ts < i.ts := by omega
        have hle_j : (i.ts : ℕ∞) ≤ j.te := by
          cases hjte : j.te with
          | top => exact le_top
          | coe n =>
            rw [hjte] at hmemj
            have : i.ts - 1 < n := ENat.natCast_lt_natCast.mp hmemj.2
            exact ENat.natCast_le_natCast.mpr (by omega)
        exact hno_left ⟨j, Or.inr hjB, hlt_j, hle_j⟩
    · intro te' hite' hmem_te'
      have hte_eq : te' = te := ENat.natCast_inj.mp (hite'.symm.trans hite)
      subst hte_eq
      rcases hmem_te' with hA | hB
      · obtain ⟨j, hjA, hmemj⟩ := mem_pointsOf_iff.mp hA
        rw [TimeInterval.mem_toHalfOpenSet_iff] at hmemj
        exact hno_right
          ⟨j, Or.inl hjA, hite ▸ ENat.natCast_le_natCast.mpr hmemj.1, hite ▸ hmemj.2⟩
      · obtain ⟨j, hjB, hmemj⟩ := mem_pointsOf_iff.mp hB
        rw [TimeInterval.mem_toHalfOpenSet_iff] at hmemj
        exact hno_right
          ⟨j, Or.inr hjB, hite ▸ ENat.natCast_le_natCast.mpr hmemj.1, hite ▸ hmemj.2⟩

/-! ### Expressiveness Separation: `Φ^=` May Hold on Overlapping Intervals (line 191) -/

/-- **Separation of `Φ^=` from `Φ⁻`** (line 191): even in a well-formed model whose atomic states
are pairwise strictly separated, a dynamic formula in `Φ^=` built solely from atomic states can
hold on two strictly overlapping (non-disjoint) intervals `[0, 5]` and `[4, 9]`. -/
theorem exists_evalDynamic_not_isDisjointMaximal :
    ∃ (M : Model Unit Bool Unit) (φ : DynamicFormula Unit Bool Unit),
      M.IsWellFormed ∧ ¬ IsDisjointMaximal (evalDynamic M φ) := by
  let a1 := TimeInterval.finite 0 3 (by decide)
  let a2 := TimeInterval.finite 4 7 (by decide)
  let b1 := TimeInterval.finite 1 5 (by decide)
  let b2 := TimeInterval.finite 6 9 (by decide)
  let M : Model Unit Bool Unit := {
    vInstant := fun _ => ∅
    vState := fun s => if s then {a1, a2} else {b1, b2}
    vDynamic := fun _ => ∅
  }
  let φ : DynamicFormula Unit Bool Unit :=
    .overlaps (.state (.atom true)) (.state (.atom false))
  refine ⟨M, φ, ?_, ?_⟩
  · rw [Model.isWellFormed_iff]
    intro s
    rw [isDisjointMaximal_iff]
    intro i j hi hj hne
    rw [strictlySeparated_iff]
    cases s
    · simp only [M, Bool.false_eq_true, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hne
      · left; exact ENat.natCast_lt_natCast.mpr (by decide)
      · right; exact ENat.natCast_lt_natCast.mpr (by decide)
      · exact absurd rfl hne
    · simp only [M, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hne
      · left; exact ENat.natCast_lt_natCast.mpr (by decide)
      · right; exact ENat.natCast_lt_natCast.mpr (by decide)
      · exact absurd rfl hne
  · intro hdm
    let i1 := TimeInterval.finite 0 5 (by decide)
    let i2 := TimeInterval.finite 4 9 (by decide)
    have hi1 : i1 ∈ evalDynamic M φ := by
      rw [evalDynamic_overlaps, evalInterval_state, evalInterval_state, evalState_atom,
        evalState_atom, mem_overlapsII_iff]
      refine ⟨5, rfl, 3, 1, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
      · left; rfl
      · left; rfl
    have hi2 : i2 ∈ evalDynamic M φ := by
      rw [evalDynamic_overlaps, evalInterval_state, evalInterval_state, evalState_atom,
        evalState_atom, mem_overlapsII_iff]
      refine ⟨9, rfl, 7, 6, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
      · right; rfl
      · right; rfl
    have hne : i1 ≠ i2 := by
      intro h
      have hts := congrArg TimeInterval.ts h
      simp [i1, i2] at hts
    have hsep := (strictlySeparated_iff i1 i2).mp
      ((isDisjointMaximal_iff _).mp hdm hi1 hi2 hne)
    rcases hsep with hsep | hsep
    · exact absurd (ENat.natCast_lt_natCast.mp hsep) (by decide)
    · exact absurd (ENat.natCast_lt_natCast.mp hsep) (by decide)

/-! ### Allen's 13-Relation Partition & Dynamic Operator Laws (`Allen_1983`, lines 332–425) -/

/-- The 13 basic relations of Allen's interval algebra (`Allen_1983`): the 7 relations featured in
Section 2 together with the 6 converses of the asymmetric relations. -/
inductive AllenRel where
  /-- `b₁ < a₂` -/
  | before
  /-- `b₂ < a₁` -/
  | after
  /-- `b₁ = a₂` -/
  | meets
  /-- `b₂ = a₁` -/
  | metBy
  /-- `a₁ < a₂ < b₁ < b₂` -/
  | overlaps
  /-- `a₂ < a₁ < b₂ < b₁` -/
  | overlappedBy
  /-- `a₂ < a₁ ∧ b₁ = b₂` -/
  | finishes
  /-- `a₁ < a₂ ∧ b₁ = b₂` -/
  | finishedBy
  /-- `a₁ = a₂ ∧ b₁ < b₂` -/
  | starts
  /-- `a₁ = a₂ ∧ b₂ < b₁` -/
  | startedBy
  /-- `a₁ < a₂ ∧ b₂ < b₁` -/
  | contains
  /-- `a₂ < a₁ ∧ b₁ < b₂` -/
  | during
  /-- `a₁ = a₂ ∧ b₁ = b₂` -/
  | equals
  deriving DecidableEq

/-- Truth of an Allen interval relation on two finite intervals `[a₁, b₁]` (`a₁ < b₁`) and
`[a₂, b₂]` (`a₂ < b₂`). -/
def AllenRel.holds (r : AllenRel) (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  match r with
  | .before => b₁ < a₂
  | .after => b₂ < a₁
  | .meets => b₁ = a₂
  | .metBy => b₂ = a₁
  | .overlaps => a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂
  | .overlappedBy => a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁
  | .finishes => a₂ < a₁ ∧ b₁ = b₂
  | .finishedBy => a₁ < a₂ ∧ b₁ = b₂
  | .starts => a₁ = a₂ ∧ b₁ < b₂
  | .startedBy => a₁ = a₂ ∧ b₂ < b₁
  | .contains => a₁ < a₂ ∧ b₂ < b₁
  | .during => a₂ < a₁ ∧ b₁ < b₂
  | .equals => a₁ = a₂ ∧ b₁ = b₂

/-- **Allen's Interval Algebra Exhaustiveness** (`Allen_1983`): every pair of finite intervals
`[a₁, b₁]` and `[a₂, b₂]` stands in at least one of the 13 basic Allen relations. -/
theorem allenRel_exhaustive (a₁ b₁ a₂ b₂ : ℕ) :
    ∃ r : AllenRel, r.holds a₁ b₁ a₂ b₂ := by
  rcases lt_trichotomy b₁ a₂ with h | h | h
  · exact ⟨.before, h⟩
  · exact ⟨.meets, h⟩
  · rcases lt_trichotomy b₂ a₁ with h' | h' | h'
    · exact ⟨.after, h'⟩
    · exact ⟨.metBy, h'⟩
    · rcases lt_trichotomy a₁ a₂ with ha | ha | ha <;>
        rcases lt_trichotomy b₁ b₂ with hb | hb | hb
      · exact ⟨.overlaps, ha, h, hb⟩
      · exact ⟨.finishedBy, ha, hb⟩
      · exact ⟨.contains, ha, hb⟩
      · exact ⟨.starts, ha, hb⟩
      · exact ⟨.equals, ha, hb⟩
      · exact ⟨.startedBy, ha, hb⟩
      · exact ⟨.during, ha, hb⟩
      · exact ⟨.finishes, ha, hb⟩
      · exact ⟨.overlappedBy, ha, h', hb⟩

/-- **Allen's Interval Algebra Pairwise Disjointness** (`Allen_1983`): no pair of finite intervals
`[a₁, b₁]` (`a₁ < b₁`) and `[a₂, b₂]` (`a₂ < b₂`) can simultaneously satisfy two distinct basic
Allen relations. -/
theorem allenRel_unique {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {r₁ r₂ : AllenRel} (hr₁ : r₁.holds a₁ b₁ a₂ b₂) (hr₂ : r₂.holds a₁ b₁ a₂ b₂) :
    r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp only [AllenRel.holds] at hr₁ hr₂ <;> first | rfl | omega

/-- `equalsII` is commutative. -/
theorem equalsII_comm (A B : Set TimeInterval) : equalsII A B = equalsII B A := by
  ext i
  simp only [mem_equalsII_iff]
  tauto

/-- `equalsII` is associative. -/
theorem equalsII_assoc (A B C : Set TimeInterval) :
    equalsII (equalsII A B) C = equalsII A (equalsII B C) := by
  ext i
  simp only [mem_equalsII_iff]
  tauto

/-- `meetsII` is associative. -/
theorem meetsII_assoc (A B C : Set TimeInterval) :
    meetsII (meetsII A B) C = meetsII A (meetsII B C) := by
  ext i
  simp only [mem_meetsII_iff]
  constructor
  · rintro ⟨te, hte, b, hts_b, hb_te, ⟨b', hb', a, hts_a, ha_b', hA, hB⟩, hC⟩
    have hbb : b' = b := ENat.natCast_inj.mp (hb'.symm.trans (TimeInterval.finite_te hts_b))
    subst hbb
    exact ⟨te, hte, a, hts_a, lt_trans ha_b' hb_te, hA, te, rfl, b', ha_b', hb_te, hB, hC⟩
  · rintro ⟨te, hte, a, hts_a, ha_te, hA, te', hte', b, ha_b, hb_te', hB, hC⟩
    have htee : te' = te := ENat.natCast_inj.mp (hte'.symm.trans (TimeInterval.finite_te ha_te))
    subst htee
    exact ⟨te', hte, b, lt_trans hts_a ha_b, hb_te', ⟨b, rfl, a, hts_a, ha_b, hA, hB⟩, hC⟩

/-- Contiguity example from `main.tex:367`: for `A = {[1, 2], [1, 3]}` and `B = {[5, 6]}`,
`[1, 6] ∈ beforeII A B` (witnessed by `[1, 3]` before `[5, 6]`), and `[1, 2]` cannot serve as a
contiguous `before` witness against `[5, 6]`. -/
theorem beforeII_paper_example :
    let A : Set TimeInterval :=
      {TimeInterval.finite 1 2 (by decide), TimeInterval.finite 1 3 (by decide)}
    let B : Set TimeInterval := {TimeInterval.finite 5 6 (by decide)}
    beforeII A B = {TimeInterval.finite 1 6 (by decide)} ∧
    (∃ (ts' a' : ℕ) (h' : ts' < a'),
      TimeInterval.finite ts' a' h' ∈ A ∧ 2 < a' ∧ a' < 5) := by
  intro A B
  refine ⟨?_, ⟨1, 3, by decide, Or.inr rfl, by decide, by decide⟩⟩
  ext i
  rw [mem_beforeII_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨te, hte, a, b, ha, hb, hab, hA, hB, _, _⟩
    have hts1 : i.ts = 1 := by
      rcases hA with h1 | h2
      · exact congrArg TimeInterval.ts h1
      · exact congrArg TimeInterval.ts h2
    have hte6 : te = 6 := by
      have h := congrArg TimeInterval.te hB
      exact ENat.natCast_inj.mp h
    exact TimeInterval.ext hts1 (by rw [hte, hte6]; rfl)
  · rintro rfl
    refine ⟨6, rfl, 3, 5, by decide, by decide, by decide, Or.inr rfl, rfl, ?_, ?_⟩
    · rintro ⟨ts', a', h', hmem, h3, h5⟩
      rcases hmem with h1 | h2
      · have : a' = 2 := ENat.natCast_inj.mp (congrArg TimeInterval.te h1)
        omega
      · have : a' = 3 := ENat.natCast_inj.mp (congrArg TimeInterval.te h2)
        omega
    · rintro ⟨b', te', h', hmem, h3, h5⟩
      have : b' = 5 := congrArg TimeInterval.ts hmem
      omega

/-! ### Exact Verification of Figure 2 (`fig:tempops`, lines 703–772) -/

section Figure2

variable {t₀ t₁ t₂ t₃ t₄ t₅ : ℕ}
  (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅)

include h01 h12 h23 h34 h45 in
/-- Exact verification of `φ ⊔ ψ` in Figure 2 (`fig:tempops`, lines 713–727):
`{[t₀, t₂], [t₃, t₅]} ⊔ {[t₁, t₄]} = {[t₀, t₅]}`. -/
theorem fig2_tUnion :
    tUnionSet
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)}
      {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))} =
    {TimeInterval.finite t₀ t₅
      (lt_trans h01 (lt_trans h12 (lt_trans h23 (lt_trans h34 h45))))} := by
  let U := pointsOf
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)} ∪
    pointsOf {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))}
  have hU : ∀ t : ℕ, t ∈ U ↔ t₀ ≤ t ∧ t < t₅ := by
    intro t
    simp only [U, Set.mem_union, mem_pointsOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts,
      TimeInterval.finite_te, ENat.natCast_lt_natCast]
    omega
  ext i
  rw [mem_tUnionSet_iff, isMaximalInterval_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsub, hleft, hright⟩
    have hts_bounds := (hU i.ts).mp (hsub i.ts_mem_toHalfOpenSet)
    have hts_eq : i.ts = t₀ := by
      by_contra hne
      have hpos : 0 < i.ts := by omega
      exact hleft hpos ((hU (i.ts - 1)).mpr (by omega))
    have hte_eq : i.te = (t₅ : ℕ∞) := by
      cases hite : i.te with
      | top =>
        have hmem : t₅ ∈ i.toHalfOpenSet :=
          (TimeInterval.mem_toHalfOpenSet_iff i t₅).mpr
            ⟨by omega, by rw [hite]; exact WithTop.coe_lt_top _⟩
        have := (hU t₅).mp (hsub hmem)
        omega
      | coe n =>
        have hlt_n : t₀ < n := hts_eq ▸ TimeInterval.ts_lt_of_te_eq hite
        have hpred : n - 1 ∈ i.toHalfOpenSet :=
          (TimeInterval.mem_toHalfOpenSet_iff i (n - 1)).mpr
            ⟨by omega, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
        have hpred_bounds := (hU (n - 1)).mp (hsub hpred)
        have hn_not := hright n hite
        rw [hU] at hn_not
        have : n = t₅ := by omega
        rw [this]
    exact TimeInterval.ext hts_eq hte_eq
  · rintro rfl
    refine ⟨fun t ht => (hU t).mpr ?_, fun hpos => ?_, fun te hte => ?_⟩
    · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
        ENat.natCast_lt_natCast] at ht
      exact ht
    · rw [TimeInterval.finite_ts] at hpos ⊢
      rw [hU]; omega
    · have : te = t₅ := ENat.natCast_inj.mp hte.symm
      rw [hU]; omega

include h01 h12 h23 h34 h45 in
/-- Exact verification of `φ ⊓ ψ` in Figure 2 (`fig:tempops`, lines 713–731):
`{[t₀, t₂], [t₃, t₅]} ⊓ {[t₁, t₄]} = {[t₁, t₂], [t₃, t₄]}`. -/
theorem fig2_tInter :
    tInterSet
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)}
      {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))} =
    {TimeInterval.finite t₁ t₂ h12, TimeInterval.finite t₃ t₄ h34} := by
  let I := pointsOf
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)} ∩
    pointsOf {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))}
  have hI : ∀ t : ℕ, t ∈ I ↔ (t₁ ≤ t ∧ t < t₂) ∨ (t₃ ≤ t ∧ t < t₄) := by
    intro t
    simp only [I, Set.mem_inter_iff, mem_pointsOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts,
      TimeInterval.finite_te, ENat.natCast_lt_natCast]
    omega
  ext i
  rw [mem_tInterSet_iff, isMaximalInterval_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsub, hleft, hright⟩
    have hts_bounds := (hI i.ts).mp (hsub i.ts_mem_toHalfOpenSet)
    rcases hts_bounds with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hts_eq : i.ts = t₁ := by
        by_contra hne
        exact hleft (by omega) ((hI (i.ts - 1)).mpr (Or.inl (by omega)))
      have hte_eq : i.te = (t₂ : ℕ∞) := by
        cases hite : i.te with
        | top =>
          have hmem : t₂ ∈ i.toHalfOpenSet :=
            (TimeInterval.mem_toHalfOpenSet_iff i t₂).mpr
              ⟨by omega, by rw [hite]; exact WithTop.coe_lt_top _⟩
          have := (hI t₂).mp (hsub hmem)
          omega
        | coe n =>
          have hlt_n : t₁ < n := hts_eq ▸ TimeInterval.ts_lt_of_te_eq hite
          have hn_le : n ≤ t₂ := by
            by_contra hgt
            have hmem : t₂ ∈ i.toHalfOpenSet :=
              (TimeInterval.mem_toHalfOpenSet_iff i t₂).mpr
                ⟨by omega, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
            have := (hI t₂).mp (hsub hmem)
            omega
          have hn_not := hright n hite
          rw [hI] at hn_not
          have : n = t₂ := by omega
          rw [this]
      exact TimeInterval.ext hts_eq hte_eq
    · right
      have hts_eq : i.ts = t₃ := by
        by_contra hne
        exact hleft (by omega) ((hI (i.ts - 1)).mpr (Or.inr (by omega)))
      have hte_eq : i.te = (t₄ : ℕ∞) := by
        cases hite : i.te with
        | top =>
          have hmem : t₄ ∈ i.toHalfOpenSet :=
            (TimeInterval.mem_toHalfOpenSet_iff i t₄).mpr
              ⟨by omega, by rw [hite]; exact WithTop.coe_lt_top _⟩
          have := (hI t₄).mp (hsub hmem)
          omega
        | coe n =>
          have hlt_n : t₃ < n := hts_eq ▸ TimeInterval.ts_lt_of_te_eq hite
          have hn_le : n ≤ t₄ := by
            by_contra hgt
            have hmem : t₄ ∈ i.toHalfOpenSet :=
              (TimeInterval.mem_toHalfOpenSet_iff i t₄).mpr
                ⟨by omega, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
            have := (hI t₄).mp (hsub hmem)
            omega
          have hn_not := hright n hite
          rw [hI] at hn_not
          have : n = t₄ := by omega
          rw [this]
      exact TimeInterval.ext hts_eq hte_eq
  · rintro (rfl | rfl)
    · refine ⟨fun t ht => (hI t).mpr (Or.inl ?_), fun hpos => ?_, fun te hte => ?_⟩
      · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
          ENat.natCast_lt_natCast] at ht
        exact ht
      · rw [TimeInterval.finite_ts] at hpos ⊢
        rw [hI]; omega
      · have : te = t₂ := ENat.natCast_inj.mp hte.symm
        rw [hI]; omega
    · refine ⟨fun t ht => (hI t).mpr (Or.inr ?_), fun hpos => ?_, fun te hte => ?_⟩
      · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
          ENat.natCast_lt_natCast] at ht
        exact ht
      · rw [TimeInterval.finite_ts] at hpos ⊢
        rw [hI]; omega
      · have : te = t₄ := ENat.natCast_inj.mp hte.symm
        rw [hI]; omega

include h01 h12 h23 h34 h45 in
/-- Exact verification of `φ \ ψ` in Figure 2 (`fig:tempops`, lines 713–735):
`{[t₀, t₂], [t₃, t₅]} \ {[t₁, t₄]} = {[t₀, t₁], [t₄, t₅]}`. -/
theorem fig2_tDiff :
    tDiffSet
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)}
      {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))} =
    {TimeInterval.finite t₀ t₁ h01, TimeInterval.finite t₄ t₅ h45} := by
  let D := pointsOf
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)} \
    pointsOf {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))}
  have hD : ∀ t : ℕ, t ∈ D ↔ (t₀ ≤ t ∧ t < t₁) ∨ (t₄ ≤ t ∧ t < t₅) := by
    intro t
    simp only [D, Set.mem_sdiff, mem_pointsOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts,
      TimeInterval.finite_te, ENat.natCast_lt_natCast]
    omega
  ext i
  rw [mem_tDiffSet_iff, isMaximalInterval_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsub, hleft, hright⟩
    have hts_bounds := (hD i.ts).mp (hsub i.ts_mem_toHalfOpenSet)
    rcases hts_bounds with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hts_eq : i.ts = t₀ := by
        by_contra hne
        exact hleft (by omega) ((hD (i.ts - 1)).mpr (Or.inl (by omega)))
      have hte_eq : i.te = (t₁ : ℕ∞) := by
        cases hite : i.te with
        | top =>
          have hmem : t₁ ∈ i.toHalfOpenSet :=
            (TimeInterval.mem_toHalfOpenSet_iff i t₁).mpr
              ⟨by omega, by rw [hite]; exact WithTop.coe_lt_top _⟩
          have := (hD t₁).mp (hsub hmem)
          omega
        | coe n =>
          have hlt_n : t₀ < n := hts_eq ▸ TimeInterval.ts_lt_of_te_eq hite
          have hn_le : n ≤ t₁ := by
            by_contra hgt
            have hmem : t₁ ∈ i.toHalfOpenSet :=
              (TimeInterval.mem_toHalfOpenSet_iff i t₁).mpr
                ⟨by omega, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
            have := (hD t₁).mp (hsub hmem)
            omega
          have hn_not := hright n hite
          rw [hD] at hn_not
          have : n = t₁ := by omega
          rw [this]
      exact TimeInterval.ext hts_eq hte_eq
    · right
      have hts_eq : i.ts = t₄ := by
        by_contra hne
        exact hleft (by omega) ((hD (i.ts - 1)).mpr (Or.inr (by omega)))
      have hte_eq : i.te = (t₅ : ℕ∞) := by
        cases hite : i.te with
        | top =>
          have hmem : t₅ ∈ i.toHalfOpenSet :=
            (TimeInterval.mem_toHalfOpenSet_iff i t₅).mpr
              ⟨by omega, by rw [hite]; exact WithTop.coe_lt_top _⟩
          have := (hD t₅).mp (hsub hmem)
          omega
        | coe n =>
          have hlt_n : t₄ < n := hts_eq ▸ TimeInterval.ts_lt_of_te_eq hite
          have hn_le : n ≤ t₅ := by
            by_contra hgt
            have hmem : t₅ ∈ i.toHalfOpenSet :=
              (TimeInterval.mem_toHalfOpenSet_iff i t₅).mpr
                ⟨by omega, by rw [hite]; exact ENat.natCast_lt_natCast.mpr (by omega)⟩
            have := (hD t₅).mp (hsub hmem)
            omega
          have hn_not := hright n hite
          rw [hD] at hn_not
          have : n = t₅ := by omega
          rw [this]
      exact TimeInterval.ext hts_eq hte_eq
  · rintro (rfl | rfl)
    · refine ⟨fun t ht => (hD t).mpr (Or.inl ?_), fun hpos => ?_, fun te hte => ?_⟩
      · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
          ENat.natCast_lt_natCast] at ht
        exact ht
      · rw [TimeInterval.finite_ts] at hpos ⊢
        rw [hD]; omega
      · have : te = t₁ := ENat.natCast_inj.mp hte.symm
        rw [hD]; omega
    · refine ⟨fun t ht => (hD t).mpr (Or.inr ?_), fun hpos => ?_, fun te hte => ?_⟩
      · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
          ENat.natCast_lt_natCast] at ht
        exact ht
      · rw [TimeInterval.finite_ts] at hpos ⊢
        rw [hD]; omega
      · have : te = t₅ := ENat.natCast_inj.mp hte.symm
        rw [hD]; omega

end Figure2

/-! ### Compiled-Source Discrepancy Witnesses (for `README.md` `## Formalization Notes`) -/

/-- **Source Discrepancy Witness 1 (`main.tex:301`)**: under the literal wording of Condition 3 of
maximal range `φ ↣ ψ` (`∀ ts' ∈ [0, ts), ∃ te' ∈ (ts', ts), ...`), no interval with `ts > 0`
can ever satisfy `φ ↣ ψ` over `T = ℕ`, because choosing `ts' = ts - 1` leaves `(ts - 1, ts)` empty.
-/
theorem maxRangeSetLiteral_not_mem_of_pos (P Q : Set ℕ) {i : TimeInterval} (hpos : 0 < i.ts) :
    i ∉ maxRangeSetLiteral P Q := by
  rw [mem_maxRangeSetLiteral_iff]
  rintro ⟨_, hcond3, _⟩
  obtain ⟨te', h1, h2, _⟩ := hcond3 (i.ts - 1) (by omega)
  omega

/-- Concrete counterexample for `main.tex:301`: for `P = {0, 2}` and `Q = {1, 3}`, `[2, 3]` lies in
repaired `maxRangeSet P Q` (matching Algorithm 2) but not in literal `maxRangeSetLiteral P Q`. -/
theorem maxRangeSetLiteral_counterexample :
    let P : Set ℕ := {0, 2}
    let Q : Set ℕ := {1, 3}
    let i := TimeInterval.finite 2 3 (by decide)
    i ∈ maxRangeSet P Q ∧ i ∉ maxRangeSetLiteral P Q := by
  intro P Q i
  refine ⟨?_, maxRangeSetLiteral_not_mem_of_pos P Q (by decide)⟩
  rw [mem_maxRangeSet_iff]
  refine ⟨Or.inr rfl, ?_, Or.inr rfl, by simp [P], fun te'' h1 h2 _ => ?_⟩
  · intro ts' hlt hP
    rw [TimeInterval.finite_ts] at hlt
    rcases hP with rfl | rfl
    · exact ⟨1, by decide, by decide, Or.inl rfl, by simp [P]⟩
    · omega
  · rw [TimeInterval.finite_ts] at h1
    omega

/-- **Source Discrepancy Witness 2 (`main.tex:312, 314`)**: under the literal wording of temporal
union `φ ⊔ ψ`, forbidding any interval `i_γ` satisfying `φ` or `ψ` that contains `ts` or `te` is
always violated by the witness interval `i_1` (or `[ts, te]`) itself, making `tUnionSetLiteral A B`
identically empty for all `A, B`. -/
theorem tUnionSetLiteral_eq_empty (A B : Set TimeInterval) :
    tUnionSetLiteral A B = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_tUnionSetLiteral_iff]
  rintro ⟨_, ⟨k, hk, seq, hstart, _, _, hmemS, hno⟩ | ⟨hmem, hno⟩⟩
  · exact hno ⟨seq ⟨0, by omega⟩, hmemS ⟨0, by omega⟩,
      Or.inl (hstart ▸ (seq ⟨0, by omega⟩).ts_mem_toClosedSet)⟩
  · exact hno ⟨i, hmem, Or.inl i.ts_mem_toClosedSet⟩

/-- Concrete counterexample for `main.tex:312, 314`: for `A = {[0, 2]}` and `B = {[1, 3]}`,
`[0, 3] ∈ tUnionSet A B` while `[0, 3] ∉ tUnionSetLiteral A B`. -/
theorem tUnionSetLiteral_counterexample :
    let A : Set TimeInterval := {TimeInterval.finite 0 2 (by decide)}
    let B : Set TimeInterval := {TimeInterval.finite 1 3 (by decide)}
    let i := TimeInterval.finite 0 3 (by decide)
    i ∈ tUnionSet A B ∧ i ∉ tUnionSetLiteral A B := by
  intro A B i
  refine ⟨?_, by rw [tUnionSetLiteral_eq_empty]; exact Set.notMem_empty i⟩
  rw [mem_tUnionSet_iff, isMaximalInterval_iff]
  refine ⟨?_, fun hpos => by rw [TimeInterval.finite_ts] at hpos; omega, fun te hte => ?_⟩
  · intro t ht
    rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
      ENat.natCast_lt_natCast] at ht
    by_cases ht2 : t < 2
    · left
      exact mem_pointsOf_iff.mpr ⟨TimeInterval.finite 0 2 (by decide), rfl,
        (TimeInterval.mem_toHalfOpenSet_iff _ t).mpr ⟨ht.1, ENat.natCast_lt_natCast.mpr ht2⟩⟩
    · right
      exact mem_pointsOf_iff.mpr ⟨TimeInterval.finite 1 3 (by decide), rfl,
        (TimeInterval.mem_toHalfOpenSet_iff _ t).mpr
          ⟨by rw [TimeInterval.finite_ts]; omega, ENat.natCast_lt_natCast.mpr ht.2⟩⟩
  · have hte3 : te = 3 := ENat.natCast_inj.mp hte.symm
    subst hte3
    simp only [Set.mem_union, mem_pointsOf_iff, A, B, Set.mem_singleton_iff, exists_eq_left,
      TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
      ENat.natCast_lt_natCast]
    omega

/-- **Source Discrepancy Witness 3 (`main.tex:317` vs `fig:tempops`)**: under literal closed-set
disjointness `[ts, te] ∩ [ts_ψ, te_ψ] = ∅`, the Figure 2 interval `[t₀, t₁]` is excluded from
`{[t₀, t₂], [t₃, t₅]} \ {[t₁, t₄]}` because `t₁` belongs to both closed intervals `[t₀, t₁]` and
`[t₁, t₄]`, whereas `[t₀, t₁]` belongs to half-open `tDiffSet`. -/
theorem tDiffSetClosed_fig2_counterexample {t₀ t₁ t₂ t₃ t₄ t₅ : ℕ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) :
    let A : Set TimeInterval :=
      {TimeInterval.finite t₀ t₂ (lt_trans h01 h12),
       TimeInterval.finite t₃ t₅ (lt_trans h34 h45)}
    let B : Set TimeInterval := {TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))}
    let i := TimeInterval.finite t₀ t₁ h01
    i ∈ tDiffSet A B ∧ i ∉ tDiffSetClosed A B := by
  intro A B i
  refine ⟨?_, ?_⟩
  · rw [fig2_tDiff h01 h12 h23 h34 h45]
    exact Or.inl rfl
  · rw [mem_tDiffSetClosed_iff]
    rintro ⟨_, hdisj, _⟩
    have hdj := hdisj (TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))) rfl
    have hmem1 : t₁ ∈ i.toClosedSet := by
      rw [TimeInterval.mem_toClosedSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te]
      exact ⟨le_of_lt h01, le_rfl⟩
    have hmem2 : t₁ ∈ (TimeInterval.finite t₁ t₄ (lt_trans h12 (lt_trans h23 h34))).toClosedSet :=
      TimeInterval.ts_mem_toClosedSet _
    exact Set.disjoint_left.mp hdj hmem1 hmem2

end Papers.arxiv_2108_13365
