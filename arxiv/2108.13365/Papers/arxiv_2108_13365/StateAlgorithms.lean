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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2108_13365.Semantics

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Executable Event and State Processing Algorithms (Section 4.2.1–4.2.2, Algorithms 2–3)

This module formalizes Section 4.2.1–4.2.2 (`sec:processing`) and Appendix A.1–A.2
(`app:maximalrange`, `app:union`, `main.tex` lines 681–842) of
*Representation and Processing of Instantaneous and Durative Temporal Phenomena*
(`arXiv:2108.13365`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2108_13365.evalInstantWindow`: computable `Finset`-based event evaluation over a
  finite window `ω` (Section 4.2.1, lines 685–693).
* `Papers.arxiv_2108_13365.ScanEntry`, `Papers.arxiv_2108_13365.maxRangeAlg`: single-scan
  Algorithm 2 (`alg:initerm`, lines 797–813) for maximal range `φ ↣ ψ`.
* `Papers.arxiv_2108_13365.BoundaryEntry`, `Papers.arxiv_2108_13365.tUnionAlg`: single-scan
  Algorithm 3 (`alg:tunion`, lines 819–841) for temporal union `φ ⊔ ψ`.
* `Papers.arxiv_2108_13365.tInterAlg`, `Papers.arxiv_2108_13365.tDiffAlg`: single-scan
  sweep-line algorithms for temporal intersection `φ ⊓ ψ` and complement `φ \ ψ` (Section 4.2.2).

## Main results

* `Papers.arxiv_2108_13365.mem_evalInstantWindow_iff`: soundness and completeness of
  window-based event evaluation.
* `Papers.arxiv_2108_13365.mem_maxRangeAlg_iff`,
  `Papers.arxiv_2108_13365.maxRangeAlg_sorted_disjoint`, and
  `Papers.arxiv_2108_13365.maxRangeAlgSteps_eq_length`: full correctness, sortedness/disjointness,
  and exact `|ST|` single-scan complexity of Algorithm 2 (`alg:initerm`).
* `Papers.arxiv_2108_13365.mem_tUnionAlg_iff`,
  `Papers.arxiv_2108_13365.tUnionAlgSteps_eq_length`,
  `Papers.arxiv_2108_13365.mem_tInterAlg_iff`, and
  `Papers.arxiv_2108_13365.mem_tDiffAlg_iff`: full correctness and single-scan complexity of
  Algorithm 3 (`alg:tunion`) and the intersection/complement sweep-line algorithms.
-/

public section

namespace Papers.arxiv_2108_13365

universe u v w

/-! ### Section 4.2.1: Executable Event Processing on Finite Windows (lines 685–693) -/

/-- Starting instants of finite intervals in a finite list `xs` that lie within window `ω`. -/
def startFinset (ω : Finset ℕ) (xs : List TimeInterval) : Finset ℕ :=
  ω.filter fun t => xs.any fun i => decide (i.IsFinite ∧ i.ts = t)

/-- Ending instants of finite intervals in a finite list `xs` that lie within window `ω`. -/
def endFinset (ω : Finset ℕ) (xs : List TimeInterval) : Finset ℕ :=
  ω.filter fun t => xs.any fun i => decide (i.te = (t : ℕ∞))

/-- Computable window-based evaluator for instantaneous formulae `Φ^{·}` (Section 4.2.1,
lines 685–693), given window `ω`, atomic event sets `vE`, and precomputed state interval lists
`vS`. -/
def evalInstantWindow {E : Type u} {S : Type v} (ω : Finset ℕ)
    (vE : E → Finset ℕ) (vS : StateFormula E S → List TimeInterval) :
    InstantFormula E S → Finset ℕ
  | .atom p => vE p ∩ ω
  | .neg φ => ω \ evalInstantWindow ω vE vS φ
  | .and φ ψ => evalInstantWindow ω vE vS φ ∩ evalInstantWindow ω vE vS ψ
  | .or φ ψ => evalInstantWindow ω vE vS φ ∪ evalInstantWindow ω vE vS ψ
  | .start φ => startFinset ω (vS φ)
  | .endOf φ => endFinset ω (vS φ)

/-- **Soundness and Completeness of Section 4.2.1 Event Evaluation** (lines 685–693):
for every `φ ∈ Φ^{·}` and `t ∈ ω`, `t ∈ evalInstantWindow ω vE vS φ` iff `t ∈ evalInstant M φ`,
provided `vE` and `vS` match `M` on `ω`. -/
theorem mem_evalInstantWindow_iff {E : Type u} {S : Type v} {D : Type w}
    (M : Model E S D) (ω : Finset ℕ)
    (vE : E → Finset ℕ) (vS : StateFormula E S → List TimeInterval)
    (hvE : ∀ p t, t ∈ ω → (t ∈ vE p ↔ t ∈ M.vInstant p))
    (hvS : ∀ ψ i, i ∈ vS ψ ↔ i ∈ evalState M ψ) :
    ∀ (φ : InstantFormula E S) {t : ℕ}, t ∈ ω →
      (t ∈ evalInstantWindow ω vE vS φ ↔ t ∈ evalInstant M φ)
  | .atom p, t, ht => by
    simp only [evalInstantWindow, Finset.mem_inter, evalInstant_atom]
    exact ⟨fun h => (hvE p t ht).mp h.1, fun h => ⟨(hvE p t ht).mpr h, ht⟩⟩
  | .neg φ, t, ht => by
    have ih := mem_evalInstantWindow_iff M ω vE vS hvE hvS φ ht
    simp only [evalInstantWindow, Finset.mem_sdiff, evalInstant_neg, Set.mem_compl_iff]
    exact ⟨fun h => mt ih.mpr h.2, fun h => ⟨ht, mt ih.mp h⟩⟩
  | .and φ ψ, t, ht => by
    have ihφ := mem_evalInstantWindow_iff M ω vE vS hvE hvS φ ht
    have ihψ := mem_evalInstantWindow_iff M ω vE vS hvE hvS ψ ht
    simp only [evalInstantWindow, Finset.mem_inter, evalInstant_and, Set.mem_inter_iff]
    exact ⟨fun h => ⟨ihφ.mp h.1, ihψ.mp h.2⟩, fun h => ⟨ihφ.mpr h.1, ihψ.mpr h.2⟩⟩
  | .or φ ψ, t, ht => by
    have ihφ := mem_evalInstantWindow_iff M ω vE vS hvE hvS φ ht
    have ihψ := mem_evalInstantWindow_iff M ω vE vS hvE hvS ψ ht
    simp only [evalInstantWindow, Finset.mem_union, evalInstant_or, Set.mem_union]
    exact ⟨fun h => h.imp ihφ.mp ihψ.mp, fun h => h.imp ihφ.mpr ihψ.mpr⟩
  | .start ψ, t, ht => by
    simp only [evalInstantWindow, startFinset, Finset.mem_filter, List.any_eq_true,
      decide_eq_true_eq, evalInstant_start, mem_startSet_iff]
    constructor
    · rintro ⟨_, i, hi, hfin, hts⟩
      obtain ⟨te, hte⟩ := (TimeInterval.isFinite_iff i).mp hfin
      have hlt : t < te := hts ▸ TimeInterval.ts_lt_of_te_eq hte
      refine ⟨te, hlt, ?_⟩
      have heq : TimeInterval.finite t te hlt = i := TimeInterval.ext hts.symm hte.symm
      exact heq ▸ (hvS ψ i).mp hi
    · rintro ⟨te, hlt, hmem⟩
      refine ⟨ht, TimeInterval.finite t te hlt, (hvS ψ _).mpr hmem,
        TimeInterval.isFinite_finite hlt, rfl⟩
  | .endOf ψ, t, ht => by
    simp only [evalInstantWindow, endFinset, Finset.mem_filter, List.any_eq_true,
      decide_eq_true_eq, evalInstant_endOf, mem_endSet_iff]
    constructor
    · rintro ⟨_, i, hi, hte⟩
      have hlt : i.ts < t := TimeInterval.ts_lt_of_te_eq hte
      refine ⟨i.ts, hlt, ?_⟩
      have heq : TimeInterval.finite i.ts t hlt = i := TimeInterval.ext rfl hte.symm
      rw [heq]
      exact (hvS ψ i).mp hi
    · rintro ⟨ts, hlt, hmem⟩
      exact ⟨ht, TimeInterval.finite ts t hlt, (hvS ψ _).mpr hmem, rfl⟩

/-! ### Appendix A.1: Algorithm 2 (`alg:initerm`, lines 797–813) — Maximal Range -/

/-- A chronologically stamped truth entry `(t, φ_bool, ψ_bool)` in the input set `ST` of
Algorithm 2 (`alg:initerm`, line 795). -/
@[ext]
structure ScanEntry where
  /-- Timestamp `t ∈ ℕ`. -/
  t : ℕ
  /-- Truth value of initiating formula `φ` at `t`. -/
  phiBool : Bool
  /-- Truth value of terminating formula `ψ` at `t`. -/
  psiBool : Bool
  deriving DecidableEq

/-- Inner single-scan loop of Algorithm 2 (`alg:initerm`, lines 801–810), maintaining the
currently open starting instant `started : Option ℕ`. -/
def maxRangeScanLoop : List ScanEntry → Option ℕ → List TimeInterval
  | [], none => []
  | [], some s => [TimeInterval.infinite s]
  | e :: rest, none =>
    if e.phiBool then maxRangeScanLoop rest (some e.t)
    else maxRangeScanLoop rest none
  | e :: rest, some s =>
    if e.psiBool && !e.phiBool then
      if h : s < e.t then
        TimeInterval.finite s e.t h :: maxRangeScanLoop rest none
      else
        maxRangeScanLoop rest none
    else
      maxRangeScanLoop rest (some s)

/-- Algorithm 2 (`alg:initerm`, lines 797–813): computes the ordered disjoint interval list `MI`
where `φ ↣ ψ` holds in a single scan over `ST`. -/
def maxRangeAlg (st : List ScanEntry) : List TimeInterval :=
  maxRangeScanLoop st none

/-- Number of loop iterations executed by Algorithm 2 (`alg:initerm`). -/
def maxRangeAlgSteps : List ScanEntry → ℕ
  | [] => 0
  | _ :: rest => 1 + maxRangeAlgSteps rest

/-- Algorithm 2 (`alg:initerm`) executes in exact single-scan linear time `|ST|`. -/
theorem maxRangeAlgSteps_eq_length (st : List ScanEntry) :
    maxRangeAlgSteps st = st.length := by
  induction st with
  | nil => rfl
  | cons _ rest ih => simp [maxRangeAlgSteps, ih]; omega

/-- Well-formedness of the chronologically sorted scan list `ST` relative to predicates `P, Q`
above a threshold `bound` (line 795). -/
def ScanSpec (P Q : Set ℕ) (bound : ℕ) (st : List ScanEntry) : Prop :=
  st.Pairwise (fun a b => a.t < b.t) ∧
  (∀ e ∈ st, bound ≤ e.t) ∧
  (∀ e ∈ st, (e.phiBool = true ↔ e.t ∈ P) ∧ (e.psiBool = true ↔ e.t ∈ Q)) ∧
  (∀ t : ℕ, bound ≤ t → (t ∈ P ∨ t ∈ Q) → ∃ e ∈ st, e.t = t)

theorem scanSpec_iff (P Q : Set ℕ) (bound : ℕ) (st : List ScanEntry) :
    ScanSpec P Q bound st ↔
      st.Pairwise (fun a b => a.t < b.t) ∧
      (∀ e ∈ st, bound ≤ e.t) ∧
      (∀ e ∈ st, (e.phiBool = true ↔ e.t ∈ P) ∧ (e.psiBool = true ↔ e.t ∈ Q)) ∧
      (∀ t : ℕ, bound ≤ t → (t ∈ P ∨ t ∈ Q) → ∃ e ∈ st, e.t = t) := by
  rfl

private lemma scanSpec_tail {P Q : Set ℕ} {bound : ℕ} {e : ScanEntry} {rest : List ScanEntry}
    (hspec : ScanSpec P Q bound (e :: rest)) :
    ScanSpec P Q (e.t + 1) rest ∧
    (∀ t : ℕ, bound ≤ t → t < e.t → t ∉ P ∧ t ∉ Q) := by
  rcases hspec with ⟨hpw, hge, htruth, hcov⟩
  rw [List.pairwise_cons] at hpw
  refine ⟨⟨hpw.2, fun r hr => Nat.succ_le_of_lt (hpw.1 r hr),
    fun r hr => htruth r (List.mem_cons_of_mem e hr), ?_⟩, ?_⟩
  · intro t ht hPQ
    obtain ⟨e', he', he't⟩ := hcov t (le_trans (hge e List.mem_cons_self) (by omega)) hPQ
    rcases List.mem_cons.mp he' with rfl | hrest
    · omega
    · exact ⟨e', hrest, he't⟩
  · intro t hbt hte
    constructor
    · intro hP
      obtain ⟨e', he', he't⟩ := hcov t hbt (Or.inl hP)
      rcases List.mem_cons.mp he' with rfl | hrest
      · omega
      · have := hpw.1 e' hrest; omega
    · intro hQ
      obtain ⟨e', he', he't⟩ := hcov t hbt (Or.inr hQ)
      rcases List.mem_cons.mp he' with rfl | hrest
      · omega
      · have := hpw.1 e' hrest; omega

private lemma maxRangeScanLoop_correct {P Q : Set ℕ} :
    ∀ (st : List ScanEntry) (bound : ℕ) (started : Option ℕ),
      ScanSpec P Q bound st →
      (match started with
       | none =>
         (∀ ts' : ℕ, ts' < bound → ts' ∈ P →
           ∃ te' : ℕ, ts' < te' ∧ te' < bound ∧ te' ∈ Q ∧ te' ∉ P) →
         ∀ i : TimeInterval, i ∈ maxRangeScanLoop st none ↔ i ∈ maxRangeSet P Q ∧ bound ≤ i.ts
       | some s =>
         s < bound →
         s ∈ P →
         (∀ ts' : ℕ, ts' < s → ts' ∈ P →
           ∃ te' : ℕ, ts' < te' ∧ te' < s ∧ te' ∈ Q ∧ te' ∉ P) →
         (∀ te'' : ℕ, s < te'' → te'' < bound → ¬ (te'' ∈ Q ∧ te'' ∉ P)) →
         ∀ i : TimeInterval, i ∈ maxRangeScanLoop st (some s) ↔ i ∈ maxRangeSet P Q ∧ s ≤ i.ts)
  | [], bound, none, hspec => by
    intro hclosed i
    rcases hspec with ⟨_, _, _, hcov⟩
    simp only [maxRangeScanLoop, List.not_mem_nil, false_iff, not_and]
    intro hi hge
    rw [mem_maxRangeSet_iff] at hi
    obtain ⟨e, he, _⟩ := hcov i.ts hge (Or.inl hi.1)
    exact List.not_mem_nil he
  | [], bound, some s, hspec => by
    intro hs_lt hsP hsPrev hsNoTerm i
    rcases hspec with ⟨_, _, _, hcov⟩
    have hno_ge : ∀ t : ℕ, bound ≤ t → t ∉ P ∧ t ∉ Q := by
      intro t ht
      constructor <;> intro hmem
      · obtain ⟨e, he, _⟩ := hcov t ht (Or.inl hmem); exact List.not_mem_nil he
      · obtain ⟨e, he, _⟩ := hcov t ht (Or.inr hmem); exact List.not_mem_nil he
    have hinf_mem : TimeInterval.infinite s ∈ maxRangeSet P Q := by
      rw [mem_maxRangeSet_iff]
      refine ⟨hsP, hsPrev, fun te hste ⟨hQ, hnP⟩ => ?_⟩
      by_cases htb : te < bound
      · exact hsNoTerm te hste htb ⟨hQ, hnP⟩
      · exact (hno_ge te (not_lt.mp htb)).2 hQ
    simp only [maxRangeScanLoop, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨hinf_mem, le_rfl⟩
    · rintro ⟨hi, hle⟩
      by_cases heq : i.ts = s
      · have hdm := isDisjointMaximal_maxRangeSet P Q
        by_contra hne
        have hsep := (strictlySeparated_iff i (TimeInterval.infinite s)).mp
          ((isDisjointMaximal_iff _).mp hdm hi hinf_mem hne)
        rcases hsep with hsep | hsep
        · exact lt_irrefl (s : ℕ∞) (lt_trans (heq ▸ i.lt) hsep)
        · exact not_top_lt hsep
      · exfalso
        have hgt : s < i.ts := lt_of_le_of_ne hle (Ne.symm heq)
        rw [mem_maxRangeSet_iff] at hi
        obtain ⟨te', h1, h2, hQ, hnP⟩ := hi.2.1 s hgt hsP
        by_cases htb : te' < bound
        · exact hsNoTerm te' h1 htb ⟨hQ, hnP⟩
        · exact (hno_ge te' (not_lt.mp htb)).2 hQ
  | e :: rest, bound, none, hspec => by
    intro hclosed i
    obtain ⟨hspec_rest, hgap⟩ := scanSpec_tail hspec
    have hbe : bound ≤ e.t := hspec.2.1 e List.mem_cons_self
    have he_truth := hspec.2.2.1 e List.mem_cons_self
    simp only [maxRangeScanLoop]
    split_ifs with hphi
    · have heP : e.t ∈ P := he_truth.1.mp hphi
      have hePrev : ∀ ts' : ℕ, ts' < e.t → ts' ∈ P →
          ∃ te' : ℕ, ts' < te' ∧ te' < e.t ∧ te' ∈ Q ∧ te' ∉ P := by
        intro ts' hlt hP
        have hts_b : ts' < bound := by
          by_contra hge; exact (hgap ts' (not_lt.mp hge) hlt).1 hP
        obtain ⟨te', h1, h2, hQ, hnP⟩ := hclosed ts' hts_b hP
        exact ⟨te', h1, lt_of_lt_of_le h2 hbe, hQ, hnP⟩
      have ih := maxRangeScanLoop_correct rest (e.t + 1) (some e.t) hspec_rest
        (Nat.lt_succ_self e.t) heP hePrev (fun te'' h1 h2 => by omega) i
      rw [ih]
      constructor
      · rintro ⟨hi, hle⟩; exact ⟨hi, le_trans hbe hle⟩
      · rintro ⟨hi, hle⟩
        refine ⟨hi, ?_⟩
        by_contra hlt
        exact (hgap i.ts hle (not_le.mp hlt)).1 ((mem_maxRangeSet_iff P Q i).mp hi).1
    · have henP : e.t ∉ P := fun h => hphi (he_truth.1.mpr h)
      have hclosed' : ∀ ts' : ℕ, ts' < e.t + 1 → ts' ∈ P →
          ∃ te' : ℕ, ts' < te' ∧ te' < e.t + 1 ∧ te' ∈ Q ∧ te' ∉ P := by
        intro ts' hlt hP
        have hts_b : ts' < bound := by
          by_contra hge
          have hge' := not_lt.mp hge
          by_cases heq : ts' = e.t
          · exact henP (heq ▸ hP)
          · exact (hgap ts' hge' (by omega)).1 hP
        obtain ⟨te', h1, h2, hQ, hnP⟩ := hclosed ts' hts_b hP
        exact ⟨te', h1, by omega, hQ, hnP⟩
      have ih := maxRangeScanLoop_correct rest (e.t + 1) none hspec_rest hclosed' i
      rw [ih]
      constructor
      · rintro ⟨hi, hle⟩; exact ⟨hi, by omega⟩
      · rintro ⟨hi, hle⟩
        refine ⟨hi, ?_⟩
        have hiP : i.ts ∈ P := ((mem_maxRangeSet_iff P Q i).mp hi).1
        by_contra hlt
        have hlt' : i.ts ≤ e.t := by omega
        rcases lt_or_eq_of_le hlt' with hlt'' | heq
        · exact (hgap i.ts hle hlt'').1 hiP
        · exact henP (heq ▸ hiP)
  | e :: rest, bound, some s, hspec => by
    intro hs_lt hsP hsPrev hsNoTerm i
    obtain ⟨hspec_rest, hgap⟩ := scanSpec_tail hspec
    have hbe : bound ≤ e.t := hspec.2.1 e List.mem_cons_self
    have he_truth := hspec.2.2.1 e List.mem_cons_self
    have hs_lt_e : s < e.t := lt_of_lt_of_le hs_lt hbe
    simp only [maxRangeScanLoop]
    split_ifs with hterm
    · have heQ : e.t ∈ Q := he_truth.2.mp (Bool.and_eq_true_iff.mp hterm).1
      have henP : e.t ∉ P := by
        have hpf : e.phiBool = false := by
          have := (Bool.and_eq_true_iff.mp hterm).2; simpa using this
        intro hP
        have := he_truth.1.mpr hP
        rw [hpf] at this; cases this
      have hno_s_e : ∀ te'' : ℕ, s < te'' → te'' < e.t → ¬ (te'' ∈ Q ∧ te'' ∉ P) := by
        intro te'' h1 h2 ⟨hQ, hnP⟩
        by_cases htb : te'' < bound
        · exact hsNoTerm te'' h1 htb ⟨hQ, hnP⟩
        · exact (hgap te'' (not_lt.mp htb) h2).2 hQ
      have hclosed_se : TimeInterval.finite s e.t hs_lt_e ∈ maxRangeSet P Q := by
        rw [mem_maxRangeSet_iff]
        exact ⟨hsP, hsPrev, heQ, henP, hno_s_e⟩
      have hclosed' : ∀ ts' : ℕ, ts' < e.t + 1 → ts' ∈ P →
          ∃ te' : ℕ, ts' < te' ∧ te' < e.t + 1 ∧ te' ∈ Q ∧ te' ∉ P := by
        intro ts' hlt hP
        by_cases hlt_s : ts' < s
        · obtain ⟨te', h1, h2, hQ, hnP⟩ := hsPrev ts' hlt_s hP
          exact ⟨te', h1, by omega, hQ, hnP⟩
        · have hne_e : ts' ≠ e.t := fun heq => henP (heq ▸ hP)
          exact ⟨e.t, by omega, Nat.lt_succ_self e.t, heQ, henP⟩
      have ih := maxRangeScanLoop_correct rest (e.t + 1) none hspec_rest hclosed' i
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hi, hle⟩)
        · exact ⟨hclosed_se, le_rfl⟩
        · exact ⟨hi, by omega⟩
      · rintro ⟨hi, hle⟩
        by_cases heq : i.ts = s
        · left
          have hdm := isDisjointMaximal_maxRangeSet P Q
          by_contra hne
          have hsep := (strictlySeparated_iff i (TimeInterval.finite s e.t hs_lt_e)).mp
            ((isDisjointMaximal_iff _).mp hdm hi hclosed_se hne)
          rcases hsep with hsep | hsep
          · exact lt_irrefl (s : ℕ∞) (lt_trans (heq ▸ i.lt) hsep)
          · exact lt_irrefl (s : ℕ∞)
              (lt_trans (ENat.natCast_lt_natCast.mpr hs_lt_e) (heq ▸ hsep))
        · right
          refine ⟨hi, ?_⟩
          have hgt : s < i.ts := lt_of_le_of_ne hle (Ne.symm heq)
          obtain ⟨te', h1, h2, hQ, hnP⟩ := ((mem_maxRangeSet_iff P Q i).mp hi).2.1 s hgt hsP
          have hge_e : e.t ≤ te' := by
            by_contra hlt_e; exact hno_s_e te' h1 (not_le.mp hlt_e) ⟨hQ, hnP⟩
          omega
    · have hnot_term : ¬ (e.t ∈ Q ∧ e.t ∉ P) := by
        rintro ⟨hQ, hnP⟩
        apply hterm
        have hq : e.psiBool = true := he_truth.2.mpr hQ
        have hp : e.phiBool = false := by
          cases hpb : e.phiBool
          · rfl
          · exact absurd (he_truth.1.mp hpb) hnP
        simp [hq, hp]
      have hsNoTerm' : ∀ te'' : ℕ, s < te'' → te'' < e.t + 1 → ¬ (te'' ∈ Q ∧ te'' ∉ P) := by
        intro te'' h1 h2 hqnp
        by_cases heq : te'' = e.t
        · exact hnot_term (heq ▸ hqnp)
        · by_cases htb : te'' < bound
          · exact hsNoTerm te'' h1 htb hqnp
          · exact (hgap te'' (not_lt.mp htb) (by omega)).2 hqnp.1
      exact maxRangeScanLoop_correct rest (e.t + 1) (some s) hspec_rest
        (by omega) hsP hsPrev hsNoTerm' i

/-- **Full Correctness of Algorithm 2 (`alg:initerm`, lines 797–813)**:
for any chronologically sorted complete scan list `st` for predicates `P, Q` over `ℕ`,
`i ∈ maxRangeAlg st` iff `i ∈ maxRangeSet P Q`. -/
theorem mem_maxRangeAlg_iff {P Q : Set ℕ} {st : List ScanEntry}
    (hspec : ScanSpec P Q 0 st) (i : TimeInterval) :
    i ∈ maxRangeAlg st ↔ i ∈ maxRangeSet P Q := by
  have h := maxRangeScanLoop_correct st 0 none hspec (fun ts' hlt => by omega) i
  simpa [maxRangeAlg] using h

private lemma maxRangeScanLoop_pairwise_sep :
    ∀ (st : List ScanEntry) (started : Option ℕ),
      st.Pairwise (fun a b => a.t < b.t) →
      (∀ s, started = some s → ∀ e ∈ st, s < e.t) →
      (maxRangeScanLoop st started).Pairwise (fun i j => i.te < (j.ts : ℕ∞)) ∧
      (∀ i ∈ maxRangeScanLoop st started,
        match started with
        | some s => s ≤ i.ts
        | none => ∀ b, (∀ e ∈ st, b ≤ e.t) → b ≤ i.ts)
  | [], none, _, _ => ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | [], some s, _, _ => by
    simp only [maxRangeScanLoop, List.pairwise_singleton, List.mem_singleton, true_and]
    rintro _ rfl; exact le_rfl
  | e :: rest, none, hpw, _ => by
    rw [List.pairwise_cons] at hpw
    simp only [maxRangeScanLoop]
    split_ifs with hphi
    · obtain ⟨hpw', hlb⟩ :=
        maxRangeScanLoop_pairwise_sep rest (some e.t) hpw.2 (fun _ hs => by cases hs; exact hpw.1)
      refine ⟨hpw', fun i hi b hb => le_trans (hb e List.mem_cons_self) (hlb i hi)⟩
    · obtain ⟨hpw', hlb⟩ :=
        maxRangeScanLoop_pairwise_sep rest none hpw.2 (fun _ hs => by cases hs)
      refine ⟨hpw', fun i hi b hb => hlb i hi b (fun r hr => hb r (List.mem_cons_of_mem e hr))⟩
  | e :: rest, some s, hpw, hs => by
    rw [List.pairwise_cons] at hpw
    have hs_lt_e : s < e.t := hs s rfl e List.mem_cons_self
    simp only [maxRangeScanLoop]
    split_ifs with hterm
    · simp only [List.pairwise_cons, List.mem_cons]
      obtain ⟨hpw', hlb⟩ :=
        maxRangeScanLoop_pairwise_sep rest none hpw.2 (fun _ h => by cases h)
      refine ⟨⟨fun j hj => ?_, hpw'⟩, fun i hi => ?_⟩
      · have hge := hlb j hj (e.t + 1) (fun r hr => Nat.succ_le_of_lt (hpw.1 r hr))
        exact ENat.natCast_lt_natCast.mpr (by omega)
      · rcases hi with rfl | hrest
        · exact le_rfl
        · have hge := hlb i hrest (e.t + 1) (fun r hr => Nat.succ_le_of_lt (hpw.1 r hr))
          omega
    · exact maxRangeScanLoop_pairwise_sep rest (some s) hpw.2
        (fun s' hs' r hr => hs s' hs' r (List.mem_cons_of_mem e hr))

/-- Output of Algorithm 2 (`alg:initerm`) is strictly ordered and pairwise strictly separated. -/
theorem maxRangeAlg_sorted_disjoint {st : List ScanEntry}
    (hpw : st.Pairwise (fun a b => a.t < b.t)) :
    (maxRangeAlg st).Pairwise (fun i j => i.te < (j.ts : ℕ∞)) :=
  (maxRangeScanLoop_pairwise_sep st none hpw (fun _ h => by cases h)).1

/-! ### Appendix A.2: Algorithm 3 (`alg:tunion`, lines 819–841) & Section 4.2.2 Sweep-Line Ops -/

/-- A timestamped start/end multiplicity entry `(t, s, e)` in the list `SE` of Algorithm 3
(`alg:tunion`, line 841). -/
@[ext]
structure BoundaryEntry where
  /-- Timestamp `t ∈ ℕ`. -/
  t : ℕ
  /-- Number of intervals starting at `t`. -/
  starts : ℕ
  /-- Number of intervals ending at `t`. -/
  ends : ℕ
  deriving DecidableEq

/-- Inner single-scan loop of Algorithm 3 (`alg:tunion`, lines 823–837), tracking current
interval start `ts` and cumulative `starting_points` (`sp`) and `ending_points` (`ep`). -/
def tUnionScanLoop : List BoundaryEntry → ℕ → ℕ → ℕ → List TimeInterval
  | [], ts, sp, ep =>
    if sp > ep then [TimeInterval.infinite ts] else []
  | e :: rest, ts, sp, ep =>
    let ts' := if e.starts > 0 && sp == 0 then e.t else ts
    let sp' := sp + e.starts
    let ep' := ep + e.ends
    if sp' == ep' && sp' > 0 then
      if h : ts' < e.t then
        TimeInterval.finite ts' e.t h :: tUnionScanLoop rest ts' 0 0
      else
        tUnionScanLoop rest ts' 0 0
    else
      tUnionScanLoop rest ts' sp' ep'

/-- Algorithm 3 (`alg:tunion`, lines 819–841): single-scan temporal union over ordered
`SE : List BoundaryEntry`. -/
def tUnionAlg (se : List BoundaryEntry) : List TimeInterval :=
  tUnionScanLoop se 0 0 0

/-- Exact number of loop iterations executed by Algorithm 3 (`alg:tunion`). -/
def tUnionAlgSteps : List BoundaryEntry → ℕ
  | [] => 0
  | _ :: rest => 1 + tUnionAlgSteps rest

/-- Algorithm 3 (`alg:tunion`) runs in single-scan linear time `|SE|`. -/
theorem tUnionAlgSteps_eq_length (se : List BoundaryEntry) :
    tUnionAlgSteps se = se.length := by
  induction se with
  | nil => rfl
  | cons _ rest ih => simp [tUnionAlgSteps, ih]; omega

/-- Number of intervals in `xs` starting at `t`. -/
def countStarts (xs : List TimeInterval) (t : ℕ) : ℕ :=
  (xs.filter fun i => decide (i.ts = t)).length

/-- Number of intervals in `xs` ending at finite endpoint `t`. -/
def countEnds (xs : List TimeInterval) (t : ℕ) : ℕ :=
  (xs.filter fun i => decide (i.te = (t : ℕ∞))).length

/-- Number of intervals in `xs` active at instant `t` (`i.ts ≤ t < i.te`). -/
def activeCount (xs : List TimeInterval) (t : ℕ) : ℕ :=
  (xs.filter fun i => decide (i.ts ≤ t ∧ (t : ℕ∞) < i.te)).length

private lemma countStarts_cons (i : TimeInterval) (rest : List TimeInterval) (t : ℕ) :
    countStarts (i :: rest) t = (if i.ts = t then 1 else 0) + countStarts rest t := by
  unfold countStarts
  simp only [List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp [Nat.add_comm]

private lemma countEnds_cons (i : TimeInterval) (rest : List TimeInterval) (t : ℕ) :
    countEnds (i :: rest) t = (if i.te = (t : ℕ∞) then 1 else 0) + countEnds rest t := by
  unfold countEnds
  simp only [List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp [Nat.add_comm]

private lemma activeCount_cons (i : TimeInterval) (rest : List TimeInterval) (t : ℕ) :
    activeCount (i :: rest) t =
      (if i.ts ≤ t ∧ (t : ℕ∞) < i.te then 1 else 0) + activeCount rest t := by
  unfold activeCount
  simp only [List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp [Nat.add_comm]

/-- Positive active count characterizes membership in `pointsOf {i | i ∈ xs}`. -/
theorem activeCount_pos_iff (xs : List TimeInterval) (t : ℕ) :
    0 < activeCount xs t ↔ t ∈ pointsOf {i : TimeInterval | i ∈ xs} := by
  rw [activeCount, List.length_pos_iff_exists_mem, mem_pointsOf_iff]
  simp only [List.mem_filter, Set.mem_ofPred_eq, decide_eq_true_eq,
    TimeInterval.mem_toHalfOpenSet_iff]

/-- Telescoping balance equation for `activeCount` between consecutive `t` and `t + 1`. -/
theorem activeCount_succ_add_ends (xs : List TimeInterval) (t : ℕ) :
    activeCount xs (t + 1) + countEnds xs (t + 1) =
      activeCount xs t + countStarts xs (t + 1) := by
  induction xs with
  | nil => simp [activeCount, countEnds, countStarts]
  | cons i rest ih =>
    rw [activeCount_cons, countEnds_cons, activeCount_cons, countStarts_cons]
    cases hite : i.te with
    | top =>
      have hne : (⊤ : ℕ∞) ≠ ((t + 1 : ℕ) : ℕ∞) := by simp
      have h1 : (i.ts ≤ t + 1 ∧ ((t + 1 : ℕ) : ℕ∞) < ⊤) ↔ i.ts ≤ t + 1 := by simp
      have h2 : (i.ts ≤ t ∧ (t : ℕ∞) < ⊤) ↔ i.ts ≤ t := by simp
      simp only [h1, h2, hne, ↓reduceIte]
      split_ifs <;> omega
    | coe n =>
      have hts_lt_n : i.ts < n := TimeInterval.ts_lt_of_te_eq hite
      simp only [ENat.natCast_lt_natCast, ENat.natCast_inj]
      split_ifs <;> omega

/-- At `t = 0`, `activeCount xs 0 = countStarts xs 0` and `countEnds xs 0 = 0`. -/
theorem activeCount_zero (xs : List TimeInterval) :
    activeCount xs 0 = countStarts xs 0 ∧ countEnds xs 0 = 0 := by
  induction xs with
  | nil => simp [activeCount, countStarts, countEnds]
  | cons i rest ih =>
    rw [activeCount_cons, countStarts_cons, countEnds_cons]
    have h0lt : ((0 : ℕ) : ℕ∞) < i.te :=
      lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (Nat.zero_le i.ts)) i.lt
    have hne0 : i.te ≠ ((0 : ℕ) : ℕ∞) := ne_of_gt h0lt
    have h1 : (i.ts ≤ 0 ∧ ((0 : ℕ) : ℕ∞) < i.te) ↔ i.ts = 0 := by
      constructor
      · intro h; omega
      · intro h; exact ⟨by omega, h0lt⟩
    simp only [h1, hne0, ↓reduceIte, ih.1, ih.2, Nat.zero_add, and_self]

/-- If no interval starts or ends on `(a, b]`, then `activeCount xs` is constant on `[a, b]`. -/
theorem activeCount_eq_of_no_boundary {xs : List TimeInterval} {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t : ℕ, a < t → t ≤ b → countStarts xs t = 0 ∧ countEnds xs t = 0) :
    activeCount xs b = activeCount xs a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab' : a ≤ b := by omega
      have hnb := hno (b + 1) (by omega) le_rfl
      have htel := activeCount_succ_add_ends xs b
      rw [hnb.1, hnb.2] at htel
      have hprev := ih hab' (fun t h1 h2 => hno t h1 (Nat.le_succ_of_le h2))
      omega

/-- Extract all distinct finite boundary timestamps (starts and finite ends) of `xs` in strictly
increasing order. -/
def boundaryTimestamps (xs : List TimeInterval) : List ℕ :=
  let raw : List ℕ := xs.flatMap fun i =>
    match i.te with
    | (te : ℕ) => [i.ts, te]
    | ⊤ => [i.ts]
  (raw.mergeSort (· ≤ ·)).dedup

/-- Build the ordered boundary entry list `SE` from an interval list `xs` (line 841). -/
def buildBoundaryList (xs : List TimeInterval) : List BoundaryEntry :=
  (boundaryTimestamps xs).map fun t => ⟨t, countStarts xs t, countEnds xs t⟩

/-- Specification of a strictly sorted boundary list `se` above threshold `bound` for `xs`. -/
def BoundarySpec (xs : List TimeInterval) (bound : ℕ) (se : List BoundaryEntry) : Prop :=
  se.Pairwise (fun a b => a.t < b.t) ∧
  (∀ e ∈ se, bound ≤ e.t ∧ e.starts = countStarts xs e.t ∧ e.ends = countEnds xs e.t) ∧
  (∀ t : ℕ, bound ≤ t → (0 < countStarts xs t ∨ 0 < countEnds xs t) → ∃ e ∈ se, e.t = t)

private lemma mem_boundaryTimestamps_iff (xs : List TimeInterval) (t : ℕ) :
    t ∈ boundaryTimestamps xs ↔ 0 < countStarts xs t ∨ 0 < countEnds xs t := by
  simp only [boundaryTimestamps, List.mem_dedup, List.mem_mergeSort, List.mem_flatMap,
    countStarts, countEnds, List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hmem⟩
    cases hite : i.te with
    | top =>
      rw [hite] at hmem
      change t ∈ [i.ts] at hmem
      have heq : t = i.ts := List.mem_singleton.mp hmem
      exact Or.inl ⟨i, hi, heq.symm⟩
    | coe n =>
      rw [hite] at hmem
      change t ∈ [i.ts, n] at hmem
      have hmem' : t = i.ts ∨ t = n := by simpa using hmem
      rcases hmem' with rfl | rfl
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, hite⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hte⟩)
    · refine ⟨i, hi, ?_⟩
      cases i.te with
      | top => change i.ts ∈ [i.ts]; simp
      | coe n => change i.ts ∈ [i.ts, n]; simp
    · refine ⟨i, hi, ?_⟩
      rw [hte]
      change t ∈ [i.ts, t]
      simp

private lemma boundaryTimestamps_pairwise_lt (xs : List TimeInterval) :
    (boundaryTimestamps xs).Pairwise (· < ·) := by
  have hsorted : (let raw : List ℕ := xs.flatMap fun i =>
      match i.te with | (te : ℕ) => [i.ts, te] | ⊤ => [i.ts];
      raw.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) _
  have hle : (boundaryTimestamps xs).Pairwise (· ≤ ·) := hsorted.sublist (List.dedup_sublist _)
  have hnd : (boundaryTimestamps xs).Nodup := List.nodup_dedup _
  exact List.Pairwise.imp_of_mem (fun {a b} _ _ h => lt_of_le_of_ne h.1 h.2) (hle.and hnd)

/-- `buildBoundaryList xs` satisfies `BoundarySpec xs 0`. -/
theorem boundarySpec_buildBoundaryList (xs : List TimeInterval) :
    BoundarySpec xs 0 (buildBoundaryList xs) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [buildBoundaryList, List.pairwise_map]
    exact (boundaryTimestamps_pairwise_lt xs).imp fun h => h
  · intro e he
    rw [buildBoundaryList, List.mem_map] at he
    rcases he with ⟨t, _, rfl⟩
    exact ⟨Nat.zero_le t, rfl, rfl⟩
  · intro t _ hpos
    refine ⟨⟨t, countStarts xs t, countEnds xs t⟩, ?_, rfl⟩
    rw [buildBoundaryList, List.mem_map]
    exact ⟨t, (mem_boundaryTimestamps_iff xs t).mpr hpos, rfl⟩

private lemma boundarySpec_tail {xs : List TimeInterval} {bound : ℕ}
    {e : BoundaryEntry} {rest : List BoundaryEntry}
    (hspec : BoundarySpec xs bound (e :: rest)) :
    BoundarySpec xs (e.t + 1) rest ∧
    (∀ t : ℕ, bound ≤ t → t < e.t → countStarts xs t = 0 ∧ countEnds xs t = 0) := by
  rcases hspec with ⟨hpw, hent, hcov⟩
  rw [List.pairwise_cons] at hpw
  have hbe := (hent e List.mem_cons_self).1
  refine ⟨⟨hpw.2, fun r hr => ⟨Nat.succ_le_of_lt (hpw.1 r hr),
      (hent r (List.mem_cons_of_mem e hr)).2.1, (hent r (List.mem_cons_of_mem e hr)).2.2⟩,
    fun t ht hpos => ?_⟩, ?_⟩
  · obtain ⟨e', he', he't⟩ := hcov t (by omega) hpos
    rcases List.mem_cons.mp he' with rfl | hrest
    · omega
    · exact ⟨e', hrest, he't⟩
  · intro t h1 h2
    by_contra hnot
    push Not at hnot
    have hpos : 0 < countStarts xs t ∨ 0 < countEnds xs t := by
      by_cases hs : countStarts xs t = 0
      · exact Or.inr (Nat.pos_of_ne_zero (hnot hs))
      · exact Or.inl (Nat.pos_of_ne_zero hs)
    obtain ⟨e', he', he't⟩ := hcov t h1 hpos
    rcases List.mem_cons.mp he' with rfl | hrest
    · omega
    · have := hpw.1 e' hrest; omega

private lemma activeCount_step_boundary {xs : List TimeInterval} {bound : ℕ}
    {e : BoundaryEntry} {rest : List BoundaryEntry}
    (hspec : BoundarySpec xs bound (e :: rest))
    (hact_prev : ∀ t : ℕ, bound = 0 → t < e.t → activeCount xs t = 0) :
    (bound = 0 → activeCount xs e.t + countEnds xs e.t = countStarts xs e.t) ∧
    (∀ b : ℕ, bound = b + 1 →
      (∀ t : ℕ, b ≤ t → t < e.t → activeCount xs t = activeCount xs b) ∧
      activeCount xs e.t + countEnds xs e.t = activeCount xs b + countStarts xs e.t) := by
  obtain ⟨_, hgap⟩ := boundarySpec_tail hspec
  have hbe : bound ≤ e.t := (hspec.2.1 e List.mem_cons_self).1
  constructor
  · intro hb0
    cases het : e.t with
    | zero =>
      have h0 := activeCount_zero xs
      omega
    | succ m =>
      have htel := activeCount_succ_add_ends xs m
      have hm0 : activeCount xs m = 0 := hact_prev m hb0 (by omega)
      omega
  · intro b hbb
    have hconst : ∀ t : ℕ, b ≤ t → t < e.t → activeCount xs t = activeCount xs b := by
      intro t h1 h2
      exact activeCount_eq_of_no_boundary h1 (fun u hu1 hu2 => hgap u (by omega) (by omega))
    refine ⟨hconst, ?_⟩
    have hlt_b : b < e.t := by omega
    obtain ⟨m, hm⟩ : ∃ m, e.t = m + 1 := ⟨e.t - 1, by omega⟩
    have hbm : b ≤ m := by omega
    have htel := activeCount_succ_add_ends xs m
    rw [← hm] at htel
    have hcm := hconst m hbm (by omega)
    omega

private lemma tUnionScanLoop_correct (xs : List TimeInterval) :
    ∀ (se : List BoundaryEntry) (bound ts sp ep : ℕ),
      BoundarySpec xs bound se →
      ep ≤ sp →
      (bound = 0 → sp = 0 ∧ ep = 0) →
      (∀ b : ℕ, bound = b + 1 → sp - ep = activeCount xs b) →
      (sp = ep → sp = 0) →
      (sp > ep →
        ts < bound ∧
        (∀ x : ℕ, ts ≤ x → x < bound → 0 < activeCount xs x) ∧
        (0 < ts → activeCount xs (ts - 1) = 0)) →
      ∀ i : TimeInterval,
        i ∈ tUnionScanLoop se ts sp ep ↔
          IsMaximalInterval (pointsOf {j : TimeInterval | j ∈ xs}) i ∧
            (if sp > ep then ts ≤ i.ts else bound ≤ i.ts) := by
  intro se
  induction se with
  | nil =>
    intro bound ts sp ep hspec hep h0 hbal hzero hopen i
    have hno_ge : ∀ t : ℕ, bound ≤ t → countStarts xs t = 0 ∧ countEnds xs t = 0 := by
      intro t ht
      by_contra hnot
      push Not at hnot
      have hpos : 0 < countStarts xs t ∨ 0 < countEnds xs t := by
        by_cases hs : countStarts xs t = 0
        · exact Or.inr (Nat.pos_of_ne_zero (hnot hs))
        · exact Or.inl (Nat.pos_of_ne_zero hs)
      obtain ⟨e, he, _⟩ := hspec.2.2 t ht hpos
      exact List.not_mem_nil he
    have hconst_tail : ∀ t : ℕ, bound ≤ t → activeCount xs t = sp - ep := by
      intro t ht
      cases bound with
      | zero =>
        have hsp0 := h0 rfl
        have hact0 := (activeCount_zero xs).1
        have hcs0 := (hno_ge 0 le_rfl).1
        have hconst := activeCount_eq_of_no_boundary (Nat.zero_le t)
          (fun u _ _ => hno_ge u (Nat.zero_le u))
        omega
      | succ b =>
        have hconst := activeCount_eq_of_no_boundary (show b ≤ t by omega)
          (fun u hu _ => hno_ge u (by omega))
        have hb := hbal b rfl
        omega
    simp only [tUnionScanLoop]
    split_ifs with hgt
    · obtain ⟨hts_lt, hact_span, hact_left⟩ := hopen hgt
      have hinf_max : IsMaximalInterval (pointsOf {j | j ∈ xs}) (TimeInterval.infinite ts) := by
        rw [isMaximalInterval_iff]
        refine ⟨fun t ht => ?_, fun hpos hmem => ?_, fun te hte => by simp at hte⟩
        · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.infinite_ts] at ht
          rw [← activeCount_pos_iff]
          by_cases htb : t < bound
          · exact hact_span t ht.1 htb
          · rw [hconst_tail t (not_lt.mp htb)]; omega
        · rw [TimeInterval.infinite_ts] at hpos hmem
          have := (activeCount_pos_iff xs (ts - 1)).mpr hmem
          have := hact_left hpos
          omega
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hinf_max, le_rfl⟩
      · rintro ⟨hmax, hts_le⟩
        have hdm := isDisjointMaximal_isMaximalInterval (pointsOf {j | j ∈ xs})
        by_contra hne
        have hsep := (strictlySeparated_iff i (TimeInterval.infinite ts)).mp
          ((isDisjointMaximal_iff _).mp hdm hmax hinf_max hne)
        rcases hsep with hsep | hsep
        · exact lt_irrefl (ts : ℕ∞)
            (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hts_le) (lt_trans i.lt hsep))
        · exact not_top_lt hsep
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hmax hge
      have hmem := (isMaximalInterval_iff _ _).mp hmax |>.1 i.ts_mem_toHalfOpenSet
      have hpos := (activeCount_pos_iff xs i.ts).mpr hmem
      rw [hconst_tail i.ts hge] at hpos
      omega
  | cons e rest ih =>
    intro bound ts sp ep hspec hep h0 hbal hzero hopen i
    obtain ⟨hspec_rest, hgap⟩ := boundarySpec_tail hspec
    have hent := hspec.2.1 e List.mem_cons_self
    have hbe : bound ≤ e.t := hent.1
    have hes : e.starts = countStarts xs e.t := hent.2.1
    have hee : e.ends = countEnds xs e.t := hent.2.2
    have hact_zero_before : ∀ t : ℕ, bound = 0 → t < e.t → activeCount xs t = 0 := by
      intro t hb0 hte
      have h00 := activeCount_zero xs
      have hcs0 := (hgap 0 (by omega) (by omega)).1
      have hconst := activeCount_eq_of_no_boundary (Nat.zero_le t)
        (fun u hu1 hu2 => hgap u (by omega) (by omega))
      omega
    obtain ⟨hstep0, hstepS⟩ := activeCount_step_boundary hspec hact_zero_before
    have hact_before : ∀ t : ℕ, bound ≤ t → t < e.t → activeCount xs t = sp - ep := by
      intro t h1 h2
      cases bound with
      | zero =>
        have hsp0 := h0 rfl
        have := hact_zero_before t rfl h2
        omega
      | succ b =>
        have h1' := (hstepS b rfl).1 t (by omega) h2
        have hb := hbal b rfl
        omega
    have hbal_et : activeCount xs e.t + e.ends = (sp - ep) + e.starts := by
      rw [hes, hee]
      cases bound with
      | zero =>
        have hsp0 := h0 rfl
        have := hstep0 rfl
        omega
      | succ b =>
        have h2 := (hstepS b rfl).2
        have hb := hbal b rfl
        omega
    have hep'_le_sp' : ep + e.ends ≤ sp + e.starts := by omega
    have hdiff_et : (sp + e.starts) - (ep + e.ends) = activeCount xs e.t := by omega
    simp only [tUnionScanLoop]
    set ts' := if e.starts > 0 && sp == 0 then e.t else ts
    set sp' := sp + e.starts
    set ep' := ep + e.ends
    have hts'_cases :
        (sp > ep ∧ ts' = ts) ∨
        (sp = 0 ∧ ep = 0 ∧ e.starts > 0 ∧ ts' = e.t ∧ e.ends = 0) ∨
        (sp = 0 ∧ ep = 0 ∧ e.starts = 0 ∧ e.ends = 0) := by
      by_cases hgt : sp > ep
      · left
        have hne0 : sp ≠ 0 := by omega
        exact ⟨hgt, by simp [ts', hne0]⟩
      · have hspeq : sp = ep := by omega
        have hsp0 : sp = 0 := hzero hspeq
        have hep0 : ep = 0 := by omega
        by_cases hes0 : e.starts > 0
        · right; left
          refine ⟨hsp0, hep0, hes0, by simp [ts', hes0, hsp0], ?_⟩
          cases het : e.t with
          | zero => rw [hee, het]; exact (activeCount_zero xs).2
          | succ m =>
            by_contra hne
            have hpos_end : 0 < countEnds xs (m + 1) := by
              rw [← het, ← hee]; omega
            rw [countEnds, List.length_pos_iff_exists_mem] at hpos_end
            obtain ⟨j, hjf⟩ := hpos_end
            rw [List.mem_filter, decide_eq_true_eq] at hjf
            have hts_lt : j.ts < m + 1 := TimeInterval.ts_lt_of_te_eq hjf.2
            have hm_in : m ∈ j.toHalfOpenSet :=
              (TimeInterval.mem_toHalfOpenSet_iff j m).mpr
                ⟨by omega, by rw [hjf.2]; exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)⟩
            have hact_m : 0 < activeCount xs m :=
              (activeCount_pos_iff xs m).mpr (mem_pointsOf_iff.mpr ⟨j, hjf.1, hm_in⟩)
            have hact_m0 : activeCount xs m = 0 := by
              by_cases hbm : bound ≤ m
              · rw [hact_before m hbm (by omega)]; omega
              · cases bound with
                | zero => omega
                | succ b =>
                  have hbm' : m = b := by omega
                  rw [hbm', ← hbal b rfl]; omega
            omega
        · right; right
          have hes_eq : e.starts = 0 := by omega
          refine ⟨hsp0, hep0, hes_eq, ?_⟩
          omega
    by_cases hclose : (sp' == ep' && sp' > 0) = true
    · simp only [hclose, ↓reduceIte]
      have hsp'_eq : sp' = ep' := by simpa using (Bool.and_eq_true_iff.mp hclose).1
      have hsp'_pos : sp' > 0 := by simpa using (Bool.and_eq_true_iff.mp hclose).2
      have hact_et0 : activeCount xs e.t = 0 := by omega
      have hwas_open : sp > ep ∧ ts' = ts := by
        rcases hts'_cases with h | h | h
        · exact h
        · omega
        · omega
      obtain ⟨hts_lt_b, hact_span, hact_left⟩ := hopen hwas_open.1
      have hts'_lt_et : ts' < e.t := by rw [hwas_open.2]; omega
      have hclosed_max :
          IsMaximalInterval (pointsOf {j : TimeInterval | j ∈ xs})
            (TimeInterval.finite ts' e.t hts'_lt_et) := by
        rw [isMaximalInterval_iff]
        refine ⟨fun x hx => ?_, fun hpos hmem => ?_, fun te' hte' hmem => ?_⟩
        · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
            ENat.natCast_lt_natCast] at hx
          rw [← activeCount_pos_iff]
          by_cases hxb : x < bound
          · exact hact_span x (hwas_open.2 ▸ hx.1) hxb
          · rw [hact_before x (not_lt.mp hxb) hx.2]; omega
        · rw [TimeInterval.finite_ts, hwas_open.2] at hpos hmem
          have := (activeCount_pos_iff xs (ts - 1)).mpr hmem
          have := hact_left hpos
          omega
        · have hteq : te' = e.t := ENat.natCast_inj.mp hte'.symm
          have := (activeCount_pos_iff xs e.t).mpr (hteq ▸ hmem)
          omega
      have hih := ih (e.t + 1) ts' 0 0 hspec_rest le_rfl (fun h => by omega)
        (fun b hb => by
          have hbeq : b = e.t := by omega
          rw [hbeq, hact_et0])
        (fun _ => rfl) (fun h => by omega) i
      simp only [hts'_lt_et, dite_true, List.mem_cons, hih, lt_irrefl, ↓reduceIte, hwas_open.1]
      constructor
      · rintro (rfl | ⟨hmax, hge⟩)
        · exact ⟨hclosed_max, by rw [TimeInterval.finite_ts, hwas_open.2]⟩
        · exact ⟨hmax, by omega⟩
      · rintro ⟨hmax, hts_le⟩
        by_cases heq : i.ts = ts
        · left
          have hdm := isDisjointMaximal_isMaximalInterval (pointsOf {j | j ∈ xs})
          by_contra hne
          have hsep := (strictlySeparated_iff i (TimeInterval.finite ts' e.t hts'_lt_et)).mp
            ((isDisjointMaximal_iff _).mp hdm hmax hclosed_max hne)
          rcases hsep with hsep | hsep
          · exact lt_irrefl (ts : ℕ∞) (lt_trans (heq ▸ i.lt) (hwas_open.2 ▸ hsep))
          · exact lt_irrefl (ts : ℕ∞)
              (lt_trans (hwas_open.2 ▸ ENat.natCast_lt_natCast.mpr hts'_lt_et) (heq ▸ hsep))
        · right
          refine ⟨hmax, ?_⟩
          have hdm := isDisjointMaximal_isMaximalInterval (pointsOf {j | j ∈ xs})
          have hne : i ≠ TimeInterval.finite ts' e.t hts'_lt_et := by
            intro h
            have := congrArg TimeInterval.ts h
            rw [TimeInterval.finite_ts, hwas_open.2] at this
            exact heq this
          have hsep := (strictlySeparated_iff i (TimeInterval.finite ts' e.t hts'_lt_et)).mp
            ((isDisjointMaximal_iff _).mp hdm hmax hclosed_max hne)
          rcases hsep with hsep | hsep
          · exfalso
            exact lt_irrefl (ts : ℕ∞)
              (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hts_le)
                (lt_trans i.lt (hwas_open.2 ▸ hsep)))
          · rw [TimeInterval.finite_te] at hsep
            exact Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hsep)
    · simp only [hclose, Bool.false_eq_true, ↓reduceIte]
      have hnot_close : sp' = ep' → sp' = 0 := by
        intro heq
        by_contra hne
        apply hclose
        have hpos : 0 < ep' := by omega
        simp [heq, hpos]
      have hopen' : sp' > ep' →
          ts' < e.t + 1 ∧
          (∀ x : ℕ, ts' ≤ x → x < e.t + 1 → 0 < activeCount xs x) ∧
          (0 < ts' → activeCount xs (ts' - 1) = 0) := by
        intro hgt'
        rcases hts'_cases with ⟨hgt, hts'_eq⟩ | ⟨hsp0, hep0, hes0, hts'_eq, hee0⟩ | h
        · obtain ⟨hts_lt_b, hact_span, hact_left⟩ := hopen hgt
          rw [hts'_eq]
          refine ⟨by omega, fun x hx1 hx2 => ?_, hact_left⟩
          by_cases hxb : x < bound
          · exact hact_span x hx1 hxb
          · by_cases hxe : x = e.t
            · rw [hxe]; omega
            · rw [hact_before x (not_lt.mp hxb) (by omega)]; omega
        · rw [hts'_eq]
          refine ⟨Nat.lt_succ_self e.t, fun x hx1 hx2 => ?_, fun hpos => ?_⟩
          · have hxe : x = e.t := by omega
            rw [hxe]; omega
          · by_cases hbm : bound ≤ e.t - 1
            · rw [hact_before (e.t - 1) hbm (by omega)]; omega
            · cases bound with
              | zero => omega
              | succ b =>
                have hbe' : e.t - 1 = b := by omega
                rw [hbe', ← hbal b rfl]; omega
        · omega
      have hih := ih (e.t + 1) ts' sp' ep' hspec_rest hep'_le_sp' (fun h => by omega)
        (fun b hb => by
          have hbeq : b = e.t := by omega
          rw [hbeq]
          exact hdiff_et)
        hnot_close hopen' i
      rw [hih]
      rcases hts'_cases with ⟨hgt, hts'_eq⟩ | ⟨hsp0, hep0, hes0, hts'_eq, hee0⟩ |
        ⟨hsp0, hep0, hes0, hee0⟩
      · have hgt' : sp' > ep' := by
          by_contra hle
          have hsp'_eq : sp' = ep' := by omega
          have := hnot_close hsp'_eq
          omega
        simp [hgt, hgt', hts'_eq]
      · have hgt' : sp' > ep' := by omega
        have hngt : ¬ sp > ep := by omega
        simp only [hgt', hngt, ↓reduceIte, hts'_eq]
        constructor
        · rintro ⟨hmax, hle⟩; exact ⟨hmax, le_trans hbe hle⟩
        · rintro ⟨hmax, hle⟩
          refine ⟨hmax, ?_⟩
          by_contra hlt
          have hmem := (isMaximalInterval_iff _ _).mp hmax |>.1 i.ts_mem_toHalfOpenSet
          have hpos := (activeCount_pos_iff xs i.ts).mpr hmem
          rw [hact_before i.ts hle (not_le.mp hlt)] at hpos
          omega
      · have hngt : ¬ sp > ep := by omega
        have hngt' : ¬ sp' > ep' := by omega
        simp only [hngt, hngt', ↓reduceIte]
        constructor
        · rintro ⟨hmax, hle⟩; exact ⟨hmax, by omega⟩
        · rintro ⟨hmax, hle⟩
          refine ⟨hmax, ?_⟩
          by_contra hlt
          have hmem := (isMaximalInterval_iff _ _).mp hmax |>.1 i.ts_mem_toHalfOpenSet
          have hpos := (activeCount_pos_iff xs i.ts).mpr hmem
          by_cases hxe : i.ts = e.t
          · rw [hxe] at hpos; omega
          · rw [hact_before i.ts hle (by omega)] at hpos; omega

/-- **Full Correctness of Algorithm 3 (`alg:tunion`, lines 819–841)**:
for any finite lists of intervals `xs, ys`, running Algorithm 3 on `buildBoundaryList (xs ++ ys)`
produces the exact set of maximal intervals of `tUnionSet {j | j ∈ xs} {j | j ∈ ys}` (for both
finite and infinite intervals). -/
theorem mem_tUnionAlg_iff (xs ys : List TimeInterval) (i : TimeInterval) :
    i ∈ tUnionAlg (buildBoundaryList (xs ++ ys)) ↔
      i ∈ tUnionSet {j : TimeInterval | j ∈ xs} {j : TimeInterval | j ∈ ys} := by
  have h := tUnionScanLoop_correct (xs ++ ys) (buildBoundaryList (xs ++ ys)) 0 0 0 0
    (boundarySpec_buildBoundaryList (xs ++ ys)) le_rfl (fun _ => ⟨rfl, rfl⟩)
    (fun _ hb => by omega) (fun _ => rfl) (fun h => by omega) i
  have hpts : pointsOf {j : TimeInterval | j ∈ xs ++ ys} =
      pointsOf {j : TimeInterval | j ∈ xs} ∪ pointsOf {j : TimeInterval | j ∈ ys} := by
    ext t
    simp only [Set.mem_union, mem_pointsOf_iff, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · rintro ⟨j, hj1 | hj2, htj⟩
      · exact Or.inl ⟨j, hj1, htj⟩
      · exact Or.inr ⟨j, hj2, htj⟩
    · rintro (⟨j, hj, htj⟩ | ⟨j, hj, htj⟩)
      · exact ⟨j, Or.inl hj, htj⟩
      · exact ⟨j, Or.inr hj, htj⟩
  rw [tUnionAlg, h, mem_tUnionSet_iff, hpts]
  simp

/-- Generic sweep-line extractor of maximal contiguous intervals of a boolean predicate
`p : ℕ → Bool` whose transition points all lie in a sorted list `ts`. -/
def sweepPredicateLoop (p : ℕ → Bool) : List ℕ → Option ℕ → List TimeInterval
  | [], none => []
  | [], some s => [TimeInterval.infinite s]
  | t :: rest, none =>
    if p t then sweepPredicateLoop p rest (some t)
    else sweepPredicateLoop p rest none
  | t :: rest, some s =>
    if p t then sweepPredicateLoop p rest (some s)
    else if h : s < t then
      TimeInterval.finite s t h :: sweepPredicateLoop p rest none
    else
      sweepPredicateLoop p rest none

/-- Single-scan temporal intersection `φ ⊓ ψ` for finite interval lists (Section 4.2.2). -/
def tInterAlg (xs ys : List TimeInterval) : List TimeInterval :=
  sweepPredicateLoop
    (fun t => decide (0 < activeCount xs t ∧ 0 < activeCount ys t))
    (boundaryTimestamps (xs ++ ys)) none

/-- Single-scan temporal complement `φ \ ψ` for finite interval lists (Section 4.2.2). -/
def tDiffAlg (xs ys : List TimeInterval) : List TimeInterval :=
  sweepPredicateLoop
    (fun t => decide (0 < activeCount xs t ∧ activeCount ys t = 0))
    (boundaryTimestamps (xs ++ ys)) none

private lemma const_of_no_change (p : ℕ → Bool) {a b : ℕ}
    (hno : ∀ t : ℕ, a ≤ t → t < b → p t = (if t = 0 then false else p (t - 1))) :
    ∀ t : ℕ, a ≤ t → t < b → p t = (if a = 0 then false else p (a - 1)) := by
  intro t ha hb
  induction t with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simpa using hno 0 le_rfl hb
  | succ m ih =>
    have hstep : p (m + 1) = p m := by simpa using hno (m + 1) ha hb
    by_cases ham : a ≤ m
    · rw [hstep, ih ham (by omega)]
    · have hae : a = m + 1 := by omega
      rw [hae, hstep]; simp

private lemma sweepPredicateLoop_correct (p : ℕ → Bool) :
    ∀ (ts : List ℕ) (bound : ℕ) (started : Option ℕ),
      ts.Pairwise (· < ·) →
      (∀ t ∈ ts, bound ≤ t) →
      (∀ t : ℕ, bound ≤ t → p t ≠ (if t = 0 then false else p (t - 1)) → t ∈ ts) →
      (match started with
       | none =>
         (bound = 0 ∨ ∀ b, bound = b + 1 → p b = false) →
         ∀ i : TimeInterval,
           i ∈ sweepPredicateLoop p ts none ↔
             IsMaximalInterval {t | p t = true} i ∧ bound ≤ i.ts
       | some s =>
         s < bound →
         (∀ x : ℕ, s ≤ x → x < bound → p x = true) →
         (0 < s → p (s - 1) = false) →
         ∀ i : TimeInterval,
           i ∈ sweepPredicateLoop p ts (some s) ↔
             IsMaximalInterval {t | p t = true} i ∧ s ≤ i.ts) := by
  intro ts
  induction ts with
  | nil =>
    intro bound started _ _ hchg
    have hconst : ∀ t : ℕ, bound ≤ t →
        p t = (if bound = 0 then false else p (bound - 1)) := by
      intro t ht
      refine const_of_no_change p (b := t + 1) (fun u hu _ => ?_) t ht (Nat.lt_succ_self t)
      by_contra hne
      exact List.not_mem_nil (hchg u hu hne)
    cases started with
    | none =>
      intro hfalse i
      simp only [sweepPredicateLoop, List.not_mem_nil, false_iff, not_and]
      intro hmax hge
      have ht := (isMaximalInterval_iff _ _).mp hmax |>.1 i.ts_mem_toHalfOpenSet
      change p i.ts = true at ht
      rw [hconst i.ts hge] at ht
      rcases hfalse with rfl | hb
      · simp at ht
      · cases bound with
        | zero => simp at ht
        | succ b => simp [hb b rfl] at ht
    | some s =>
      intro hs_lt hspan hleft i
      have hpb : p (bound - 1) = true := hspan (bound - 1) (by omega) (by omega)
      have hb_ne0 : bound ≠ 0 := by omega
      have hinf_max : IsMaximalInterval {t | p t = true} (TimeInterval.infinite s) := by
        rw [isMaximalInterval_iff]
        refine ⟨fun x hx => ?_, fun hpos hmem => ?_, fun _ hte => by simp at hte⟩
        · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.infinite_ts] at hx
          change p x = true
          by_cases hxb : x < bound
          · exact hspan x hx.1 hxb
          · rw [hconst x (not_lt.mp hxb), ite_eq_right_iff.mpr (fun h => absurd h hb_ne0), hpb]
        · rw [TimeInterval.infinite_ts] at hpos hmem
          change p (s - 1) = true at hmem
          rw [hleft hpos] at hmem
          cases hmem
      simp only [sweepPredicateLoop, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hinf_max, le_rfl⟩
      · rintro ⟨hmax, hts_le⟩
        have hdm := isDisjointMaximal_isMaximalInterval {t | p t = true}
        by_contra hne
        have hsep := (strictlySeparated_iff i (TimeInterval.infinite s)).mp
          ((isDisjointMaximal_iff _).mp hdm hmax hinf_max hne)
        rcases hsep with hsep | hsep
        · exact lt_irrefl (s : ℕ∞)
            (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hts_le) (lt_trans i.lt hsep))
        · exact not_top_lt hsep
  | cons t0 rest ih =>
    intro bound started hpw hge hchg
    rw [List.pairwise_cons] at hpw
    have hbt0 : bound ≤ t0 := hge t0 List.mem_cons_self
    have hconst_gap : ∀ t : ℕ, bound ≤ t → t < t0 →
        p t = (if bound = 0 then false else p (bound - 1)) := by
      refine const_of_no_change p fun u hu1 hu2 => ?_
      by_contra hne
      rcases List.mem_cons.mp (hchg u hu1 hne) with rfl | hr
      · omega
      · have := hpw.1 u hr; omega
    have hge_rest : ∀ r ∈ rest, t0 + 1 ≤ r := fun r hr => Nat.succ_le_of_lt (hpw.1 r hr)
    have hchg_rest : ∀ t : ℕ, t0 + 1 ≤ t →
        p t ≠ (if t = 0 then false else p (t - 1)) → t ∈ rest := by
      intro t ht hne
      rcases List.mem_cons.mp (hchg t (by omega) hne) with rfl | hr
      · omega
      · exact hr
    cases started with
    | none =>
      intro hfalse i
      have hgap_false : ∀ t : ℕ, bound ≤ t → t < t0 → p t = false := by
        intro t h1 h2
        rw [hconst_gap t h1 h2]
        rcases hfalse with rfl | hb
        · simp
        · cases bound with
          | zero => simp
          | succ b => simp [hb b rfl]
      simp only [sweepPredicateLoop]
      split_ifs with hpt0
      · have hleft0 : 0 < t0 → p (t0 - 1) = false := by
          intro hpos
          by_cases hbm : bound ≤ t0 - 1
          · exact hgap_false (t0 - 1) hbm (by omega)
          · cases bound with
            | zero => omega
            | succ b =>
              have hbe : t0 - 1 = b := by omega
              rcases hfalse with h0 | hb
              · omega
              · rw [hbe]; exact hb b rfl
        have hih := ih (t0 + 1) (some t0) hpw.2 hge_rest hchg_rest (Nat.lt_succ_self t0)
          (fun x hx1 hx2 => by
            have hxt : x = t0 := by omega
            rw [hxt]
            exact hpt0) hleft0 i
        rw [hih]
        constructor
        · rintro ⟨hmax, hle⟩; exact ⟨hmax, le_trans hbt0 hle⟩
        · rintro ⟨hmax, hle⟩
          refine ⟨hmax, ?_⟩
          by_contra hlt
          have ht := (isMaximalInterval_iff _ _).mp hmax |>.1 i.ts_mem_toHalfOpenSet
          change p i.ts = true at ht
          rw [hgap_false i.ts hle (not_le.mp hlt)] at ht
          cases ht
      · have hpt0_f : p t0 = false := Bool.eq_false_iff.mpr hpt0
        have hih := ih (t0 + 1) none hpw.2 hge_rest hchg_rest
          (Or.inr fun b hb => by
            have hbeq : b = t0 := by omega
            rw [hbeq]
            exact hpt0_f) i
        rw [hih]
        constructor
        · rintro ⟨hmax, hle⟩; exact ⟨hmax, by omega⟩
        · rintro ⟨hmax, hle⟩
          refine ⟨hmax, ?_⟩
          by_contra hlt
          have ht := (isMaximalInterval_iff _ _).mp hmax |>.1 i.ts_mem_toHalfOpenSet
          change p i.ts = true at ht
          by_cases heq : i.ts = t0
          · rw [heq, hpt0_f] at ht; cases ht
          · rw [hgap_false i.ts hle (by omega)] at ht; cases ht
    | some s =>
      intro hs_lt hspan hleft i
      have hgap_true : ∀ t : ℕ, bound ≤ t → t < t0 → p t = true := by
        intro t h1 h2
        rw [hconst_gap t h1 h2]
        have hb_ne0 : bound ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hb_ne0)]
        exact hspan (bound - 1) (by omega) (by omega)
      have hs_lt_t0 : s < t0 := lt_of_lt_of_le hs_lt hbt0
      simp only [sweepPredicateLoop]
      by_cases hpt0 : p t0 = true
      · simp only [hpt0, ↓reduceIte]
        exact ih (t0 + 1) (some s) hpw.2 hge_rest hchg_rest (by omega)
          (fun x hx1 hx2 => by
            by_cases hxb : x < bound
            · exact hspan x hx1 hxb
            · by_cases hxe : x = t0
              · exact hxe ▸ hpt0
              · exact hgap_true x (not_lt.mp hxb) (by omega))
          hleft i
      · have hpt0_f : p t0 = false := Bool.eq_false_iff.mpr hpt0
        simp only [hpt0_f, Bool.false_eq_true, ↓reduceIte, hs_lt_t0, dite_true]
        have hclosed_max :
            IsMaximalInterval {t | p t = true} (TimeInterval.finite s t0 hs_lt_t0) := by
          rw [isMaximalInterval_iff]
          refine ⟨fun x hx => ?_, fun hpos hmem => ?_, fun te' hte' hmem => ?_⟩
          · rw [TimeInterval.mem_toHalfOpenSet_iff, TimeInterval.finite_ts, TimeInterval.finite_te,
              ENat.natCast_lt_natCast] at hx
            change p x = true
            by_cases hxb : x < bound
            · exact hspan x hx.1 hxb
            · exact hgap_true x (not_lt.mp hxb) hx.2
          · rw [TimeInterval.finite_ts] at hpos hmem
            change p (s - 1) = true at hmem
            rw [hleft hpos] at hmem
            cases hmem
          · have hteq : te' = t0 := ENat.natCast_inj.mp hte'.symm
            change p te' = true at hmem
            rw [hteq, hpt0_f] at hmem
            cases hmem
        have hih := ih (t0 + 1) none hpw.2 hge_rest hchg_rest
          (Or.inr fun b hb => by
            have hbeq : b = t0 := by omega
            rw [hbeq]
            exact hpt0_f) i
        simp only [List.mem_cons, hih]
        constructor
        · rintro (rfl | ⟨hmax, hge⟩)
          · exact ⟨hclosed_max, le_rfl⟩
          · exact ⟨hmax, by omega⟩
        · rintro ⟨hmax, hts_le⟩
          by_cases heq : i.ts = s
          · left
            have hdm := isDisjointMaximal_isMaximalInterval {t | p t = true}
            by_contra hne
            have hsep := (strictlySeparated_iff i (TimeInterval.finite s t0 hs_lt_t0)).mp
              ((isDisjointMaximal_iff _).mp hdm hmax hclosed_max hne)
            rcases hsep with hsep | hsep
            · exact lt_irrefl (s : ℕ∞) (lt_trans (heq ▸ i.lt) hsep)
            · exact lt_irrefl (s : ℕ∞)
                (lt_trans (ENat.natCast_lt_natCast.mpr hs_lt_t0) (heq ▸ hsep))
          · right
            refine ⟨hmax, ?_⟩
            have hdm := isDisjointMaximal_isMaximalInterval {t | p t = true}
            have hne : i ≠ TimeInterval.finite s t0 hs_lt_t0 := by
              intro h; exact heq (congrArg TimeInterval.ts h)
            have hsep := (strictlySeparated_iff i (TimeInterval.finite s t0 hs_lt_t0)).mp
              ((isDisjointMaximal_iff _).mp hdm hmax hclosed_max hne)
            rcases hsep with hsep | hsep
            · exfalso
              exact lt_irrefl (s : ℕ∞)
                (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hts_le) (lt_trans i.lt hsep))
            · rw [TimeInterval.finite_te] at hsep
              exact Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hsep)

private lemma activeCount_change_mem_boundaryTimestamps (xs ys : List TimeInterval)
    (t : ℕ) (hchg : activeCount xs t ≠ (if t = 0 then 0 else activeCount xs (t - 1)) ∨
      activeCount ys t ≠ (if t = 0 then 0 else activeCount ys (t - 1))) :
    t ∈ boundaryTimestamps (xs ++ ys) := by
  rw [mem_boundaryTimestamps_iff]
  have hsplit : ∀ zs : List TimeInterval,
      activeCount zs t ≠ (if t = 0 then 0 else activeCount zs (t - 1)) →
      0 < countStarts zs t ∨ 0 < countEnds zs t := by
    intro zs hne
    cases t with
    | zero =>
      simp only [↓reduceIte, (activeCount_zero zs).1] at hne
      exact Or.inl (Nat.pos_of_ne_zero hne)
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hne
      have htel := activeCount_succ_add_ends zs m
      by_cases hs : countStarts zs (m + 1) = 0
      · exact Or.inr (by omega)
      · exact Or.inl (Nat.pos_of_ne_zero hs)
  have hcs : countStarts (xs ++ ys) t = countStarts xs t + countStarts ys t := by
    simp [countStarts, List.filter_append]
  have hce : countEnds (xs ++ ys) t = countEnds xs t + countEnds ys t := by
    simp [countEnds, List.filter_append]
  rcases hchg with hx | hy
  · rcases hsplit xs hx with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hsplit ys hy with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- **Full Correctness of Single-Scan Temporal Intersection (`tInterAlg`, Section 4.2.2)**. -/
theorem mem_tInterAlg_iff (xs ys : List TimeInterval) (i : TimeInterval) :
    i ∈ tInterAlg xs ys ↔
      i ∈ tInterSet {j : TimeInterval | j ∈ xs} {j : TimeInterval | j ∈ ys} := by
  let p : ℕ → Bool := fun t => decide (0 < activeCount xs t ∧ 0 < activeCount ys t)
  have hchg : ∀ t : ℕ, 0 ≤ t → p t ≠ (if t = 0 then false else p (t - 1)) →
      t ∈ boundaryTimestamps (xs ++ ys) := by
    intro t _ hne
    apply activeCount_change_mem_boundaryTimestamps xs ys t
    by_contra hsame
    push Not at hsame
    apply hne
    cases t with
    | zero => simp [p, hsame.1, hsame.2]
    | succ m => simp [p, hsame.1, hsame.2]
  have h := sweepPredicateLoop_correct p (boundaryTimestamps (xs ++ ys)) 0 none
    (boundaryTimestamps_pairwise_lt (xs ++ ys)) (fun _ _ => Nat.zero_le _) hchg (Or.inl rfl) i
  have hset : {t | p t = true} =
      pointsOf {j : TimeInterval | j ∈ xs} ∩ pointsOf {j : TimeInterval | j ∈ ys} := by
    ext t
    simp only [Set.mem_ofPred_eq, p, decide_eq_true_eq, Set.mem_inter_iff, activeCount_pos_iff]
  rw [tInterAlg, h, hset, mem_tInterSet_iff]
  simp

/-- **Full Correctness of Single-Scan Temporal Complement (`tDiffAlg`, Section 4.2.2)**. -/
theorem mem_tDiffAlg_iff (xs ys : List TimeInterval) (i : TimeInterval) :
    i ∈ tDiffAlg xs ys ↔
      i ∈ tDiffSet {j : TimeInterval | j ∈ xs} {j : TimeInterval | j ∈ ys} := by
  let p : ℕ → Bool := fun t => decide (0 < activeCount xs t ∧ activeCount ys t = 0)
  have hchg : ∀ t : ℕ, 0 ≤ t → p t ≠ (if t = 0 then false else p (t - 1)) →
      t ∈ boundaryTimestamps (xs ++ ys) := by
    intro t _ hne
    apply activeCount_change_mem_boundaryTimestamps xs ys t
    by_contra hsame
    push Not at hsame
    apply hne
    cases t with
    | zero => simp [p, hsame.1, hsame.2]
    | succ m => simp [p, hsame.1, hsame.2]
  have h := sweepPredicateLoop_correct p (boundaryTimestamps (xs ++ ys)) 0 none
    (boundaryTimestamps_pairwise_lt (xs ++ ys)) (fun _ _ => Nat.zero_le _) hchg (Or.inl rfl) i
  have hset : {t | p t = true} =
      pointsOf {j : TimeInterval | j ∈ xs} \ pointsOf {j : TimeInterval | j ∈ ys} := by
    ext t
    simp only [Set.mem_ofPred_eq, p, decide_eq_true_eq, Set.mem_sdiff, ← activeCount_pos_iff]
    omega
  rw [tDiffAlg, h, hset, mem_tDiffSet_iff]
  simp

end Papers.arxiv_2108_13365
