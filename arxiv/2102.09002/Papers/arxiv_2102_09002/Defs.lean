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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.HasLaw

/-!
# Core Definitions for Impartial Selection with Prior Information

Formalizes the foundational definitions from Section 2 (`\label{sec:prelim}`),
Section 3 (`\label{sec:constant}`), Section 4 (`\label{sec:apriori}`), and
Appendix A of Ioannis Caragiannis, George Christodoulou, and Nicos Protopapas,
*Impartial selection with prior information* (`arXiv:2102.09002`).

## Main definitions

- `NominationProfile`: a loopless directed graph (`Digraph V`) representing voter approvals.
- `OutVotes` / `InVotes`: outgoing and incoming edge slices for an individual agent.
- `inDegreeOn`, `inDegree`, `maxInDegree`: restricted in-degrees `d_j(S, x)`, full in-degree
  `d_j(x)`, and maximum in-degree `Δ(x)`.
- `SelectionMechanism`, `IsImpartial`, `RandomizedMechanism`, `IsRandomizedImpartial`:
  deterministic and randomized selection mechanisms and impartiality.
- `opinionPollMeasure`, `aprioriPopularityMeasure`, `uniformMeasure`: the three-tier hierarchy of
  voter-independent prior distributions over nomination profiles.
- `additiveApprox`, `expectedAdditiveApprox`: additive approximation loss.
- `constMech`: the constant mechanism selecting a preselected default node.
- `Beats`, `BeatsAll`, `avd`: the Approval Voting with Default (AVD) mechanism.

## Main results

- `constMech_isImpartial`, `avd_isImpartial`: impartiality of the constant and AVD mechanisms.
- `inDegree_default_le_inDegree_avd`, `expectedAdditiveApprox_avd_le_constMech`: AVD never yields
  lower in-degree than the constant mechanism with the same default node.
- `aprioriPopularityMeasure_eq_pi_inVotes`: the a priori popularity model factors equivalently over
  candidates' incoming-vote slices.
- `hasLaw_inDegreeOn_apriori`, `hasLaw_inDegree_apriori`, `iIndepFun_inDegree_apriori`:
  in-degrees follow independent binomial distributions `Bin(n, p_j)`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2102_09002

/-! ### Nomination profiles and in-degrees -/

/-- A nomination profile on a set of agents `V` is a loopless directed graph (`Digraph V`),
where `G.Adj i j` indicates that agent `i` nominates (approves) agent `j`. -/
@[ext]
structure NominationProfile (V : Type*) extends Digraph V where
  /-- Agents cannot nominate themselves. -/
  loopless : ∀ v : V, ¬ Adj v v

/-- The outgoing votes of a single agent `i`: a set of approved candidates excluding `i`. -/
@[ext]
structure OutVotes (V : Type*) (i : V) where
  /-- Whether voter `i` approves candidate `j`. -/
  approves : V → Prop
  /-- Voter `i` cannot approve themselves. -/
  not_self : ¬ approves i

/-- The incoming votes to a single candidate `j`: a set of nominating voters excluding `j`. -/
@[ext]
structure InVotes (V : Type*) (j : V) where
  /-- Whether voter `i` approves candidate `j`. -/
  approvedBy : V → Prop
  /-- Candidate `j` cannot approve themselves. -/
  not_self : ¬ approvedBy j

/-- Discrete measurable space on nomination profiles. -/
instance instMeasurableSpaceNominationProfile {V : Type*} :
    MeasurableSpace (NominationProfile V) := ⊤

/-- Nomination profiles carry the discrete measurable space. -/
instance instDiscreteMeasurableSpaceNominationProfile {V : Type*} :
    DiscreteMeasurableSpace (NominationProfile V) := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on outgoing vote slices. -/
instance instMeasurableSpaceOutVotes {V : Type*} {i : V} :
    MeasurableSpace (OutVotes V i) := ⊤

/-- Outgoing vote slices carry the discrete measurable space. -/
instance instDiscreteMeasurableSpaceOutVotes {V : Type*} {i : V} :
    DiscreteMeasurableSpace (OutVotes V i) := ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on incoming vote slices. -/
instance instMeasurableSpaceInVotes {V : Type*} {j : V} :
    MeasurableSpace (InVotes V j) := ⊤

/-- Incoming vote slices carry the discrete measurable space. -/
instance instDiscreteMeasurableSpaceInVotes {V : Type*} {j : V} :
    DiscreteMeasurableSpace (InVotes V j) := ⟨fun _ ↦ trivial⟩

/-- The outgoing votes of agent `i` in profile `G`. -/
def NominationProfile.outVotes {V : Type*} (G : NominationProfile V) (i : V) : OutVotes V i where
  approves j := G.Adj i j
  not_self := G.loopless i

/-- The incoming votes to candidate `j` in profile `G`. -/
def NominationProfile.inVotes {V : Type*} (G : NominationProfile V) (j : V) : InVotes V j where
  approvedBy i := G.Adj i j
  not_self := G.loopless j

/-- `G.outVotes i` approves `j` iff `G.Adj i j`. -/
@[simp]
theorem NominationProfile.outVotes_approves {V : Type*} (G : NominationProfile V) (i j : V) :
    (G.outVotes i).approves j ↔ G.Adj i j := Iff.rfl

/-- `G.inVotes j` is approved by `i` iff `G.Adj i j`. -/
@[simp]
theorem NominationProfile.inVotes_approvedBy {V : Type*} (G : NominationProfile V) (i j : V) :
    (G.inVotes j).approvedBy i ↔ G.Adj i j := Iff.rfl

/-- Equivalence between nomination profiles and tuples of outgoing vote slices `(x_i)_{i ∈ V}`. -/
def nominationProfileEquivOut {V : Type*} :
    NominationProfile V ≃ ∀ i : V, OutVotes V i where
  toFun G i := G.outVotes i
  invFun x :=
    { Adj := fun i j ↦ (x i).approves j
      loopless := fun i ↦ (x i).not_self }
  left_inv G := by ext i j; rfl
  right_inv x := by funext i; ext j; rfl

/-- Evaluation of `nominationProfileEquivOut`. -/
@[simp]
theorem nominationProfileEquivOut_apply {V : Type*} (G : NominationProfile V) (i : V) :
    nominationProfileEquivOut G i = G.outVotes i := by
  unfold nominationProfileEquivOut; rfl

/-- Adjacency of `nominationProfileEquivOut.symm x`. -/
@[simp]
theorem nominationProfileEquivOut_symm_adj {V : Type*} (x : ∀ i : V, OutVotes V i) (i j : V) :
    (nominationProfileEquivOut.symm x).Adj i j ↔ (x i).approves j := by
  unfold nominationProfileEquivOut; rfl

/-- Equivalence between nomination profiles and tuples of incoming vote slices. -/
def nominationProfileEquivIn {V : Type*} :
    NominationProfile V ≃ ∀ j : V, InVotes V j where
  toFun G j := G.inVotes j
  invFun y :=
    { Adj := fun i j ↦ (y j).approvedBy i
      loopless := fun j ↦ (y j).not_self }
  left_inv G := by ext i j; rfl
  right_inv y := by funext j; ext i; rfl

/-- Evaluation of `nominationProfileEquivIn`. -/
@[simp]
theorem nominationProfileEquivIn_apply {V : Type*} (G : NominationProfile V) (j : V) :
    nominationProfileEquivIn G j = G.inVotes j := by
  unfold nominationProfileEquivIn; rfl

/-- Adjacency of `nominationProfileEquivIn.symm y`. -/
@[simp]
theorem nominationProfileEquivIn_symm_adj {V : Type*} (y : ∀ j : V, InVotes V j) (i j : V) :
    (nominationProfileEquivIn.symm y).Adj i j ↔ (y j).approvedBy i := by
  unfold nominationProfileEquivIn; rfl

/-- Equivalence between `OutVotes V i` and Boolean indicators on `{j // j ≠ i}`. -/
noncomputable def outVotesEquivBool {V : Type*} (i : V) :
    OutVotes V i ≃ ({j : V // j ≠ i} → Bool) := by
  classical
  exact
    { toFun := fun x j ↦ decide (x.approves j.1)
      invFun := fun f ↦
        { approves := fun j ↦ ∃ h : j ≠ i, f ⟨j, h⟩ = true
          not_self := fun ⟨h, _⟩ ↦ h rfl }
      left_inv := fun x ↦ by
        ext j
        by_cases h : j = i
        · subst h
          simp [x.not_self]
        · simp [h]
      right_inv := fun f ↦ by
        funext ⟨j, hj⟩
        simp [hj] }

/-- Equivalence between `InVotes V j` and Boolean indicators on `{i // i ≠ j}`. -/
noncomputable def inVotesEquivBool {V : Type*} (j : V) :
    InVotes V j ≃ ({i : V // i ≠ j} → Bool) := by
  classical
  exact
    { toFun := fun y i ↦ decide (y.approvedBy i.1)
      invFun := fun f ↦
        { approvedBy := fun i ↦ ∃ h : i ≠ j, f ⟨i, h⟩ = true
          not_self := fun ⟨h, _⟩ ↦ h rfl }
      left_inv := fun y ↦ by
        ext i
        by_cases h : i = j
        · subst h
          simp [y.not_self]
        · simp [h]
      right_inv := fun f ↦ by
        funext ⟨i, hi⟩
        simp [hi] }

/-- Evaluation characterization for `outVotesEquivBool`. -/
theorem outVotesEquivBool_apply_eq_true {V : Type*} (i : V) (x : OutVotes V i)
    (j : {u : V // u ≠ i}) :
    outVotesEquivBool i x j = true ↔ x.approves j.1 := by
  classical
  unfold outVotesEquivBool
  simp

/-- Evaluation characterization for `inVotesEquivBool`. -/
theorem inVotesEquivBool_apply_eq_true {V : Type*} (j : V) (y : InVotes V j)
    (i : {u : V // u ≠ j}) :
    inVotesEquivBool j y i = true ↔ y.approvedBy i.1 := by
  classical
  unfold inVotesEquivBool
  simp

/-- Inverse characterization for `inVotesEquivBool`. -/
theorem inVotesEquivBool_symm_approvedBy {V : Type*} (j : V) (f : {u : V // u ≠ j} → Bool)
    (i : V) :
    ((inVotesEquivBool j).symm f).approvedBy i ↔ ∃ h : i ≠ j, f ⟨i, h⟩ = true := by
  classical
  unfold inVotesEquivBool
  rfl

/-- `Finite` instance on `OutVotes V i` for finite `V`. -/
instance instFiniteOutVotes {V : Type*} [Finite V] {i : V} : Finite (OutVotes V i) :=
  Finite.of_equiv ({j : V // j ≠ i} → Bool) (outVotesEquivBool i).symm

/-- `Finite` instance on `InVotes V j` for finite `V`. -/
instance instFiniteInVotes {V : Type*} [Finite V] {j : V} : Finite (InVotes V j) :=
  Finite.of_equiv ({i : V // i ≠ j} → Bool) (inVotesEquivBool j).symm

/-- `Finite` instance on `NominationProfile V` for finite `V`. -/
instance instFiniteNominationProfile {V : Type*} [Finite V] : Finite (NominationProfile V) :=
  Finite.of_equiv (∀ i : V, OutVotes V i) nominationProfileEquivOut.symm

/-- `Fintype` instance on `OutVotes V i` for finite `V` with decidable equality. -/
noncomputable instance instFintypeOutVotes {V : Type*} [Fintype V] [DecidableEq V] {i : V} :
    Fintype (OutVotes V i) :=
  Fintype.ofEquiv ({j : V // j ≠ i} → Bool) (outVotesEquivBool i).symm

/-- `Fintype` instance on `InVotes V j` for finite `V` with decidable equality. -/
noncomputable instance instFintypeInVotes {V : Type*} [Fintype V] [DecidableEq V] {j : V} :
    Fintype (InVotes V j) :=
  Fintype.ofEquiv ({i : V // i ≠ j} → Bool) (inVotesEquivBool j).symm

/-- `Fintype` instance on `NominationProfile V` for finite `V` with decidable equality. -/
noncomputable instance instFintypeNominationProfile {V : Type*} [Fintype V] [DecidableEq V] :
    Fintype (NominationProfile V) :=
  Fintype.ofEquiv (∀ i : V, OutVotes V i) nominationProfileEquivOut.symm

/-- Replacing agent `i`'s outgoing votes in `G` by `x'`, corresponding to `(x'_i, x_{-i})`. -/
def NominationProfile.updateVotes {V : Type*} [DecidableEq V]
    (G : NominationProfile V) (i : V) (x' : OutVotes V i) : NominationProfile V where
  Adj u v := if u = i then x'.approves v else G.Adj u v
  loopless u := by
    by_cases h : u = i
    · subst h; simpa using x'.not_self
    · simpa [h] using G.loopless u

/-- Updating voter `i`'s votes does not alter outgoing edges of any `u ≠ i`. -/
theorem NominationProfile.updateVotes_adj_of_ne {V : Type*} [DecidableEq V]
    (G : NominationProfile V) (i : V) (x' : OutVotes V i) {u v : V} (hu : u ≠ i) :
    (G.updateVotes i x').Adj u v ↔ G.Adj u v := by
  simp [NominationProfile.updateVotes, hu]

/-- Updating voter `i`'s votes sets `i`'s outgoing edges to `x'`. -/
theorem NominationProfile.updateVotes_adj_self {V : Type*} [DecidableEq V]
    (G : NominationProfile V) (i : V) (x' : OutVotes V i) (v : V) :
    (G.updateVotes i x').Adj i v ↔ x'.approves v := by
  simp [NominationProfile.updateVotes]

/-- The restricted in-degree `d_j(S, x) = |{i ∈ S : (i, j) ∈ E}|` of candidate `j`
counting only votes from agents in `S`. -/
noncomputable def inDegreeOn {V : Type*} (G : NominationProfile V) (S : Finset V) (j : V) : ℕ := by
  classical exact (S.filter fun i ↦ G.Adj i j).card

/-- The full in-degree `d_j(x) = d_j(N \ {j}, x)` of candidate `j` in profile `G`
(coinciding with `inDegreeOn G Finset.univ j` since profiles are loopless). -/
noncomputable def inDegree {V : Type*} [Fintype V] (G : NominationProfile V) (j : V) : ℕ :=
  inDegreeOn G Finset.univ j

/-- Restricted in-degree as the cardinality of the filtered voter set under any decidable
instance on `G.Adj · j`. -/
theorem inDegreeOn_eq_card_filter {V : Type*} (G : NominationProfile V) (S : Finset V) (j : V)
    [DecidablePred fun i ↦ G.Adj i j] :
    inDegreeOn G S j = (S.filter fun i ↦ G.Adj i j).card := by
  classical
  unfold inDegreeOn
  congr 1
  exact Finset.filter_congr_decidable S _ _

/-- Restricting to `Finset.univ` recovers the full in-degree `inDegree G j`. -/
theorem inDegreeOn_univ {V : Type*} [Fintype V] (G : NominationProfile V) (j : V) :
    inDegreeOn G Finset.univ j = inDegree G j := by
  unfold inDegree; rfl

/-- Full in-degree as the cardinality of `{i | G.Adj i j}` under any decidable instance. -/
theorem inDegree_eq_card_filter {V : Type*} [Fintype V] (G : NominationProfile V) (j : V)
    [DecidablePred fun i ↦ G.Adj i j] :
    inDegree G j = (Finset.univ.filter fun i ↦ G.Adj i j).card := by
  rw [← inDegreeOn_univ, inDegreeOn_eq_card_filter]

/-- Restricted in-degree is monotone in the voter set `S`. -/
theorem inDegreeOn_mono {V : Type*} (G : NominationProfile V) {S T : Finset V}
    (hST : S ⊆ T) (j : V) : inDegreeOn G S j ≤ inDegreeOn G T j := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- Restricted in-degree is bounded by `S.card`. -/
theorem inDegreeOn_le_card {V : Type*} (G : NominationProfile V) (S : Finset V) (j : V) :
    inDegreeOn G S j ≤ S.card := by
  classical
  exact Finset.card_filter_le S _

/-- Removing one voter from `S` reduces `inDegreeOn` by at most `1`. -/
theorem inDegreeOn_le_inDegreeOn_erase_add_one {V : Type*} [DecidableEq V]
    (G : NominationProfile V) (S : Finset V) (u j : V) :
    inDegreeOn G S j ≤ inDegreeOn G (S.erase u) j + 1 := by
  classical
  unfold inDegreeOn
  have hsub :
      (S.filter fun i ↦ G.Adj i j) ⊆ insert u ((S.erase u).filter fun i ↦ G.Adj i j) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    by_cases hxu : x = u
    · subst hxu; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxu, hx.1⟩, hx.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Removing a self-loop candidate `j` from `S` leaves `inDegreeOn G S j` unchanged. -/
theorem inDegreeOn_erase_self {V : Type*} [DecidableEq V]
    (G : NominationProfile V) (S : Finset V) (j : V) :
    inDegreeOn G (S.erase j) j = inDegreeOn G S j := by
  classical
  unfold inDegreeOn
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase]
  refine ⟨fun ⟨⟨_, hi⟩, hadj⟩ ↦ ⟨hi, hadj⟩, fun ⟨hi, hadj⟩ ↦ ⟨⟨?_, hi⟩, hadj⟩⟩
  rintro rfl
  exact G.loopless i hadj

/-- Full in-degree equals `inDegreeOn G (Finset.univ.erase j) j`, matching `d_j(N_j, x)`. -/
theorem inDegree_eq_inDegreeOn_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : NominationProfile V) (j : V) :
    inDegree G j = inDegreeOn G (Finset.univ.erase j) j :=
  (inDegreeOn_erase_self G Finset.univ j).symm

/-- `inDegreeOn G S j` is bounded above by `inDegree G j`. -/
theorem inDegreeOn_le_inDegree {V : Type*} [Fintype V]
    (G : NominationProfile V) (S : Finset V) (j : V) :
    inDegreeOn G S j ≤ inDegree G j :=
  inDegreeOn_mono G (Finset.subset_univ S) j

/-- Every node has in-degree at most `|V| - 1`. -/
theorem inDegree_le_card_sub_one {V : Type*} [Fintype V] (G : NominationProfile V) (j : V) :
    inDegree G j ≤ Fintype.card V - 1 := by
  classical
  calc inDegree G j
      = inDegreeOn G (Finset.univ.erase j) j := inDegree_eq_inDegreeOn_erase G j
    _ ≤ (Finset.univ.erase j).card := inDegreeOn_le_card G _ j
    _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]

/-- If two profiles agree on all voters in `S`, their restricted in-degrees on `S` coincide. -/
theorem inDegreeOn_congr {V : Type*} {G G' : NominationProfile V} {S : Finset V} {j : V}
    (h : ∀ u ∈ S, G.Adj u j ↔ G'.Adj u j) :
    inDegreeOn G S j = inDegreeOn G' S j := by
  classical
  unfold inDegreeOn
  congr 1
  exact Finset.filter_congr h

/-- Real-valued `0`/`1` indicator of the directed edge `(i, j)` in profile `G`. -/
noncomputable def edgeIndicator {V : Type*} (G : NominationProfile V) (i j : V) : ℝ := by
  classical exact if G.Adj i j then 1 else 0

/-- `edgeIndicator G i j` lies in `[0, 1]`. -/
theorem edgeIndicator_mem_Icc {V : Type*} (G : NominationProfile V) (i j : V) :
    edgeIndicator G i j ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold edgeIndicator
  split_ifs <;> norm_num

/-- Real-valued restricted in-degree as a sum of `0`/`1` edge indicators. -/
theorem inDegreeOn_cast_eq_sum {V : Type*} (G : NominationProfile V) (S : Finset V) (j : V) :
    (inDegreeOn G S j : ℝ) = ∑ i ∈ S, edgeIndicator G i j := by
  classical
  unfold inDegreeOn edgeIndicator
  simp [Finset.sum_boole]

/-- The maximum in-degree `Δ(x) = max_{j ∈ V} d_j(x)` of a nomination profile on nonempty `V`. -/
noncomputable def maxInDegree {V : Type*} [Fintype V] [Nonempty V] (G : NominationProfile V) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (inDegree G)

/-- Every agent's in-degree is at most the maximum in-degree. -/
theorem inDegree_le_maxInDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : NominationProfile V) (j : V) :
    inDegree G j ≤ maxInDegree G :=
  Finset.le_sup' (inDegree G) (Finset.mem_univ j)

/-- Some agent achieves the maximum in-degree `Δ(x)`. -/
theorem exists_inDegree_eq_maxInDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : NominationProfile V) :
    ∃ j : V, inDegree G j = maxInDegree G := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (inDegree G)
  exact ⟨j, hj.symm⟩

/-- `maxInDegree G ≤ m` iff every agent has in-degree at most `m`. -/
theorem maxInDegree_le_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : NominationProfile V) (m : ℕ) :
    maxInDegree G ≤ m ↔ ∀ j : V, inDegree G j ≤ m := by
  simp [maxInDegree]

/-- Maximum in-degree is at most `|V| - 1`. -/
theorem maxInDegree_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    (G : NominationProfile V) :
    maxInDegree G ≤ Fintype.card V - 1 :=
  (maxInDegree_le_iff G _).mpr (inDegree_le_card_sub_one G)

/-! ### Selection mechanisms, impartiality, constant mechanism, and AVD -/

/-- A deterministic selection mechanism maps every nomination profile to a single winning agent. -/
abbrev SelectionMechanism (V : Type*) := NominationProfile V → V

/-- A deterministic selection mechanism is impartial if no agent can change whether they win by
altering their own outgoing edges (`main.tex`, Section 2). -/
def IsImpartial {V : Type*} (f : SelectionMechanism V) : Prop :=
  ∀ (i : V) (G G' : NominationProfile V),
    (∀ u v, u ≠ i → (G.Adj u v ↔ G'.Adj u v)) → (f G = i ↔ f G' = i)

/-- Equivalence between `IsImpartial` and invariance under `updateVotes`. -/
theorem isImpartial_iff_updateVotes {V : Type*} [DecidableEq V] (f : SelectionMechanism V) :
    IsImpartial f ↔
      ∀ (i : V) (G : NominationProfile V) (x' : OutVotes V i),
        f G = i ↔ f (G.updateVotes i x') = i := by
  constructor
  · intro hf i G x'
    exact hf i G (G.updateVotes i x') (fun u v hu ↦ (G.updateVotes_adj_of_ne i x' hu).symm)
  · intro hf i G G' hagree
    have hG' : G' = G.updateVotes i (G'.outVotes i) := by
      ext u v
      by_cases hu : u = i
      · subst hu; simp [NominationProfile.updateVotes, NominationProfile.outVotes]
      · simp [NominationProfile.updateVotes, hu, hagree u v hu]
    rw [hG']
    exact hf i G (G'.outVotes i)

/-- A randomized selection mechanism (possibly returning `none`, i.e., no winner, as allowed in
Appendix A of `main.tex`). -/
abbrev RandomizedMechanism (V : Type*) := NominationProfile V → PMF (Option V)

/-- A randomized selection mechanism is impartial if each agent's winning probability does not
depend on their outgoing edges. -/
def IsRandomizedImpartial {V : Type*} (f : RandomizedMechanism V) : Prop :=
  ∀ (i : V) (G G' : NominationProfile V),
    (∀ u v, u ≠ i → (G.Adj u v ↔ G'.Adj u v)) → f G (some i) = f G' (some i)

/-- Elimination lemma for `IsRandomizedImpartial`: if profiles `G` and `G'` agree on all outgoing
votes except possibly those of `i`, then `i` wins with equal probability in `G` and `G'`. -/
theorem IsRandomizedImpartial.eq_of_agree {V : Type*} {f : RandomizedMechanism V}
    (hf : IsRandomizedImpartial f) (i : V) {G G' : NominationProfile V}
    (h : ∀ u v, u ≠ i → (G.Adj u v ↔ G'.Adj u v)) :
    f G (some i) = f G' (some i) := by
  exact hf i G G' h

/-- Embedding of a deterministic selection mechanism into randomized mechanisms. -/
noncomputable def SelectionMechanism.toRandomized {V : Type*} (f : SelectionMechanism V) :
    RandomizedMechanism V :=
  fun G ↦ PMF.pure (some (f G))

/-- The randomized embedding of a deterministic mechanism `f` assigns probability `1` to
`some (f G)` and `0` to every other candidate `some v`. -/
theorem SelectionMechanism.toRandomized_apply_some {V : Type*} [DecidableEq V]
    (f : SelectionMechanism V) (G : NominationProfile V) (v : V) :
    f.toRandomized G (some v) = if v = f G then 1 else 0 := by
  classical
  unfold SelectionMechanism.toRandomized
  rw [PMF.pure_apply]
  by_cases hv : v = f G
  · subst hv; simp
  · have hne : (some v : Option V) ≠ some (f G) := fun h ↦ hv (Option.some.inj h)
    simp [hv, hne]

/-- A deterministic mechanism is impartial iff its randomized embedding is impartial. -/
theorem isImpartial_iff_toRandomized {V : Type*} (f : SelectionMechanism V) :
    IsImpartial f ↔ IsRandomizedImpartial f.toRandomized := by
  classical
  constructor
  · intro hf i G G' hagree
    simp only [SelectionMechanism.toRandomized, PMF.pure_apply]
    by_cases h : f G = i
    · have h' : f G' = i := (hf i G G' hagree).mp h
      simp [h, h']
    · have h' : f G' ≠ i := fun heq ↦ h ((hf i G G' hagree).mpr heq)
      simp [Ne.symm h, Ne.symm h']
  · intro hf i G G' hagree
    have h := hf i G G' hagree
    simp only [SelectionMechanism.toRandomized, PMF.pure_apply] at h
    constructor <;> intro hi
    · by_contra hne
      simp [hi, Ne.symm hne] at h
    · by_contra hne
      simp [hi, Ne.symm hne] at h

/-- The additive approximation `Δ(x) - d_{f(x)}(x)` of a deterministic mechanism `f` on `G`. -/
noncomputable def additiveApprox {V : Type*} [Fintype V] [Nonempty V]
    (f : SelectionMechanism V) (G : NominationProfile V) : ℕ :=
  maxInDegree G - inDegree G (f G)

/-- Semantic formula for `additiveApprox`. -/
theorem additiveApprox_eq_sub {V : Type*} [Fintype V] [Nonempty V]
    (f : SelectionMechanism V) (G : NominationProfile V) :
    additiveApprox f G = maxInDegree G - inDegree G (f G) := by
  unfold additiveApprox; rfl

/-- The additive approximation on any profile is at most the maximum in-degree. -/
theorem additiveApprox_le_maxInDegree {V : Type*} [Fintype V] [Nonempty V]
    (f : SelectionMechanism V) (G : NominationProfile V) :
    additiveApprox f G ≤ maxInDegree G := by
  rw [additiveApprox_eq_sub]; exact Nat.sub_le _ _

/-- Expected additive approximation `E_{x ~ P}[Δ(x) - d_{f(x)}(x)]`. -/
noncomputable def expectedAdditiveApprox {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) (f : SelectionMechanism V) : ℝ :=
  ∫ G, (additiveApprox f G : ℝ) ∂P

/-- Integral characterization of `expectedAdditiveApprox`. -/
theorem expectedAdditiveApprox_eq_integral {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) (f : SelectionMechanism V) :
    expectedAdditiveApprox P f = ∫ G, (additiveApprox f G : ℝ) ∂P := by
  unfold expectedAdditiveApprox; rfl

/-- `expectedAdditiveApprox` is always nonnegative. -/
theorem expectedAdditiveApprox_nonneg {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) (f : SelectionMechanism V) :
    0 ≤ expectedAdditiveApprox P f :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Linearity decomposition `E[Δ(x) - d_{f(x)}(x)] = E[Δ(x)] - E[d_{f(x)}(x)]`. -/
theorem expectedAdditiveApprox_eq_sub {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) [IsFiniteMeasure P] (f : SelectionMechanism V) :
    expectedAdditiveApprox P f =
      (∫ G, (maxInDegree G : ℝ) ∂P) - (∫ G, (inDegree G (f G) : ℝ) ∂P) := by
  have hcast : ∀ G : NominationProfile V,
      (additiveApprox f G : ℝ) = (maxInDegree G : ℝ) - (inDegree G (f G) : ℝ) := fun G ↦ by
    unfold additiveApprox
    rw [Nat.cast_sub (inDegree_le_maxInDegree G (f G))]
  simp_rw [expectedAdditiveApprox, hcast]
  exact integral_sub Integrable.of_finite Integrable.of_finite

/-- The constant mechanism that ignores all votes and always selects a preselected node `t`. -/
def constMech {V : Type*} (t : V) : SelectionMechanism V := fun _ ↦ t

/-- Evaluation of the constant mechanism. -/
theorem constMech_apply {V : Type*} (t : V) (G : NominationProfile V) :
    constMech t G = t := by
  unfold constMech; rfl

/-- The constant mechanism is impartial. -/
theorem constMech_isImpartial {V : Type*} (t : V) : IsImpartial (constMech t) :=
  fun _ _ _ _ ↦ Iff.rfl

/-- Agent `a` beats agent `b` under AVD with default node `t` in profile `G` iff
`d_a(N \ {a, b, t}, G) > d_b(N \ {a, b, t}, G)`. This unifies the non-default vs non-default
case (`N_{a,b,t}`) and the default vs non-default case (`N_{k,t}`) from Section 4 of `main.tex`. -/
def Beats {V : Type*} [Fintype V] (t : V) (G : NominationProfile V) (a b : V) : Prop := by
  classical exact inDegreeOn G (Finset.univ \ {a, b, t}) b <
    inDegreeOn G (Finset.univ \ {a, b, t}) a

/-- Characterization of `Beats` with explicit `DecidableEq`. -/
theorem beats_iff {V : Type*} [Fintype V] [DecidableEq V]
    (t : V) (G : NominationProfile V) (a b : V) :
    Beats t G a b ↔
      inDegreeOn G (Finset.univ \ {a, b, t}) b < inDegreeOn G (Finset.univ \ {a, b, t}) a := by
  classical
  unfold Beats
  congr!

/-- `Beats t G` is asymmetric: if `a` beats `b`, then `b` does not beat `a`. -/
theorem beats_asymm {V : Type*} [Fintype V] {t : V} {G : NominationProfile V} {a b : V}
    (h : Beats t G a b) : ¬ Beats t G b a := by
  classical
  rw [beats_iff] at h ⊢
  have hset : (Finset.univ \ ({b, a, t} : Finset V)) = Finset.univ \ ({a, b, t} : Finset V) := by
    ext x; simp [or_comm, or_left_comm]
  rw [hset]
  exact not_lt.mpr (le_of_lt h)

/-- Agent `w` beats every other agent in profile `G` under default `t`. -/
def BeatsAll {V : Type*} [Fintype V] (t : V) (G : NominationProfile V) (w : V) : Prop :=
  ∀ v : V, v ≠ w → Beats t G w v

/-- Semantic characterization of `BeatsAll`. -/
theorem beatsAll_iff {V : Type*} [Fintype V] (t : V) (G : NominationProfile V) (w : V) :
    BeatsAll t G w ↔ ∀ v : V, v ≠ w → Beats t G w v := by
  unfold BeatsAll; rfl

/-- At most one agent can beat every other agent. -/
theorem beatsAll_unique {V : Type*} [Fintype V] {t : V} {G : NominationProfile V} {w₁ w₂ : V}
    (h₁ : BeatsAll t G w₁) (h₂ : BeatsAll t G w₂) : w₁ = w₂ := by
  by_contra hne
  exact beats_asymm (h₁ w₂ (Ne.symm hne)) (h₂ w₁ hne)

/-- The Approval Voting with Default (AVD) mechanism (`main.tex`, Section 4):
returns the unique agent that beats every other agent, or the default node `t` if none exists. -/
noncomputable def avd {V : Type*} [Fintype V] (t : V) : SelectionMechanism V := fun G ↦ by
  classical exact if h : ∃ w : V, BeatsAll t G w then h.choose else t

/-- If `w` beats every other agent, AVD selects `w`. -/
theorem avd_eq_of_beatsAll {V : Type*} [Fintype V] {t : V} {G : NominationProfile V} {w : V}
    (hw : BeatsAll t G w) : avd t G = w := by
  classical
  unfold avd
  have hex : ∃ u : V, BeatsAll t G u := ⟨w, hw⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact beatsAll_unique hex.choose_spec hw

/-- If no agent beats every other agent, AVD returns the default node `t`. -/
theorem avd_eq_default_of_not_exists_beatsAll {V : Type*} [Fintype V]
    {t : V} {G : NominationProfile V} (h : ¬ ∃ w : V, BeatsAll t G w) : avd t G = t := by
  classical
  unfold avd
  exact dite_eq_right_of_eq_false (eq_false h)

/-- If AVD returns a non-default node `w ≠ t`, then `w` beats every other node. -/
theorem beatsAll_of_avd_eq_of_ne {V : Type*} [Fintype V] {t : V} {G : NominationProfile V} {w : V}
    (hne : w ≠ t) (hw : avd t G = w) : BeatsAll t G w := by
  by_cases hex : ∃ u : V, BeatsAll t G u
  · obtain ⟨u, hu⟩ := hex
    have hwu : u = w := (avd_eq_of_beatsAll hu).symm.trans hw
    rwa [← hwu]
  · exfalso
    exact hne (hw.symm.trans (avd_eq_default_of_not_exists_beatsAll hex))

/-- Whether `a` beats `b` under default `t` is invariant under altering outgoing edges of any node
in `{a, b, t}`. -/
theorem beats_congr_of_mem {V : Type*} [Fintype V] {t a b i : V}
    {G G' : NominationProfile V} (hi : i = a ∨ i = b ∨ i = t)
    (hagree : ∀ u v, u ≠ i → (G.Adj u v ↔ G'.Adj u v)) :
    Beats t G a b ↔ Beats t G' a b := by
  classical
  have hS : ∀ u ∈ (Finset.univ \ ({a, b, t} : Finset V)), u ≠ i := by
    intro u hu hui
    subst hui
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    rcases hi with rfl | rfl | rfl
    · exact hu.2.1 rfl
    · exact hu.2.2.1 rfl
    · exact hu.2.2.2 rfl
  rw [beats_iff, beats_iff]
  rw [inDegreeOn_congr (fun u hu ↦ hagree u b (hS u hu)),
      inDegreeOn_congr (fun u hu ↦ hagree u a (hS u hu))]

/-- The AVD mechanism is impartial (`main.tex`, Section 4). -/
theorem avd_isImpartial {V : Type*} [Fintype V] (t : V) : IsImpartial (avd t) := by
  intro i G G' hagree
  by_cases hit : i = t
  · subst hit
    have hbeats : ∀ a b, Beats i G a b ↔ Beats i G' a b := fun a b ↦
      beats_congr_of_mem (Or.inr (Or.inr rfl)) hagree
    have hba : ∀ w, BeatsAll i G w ↔ BeatsAll i G' w := fun w ↦
      forall₂_congr fun v _ ↦ hbeats w v
    constructor <;> intro hwin
    · by_cases hex : ∃ w, BeatsAll i G' w
      · obtain ⟨w, hw⟩ := hex
        have hwG : BeatsAll i G w := (hba w).mpr hw
        have hwi : w = i := (avd_eq_of_beatsAll hwG).symm.trans hwin
        subst hwi
        exact avd_eq_of_beatsAll hw
      · exact avd_eq_default_of_not_exists_beatsAll hex
    · by_cases hex : ∃ w, BeatsAll i G w
      · obtain ⟨w, hw⟩ := hex
        have hwG' : BeatsAll i G' w := (hba w).mp hw
        have hwi : w = i := (avd_eq_of_beatsAll hwG').symm.trans hwin
        subst hwi
        exact avd_eq_of_beatsAll hw
      · exact avd_eq_default_of_not_exists_beatsAll hex
  · have hba : BeatsAll t G i ↔ BeatsAll t G' i :=
      forall₂_congr fun v _ ↦ beats_congr_of_mem (Or.inl rfl) hagree
    constructor <;> intro hwin
    · exact avd_eq_of_beatsAll (hba.mp (beatsAll_of_avd_eq_of_ne hit hwin))
    · exact avd_eq_of_beatsAll (hba.mpr (beatsAll_of_avd_eq_of_ne hit hwin))

/-- The in-degree of the AVD winner is never lower than the in-degree of the default node `t`
(`main.tex`, Section 4). -/
theorem inDegree_default_le_inDegree_avd {V : Type*} [Fintype V] (t : V)
    (G : NominationProfile V) :
    inDegree G t ≤ inDegree G (avd t G) := by
  classical
  by_cases hwt : avd t G = t
  · rw [hwt]
  · have hw : BeatsAll t G (avd t G) := beatsAll_of_avd_eq_of_ne hwt rfl
    have hbeat : Beats t G (avd t G) t := hw t (Ne.symm hwt)
    rw [beats_iff] at hbeat
    have hset : (Finset.univ \ ({avd t G, t, t} : Finset V)) =
        (Finset.univ.erase t).erase (avd t G) := by
      ext u; simp [and_comm]
    rw [hset] at hbeat
    have h1 : inDegree G t ≤ inDegreeOn G ((Finset.univ.erase t).erase (avd t G)) t + 1 := by
      rw [inDegree_eq_inDegreeOn_erase]
      exact inDegreeOn_le_inDegreeOn_erase_add_one G (Finset.univ.erase t) (avd t G) t
    have h2 : inDegreeOn G ((Finset.univ.erase t).erase (avd t G)) (avd t G) ≤
        inDegree G (avd t G) :=
      inDegreeOn_le_inDegree G _ (avd t G)
    omega

/-- AVD with default node `t` has expected additive approximation at most that of the constant
mechanism with default node `t` (`main.tex`, Section 4). -/
theorem expectedAdditiveApprox_avd_le_constMech {V : Type*} [Fintype V] [Nonempty V]
    (P : Measure (NominationProfile V)) [IsFiniteMeasure P] (t : V) :
    expectedAdditiveApprox P (avd t) ≤ expectedAdditiveApprox P (constMech t) := by
  unfold expectedAdditiveApprox
  refine integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_
  have hle : inDegree G t ≤ inDegree G (avd t G) := inDegree_default_le_inDegree_avd t G
  exact Nat.cast_le.mpr (Nat.sub_le_sub_left hle (maxInDegree G))

/-! ### Prior distribution hierarchy: opinion poll, a priori popularity, uniform -/

/-- Helper: transporting `iIndepFun` across a measurable bijection on discrete spaces. -/
private theorem iIndepFun_map_equiv {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω']
    [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : Ω ≃ Ω') {X : ∀ i, Ω' → β i}
    (hX : iIndepFun (fun i ω ↦ X i (e ω)) μ) :
    iIndepFun X (μ.map e) := by
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro S s hs
  have hpre : e ⁻¹' (⋂ i ∈ S, X i ⁻¹' s i) = ⋂ i ∈ S, (fun ω ↦ X i (e ω)) ⁻¹' s i := by
    ext x; simp
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete), hpre, hX S hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)]
  rfl

/-- The opinion poll prior distribution `P = ∏_{i ∈ V} P_i` over nomination profiles
(`main.tex`, Section 2), where each voter `i` independently draws their outgoing vote set from
`P_i`. -/
noncomputable def opinionPollMeasure {V : Type*} [Fintype V]
    (P : ∀ i : V, Measure (OutVotes V i)) : Measure (NominationProfile V) :=
  (Measure.pi P).map nominationProfileEquivOut.symm

/-- `opinionPollMeasure` is a probability measure whenever each voter's distribution is. -/
instance instIsProbabilityMeasureOpinionPoll {V : Type*} [Fintype V]
    (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (opinionPollMeasure P) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Singleton probability under `opinionPollMeasure` factors over voters. -/
theorem opinionPollMeasure_singleton {V : Type*} [Fintype V]
    (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, SigmaFinite (P i)] (G : NominationProfile V) :
    opinionPollMeasure P {G} = ∏ i : V, P i {G.outVotes i} := by
  rw [opinionPollMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton G)]
  have hpre : nominationProfileEquivOut.symm ⁻¹' {G} = {fun i ↦ G.outVotes i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; exact (nominationProfileEquivOut.apply_symm_apply x).symm,
           fun h ↦ by rw [h]; exact nominationProfileEquivOut.symm_apply_apply G⟩
  rw [hpre, Measure.pi_singleton]

/-- Real singleton probability under `opinionPollMeasure`. -/
theorem opinionPollMeasure_real_singleton {V : Type*} [Fintype V]
    (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, IsProbabilityMeasure (P i)]
    (G : NominationProfile V) :
    (opinionPollMeasure P).real {G} = ∏ i : V, (P i).real {G.outVotes i} := by
  simp only [measureReal_def, opinionPollMeasure_singleton, ENNReal.toReal_prod]

/-- Under an opinion poll prior, distinct voters' outgoing vote sets are mutually independent. -/
theorem iIndepFun_outVotes_opinionPoll {V : Type*} [Fintype V]
    (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, IsProbabilityMeasure (P i)] :
    iIndepFun (fun i (G : NominationProfile V) ↦ G.outVotes i) (opinionPollMeasure P) := by
  have hpi : iIndepFun (fun i (x : ∀ u : V, OutVotes V u) ↦ x i) (Measure.pi P) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [opinionPollMeasure]
  refine iIndepFun_map_equiv nominationProfileEquivOut.symm ?_
  have heq : (fun i (x : ∀ u : V, OutVotes V u) ↦
      (nominationProfileEquivOut.symm x).outVotes i) = fun i x ↦ x i := by
    funext i x
    ext j
    simp
  rw [heq]
  exact hpi

/-- For any fixed candidate `j`, the incoming `0`/`1` vote indicators from distinct voters are
mutually independent under any opinion poll prior. -/
theorem iIndepFun_inEdgeIndicator_opinionPoll {V : Type*} [Fintype V]
    (P : ∀ i : V, Measure (OutVotes V i)) [∀ i, IsProbabilityMeasure (P i)] (j : V) :
    iIndepFun (fun i (G : NominationProfile V) ↦ edgeIndicator G i j) (opinionPollMeasure P) := by
  classical
  have hcomp : iIndepFun (fun i ↦ (fun x : OutVotes V i ↦ if x.approves j then (1 : ℝ) else 0) ∘
      fun G : NominationProfile V ↦ G.outVotes i) (opinionPollMeasure P) :=
    (iIndepFun_outVotes_opinionPoll P).comp
      (fun i (x : OutVotes V i) ↦ if x.approves j then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete)
  convert hcomp using 2 with i
  funext G
  unfold edgeIndicator
  by_cases h : G.Adj i j <;> simp [h]

/-- Voter `i`'s outgoing edge distribution in the a priori popularity model with popularities `p`:
each candidate `j ≠ i` is independently approved with probability `p j`. -/
noncomputable def aprioriVoterMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (i : V) : Measure (OutVotes V i) :=
  (Measure.pi fun j : {u : V // u ≠ i} ↦ bernoulliMeasure (X := Bool) true false (p j.1)).map
    (outVotesEquivBool i).symm

/-- `aprioriVoterMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAprioriVoter {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (i : V) : IsProbabilityMeasure (aprioriVoterMeasure p i) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Candidate `j`'s incoming edge distribution in the a priori popularity model:
each voter `i ≠ j` independently approves `j` with probability `p j`. -/
noncomputable def aprioriCandidateMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) : Measure (InVotes V j) :=
  (Measure.pi fun _ : {u : V // u ≠ j} ↦ bernoulliMeasure (X := Bool) true false (p j)).map
    (inVotesEquivBool j).symm

/-- `aprioriCandidateMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAprioriCandidate {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) : IsProbabilityMeasure (aprioriCandidateMeasure p j) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- The a priori popularity prior distribution (`main.tex`, Section 2):
the special case of the opinion poll model where edge `(i, j)` (`i ≠ j`) exists with probability
`p j`, independently of all other edges. -/
noncomputable def aprioriPopularityMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) : Measure (NominationProfile V) :=
  opinionPollMeasure (aprioriVoterMeasure p)

/-- The a priori popularity measure is a special case of `opinionPollMeasure`. -/
theorem aprioriPopularityMeasure_eq_opinionPoll {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) :
    aprioriPopularityMeasure p = opinionPollMeasure (aprioriVoterMeasure p) := by
  unfold aprioriPopularityMeasure; rfl

/-- `aprioriPopularityMeasure` is a probability measure. -/
instance instIsProbabilityMeasureApriori {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) : IsProbabilityMeasure (aprioriPopularityMeasure p) := by
  unfold aprioriPopularityMeasure; infer_instance

/-- The uniform prior distribution (`main.tex`, Section 2): the special case of a priori
popularity with constant popularity `p_j = p` for every agent `j`. -/
noncomputable def uniformMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : I) : Measure (NominationProfile V) :=
  aprioriPopularityMeasure (fun _ : V ↦ p)

/-- The uniform measure is the constant-popularity case of `aprioriPopularityMeasure`. -/
theorem uniformMeasure_eq_apriori {V : Type*} [Fintype V] [DecidableEq V] (p : I) :
    uniformMeasure (V := V) p = aprioriPopularityMeasure (fun _ : V ↦ p) := by
  unfold uniformMeasure; rfl

/-- `uniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniform {V : Type*} [Fintype V] [DecidableEq V]
    (p : I) : IsProbabilityMeasure (uniformMeasure (V := V) p) := by
  unfold uniformMeasure; infer_instance

private theorem bernoulliMeasure_bool_singleton (p : I) (b : Bool) :
    bernoulliMeasure (X := Bool) true false p {b} =
      if b then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞) := by
  cases b <;> simp [bernoulliMeasure_def]

/-- Singleton probability of `aprioriVoterMeasure`. -/
theorem aprioriVoterMeasure_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (i : V) (x : OutVotes V i) :
    aprioriVoterMeasure p i {x} =
      ∏ j : {u : V // u ≠ i},
        by classical exact if x.approves j.1 then (toNNReal (p j.1) : ℝ≥0∞)
          else (toNNReal (σ (p j.1)) : ℝ≥0∞) := by
  classical
  rw [aprioriVoterMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
  have hpre : (outVotesEquivBool i).symm ⁻¹' {x} = {outVotesEquivBool i x} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; exact ((outVotesEquivBool i).apply_symm_apply f).symm,
           fun h ↦ by rw [h]; exact (outVotesEquivBool i).symm_apply_apply x⟩
  rw [hpre, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [bernoulliMeasure_bool_singleton]
  by_cases h : x.approves j.1
  · have ht : outVotesEquivBool i x j = true := (outVotesEquivBool_apply_eq_true i x j).mpr h
    simp [h, ht]
  · have hf : outVotesEquivBool i x j = false :=
      Bool.eq_false_iff.mpr fun ht ↦ h ((outVotesEquivBool_apply_eq_true i x j).mp ht)
    simp [h, hf]

/-- Singleton probability of `aprioriCandidateMeasure`. -/
theorem aprioriCandidateMeasure_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) (y : InVotes V j) :
    aprioriCandidateMeasure p j {y} =
      ∏ i : {u : V // u ≠ j},
        by classical exact if y.approvedBy i.1 then (toNNReal (p j) : ℝ≥0∞)
          else (toNNReal (σ (p j)) : ℝ≥0∞) := by
  classical
  rw [aprioriCandidateMeasure, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  have hpre : (inVotesEquivBool j).symm ⁻¹' {y} = {inVotesEquivBool j y} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; exact ((inVotesEquivBool j).apply_symm_apply f).symm,
           fun h ↦ by rw [h]; exact (inVotesEquivBool j).symm_apply_apply y⟩
  rw [hpre, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [bernoulliMeasure_bool_singleton]
  by_cases h : y.approvedBy i.1
  · have ht : inVotesEquivBool j y i = true := (inVotesEquivBool_apply_eq_true j y i).mpr h
    simp [h, ht]
  · have hf : inVotesEquivBool j y i = false :=
      Bool.eq_false_iff.mpr fun ht ↦ h ((inVotesEquivBool_apply_eq_true j y i).mp ht)
    simp [h, hf]

/-- Helper: reindexing a product over `{u : V // u ≠ a}` to `Finset.univ.erase a`. -/
private theorem prod_subtype_ne_eq_prod_erase {V M : Type*} [Fintype V] [DecidableEq V]
    [CommMonoid M] (a : V) (f : V → M) :
    (∏ u : {u : V // u ≠ a}, f u.1) = ∏ u ∈ Finset.univ.erase a, f u := by
  refine Finset.prod_nbij (fun u : {u : V // u ≠ a} ↦ u.1) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h; exact Subtype.ext h
  · intro u hu; exact ⟨⟨u, Finset.ne_of_mem_erase hu⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- In the a priori popularity model, the distribution factors equivalently as a product over
candidates' incoming-vote slices `InVotes V j`. -/
theorem aprioriPopularityMeasure_eq_pi_inVotes {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) :
    aprioriPopularityMeasure p =
      (Measure.pi (aprioriCandidateMeasure p)).map nominationProfileEquivIn.symm := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [aprioriPopularityMeasure, opinionPollMeasure_singleton]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton G)]
  have hpre : nominationProfileEquivIn.symm ⁻¹' {G} = {fun j ↦ G.inVotes j} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h]; exact (nominationProfileEquivIn.apply_symm_apply y).symm,
           fun h ↦ by rw [h]; exact nominationProfileEquivIn.symm_apply_apply G⟩
  rw [hpre, Measure.pi_singleton]
  simp_rw [aprioriVoterMeasure_singleton, aprioriCandidateMeasure_singleton]
  let w : V → V → ℝ≥0∞ := fun i j ↦
    if i = j then 1
    else if G.Adj i j then (toNNReal (p j) : ℝ≥0∞) else (toNNReal (σ (p j)) : ℝ≥0∞)
  have hL : ∀ i : V,
      (∏ j : {u : V // u ≠ i},
        if (G.outVotes i).approves j.1 then (toNNReal (p j.1) : ℝ≥0∞)
        else (toNNReal (σ (p j.1)) : ℝ≥0∞)) = ∏ j : V, w i j := fun i ↦ by
    rw [prod_subtype_ne_eq_prod_erase i (fun j ↦
      if (G.outVotes i).approves j then (toNNReal (p j) : ℝ≥0∞)
      else (toNNReal (σ (p j)) : ℝ≥0∞))]
    rw [← Finset.mul_prod_erase Finset.univ (w i) (Finset.mem_univ i)]
    simp only [w, ite_true, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    by_cases hadj : G.Adj i j <;> simp [hji, NominationProfile.outVotes, hadj]
  have hR : ∀ j : V,
      (∏ i : {u : V // u ≠ j},
        if (G.inVotes j).approvedBy i.1 then (toNNReal (p j) : ℝ≥0∞)
        else (toNNReal (σ (p j)) : ℝ≥0∞)) = ∏ i : V, w i j := fun j ↦ by
    rw [prod_subtype_ne_eq_prod_erase j (fun i ↦
      if (G.inVotes j).approvedBy i then (toNNReal (p j) : ℝ≥0∞)
      else (toNNReal (σ (p j)) : ℝ≥0∞))]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w i j) (Finset.mem_univ j)]
    simp only [w, ite_true, one_mul]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    by_cases hadj : G.Adj i j <;> simp [hij, NominationProfile.inVotes, hadj]
  simp_rw [hL, hR]
  exact Finset.prod_comm

/-- Explicit singleton probability formula for `aprioriPopularityMeasure`. -/
theorem aprioriPopularityMeasure_real_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (G : NominationProfile V) :
    (aprioriPopularityMeasure p).real {G} =
      ∏ i : V, ∏ j ∈ Finset.univ.erase i,
        by classical exact if G.Adj i j then (p j : ℝ) else 1 - (p j : ℝ) := by
  classical
  rw [aprioriPopularityMeasure, opinionPollMeasure_real_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, aprioriVoterMeasure_singleton, ENNReal.toReal_prod]
  rw [prod_subtype_ne_eq_prod_erase i (fun j ↦
    (if (G.outVotes i).approves j then (toNNReal (p j) : ℝ≥0∞)
      else (toNNReal (σ (p j)) : ℝ≥0∞)).toReal)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [NominationProfile.outVotes, h]

/-- Under an a priori popularity prior, the incoming vote slices of distinct candidates are
mutually independent. -/
theorem iIndepFun_inVotes_apriori {V : Type*} [Fintype V] [DecidableEq V] (p : V → I) :
    iIndepFun (fun j (G : NominationProfile V) ↦ G.inVotes j) (aprioriPopularityMeasure p) := by
  have hpi : iIndepFun (fun j (y : ∀ v : V, InVotes V v) ↦ y j)
      (Measure.pi (aprioriCandidateMeasure p)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [aprioriPopularityMeasure_eq_pi_inVotes]
  refine iIndepFun_map_equiv nominationProfileEquivIn.symm ?_
  have heq : (fun j (y : ∀ v : V, InVotes V v) ↦
      (nominationProfileEquivIn.symm y).inVotes j) = fun j y ↦ y j := by
    funext j y
    ext i
    simp
  rw [heq]
  exact hpi

/-- For any family of voter subsets `S : V → Finset V`, the restricted in-degrees
`j ↦ d_j(S j, G)` are mutually independent under an a priori popularity prior. -/
theorem iIndepFun_inDegreeOn_apriori {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (S : V → Finset V) :
    iIndepFun (fun j (G : NominationProfile V) ↦ inDegreeOn G (S j) j)
      (aprioriPopularityMeasure p) := by
  classical
  have hcomp := (iIndepFun_inVotes_apriori p).comp
    (γ := fun _ ↦ ℕ)
    (g := fun j (y : InVotes V j) ↦ ((S j).filter fun i ↦ y.approvedBy i).card)
    (fun _ ↦ Measurable.of_discrete)
  convert hcomp using 2 with j
  funext G
  unfold inDegreeOn
  congr 1

/-- Under an a priori popularity prior, the full in-degrees `(d_j(G))_{j ∈ V}` are mutually
independent. -/
theorem iIndepFun_inDegree_apriori {V : Type*} [Fintype V] [DecidableEq V] (p : V → I) :
    iIndepFun (fun j (G : NominationProfile V) ↦ inDegree G j) (aprioriPopularityMeasure p) :=
  iIndepFun_inDegreeOn_apriori p (fun _ ↦ Finset.univ)

/-- Helper: under `aprioriCandidateMeasure p j`, the number of votes from a subset `S` not
containing `j` follows `Bin(S.card, p j)`. -/
private theorem map_card_aprioriCandidateMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) (S : Finset V) (hj : j ∉ S) :
    (aprioriCandidateMeasure p j).map
        (fun y : InVotes V j ↦ by classical exact (S.filter fun i ↦ y.approvedBy i).card) =
      Bin(S.card, p j) := by
  classical
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  let emb : {x : V // x ∈ S} ↪ {u : V // u ≠ j} :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ hj (h ▸ x.2)⟩, fun a b h ↦ by
      have hval : a.1 = b.1 := congrArg (fun z : {u : V // u ≠ j} ↦ z.1) h
      exact Subtype.ext hval⟩
  let T : Finset {u : V // u ≠ j} := S.attach.map emb
  have hTcard : T.card = S.card := by simp [T]
  have hmemT : ∀ u : {u : V // u ≠ j}, u ∈ T ↔ u.1 ∈ S := fun u ↦ by
    simp only [T, emb, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, heq⟩
      have : a = u.1 := congrArg (fun z : {v : V // v ≠ j} ↦ z.1) heq
      rwa [← this]
    · intro hu
      exact ⟨⟨u.1, hu⟩, Subtype.ext rfl⟩
  have hsum :
      aprioriCandidateMeasure p j
          ((fun y : InVotes V j ↦ (S.filter fun i ↦ y.approvedBy i).card) ⁻¹' {k}) =
        ∑ y ∈ Finset.univ.filter (fun y : InVotes V j ↦
          (S.filter fun i ↦ y.approvedBy i).card = k), aprioriCandidateMeasure p j {y} := by
    rw [← measure_biUnion_finset (by intro a _ b _ hab; exact Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    congr 1; ext y; simp
  rw [hsum]
  have hbij :
      (∑ y ∈ Finset.univ.filter (fun y : InVotes V j ↦
          (S.filter fun i ↦ y.approvedBy i).card = k), aprioriCandidateMeasure p j {y}) =
        ∑ f ∈ Finset.univ.filter (fun f : {u : V // u ≠ j} → Bool ↦
          (T.filter fun u ↦ f u = true).card = k),
          ∏ u : {u : V // u ≠ j},
            if f u then (toNNReal (p j) : ℝ≥0∞) else (toNNReal (σ (p j)) : ℝ≥0∞) := by
    refine Finset.sum_nbij (inVotesEquivBool j) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [← hy]
      refine Finset.card_nbij (fun u ↦ u.1) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter] at hu ⊢
        exact ⟨(hmemT u).mp hu.1, (inVotesEquivBool_apply_eq_true j y u).mp hu.2⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        refine ⟨⟨a, fun h ↦ hj (h ▸ ha.1)⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨(hmemT _).mpr ha.1, (inVotesEquivBool_apply_eq_true j y _).mpr ha.2⟩
    · intro y₁ _ y₂ _ h; exact (inVotesEquivBool j).injective h
    · intro f hf
      refine ⟨(inVotesEquivBool j).symm f, ?_, (inVotesEquivBool j).apply_symm_apply f⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [← hf]
      symm
      refine Finset.card_nbij (fun u ↦ u.1) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter] at hu ⊢
        exact ⟨(hmemT u).mp hu.1,
          (inVotesEquivBool_symm_approvedBy j f u.1).mpr ⟨u.2, hu.2⟩⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, inVotesEquivBool_symm_approvedBy] at ha
        rcases ha with ⟨haS, ha_ne, hfa⟩
        refine ⟨⟨a, ha_ne⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨(hmemT _).mpr haS, hfa⟩
    · intro y _
      rw [aprioriCandidateMeasure_singleton]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases h : y.approvedBy u.1
      · have ht : inVotesEquivBool j y u = true := (inVotesEquivBool_apply_eq_true j y u).mpr h
        simp [h, ht]
      · have hf : inVotesEquivBool j y u = false :=
          Bool.eq_false_iff.mpr fun ht ↦ h ((inVotesEquivBool_apply_eq_true j y u).mp ht)
        simp [h, hf]
  rw [hbij]
  let w : Bool → ℝ≥0∞ := fun b ↦
    if b then (toNNReal (p j) : ℝ≥0∞) else (toNNReal (σ (p j)) : ℝ≥0∞)
  have hw_add : w true + w false = 1 := by
    simp only [w, ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.coe_add]
    have h1 : toNNReal (p j) + toNNReal (σ (p j)) = 1 := by
      ext; simp
    rw [h1, ENNReal.coe_one]
  have hgroup :
      (∑ f ∈ Finset.univ.filter (fun f : {u : V // u ≠ j} → Bool ↦
          (T.filter fun u ↦ f u = true).card = k), ∏ u : {u : V // u ≠ j}, w (f u)) =
        ∑ A ∈ T.powersetCard k,
          ((toNNReal (p j) : ℝ≥0∞) ^ A.card * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f ↦ T.filter fun u ↦ f u = true)
      (t := T.powersetCard k)]
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.mem_powersetCard] at hA
      rcases hA with ⟨hAT, hAk⟩
      have hprod_split : ∀ f : {u : V // u ≠ j} → Bool,
          T.filter (fun u ↦ f u = true) = A →
          (∏ u : {u : V // u ≠ j}, w (f u)) =
            ((toNNReal (p j) : ℝ≥0∞) ^ A.card * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card)) *
              ∏ u ∈ Tᶜ, w (f u) := by
        intro f hf
        rw [← Finset.prod_mul_prod_compl T (fun u ↦ w (f u))]
        congr 1
        have hTsplit : (∏ u ∈ T, w (f u)) = (∏ u ∈ A, w (f u)) * (∏ u ∈ T \ A, w (f u)) := by
          rw [mul_comm, Finset.prod_sdiff hAT]
        rw [hTsplit]
        have hAeq : ∏ u ∈ A, w (f u) = (toNNReal (p j) : ℝ≥0∞) ^ A.card := by
          have : ∀ u ∈ A, w (f u) = (toNNReal (p j) : ℝ≥0∞) := fun u hu ↦ by
            rw [← hf, Finset.mem_filter] at hu
            simp [w, hu.2]
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        have hSdiff :
            ∏ u ∈ T \ A, w (f u) = (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card) := by
          have : ∀ u ∈ T \ A, w (f u) = (toNNReal (σ (p j)) : ℝ≥0∞) := fun u hu ↦ by
            rw [Finset.mem_sdiff, ← hf, Finset.mem_filter] at hu
            have hne : f u ≠ true := fun h ↦ hu.2 ⟨hu.1, h⟩
            have hfalse : f u = false := Bool.eq_false_iff.mpr hne
            simp [w, hfalse]
          rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_sdiff_of_subset hAT]
        rw [hAeq, hSdiff]
      calc (∑ f ∈ (Finset.univ.filter fun f : {u : V // u ≠ j} → Bool ↦
              (T.filter fun u ↦ f u = true).card = k).filter
              (fun f ↦ T.filter (fun u ↦ f u = true) = A),
              ∏ u : {u : V // u ≠ j}, w (f u))
          = ∑ f ∈ (Finset.univ.filter fun f : {u : V // u ≠ j} → Bool ↦
              T.filter (fun u ↦ f u = true) = A),
              (((toNNReal (p j) : ℝ≥0∞) ^ A.card *
                (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card)) * ∏ u ∈ Tᶜ, w (f u)) := by
            refine Finset.sum_congr ?_ fun f hf ↦ ?_
            · ext f
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              intro h; rw [h, hAk]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
              exact hprod_split f hf
        _ = ((toNNReal (p j) : ℝ≥0∞) ^ A.card *
              (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card)) *
              ∑ f ∈ Finset.univ.filter (fun f : {u : V // u ≠ j} → Bool ↦
                T.filter (fun u ↦ f u = true) = A), ∏ u ∈ Tᶜ, w (f u) := by
            rw [Finset.mul_sum]
        _ = (toNNReal (p j) : ℝ≥0∞) ^ A.card *
              (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card) := by
            suffices hcompl : (∑ f ∈ Finset.univ.filter (fun f : {u : V // u ≠ j} → Bool ↦
                T.filter (fun u ↦ f u = true) = A), ∏ u ∈ Tᶜ, w (f u)) = 1 by
              rw [hcompl, mul_one]
            let Tc : Finset {u : V // u ≠ j} := Tᶜ
            have hbi :
                (∑ f ∈ Finset.univ.filter (fun f : {u : V // u ≠ j} → Bool ↦
                  T.filter (fun u ↦ f u = true) = A), ∏ u ∈ Tc, w (f u)) =
                ∑ g : ↥Tc → Bool, ∏ u : ↥Tc, w (g u) := by
              refine Finset.sum_nbij (fun f u ↦ f u.1) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro f₁ hf₁ f₂ hf₂ hEq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
                funext u
                by_cases huT : u ∈ T
                · have h1 : f₁ u = true ↔ u ∈ A := by
                    rw [← hf₁, Finset.mem_filter]; simp [huT]
                  have h2 : f₂ u = true ↔ u ∈ A := by
                    rw [← hf₂, Finset.mem_filter]; simp [huT]
                  cases h1v : f₁ u <;> cases h2v : f₂ u <;> simp_all
                · have huC : u ∈ Tc := Finset.mem_compl.mpr huT
                  exact congrFun hEq ⟨u, huC⟩
              · intro g _
                let f : {u : V // u ≠ j} → Bool := fun u ↦
                  if hu : u ∈ T then decide (u ∈ A) else g ⟨u, Finset.mem_compl.mpr hu⟩
                refine ⟨f, ?_, ?_⟩
                · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                  ext u
                  simp only [Finset.mem_filter, f]
                  by_cases huT : u ∈ T
                  · simp [huT]
                  · simp only [huT, false_and, false_iff]
                    exact fun huA ↦ huT (hAT huA)
                · funext ⟨u, huC⟩
                  have huT : u ∉ T := Finset.mem_compl.mp huC
                  simp [f, huT]
              · intro f _
                exact (Finset.prod_coe_sort Tc (fun u ↦ w (f u))).symm
            change (∑ f ∈ Finset.univ.filter (fun f : {u : V // u ≠ j} → Bool ↦
              T.filter (fun u ↦ f u = true) = A), ∏ u ∈ Tc, w (f u)) = 1
            rw [hbi, ← Fintype.prod_sum (fun (_ : ↥Tc) (b : Bool) ↦ w b)]
            simp [hw_add]
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hf⟩
  rw [hgroup]
  have hconst :
      (∑ A ∈ T.powersetCard k,
        ((toNNReal (p j) : ℝ≥0∞) ^ A.card * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card))) =
      ((T.card.choose k : ℕ) : ℝ≥0∞) *
        ((toNNReal (p j) : ℝ≥0∞) ^ k * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - k)) := by
    have hcongr : ∀ A ∈ T.powersetCard k,
        (toNNReal (p j) : ℝ≥0∞) ^ A.card * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - A.card) =
        (toNNReal (p j) : ℝ≥0∞) ^ k * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (T.card - k) := by
      intro A hA
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  rw [hconst, hTcard, binomial_singleton]
  have hcast :
      ENNReal.ofReal ((S.card.choose k : ℝ) * (p j : ℝ) ^ k * (1 - (p j : ℝ)) ^ (S.card - k)) =
      ((S.card.choose k : ℕ) : ℝ≥0∞) *
        ((toNNReal (p j) : ℝ≥0∞) ^ k * (toNNReal (σ (p j)) : ℝ≥0∞) ^ (S.card - k)) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (pow_nonneg (p j).2.1 _),
      ENNReal.ofReal_pow (p j).2.1, ENNReal.ofReal_pow (sub_nonneg.mpr (p j).2.2)]
    congr 2
    · rw [ENNReal.ofReal_eq_coe_nnreal (p j).2.1]; rfl
    · rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (p j).2.2)]; rfl
  exact hcast.symm

/-- In the a priori popularity model, the restricted in-degree `d_j(S, G)` (for `j ∉ S`) has
law `Bin(S.card, p j)`. -/
theorem hasLaw_inDegreeOn_apriori {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) (S : Finset V) (hj : j ∉ S) :
    HasLaw (fun G : NominationProfile V ↦ inDegreeOn G S j) (Bin(S.card, p j))
      (aprioriPopularityMeasure p) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    classical
    rw [aprioriPopularityMeasure_eq_pi_inVotes]
    have hcomp :
        (fun G : NominationProfile V ↦ inDegreeOn G S j) ∘ nominationProfileEquivIn.symm =
        (fun y : InVotes V j ↦ (S.filter fun i ↦ y.approvedBy i).card) ∘
          (fun f : ∀ v : V, InVotes V v ↦ f j) := by
      funext f
      change ((S.filter fun i ↦ (nominationProfileEquivIn.symm f).Adj i j).card) =
        ((S.filter fun i ↦ (f j).approvedBy i).card)
      rfl
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, hcomp,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      (MeasureTheory.measurePreserving_eval (aprioriCandidateMeasure p) j).map_eq]
    exact map_card_aprioriCandidateMeasure p j S hj

/-- In the a priori popularity model, the full in-degree `d_j(G)` has law
`Bin(|V| - 1, p j)`. -/
theorem hasLaw_inDegree_apriori {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) :
    HasLaw (fun G : NominationProfile V ↦ inDegree G j) (Bin(Fintype.card V - 1, p j))
      (aprioriPopularityMeasure p) := by
  have hcard : (Finset.univ.erase j).card = Fintype.card V - 1 := by
    simp [Finset.card_erase_of_mem]
  have heq : (fun G : NominationProfile V ↦ inDegree G j) =
      fun G ↦ inDegreeOn G (Finset.univ.erase j) j := by
    funext G
    exact inDegree_eq_inDegreeOn_erase G j
  rw [heq, ← hcard]
  exact hasLaw_inDegreeOn_apriori p j (Finset.univ.erase j) (Finset.notMem_erase j Finset.univ)

/-- Expected in-degree of candidate `j` in the a priori popularity model equals
`(|V| - 1) * p j`. -/
theorem integral_inDegree_apriori {V : Type*} [Fintype V] [DecidableEq V]
    (p : V → I) (j : V) :
    (∫ G, (inDegree G j : ℝ) ∂aprioriPopularityMeasure p) =
      (p j : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have hlaw : HasLaw (fun G : NominationProfile V ↦ (inDegree G j : ℝ))
      Bin(ℝ, Fintype.card V - 1, p j) (aprioriPopularityMeasure p) :=
    { aemeasurable := Measurable.of_discrete.aemeasurable
      map_eq := by
        change (aprioriPopularityMeasure p).map ((Nat.cast : ℕ → ℝ) ∘ fun G ↦ inDegree G j) = _
        rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
          (hasLaw_inDegree_apriori p j).map_eq] }
  exact integral_of_hasLaw_binomial hlaw

end Papers.arxiv_2102_09002
