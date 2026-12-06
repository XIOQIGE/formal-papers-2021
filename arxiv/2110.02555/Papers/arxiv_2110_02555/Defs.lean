module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Simola, David Manlove, "Profile-based
   optimal stable matchings in the Roommates problem", arXiv:2110.02555,
   https://arxiv.org/abs/2110.02555. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Stable Roommates with Incomplete Lists: Definitions and Optimality Criteria

Core definitions for the Stable Roommates problem with Incomplete lists (SRI) and its profile-based
and classical optimality criteria, following Section 2 of Sofia Simola and David Manlove,
*Profile-based optimal stable matchings in the Roommates problem* (`arXiv:2110.02555`).

## Main definitions

* `SRIInstance`, `SRIInstance.IsWellFormed`, `SRIInstance.IsSR`, `SRIInstance.HasMaxPrefLen`:
  instances of SRI and SR given by strict preference lists.
* `SRIMatching`, `SRIInstance.IsMatching`, `SRIInstance.IsBlockingPair`, `SRIInstance.IsStable`:
  matchings, blocking pairs (`def:blocking_pair`), and stable matchings.
* `SRIInstance.rank`, `SRIInstance.matchedSet`, `SRIInstance.profile`,
  `SRIInstance.reverseProfile`, `SRIInstance.firstChoiceCount`, `SRIInstance.matchingCost`,
  `SRIInstance.regret`, `SRIInstance.blockingPairCount`:
  rank, profile, cost, regret, and blocking-pair statistics.
* `SRIInstance.IsRankMaximal`, `SRIInstance.IsGenerous`, `SRIInstance.IsFirstChoiceMaximal`,
  `SRIInstance.IsEgalitarian`, `SRIInstance.IsMinRegret`, `SRIInstance.IsAlmostStable`,
  `SRIInstance.IsLCOptimal`, `SRIInstance.IsUShaped`: optimality criteria and U-shaped costs.
* `encSRIInstance`, `encSRIMatching`, `FCDecSRI`, `ThreeFCDecSRI`, `ThreeRMDecSRI`,
  `ThreeGenDecSRI`, `LCDecSRI`, `ThreeLCDecSRI`, `EgalDecSRI`, `ThreeEgalDecSRI`:
  binary encodings and decision problems for complexity results.

## Main results

* `SRIInstance.matchedSet_eq_of_isStable`: Gusfield--Irving Theorem 4.5.2 (every stable matching of
  an SRI instance matches the same set of agents `A*`).
* `SRIInstance.isAlmostStable_of_isStable`: any stable matching has zero blocking pairs and is
  almost-stable.
* `SRIInstance.IsRankMaximal.isFirstChoiceMaximal` and `SRIInstance.IsGenerous.isLCOptimal`:
  structural implications used in Section 3.
-/

public section

namespace Papers.arxiv_2110_02555

open Turing.MultiTapeTM

/-! ### Core SRI definitions (Section 2.4.1) -/

/-- An instance of the Stable Roommates problem with Incomplete lists (SRI) on
`prefs.length` agents `0, ..., prefs.length - 1`, where `prefs[i]` lists the agents
that agent `i` finds acceptable in strict decreasing order of preference. -/
@[ext]
structure SRIInstance where
  /-- Strict preference lists of the agents. -/
  prefs : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- A matching in an SRI instance, recording each agent's optional partner. -/
@[ext]
structure SRIMatching where
  /-- `partner[i]` is `some j` if agent `i` is matched to `j`, or `none` if unmatched. -/
  partner : List (Option ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace SRIInstance

/-- Number of agents in an SRI instance. -/
@[expose] def numAgents (I : SRIInstance) : ℕ := I.prefs.length

/-- The preference list of agent `a` (empty if `a ≥ I.numAgents`). -/
@[expose] def prefList (I : SRIInstance) (a : ℕ) : List ℕ := I.prefs.getD a []

/-- Agent `a` is valid and lists agent `b` as acceptable. -/
@[expose] def FindsAcceptable (I : SRIInstance) (a b : ℕ) : Prop :=
  a < I.numAgents ∧ b ∈ I.prefList a

/-- Agents `a` and `b` find one another mutually acceptable. -/
@[expose] def Acceptable (I : SRIInstance) (a b : ℕ) : Prop :=
  I.FindsAcceptable a b ∧ I.FindsAcceptable b a

instance instDecidableFindsAcceptable (I : SRIInstance) (a b : ℕ) :
    Decidable (I.FindsAcceptable a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableAcceptable (I : SRIInstance) (a b : ℕ) :
    Decidable (I.Acceptable a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Well-formedness of an SRI instance: every preference list is duplicate-free, lists only
valid agents other than the owner, and acceptability is symmetric. -/
@[expose] def IsWellFormed (I : SRIInstance) : Prop :=
  (∀ i < I.numAgents, (I.prefList i).Nodup) ∧
  (∀ i < I.numAgents, ∀ j ∈ I.prefList i, j < I.numAgents ∧ j ≠ i) ∧
  (∀ i < I.numAgents, ∀ j < I.numAgents, j ∈ I.prefList i ↔ i ∈ I.prefList j)

/-- An instance of the Stable Roommates problem with Complete lists (SR): a well-formed SRI
instance in which every agent ranks every other agent. -/
@[expose] def IsSR (I : SRIInstance) : Prop :=
  I.IsWellFormed ∧ ∀ i < I.numAgents, ∀ j < I.numAgents, j ≠ i → j ∈ I.prefList i

/-- Every agent's preference list has length at most `L`. -/
@[expose] def HasMaxPrefLen (I : SRIInstance) (L : ℕ) : Prop :=
  ∀ l ∈ I.prefs, l.length ≤ L

/-- Maximum length `L` of any agent's preference list. -/
@[expose] def maxPrefLen (I : SRIInstance) : ℕ :=
  I.prefs.foldl (fun acc l => max acc l.length) 0

/-- 1-indexed rank `rank(a, b)` of `b` on `a`'s preference list (`0` if `b` is not listed). -/
@[expose] def rank (I : SRIInstance) (a b : ℕ) : ℕ :=
  if b ∈ I.prefList a then (I.prefList a).idxOf b + 1 else 0

/-- Agent `a` strictly prefers `b` to `c` (both acceptable to `a`). -/
@[expose] def Prefers (I : SRIInstance) (a b c : ℕ) : Prop :=
  b ∈ I.prefList a ∧ c ∈ I.prefList a ∧ (I.prefList a).idxOf b < (I.prefList a).idxOf c

instance instDecidablePrefers (I : SRIInstance) (a b c : ℕ) :
    Decidable (I.Prefers a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Agent `a` prefers `b` over optional partner `p` (being unmatched or matched to a less-preferred
agent). -/
@[expose] def PrefersOpt (I : SRIInstance) (a b : ℕ) (p : Option ℕ) : Prop :=
  b ∈ I.prefList a ∧
    match p with
    | none => True
    | some c => I.Prefers a b c

/-- First choice of agent `a`, if `a`'s preference list is non-empty. -/
@[expose] def firstChoice (I : SRIInstance) (a : ℕ) : Option ℕ :=
  (I.prefList a).head?

end SRIInstance

namespace SRIMatching

/-- Partner of agent `a` in matching `M`, or `none` if unmatched or out of bounds. -/
@[expose] def ofPartner (M : SRIMatching) (a : ℕ) : Option ℕ :=
  M.partner.getD a none

theorem ofPartner_mk (partner : List (Option ℕ)) (a : ℕ) :
    (⟨partner⟩ : SRIMatching).ofPartner a = partner.getD a none := rfl

theorem ofPartner_eq_getElem {M : SRIMatching} {a : ℕ} (ha : a < M.partner.length) :
    M.ofPartner a = M.partner[a] :=
  List.getD_eq_getElem M.partner none ha

/-- Agent `a` is matched in `M`. -/
@[expose] def IsMatched (M : SRIMatching) (a : ℕ) : Prop :=
  (M.ofPartner a).isSome

end SRIMatching

namespace SRIInstance

/-- `M` is a valid matching for `I`: a symmetric, irreflexive partial involution along mutually
acceptable pairs. -/
@[expose] def IsMatching (I : SRIInstance) (M : SRIMatching) : Prop :=
  M.partner.length = I.numAgents ∧
  ∀ a < I.numAgents, ∀ b, M.ofPartner a = some b →
    a ≠ b ∧ I.Acceptable a b ∧ M.ofPartner b = some a

/-- Agents `{a, b}` form a blocking pair for `M` (`def:blocking_pair`, `main.tex:125-127`). -/
@[expose] def IsBlockingPair (I : SRIInstance) (M : SRIMatching) (a b : ℕ) : Prop :=
  a ≠ b ∧ I.Acceptable a b ∧ I.PrefersOpt a b (M.ofPartner a) ∧ I.PrefersOpt b a (M.ofPartner b)

/-- `M` is a stable matching of `I`: a valid matching admitting no blocking pairs. -/
@[expose] def IsStable (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsMatching M ∧ ∀ a < I.numAgents, ∀ b < I.numAgents, ¬ I.IsBlockingPair M a b

/-- Instance `I` admits at least one stable matching. -/
@[expose] def AdmitsStableMatching (I : SRIInstance) : Prop :=
  ∃ M, I.IsStable M

/-! ### Basic API lemmas for `SRIInstance` and `SRIMatching` -/

theorem prefList_eq_getElem {I : SRIInstance} {a : ℕ} (ha : a < I.numAgents) :
    I.prefList a = I.prefs[a] :=
  List.getD_eq_getElem I.prefs [] ha

theorem prefList_of_ge {I : SRIInstance} {a : ℕ} (ha : I.numAgents ≤ a) :
    I.prefList a = [] :=
  List.getD_eq_default I.prefs [] ha

theorem Acceptable.symm {I : SRIInstance} {a b : ℕ} (h : I.Acceptable a b) :
    I.Acceptable b a :=
  ⟨h.2, h.1⟩

theorem Acceptable.lt_left {I : SRIInstance} {a b : ℕ} (h : I.Acceptable a b) :
    a < I.numAgents := h.1.1

theorem Acceptable.lt_right {I : SRIInstance} {a b : ℕ} (h : I.Acceptable a b) :
    b < I.numAgents := h.2.1

theorem Acceptable.mem_left {I : SRIInstance} {a b : ℕ} (h : I.Acceptable a b) :
    b ∈ I.prefList a := h.1.2

theorem Acceptable.mem_right {I : SRIInstance} {a b : ℕ} (h : I.Acceptable a b) :
    a ∈ I.prefList b := h.2.2

theorem IsWellFormed.acceptable_iff {I : SRIInstance} (hwf : I.IsWellFormed)
    {a b : ℕ} (ha : a < I.numAgents) :
    I.Acceptable a b ↔ b ∈ I.prefList a := by
  constructor
  · exact fun h => h.1.2
  · intro hb
    have hlt := (hwf.2.1 a ha b hb).1
    exact ⟨⟨ha, hb⟩, ⟨hlt, (hwf.2.2 a ha b hlt).1 hb⟩⟩

theorem IsWellFormed.ne_of_acceptable {I : SRIInstance} (hwf : I.IsWellFormed)
    {a b : ℕ} (h : I.Acceptable a b) : a ≠ b :=
  ((hwf.2.1 a h.1.1 b h.1.2).2).symm

theorem rank_pos_iff {I : SRIInstance} {a b : ℕ} :
    0 < I.rank a b ↔ b ∈ I.prefList a := by
  unfold rank
  split_ifs with h
  · simp [h]
  · simp [h]

theorem rank_eq_zero_of_not_mem {I : SRIInstance} {a b : ℕ} (h : b ∉ I.prefList a) :
    I.rank a b = 0 := by
  simp [rank, h]

theorem rank_eq_idxOf_add_one {I : SRIInstance} {a b : ℕ} (h : b ∈ I.prefList a) :
    I.rank a b = (I.prefList a).idxOf b + 1 := by
  simp [rank, h]

theorem rank_le_length {I : SRIInstance} {a b : ℕ} :
    I.rank a b ≤ (I.prefList a).length := by
  unfold rank
  split_ifs with h
  · exact List.idxOf_lt_length_of_mem h
  · exact Nat.zero_le _

theorem rank_eq_one_iff {I : SRIInstance} {a b : ℕ} :
    I.rank a b = 1 ↔ I.firstChoice a = some b := by
  unfold rank firstChoice
  cases hl : I.prefList a with
  | nil => simp
  | cons x xs =>
    by_cases hbx : b = x
    · subst hbx
      simp
    · have hxb : x ≠ b := Ne.symm hbx
      by_cases hmem : b ∈ xs
      · simp [hbx, hxb, hmem]
      · simp [hbx, hxb, hmem]

theorem prefers_iff_rank_lt {I : SRIInstance} {a b c : ℕ} :
    I.Prefers a b c ↔ b ∈ I.prefList a ∧ c ∈ I.prefList a ∧ I.rank a b < I.rank a c := by
  unfold Prefers rank
  by_cases hb : b ∈ I.prefList a <;> by_cases hc : c ∈ I.prefList a <;> simp [hb, hc]

theorem Prefers.asymm {I : SRIInstance} {a b c : ℕ} (h : I.Prefers a b c) :
    ¬ I.Prefers a c b :=
  fun h' => Nat.lt_asymm h.2.2 h'.2.2

theorem Prefers.trans {I : SRIInstance} {a b c d : ℕ}
    (h1 : I.Prefers a b c) (h2 : I.Prefers a c d) : I.Prefers a b d :=
  ⟨h1.1, h2.2.1, Nat.lt_trans h1.2.2 h2.2.2⟩

theorem Prefers.ne {I : SRIInstance} {a b c : ℕ} (h : I.Prefers a b c) : b ≠ c := by
  intro hEq; subst hEq; exact Nat.lt_irrefl _ h.2.2

theorem prefers_or_prefers_of_ne {I : SRIInstance} {a b c : ℕ}
    (hb : b ∈ I.prefList a) (hc : c ∈ I.prefList a) (hne : b ≠ c) :
    I.Prefers a b c ∨ I.Prefers a c b := by
  have hne_idx : (I.prefList a).idxOf b ≠ (I.prefList a).idxOf c := by
    intro hEq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)
    rw [← h1, ← h2] at hne
    exact hne (by simp [hEq])
  rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
  · exact Or.inl ⟨hb, hc, hlt⟩
  · exact Or.inr ⟨hc, hb, hgt⟩

theorem foldl_max_ge_init (init : ℕ) (L : List (List ℕ)) :
    init ≤ L.foldl (fun acc l => max acc l.length) init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left _ _) (ih _)

theorem length_le_foldl_max {l : List ℕ} {L : List (List ℕ)} (hl : l ∈ L) (init : ℕ) :
    l.length ≤ L.foldl (fun acc x => max acc x.length) init := by
  induction L generalizing init with
  | nil => cases hl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hl with rfl | hxs
    · exact le_trans (le_max_right _ _) (foldl_max_ge_init _ _)
    · exact ih hxs _

theorem foldl_max_le {L : List (List ℕ)} {init M : ℕ}
    (hinit : init ≤ M) (hL : ∀ l ∈ L, l.length ≤ M) :
    L.foldl (fun acc x => max acc x.length) init ≤ M := by
  induction L generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hinit (hL x (by simp))) (fun l hl => hL l (by simp [hl]))

theorem length_prefList_le_maxPrefLen {I : SRIInstance} (a : ℕ) :
    (I.prefList a).length ≤ I.maxPrefLen := by
  by_cases ha : a < I.numAgents
  · rw [prefList_eq_getElem ha]
    exact length_le_foldl_max (List.getElem_mem _) 0
  · rw [prefList_of_ge (Nat.le_of_not_lt ha)]
    exact Nat.zero_le _

theorem maxPrefLen_le_iff {I : SRIInstance} {L : ℕ} :
    I.maxPrefLen ≤ L ↔ I.HasMaxPrefLen L := by
  constructor
  · intro h l hl
    exact le_trans (length_le_foldl_max hl 0) h
  · intro h
    exact foldl_max_le (Nat.zero_le L) h

theorem rank_le_maxPrefLen {I : SRIInstance} (a b : ℕ) :
    I.rank a b ≤ I.maxPrefLen :=
  le_trans rank_le_length (length_prefList_le_maxPrefLen a)

theorem IsBlockingPair.symm {I : SRIInstance} {M : SRIMatching} {a b : ℕ}
    (h : I.IsBlockingPair M a b) : I.IsBlockingPair M b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩

theorem IsMatching.ofPartner_eq_none_of_ge {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) {a : ℕ} (ha : I.numAgents ≤ a) :
    M.ofPartner a = none :=
  List.getD_eq_default M.partner none (by rw [hM.1]; exact ha)

theorem IsMatching.symm {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) {a b : ℕ} (hab : M.ofPartner a = some b) :
    M.ofPartner b = some a := by
  by_cases ha : a < I.numAgents
  · exact (hM.2 a ha b hab).2.2
  · rw [hM.ofPartner_eq_none_of_ge (Nat.le_of_not_lt ha)] at hab; cases hab

theorem IsMatching.acceptable {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) {a b : ℕ} (hab : M.ofPartner a = some b) :
    I.Acceptable a b := by
  by_cases ha : a < I.numAgents
  · exact (hM.2 a ha b hab).2.1
  · rw [hM.ofPartner_eq_none_of_ge (Nat.le_of_not_lt ha)] at hab; cases hab

theorem IsMatching.ne_partner {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) {a b : ℕ} (hab : M.ofPartner a = some b) :
    a ≠ b := by
  by_cases ha : a < I.numAgents
  · exact (hM.2 a ha b hab).1
  · rw [hM.ofPartner_eq_none_of_ge (Nat.le_of_not_lt ha)] at hab; cases hab

theorem IsMatching.partner_lt {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) {a b : ℕ} (hab : M.ofPartner a = some b) :
    b < I.numAgents :=
  (hM.acceptable hab).lt_right

theorem IsStable.not_blockingPair {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsStable M) {a b : ℕ} : ¬ I.IsBlockingPair M a b :=
  fun hbp => hM.2 a hbp.2.1.lt_left b hbp.2.1.lt_right hbp

/-! ### Matched agents and Gusfield--Irving Theorem 4.5.2 (Definition 5, `main.tex:133-135`) -/

/-- The finite set of agents matched in `M`. -/
@[expose] def matchedSet (I : SRIInstance) (M : SRIMatching) : Finset ℕ :=
  (Finset.range I.numAgents).filter (fun a => (M.ofPartner a).isSome)

theorem mem_matchedSet_iff {I : SRIInstance} {M : SRIMatching} {a : ℕ} :
    a ∈ I.matchedSet M ↔ a < I.numAgents ∧ ∃ b, M.ofPartner a = some b := by
  simp [matchedSet, Option.isSome_iff_exists]

/-- Alternating-path step for Gusfield--Irving Theorem 4.5.2. -/
private theorem stable_alt_step {I : SRIInstance} {M₁ M₂ : SRIMatching}
    (h₁ : I.IsStable M₁) (h₂ : I.IsStable M₂) {u v : ℕ}
    (huv : M₁.ofPartner u = some v) (hpref : I.PrefersOpt u v (M₂.ofPartner u)) :
    ∃ w, M₂.ofPartner v = some w ∧ I.Prefers v w u := by
  have hacc : I.Acceptable u v := h₁.1.acceptable huv
  have hne : u ≠ v := h₁.1.ne_partner huv
  cases hMv : M₂.ofPartner v with
  | none =>
    exfalso
    exact h₂.not_blockingPair ⟨hne, hacc, hpref, by rw [hMv]; exact ⟨hacc.mem_right, trivial⟩⟩
  | some w =>
    have hwu_ne : w ≠ u := by
      intro hEq
      have hM2v : M₂.ofPartner v = some u := hEq ▸ hMv
      have hM2u : M₂.ofPartner u = some v := h₂.1.symm hM2v
      rw [hM2u] at hpref
      exact hpref.2.ne rfl
    rcases prefers_or_prefers_of_ne (h₂.1.acceptable hMv).mem_left hacc.mem_right hwu_ne with
      hvwu | hvuw
    · exact ⟨w, rfl, hvwu⟩
    · exfalso
      exact h₂.not_blockingPair ⟨hne, hacc, hpref, by rw [hMv]; exact ⟨hacc.mem_right, hvuw⟩⟩

/-- Every agent matched in `M₁` is matched in `M₂`, for any two stable matchings of `I`. -/
private theorem matchedSet_subset_of_isStable {I : SRIInstance} {M₁ M₂ : SRIMatching}
    (h₁ : I.IsStable M₁) (h₂ : I.IsStable M₂) :
    I.matchedSet M₁ ⊆ I.matchedSet M₂ := by
  intro u₀ hu₀
  by_contra hu₀_not
  obtain ⟨hu₀_lt, v₀, hv₀⟩ := mem_matchedSet_iff.mp hu₀
  have hM2_u0 : M₂.ofPartner u₀ = none := by
    cases h : M₂.ofPartner u₀ with
    | none => rfl
    | some w => exact False.elim (hu₀_not (mem_matchedSet_iff.mpr ⟨hu₀_lt, w, h⟩))
  let Good (k : ℕ) (p : ℕ × ℕ) : Prop :=
    if k % 2 = 0 then
      M₁.ofPartner p.1 = some p.2 ∧ I.PrefersOpt p.1 p.2 (M₂.ofPartner p.1)
    else
      M₂.ofPartner p.1 = some p.2 ∧ I.PrefersOpt p.1 p.2 (M₁.ofPartner p.1)
  have h0 : Good 0 (u₀, v₀) := by
    simp only [Good, Nat.zero_mod, ↓reduceIte, hM2_u0]
    exact ⟨hv₀, (h₁.1.acceptable hv₀).mem_left, trivial⟩
  have hnext : ∀ k p, Good k p → ∃ w, Good (k + 1) (p.2, w) := by
    intro k ⟨u, v⟩ hp
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 ≠ 0 := by omega
      simp only [Good, he, ↓reduceIte] at hp
      obtain ⟨w, hvw, hpref⟩ := stable_alt_step h₁ h₂ hp.1 hp.2
      refine ⟨w, ?_⟩
      simp only [Good, ho, ↓reduceIte]
      refine ⟨hvw, (h₂.1.acceptable hvw).mem_left, ?_⟩
      rw [h₁.1.symm hp.1]
      exact hpref
    · have ho : (k + 1) % 2 = 0 := by omega
      simp only [Good, he, ↓reduceIte] at hp
      obtain ⟨w, hvw, hpref⟩ := stable_alt_step h₂ h₁ hp.1 hp.2
      refine ⟨w, ?_⟩
      simp only [Good, ho, ↓reduceIte]
      refine ⟨hvw, (h₁.1.acceptable hvw).mem_left, ?_⟩
      rw [h₂.1.symm hp.1]
      exact hpref
  classical
  let walk : (k : ℕ) → { p : ℕ × ℕ // Good k p } :=
    Nat.rec ⟨(u₀, v₀), h0⟩ fun k prev =>
      ⟨(prev.1.2, (hnext k prev.1 prev.2).choose), (hnext k prev.1 prev.2).choose_spec⟩
  let seq : ℕ → ℕ := fun k => (walk k).1.1
  have hseq_lt : ∀ k, seq k < I.numAgents := by
    intro k
    have hg := (walk k).2
    by_cases he : k % 2 = 0
    · simp only [Good, he, ↓reduceIte] at hg; exact (h₁.1.acceptable hg.1).lt_left
    · simp only [Good, he, ↓reduceIte] at hg; exact (h₂.1.acceptable hg.1).lt_left
  have hseq_m1 : ∀ k, k % 2 = 0 → M₁.ofPartner (seq k) = some (seq (k + 1)) := by
    intro k he
    have hg := (walk k).2
    simp only [Good, he, ↓reduceIte] at hg
    exact hg.1
  have hseq_m2 : ∀ k, k % 2 ≠ 0 → M₂.ofPartner (seq k) = some (seq (k + 1)) := by
    intro k ho
    have hg := (walk k).2
    simp only [Good, ho, ↓reduceIte] at hg
    exact hg.1
  have hseq_m1_rev : ∀ k, k % 2 = 0 → M₁.ofPartner (seq (k + 1)) = some (seq k) :=
    fun k he => h₁.1.symm (hseq_m1 k he)
  have hseq_m2_rev : ∀ k, k % 2 ≠ 0 → M₂.ofPartner (seq (k + 1)) = some (seq k) :=
    fun k ho => h₂.1.symm (hseq_m2 k ho)
  have hinj : Function.Injective seq := by
    by_contra hnot
    have hex : ∃ b, ∃ a < b, seq a = seq b := by
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨x, y, hxy, hne⟩ := hnot
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨y, x, hlt, hxy⟩
      · exact ⟨x, y, hgt, hxy.symm⟩
    let b := Nat.find hex
    obtain ⟨a, hab, hEq⟩ := Nat.find_spec hex
    have hmin : ∀ b' < b, ∀ a' < b', seq a' ≠ seq b' :=
      fun b' hb' a' ha' hEq' => Nat.find_min hex hb' ⟨a', ha', hEq'⟩
    by_cases hb1 : b = 1
    · have ha0 : a = 0 := by omega
      have hb_eq : Nat.find hex = 1 := hb1
      rw [ha0, hb_eq] at hEq
      exact h₁.1.ne_partner (hseq_m1 0 (by simp)) hEq
    · have hb_pred : (b - 1) + 1 = b := by omega
      by_cases hbm : (b - 1) % 2 = 0
      · have hM1_b : M₁.ofPartner (seq b) = some (seq (b - 1)) := by
          rw [← hb_pred]; exact hseq_m1_rev (b - 1) hbm
        rw [← hEq] at hM1_b
        by_cases ham : a % 2 = 0
        · rw [hseq_m1 a ham] at hM1_b
          have hstep_eq : seq (a + 1) = seq (b - 1) := Option.some.inj hM1_b
          by_cases hlt : a + 1 < b - 1
          · exact hmin (b - 1) (by omega) (a + 1) hlt hstep_eq
          · have ha_eq : a + 1 = Nat.find hex := by omega
            exact h₁.1.ne_partner (hseq_m1 a ham) (by rw [ha_eq]; exact hEq)
        · have hM1_a : M₁.ofPartner (seq a) = some (seq (a - 1)) := by
            have := hseq_m1_rev (a - 1) (by omega)
            rwa [show a - 1 + 1 = a by omega] at this
          rw [hM1_a] at hM1_b
          exact hmin (b - 1) (by omega) (a - 1) (by omega) (Option.some.inj hM1_b)
      · have hM2_b : M₂.ofPartner (seq b) = some (seq (b - 1)) := by
          rw [← hb_pred]; exact hseq_m2_rev (b - 1) hbm
        rw [← hEq] at hM2_b
        by_cases ha0 : a = 0
        · subst ha0
          change M₂.ofPartner u₀ = some (seq (b - 1)) at hM2_b
          rw [hM2_u0] at hM2_b; cases hM2_b
        · by_cases ham : a % 2 = 0
          · have hM2_a : M₂.ofPartner (seq a) = some (seq (a - 1)) := by
              have := hseq_m2_rev (a - 1) (by omega)
              rwa [show a - 1 + 1 = a by omega] at this
            rw [hM2_a] at hM2_b
            exact hmin (b - 1) (by omega) (a - 1) (by omega) (Option.some.inj hM2_b)
          · rw [hseq_m2 a ham] at hM2_b
            have hstep_eq : seq (a + 1) = seq (b - 1) := Option.some.inj hM2_b
            by_cases hlt : a + 1 < b - 1
            · exact hmin (b - 1) (by omega) (a + 1) hlt hstep_eq
            · have ha_eq : a + 1 = Nat.find hex := by omega
              exact h₂.1.ne_partner (hseq_m2 a ham) (by rw [ha_eq]; exact hEq)
  let f : Fin (I.numAgents + 1) → Fin I.numAgents := fun i => ⟨seq i.val, hseq_lt i.val⟩
  have hf : Function.Injective f := fun i j hij => Fin.ext (hinj (congrArg Fin.val hij))
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Gusfield--Irving Theorem 4.5.2** ([GusfieldIrving1989], Theorem 4.5.2; `main.tex:133-135`):
every stable matching of an SRI instance `I` matches the exact same set of agents `A*`. -/
theorem matchedSet_eq_of_isStable {I : SRIInstance} {M₁ M₂ : SRIMatching}
    (h₁ : I.IsStable M₁) (h₂ : I.IsStable M₂) :
    I.matchedSet M₁ = I.matchedSet M₂ :=
  Finset.Subset.antisymm
    (matchedSet_subset_of_isStable h₁ h₂)
    (matchedSet_subset_of_isStable h₂ h₁)

/-- The canonical set `A*` of agents matched in any stable matching of `I` (empty if `I` admits
no stable matching). -/
noncomputable def matchedAgents (I : SRIInstance) : Finset ℕ := by
  classical
  exact if h : I.AdmitsStableMatching then I.matchedSet h.choose else ∅

theorem matchedSet_eq_matchedAgents {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsStable M) : I.matchedSet M = I.matchedAgents := by
  classical
  have hadm : I.AdmitsStableMatching := ⟨M, hM⟩
  simp only [matchedAgents, hadm, ↓reduceDIte]
  exact matchedSet_eq_of_isStable hM hadm.choose_spec

/-! ### Profile, cost, regret, blocking pairs, and optimality criteria (Section 2.4.2) -/

/-- Number of agents in `I` matched to their `r`-th choice (`r ≥ 1`) in `M`. -/
@[expose] def countRank (I : SRIInstance) (M : SRIMatching) (r : ℕ) : ℕ :=
  (List.range I.numAgents).countP fun a =>
    match M.ofPartner a with
    | some b => decide (I.rank a b = r)
    | none => false

/-- The profile vector `p(M) = ⟨p₁, ..., p_L⟩` of `M`, where `L = I.maxPrefLen` and entry `k`
(0-indexed) is the number of agents matched to their `(k + 1)`-th choice (`main.tex:137-139`). -/
@[expose] def profile (I : SRIInstance) (M : SRIMatching) : List ℕ :=
  (List.range I.maxPrefLen).map fun k => I.countRank M (k + 1)

/-- The reverse profile `p_R(M) = ⟨p_L, ..., p₁⟩` of `M` (`main.tex:148-150`). -/
@[expose] def reverseProfile (I : SRIInstance) (M : SRIMatching) : List ℕ :=
  (I.profile M).reverse

/-- Number of agents matched to their first choice (`rank = 1`) in `M`. -/
@[expose] def firstChoiceCount (I : SRIInstance) (M : SRIMatching) : ℕ :=
  I.countRank M 1

/-- Egalitarian cost `c(M) = ∑_{a ∈ A*} rank(a, M(a))` (`main.tex:156-158`). -/
@[expose] def matchingCost (I : SRIInstance) (M : SRIMatching) : ℕ :=
  (List.range I.numAgents).foldl (fun acc a =>
    match M.ofPartner a with
    | some b => acc + I.rank a b
    | none => acc) 0

/-- Regret `r(M) = max_{a ∈ A*} rank(a, M(a))`
(`0` if no agents are matched; `main.tex:164-166`). -/
@[expose] def regret (I : SRIInstance) (M : SRIMatching) : ℕ :=
  (List.range I.numAgents).foldl (fun acc a =>
    max acc (match M.ofPartner a with | some b => I.rank a b | none => 0)) 0

/-- Boolean test for whether `a` strictly prefers `b` to `c`. -/
@[expose] def prefersBool (I : SRIInstance) (a b c : ℕ) : Bool :=
  decide (b ∈ I.prefList a) && decide (c ∈ I.prefList a) &&
    decide ((I.prefList a).idxOf b < (I.prefList a).idxOf c)

/-- Boolean test for whether `a` prefers `b` over optional partner `p`. -/
@[expose] def prefersOptBool (I : SRIInstance) (a b : ℕ) (p : Option ℕ) : Bool :=
  match p with
  | none => decide (b ∈ I.prefList a)
  | some c => I.prefersBool a b c

/-- Boolean test for whether `{a, b}` is a blocking pair of `M`. -/
@[expose] def isBlockingPairBool (I : SRIInstance) (M : SRIMatching) (a b : ℕ) : Bool :=
  decide (a ≠ b) && decide (a < I.numAgents) && decide (b < I.numAgents) &&
    decide (b ∈ I.prefList a) && decide (a ∈ I.prefList b) &&
    I.prefersOptBool a b (M.ofPartner a) && I.prefersOptBool b a (M.ofPartner b)

/-- Number of unordered blocking pairs `{a, b}` (`a < b`) of matching `M`. -/
@[expose] def blockingPairCount (I : SRIInstance) (M : SRIMatching) : ℕ :=
  (List.range I.numAgents).foldl (fun acc a =>
    acc + (List.range I.numAgents).countP (fun b =>
      decide (a < b) && I.isBlockingPairBool M a b)) 0

/-- Non-strict lexicographic order `xs ≤ₗ ys` on natural-number lists. -/
@[expose] def ListLexLe (xs ys : List ℕ) : Prop :=
  xs = ys ∨ List.Lex (· < ·) xs ys

/-- Computable lexicographic `≤` on `List ℕ`. -/
@[expose] def listLexLeBool : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if x = y then listLexLeBool xs ys
    else false

theorem listLexLeBool_eq_true_iff (xs ys : List ℕ) :
    listLexLeBool xs ys = true ↔ ListLexLe xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [listLexLeBool, ListLexLe]
    | cons y ys =>
      simp only [listLexLeBool, ListLexLe, reduceCtorEq, false_or, true_iff]
      exact List.Lex.nil
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [listLexLeBool, ListLexLe, reduceCtorEq, false_or, Bool.false_eq_true, false_iff]
      intro h; cases h
    | cons y ys =>
      simp only [listLexLeBool]
      by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte, true_iff]
        exact Or.inr (List.Lex.rel hlt)
      · by_cases hEq : x = y
        · subst hEq
          simp only [hlt, ↓reduceIte, ih ys, ListLexLe]
          constructor
          · rintro (rfl | hlex)
            · exact Or.inl rfl
            · exact Or.inr (List.Lex.cons hlex)
          · rintro (h | hlex)
            · cases h; exact Or.inl rfl
            · cases hlex with
              | rel h => exact absurd h hlt
              | cons h => exact Or.inr h
        · simp only [hlt, hEq, ↓reduceIte, Bool.false_eq_true, false_iff, ListLexLe]
          rintro (h | hlex)
          · cases h; exact hEq rfl
          · cases hlex with
            | rel h => exact hlt h
            | cons _ => exact hEq rfl

private theorem listLex_trans {xs ys zs : List ℕ}
    (h1 : List.Lex (· < ·) xs ys) (h2 : List.Lex (· < ·) ys zs) :
    List.Lex (· < ·) xs zs := by
  induction h1 generalizing zs with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hxy =>
    cases h2 with
    | rel hyz => exact List.Lex.rel (Nat.lt_trans hxy hyz)
    | cons _ => exact List.Lex.rel hxy
  | cons _ ih =>
    cases h2 with
    | rel hyz => exact List.Lex.rel hyz
    | cons h2' => exact List.Lex.cons (ih h2')

private theorem listLex_irrefl (xs : List ℕ) : ¬ List.Lex (· < ·) xs xs := by
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact Nat.lt_irrefl x hlt
    | cons htail => exact ih htail

theorem ListLexLe.refl (xs : List ℕ) : ListLexLe xs xs := Or.inl rfl

theorem ListLexLe.trans {xs ys zs : List ℕ} (h1 : ListLexLe xs ys) (h2 : ListLexLe ys zs) :
    ListLexLe xs zs := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (listLex_trans h1 h2)

theorem ListLexLe.total (xs ys : List ℕ) : ListLexLe xs ys ∨ ListLexLe ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inl (Or.inl rfl)
    | cons _ _ => exact Or.inl (Or.inr List.Lex.nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons y ys =>
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (Or.inr (List.Lex.rel hlt))
      · rcases ih ys with (rfl | h) | (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (List.Lex.cons h))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel hgt))

theorem ListLexLe.antisymm {xs ys : List ℕ} (h1 : ListLexLe xs ys) (h2 : ListLexLe ys xs) :
    xs = ys := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact False.elim (listLex_irrefl _ (listLex_trans h1 h2))

theorem ListLexLe.head_le {x y : ℕ} {xs ys : List ℕ}
    (h : ListLexLe (x :: xs) (y :: ys)) : x ≤ y := by
  rcases h with hEq | hlex
  · cases hEq; exact le_rfl
  · cases hlex with
    | rel hlt => exact Nat.le_of_lt hlt
    | cons _ => exact le_rfl

/-- A rank-maximal stable matching (`main.tex:144-146`): stable with lexicographically maximum
profile. -/
@[expose] def IsRankMaximal (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsStable M ∧ ∀ M', I.IsStable M' → ListLexLe (I.profile M') (I.profile M)

/-- A generous stable matching (`main.tex:148-150`): stable with lexicographically minimum
reverse profile. -/
@[expose] def IsGenerous (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsStable M ∧ ∀ M', I.IsStable M' → ListLexLe (I.reverseProfile M) (I.reverseProfile M')

/-- A first-choice-maximal stable matching (`main.tex:152-154`): stable maximizing the number of
first choices. -/
@[expose] def IsFirstChoiceMaximal (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsStable M ∧ ∀ M', I.IsStable M' → I.firstChoiceCount M' ≤ I.firstChoiceCount M

/-- An egalitarian stable matching (`main.tex:160-162`): stable minimizing `matchingCost`. -/
@[expose] def IsEgalitarian (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsStable M ∧ ∀ M', I.IsStable M' → I.matchingCost M ≤ I.matchingCost M'

/-- A minimum-regret stable matching (`main.tex:168-170`): stable minimizing `regret`. -/
@[expose] def IsMinRegret (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsStable M ∧ ∀ M', I.IsStable M' → I.regret M ≤ I.regret M'

/-- Minimum regret `R(I)` over all stable matchings of `I` (`0` if `I` has no stable matching). -/
noncomputable def minRegret (I : SRIInstance) : ℕ :=
  sInf { r : ℕ | ∃ M, I.IsStable M ∧ I.regret M = r }

/-- An almost-stable matching (`main.tex:172-174`): a matching minimizing the number of blocking
pairs over all matchings of `I`. -/
@[expose] def IsAlmostStable (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsMatching M ∧ ∀ M', I.IsMatching M' → I.blockingPairCount M ≤ I.blockingPairCount M'

/-- An LC-optimal stable matching: a minimum-regret stable matching minimizing the number of
`R`-th choices (`main.tex:553-559`). -/
@[expose] def IsLCOptimal (I : SRIInstance) (M : SRIMatching) : Prop :=
  I.IsMinRegret M ∧ ∀ M', I.IsMinRegret M' →
    I.countRank M (I.regret M) ≤ I.countRank M' (I.regret M')

/-- Weighted cost `∑_{a ∈ A*} c(a, M(a))` for Optimal SRI (`main.tex:860-862`). -/
@[expose] def weightedCost (I : SRIInstance) (c : ℕ → ℕ → ℕ) (M : SRIMatching) : ℕ :=
  (List.range I.numAgents).foldl (fun acc a =>
    match M.ofPartner a with
    | some b => acc + c a b
    | none => acc) 0

/-- The U-shaped cost condition ([TeoSethuraman1997]; `main.tex:864-870`): for each agent `i`,
there is a pivot position `k` on `i`'s preference list such that `c(i, ·)` is non-increasing up
to `k` and non-decreasing from `k` onward. -/
@[expose] def IsUShaped (I : SRIInstance) (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < I.numAgents, ∃ k ≤ (I.prefList i).length,
    (∀ a b, (ha : a < (I.prefList i).length) → (hb : b < (I.prefList i).length) →
      a ≤ b → b ≤ k → c i (I.prefList i)[b] ≤ c i (I.prefList i)[a]) ∧
    (∀ a b, (ha : a < (I.prefList i).length) → (hb : b < (I.prefList i).length) →
      k ≤ a → a ≤ b → c i (I.prefList i)[a] ≤ c i (I.prefList i)[b])

/-! ### Key relationships between criteria and statistics -/

theorem prefersBool_eq_true_iff {I : SRIInstance} {a b c : ℕ} :
    I.prefersBool a b c = true ↔ I.Prefers a b c := by
  simp [prefersBool, Prefers, and_assoc]

theorem prefersOptBool_eq_true_iff {I : SRIInstance} {a b : ℕ} {p : Option ℕ} :
    I.prefersOptBool a b p = true ↔ I.PrefersOpt a b p := by
  cases p with
  | none => simp [prefersOptBool, PrefersOpt]
  | some c =>
    simp only [prefersOptBool, PrefersOpt, prefersBool_eq_true_iff]
    exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩

theorem isBlockingPairBool_eq_true_iff {I : SRIInstance} {M : SRIMatching} {a b : ℕ} :
    I.isBlockingPairBool M a b = true ↔ I.IsBlockingPair M a b := by
  simp only [isBlockingPairBool, IsBlockingPair, Acceptable, FindsAcceptable,
    Bool.and_eq_true, decide_eq_true_eq, prefersOptBool_eq_true_iff]
  tauto

private theorem foldl_add_zero (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem foldl_add_eq_zero_iff (l : List ℕ) (f : ℕ → ℕ) :
    l.foldl (fun acc x => acc + f x) 0 = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_zero xs f (f x), Nat.add_eq_zero_iff, ih]
    simp

theorem blockingPairCount_eq_zero_iff {I : SRIInstance} {M : SRIMatching} :
    I.blockingPairCount M = 0 ↔
      ∀ a < I.numAgents, ∀ b < I.numAgents, ¬ I.IsBlockingPair M a b := by
  unfold blockingPairCount
  rw [foldl_add_eq_zero_iff]
  simp only [List.mem_range, List.countP_eq_zero, Bool.and_eq_true, decide_eq_true_eq,
    isBlockingPairBool_eq_true_iff, not_and]
  constructor
  · intro h a ha b hb hbp
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact h a ha b hb hlt hbp
    · exact hbp.1 rfl
    · exact h b hb a ha hgt hbp.symm
  · intro h a ha b hb _ hbp
    exact h a ha b hb hbp

/-- Every stable matching has zero blocking pairs and is therefore almost-stable
(`main.tex:172-174`). -/
theorem isAlmostStable_of_isStable {I : SRIInstance} {M : SRIMatching} (hM : I.IsStable M) :
    I.IsAlmostStable M := by
  refine ⟨hM.1, fun M' _ => ?_⟩
  rw [blockingPairCount_eq_zero_iff.mpr hM.2]
  exact Nat.zero_le _

/-- Every rank-maximal stable matching is first-choice-maximal (`main.tex:504`). -/
theorem IsRankMaximal.isFirstChoiceMaximal {I : SRIInstance} {M : SRIMatching}
    (h : I.IsRankMaximal M) : I.IsFirstChoiceMaximal M := by
  refine ⟨h.1, fun M' hM' => ?_⟩
  by_cases hL : I.maxPrefLen = 0
  · have hzero : ∀ N, I.firstChoiceCount N = 0 := by
      intro N
      unfold firstChoiceCount countRank
      rw [List.countP_eq_zero]
      intro a _
      cases hN : N.ofPartner a with
      | none => simp
      | some b =>
        have hle := I.rank_le_maxPrefLen a b
        rw [hL] at hle
        simp [Nat.le_zero.mp hle]
    rw [hzero M', hzero M]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hL
    have hlex := h.2 M' hM'
    unfold profile at hlex
    rw [hk, List.range_succ_eq_map, List.map_cons, List.map_cons] at hlex
    exact hlex.head_le

theorem regret_eq_zero_or_exists {I : SRIInstance} {M : SRIMatching} :
    (∀ a < I.numAgents, ∀ b, M.ofPartner a = some b → I.rank a b ≤ I.regret M) ∧
    (I.regret M = 0 ∨
      ∃ a < I.numAgents, ∃ b, M.ofPartner a = some b ∧ I.rank a b = I.regret M) := by
  let f : ℕ → ℕ := fun a => match M.ofPartner a with | some b => I.rank a b | none => 0
  have haux : ∀ (l : List ℕ) (init : ℕ),
      (init ≤ l.foldl (fun acc a => max acc (f a)) init) ∧
      (∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init) ∧
      (l.foldl (fun acc a => max acc (f a)) init = init ∨
        ∃ a ∈ l, f a = l.foldl (fun acc a => max acc (f a)) init) := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨le_rfl, (fun _ h => nomatch h), Or.inl rfl⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := ih (max init (f x))
      refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | hxs
        · exact le_trans (le_max_right _ _) h1
        · exact h2 a hxs
      · rcases h3 with hEq | ⟨a, ha, hfa⟩
        · rcases max_choice init (f x) with hm | hm
          · exact Or.inl (hEq.trans hm)
          · exact Or.inr ⟨x, by simp, (hEq.trans hm).symm⟩
        · exact Or.inr ⟨a, by simp [ha], hfa⟩
  obtain ⟨_, hle, hex⟩ := haux (List.range I.numAgents) 0
  refine ⟨?_, ?_⟩
  · intro a ha b hab
    have h := hle a (List.mem_range.mpr ha)
    simpa [f, hab, regret] using h
  · rcases hex with h0 | ⟨a, ha, hfa⟩
    · exact Or.inl h0
    · by_cases hr0 : I.regret M = 0
      · exact Or.inl hr0
      · right
        have ha' : a < I.numAgents := List.mem_range.mp ha
        cases hab : M.ofPartner a with
        | none =>
          simp only [f, hab] at hfa
          exact absurd hfa.symm hr0
        | some b =>
          simp only [f, hab] at hfa
          exact ⟨a, ha', b, hab, hfa⟩

theorem rank_le_regret {I : SRIInstance} {M : SRIMatching} {a b : ℕ}
    (ha : a < I.numAgents) (hab : M.ofPartner a = some b) :
    I.rank a b ≤ I.regret M :=
  regret_eq_zero_or_exists.1 a ha b hab

theorem regret_le_of_forall {I : SRIInstance} {M : SRIMatching} {R : ℕ}
    (h : ∀ a < I.numAgents, ∀ b, M.ofPartner a = some b → I.rank a b ≤ R) :
    I.regret M ≤ R := by
  rcases regret_eq_zero_or_exists.2 with h0 | ⟨a, ha, b, hab, hEq⟩
  · rw [h0]; exact Nat.zero_le R
  · rw [← hEq]; exact h a ha b hab

theorem regret_le_maxPrefLen {I : SRIInstance} (M : SRIMatching) :
    I.regret M ≤ I.maxPrefLen :=
  regret_le_of_forall fun a _ b _ => I.rank_le_maxPrefLen a b

theorem countRank_eq_zero_of_regret_lt {I : SRIInstance} {M : SRIMatching} {r : ℕ}
    (hr : I.regret M < r) : I.countRank M r = 0 := by
  unfold countRank
  rw [List.countP_eq_zero]
  intro a ha
  have ha' : a < I.numAgents := List.mem_range.mp ha
  cases hab : M.ofPartner a with
  | none => simp
  | some b =>
    have hle := I.rank_le_regret ha' hab
    simp [show I.rank a b ≠ r by omega]

theorem countRank_pos_of_regret_pos {I : SRIInstance} {M : SRIMatching}
    (hpos : 0 < I.regret M) : 0 < I.countRank M (I.regret M) := by
  rcases regret_eq_zero_or_exists.2 with h0 | ⟨a, ha, b, hab, hEq⟩
  · exact absurd h0 (Nat.ne_of_gt hpos)
  · unfold countRank
    rw [List.countP_pos_iff]
    refine ⟨a, List.mem_range.mpr ha, ?_⟩
    rw [hab]
    dsimp only
    rw [hEq]
    simp

private theorem reverseProfile_getElem {I : SRIInstance} (M : SRIMatching)
    {j : ℕ} (hj : j < I.maxPrefLen) :
    (I.reverseProfile M)[j]'(by simp [reverseProfile, profile, hj]) =
      I.countRank M (I.maxPrefLen - j) := by
  simp only [reverseProfile, profile, List.getElem_reverse, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  congr 1
  omega

private theorem listLexLe_eq_len_iff {xs ys : List ℕ} (hlen : xs.length = ys.length) :
    ListLexLe xs ys ↔
      xs = ys ∨ ∃ (j : ℕ) (hjx : j < xs.length) (hjy : j < ys.length),
        (∀ i (hix : i < xs.length) (hiy : i < ys.length), i < j → xs[i] = ys[i]) ∧
        xs[j] < ys[j] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [ListLexLe]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      constructor
      · rintro (hEq | hlex)
        · exact Or.inl hEq
        · cases hlex with
          | rel hlt =>
            exact Or.inr ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _,
              fun _ _ _ hi => absurd hi (Nat.not_lt_zero _), hlt⟩
          | cons htail =>
            rcases (ih hlen').mp (Or.inr htail) with rfl | ⟨j, hjx, hjy, hpre, hlt⟩
            · exact Or.inl rfl
            · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hjx, Nat.succ_lt_succ hjy, ?_, hlt⟩
              intro i hix hiy hi
              cases i with
              | zero => rfl
              | succ i' =>
                exact hpre i' (Nat.lt_of_succ_lt_succ hix)
                  (Nat.lt_of_succ_lt_succ hiy) (Nat.lt_of_succ_lt_succ hi)
      · rintro (hEq | ⟨j, hjx, hjy, hpre, hlt⟩)
        · exact Or.inl hEq
        · cases j with
          | zero => exact Or.inr (List.Lex.rel hlt)
          | succ j' =>
            have hxy : x = y :=
              hpre 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            subst hxy
            have htail : ListLexLe xs ys := (ih hlen').mpr <| Or.inr
              ⟨j', Nat.lt_of_succ_lt_succ hjx, Nat.lt_of_succ_lt_succ hjy,
                fun i hix hiy hi => hpre (i + 1) (Nat.succ_lt_succ hix) (Nat.succ_lt_succ hiy)
                  (Nat.succ_lt_succ hi), hlt⟩
            rcases htail with rfl | hl
            · exact Or.inl rfl
            · exact Or.inr (List.Lex.cons hl)

/-- Every generous stable matching is a minimum-regret stable matching and minimizes the number
of `R`-th choices (i.e., is `LC`-optimal; `main.tex:605`). -/
theorem IsGenerous.isLCOptimal {I : SRIInstance} {M : SRIMatching} (h : I.IsGenerous M) :
    I.IsLCOptimal M := by
  have hlen : ∀ N, (I.reverseProfile N).length = I.maxPrefLen := fun N => by
    simp [reverseProfile, profile]
  have hminReg : I.IsMinRegret M := by
    refine ⟨h.1, fun M' hM' => ?_⟩
    by_contra hgt
    have hlt : I.regret M' < I.regret M := Nat.lt_of_not_ge hgt
    have hR_le : I.regret M ≤ I.maxPrefLen := I.regret_le_maxPrefLen M
    have hR_pos : 0 < I.regret M := by omega
    have hlex := h.2 M' hM'
    rw [listLexLe_eq_len_iff (by rw [hlen, hlen])] at hlex
    let j₀ := I.maxPrefLen - I.regret M
    have hj₀ : j₀ < I.maxPrefLen := by omega
    have hM_j0 : 0 < (I.reverseProfile M)[j₀]'(by rw [hlen]; exact hj₀) := by
      rw [reverseProfile_getElem M hj₀]
      have hsub : I.maxPrefLen - j₀ = I.regret M := by omega
      rw [hsub]
      exact countRank_pos_of_regret_pos hR_pos
    have hM'_j0 : (I.reverseProfile M')[j₀]'(by rw [hlen]; exact hj₀) = 0 := by
      rw [reverseProfile_getElem M' hj₀]
      exact countRank_eq_zero_of_regret_lt (by omega)
    rcases hlex with hEq | ⟨j, hjM, hjM', hpre, hjlt⟩
    · have hget : (I.reverseProfile M)[j₀]'(by rw [hlen]; exact hj₀) =
          (I.reverseProfile M')[j₀]'(by rw [hlen]; exact hj₀) := by
        have := congrArg (fun l => l[j₀]?) hEq
        rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj₀),
          List.getElem?_eq_getElem (by rw [hlen]; exact hj₀)] at this
        exact Option.some.inj this
      omega
    · have hj_le : j < I.maxPrefLen := by rwa [hlen] at hjM
      rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
      · have h1 : (I.reverseProfile M)[j]'(by rw [hlen]; exact hj_le) = 0 := by
          rw [reverseProfile_getElem M hj_le]
          exact countRank_eq_zero_of_regret_lt (by omega)
        have h2 : (I.reverseProfile M')[j]'(by rw [hlen]; exact hj_le) = 0 := by
          rw [reverseProfile_getElem M' hj_le]
          exact countRank_eq_zero_of_regret_lt (by omega)
        rw [h1, h2] at hjlt
        exact Nat.lt_irrefl 0 hjlt
      · omega
      · have hEq0 := hpre j₀ (by rw [hlen]; exact hj₀) (by rw [hlen]; exact hj₀) hj_gt
        omega
  refine ⟨hminReg, fun M' hM' => ?_⟩
  have hreg_eq : I.regret M = I.regret M' :=
    Nat.le_antisymm (hminReg.2 M' hM'.1) (hM'.2 M h.1)
  rw [← hreg_eq]
  by_cases hR0 : I.regret M = 0
  · rw [hR0]
    have hcM : I.countRank M 0 = 0 := by
      unfold countRank
      rw [List.countP_eq_zero]
      intro a _
      cases hab : M.ofPartner a with
      | none => simp
      | some b =>
        have hpos : 0 < I.rank a b := rank_pos_iff.mpr (h.1.1.acceptable hab).mem_left
        simp [Nat.ne_of_gt hpos]
    rw [hcM]
    exact Nat.zero_le _
  · have hR_pos : 0 < I.regret M := Nat.pos_of_ne_zero hR0
    have hR_le : I.regret M ≤ I.maxPrefLen := I.regret_le_maxPrefLen M
    let j₀ := I.maxPrefLen - I.regret M
    have hj₀ : j₀ < I.maxPrefLen := by omega
    have hlex := h.2 M' hM'.1
    rw [listLexLe_eq_len_iff (by rw [hlen, hlen])] at hlex
    have hsub : I.maxPrefLen - j₀ = I.regret M := by omega
    have hM_j0 : (I.reverseProfile M)[j₀]'(by rw [hlen]; exact hj₀) =
        I.countRank M (I.regret M) := by
      rw [reverseProfile_getElem M hj₀, hsub]
    have hM'_j0 : (I.reverseProfile M')[j₀]'(by rw [hlen]; exact hj₀) =
        I.countRank M' (I.regret M) := by
      rw [reverseProfile_getElem M' hj₀, hsub]
    rcases hlex with hEq | ⟨j, hjM, hjM', hpre, hjlt⟩
    · have hget : (I.reverseProfile M)[j₀]'(by rw [hlen]; exact hj₀) =
          (I.reverseProfile M')[j₀]'(by rw [hlen]; exact hj₀) := by
        have := congrArg (fun l => l[j₀]?) hEq
        rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj₀),
          List.getElem?_eq_getElem (by rw [hlen]; exact hj₀)] at this
        exact Option.some.inj this
      rw [← hM_j0, ← hM'_j0, hget]
    · have hj_le : j < I.maxPrefLen := by rwa [hlen] at hjM
      rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
      · have h1 : (I.reverseProfile M)[j]'(by rw [hlen]; exact hj_le) = 0 := by
          rw [reverseProfile_getElem M hj_le]
          exact countRank_eq_zero_of_regret_lt (by omega)
        have h2 : (I.reverseProfile M')[j]'(by rw [hlen]; exact hj_le) = 0 := by
          rw [reverseProfile_getElem M' hj_le]
          exact countRank_eq_zero_of_regret_lt (by omega)
        rw [h1, h2] at hjlt
        exact absurd hjlt (Nat.lt_irrefl 0)
      · rw [← hM_j0, ← hM'_j0]
        exact Nat.le_of_lt hjlt
      · have hEq0 := hpre j₀ (by rw [hlen]; exact hj₀) (by rw [hlen]; exact hj₀) hj_gt
        rw [← hM_j0, ← hM'_j0, hEq0]

/-- `minRegret` equals the regret of any minimum-regret stable matching. -/
theorem IsMinRegret.regret_eq_minRegret {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMinRegret M) : I.regret M = I.minRegret := by
  unfold minRegret
  apply le_antisymm
  · exact le_csInf ⟨I.regret M, M, hM.1, rfl⟩ (fun _ ⟨M', hM', hr⟩ => hr ▸ hM.2 M' hM')
  · exact Nat.sInf_le ⟨M, hM.1, rfl⟩

/-- Any instance admitting a stable matching admits a minimum-regret stable matching. -/
theorem exists_isMinRegret_of_admits {I : SRIInstance} (h : I.AdmitsStableMatching) :
    ∃ M, I.IsMinRegret M := by
  have hne : ({ r : ℕ | ∃ M, I.IsStable M ∧ I.regret M = r }).Nonempty := by
    obtain ⟨M, hM⟩ := h
    exact ⟨I.regret M, M, hM, rfl⟩
  obtain ⟨M, hM, hr⟩ := Nat.sInf_mem hne
  refine ⟨M, hM, fun M' hM' => ?_⟩
  rw [hr]
  exact Nat.sInf_le ⟨M', hM', rfl⟩

/-! ### Binary encodings and decision problems (Sections 3 and 4) -/

/-- Binary encoding of an SRI instance as a framed list of framed lists of binary naturals. -/
@[expose] def encSRIInstance : SRIInstance ↪ List Bool where
  toFun I := encList (encList encNat) I.prefs
  inj' := fun _ _ h => SRIInstance.ext ((encList (encList encNat)).injective h)

/-- Binary encoding of an SRI matching as a framed list of optional binary naturals. -/
@[expose] def encSRIMatching : SRIMatching ↪ List Bool where
  toFun M := encList (encOption encNat) M.partner
  inj' := fun _ _ h => SRIMatching.ext ((encList (encOption encNat)).injective h)

/-- Encoding of an SRI decision instance paired with a natural-number threshold `(I, K)`. -/
abbrev encSRINat : (SRIInstance × ℕ) ↪ List Bool :=
  encPair encSRIInstance encNat

/-- Encoding of an SRI decision instance paired with a profile threshold `(I, q)`. -/
abbrev encSRIProfile : (SRIInstance × List ℕ) ↪ List Bool :=
  encPair encSRIInstance (encList encNat)

theorem numAgents_le_length_encSRIInstance (I : SRIInstance) :
    I.numAgents ≤ (encSRIInstance I).length :=
  SizedListEncoding.length_le (encA := encList encNat) (encL := encList (encList encNat)) I.prefs

@[fun_prop]
theorem computableInPolyTime_prefs :
    ComputableInPolyTime SRIInstance.prefs encSRIInstance (encList (encList encNat)) :=
  ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := encSRIInstance))
    fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_mkSRIInstance :
    ComputableInPolyTime SRIInstance.mk (encList (encList encNat)) encSRIInstance :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.id' (encIn := encList (encList encNat))) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_partner :
    ComputableInPolyTime SRIMatching.partner encSRIMatching (encList (encOption encNat)) :=
  ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := encSRIMatching))
    fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_mkSRIMatching :
    ComputableInPolyTime SRIMatching.mk (encList (encOption encNat)) encSRIMatching :=
  ComputableInPolyTime.of_enc_eq
    (ComputableInPolyTime.id' (encIn := encList (encOption encNat))) fun _ => rfl

/-- `FC-DEC-SRI` (`main.tex:186-188`): decide whether a well-formed SRI instance `I` admits a
stable matching with at least `K` first choices. -/
@[expose] def FCDecSRI : Set (SRIInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ ∃ M, p.1.IsStable M ∧ p.2 ≤ p.1.firstChoiceCount M }

/-- `3-FC-DEC-SRI` (`main.tex:186-188`): `FC-DEC-SRI` restricted to preference lists of length
at most `3`. -/
@[expose] def ThreeFCDecSRI : Set (SRIInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ p.1.HasMaxPrefLen 3 ∧
      ∃ M, p.1.IsStable M ∧ p.2 ≤ p.1.firstChoiceCount M }

/-- `3-RM-DEC-SRI` (`main.tex:495-505`): decide whether a well-formed SRI instance with list length
at most `3` admits a stable matching with profile lexicographically `≥ q`. -/
@[expose] def ThreeRMDecSRI : Set (SRIInstance × List ℕ) :=
  { p | p.1.IsWellFormed ∧ p.1.HasMaxPrefLen 3 ∧ p.2.length = p.1.maxPrefLen ∧
      ∃ M, p.1.IsStable M ∧ ListLexLe p.2 (p.1.profile M) }

/-- `3-GEN-DEC-SRI` (`main.tex:510-526`): decide whether a well-formed SRI instance with list
length at most `3` admits a stable matching with reverse profile lexicographically `≤ q`. -/
@[expose] def ThreeGenDecSRI : Set (SRIInstance × List ℕ) :=
  { p | p.1.IsWellFormed ∧ p.1.HasMaxPrefLen 3 ∧ p.2.length = p.1.maxPrefLen ∧
      ∃ M, p.1.IsStable M ∧ ListLexLe (p.1.reverseProfile M) p.2 }

/-- `LC-DEC-SRI` (`main.tex:553-555`): decide whether a well-formed SRI instance `I` with minimum
regret `R` admits a stable matching with regret `R` and at most `K` `R`-th choices. -/
@[expose] def LCDecSRI : Set (SRIInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ ∃ M, p.1.IsMinRegret M ∧ p.1.countRank M (p.1.regret M) ≤ p.2 }

/-- `3-LC-DEC-SRI` (`main.tex:561-563`): `LC-DEC-SRI` restricted to preference lists of length
at most `3`. -/
@[expose] def ThreeLCDecSRI : Set (SRIInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ p.1.HasMaxPrefLen 3 ∧ p ∈ LCDecSRI }

/-- `EGAL-SRI-DEC` (`main.tex:618-620`): decide whether a well-formed SRI instance `I` admits a
stable matching with cost at most `K`. -/
@[expose] def EgalDecSRI : Set (SRIInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ ∃ M, p.1.IsStable M ∧ p.1.matchingCost M ≤ p.2 }

/-- `3-EGAL-SRI-DEC` (`main.tex:610-622`): `EGAL-SRI-DEC` restricted to preference lists of length
at most `3`. -/
@[expose] def ThreeEgalDecSRI : Set (SRIInstance × ℕ) :=
  { p | p.1.IsWellFormed ∧ p.1.HasMaxPrefLen 3 ∧ p ∈ EgalDecSRI }

/-! ### Executable predicates and certificate decoding -/

/-- Executable check for `SRIInstance.IsWellFormed`. -/
@[expose] def isWellFormedBool (I : SRIInstance) : Bool :=
  let n := I.prefs.length
  (List.range n).all fun i =>
    let li := I.prefs.getD i []
    decide li.Nodup &&
    li.all (fun j =>
      decide (j < n) && decide (j ≠ i) && decide (i ∈ I.prefs.getD j []))

theorem isWellFormedBool_eq_true_iff (I : SRIInstance) :
    isWellFormedBool I = true ↔ I.IsWellFormed := by
  unfold isWellFormedBool IsWellFormed numAgents prefList
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i hi => (h i hi).1, fun i hi j hj => ?_, fun i hi j hj => ?_⟩
    · exact ((h i hi).2 j hj).1
    · exact ⟨fun hmem => ((h i hi).2 j hmem).2, fun hmem => ((h j hj).2 i hmem).2⟩
  · rintro ⟨hnodup, hbounds, hsymm⟩ i hi
    refine ⟨hnodup i hi, fun j hj => ?_⟩
    obtain ⟨hjlt, hjne⟩ := hbounds i hi j hj
    exact ⟨⟨hjlt, hjne⟩, (hsymm i hi j hjlt).mp hj⟩

/-- Executable check for `SRIInstance.HasMaxPrefLen L`. -/
@[expose] def hasMaxPrefLenBool (L : ℕ) (I : SRIInstance) : Bool :=
  I.prefs.all fun l => decide (l.length ≤ L)

theorem hasMaxPrefLenBool_eq_true_iff (L : ℕ) (I : SRIInstance) :
    hasMaxPrefLenBool L I = true ↔ I.HasMaxPrefLen L := by
  simp [hasMaxPrefLenBool, HasMaxPrefLen]

/-- Executable check for `SRIInstance.IsMatching`. -/
@[expose] def isMatchingBool (I : SRIInstance) (M : SRIMatching) : Bool :=
  decide (M.partner.length = I.numAgents) &&
  (List.range I.numAgents).all fun a =>
    match M.ofPartner a with
    | none => true
    | some b =>
      decide (a ≠ b) && decide (b < I.numAgents) &&
        decide (b ∈ I.prefList a) && decide (a ∈ I.prefList b) &&
        decide (M.ofPartner b = some a)

theorem isMatchingBool_eq_true_iff (I : SRIInstance) (M : SRIMatching) :
    isMatchingBool I M = true ↔ I.IsMatching M := by
  unfold isMatchingBool IsMatching
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun a ha b hab => ?_⟩
    have h := hall a ha
    rw [hab] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, ⟨⟨ha, h.1.1.2⟩, ⟨h.1.1.1.2, h.1.2⟩⟩, h.2⟩
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun a ha => ?_⟩
    cases hab : M.ofPartner a with
    | none => rfl
    | some b =>
      obtain ⟨hne, hacc, hsym⟩ := hall a ha b hab
      simp [hne, hacc.lt_right, hacc.mem_left, hacc.mem_right, hsym]

/-- Executable check for `SRIInstance.IsStable`. -/
@[expose] def isStableBool (I : SRIInstance) (M : SRIMatching) : Bool :=
  isMatchingBool I M &&
  (List.range I.numAgents).all fun a =>
    (List.range I.numAgents).all fun b =>
      !(I.isBlockingPairBool M a b)

theorem isStableBool_eq_true_iff (I : SRIInstance) (M : SRIMatching) :
    isStableBool I M = true ↔ I.IsStable M := by
  unfold isStableBool IsStable
  simp only [Bool.and_eq_true, isMatchingBool_eq_true_iff, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isBlockingPairBool_eq_true_iff]

/-- Decode a matching on `n` agents from an `n * n` adjacency bit-matrix certificate `w`. -/
@[expose] def decodeMatching (n : ℕ) (w : List Bool) : SRIMatching :=
  ⟨(List.range n).map fun a => (List.range n).find? fun b => w.getD (a * n + b) false⟩

/-- Encode any matching `M` on `n` agents as an `n * n` bit-matrix certificate. -/
@[expose] def encodeMatchingBits (n : ℕ) (M : SRIMatching) : List Bool :=
  (List.range (n * n)).map fun idx => decide (M.ofPartner (idx / n) = some (idx % n))

theorem length_encodeMatchingBits (n : ℕ) (M : SRIMatching) :
    (encodeMatchingBits n M).length = n * n := by
  simp [encodeMatchingBits]

theorem decodeMatching_encodeMatchingBits {I : SRIInstance} {M : SRIMatching}
    (hM : I.IsMatching M) :
    decodeMatching I.numAgents (encodeMatchingBits I.numAgents M) = M := by
  apply SRIMatching.ext
  apply List.ext_getElem
  · simp [decodeMatching, hM.1]
  · intro a ha₁ ha₂
    simp only [decodeMatching, List.getElem_map, List.getElem_range]
    have ha : a < I.numAgents := by simpa [decodeMatching] using ha₁
    have hget : ∀ b < I.numAgents,
        (encodeMatchingBits I.numAgents M).getD (a * I.numAgents + b) false =
          decide (M.ofPartner a = some b) := by
      intro b hb
      have hidx : a * I.numAgents + b < (encodeMatchingBits I.numAgents M).length := by
        rw [length_encodeMatchingBits]
        have : (a + 1) * I.numAgents ≤ I.numAgents * I.numAgents :=
          Nat.mul_le_mul_right _ ha
        nlinarith
      rw [List.getD_eq_getElem _ _ hidx]
      simp only [encodeMatchingBits, List.getElem_map, List.getElem_range]
      have hn : 0 < I.numAgents := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
      have hdiv : (a * I.numAgents + b) / I.numAgents = a := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb,
          Nat.zero_add]
      have hmod : (a * I.numAgents + b) % I.numAgents = b := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      rw [hdiv, hmod]
    have hMa : M.partner[a] = M.ofPartner a :=
      (List.getD_eq_getElem M.partner none ha₂).symm
    rw [hMa]
    cases hab : M.ofPartner a with
    | none =>
      rw [List.find?_eq_none]
      intro b hb
      rw [hget b (List.mem_range.mp hb), hab]
      simp
    | some b =>
      have hb_lt : b < I.numAgents := hM.partner_lt hab
      rw [List.find?_eq_some_iff_append]
      refine ⟨by rw [hget b hb_lt, hab]; simp,
        List.range b, (List.range (I.numAgents - b - 1)).map (fun k => b + 1 + k), ?_, ?_⟩
      · apply List.ext_getElem
        · simp only [List.length_range, List.length_append, List.length_cons, List.length_map]
          omega
        · intro i hi₁ hi₂
          have hi_lt : i < I.numAgents := by simpa only [List.length_range] using hi₁
          simp only [List.getElem_range]
          by_cases hib : i < b
          · rw [List.getElem_append_left (by simp [hib]), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_range]
            by_cases hieq : i = b
            · subst hieq; simp
            · have h1 : (b :: (List.range (I.numAgents - b - 1)).map (fun k => b + 1 + k))[i - b]'(
                  by simp only [List.length_cons, List.length_map, List.length_range]; omega) =
                ((List.range (I.numAgents - b - 1)).map (fun k => b + 1 + k))[i - b - 1]'(
                  by simp only [List.length_map, List.length_range]; omega) := by
                rw [List.getElem_cons]
                simp only [show i - b ≠ 0 by omega, ↓reduceDIte]
              rw [h1, List.getElem_map, List.getElem_range]
              omega
      · intro c hc
        have hc_lt : c < b := List.mem_range.mp hc
        rw [hget c (Nat.lt_trans hc_lt hb_lt), hab]
        simp [Ne.symm (Nat.ne_of_lt hc_lt)]

end SRIInstance

end Papers.arxiv_2110_02555
