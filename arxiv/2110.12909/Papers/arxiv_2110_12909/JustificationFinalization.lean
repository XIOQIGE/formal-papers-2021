module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Cassez, Joanne Fuller, Aditya
   Asgaonkar, "Formal Verification of the Ethereum 2.0 Beacon Chain", arXiv:2110.12909,
   https://arxiv.org/abs/2110.12909. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2110_12909.BlockTree

import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# GasperFFG Justification, Finalisation, and Accountable Safety on the Block-Tree
(`arXiv:2110.12909`, §2.3, §4.3)

This module formalizes GasperFFG justification, `k`-finalisation, slashing conditions (double-vote
and surround-vote), quorum intersection, and accountable safety for a fixed finite validator set
operating directly over the verified `WellFormedBlockTree` `BlockStore` (`main.tex:467, 1092-1106`).

## Main definitions

* `IsAncestor` and `Conflicts`: block-tree ancestry and fork-conflict relations derived from
  `BlockStore.ParentRel`.
* `FFGVote`, `votersFor`, `SupermajorityLink`: FFG attestations and `≥ 2/3`-stake supermajority
  links on a `BlockStore`.
* `IsDoubleVoter`, `IsSurroundVoter`, `IsSlashable`, `slashableValidators`: Casper/Gasper FFG
  slashing conditions.
* `Justified` and `KFinalized`: inductive checkpoint justification and `k`-finalisation (`k ≥ 1`,
  specializing to Ethereum 2.0 Phase 0's `k = 1` and `k = 2` rules).

## Main results

* `quorum_intersection_one_third`: any two `≥ 2/3`-stake quorums intersect in `≥ 1/3` of total
  stake.
* `justified_epoch_zero_eq_genesis`: the unique justified checkpoint at epoch `0` is genesis.
* `accountable_safety`: two conflicting `k`-finalised checkpoints in a `WellFormedBlockTree` force
  at least `1/3` of total validator stake to be slashable (either double-voting or surround-voting).
* `safety_under_less_than_one_third_slashable`: whenever strictly less than `1/3` of total stake is
  slashable (`main.tex:467`), any two finalised checkpoints lie on the same chain of the block-tree.
-/

public section

namespace Papers.arxiv_2110_12909

universe u w

/-! ## Block-tree ancestry and conflict relations -/

/-- `r₁` is an ancestor of `r₂` in `store` (`r₁ ∈ ancestorChain store r₂`). -/
def IsAncestor {Root : Type u} [DecidableEq Root] (store : BlockStore Root) (r₁ r₂ : Root) : Prop :=
  r₁ ∈ ancestorChain store r₂

/-- Reflexivity of `IsAncestor`. -/
theorem isAncestor_refl {Root : Type u} [DecidableEq Root] (store : BlockStore Root) (r : Root) :
    IsAncestor store r r :=
  self_mem_ancestorChain store r

/-- Transitivity of `IsAncestor`. -/
theorem isAncestor_trans {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r₁ r₂ r₃ : Root} (h₁₂ : IsAncestor store r₁ r₂) (h₂₃ : IsAncestor store r₂ r₃) :
    IsAncestor store r₁ r₃ :=
  mem_ancestorChain_trans h₁₂ h₂₃

/-- In any `WellFormedBlockTree`, `genesisRoot` is an ancestor of every stored block. -/
theorem isAncestor_genesis {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) :
    IsAncestor store store.genesisRoot r :=
  genesis_mem_ancestorChain wf hr

/-- Two block roots conflict if neither is an ancestor of the other in `store`. -/
def Conflicts {Root : Type u} [DecidableEq Root] (store : BlockStore Root) (r₁ r₂ : Root) : Prop :=
  ¬ IsAncestor store r₁ r₂ ∧ ¬ IsAncestor store r₂ r₁

/-- Symmetry of `Conflicts`. -/
theorem Conflicts.symm {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r₁ r₂ : Root} (h : Conflicts store r₁ r₂) :
    Conflicts store r₂ r₁ :=
  ⟨h.2, h.1⟩

/-- Two distinct children of the same parent in a `WellFormedBlockTree` conflict (siblings on
distinct forks are never ancestrally related). -/
theorem conflicts_of_distinct_siblings {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r₁ r₂ p : Root}
    (hne : r₁ ≠ r₂) (h₁ : store.ParentRel r₁ p) (h₂ : store.ParentRel r₂ p) :
    Conflicts store r₁ r₂ := by
  have hnot : ∀ {a b : Root}, a ≠ b → store.ParentRel a p → store.ParentRel b p →
      ¬ IsAncestor store a b := by
    intro a b hab ha hb hanc
    rcases Relation.ReflTransGen.cases_head (mem_ancestorChain_iff.mp hanc) with
      heq | ⟨q, hbq, hqa⟩
    · exact hab heq.symm
    · have hqp : q = p := parentRel_functional hbq hb
      subst hqp
      have hle := reflTransGen_parentRel_slot_le wf hqa
      have hlt := wf.slot_lt_of_parentRel ha
      omega
  exact ⟨hnot hne h₁ h₂, hnot hne.symm h₂ h₁⟩

/-! ## FFG votes, slashing conditions, and quorum intersection -/

/-- An FFG attestation vote linking a source checkpoint to a target checkpoint. -/
@[ext]
structure FFGVote (Root : Type u) where
  /-- Source checkpoint of the vote. -/
  source : Checkpoint Root
  /-- Target checkpoint of the vote. -/
  target : Checkpoint Root
  deriving DecidableEq

/-- Validators in a fixed finite validator set `Val` who cast the vote `s ⟶ t`. -/
def votersFor {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    (votes : Val → Finset (FFGVote Root)) (s t : Checkpoint Root) : Finset Val :=
  Finset.univ.filter fun v ↦ ⟨s, t⟩ ∈ votes v

/-- Membership characterization for `votersFor`. -/
@[simp]
theorem mem_votersFor_iff {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    {votes : Val → Finset (FFGVote Root)} {s t : Checkpoint Root} {v : Val} :
    v ∈ votersFor votes s t ↔ ⟨s, t⟩ ∈ votes v := by
  unfold votersFor
  simp

/-- Slashing condition E1 (double vote): validator `v` cast two votes with equal target epoch and
distinct targets. -/
def IsDoubleVoter {Root : Type u} {Val : Type w}
    (votes : Val → Finset (FFGVote Root)) (v : Val) : Prop :=
  ∃ m₁ ∈ votes v, ∃ m₂ ∈ votes v, m₁.target.epoch = m₂.target.epoch ∧ m₁.target ≠ m₂.target

/-- Characterization of `IsDoubleVoter`. -/
theorem isDoubleVoter_iff {Root : Type u} {Val : Type w}
    {votes : Val → Finset (FFGVote Root)} {v : Val} :
    IsDoubleVoter votes v ↔
      ∃ m₁ ∈ votes v, ∃ m₂ ∈ votes v, m₁.target.epoch = m₂.target.epoch ∧ m₁.target ≠ m₂.target :=
  Iff.rfl

/-- Slashing condition E2 (surround vote): validator `v` cast a vote whose epoch span strictly
surrounds another of its votes. -/
def IsSurroundVoter {Root : Type u} {Val : Type w}
    (votes : Val → Finset (FFGVote Root)) (v : Val) : Prop :=
  ∃ m₁ ∈ votes v, ∃ m₂ ∈ votes v,
    m₁.source.epoch < m₂.source.epoch ∧ m₂.target.epoch < m₁.target.epoch

/-- Characterization of `IsSurroundVoter`. -/
theorem isSurroundVoter_iff {Root : Type u} {Val : Type w}
    {votes : Val → Finset (FFGVote Root)} {v : Val} :
    IsSurroundVoter votes v ↔
      ∃ m₁ ∈ votes v, ∃ m₂ ∈ votes v,
        m₁.source.epoch < m₂.source.epoch ∧ m₂.target.epoch < m₁.target.epoch :=
  Iff.rfl

/-- A validator is slashable if it violates either E1 (double vote) or E2 (surround vote). -/
def IsSlashable {Root : Type u} {Val : Type w}
    (votes : Val → Finset (FFGVote Root)) (v : Val) : Prop :=
  IsDoubleVoter votes v ∨ IsSurroundVoter votes v

/-- Characterization of `IsSlashable`. -/
theorem isSlashable_iff {Root : Type u} {Val : Type w}
    {votes : Val → Finset (FFGVote Root)} {v : Val} :
    IsSlashable votes v ↔ IsDoubleVoter votes v ∨ IsSurroundVoter votes v :=
  Iff.rfl

/-- Finite set of all slashable validators in a fixed validator set `Val`. -/
noncomputable def slashableValidators {Root : Type u} {Val : Type w} [Fintype Val]
    (votes : Val → Finset (FFGVote Root)) : Finset Val := by
  classical
  exact Finset.univ.filter (IsSlashable votes)

/-- Membership characterization for `slashableValidators`. -/
theorem mem_slashableValidators_iff {Root : Type u} {Val : Type w} [Fintype Val]
    {votes : Val → Finset (FFGVote Root)} {v : Val} :
    v ∈ slashableValidators votes ↔ IsSlashable votes v := by
  classical
  unfold slashableValidators
  simp

/-- **Quorum intersection (`≥ 1/3` stake)**: any two validator subsets each holding at least `2/3`
of total stake intersect in at least `1/3` of total stake. -/
theorem quorum_intersection_one_third {Val : Type w} [Fintype Val] [DecidableEq Val]
    (stake : Val → ℕ) {S₁ S₂ : Finset Val}
    (h₁ : 2 * (∑ v : Val, stake v) ≤ 3 * (∑ v ∈ S₁, stake v))
    (h₂ : 2 * (∑ v : Val, stake v) ≤ 3 * (∑ v ∈ S₂, stake v)) :
    ∑ v : Val, stake v ≤ 3 * (∑ v ∈ S₁ ∩ S₂, stake v) := by
  have hunion_inter :
      ∑ v ∈ S₁ ∪ S₂, stake v + ∑ v ∈ S₁ ∩ S₂, stake v =
        ∑ v ∈ S₁, stake v + ∑ v ∈ S₂, stake v :=
    Finset.sum_union_inter
  have hunion_le : ∑ v ∈ S₁ ∪ S₂, stake v ≤ ∑ v : Val, stake v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  linarith

/-! ## Supermajority links, justification, and `k`-finalisation -/

/-- A `≥ 2/3`-stake FFG supermajority link `s ⟶ t` on `store` for fixed validator set `Val`. -/
structure SupermajorityLink {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    (store : BlockStore Root) (stake : Val → ℕ) (votes : Val → Finset (FFGVote Root))
    (s t : Checkpoint Root) : Prop where
  /-- Source root belongs to the block-tree store. -/
  source_mem : s.root ∈ store.roots
  /-- Target root belongs to the block-tree store. -/
  target_mem : t.root ∈ store.roots
  /-- Epoch strictly advances from source to target. -/
  epoch_lt : s.epoch < t.epoch
  /-- Source block is an ancestor of the target block in `store`. -/
  ancestor : IsAncestor store s.root t.root
  /-- At least `2/3` of total stake attested to the link `s ⟶ t`. -/
  supermajority : 2 * (∑ v : Val, stake v) ≤ 3 * (∑ v ∈ votersFor votes s t, stake v)

/-- Inductive GasperFFG checkpoint justification on `store`. -/
inductive Justified {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    (store : BlockStore Root) (stake : Val → ℕ) (votes : Val → Finset (FFGVote Root)) :
    Checkpoint Root → Prop where
  /-- The genesis checkpoint `(0, genesisRoot)` is justified. -/
  | genesis : Justified store stake votes ⟨0, store.genesisRoot⟩
  /-- If `s` is justified and `s ⟶ t` is a supermajority link, then `t` is justified. -/
  | link {s t : Checkpoint Root} :
      Justified store stake votes s →
      SupermajorityLink store stake votes s t →
      Justified store stake votes t

/-- Every justified checkpoint belongs to `store.roots` in a `WellFormedBlockTree`. -/
theorem justified_mem_roots {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    {H : HashConfig Root} {store : BlockStore Root} (wf : WellFormedBlockTree H store)
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)} {c : Checkpoint Root}
    (hj : Justified store stake votes c) :
    c.root ∈ store.roots := by
  cases hj with
  | genesis => exact wf.genesis_mem
  | link _ hlink => exact hlink.target_mem

/-- The unique justified checkpoint at epoch `0` is `(0, store.genesisRoot)`. -/
theorem justified_epoch_zero_eq_genesis {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {store : BlockStore Root}
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)} {c : Checkpoint Root}
    (hj : Justified store stake votes c) (h0 : c.epoch = 0) :
    c = ⟨0, store.genesisRoot⟩ := by
  cases hj with
  | genesis => rfl
  | link _ hlink =>
    have hlt := hlink.epoch_lt
    omega

/-- Every justified checkpoint at epoch `> 0` is the target of some supermajority link from a
justified checkpoint. -/
theorem justified_exists_link_of_pos {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {store : BlockStore Root}
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)} {c : Checkpoint Root}
    (hj : Justified store stake votes c) (hpos : 0 < c.epoch) :
    ∃ s, Justified store stake votes s ∧ SupermajorityLink store stake votes s c := by
  cases hj with
  | genesis => simp at hpos
  | link hs hlink => exact ⟨_, hs, hlink⟩

/-- GasperFFG `k`-finalisation (`k ≥ 1`, covering Ethereum 2.0's `k = 1` and `k = 2` finalisation
rules): `c` is justified, each of the `k` consecutive epochs `c.epoch, ..., c.epoch + k - 1` has a
justified descendant of `c`, and a supermajority link spans from `c` to epoch `c.epoch + k`. -/
structure KFinalized {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    (store : BlockStore Root) (stake : Val → ℕ) (votes : Val → Finset (FFGVote Root))
    (k : ℕ) (c : Checkpoint Root) : Prop where
  /-- Span `k` is positive (`k ≥ 1`). -/
  k_pos : 0 < k
  /-- The finalised checkpoint `c` is itself justified. -/
  justified : Justified store stake votes c
  /-- Every epoch `c.epoch + i` (`i < k`) contains a justified descendant of `c.root`. -/
  consecutive_justified :
    ∀ i < k, ∃ a : Checkpoint Root,
      a.epoch = c.epoch + i ∧ Justified store stake votes a ∧ IsAncestor store c.root a.root
  /-- A supermajority link spans from `c` to a target at epoch `c.epoch + k`. -/
  exists_spanning_link :
    ∃ target : Checkpoint Root,
      target.epoch = c.epoch + k ∧ SupermajorityLink store stake votes c target

/-! ## Accountable Safety (`≥ 1/3` slashing theorem, `main.tex:467, 1096-1100`) -/

private theorem slashable_stake_ge_of_double_links {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {store : BlockStore Root}
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)}
    {s₁ t₁ s₂ t₂ : Checkpoint Root}
    (hl₁ : SupermajorityLink store stake votes s₁ t₁)
    (hl₂ : SupermajorityLink store stake votes s₂ t₂)
    (hepoch : t₁.epoch = t₂.epoch) (hne : t₁ ≠ t₂) :
    ∑ v : Val, stake v ≤ 3 * (∑ v ∈ slashableValidators votes, stake v) := by
  classical
  have hinter := quorum_intersection_one_third stake hl₁.supermajority hl₂.supermajority
  have hsub : votersFor votes s₁ t₁ ∩ votersFor votes s₂ t₂ ⊆ slashableValidators votes := by
    intro v hv
    rw [Finset.mem_inter] at hv
    have hm₁ : ⟨s₁, t₁⟩ ∈ votes v := (Finset.mem_filter.mp hv.1).2
    have hm₂ : ⟨s₂, t₂⟩ ∈ votes v := (Finset.mem_filter.mp hv.2).2
    rw [mem_slashableValidators_iff]
    exact Or.inl ⟨⟨s₁, t₁⟩, hm₁, ⟨s₂, t₂⟩, hm₂, hepoch, hne⟩
  have hsum_le : ∑ v ∈ votersFor votes s₁ t₁ ∩ votersFor votes s₂ t₂, stake v ≤
      ∑ v ∈ slashableValidators votes, stake v :=
    Finset.sum_le_sum_of_subset hsub
  omega

private theorem slashable_stake_ge_of_surround_links {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {store : BlockStore Root}
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)}
    {s₁ t₁ s₂ t₂ : Checkpoint Root}
    (hl₁ : SupermajorityLink store stake votes s₁ t₁)
    (hl₂ : SupermajorityLink store stake votes s₂ t₂)
    (hsrc : s₁.epoch < s₂.epoch) (htgt : t₂.epoch < t₁.epoch) :
    ∑ v : Val, stake v ≤ 3 * (∑ v ∈ slashableValidators votes, stake v) := by
  classical
  have hinter := quorum_intersection_one_third stake hl₁.supermajority hl₂.supermajority
  have hsub : votersFor votes s₁ t₁ ∩ votersFor votes s₂ t₂ ⊆ slashableValidators votes := by
    intro v hv
    rw [Finset.mem_inter] at hv
    have hm₁ : ⟨s₁, t₁⟩ ∈ votes v := (Finset.mem_filter.mp hv.1).2
    have hm₂ : ⟨s₂, t₂⟩ ∈ votes v := (Finset.mem_filter.mp hv.2).2
    rw [mem_slashableValidators_iff]
    exact Or.inr ⟨⟨s₁, t₁⟩, hm₁, ⟨s₂, t₂⟩, hm₂, hsrc, htgt⟩
  have hsum_le : ∑ v ∈ votersFor votes s₁ t₁ ∩ votersFor votes s₂ t₂, stake v ≤
      ∑ v ∈ slashableValidators votes, stake v :=
    Finset.sum_le_sum_of_subset hsub
  omega

private theorem justified_crossing_epoch_window {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {store : BlockStore Root}
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)}
    {c : Checkpoint Root} (hj : Justified store stake votes c)
    {a k : ℕ} (hk : 0 < k) (ha : a ≤ c.epoch) :
    (∃ w, Justified store stake votes w ∧ IsAncestor store w.root c.root ∧
      a ≤ w.epoch ∧ w.epoch < a + k) ∨
    (∃ s t, SupermajorityLink store stake votes s t ∧ IsAncestor store t.root c.root ∧
      s.epoch < a ∧ a + k ≤ t.epoch) := by
  induction hj with
  | genesis =>
    refine Or.inl ⟨⟨0, store.genesisRoot⟩, .genesis, isAncestor_refl store _, ha, ?_⟩
    dsimp only at ha ⊢
    omega
  | @link s t hs hlink ih =>
    by_cases hlt : t.epoch < a + k
    · exact Or.inl ⟨t, .link hs hlink, isAncestor_refl store _, ha, hlt⟩
    · have hge : a + k ≤ t.epoch := Nat.le_of_not_lt hlt
      by_cases hsrc : s.epoch < a
      · exact Or.inr ⟨s, t, hlink, isAncestor_refl store _, hsrc, hge⟩
      · rcases ih (Nat.le_of_not_lt hsrc) with
          ⟨w, hwj, hwanc, hlo, hhi⟩ | ⟨u, v, huv, hvanc, hu, hv⟩
        · exact Or.inl ⟨w, hwj, isAncestor_trans hwanc hlink.ancestor, hlo, hhi⟩
        · exact Or.inr ⟨u, v, huv, isAncestor_trans hvanc hlink.ancestor, hu, hv⟩

private theorem accountable_safety_of_le {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {H : HashConfig Root} {store : BlockStore Root}
    (wf : WellFormedBlockTree H store) {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)}
    {k₁ k₂ : ℕ} {c₁ c₂ : Checkpoint Root}
    (hf₁ : KFinalized store stake votes k₁ c₁) (hf₂ : KFinalized store stake votes k₂ c₂)
    (hconf : Conflicts store c₁.root c₂.root) (hle : c₁.epoch ≤ c₂.epoch) :
    ∑ v : Val, stake v ≤ 3 * (∑ v ∈ slashableValidators votes, stake v) := by
  have hc₁_pos : 0 < c₁.epoch := by
    by_contra h0
    have heq0 : c₁.epoch = 0 := by omega
    have hgen := justified_epoch_zero_eq_genesis hf₁.justified heq0
    have hc₂_mem : c₂.root ∈ store.roots := justified_mem_roots wf hf₂.justified
    have hanc : IsAncestor store c₁.root c₂.root := by
      rw [hgen]
      exact isAncestor_genesis wf hc₂_mem
    exact hconf.1 hanc
  rcases justified_crossing_epoch_window hf₂.justified hf₁.k_pos hle with
    ⟨w, hwj, hwanc, hlo, hhi⟩ | ⟨s, t, hst, htanc, hs_lt, ht_ge⟩
  · have hi : w.epoch - c₁.epoch < k₁ := by omega
    obtain ⟨a, ha_ep, haj, ha_anc⟩ := hf₁.consecutive_justified (w.epoch - c₁.epoch) hi
    have ha_epoch : a.epoch = w.epoch := by omega
    have ha_ne_w : a ≠ w := by
      intro heq
      rw [heq] at ha_anc
      exact hconf.1 (isAncestor_trans ha_anc hwanc)
    have ha_pos : 0 < a.epoch := by omega
    have hw_pos : 0 < w.epoch := by omega
    obtain ⟨sa, _, hla⟩ := justified_exists_link_of_pos haj ha_pos
    obtain ⟨sw, _, hlw⟩ := justified_exists_link_of_pos hwj hw_pos
    exact slashable_stake_ge_of_double_links hla hlw ha_epoch ha_ne_w
  · obtain ⟨tgt, htgt_ep, hlink₁⟩ := hf₁.exists_spanning_link
    by_cases heq_ep : t.epoch = c₁.epoch + k₁
    · have ht_ne_tgt : t ≠ tgt := by
        intro heq
        have hanc₁ : IsAncestor store c₁.root tgt.root := hlink₁.ancestor
        rw [← heq] at hanc₁
        exact hconf.1 (isAncestor_trans hanc₁ htanc)
      exact slashable_stake_ge_of_double_links hst hlink₁ (heq_ep.trans htgt_ep.symm) ht_ne_tgt
    · have ht_gt : tgt.epoch < t.epoch := by omega
      exact slashable_stake_ge_of_surround_links hst hlink₁ hs_lt ht_gt

/-- **GasperFFG Accountable Safety on `WellFormedBlockTree` (`main.tex:467, 1096-1100`)**:
if two conflicting checkpoints `c₁` and `c₂` are `k`-finalised (for any `k₁, k₂ ≥ 1`) in a
well-formed Beacon Chain block-tree with a fixed validator set, then at least `1/3` of total
validator stake has violated either the double-vote or surround-vote slashing condition. -/
theorem accountable_safety {Root : Type u} {Val : Type w} [DecidableEq Root] [Fintype Val]
    {H : HashConfig Root} {store : BlockStore Root} (wf : WellFormedBlockTree H store)
    {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)}
    {k₁ k₂ : ℕ} {c₁ c₂ : Checkpoint Root}
    (hf₁ : KFinalized store stake votes k₁ c₁) (hf₂ : KFinalized store stake votes k₂ c₂)
    (hconf : Conflicts store c₁.root c₂.root) :
    ∑ v : Val, stake v ≤ 3 * (∑ v ∈ slashableValidators votes, stake v) := by
  by_cases hle : c₁.epoch ≤ c₂.epoch
  · exact accountable_safety_of_le wf hf₁ hf₂ hconf hle
  · exact accountable_safety_of_le wf hf₂ hf₁ hconf.symm (Nat.le_of_not_le hle)

/-- **Finalisation Safety under `< 1/3` Byzantine Stake (`main.tex:467, 1096-1100`)**:
whenever strictly less than `1/3` of validator stake is slashable, no two conflicting blocks can
both be finalised — every pair of finalised checkpoints is ancestrally ordered on the same branch
of the block-tree. -/
theorem safety_under_less_than_one_third_slashable {Root : Type u} {Val : Type w}
    [DecidableEq Root] [Fintype Val] {H : HashConfig Root} {store : BlockStore Root}
    (wf : WellFormedBlockTree H store) {stake : Val → ℕ} {votes : Val → Finset (FFGVote Root)}
    (hhonest : 3 * (∑ v ∈ slashableValidators votes, stake v) < ∑ v : Val, stake v)
    {k₁ k₂ : ℕ} {c₁ c₂ : Checkpoint Root}
    (hf₁ : KFinalized store stake votes k₁ c₁) (hf₂ : KFinalized store stake votes k₂ c₂) :
    IsAncestor store c₁.root c₂.root ∨ IsAncestor store c₂.root c₁.root := by
  by_contra hnot
  have hconf : Conflicts store c₁.root c₂.root := by
    constructor
    · intro h; exact hnot (Or.inl h)
    · intro h; exact hnot (Or.inr h)
  have hge := accountable_safety wf hf₁ hf₂ hconf
  omega

end Papers.arxiv_2110_12909
