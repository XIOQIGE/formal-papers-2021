module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Erkens, Jan Friso Groote, "A Set
   Automaton to Locate All Pattern Matches in a Term", arXiv:2106.15311v1,
   https://arxiv.org/abs/2106.15311v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15311.Validity

/-!
# Evaluation Trees, Efficiency, Soundness, and Completeness

This module formalizes Section 6 (Correctness of the evaluation) and the exact node-count
property from Section 7 of Rick Erkens and Jan Friso Groote, *"A Set Automaton to Locate All
Pattern Matches in a Term"* (`arXiv:2106.15311v1`).

## Main definitions

- `Papers.arxiv_2106_15311.EvalTreeNode`, `Papers.arxiv_2106_15311.EvalTreeEdge`,
  `Papers.arxiv_2106_15311.evalTreeSuc`: the evaluation tree `ET_M(t) = (N, →)` and successor
  mapping `Suc` (Section 6.1).
- `Papers.arxiv_2106_15311.EvalTreePath`: directed paths in `ET_M(t)`.
- `Papers.arxiv_2106_15311.workSet`: the pending-work mapping `𝒲(s, p) ⊆ 𝒟(t)` (Section 6.1).
- `Papers.arxiv_2106_15311.evalPhi`: the node-to-position map `φ(s, p) = p.L(s)`.
- `Papers.arxiv_2106_15311.evalM`: the recursive evaluation function `eval_M : N → 𝒫(𝓛 × ℙ)`
  (Section 6.2).
- `Papers.arxiv_2106_15311.HistoryRespects`: corrected history invariant for evaluation tree
  nodes (Section 6.2; see `README.md` `## Formalization Notes`).

## Main results

- `Papers.arxiv_2106_15311.evalTree_decreasing`: Lemma `lem:orderingisomorphism`, item 1
  (`lem:evaltreedecreasing`).
- `Papers.arxiv_2106_15311.evalTree_splitting`: Lemma `lem:orderingisomorphism`, item 2
  (`lem:evaltreesplitting`).
- `Papers.arxiv_2106_15311.evalTree_hierarchy`: Lemma `lem:orderingisomorphism`, item 3
  (`lem:evaltreehierarchy`).
- `Papers.arxiv_2106_15311.evalTree_finite`, `Papers.arxiv_2106_15311.evalTree_acyclic`,
  `Papers.arxiv_2106_15311.evalTree_unique_path_from_root`: Corollary (`ET_M(t)` is a finite
  rooted tree).
- `Papers.arxiv_2106_15311.evalTree_phi_bijective`: Corollary `cor:bijection` (`φ : N → 𝒟(t)`
  is a bijection).
- `Papers.arxiv_2106_15311.evalM_root_eq_biUnion_nodes`: Equation `eq:treetraversal`.
- `Papers.arxiv_2106_15311.evalTreeNode_historyRespects`: Lemma `lem:history` (repaired).
- `Papers.arxiv_2106_15311.follow_the_mo`: Lemma `lem:followthemo`.
- `Papers.arxiv_2106_15311.evalM_correctness`: Theorem (Correctness) — soundness and
  completeness of `eval_M(s₀, ε)`.
-/

public section

namespace Papers.arxiv_2106_15311

universe u v

section WorkSetDefs

variable {L : FirstOrder.Language.{u, v}}

/-- The node-to-position map `φ(s, p) = p.L(s)` (Corollary `cor:bijection`). -/
@[expose]
def evalPhi (label : GoalSet L → Position) (n : GoalSet L × Position) : Position :=
  n.2.append (label n.1)

theorem evalPhi_eq (label : GoalSet L → Position) (n : GoalSet L × Position) :
    evalPhi label n = n.2.append (label n.1) :=
  rfl

/-- The work set `𝒲(s, p) = {p.q ∈ 𝒟(t) | ∃ r ∈ pos_MO(s), q ≤ r}` (Section 6.1). -/
def workSet (t : ClosedTerm L) (n : GoalSet L × Position) : Finset Position :=
  (termDomain t).filter fun u ↦
    u ≤ n.2 ∧ ∃ r ∈ posMO n.1, Position.stripPrefix n.2 u ≤ r

theorem mem_workSet_iff {t : ClosedTerm L} {n : GoalSet L × Position} {u : Position} :
    u ∈ workSet t n ↔
      u ∈ termDomain t ∧ ∃ q : Position, u = n.2.append q ∧ ∃ r ∈ posMO n.1, q ≤ r := by
  simp only [workSet, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hle, r, hr, hqr⟩
    exact ⟨hu, Position.stripPrefix n.2 u, (Position.append_stripPrefix hle).symm, r, hr, hqr⟩
  · rintro ⟨hu, q, rfl, r, hr, hqr⟩
    exact ⟨hu, Position.append_le_left n.2 q, r, hr, by simpa using hqr⟩

theorem workSet_subset_termDomain (t : ClosedTerm L) (n : GoalSet L × Position) :
    workSet t n ⊆ termDomain t := by
  intro u hu
  exact (mem_workSet_iff.mp hu).1

end WorkSetDefs

section EvaluationTreeDefs

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- Single evaluation transition step `(s, p) → (s', p.p')` induced by inspecting `t[p.L(s)]`. -/
def evalStep (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (t : ClosedTerm L) (n₁ n₂ : GoalSet L × Position) : Prop :=
  ∃ f : FunSym L,
    ClosedTerm.headAt? t (n₁.2.append (label n₁.1)) = some f ∧
    ∃ p' : Position,
      (n₂.1, p') ∈ stepDelta patSet label n₁.1 f ∧
      n₂.2 = n₁.2.append p'

theorem evalStep_iff {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {t : ClosedTerm L} {n₁ n₂ : GoalSet L × Position} :
    evalStep patSet label t n₁ n₂ ↔
      ∃ f : FunSym L,
        ClosedTerm.headAt? t (n₁.2.append (label n₁.1)) = some f ∧
        ∃ p' : Position,
          (n₂.1, p') ∈ stepDelta patSet label n₁.1 f ∧
          n₂.2 = n₁.2.append p' :=
  Iff.rfl

/-- The node set `N` of the evaluation tree `ET_M(t)` (Section 6.1). -/
inductive EvalTreeNode (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (t : ClosedTerm L) : GoalSet L × Position → Prop
  | root : EvalTreeNode patSet label t (initState patSet, Position.root)
  | step {n₁ n₂ : GoalSet L × Position} :
      EvalTreeNode patSet label t n₁ →
      evalStep patSet label t n₁ n₂ →
      EvalTreeNode patSet label t n₂

/-- The directed edge relation `→` of `ET_M(t)` restricted to `N × N`. -/
@[expose]
def EvalTreeEdge (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (t : ClosedTerm L) (n₁ n₂ : GoalSet L × Position) : Prop :=
  EvalTreeNode patSet label t n₁ ∧ evalStep patSet label t n₁ n₂

theorem evalTreeEdge_iff {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {t : ClosedTerm L} {n₁ n₂ : GoalSet L × Position} :
    EvalTreeEdge patSet label t n₁ n₂ ↔
      EvalTreeNode patSet label t n₁ ∧ evalStep patSet label t n₁ n₂ :=
  Iff.rfl

/-- Directed paths in the evaluation tree `ET_M(t)`. -/
inductive EvalTreePath (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (t : ClosedTerm L) : GoalSet L × Position → GoalSet L × Position → Type u
  | nil (n : GoalSet L × Position) : EvalTreePath patSet label t n n
  | cons {n₁ n₂ n₃ : GoalSet L × Position} :
      EvalTreeEdge patSet label t n₁ n₂ →
      EvalTreePath patSet label t n₂ n₃ →
      EvalTreePath patSet label t n₁ n₃

/-- The finite set `Suc(s, p)` of successors of `(s, p)` in `ET_M(t)` (Section 6.1). -/
noncomputable def evalTreeSuc (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (t : ClosedTerm L) (n : GoalSet L × Position) : Finset (GoalSet L × Position) :=
  match ClosedTerm.headAt? t (n.2.append (label n.1)) with
  | none => ∅
  | some f => (stepDelta patSet label n.1 f).image fun sp ↦ (sp.1, n.2.append sp.2)

/-- Local pattern-match announcements emitted at node `(s, p)`. -/
def nodeOutput (label : GoalSet L → Position) (t : ClosedTerm L)
    (n : GoalSet L × Position) : Finset (MatchAnnouncement L) :=
  match ClosedTerm.headAt? t (n.2.append (label n.1)) with
  | none => ∅
  | some f => (stepEta label n.1 f).image fun ma ↦ ⟨ma.pattern, n.2.append ma.pos⟩

theorem mem_evalTreeSuc_iff {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {t : ClosedTerm L} {n₁ n₂ : GoalSet L × Position} :
    n₂ ∈ evalTreeSuc patSet label t n₁ ↔ evalStep patSet label t n₁ n₂ := by
  simp only [evalTreeSuc, evalStep]
  cases h : ClosedTerm.headAt? t (n₁.2.append (label n₁.1)) with
  | none =>
    simp
  | some f =>
    simp only [Finset.mem_image, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨s', p'⟩, hmem, rfl⟩
      exact ⟨p', hmem, rfl⟩
    · rintro ⟨p', hmem, hpos⟩
      refine ⟨(n₂.1, p'), hmem, ?_⟩
      exact Prod.ext rfl hpos.symm

theorem workSet_root {patSet : Finset (Pattern L)} (hL : patSet.Nonempty) (t : ClosedTerm L) :
    workSet t (initState patSet, Position.root) = termDomain t := by
  ext u
  rw [mem_workSet_iff]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, u, by simp, Position.root, ?_, Position.le_root u⟩
    rw [posMO_initState hL]
    exact Finset.mem_singleton_self Position.root

theorem mem_nodeOutput_iff {label : GoalSet L → Position} {t : ClosedTerm L}
    {n : GoalSet L × Position} {ma : MatchAnnouncement L} :
    ma ∈ nodeOutput label t n ↔
      ∃ f : FunSym L,
        ClosedTerm.headAt? t (n.2.append (label n.1)) = some f ∧
        ∃ ma₀ ∈ stepEta label n.1 f, ma = ⟨ma₀.pattern, n.2.append ma₀.pos⟩ := by
  simp only [nodeOutput]
  cases h : ClosedTerm.headAt? t (n.2.append (label n.1)) with
  | none => simp
  | some f =>
    simp only [Finset.mem_image, Option.some.injEq, exists_eq_left', eq_comm]

theorem evalTreeNode_reachable {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    ReachableState patSet label n.1 := by
  induction hn with
  | root => exact ReachableState.init
  | step _ hstep ih =>
    rcases hstep with ⟨f, _, p', hmem, _⟩
    exact ReachableState.step ih hmem

/-- Every obligation position of every evaluation tree node lies inside `𝒟(t)`. -/
theorem evalTreeNode_posMO_mem_termDomain {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    ∀ r ∈ posMO n.1, n.2.append r ∈ termDomain t := by
  induction hn with
  | root =>
    intro r hr
    rw [posMO_initState hL, Finset.mem_singleton] at hr
    subst hr
    simp
  | @step n₁ n₂ hn₁ hstep ih =>
    rcases hstep with ⟨f, hhead, p', hdelta, hn₂p⟩
    rcases mem_stepDelta_iff.mp hdelta with ⟨K, hK, hn₂s, rfl⟩
    have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
    have hreach₁ : ReachableState patSet label n₁.1 := evalTreeNode_reachable hn₁
    have horig_deriv := reachable_deriv_subtermOrigin hL hvalid hreach₁ f
    have hle_K : ∀ g ∈ K, ∀ q ∈ g.obligation.pos, q ≤ g.announcement.pos := fun g hg q hq ↦
      horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hq
    intro r hr
    rw [hn₂s] at hr
    have hrK : (gcpGoals K hKne).append r ∈ posMO K :=
      (mem_posMO_liftState_iff hKne hle_K).mp hr
    have hrD : (gcpGoals K hKne).append r ∈ posMO (deriv patSet label n₁.1 f) :=
      posMO_mono (depClasses_subset_of_mem hK) hrK
    rw [hn₂p, Position.append_assoc]
    rcases mem_posMO_deriv_cases hrD with ⟨hr₁, _⟩ | ⟨i, hi, heq⟩
    · exact ih _ hr₁
    · rw [heq, ← Position.append_assoc]
      rcases closedTerm_headAt?_eq_some_iff.mp hhead with ⟨ts, hsub⟩
      exact (mem_termDomain_append_singleton_iff hsub i).mpr hi

/-- For every node `(s, p)` in `ET_M(t)`, `p.L(s) ∈ 𝒟(t)`. -/
theorem evalTreeNode_label_mem_termDomain {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    evalPhi label n ∈ termDomain t :=
  evalTreeNode_posMO_mem_termDomain hL hvalid hn (label n.1)
    (reachable_label_mem_posMO hL hvalid (evalTreeNode_reachable hn))

theorem evalTreeNode_exists_headAt? {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    ∃ f : FunSym L, ClosedTerm.headAt? t (n.2.append (label n.1)) = some f := by
  rcases exists_subterm?_of_mem_termDomain (evalTreeNode_label_mem_termDomain hL hvalid hn) with
    ⟨u, hu⟩
  exact ⟨ClosedTerm.head u, closedTerm_head_eq_of_subterm? hu⟩

end EvaluationTreeDefs

section OrderingIsomorphism

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- Lemma `lem:orderingisomorphism`, item 1 (`lem:evaltreedecreasing`): for every successor `n'`
of `n = (s, p)` in `ET_M(t)`, `p.L(s) ∉ 𝒲(n')`. -/
theorem evalTree_decreasing {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n)
    {n' : GoalSet L × Position} (hn' : n' ∈ evalTreeSuc patSet label t n) :
    evalPhi label n ∉ workSet t n' := by
  rcases mem_evalTreeSuc_iff.mp hn' with ⟨f, _, p', hdelta, hn'p⟩
  rcases mem_stepDelta_iff.mp hdelta with ⟨K, hK, hn's, rfl⟩
  have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
  have hreach : ReachableState patSet label n.1 := evalTreeNode_reachable hn
  have horig_deriv := reachable_deriv_subtermOrigin hL hvalid hreach f
  have hle_K : ∀ g ∈ K, ∀ q ∈ g.obligation.pos, q ≤ g.announcement.pos := fun g hg q hq ↦
    horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hq
  intro hmem
  rcases mem_workSet_iff.mp hmem with ⟨_, q, hqeq, r, hr, hqr⟩
  rw [hn'p, Position.append_assoc] at hqeq
  have hlbl_eq : label n.1 = (gcpGoals K hKne).append q :=
    (Position.append_cancel_left_iff n.2 _ _).mp hqeq
  have hlbl_le : label n.1 ≤ (gcpGoals K hKne).append r := by
    rw [hlbl_eq]
    exact (Position.append_le_append_left_iff _ _ _).mpr hqr
  rw [hn's] at hr
  have hrD : (gcpGoals K hKne).append r ∈ posMO (deriv patSet label n.1 f) :=
    posMO_mono (depClasses_subset_of_mem hK) ((mem_posMO_liftState_iff hKne hle_K).mp hr)
  rcases mem_posMO_deriv_cases hrD with ⟨hr_s, hr_ne⟩ | ⟨i, _, hi_eq⟩
  · exact reachable_posMO_incomparable hL hvalid hreach
      (reachable_label_mem_posMO hL hvalid hreach) hr_s hr_ne.symm
      (Position.comparable_iff.mpr (Or.inl hlbl_le))
  · rw [hi_eq] at hlbl_le
    exact Position.not_le_append_singleton (label n.1) i hlbl_le

/-- Lemma `lem:orderingisomorphism`, item 2 (`lem:evaltreesplitting`): distinct successors of a
node in `ET_M(t)` have disjoint work sets. -/
theorem evalTree_splitting {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n)
    {n₁ n₂ : GoalSet L × Position}
    (hn₁ : n₁ ∈ evalTreeSuc patSet label t n) (hn₂ : n₂ ∈ evalTreeSuc patSet label t n)
    (hne : n₁ ≠ n₂) :
    Disjoint (workSet t n₁) (workSet t n₂) := by
  rcases mem_evalTreeSuc_iff.mp hn₁ with ⟨f₁, hhead₁, p₁, hdelta₁, hn₁p⟩
  rcases mem_evalTreeSuc_iff.mp hn₂ with ⟨f₂, hhead₂, p₂, hdelta₂, hn₂p⟩
  rw [hhead₁] at hhead₂
  cases Option.some.inj hhead₂
  rcases mem_stepDelta_iff.mp hdelta₁ with ⟨K₁, hK₁, hn₁s, rfl⟩
  rcases mem_stepDelta_iff.mp hdelta₂ with ⟨K₂, hK₂, hn₂s, rfl⟩
  have hK₁ne : K₁.Nonempty := depClasses_nonempty_of_mem hK₁
  have hK₂ne : K₂.Nonempty := depClasses_nonempty_of_mem hK₂
  have hK_ne : K₁ ≠ K₂ := by
    intro hKeq
    subst hKeq
    apply hne
    exact Prod.ext (hn₁s.trans hn₂s.symm) (hn₁p.trans hn₂p.symm)
  have hreach : ReachableState patSet label n.1 := evalTreeNode_reachable hn
  have horig_deriv := reachable_deriv_subtermOrigin hL hvalid hreach f₁
  have hle_K₁ : ∀ g ∈ K₁, ∀ q ∈ g.obligation.pos, q ≤ g.announcement.pos := fun g hg q hq ↦
    horig_deriv.le_announcement (depClasses_subset_of_mem hK₁ hg) hq
  have hle_K₂ : ∀ g ∈ K₂, ∀ q ∈ g.obligation.pos, q ≤ g.announcement.pos := fun g hg q hq ↦
    horig_deriv.le_announcement (depClasses_subset_of_mem hK₂ hg) hq
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases mem_workSet_iff.mp hu₁ with ⟨_, q₁, hq₁eq, r₁, hr₁, hqr₁⟩
  rcases mem_workSet_iff.mp hu₂ with ⟨_, q₂, hq₂eq, r₂, hr₂, hqr₂⟩
  rw [hn₁p, Position.append_assoc] at hq₁eq
  rw [hn₂p, Position.append_assoc] at hq₂eq
  have hqeq : (gcpGoals K₁ hK₁ne).append q₁ = (gcpGoals K₂ hK₂ne).append q₂ :=
    (Position.append_cancel_left_iff n.2 _ _).mp (hq₁eq.symm.trans hq₂eq)
  have hle₁ : (gcpGoals K₁ hK₁ne).append q₁ ≤ (gcpGoals K₁ hK₁ne).append r₁ :=
    (Position.append_le_append_left_iff _ _ _).mpr hqr₁
  have hle₂ : (gcpGoals K₁ hK₁ne).append q₁ ≤ (gcpGoals K₂ hK₂ne).append r₂ := by
    rw [hqeq]
    exact (Position.append_le_append_left_iff _ _ _).mpr hqr₂
  have hcomp := Position.comparable_of_le_of_le hle₁ hle₂
  rw [hn₁s] at hr₁
  rw [hn₂s] at hr₂
  have hr₁K : (gcpGoals K₁ hK₁ne).append r₁ ∈ posMO K₁ :=
    (mem_posMO_liftState_iff hK₁ne hle_K₁).mp hr₁
  have hr₂K : (gcpGoals K₂ hK₂ne).append r₂ ∈ posMO K₂ :=
    (mem_posMO_liftState_iff hK₂ne hle_K₂).mp hr₂
  have hr₁D : (gcpGoals K₁ hK₁ne).append r₁ ∈ posMO (deriv patSet label n.1 f₁) :=
    posMO_mono (depClasses_subset_of_mem hK₁) hr₁K
  have hr₂D : (gcpGoals K₂ hK₂ne).append r₂ ∈ posMO (deriv patSet label n.1 f₁) :=
    posMO_mono (depClasses_subset_of_mem hK₂) hr₂K
  have hreq : (gcpGoals K₁ hK₁ne).append r₁ = (gcpGoals K₂ hK₂ne).append r₂ := by
    by_contra hne_r
    exact reachable_deriv_posMO_incomparable hL hvalid hreach f₁ hr₁D hr₂D hne_r hcomp
  rw [← hreq] at hr₂K
  exact Finset.disjoint_left.mp (depClasses_posMO_disjoint hK₁ hK₂ hK_ne) hr₁K hr₂K

/-- Lemma `lem:orderingisomorphism`, item 3 (`lem:evaltreehierarchy`): the work set of a node
decomposes into its inspected position plus the union of its successors' work sets. -/
theorem evalTree_hierarchy {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    workSet t n =
      insert (evalPhi label n) ((evalTreeSuc patSet label t n).biUnion (workSet t)) := by
  have hreach : ReachableState patSet label n.1 := evalTreeNode_reachable hn
  rcases evalTreeNode_exists_headAt? hL hvalid hn with ⟨f, hhead⟩
  have horig_deriv := reachable_deriv_subtermOrigin hL hvalid hreach f
  ext u
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro hu
    rcases mem_workSet_iff.mp hu with ⟨hu_dom, q, rfl, r, hr_s, hqr⟩
    by_cases hrlbl : r = label n.1
    · subst hrlbl
      by_cases hqeq : q = label n.1
      · left
        rw [hqeq]
        rfl
      · right
        have hqlt : q < label n.1 := lt_of_le_of_ne hqr hqeq
        rcases Position.lt_iff_exists_cons.mp hqlt with ⟨i, hqi⟩
        have hdom_i : n.2.append ((label n.1).append (Position.singleton i)) ∈ termDomain t :=
          termDomain_prefix_closed hu_dom ((Position.append_le_append_left_iff _ _ _).mpr hqi)
        rw [← Position.append_assoc] at hdom_i
        rcases closedTerm_headAt?_eq_some_iff.mp hhead with ⟨ts, hsub⟩
        have hi : i.val ≤ f.arity := (mem_termDomain_append_singleton_iff hsub i).mp hdom_i
        obtain ⟨ℓ₀, hℓ₀⟩ := hL
        let g₀ := MatchGoal.fresh ℓ₀ ((label n.1).append (Position.singleton i))
        have hg₀ : g₀ ∈ deriv patSet label n.1 f :=
          mem_deriv_iff.mpr (Or.inr (Or.inr (mem_freshGoals_iff.mpr ⟨ℓ₀, hℓ₀, i, hi, rfl⟩)))
        let K := depClass (deriv patSet label n.1 f) g₀
        have hK : K ∈ depClasses (deriv patSet label n.1 f) :=
          mem_depClasses_iff.mpr ⟨g₀, hg₀, rfl⟩
        have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
        have hle_K : ∀ g ∈ K, ∀ x ∈ g.obligation.pos, x ≤ g.announcement.pos := fun g hg x hx ↦
          horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hx
        have hg₀K : g₀ ∈ K := mem_depClass_self hg₀
        have hrK : (label n.1).append (Position.singleton i) ∈ posMO K :=
          mem_posMO_iff.mpr ⟨g₀, hg₀K, by simp [g₀]⟩
        have hr_le_gcp : (label n.1).append (Position.singleton i) ≤ gcpGoals K hKne :=
          le_trans (hle_K g₀ hg₀K _ (by simp [g₀])) (announcement_le_gcpGoals hKne hg₀K)
        have hq_le_gcp : q ≤ gcpGoals K hKne := le_trans hqi hr_le_gcp
        let n' : GoalSet L × Position := (liftState K hKne, n.2.append (gcpGoals K hKne))
        have hn' : n' ∈ evalTreeSuc patSet label t n :=
          mem_evalTreeSuc_iff.mpr ⟨f, hhead, gcpGoals K hKne,
            mem_stepDelta_iff.mpr ⟨K, hK, rfl, rfl⟩, rfl⟩
        refine ⟨n', hn', mem_workSet_iff.mpr ⟨hu_dom, Position.stripPrefix (gcpGoals K hKne) q, ?_,
          Position.stripPrefix (gcpGoals K hKne) ((label n.1).append (Position.singleton i)), ?_,
          ?_⟩⟩
        · dsimp only [n']
          rw [Position.append_assoc, Position.append_stripPrefix hq_le_gcp]
        · dsimp only [n']
          rw [mem_posMO_liftState_iff hKne hle_K, Position.append_stripPrefix hr_le_gcp]
          exact hrK
        · rw [← Position.append_le_append_left_iff (gcpGoals K hKne),
            Position.append_stripPrefix hq_le_gcp, Position.append_stripPrefix hr_le_gcp]
          exact hqi
    · right
      have ⟨ℓ₀, hℓ₀⟩ := hL
      let g₀ := MatchGoal.fresh ℓ₀ r
      have hg₀_s : g₀ ∈ n.1 := reachable_allFresh hL hvalid hreach hr_s hℓ₀
      have hg₀ : g₀ ∈ deriv patSet label n.1 f :=
        mem_deriv_iff.mpr (Or.inl (mem_unchangedGoals_iff.mpr ⟨hg₀_s, by simp [g₀, Ne.symm hrlbl]⟩))
      let K := depClass (deriv patSet label n.1 f) g₀
      have hK : K ∈ depClasses (deriv patSet label n.1 f) :=
        mem_depClasses_iff.mpr ⟨g₀, hg₀, rfl⟩
      have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
      have hle_K : ∀ g ∈ K, ∀ x ∈ g.obligation.pos, x ≤ g.announcement.pos := fun g hg x hx ↦
        horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hx
      have hg₀K : g₀ ∈ K := mem_depClass_self hg₀
      have hrK : r ∈ posMO K := mem_posMO_iff.mpr ⟨g₀, hg₀K, by simp [g₀]⟩
      have hr_le_gcp : r ≤ gcpGoals K hKne :=
        le_trans (hle_K g₀ hg₀K _ (by simp [g₀])) (announcement_le_gcpGoals hKne hg₀K)
      have hq_le_gcp : q ≤ gcpGoals K hKne := le_trans hqr hr_le_gcp
      let n' : GoalSet L × Position := (liftState K hKne, n.2.append (gcpGoals K hKne))
      have hn' : n' ∈ evalTreeSuc patSet label t n :=
        mem_evalTreeSuc_iff.mpr ⟨f, hhead, gcpGoals K hKne,
          mem_stepDelta_iff.mpr ⟨K, hK, rfl, rfl⟩, rfl⟩
      refine ⟨n', hn', mem_workSet_iff.mpr ⟨hu_dom, Position.stripPrefix (gcpGoals K hKne) q, ?_,
        Position.stripPrefix (gcpGoals K hKne) r, ?_, ?_⟩⟩
      · dsimp only [n']
        rw [Position.append_assoc, Position.append_stripPrefix hq_le_gcp]
      · dsimp only [n']
        rw [mem_posMO_liftState_iff hKne hle_K, Position.append_stripPrefix hr_le_gcp]
        exact hrK
      · rw [← Position.append_le_append_left_iff (gcpGoals K hKne),
          Position.append_stripPrefix hq_le_gcp, Position.append_stripPrefix hr_le_gcp]
        exact hqr
  · rintro (rfl | ⟨n', hn', hu'⟩)
    · exact mem_workSet_iff.mpr ⟨evalTreeNode_label_mem_termDomain hL hvalid hn, label n.1, rfl,
        label n.1, reachable_label_mem_posMO hL hvalid hreach, le_rfl⟩
    · rcases mem_evalTreeSuc_iff.mp hn' with ⟨f', hhead', p', hdelta', hn'p⟩
      rw [hhead] at hhead'
      cases Option.some.inj hhead'
      rcases mem_stepDelta_iff.mp hdelta' with ⟨K, hK, hn's, rfl⟩
      have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
      have hle_K : ∀ g ∈ K, ∀ x ∈ g.obligation.pos, x ≤ g.announcement.pos := fun g hg x hx ↦
        horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hx
      rcases mem_workSet_iff.mp hu' with ⟨hu_dom, q, hqeq, r, hr', hqr⟩
      rw [hn'p, Position.append_assoc] at hqeq
      rw [hn's] at hr'
      have hrD : (gcpGoals K hKne).append r ∈ posMO (deriv patSet label n.1 f) :=
        posMO_mono (depClasses_subset_of_mem hK) ((mem_posMO_liftState_iff hKne hle_K).mp hr')
      refine mem_workSet_iff.mpr ⟨hu_dom, (gcpGoals K hKne).append q, hqeq, ?_⟩
      rcases mem_posMO_deriv_cases hrD with ⟨hr_s, _⟩ | ⟨i, _, hi_eq⟩
      · exact ⟨(gcpGoals K hKne).append r, hr_s,
          (Position.append_le_append_left_iff _ _ _).mpr hqr⟩
      · refine ⟨label n.1, reachable_label_mem_posMO hL hvalid hreach, ?_⟩
        exact le_trans ((Position.append_le_append_left_iff _ _ _).mpr hqr)
          (by rw [hi_eq]; exact Position.append_le_left _ _)

/-- Along every edge of `ET_M(t)`, the work set strictly shrinks in cardinality. -/
theorem workSet_card_lt_of_suc {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n)
    {n' : GoalSet L × Position} (hn' : n' ∈ evalTreeSuc patSet label t n) :
    (workSet t n').card < (workSet t n).card := by
  have hssub : workSet t n' ⊂ workSet t n := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨evalPhi label n, ?_, evalTree_decreasing hL hvalid hn hn'⟩
      rw [evalTree_hierarchy hL hvalid hn]
      exact Finset.mem_insert_self _ _
    · intro u hu
      rw [evalTree_hierarchy hL hvalid hn]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨n', hn', hu⟩)
  exact Finset.card_lt_card hssub

/-- Along any evaluation tree path, the target's inspected position lies in the source's work
set. -/
theorem evalPhi_mem_workSet_of_path {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n₁ n₂ : GoalSet L × Position}
    (hn₁ : EvalTreeNode patSet label t n₁)
    (path : EvalTreePath patSet label t n₁ n₂) :
    evalPhi label n₂ ∈ workSet t n₁ := by
  induction path with
  | nil n =>
    rw [evalTree_hierarchy hL hvalid hn₁]
    exact Finset.mem_insert_self _ _
  | @cons a b c hedge _ ih =>
    have hb : EvalTreeNode patSet label t b := EvalTreeNode.step hedge.1 hedge.2
    have hmem_b : evalPhi label c ∈ workSet t b := ih hb
    rw [evalTree_hierarchy hL hvalid hn₁]
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, mem_evalTreeSuc_iff.mpr hedge.2, hmem_b⟩)

/-- Every non-empty path strictly decreases work-set cardinality. -/
theorem workSet_card_le_of_path {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n₁ n₂ : GoalSet L × Position}
    (path : EvalTreePath patSet label t n₁ n₂) :
    (workSet t n₂).card ≤ (workSet t n₁).card := by
  induction path with
  | nil _ => exact le_rfl
  | @cons a b c hedge _ ih =>
    exact le_trans ih (le_of_lt (workSet_card_lt_of_suc hL hvalid hedge.1
      (mem_evalTreeSuc_iff.mpr hedge.2)))

end OrderingIsomorphism

section TreeAndBijection

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- The finite set of all descendants of a node `n ∈ N` in `ET_M(t)`, defined by well-founded
recursion on `(workSet t n).card`. -/
noncomputable def evalTreeDesc (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) (t : ClosedTerm L)
    (n : {n : GoalSet L × Position // EvalTreeNode patSet label t n}) :
    Finset (GoalSet L × Position) :=
  insert n.1
    ((evalTreeSuc patSet label t n.1).attach.biUnion fun ⟨n', hn'⟩ ↦
      evalTreeDesc patSet hL label hvalid t
        ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩)
termination_by (workSet t n.1).card
decreasing_by exact workSet_card_lt_of_suc hL hvalid n.2 hn'

private theorem evalTreeDesc_spec (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    ∀ k : ℕ, ∀ n : {n : GoalSet L × Position // EvalTreeNode patSet label t n},
      (workSet t n.1).card ≤ k →
      (∀ m, m ∈ evalTreeDesc patSet hL label hvalid t n ↔
        Nonempty (EvalTreePath patSet label t n.1 m)) ∧
      (evalTreeDesc patSet hL label hvalid t n).image (evalPhi label) = workSet t n.1 ∧
      Set.InjOn (evalPhi label)
        (evalTreeDesc patSet hL label hvalid t n : Set (GoalSet L × Position)) := by
  intro k
  induction k with
  | zero =>
    intro n hk
    have hpos : 0 < (workSet t n.1).card := Finset.card_pos.mpr
      ⟨evalPhi label n.1, by
        rw [evalTree_hierarchy hL hvalid n.2]
        exact Finset.mem_insert_self _ _⟩
    omega
  | succ k ih =>
    intro n hk
    have hrec : evalTreeDesc patSet hL label hvalid t n =
        insert n.1 ((evalTreeSuc patSet label t n.1).attach.biUnion fun ⟨n', hn'⟩ ↦
          evalTreeDesc patSet hL label hvalid t
            ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩) := by
      rw [evalTreeDesc]
    have hchild : ∀ (n' : GoalSet L × Position) (hn' : n' ∈ evalTreeSuc patSet label t n.1),
        (∀ m, m ∈ evalTreeDesc patSet hL label hvalid t
            ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩ ↔
          Nonempty (EvalTreePath patSet label t n' m)) ∧
        (evalTreeDesc patSet hL label hvalid t
            ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩).image (evalPhi label) =
          workSet t n' ∧
        Set.InjOn (evalPhi label)
          (evalTreeDesc patSet hL label hvalid t
            ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩ :
            Set (GoalSet L × Position)) := by
      intro n' hn'
      have hlt := workSet_card_lt_of_suc hL hvalid n.2 hn'
      exact ih ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩
        (by change (workSet t n').card ≤ k; omega)
    refine ⟨?_, ?_, ?_⟩
    · intro m
      rw [hrec, Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro (rfl | ⟨⟨n', hn'⟩, _, hm⟩)
        · exact ⟨EvalTreePath.nil n.1⟩
        · rcases (hchild n' hn').1 m |>.mp hm with ⟨p⟩
          exact ⟨EvalTreePath.cons ⟨n.2, mem_evalTreeSuc_iff.mp hn'⟩ p⟩
      · rintro ⟨p⟩
        cases p with
        | nil _ => exact Or.inl rfl
        | @cons _ n' _ hedge p' =>
          right
          have hn' : n' ∈ evalTreeSuc patSet label t n.1 := mem_evalTreeSuc_iff.mpr hedge.2
          exact ⟨⟨n', hn'⟩, Finset.mem_attach _ _, (hchild n' hn').1 m |>.mpr ⟨p'⟩⟩
    · rw [hrec, Finset.image_insert, evalTree_hierarchy hL hvalid n.2]
      congr 1
      ext u
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨m, ⟨n', hn', hm⟩, rfl⟩
        refine ⟨n', hn', ?_⟩
        rw [← (hchild n' hn').2.1]
        exact Finset.mem_image_of_mem _ hm
      · rintro ⟨n', hn', hu⟩
        rw [← (hchild n' hn').2.1] at hu
        rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
        exact ⟨m, ⟨n', hn', hm⟩, rfl⟩
    · intro m₁ hm₁ m₂ hm₂ hphi
      simp only [Finset.mem_coe] at hm₁ hm₂
      rw [hrec, Finset.mem_insert, Finset.mem_biUnion] at hm₁ hm₂
      rcases hm₁ with rfl | ⟨⟨n₁, hn₁⟩, _, hm₁⟩
      · rcases hm₂ with rfl | ⟨⟨n₂, hn₂⟩, _, hm₂⟩
        · rfl
        · exfalso
          have hmem : evalPhi label n.1 ∈ workSet t n₂ := by
            rw [hphi, ← (hchild n₂ hn₂).2.1]
            exact Finset.mem_image_of_mem _ hm₂
          exact evalTree_decreasing hL hvalid n.2 hn₂ hmem
      · rcases hm₂ with rfl | ⟨⟨n₂, hn₂⟩, _, hm₂⟩
        · exfalso
          have hmem : evalPhi label n.1 ∈ workSet t n₁ := by
            rw [← hphi, ← (hchild n₁ hn₁).2.1]
            exact Finset.mem_image_of_mem _ hm₁
          exact evalTree_decreasing hL hvalid n.2 hn₁ hmem
        · have hmem₁ : evalPhi label m₁ ∈ workSet t n₁ := by
            rw [← (hchild n₁ hn₁).2.1]
            exact Finset.mem_image_of_mem _ hm₁
          have hmem₂ : evalPhi label m₁ ∈ workSet t n₂ := by
            rw [hphi, ← (hchild n₂ hn₂).2.1]
            exact Finset.mem_image_of_mem _ hm₂
          have hn₁₂ : n₁ = n₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (evalTree_splitting hL hvalid n.2 hn₁ hn₂ hne) hmem₁ hmem₂
          subst hn₁₂
          exact (hchild n₁ hn₁).2.2 hm₁ hm₂ hphi

/-- Every node in `ET_M(t)` has a directed path from the root `(s₀, ε)`. -/
theorem evalTree_exists_path_from_root {patSet : Finset (Pattern L)}
    {label : GoalSet L → Position} {t : ClosedTerm L} {n : GoalSet L × Position}
    (hn : EvalTreeNode patSet label t n) :
    Nonempty (EvalTreePath patSet label t (initState patSet, Position.root) n) := by
  have happend : ∀ {a b c : GoalSet L × Position},
      EvalTreePath patSet label t a b → EvalTreeEdge patSet label t b c →
      EvalTreePath patSet label t a c := by
    intro a b c p e
    induction p with
    | nil _ => exact EvalTreePath.cons e (EvalTreePath.nil _)
    | cons e' _ ih => exact EvalTreePath.cons e' (ih e)
  induction hn with
  | root => exact ⟨EvalTreePath.nil _⟩
  | step hn₁ hstep ih =>
    rcases ih with ⟨p⟩
    exact ⟨happend p ⟨hn₁, hstep⟩⟩

/-- Directed paths in `ET_M(t)` from any node `n ∈ N` are unique. -/
theorem evalTree_path_subsingleton {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n₁ n₂ : GoalSet L × Position}
    (hn₁ : EvalTreeNode patSet label t n₁) :
    Subsingleton (EvalTreePath patSet label t n₁ n₂) := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  induction p₁ with
  | nil a =>
    cases p₂ with
    | nil _ => rfl
    | @cons _ b _ hedge q =>
      exfalso
      have hle := workSet_card_le_of_path hL hvalid q
      have hlt := workSet_card_lt_of_suc hL hvalid hedge.1 (mem_evalTreeSuc_iff.mpr hedge.2)
      omega
  | @cons a b c hedge₁ q₁ ih =>
    cases p₂ with
    | nil _ =>
      exfalso
      have hle := workSet_card_le_of_path hL hvalid q₁
      have hlt := workSet_card_lt_of_suc hL hvalid hedge₁.1 (mem_evalTreeSuc_iff.mpr hedge₁.2)
      omega
    | @cons _ b' _ hedge₂ q₂ =>
      have hb : EvalTreeNode patSet label t b := EvalTreeNode.step hedge₁.1 hedge₁.2
      have hb' : EvalTreeNode patSet label t b' := EvalTreeNode.step hedge₂.1 hedge₂.2
      have hmem₁ := evalPhi_mem_workSet_of_path hL hvalid hb q₁
      have hmem₂ := evalPhi_mem_workSet_of_path hL hvalid hb' q₂
      have hbb' : b = b' := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (evalTree_splitting hL hvalid hn₁
            (mem_evalTreeSuc_iff.mpr hedge₁.2) (mem_evalTreeSuc_iff.mpr hedge₂.2) hne)
          hmem₁ hmem₂
      subst hbb'
      congr 1
      exact ih hb q₂

/-- The finite set of all nodes of `ET_M(t)`. -/
noncomputable def evalTreeNodesFinset (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    Finset (GoalSet L × Position) :=
  evalTreeDesc patSet hL label hvalid t ⟨(initState patSet, Position.root), .root⟩

theorem mem_evalTreeNodesFinset_iff {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) {t : ClosedTerm L}
    {n : GoalSet L × Position} :
    n ∈ evalTreeNodesFinset patSet hL label hvalid t ↔ EvalTreeNode patSet label t n := by
  have hspec := evalTreeDesc_spec patSet hL label hvalid t
    (workSet t (initState patSet, Position.root)).card
    ⟨(initState patSet, Position.root), .root⟩ le_rfl
  rw [evalTreeNodesFinset, hspec.1 n]
  constructor
  · rintro ⟨p⟩
    have hreach : ∀ {a b : GoalSet L × Position},
        EvalTreeNode patSet label t a → EvalTreePath patSet label t a b →
        EvalTreeNode patSet label t b := by
      intro a b ha q
      induction q with
      | nil _ => exact ha
      | cons e _ ihq => exact ihq (EvalTreeNode.step ha e.2)
    exact hreach EvalTreeNode.root p
  · exact evalTree_exists_path_from_root

/-- Corollary (Section 6.1, part 1): the node set `N` of `ET_M(t)` is finite. -/
theorem evalTree_finite {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    Set.Finite {n : GoalSet L × Position | EvalTreeNode patSet label t n} := by
  have heq : {n : GoalSet L × Position | EvalTreeNode patSet label t n} =
      (evalTreeNodesFinset patSet hL label hvalid t : Set (GoalSet L × Position)) := by
    ext n
    simp [mem_evalTreeNodesFinset_iff]
  rw [heq]
  exact Finset.finite_toSet _

/-- Corollary (Section 6.1, part 2): the evaluation tree `ET_M(t)` is acyclic. -/
theorem evalTree_acyclic {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    ∀ n : GoalSet L × Position, ¬ Relation.TransGen (EvalTreeEdge patSet label t) n n := by
  intro n hcyc
  have hlt : ∀ {a b : GoalSet L × Position},
      Relation.TransGen (EvalTreeEdge patSet label t) a b →
      (workSet t b).card < (workSet t a).card := by
    intro a b h
    induction h with
    | single e => exact workSet_card_lt_of_suc hL hvalid e.1 (mem_evalTreeSuc_iff.mpr e.2)
    | tail _ e ih =>
      exact lt_trans (workSet_card_lt_of_suc hL hvalid e.1 (mem_evalTreeSuc_iff.mpr e.2)) ih
  exact Nat.lt_irrefl _ (hlt hcyc)

/-- Corollary (Section 6.1, part 3): every node in `ET_M(t)` has a unique directed path from the
root `(s₀, ε)` (hence `ET_M(t)` is a finite rooted tree). -/
theorem evalTree_unique_path_from_root {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) {t : ClosedTerm L}
    {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    Nonempty (EvalTreePath patSet label t (initState patSet, Position.root) n) ∧
      Subsingleton (EvalTreePath patSet label t (initState patSet, Position.root) n) :=
  ⟨evalTree_exists_path_from_root hn, evalTree_path_subsingleton hL hvalid EvalTreeNode.root⟩

/-- Corollary `cor:bijection`: the mapping `φ : N → 𝒟(t)` given by `φ(s, p) = p.L(s)` is a
bijection. -/
theorem evalTree_phi_bijective {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    Function.Bijective
      (fun n : {n : GoalSet L × Position // EvalTreeNode patSet label t n} ↦
        (⟨evalPhi label n.1, evalTreeNode_label_mem_termDomain hL hvalid n.2⟩ :
          {p : Position // p ∈ termDomain t})) := by
  have hspec := evalTreeDesc_spec patSet hL label hvalid t
    (workSet t (initState patSet, Position.root)).card
    ⟨(initState patSet, Position.root), .root⟩ le_rfl
  constructor
  · intro n₁ n₂ h
    have hphi : evalPhi label n₁.1 = evalPhi label n₂.1 := congrArg Subtype.val h
    have hm₁ : n₁.1 ∈ evalTreeNodesFinset patSet hL label hvalid t :=
      (mem_evalTreeNodesFinset_iff hL hvalid).mpr n₁.2
    have hm₂ : n₂.1 ∈ evalTreeNodesFinset patSet hL label hvalid t :=
      (mem_evalTreeNodesFinset_iff hL hvalid).mpr n₂.2
    exact Subtype.ext (hspec.2.2 hm₁ hm₂ hphi)
  · rintro ⟨p, hp⟩
    rw [← workSet_root hL t, ← hspec.2.1] at hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, hphi⟩
    exact ⟨⟨n, (mem_evalTreeNodesFinset_iff hL hvalid).mp hn⟩, Subtype.ext hphi⟩

/-- Exact node-count identity from Section 7: `|N| = |𝒟(t)|`. -/
theorem evalTreeNodesFinset_card_eq_termDomain_card {patSet : Finset (Pattern L)}
    (hL : patSet.Nonempty) {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    (t : ClosedTerm L) :
    (evalTreeNodesFinset patSet hL label hvalid t).card = (termDomain t).card := by
  have hspec := evalTreeDesc_spec patSet hL label hvalid t
    (workSet t (initState patSet, Position.root)).card
    ⟨(initState patSet, Position.root), .root⟩ le_rfl
  rw [← workSet_root hL t, ← hspec.2.1]
  exact (Finset.card_image_of_injOn hspec.2.2).symm

end TreeAndBijection

section SoundnessAndCompleteness

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- Recursive evaluation function `eval_M : N → 𝒫(𝓛 × ℙ)` (Section 6.2). -/
noncomputable def evalM (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) (t : ClosedTerm L)
    (n : {n : GoalSet L × Position // EvalTreeNode patSet label t n}) :
    Finset (MatchAnnouncement L) :=
  nodeOutput label t n.1 ∪
    (evalTreeSuc patSet label t n.1).attach.biUnion fun ⟨n', hn'⟩ ↦
      evalM patSet hL label hvalid t
        ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩
termination_by (workSet t n.1).card
decreasing_by exact workSet_card_lt_of_suc hL hvalid n.2 hn'

/-- Unfolding equation for `eval_M` matching the definition in Section 6.2. -/
theorem evalM_eq (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) (t : ClosedTerm L)
    (n : {n : GoalSet L × Position // EvalTreeNode patSet label t n}) :
    evalM patSet hL label hvalid t n =
      nodeOutput label t n.1 ∪
        (evalTreeSuc patSet label t n.1).attach.biUnion fun ⟨n', hn'⟩ ↦
          evalM patSet hL label hvalid t
            ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩ := by
  rw [evalM]

private theorem evalM_eq_biUnion_desc (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    ∀ k : ℕ, ∀ n : {n : GoalSet L × Position // EvalTreeNode patSet label t n},
      (workSet t n.1).card ≤ k →
      evalM patSet hL label hvalid t n =
        (evalTreeDesc patSet hL label hvalid t n).biUnion (nodeOutput label t) := by
  intro k
  induction k with
  | zero =>
    intro n hk
    have hpos : 0 < (workSet t n.1).card := Finset.card_pos.mpr
      ⟨evalPhi label n.1, by
        rw [evalTree_hierarchy hL hvalid n.2]
        exact Finset.mem_insert_self _ _⟩
    omega
  | succ k ih =>
    intro n hk
    rw [evalM_eq]
    conv_rhs => rw [evalTreeDesc]
    rw [Finset.biUnion_insert, Finset.biUnion_biUnion]
    congr 1
    apply Finset.biUnion_congr rfl
    rintro ⟨n', hn'⟩ _
    have hlt := workSet_card_lt_of_suc hL hvalid n.2 hn'
    exact ih ⟨n', EvalTreeNode.step n.2 (mem_evalTreeSuc_iff.mp hn')⟩
      (by change (workSet t n').card ≤ k; omega)

/-- Equation `eq:treetraversal`: evaluating at the root collects the local outputs across all
nodes of `ET_M(t)`. -/
theorem evalM_root_eq_biUnion_nodes {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    evalM patSet hL label hvalid t ⟨(initState patSet, Position.root), .root⟩ =
      (evalTreeNodesFinset patSet hL label hvalid t).biUnion (nodeOutput label t) :=
  evalM_eq_biUnion_desc patSet hL label hvalid t
    (workSet t (initState patSet, Position.root)).card
    ⟨(initState patSet, Position.root), .root⟩ le_rfl

/-- Corrected history invariant (Section 6.2; see `README.md` `## Formalization Notes`):
the history of evaluation tree node `(s, p)` respects `t` iff for every goal `mo → ℓ@q ∈ s` and
every non-wildcard position `r ∈ 𝒟(ℓ)` such that `q.r` is not below any pending obligation
position `r' ∈ pos(mo)`, `t` has the same head symbol as `ℓ[r]` at position `p.q.r`. -/
@[expose]
def HistoryRespects (t : ClosedTerm L) (n : GoalSet L × Position) : Prop :=
  ∀ g ∈ n.1, ∀ r ∈ g.announcement.pattern.domain, ∀ u : OpenTerm L,
    g.announcement.pattern.subterm? r = some u → u ≠ omega →
    (∀ r' ∈ g.obligation.pos, ¬ g.announcement.pos.append r ≤ r') →
    ClosedTerm.headAt? t (n.2.append (g.announcement.pos.append r)) = termHead? u

set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
theorem historyRespects_iff {t : ClosedTerm L} {n : GoalSet L × Position} :
    HistoryRespects t n ↔
      ∀ g ∈ n.1, ∀ r ∈ g.announcement.pattern.domain, ∀ u : OpenTerm L,
        g.announcement.pattern.subterm? r = some u → u ≠ omega →
        (∀ r' ∈ g.obligation.pos, ¬ g.announcement.pos.append r ≤ r') →
        ClosedTerm.headAt? t (n.2.append (g.announcement.pos.append r)) = termHead? u :=
  Iff.rfl

/-- Lemma `lem:history` (repaired): the history of every node `(s, p)` in `ET_M(t)` respects
`t`. -/
theorem evalTreeNode_historyRespects {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n) :
    HistoryRespects t n := by
  induction hn with
  | root =>
    intro g hg r _ _ _ _ hnot
    rcases mem_initState_iff.mp hg with ⟨ℓ, _, rfl⟩
    exfalso
    exact hnot Position.root (by simp) (by simp)
  | @step n₁ n₂ hn₁ hstep ih =>
    rcases hstep with ⟨f, hhead, p', hdelta, hn₂p⟩
    rcases mem_stepDelta_iff.mp hdelta with ⟨K, hK, hn₂s, rfl⟩
    have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
    have hreach₁ : ReachableState patSet label n₁.1 := evalTreeNode_reachable hn₁
    have horig₁ := reachable_subtermOrigin hL hvalid hreach₁
    have horig_deriv := reachable_deriv_subtermOrigin hL hvalid hreach₁ f
    have hle_K : ∀ g ∈ K, ∀ q ∈ g.obligation.pos, q ≤ g.announcement.pos := fun g hg q hq ↦
      horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hq
    intro g' hg' r hr u hsub hu hnot
    rw [hn₂s] at hg'
    rcases mem_liftState_iff.mp hg' with ⟨gK, hgK, rfl⟩
    have hgK_le : ∀ x ∈ gK.obligation.pos, x ≤ gcpGoals K hKne := fun x hx ↦
      le_trans (hle_K gK hgK x hx) (announcement_le_gcpGoals hKne hgK)
    have hq_le : gK.announcement.pos ≤ gcpGoals K hKne := announcement_le_gcpGoals hKne hgK
    have hpos_eq : (gcpGoals K hKne).append
        ((liftGoal (gcpGoals K hKne) gK).announcement.pos.append r) =
        gK.announcement.pos.append r := by
      rw [liftGoal_announcement, ← Position.append_assoc, Position.append_stripPrefix hq_le]
    have hnot_K : ∀ r' ∈ gK.obligation.pos, ¬ gK.announcement.pos.append r ≤ r' := by
      intro r' hr' hle
      have hr'_le : r' ≤ gcpGoals K hKne := hgK_le r' hr'
      have hr'_lift : Position.stripPrefix (gcpGoals K hKne) r' ∈
          (liftGoal (gcpGoals K hKne) gK).obligation.pos := by
        rw [liftGoal_obligation, mem_liftObligation_pos_iff_of_le hgK_le,
          Position.append_stripPrefix hr'_le]
        exact hr'
      apply hnot _ hr'_lift
      rw [← Position.append_le_append_left_iff (gcpGoals K hKne), hpos_eq,
        Position.append_stripPrefix hr'_le]
      exact hle
    rw [hn₂p, Position.append_assoc, hpos_eq]
    rw [liftGoal_announcement] at hr hsub
    rcases mem_deriv_iff.mp (depClasses_subset_of_mem hK hgK) with hu_g | hr_g | hf_g
    · exact ih gK (mem_unchangedGoals_iff.mp hu_g).1 r hr u hsub hu hnot_K
    · rcases mem_reducedGoals_iff.mp hr_g with ⟨g, hg, ⟨ℓ₀, hmem₀, hhead₀⟩, hne, rfl⟩
      by_cases hnot_g : ∀ r' ∈ g.obligation.pos, ¬ g.announcement.pos.append r ≤ r'
      · exact ih g hg r hr u hsub hu hnot_g
      · push Not at hnot_g
        rcases hnot_g with ⟨r', hr'_pos, hle_r'⟩
        have hr'_eq : r' = label n₁.1 := by
          by_contra hne_lbl
          rcases MatchObligation.mem_pos_iff.mp hr'_pos with ⟨ℓ', hmem'⟩
          have hr'_red : r' ∈ (⟨reduceEntries g.obligation f (label n₁.1), hne⟩ :
              MatchObligation L).pos :=
            MatchObligation.mem_pos_iff.mpr
              ⟨ℓ', mem_reduceEntries_iff.mpr (Or.inl ⟨hmem', hne_lbl⟩)⟩
          exact hnot_K r' hr'_red hle_r'
        subst hr'_eq
        rcases horig₁.exists_subterm hg hmem₀ with ⟨r₀, _, hlbl_eq, hsub₀⟩
        by_cases hreq : g.announcement.pos.append r = label n₁.1
        · dsimp only at hr hsub ⊢
          rw [hreq]
          rw [← hreq] at hlbl_eq
          have hr_eq_r₀ : r = r₀ := (Position.append_cancel_left_iff _ _ _).mp hlbl_eq
          subst hr_eq_r₀
          rw [hsub₀] at hsub
          have hu_eq : ℓ₀.term = u := Option.some.inj hsub
          rw [hhead, ← hu_eq, Pattern.termHead?_eq_some_head, hhead₀]
        · exfalso
          have hlt : g.announcement.pos.append r < label n₁.1 := lt_of_le_of_ne hle_r' hreq
          rcases Position.lt_iff_exists_cons.mp hlt with ⟨i, hi_le⟩
          have hr_le_r₀i : r ≤ r₀.append (Position.singleton i) := by
            rw [hlbl_eq, Position.append_assoc, Position.append_le_append_left_iff] at hi_le
            exact hi_le
          have hr₀i_dom : r₀.append (Position.singleton i) ∈ g.announcement.pattern.domain :=
            termDomain_prefix_closed hr hr_le_r₀i
          rcases exists_subterm?_of_mem_termDomain hr₀i_dom with ⟨v, hv⟩
          have hv_child : ℓ₀.subterm? (Position.singleton i) = some v := by
            have hv' : subterm? g.announcement.pattern.term (r₀.append (Position.singleton i)) =
                some v := hv
            have hsub₀' : subterm? g.announcement.pattern.term r₀ = some ℓ₀.term := hsub₀
            rw [subterm?_append, hsub₀'] at hv'
            exact hv'
          have hi_arity : i.val ≤ f.arity := by
            rcases Pattern.exists_func_eq ℓ₀ with ⟨ts, hts⟩
            have hdom_i : Position.singleton i ∈ termDomain ℓ₀.term :=
              mem_termDomain_of_subterm?_eq_some hv_child
            rw [hts] at hdom_i
            have hsub_root : subterm? (L := L) (.func ℓ₀.head.2 ts) Position.root =
                some (.func ℓ₀.head.2 ts) := rfl
            have hle_i := (mem_termDomain_append_singleton_iff hsub_root i).mp
              (by simpa using hdom_i)
            rw [hhead₀] at hle_i
            exact hle_i
          have hv_ne : v ≠ omega := by
            intro hv_om
            subst hv_om
            rcases hr_le_r₀i with ⟨w, rfl⟩
            have hsub' : subterm? g.announcement.pattern.term
                ((r₀.append (Position.singleton i)).append w) = some u := hsub
            rw [subterm?_append, hv] at hsub'
            rcases w with ⟨ws⟩
            cases ws with
            | nil => exact hu (Option.some.inj hsub').symm
            | cons j rest =>
              change none = some u at hsub'
              cases hsub'
          have hmem_red : (⟨v, hv_ne⟩, (label n₁.1).append (Position.singleton i)) ∈
              reduceEntries g.obligation f (label n₁.1) :=
            mem_reduceEntries_iff.mpr (Or.inr ⟨ℓ₀, hmem₀, i, hi_arity, hv_child, rfl⟩)
          have hpos_red : (label n₁.1).append (Position.singleton i) ∈
              (⟨reduceEntries g.obligation f (label n₁.1), hne⟩ : MatchObligation L).pos :=
            MatchObligation.mem_pos_iff.mpr ⟨⟨v, hv_ne⟩, hmem_red⟩
          exact hnot_K _ hpos_red hi_le
    · rcases mem_freshGoals_iff.mp hf_g with ⟨ℓ, _, i, _, rfl⟩
      exfalso
      exact hnot_K ((label n₁.1).append (Position.singleton i)) (by simp)
        (by simp [Position.append_le_left])

/-- Lemma `lem:followthemo`: if `ℓ` matches `t` at `p.q` and `(s, p) ∈ N` contains a goal
`mo → ℓ@q`, then either `ℓ@q ∈ η(s, hd(t[p.L(s)]))` or some successor `(s', p.p') ∈ Suc(s, p)`
contains a goal `mo' → ℓ@q'` with `q = p'.q'`. -/
theorem follow_the_mo {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {t : ClosedTerm L} {n : GoalSet L × Position} (hn : EvalTreeNode patSet label t n)
    {g : MatchGoal L} (hg : g ∈ n.1)
    (hmatch : g.announcement.pattern.MatchesAt t (n.2.append g.announcement.pos)) :
    (∃ f : FunSym L,
      ClosedTerm.headAt? t (n.2.append (label n.1)) = some f ∧
      g.announcement ∈ stepEta label n.1 f) ∨
    ∃ n' ∈ evalTreeSuc patSet label t n, ∃ p' : Position, n'.2 = n.2.append p' ∧
      ∃ g' ∈ n'.1,
        g'.announcement.pattern = g.announcement.pattern ∧
        g.announcement.pos = p'.append g'.announcement.pos := by
  have hreach : ReachableState patSet label n.1 := evalTreeNode_reachable hn
  have horig := reachable_subtermOrigin hL hvalid hreach
  rcases evalTreeNode_exists_headAt? hL hvalid hn with ⟨f, hhead⟩
  by_cases hlbl : label n.1 ∈ g.obligation.pos
  · rcases MatchObligation.mem_pos_iff.mp hlbl with ⟨ℓ₀, hmem₀⟩
    rcases horig.exists_subterm hg hmem₀ with ⟨r₀, hr₀, hlbl_eq, hsub₀⟩
    have hhead₀ : ℓ₀.head = f := by
      have hm := (Pattern.matchesAt_iff.mp hmatch) r₀ hr₀ ℓ₀.term hsub₀ ℓ₀.ne_omega
      rw [Position.append_assoc, ← hlbl_eq, hhead, Pattern.termHead?_eq_some_head] at hm
      exact (Option.some.inj hm).symm
    by_cases hred_ne : (reduceEntries g.obligation f (label n.1)).Nonempty
    · right
      let g_red : MatchGoal L :=
        ⟨⟨reduceEntries g.obligation f (label n.1), hred_ne⟩, g.announcement⟩
      have hg_red : g_red ∈ deriv patSet label n.1 f :=
        mem_deriv_iff.mpr (Or.inr (Or.inl (mem_reducedGoals_iff.mpr
          ⟨g, hg, ⟨ℓ₀, hmem₀, hhead₀⟩, hred_ne, rfl⟩)))
      let K := depClass (deriv patSet label n.1 f) g_red
      have hK : K ∈ depClasses (deriv patSet label n.1 f) :=
        mem_depClasses_iff.mpr ⟨g_red, hg_red, rfl⟩
      have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
      have hgK : g_red ∈ K := mem_depClass_self hg_red
      let n' : GoalSet L × Position := (liftState K hKne, n.2.append (gcpGoals K hKne))
      refine ⟨n', mem_evalTreeSuc_iff.mpr ⟨f, hhead, gcpGoals K hKne,
        mem_stepDelta_iff.mpr ⟨K, hK, rfl, rfl⟩, rfl⟩, gcpGoals K hKne, rfl,
        liftGoal (gcpGoals K hKne) g_red, mem_liftState_iff.mpr ⟨g_red, hgK, rfl⟩, ?_, ?_⟩
      · simp [g_red]
      · rw [liftGoal_announcement]
        exact (Position.append_stripPrefix (announcement_le_gcpGoals hKne hgK)).symm
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at hred_ne
      have hℓ₀_flat : ℓ₀ = Pattern.ofHeadWildcards f := by
        rw [Pattern.eq_ofHeadWildcards_iff]
        refine ⟨hhead₀, fun i hi ↦ ?_⟩
        rcases Pattern.exists_func_eq ℓ₀ with ⟨ts, hts⟩
        have hsub_root : subterm? (L := L) (.func ℓ₀.head.2 ts) Position.root =
            some (.func ℓ₀.head.2 ts) := rfl
        have hi' : i.val ≤ ℓ₀.head.1 := by rw [hhead₀]; exact hi
        have hdom_i : Position.singleton i ∈ termDomain ℓ₀.term := by
          rw [hts]
          simpa using (mem_termDomain_append_singleton_iff hsub_root i).mpr hi'
        rcases exists_subterm?_of_mem_termDomain hdom_i with ⟨u, hu⟩
        have hu_om : u = omega := by
          by_contra hu_ne
          have hmem : (⟨u, hu_ne⟩, (label n.1).append (Position.singleton i)) ∈
              reduceEntries g.obligation f (label n.1) :=
            mem_reduceEntries_iff.mpr (Or.inr ⟨ℓ₀, hmem₀, i, hi, hu, rfl⟩)
          rw [hred_ne] at hmem
          exact Finset.notMem_empty _ hmem
        subst hu_om
        exact hu
      have hmo_eq :
          g.obligation = MatchObligation.singleton (Pattern.ofHeadWildcards f) (label n.1) := by
        apply MatchObligation.ext
        ext ⟨ℓ', p'⟩
        simp only [MatchObligation.entries_singleton, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hmem'
          have hp'_eq : p' = label n.1 := by
            by_contra hp'_ne
            have hmem_r : (ℓ', p') ∈ reduceEntries g.obligation f (label n.1) :=
              mem_reduceEntries_iff.mpr (Or.inl ⟨hmem', hp'_ne⟩)
            rw [hred_ne] at hmem_r
            exact Finset.notMem_empty _ hmem_r
          subst hp'_eq
          have hℓ'_eq : ℓ' = ℓ₀ := horig.unique_entry hg hmem' hmem₀
          exact ⟨hℓ'_eq.trans hℓ₀_flat, rfl⟩
        · rintro ⟨rfl, rfl⟩
          rwa [← hℓ₀_flat]
      refine ⟨f, hhead, mem_stepEta_iff.mpr ?_⟩
      rwa [← hmo_eq]
  · right
    have hg_unch : g ∈ deriv patSet label n.1 f :=
      mem_deriv_iff.mpr (Or.inl (mem_unchangedGoals_iff.mpr ⟨hg, hlbl⟩))
    let K := depClass (deriv patSet label n.1 f) g
    have hK : K ∈ depClasses (deriv patSet label n.1 f) :=
      mem_depClasses_iff.mpr ⟨g, hg_unch, rfl⟩
    have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
    have hgK : g ∈ K := mem_depClass_self hg_unch
    let n' : GoalSet L × Position := (liftState K hKne, n.2.append (gcpGoals K hKne))
    refine ⟨n', mem_evalTreeSuc_iff.mpr ⟨f, hhead, gcpGoals K hKne,
      mem_stepDelta_iff.mpr ⟨K, hK, rfl, rfl⟩, rfl⟩, gcpGoals K hKne, rfl,
      liftGoal (gcpGoals K hKne) g, mem_liftState_iff.mpr ⟨g, hgK, rfl⟩, ?_, ?_⟩
    · simp
    · rw [liftGoal_announcement]
      exact (Position.append_stripPrefix (announcement_le_gcpGoals hKne hgK)).symm

/-- Soundness direction of Theorem (Correctness): every announcement produced by `eval_M(s₀, ε)`
is a genuine pattern match in `t`. -/
theorem evalM_sound {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    (t : ClosedTerm L) {ma : MatchAnnouncement L}
    (hma : ma ∈ evalM patSet hL label hvalid t ⟨(initState patSet, Position.root), .root⟩) :
    ma.pattern ∈ patSet ∧ ma.pos ∈ termDomain t ∧ ma.pattern.MatchesAt t ma.pos := by
  rw [evalM_root_eq_biUnion_nodes hL hvalid t, Finset.mem_biUnion] at hma
  rcases hma with ⟨n, hn_fin, hma_out⟩
  have hn : EvalTreeNode patSet label t n := (mem_evalTreeNodesFinset_iff hL hvalid).mp hn_fin
  rcases mem_nodeOutput_iff.mp hma_out with ⟨f, hhead, ⟨ℓ, q⟩, heta, rfl⟩
  let g : MatchGoal L := ⟨MatchObligation.singleton (Pattern.ofHeadWildcards f) (label n.1), ⟨ℓ, q⟩⟩
  have hg : g ∈ n.1 := mem_stepEta_iff.mp heta
  have horig := reachable_subtermOrigin hL hvalid (evalTreeNode_reachable hn)
  have hhist := evalTreeNode_historyRespects hL hvalid hn
  have hpat : ℓ ∈ patSet := horig.pattern_mem hg
  have hmatch : ℓ.MatchesAt t (n.2.append q) := by
    rw [Pattern.matchesAt_iff]
    intro r hr u hsub hu
    by_cases hle : q.append r ≤ label n.1
    · rcases horig.exists_subterm hg (ℓ' := Pattern.ofHeadWildcards f) (p := label n.1)
        (by simp [g]) with ⟨r₀, _, hlbl_eq, hsub₀⟩
      rw [hlbl_eq, Position.append_le_append_left_iff] at hle
      rcases hle with ⟨w, rfl⟩
      have hsub_w : (Pattern.ofHeadWildcards f).subterm? w = some u := by
        have hsub' : subterm? ℓ.term (r₀.append w) = some u := hsub
        have hsub₀' : subterm? ℓ.term r₀ = some (Pattern.ofHeadWildcards f).term := hsub₀
        rw [subterm?_append, hsub₀'] at hsub'
        exact hsub'
      have hw : w = Position.root := Pattern.subterm?_ofHeadWildcards_eq_root hsub_w hu
      subst hw
      rw [Position.append_root] at hsub ⊢
      rw [hsub₀] at hsub
      have hu_eq : (Pattern.ofHeadWildcards f).term = u := Option.some.inj hsub
      rw [Position.append_assoc, ← hlbl_eq, hhead, ← hu_eq, Pattern.termHead?_eq_some_head,
        Pattern.head_ofHeadWildcards]
    · have hnot : ∀ r' ∈ g.obligation.pos, ¬ g.announcement.pos.append r ≤ r' := by
        intro r' hr'
        simp only [g, MatchObligation.pos_singleton, Finset.mem_singleton] at hr'
        subst hr'
        exact hle
      rw [Position.append_assoc]
      exact hhist g hg r hr u hsub hu hnot
  exact ⟨hpat, Pattern.matchesAt_mem_domain hmatch, hmatch⟩

private theorem exists_nodeOutput_of_goal {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L)
    {ℓ : Pattern L} {p : Position} (hmatch : ℓ.MatchesAt t p) :
    ∀ k : ℕ, ∀ n : GoalSet L × Position, EvalTreeNode patSet label t n →
      (workSet t n).card ≤ k →
      ∀ g ∈ n.1, g.announcement.pattern = ℓ → n.2.append g.announcement.pos = p →
      ∃ n' : GoalSet L × Position, EvalTreeNode patSet label t n' ∧
        ⟨ℓ, p⟩ ∈ nodeOutput label t n' := by
  intro k
  induction k with
  | zero =>
    intro n hn hk
    have hpos : 0 < (workSet t n).card := Finset.card_pos.mpr
      ⟨evalPhi label n, by rw [evalTree_hierarchy hL hvalid hn]; exact Finset.mem_insert_self _ _⟩
    omega
  | succ k ih =>
    intro n hn hk g hg hpat hpos
    have hmatch_g : g.announcement.pattern.MatchesAt t (n.2.append g.announcement.pos) := by
      rw [hpat, hpos]
      exact hmatch
    rcases follow_the_mo hL hvalid hn hg hmatch_g with
      ⟨f, hhead, heta⟩ | ⟨n', hn', p', hn'p, g', hg', hpat', hqeq⟩
    · refine ⟨n, hn, mem_nodeOutput_iff.mpr ⟨f, hhead, g.announcement, heta, ?_⟩⟩
      exact MatchAnnouncement.ext hpat.symm hpos.symm
    · have hlt := workSet_card_lt_of_suc hL hvalid hn hn'
      have hn'_node : EvalTreeNode patSet label t n' :=
        EvalTreeNode.step hn (mem_evalTreeSuc_iff.mp hn')
      have hpos' : n'.2.append g'.announcement.pos = p := by
        rw [hn'p, Position.append_assoc, ← hqeq, hpos]
      exact ih n' hn'_node (by omega) g' hg' (hpat'.trans hpat) hpos'

/-- Completeness direction of Theorem (Correctness): every pattern match in `t` is emitted by
`eval_M(s₀, ε)`. -/
theorem evalM_complete {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    (t : ClosedTerm L) {ℓ : Pattern L} (hℓ : ℓ ∈ patSet) {p : Position}
    (hmatch : ℓ.MatchesAt t p) :
    ⟨ℓ, p⟩ ∈ evalM patSet hL label hvalid t ⟨(initState patSet, Position.root), .root⟩ := by
  have hp_dom : p ∈ termDomain t := Pattern.matchesAt_mem_domain hmatch
  rcases (evalTree_phi_bijective hL hvalid t).2 ⟨p, hp_dom⟩ with ⟨⟨n, hn⟩, hphi⟩
  have hphi_eq : n.2.append (label n.1) = p := congrArg Subtype.val hphi
  have hfresh : MatchGoal.fresh ℓ (label n.1) ∈ n.1 :=
    reachable_allFresh hL hvalid (evalTreeNode_reachable hn)
      (reachable_label_mem_posMO hL hvalid (evalTreeNode_reachable hn)) hℓ
  rcases exists_nodeOutput_of_goal hL hvalid t hmatch (workSet t n).card n hn le_rfl
      (MatchGoal.fresh ℓ (label n.1)) hfresh (by simp) (by simpa using hphi_eq) with
    ⟨n', hn', hout⟩
  rw [evalM_root_eq_biUnion_nodes hL hvalid t, Finset.mem_biUnion]
  exact ⟨n', (mem_evalTreeNodesFinset_iff hL hvalid).mpr hn', hout⟩

/-- Theorem (Correctness, Section 6.2): for every closed term `t`, evaluating the constructed
set automaton from `(s₀, ε)` returns precisely all pairs `ℓ@p ∈ 𝓛 × 𝒟(t)` such that `ℓ` matches
`t` at `p`. -/
theorem evalM_correctness {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    ∀ ma : MatchAnnouncement L,
      ma ∈ evalM patSet hL label hvalid t ⟨(initState patSet, Position.root), .root⟩ ↔
        ma.pattern ∈ patSet ∧ ma.pos ∈ termDomain t ∧ ma.pattern.MatchesAt t ma.pos := by
  rintro ⟨ℓ, p⟩
  constructor
  · exact evalM_sound hL hvalid t
  · rintro ⟨hℓ, _, hmatch⟩
    exact evalM_complete hL hvalid t hℓ hmatch

/-- Set-equality formulation of Theorem (Correctness) matching Section 6.2 verbatim:
`eval_M(s₀, ε) = {ℓ@p ∈ 𝓛 × 𝒟(t) | ℓ matches t at p}`. -/
theorem evalM_correctness_set {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) (t : ClosedTerm L) :
    (evalM patSet hL label hvalid t ⟨(initState patSet, Position.root), .root⟩ :
        Set (MatchAnnouncement L)) =
      {ma : MatchAnnouncement L |
        ma.pattern ∈ patSet ∧ ma.pos ∈ termDomain t ∧ ma.pattern.MatchesAt t ma.pos} := by
  ext ma
  simp [evalM_correctness hL hvalid t]

end SoundnessAndCompleteness

end Papers.arxiv_2106_15311
