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

public import Mathlib.Logic.Relation
public import Papers.arxiv_2106_15311.Term

/-!
# Set Automaton Construction

This module formalizes match obligations, match announcements, match goals, set automata,
function symbol-position derivatives (`reduceEntries`, `deriv`), dependency partitioning
(`DirectDep`, `DepRel`, `depClasses`), greatest-common-prefix lifting (`gcpGoals`, `liftState`),
transitions (`stepDelta`), outputs (`stepEta`), valid state labelings, and reachable states,
following Section 4 (Automaton construction) and Section 5 (reachability) of Rick Erkens and Jan
Friso Groote, *"A Set Automaton to Locate All Pattern Matches in a Term"* (`arXiv:2106.15311v1`).

## Main definitions

- `Papers.arxiv_2106_15311.MatchObligation`: non-empty finite set of pattern-position pairs.
- `Papers.arxiv_2106_15311.MatchAnnouncement`: pattern-position pair `ℓ@p`.
- `Papers.arxiv_2106_15311.MatchGoal`: pair `mo → ma` of match obligation and announcement.
- `Papers.arxiv_2106_15311.GoalSet`: finite set of match goals representing an automaton state.
- `Papers.arxiv_2106_15311.SetAutomaton`: finite set automaton `(S, s₀, L, δ, η)`.
- `Papers.arxiv_2106_15311.initState`: initial state `s₀ = {ℓ@ε → ℓ@ε | ℓ ∈ 𝓛}`.
- `Papers.arxiv_2106_15311.reduceEntries`, `Papers.arxiv_2106_15311.deriv`: reduction and
  function symbol-position derivative.
- `Papers.arxiv_2106_15311.DirectDep`, `Papers.arxiv_2106_15311.DepRel`,
  `Papers.arxiv_2106_15311.depClasses`: dependency relation and equivalence classes `[X]_~`.
- `Papers.arxiv_2106_15311.gcpGoals`, `Papers.arxiv_2106_15311.liftState`: prefix lifting.
- `Papers.arxiv_2106_15311.stepDelta`, `Papers.arxiv_2106_15311.stepEta`: transition and
  output functions.
- `Papers.arxiv_2106_15311.IsValidLabeling`, `Papers.arxiv_2106_15311.ReachableState`:
  valid position labeling condition and inductive reachability from `s₀`.
-/

public section

namespace Papers.arxiv_2106_15311

universe u v

/-- A match obligation `mo ∈ MO` is a non-empty finite set of pattern-position pairs. -/
@[ext]
structure MatchObligation (L : FirstOrder.Language.{u, v}) : Type u where
  /-- The underlying pattern-position pairs. -/
  entries : Finset (Pattern L × Position)
  /-- Match obligations are non-empty (`MO = 𝒫(sub(𝓛) × ℙ) \ {∅}`). -/
  nonempty : entries.Nonempty

instance MatchObligation.instDecidableEq {L : FirstOrder.Language.{u, v}}
    [∀ n, DecidableEq (L.Functions n)] : DecidableEq (MatchObligation L) := fun a b ↦
  decidable_of_iff (a.entries = b.entries)
    ⟨fun h ↦ MatchObligation.ext h, fun h ↦ congrArg MatchObligation.entries h⟩

/-- A match announcement `ma = ℓ@p ∈ MA = 𝓛 × ℙ`. -/
@[ext]
structure MatchAnnouncement (L : FirstOrder.Language.{u, v}) : Type u where
  /-- The matched pattern `ℓ`. -/
  pattern : Pattern L
  /-- The announced position `p`. -/
  pos : Position

instance MatchAnnouncement.instDecidableEq {L : FirstOrder.Language.{u, v}}
    [∀ n, DecidableEq (L.Functions n)] : DecidableEq (MatchAnnouncement L) := fun a b ↦
  decidable_of_iff (a.pattern = b.pattern ∧ a.pos = b.pos)
    ⟨fun ⟨h1, h2⟩ ↦ MatchAnnouncement.ext h1 h2,
      fun h ↦ ⟨congrArg MatchAnnouncement.pattern h, congrArg MatchAnnouncement.pos h⟩⟩

/-- A match goal `mo → ma ∈ MO × MA`. -/
@[ext]
structure MatchGoal (L : FirstOrder.Language.{u, v}) : Type u where
  /-- The match obligation `mo`. -/
  obligation : MatchObligation L
  /-- The match announcement `ma`. -/
  announcement : MatchAnnouncement L

instance MatchGoal.instDecidableEq {L : FirstOrder.Language.{u, v}}
    [∀ n, DecidableEq (L.Functions n)] : DecidableEq (MatchGoal L) := fun a b ↦
  decidable_of_iff (a.obligation = b.obligation ∧ a.announcement = b.announcement)
    ⟨fun ⟨h1, h2⟩ ↦ MatchGoal.ext h1 h2,
      fun h ↦ ⟨congrArg MatchGoal.obligation h, congrArg MatchGoal.announcement h⟩⟩

/-- A state candidate represented as a finite set of match goals. -/
abbrev GoalSet (L : FirstOrder.Language.{u, v}) : Type u :=
  Finset (MatchGoal L)

namespace MatchObligation

variable {L : FirstOrder.Language.{u, v}}

/-- The set of positions `pos(mo) = {p ∈ ℙ | ∃ ℓ, (ℓ, p) ∈ mo}`. -/
def pos (mo : MatchObligation L) : Finset Position :=
  mo.entries.image Prod.snd

theorem pos_nonempty (mo : MatchObligation L) : mo.pos.Nonempty :=
  mo.nonempty.image Prod.snd

theorem mem_pos_iff {mo : MatchObligation L} {p : Position} :
    p ∈ mo.pos ↔ ∃ ℓ : Pattern L, (ℓ, p) ∈ mo.entries := by
  simp [pos]

/-- Singleton match obligation `{ℓ@p}`. -/
def singleton (ℓ : Pattern L) (p : Position) : MatchObligation L :=
  ⟨{(ℓ, p)}, Finset.singleton_nonempty (ℓ, p)⟩

@[simp]
theorem entries_singleton (ℓ : Pattern L) (p : Position) :
    (singleton ℓ p).entries = {(ℓ, p)} := by
  simp [singleton]

@[simp]
theorem pos_singleton (ℓ : Pattern L) (p : Position) :
    (singleton ℓ p).pos = {p} := by
  simp [pos, singleton]

/-- All patterns in `mo` belong to `sub(patSet)`. -/
def IsOver [∀ n, DecidableEq (L.Functions n)]
    (patSet : Finset (Pattern L)) (mo : MatchObligation L) : Prop :=
  ∀ e ∈ mo.entries, e.1 ∈ subpatternSet patSet

theorem isOver_iff [∀ n, DecidableEq (L.Functions n)]
    {patSet : Finset (Pattern L)} {mo : MatchObligation L} :
    mo.IsOver patSet ↔ ∀ e ∈ mo.entries, e.1 ∈ subpatternSet patSet :=
  Iff.rfl

end MatchObligation

namespace MatchGoal

variable {L : FirstOrder.Language.{u, v}}

/-- The fresh match goal `ℓ@p → ℓ@p`. -/
def fresh (ℓ : Pattern L) (p : Position) : MatchGoal L :=
  ⟨MatchObligation.singleton ℓ p, ⟨ℓ, p⟩⟩

@[simp]
theorem obligation_fresh (ℓ : Pattern L) (p : Position) :
    (fresh ℓ p).obligation = MatchObligation.singleton ℓ p := by
  simp [fresh]

@[simp]
theorem announcement_fresh (ℓ : Pattern L) (p : Position) :
    (fresh ℓ p).announcement = ⟨ℓ, p⟩ := by
  simp [fresh]

/-- A match goal is fresh if it has the form `ℓ@p → ℓ@p`. -/
def IsFresh (g : MatchGoal L) : Prop :=
  ∃ ℓ p, g = fresh ℓ p

/-- A match goal is a root goal if its announcement is at the root position `ε`. -/
def IsRootGoal (g : MatchGoal L) : Prop :=
  g.announcement.pos = Position.root

theorem isRootGoal_iff {g : MatchGoal L} : g.IsRootGoal ↔ g.announcement.pos = Position.root :=
  Iff.rfl

end MatchGoal

section GoalSetDefs

variable {L : FirstOrder.Language.{u, v}}

/-- The set `pos_MO(s)` of all positions appearing in match obligations of `s`. -/
def posMO (s : GoalSet L) : Finset Position :=
  s.biUnion fun g ↦ g.obligation.pos

/-- The set `pos_MA(s)` of all positions appearing in match announcements of `s`. -/
def posMA (s : GoalSet L) : Finset Position :=
  s.image fun g ↦ g.announcement.pos

theorem mem_posMO_iff {s : GoalSet L} {p : Position} :
    p ∈ posMO s ↔ ∃ g ∈ s, p ∈ g.obligation.pos :=
  Finset.mem_biUnion

theorem posMO_mono {s₁ s₂ : GoalSet L} (h : s₁ ⊆ s₂) : posMO s₁ ⊆ posMO s₂ := by
  intro p hp
  rcases mem_posMO_iff.mp hp with ⟨g, hg, hp'⟩
  exact mem_posMO_iff.mpr ⟨g, h hg, hp'⟩

theorem mem_posMA_iff {s : GoalSet L} {p : Position} :
    p ∈ posMA s ↔ ∃ g ∈ s, g.announcement.pos = p :=
  Finset.mem_image

theorem posMA_nonempty {s : GoalSet L} (hs : s.Nonempty) : (posMA s).Nonempty :=
  hs.image fun g ↦ g.announcement.pos

/-- A goal set has a root goal if it contains some `mo → ℓ@ε`. -/
def HasRootGoal (s : GoalSet L) : Prop :=
  ∃ g ∈ s, g.IsRootGoal

theorem hasRootGoal_iff {s : GoalSet L} : HasRootGoal s ↔ ∃ g ∈ s, g.IsRootGoal :=
  Iff.rfl

/-- A set automaton `(S, s₀, L, δ, η)` for a pattern set `patSet` (Section 4). -/
@[ext]
structure SetAutomaton (L : FirstOrder.Language.{u, v})
    [∀ n, DecidableEq (L.Functions n)] (patSet : Finset (Pattern L)) : Type u where
  /-- Finite set of non-empty states `S ⊆ 𝒫(MO × MA) \ {∅}`. -/
  states : Finset (GoalSet L)
  /-- Every state is a non-empty set of match goals. -/
  states_nonempty : ∀ s ∈ states, s.Nonempty
  /-- Every goal in every state uses subpatterns of `patSet` and announces patterns in `patSet`. -/
  states_valid : ∀ s ∈ states, ∀ g ∈ s,
    g.obligation.IsOver patSet ∧ g.announcement.pattern ∈ patSet
  /-- Initial state `s₀ ∈ S`. -/
  init : GoalSet L
  /-- `s₀ ∈ S`. -/
  init_mem : init ∈ states
  /-- State position labeling function `L : S → ℙ`. -/
  label : GoalSet L → Position
  /-- Transition function `δ : S × 𝔽 → 𝒫(S × ℙ)`. -/
  delta : GoalSet L → FunSym L → Finset (GoalSet L × Position)
  /-- Every transition target state belongs to `S`. -/
  delta_closed : ∀ s ∈ states, ∀ f, ∀ sp ∈ delta s f, sp.1 ∈ states
  /-- Output function `η : S × 𝔽 → 𝒫(𝓛 × ℙ)`. -/
  eta : GoalSet L → FunSym L → Finset (MatchAnnouncement L)
  /-- Every output announces a pattern in `patSet`. -/
  eta_pattern_mem : ∀ s ∈ states, ∀ f, ∀ ma ∈ eta s f, ma.pattern ∈ patSet

/-- The `unchanged` component of `deriv(s, f)`. -/
def unchangedGoals (label : GoalSet L → Position) (s : GoalSet L) : GoalSet L :=
  s.filter fun g ↦ label s ∉ g.obligation.pos

theorem mem_unchangedGoals_iff {label : GoalSet L → Position} {s : GoalSet L} {g : MatchGoal L} :
    g ∈ unchangedGoals label s ↔ g ∈ s ∧ label s ∉ g.obligation.pos :=
  Finset.mem_filter

/-- The direct dependency relation `R` on a goal set `X`: two goals in `X` are directly dependent
iff their match obligations share at least one position (Section 4.3). -/
def DirectDep (X : GoalSet L) (g₁ g₂ : MatchGoal L) : Prop :=
  g₁ ∈ X ∧ g₂ ∈ X ∧ (g₁.obligation.pos ∩ g₂.obligation.pos).Nonempty

/-- The dependency relation `~_X` on `X`, defined as the transitive closure of `DirectDep X`
(Section 4.3). -/
def DepRel (X : GoalSet L) (g₁ g₂ : MatchGoal L) : Prop :=
  Relation.TransGen (DirectDep X) g₁ g₂

theorem directDep_iff {X : GoalSet L} {g₁ g₂ : MatchGoal L} :
    DirectDep X g₁ g₂ ↔
      g₁ ∈ X ∧ g₂ ∈ X ∧ (g₁.obligation.pos ∩ g₂.obligation.pos).Nonempty :=
  Iff.rfl

theorem depRel_iff {X : GoalSet L} {g₁ g₂ : MatchGoal L} :
    DepRel X g₁ g₂ ↔ Relation.TransGen (DirectDep X) g₁ g₂ :=
  Iff.rfl

theorem depRel_of_directDep {X : GoalSet L} {g₁ g₂ : MatchGoal L} (h : DirectDep X g₁ g₂) :
    DepRel X g₁ g₂ :=
  Relation.TransGen.single h

theorem directDep_refl {X : GoalSet L} {g : MatchGoal L} (hg : g ∈ X) :
    DirectDep X g g :=
  ⟨hg, hg, by simpa using g.obligation.pos_nonempty⟩

theorem directDep_symm {X : GoalSet L} {g₁ g₂ : MatchGoal L} (h : DirectDep X g₁ g₂) :
    DirectDep X g₂ g₁ :=
  ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩

theorem depRel_refl {X : GoalSet L} {g : MatchGoal L} (hg : g ∈ X) : DepRel X g g :=
  Relation.TransGen.single (directDep_refl hg)

theorem depRel_symm {X : GoalSet L} {g₁ g₂ : MatchGoal L} (h : DepRel X g₁ g₂) :
    DepRel X g₂ g₁ := by
  induction h with
  | single hab => exact Relation.TransGen.single (directDep_symm hab)
  | tail _ hbc ih => exact Relation.TransGen.head (directDep_symm hbc) ih

theorem depRel_trans {X : GoalSet L} {g₁ g₂ g₃ : MatchGoal L}
    (h12 : DepRel X g₁ g₂) (h23 : DepRel X g₂ g₃) : DepRel X g₁ g₃ :=
  Relation.TransGen.trans h12 h23

theorem depRel_mem_left {X : GoalSet L} {g₁ g₂ : MatchGoal L} (h : DepRel X g₁ g₂) : g₁ ∈ X := by
  induction h with
  | single hab => exact hab.1
  | tail _ _ ih => exact ih

theorem depRel_mem_right {X : GoalSet L} {g₁ g₂ : MatchGoal L} (h : DepRel X g₁ g₂) : g₂ ∈ X := by
  induction h with
  | single hab => exact hab.2.1
  | tail _ hbc _ => exact hbc.2.1

/-- The equivalence class `[g]_{~_X}` of a goal `g` inside `X`. -/
noncomputable def depClass (X : GoalSet L) (g : MatchGoal L) : GoalSet L := by
  classical
  exact X.filter fun g' ↦ DepRel X g g'

theorem mem_depClass_iff {X : GoalSet L} {g g' : MatchGoal L} :
    g' ∈ depClass X g ↔ g' ∈ X ∧ DepRel X g g' := by
  classical
  simp [depClass]

theorem depClass_subset (X : GoalSet L) (g : MatchGoal L) : depClass X g ⊆ X := by
  intro g' hg'
  exact (mem_depClass_iff.mp hg').1

theorem mem_depClass_self {X : GoalSet L} {g : MatchGoal L} (hg : g ∈ X) :
    g ∈ depClass X g :=
  mem_depClass_iff.mpr ⟨hg, depRel_refl hg⟩

theorem depClass_nonempty {X : GoalSet L} {g : MatchGoal L} (hg : g ∈ X) :
    (depClass X g).Nonempty :=
  ⟨g, mem_depClass_self hg⟩

theorem depClass_eq_of_depRel {X : GoalSet L} {g₁ g₂ : MatchGoal L} (h : DepRel X g₁ g₂) :
    depClass X g₁ = depClass X g₂ := by
  ext g
  simp only [mem_depClass_iff]
  exact ⟨fun ⟨hg, h1⟩ ↦ ⟨hg, depRel_trans (depRel_symm h) h1⟩,
    fun ⟨hg, h2⟩ ↦ ⟨hg, depRel_trans h h2⟩⟩

/-- The greatest common prefix `gcp(K) = gcp(pos_MA(K))` of a non-empty goal set `K`
(Section 4.4). -/
def gcpGoals (K : GoalSet L) (hK : K.Nonempty) : Position :=
  Position.gcp (posMA K) (posMA_nonempty hK)

@[simp]
theorem gcpGoals_singleton (g : MatchGoal L) :
    gcpGoals {g} (Finset.singleton_nonempty g) = g.announcement.pos := by
  simp [gcpGoals, posMA]

theorem announcement_le_gcpGoals {K : GoalSet L} (hK : K.Nonempty) {g : MatchGoal L}
    (hg : g ∈ K) : g.announcement.pos ≤ gcpGoals K hK :=
  Position.le_gcp (posMA_nonempty hK) (mem_posMA_iff.mpr ⟨g, hg, rfl⟩)

theorem gcpGoals_le {K : GoalSet L} (hK : K.Nonempty) {r : Position}
    (hr : ∀ g ∈ K, g.announcement.pos ≤ r) : gcpGoals K hK ≤ r :=
  Position.gcp_le (posMA_nonempty hK) (fun _ hq ↦ by
    rcases mem_posMA_iff.mp hq with ⟨g, hg, rfl⟩
    exact hr g hg)

theorem gcpGoals_union [∀ n, DecidableEq (L.Functions n)] {K₁ K₂ : GoalSet L}
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty) :
    gcpGoals (K₁ ∪ K₂) (hK₁.mono Finset.subset_union_left) =
      gcpGoals K₁ hK₁ ⊔ gcpGoals K₂ hK₂ := by
  have hpos : posMA (K₁ ∪ K₂) = posMA K₁ ∪ posMA K₂ := by
    simp [posMA, Finset.image_union]
  unfold gcpGoals
  have h := Position.gcp_union (posMA_nonempty hK₁) (posMA_nonempty hK₂)
  convert h using 1
  congr 1

/-- A state labeling function `L` is valid iff for every state containing a root goal, `L(s)` is
a match obligation position of some root goal in `s` (Section 4.6 / Section 4.7). -/
@[expose]
def IsValidLabeling (label : GoalSet L → Position) : Prop :=
  ∀ s : GoalSet L, HasRootGoal s →
    ∃ g ∈ s, g.IsRootGoal ∧ label s ∈ g.obligation.pos

theorem isValidLabeling_iff {label : GoalSet L → Position} :
    IsValidLabeling label ↔
      ∀ s : GoalSet L, HasRootGoal s →
        ∃ g ∈ s, g.IsRootGoal ∧ label s ∈ g.obligation.pos :=
  Iff.rfl

theorem IsValidLabeling.exists_rootGoal {label : GoalSet L → Position}
    (hvalid : IsValidLabeling label) {s : GoalSet L} (hs : HasRootGoal s) :
    ∃ g ∈ s, g.IsRootGoal ∧ label s ∈ g.obligation.pos :=
  hvalid s hs

/-- A canonical valid labeling always exists. -/
theorem exists_validLabeling : ∃ label : GoalSet L → Position, IsValidLabeling label := by
  classical
  refine ⟨fun s ↦
    if h : HasRootGoal s then
      h.choose.obligation.pos_nonempty.choose
    else
      Position.root, ?_⟩
  intro s hs
  refine ⟨hs.choose, hs.choose_spec.1, hs.choose_spec.2, ?_⟩
  simp only [dite_eq_left_of_eq_true (eq_true hs)]
  exact hs.choose.obligation.pos_nonempty.choose_spec

end GoalSetDefs

section Construction

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- The initial state `s₀ = {ℓ@ε → ℓ@ε | ℓ ∈ patSet}` (Section 4.1). -/
def initState (patSet : Finset (Pattern L)) : GoalSet L :=
  patSet.image fun ℓ ↦ MatchGoal.fresh ℓ Position.root

theorem mem_initState_iff {patSet : Finset (Pattern L)} {g : MatchGoal L} :
    g ∈ initState patSet ↔ ∃ ℓ ∈ patSet, g = MatchGoal.fresh ℓ Position.root := by
  simp [initState, eq_comm]

theorem initState_nonempty {patSet : Finset (Pattern L)} (hL : patSet.Nonempty) :
    (initState patSet).Nonempty :=
  hL.image _

theorem initState_hasRootGoal {patSet : Finset (Pattern L)} (hL : patSet.Nonempty) :
    HasRootGoal (initState patSet) := by
  rcases hL with ⟨ℓ, hℓ⟩
  exact ⟨MatchGoal.fresh ℓ Position.root, mem_initState_iff.mpr ⟨ℓ, hℓ, rfl⟩, by
    simp [MatchGoal.IsRootGoal]⟩

theorem posMO_initState {patSet : Finset (Pattern L)} (hL : patSet.Nonempty) :
    posMO (initState patSet) = {Position.root} := by
  ext p
  simp only [mem_posMO_iff, mem_initState_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨g, ⟨ℓ, _, rfl⟩, hp⟩
    simpa using hp
  · rintro rfl
    rcases hL with ⟨ℓ, hℓ⟩
    exact ⟨MatchGoal.fresh ℓ Position.root, ⟨ℓ, hℓ, rfl⟩, by simp⟩

theorem IsValidLabeling.label_initState {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) :
    label (initState patSet) = Position.root := by
  rcases hvalid (initState patSet) (initState_hasRootGoal hL) with ⟨g, hg, _, hpos⟩
  rcases mem_initState_iff.mp hg with ⟨ℓ, _, rfl⟩
  simpa using hpos

/-- The reduced obligation entries `reduce(mo, f, p)` after observing `f` at position `p`
(Section 4.2). -/
def reduceEntries (mo : MatchObligation L) (f : FunSym L) (p : Position) :
    Finset (Pattern L × Position) :=
  (mo.entries.filter fun e ↦ e.2 ≠ p) ∪
    (mo.entries.filter fun e ↦ e.2 = p).biUnion fun e ↦
      (Finset.univ : Finset (Fin f.1)).biUnion fun j ↦
        let i : ℕ+ := ⟨j.val + 1, Nat.succ_pos _⟩
        match e.1.subterm? (Position.singleton i) with
        | none => ∅
        | some u =>
          if hu : u = omega then ∅
          else {(⟨u, hu⟩, p.append (Position.singleton i))}

theorem mem_reduceEntries_iff {mo : MatchObligation L} {f : FunSym L} {p : Position}
    {ℓ' : Pattern L} {q : Position} :
    (ℓ', q) ∈ reduceEntries mo f p ↔
      ((ℓ', q) ∈ mo.entries ∧ q ≠ p) ∨
        ∃ ℓ : Pattern L, (ℓ, p) ∈ mo.entries ∧
          ∃ i : ℕ+, i.val ≤ f.arity ∧
            ℓ.subterm? (Position.singleton i) = some ℓ'.term ∧
            q = p.append (Position.singleton i) := by
  simp only [reduceEntries, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨⟨ℓ, r⟩, ⟨hmem, hr⟩, j, hsub⟩)
    · exact Or.inl h
    · right
      dsimp only at hr hsub
      subst hr
      refine ⟨ℓ, hmem, ⟨j.val + 1, Nat.succ_pos _⟩, ?_, ?_⟩
      · change j.val + 1 ≤ f.1
        omega
      · cases hst : ℓ.subterm? (Position.singleton ⟨j.val + 1, Nat.succ_pos _⟩) with
        | none => simp [hst] at hsub
        | some u =>
          simp only [hst] at hsub
          split_ifs at hsub with hu
          · simp at hsub
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hsub
            rcases hsub with ⟨h1, h2⟩
            have hterm : ℓ'.term = u := congrArg Pattern.term h1
            exact ⟨by rw [hterm], h2⟩
  · rintro (h | ⟨ℓ, hmem, i, hi, hsub, rfl⟩)
    · exact Or.inl h
    · right
      have hpos : 0 < i.val := i.pos
      have hlt : i.val - 1 < f.1 := by
        change i.val ≤ f.1 at hi
        omega
      refine ⟨(ℓ, p), ⟨hmem, rfl⟩, ⟨i.val - 1, hlt⟩, ?_⟩
      have hieq : (⟨i.val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = i := by
        apply PNat.eq
        change i.val - 1 + 1 = i.val
        omega
      simp only [hieq, hsub, dite_eq_right_of_eq_false (eq_false ℓ'.ne_omega), Finset.mem_singleton]

/-- The `reduced` component of `deriv(s, f)`. -/
def reducedGoals (label : GoalSet L → Position) (s : GoalSet L) (f : FunSym L) : GoalSet L :=
  s.biUnion fun g ↦
    if ∃ e ∈ g.obligation.entries, e.2 = label s ∧ e.1.head = f then
      let red := reduceEntries g.obligation f (label s)
      if hne : red.Nonempty then {⟨⟨red, hne⟩, g.announcement⟩} else ∅
    else ∅

/-- The `fresh` component of `deriv(s, f)`. -/
def freshGoals (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (s : GoalSet L) (f : FunSym L) : GoalSet L :=
  patSet.biUnion fun ℓ ↦
    (Finset.univ : Finset (Fin f.1)).image fun j ↦
      MatchGoal.fresh ℓ ((label s).append (Position.singleton ⟨j.val + 1, Nat.succ_pos _⟩))

/-- The function symbol-position derivative `deriv(s, f)` (Section 4.2). -/
def deriv (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (s : GoalSet L) (f : FunSym L) : GoalSet L :=
  unchangedGoals label s ∪ reducedGoals label s f ∪ freshGoals patSet label s f

theorem mem_reducedGoals_iff {label : GoalSet L → Position} {s : GoalSet L} {f : FunSym L}
    {g' : MatchGoal L} :
    g' ∈ reducedGoals label s f ↔
      ∃ g ∈ s,
        (∃ ℓ, (ℓ, label s) ∈ g.obligation.entries ∧ ℓ.head = f) ∧
        ∃ hne : (reduceEntries g.obligation f (label s)).Nonempty,
          g' = ⟨⟨reduceEntries g.obligation f (label s), hne⟩, g.announcement⟩ := by
  simp only [reducedGoals, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hg, hmem⟩
    split_ifs at hmem with hex hne
    · simp only [Finset.mem_singleton] at hmem
      rcases hex with ⟨⟨ℓ, r⟩, hmem_e, hr, hhead⟩
      dsimp only at hr hhead
      subst hr
      exact ⟨g, hg, ⟨ℓ, hmem_e, hhead⟩, hne, hmem⟩
    · simp at hmem
    · simp at hmem
  · rintro ⟨g, hg, ⟨ℓ, hmem_e, hhead⟩, hne, rfl⟩
    refine ⟨g, hg, ?_⟩
    have hex : ∃ e ∈ g.obligation.entries, e.2 = label s ∧ e.1.head = f :=
      ⟨(ℓ, label s), hmem_e, rfl, hhead⟩
    simp only [hex, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hne), Finset.mem_singleton]

theorem mem_freshGoals_iff {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {s : GoalSet L} {f : FunSym L} {g : MatchGoal L} :
    g ∈ freshGoals patSet label s f ↔
      ∃ ℓ ∈ patSet, ∃ i : ℕ+, i.val ≤ f.arity ∧
        g = MatchGoal.fresh ℓ ((label s).append (Position.singleton i)) := by
  simp only [freshGoals, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ℓ, hℓ, j, rfl⟩
    exact ⟨ℓ, hℓ, ⟨j.val + 1, Nat.succ_pos _⟩, by change j.val + 1 ≤ f.1; omega, rfl⟩
  · rintro ⟨ℓ, hℓ, i, hi, rfl⟩
    have hpos : 0 < i.val := i.pos
    have hlt : i.val - 1 < f.1 := by change i.val ≤ f.1 at hi; omega
    refine ⟨ℓ, hℓ, ⟨i.val - 1, hlt⟩, ?_⟩
    congr 3
    apply PNat.eq
    change i.val - 1 + 1 = i.val
    omega

theorem mem_deriv_iff {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {s : GoalSet L} {f : FunSym L} {g : MatchGoal L} :
    g ∈ deriv patSet label s f ↔
      g ∈ unchangedGoals label s ∨
      g ∈ reducedGoals label s f ∨
      g ∈ freshGoals patSet label s f := by
  simp [deriv]

/-- The set `[X]_~` of dependency equivalence classes of `X` (Section 4.3). -/
noncomputable def depClasses (X : GoalSet L) : Finset (GoalSet L) := by
  classical
  exact X.image (depClass X)

theorem mem_depClasses_iff {X K : GoalSet L} :
    K ∈ depClasses X ↔ ∃ g ∈ X, K = depClass X g := by
  classical
  simp [depClasses, eq_comm]

theorem depClasses_nonempty_of_mem {X K : GoalSet L} (hK : K ∈ depClasses X) : K.Nonempty := by
  rcases mem_depClasses_iff.mp hK with ⟨g, hg, rfl⟩
  exact depClass_nonempty hg

theorem depClasses_subset_of_mem {X K : GoalSet L} (hK : K ∈ depClasses X) : K ⊆ X := by
  rcases mem_depClasses_iff.mp hK with ⟨g, _, rfl⟩
  exact depClass_subset X g

theorem depClass_eq_of_mem {X K : GoalSet L} (hK : K ∈ depClasses X) {g : MatchGoal L}
    (hg : g ∈ K) : K = depClass X g := by
  rcases mem_depClasses_iff.mp hK with ⟨g₀, _, rfl⟩
  exact depClass_eq_of_depRel (mem_depClass_iff.mp hg).2

theorem depClasses_posMO_disjoint {X K₁ K₂ : GoalSet L}
    (hK₁ : K₁ ∈ depClasses X) (hK₂ : K₂ ∈ depClasses X) (hne : K₁ ≠ K₂) :
    Disjoint (posMO K₁) (posMO K₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases mem_posMO_iff.mp hp₁ with ⟨g₁, hg₁, hp₁'⟩
  rcases mem_posMO_iff.mp hp₂ with ⟨g₂, hg₂, hp₂'⟩
  have hrel : DepRel X g₁ g₂ :=
    Relation.TransGen.single
      ⟨depClasses_subset_of_mem hK₁ hg₁, depClasses_subset_of_mem hK₂ hg₂,
        ⟨p, Finset.mem_inter.mpr ⟨hp₁', hp₂'⟩⟩⟩
  apply hne
  rw [depClass_eq_of_mem hK₁ hg₁, depClass_eq_of_mem hK₂ hg₂]
  exact depClass_eq_of_depRel hrel

/-- Strips prefix `p` from every position in a match obligation. -/
def liftObligation (p : Position) (mo : MatchObligation L) : MatchObligation L :=
  ⟨mo.entries.image fun e ↦ (e.1, Position.stripPrefix p e.2), mo.nonempty.image _⟩

/-- Strips prefix `p` from every position in a match goal. -/
def liftGoal (p : Position) (g : MatchGoal L) : MatchGoal L :=
  ⟨liftObligation p g.obligation,
    ⟨g.announcement.pattern, Position.stripPrefix p g.announcement.pos⟩⟩

/-- Lifts all positions in a non-empty goal set `K` by `gcp(K)` (Section 4.4). -/
def liftState (K : GoalSet L) (hK : K.Nonempty) : GoalSet L :=
  K.image (liftGoal (gcpGoals K hK))

@[simp]
theorem liftGoal_obligation (p : Position) (g : MatchGoal L) :
    (liftGoal p g).obligation = liftObligation p g.obligation := by
  simp [liftGoal]

@[simp]
theorem liftGoal_announcement (p : Position) (g : MatchGoal L) :
    (liftGoal p g).announcement =
      ⟨g.announcement.pattern, Position.stripPrefix p g.announcement.pos⟩ := by
  simp [liftGoal]

theorem mem_liftState_iff {K : GoalSet L} {hK : K.Nonempty} {g' : MatchGoal L} :
    g' ∈ liftState K hK ↔ ∃ g ∈ K, liftGoal (gcpGoals K hK) g = g' :=
  Finset.mem_image

theorem liftState_nonempty (K : GoalSet L) (hK : K.Nonempty) : (liftState K hK).Nonempty :=
  hK.image _

theorem mem_liftObligation_entries_iff {p : Position} {mo : MatchObligation L}
    {ℓ : Pattern L} {q : Position} :
    (ℓ, q) ∈ (liftObligation p mo).entries ↔
      ∃ r : Position, (ℓ, r) ∈ mo.entries ∧ Position.stripPrefix p r = q := by
  simp only [liftObligation, Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨ℓ', r, hmem, rfl, hq⟩
    exact ⟨r, hmem, hq⟩
  · rintro ⟨r, hmem, hq⟩
    exact ⟨ℓ, r, hmem, rfl, hq⟩

theorem mem_liftObligation_entries_iff_of_le {p : Position} {mo : MatchObligation L}
    (hle : ∀ r ∈ mo.pos, r ≤ p) {ℓ : Pattern L} {q : Position} :
    (ℓ, q) ∈ (liftObligation p mo).entries ↔ (ℓ, p.append q) ∈ mo.entries := by
  rw [mem_liftObligation_entries_iff]
  constructor
  · rintro ⟨r, hmem, rfl⟩
    have hr : r ≤ p := hle r (MatchObligation.mem_pos_iff.mpr ⟨ℓ, hmem⟩)
    rwa [Position.append_stripPrefix hr]
  · intro hmem
    exact ⟨p.append q, hmem, Position.stripPrefix_append p q⟩

theorem mem_liftObligation_pos_iff_of_le {p : Position} {mo : MatchObligation L}
    (hle : ∀ r ∈ mo.pos, r ≤ p) {q : Position} :
    q ∈ (liftObligation p mo).pos ↔ p.append q ∈ mo.pos := by
  simp only [MatchObligation.mem_pos_iff, mem_liftObligation_entries_iff_of_le hle]

/-- The transition function `δ(s, f) = {(lift(K), gcp(K)) | K ∈ [deriv(s, f)]_~}`
(Section 4.4 / Section 4.7). -/
noncomputable def stepDelta (patSet : Finset (Pattern L)) (label : GoalSet L → Position)
    (s : GoalSet L) (f : FunSym L) : Finset (GoalSet L × Position) :=
  (depClasses (deriv patSet label s f)).attach.image fun ⟨K, hK⟩ ↦
    (liftState K (depClasses_nonempty_of_mem hK), gcpGoals K (depClasses_nonempty_of_mem hK))

theorem mem_stepDelta_iff {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {s s' : GoalSet L} {f : FunSym L} {p : Position} :
    (s', p) ∈ stepDelta patSet label s f ↔
      ∃ (K : GoalSet L) (hK : K ∈ depClasses (deriv patSet label s f)),
        s' = liftState K (depClasses_nonempty_of_mem hK) ∧
        p = gcpGoals K (depClasses_nonempty_of_mem hK) := by
  simp only [stepDelta, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨K, hK, h1, h2⟩
    exact ⟨K, hK, h1.symm, h2.symm⟩
  · rintro ⟨K, hK, rfl, rfl⟩
    exact ⟨K, hK, rfl, rfl⟩

/-- The output function `η(s, f) = {ma ∈ MA | f(ω, ..., ω)@L(s) → ma ∈ s}` (Section 4.5). -/
def stepEta (label : GoalSet L → Position) (s : GoalSet L) (f : FunSym L) :
    Finset (MatchAnnouncement L) :=
  (s.filter fun g ↦
    g.obligation = MatchObligation.singleton (Pattern.ofHeadWildcards f) (label s)).image
    MatchGoal.announcement

theorem mem_stepEta_iff {label : GoalSet L → Position} {s : GoalSet L} {f : FunSym L}
    {ma : MatchAnnouncement L} :
    ma ∈ stepEta label s f ↔
      ⟨MatchObligation.singleton (Pattern.ofHeadWildcards f) (label s), ma⟩ ∈ s := by
  simp only [stepEta, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hob⟩, rfl⟩
    cases g
    dsimp only at hob
    subst hob
    exact hg
  · intro h
    exact ⟨⟨MatchObligation.singleton (Pattern.ofHeadWildcards f) (label s), ma⟩, ⟨h, rfl⟩, rfl⟩

/-- Inductive reachability of states from `s₀` under `stepDelta` (Section 5). -/
inductive ReachableState (patSet : Finset (Pattern L)) (label : GoalSet L → Position) :
    GoalSet L → Prop
  | init : ReachableState patSet label (initState patSet)
  | step {s s' : GoalSet L} {f : FunSym L} {p : Position} :
      ReachableState patSet label s →
      (s', p) ∈ stepDelta patSet label s f →
      ReachableState patSet label s'

end Construction

end Papers.arxiv_2106_15311
