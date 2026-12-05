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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2106_15311.Automaton
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Validity and Termination of the Set Automaton Construction

This module formalizes Section 5 (Validity of the construction) and the reachability invariant
Proposition `prop:allfresh` (Section 6.2) of Rick Erkens and Jan Friso Groote, *"A Set Automaton
to Locate All Pattern Matches in a Term"* (`arXiv:2106.15311v1`).

## Main definitions

- `Papers.arxiv_2106_15311.SubtermOriginInvariant`: structural invariant linking every
  obligation entry `(ℓ', p)` of a goal `mo → ℓ@q` to a subterm `ℓ[r] = ℓ'` with `p = q.r`.
- `Papers.arxiv_2106_15311.reachablePositions`: the position set `ℛ` of Lemma
  `lem:positionbound`.
- `Papers.arxiv_2106_15311.constructedAutomaton`: the finite `SetAutomaton` obtained from all
  states reachable from `initState patSet`.

## Main results

- `Papers.arxiv_2106_15311.reachable_obligation_le_announcement`: Proposition
  `prop:matchobligations`, item 1 (`p_i ≤ p` for every goal in a reachable state).
- `Papers.arxiv_2106_15311.reachable_posMO_incomparable`: Proposition `prop:matchobligations`,
  item 2 (distinct positions in `pos_MO(s)` are incomparable).
- `Papers.arxiv_2106_15311.reachable_deriv_posMO_incomparable`: Proposition
  `prop:matchobligations`, item 3 (distinct positions in `pos_MO(deriv(s, f))` are incomparable).
- `Papers.arxiv_2106_15311.exists_goal_gcp_mem_depClass`: Lemma `lem:rootgoal` (every
  dependency class `K ∈ [deriv(s, f)]_~` contains a goal announcing at `gcp(K)`).
- `Papers.arxiv_2106_15311.reachable_hasRootGoal`: Corollary (every reachable state has a root
  goal).
- `Papers.arxiv_2106_15311.reachable_posMO_subset_reachablePositions`: Lemma `lem:positionbound`
  (when `0 < maxArity L`, `pos_MO(s) ⊆ ℛ`), together with the unconditional version
  `reachable_posMO_subset_insert_root_reachablePositions` covering constants-only signatures.
- `Papers.arxiv_2106_15311.finite_reachableStates`: Corollary (there are finitely many
  reachable states).
- `Papers.arxiv_2106_15311.reachable_allFresh`: Proposition `prop:allfresh` (every obligation
  position of a reachable state carries all fresh goals `ℓ@p → ℓ@p`).
- `Papers.arxiv_2106_15311.reachable_label_length_le_maxPatternDepth`: the state label depth
  bound `|L(s)| ≤ d` from Section 7.
-/

public section

namespace Papers.arxiv_2106_15311

universe u v

section ConnectedSplitting

variable {L : FirstOrder.Language.{u, v}}

/-- Walk reachability in `n` steps of `DirectDep K` starting from `g₀`. -/
private def ReachIn (K : GoalSet L) (g₀ : MatchGoal L) : ℕ → MatchGoal L → Prop
  | 0, g => g = g₀
  | n + 1, g => ∃ g', ReachIn K g₀ n g' ∧ DirectDep K g' g

private theorem depRel_iff_exists_reachIn {K : GoalSet L} {g₀ g : MatchGoal L} (hg₀ : g₀ ∈ K) :
    DepRel K g₀ g ↔ ∃ n : ℕ, ReachIn K g₀ n g := by
  constructor
  · intro h
    rw [depRel_iff] at h
    induction h with
    | single hab => exact ⟨1, g₀, rfl, hab⟩
    | tail _ hbc ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, _, hn, hbc⟩
  · rintro ⟨n, hn⟩
    induction n generalizing g with
    | zero =>
      subst hn
      exact depRel_refl hg₀
    | succ n ih =>
      rcases hn with ⟨g', hg', hstep⟩
      exact depRel_trans (ih hg') (depRel_of_directDep hstep)

/-- Any equivalence class `K = depClass X g₀` is internally connected under `DepRel K`. -/
theorem depClass_connected {X : GoalSet L} {g₀ : MatchGoal L} :
    ∀ g₁ ∈ depClass X g₀, ∀ g₂ ∈ depClass X g₀, DepRel (depClass X g₀) g₁ g₂ := by
  intro g₁ hg₁ g₂ hg₂
  have hrel : DepRel X g₁ g₂ :=
    depRel_trans (depRel_symm (mem_depClass_iff.mp hg₁).2) (mem_depClass_iff.mp hg₂).2
  have hlift : ∀ {a b : MatchGoal L}, Relation.TransGen (DirectDep X) a b →
      a ∈ depClass X g₀ → DepRel (depClass X g₀) a b := by
    intro a b hab ha
    induction hab with
    | single hstep =>
      have hstep' := directDep_iff.mp hstep
      have hb : _ ∈ depClass X g₀ := mem_depClass_iff.mpr
        ⟨hstep'.2.1, depRel_trans (mem_depClass_iff.mp ha).2 (depRel_of_directDep hstep)⟩
      exact depRel_of_directDep (directDep_iff.mpr ⟨ha, hb, hstep'.2.2⟩)
    | @tail b c hab hbc ih =>
      have hbc' := directDep_iff.mp hbc
      have hab_dep : DepRel X a b := depRel_iff.mpr hab
      have hb : b ∈ depClass X g₀ := mem_depClass_iff.mpr
        ⟨depRel_mem_right hab_dep, depRel_trans (mem_depClass_iff.mp ha).2 hab_dep⟩
      have hc : c ∈ depClass X g₀ := mem_depClass_iff.mpr
        ⟨hbc'.2.1, depRel_trans (mem_depClass_iff.mp hb).2 (depRel_of_directDep hbc)⟩
      exact depRel_trans ih (depRel_of_directDep (directDep_iff.mpr ⟨hb, hc, hbc'.2.2⟩))
  exact hlift (depRel_iff.mp hrel) hg₁

/-- Any finite connected goal set `K` with `|K| ≥ 2` splits into two smaller non-empty connected
subsets joined by a direct dependency (used in the proof of Lemma `lem:rootgoal`). -/
private theorem exists_connected_partition
    {K : GoalSet L} (hK : K.Nonempty) (hcard : 2 ≤ K.card)
    (hconn : ∀ g₁ ∈ K, ∀ g₂ ∈ K, DepRel K g₁ g₂) :
    ∃ K₁ K₂ : GoalSet L,
      K₁.Nonempty ∧ K₂.Nonempty ∧
      (∀ g, g ∈ K ↔ g ∈ K₁ ∨ g ∈ K₂) ∧
      K₁.card < K.card ∧ K₂.card < K.card ∧
      (∀ g₁ ∈ K₁, ∀ g₂ ∈ K₁, DepRel K₁ g₁ g₂) ∧
      (∀ g₁ ∈ K₂, ∀ g₂ ∈ K₂, DepRel K₂ g₁ g₂) ∧
      ∃ g₁ ∈ K₁, ∃ g₂ ∈ K₂, (g₁.obligation.pos ∩ g₂.obligation.pos).Nonempty := by
  classical
  rcases hK with ⟨g₀, hg₀⟩
  have hreach : ∀ g : MatchGoal L, g ∈ K → ∃ n : ℕ, ReachIn K g₀ n g := fun g hg ↦
    (depRel_iff_exists_reachIn hg₀).mp (hconn g₀ hg₀ g hg)
  let dist : MatchGoal L → ℕ := fun g ↦
    if hg : g ∈ K then Nat.find (hreach g hg) else 0
  have hdist_spec : ∀ {g : MatchGoal L} (hg : g ∈ K), ReachIn K g₀ (dist g) g := by
    intro g hg
    simp only [dist, dite_eq_left_of_eq_true (eq_true hg)]
    exact Nat.find_spec (hreach g hg)
  have hdist_le : ∀ {g : MatchGoal L} (hg : g ∈ K) {n : ℕ}, ReachIn K g₀ n g → dist g ≤ n := by
    intro g hg n hn
    simp only [dist, dite_eq_left_of_eq_true (eq_true hg)]
    exact Nat.find_min' (hreach g hg) hn
  have hdist_g₀ : dist g₀ = 0 := Nat.eq_zero_of_le_zero (hdist_le hg₀ rfl)
  rcases Finset.exists_max_image K dist ⟨g₀, hg₀⟩ with ⟨v, hv, hvmax⟩
  have hv_ne_g₀ : v ≠ g₀ := by
    rcases Finset.exists_mem_ne (show 1 < K.card by omega) g₀ with ⟨w, hw, hw_ne⟩
    have hw_pos : 0 < dist w := by
      by_contra h0
      have hdw : dist w = 0 := by omega
      have hreach0 := hdist_spec hw
      rw [hdw] at hreach0
      exact hw_ne hreach0
    have hv_pos : 0 < dist v := lt_of_lt_of_le hw_pos (hvmax w hw)
    intro hvg₀
    subst hvg₀
    omega
  have hv_pos : 0 < dist v := by
    by_contra h0
    have hdv : dist v = 0 := by omega
    have hreach0 := hdist_spec hv
    rw [hdv] at hreach0
    exact hv_ne_g₀ hreach0
  refine ⟨{v}, K.erase v, Finset.singleton_nonempty v,
    ⟨g₀, Finset.mem_erase.mpr ⟨hv_ne_g₀.symm, hg₀⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    simp only [Finset.mem_singleton, Finset.mem_erase]
    by_cases hgv : g = v
    · subst hgv
      simp [hv]
    · simp [hgv]
  · simp only [Finset.card_singleton]
    omega
  · exact Finset.card_erase_lt_of_mem hv
  · intro g₁ hg₁ g₂ hg₂
    rw [Finset.mem_singleton] at hg₁ hg₂
    subst hg₁ hg₂
    exact depRel_refl (Finset.mem_singleton_self _)
  · have hg₀_mem : g₀ ∈ K.erase v := Finset.mem_erase.mpr ⟨hv_ne_g₀.symm, hg₀⟩
    have hreach_erase : ∀ n : ℕ, ∀ g ∈ K.erase v, dist g ≤ n → DepRel (K.erase v) g₀ g := by
      intro n
      induction n with
      | zero =>
        intro g hg hd
        have hd0 : dist g = 0 := Nat.eq_zero_of_le_zero hd
        have hr := hdist_spec (Finset.mem_of_mem_erase hg)
        rw [hd0] at hr
        subst hr
        exact depRel_refl hg₀_mem
      | succ n ih =>
        intro g hg hd
        by_cases hle : dist g ≤ n
        · exact ih g hg hle
        · have hdg : dist g = n + 1 := by omega
          have hr := hdist_spec (Finset.mem_of_mem_erase hg)
          rw [hdg] at hr
          rcases hr with ⟨g', hg'r, hstep⟩
          have hstep' := directDep_iff.mp hstep
          have hg'K : g' ∈ K := hstep'.1
          have hdg' : dist g' ≤ n := hdist_le hg'K hg'r
          have hdg_le_v : dist g ≤ dist v := hvmax g (Finset.mem_of_mem_erase hg)
          have hg'_ne_v : g' ≠ v := by
            intro heq
            subst heq
            omega
          have hg'_mem : g' ∈ K.erase v := Finset.mem_erase.mpr ⟨hg'_ne_v, hg'K⟩
          exact depRel_trans (ih g' hg'_mem hdg')
            (depRel_of_directDep (directDep_iff.mpr ⟨hg'_mem, hg, hstep'.2.2⟩))
    intro g₁ hg₁ g₂ hg₂
    exact depRel_trans (depRel_symm (hreach_erase (dist g₁) g₁ hg₁ le_rfl))
      (hreach_erase (dist g₂) g₂ hg₂ le_rfl)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv_pos)
    have hr := hdist_spec hv
    rw [hm] at hr
    rcases hr with ⟨g', hg'r, hstep⟩
    have hstep' := directDep_iff.mp hstep
    have hg'K : g' ∈ K := hstep'.1
    have hdg' : dist g' ≤ m := hdist_le hg'K hg'r
    have hg'_ne_v : g' ≠ v := by
      intro heq
      subst heq
      omega
    refine ⟨v, Finset.mem_singleton_self v, g', Finset.mem_erase.mpr ⟨hg'_ne_v, hg'K⟩, ?_⟩
    rw [Finset.inter_comm]
    exact hstep'.2.2

/-- Core induction behind Lemma `lem:rootgoal`: any non-empty connected goal set whose obligation
positions lie below their announcement positions contains a goal announcing at `gcp(K)`. -/
theorem exists_goal_gcp_of_connected
    {K : GoalSet L} (hK : K.Nonempty)
    (hconn : ∀ g₁ ∈ K, ∀ g₂ ∈ K, DepRel K g₁ g₂)
    (hle : ∀ g ∈ K, ∀ p ∈ g.obligation.pos, p ≤ g.announcement.pos) :
    ∃ g ∈ K, g.announcement.pos = gcpGoals K hK := by
  classical
  suffices h : ∀ n : ℕ, ∀ (K : GoalSet L) (hK : K.Nonempty), K.card ≤ n →
      (∀ g₁ ∈ K, ∀ g₂ ∈ K, DepRel K g₁ g₂) →
      (∀ g ∈ K, ∀ p ∈ g.obligation.pos, p ≤ g.announcement.pos) →
      ∃ g ∈ K, g.announcement.pos = gcpGoals K hK from
    h K.card K hK le_rfl hconn hle
  intro n
  induction n with
  | zero =>
    intro K hK hcard
    have hpos : 0 < K.card := Finset.card_pos.mpr hK
    omega
  | succ n ih =>
    intro K hK hcard hconn hle
    by_cases h1 : K.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨g, rfl⟩
      exact ⟨g, Finset.mem_singleton_self g, (gcpGoals_singleton g).symm⟩
    · have hge2 : 2 ≤ K.card := by
        have hpos : 0 < K.card := Finset.card_pos.mpr hK
        omega
      rcases exists_connected_partition hK hge2 hconn with
        ⟨K₁, K₂, hK₁, hK₂, hunion, hlt₁, hlt₂, hconn₁, hconn₂, g₁, hg₁, g₂, hg₂, p, hp⟩
      have hsub₁ : K₁ ⊆ K := fun x hx ↦ (hunion x).mpr (Or.inl hx)
      have hsub₂ : K₂ ⊆ K := fun x hx ↦ (hunion x).mpr (Or.inr hx)
      rcases ih K₁ hK₁ (by omega) hconn₁ (fun g hg ↦ hle g (hsub₁ hg)) with ⟨g₁', hg₁', hgcp₁⟩
      rcases ih K₂ hK₂ (by omega) hconn₂ (fun g hg ↦ hle g (hsub₂ hg)) with ⟨g₂', hg₂', hgcp₂⟩
      rcases Finset.mem_inter.mp hp with ⟨hp₁, hp₂⟩
      have hp_le_g₁ : p ≤ g₁.announcement.pos := hle g₁ (hsub₁ hg₁) p hp₁
      have hp_le_g₂ : p ≤ g₂.announcement.pos := hle g₂ (hsub₂ hg₂) p hp₂
      have hg₁_le : g₁.announcement.pos ≤ gcpGoals K₁ hK₁ := announcement_le_gcpGoals hK₁ hg₁
      have hg₂_le : g₂.announcement.pos ≤ gcpGoals K₂ hK₂ := announcement_le_gcpGoals hK₂ hg₂
      have hcomp : Position.Comparable (gcpGoals K₁ hK₁) (gcpGoals K₂ hK₂) :=
        Position.comparable_of_le_of_le (le_trans hp_le_g₁ hg₁_le) (le_trans hp_le_g₂ hg₂_le)
      have hgcp_eq : gcpGoals K hK = gcpGoals K₁ hK₁ ⊔ gcpGoals K₂ hK₂ := by
        apply le_antisymm
        · refine gcpGoals_le hK fun g hg ↦ ?_
          rcases (hunion g).mp hg with hg₁ | hg₂
          · exact le_trans (announcement_le_gcpGoals hK₁ hg₁) le_sup_left
          · exact le_trans (announcement_le_gcpGoals hK₂ hg₂) le_sup_right
        · exact sup_le
            (gcpGoals_le hK₁ fun g hg ↦ announcement_le_gcpGoals hK (hsub₁ hg))
            (gcpGoals_le hK₂ fun g hg ↦ announcement_le_gcpGoals hK (hsub₂ hg))
      rcases Position.sup_eq_left_or_right_of_comparable hcomp with hleft | hright
      · exact ⟨g₁', hsub₁ hg₁', by rw [hgcp_eq, hleft, hgcp₁]⟩
      · exact ⟨g₂', hsub₂ hg₂', by rw [hgcp_eq, hright, hgcp₂]⟩

end ConnectedSplitting

section SubtermOrigin

variable {L : FirstOrder.Language.{u, v}}

/-- Structural subterm-origin invariant on a goal set `s`: every goal announces a pattern in
`patSet`, and every obligation entry `(ℓ', p)` of `mo → ℓ@q` arises from a subterm `ℓ[r] = ℓ'`
with `p = q.r`. -/
def SubtermOriginInvariant (patSet : Finset (Pattern L)) (s : GoalSet L) : Prop :=
  ∀ g ∈ s,
    g.announcement.pattern ∈ patSet ∧
    ∀ ℓ' p, (ℓ', p) ∈ g.obligation.entries →
      ∃ r ∈ g.announcement.pattern.domain,
        p = g.announcement.pos.append r ∧
        g.announcement.pattern.subterm? r = some ℓ'.term

theorem SubtermOriginInvariant.pattern_mem {patSet : Finset (Pattern L)} {s : GoalSet L}
    (h : SubtermOriginInvariant patSet s) {g : MatchGoal L} (hg : g ∈ s) :
    g.announcement.pattern ∈ patSet :=
  (h g hg).1

theorem SubtermOriginInvariant.exists_subterm {patSet : Finset (Pattern L)} {s : GoalSet L}
    (h : SubtermOriginInvariant patSet s) {g : MatchGoal L} (hg : g ∈ s)
    {ℓ' : Pattern L} {p : Position} (hp : (ℓ', p) ∈ g.obligation.entries) :
    ∃ r ∈ g.announcement.pattern.domain,
      p = g.announcement.pos.append r ∧
      g.announcement.pattern.subterm? r = some ℓ'.term :=
  (h g hg).2 ℓ' p hp

theorem SubtermOriginInvariant.le_announcement {patSet : Finset (Pattern L)} {s : GoalSet L}
    (h : SubtermOriginInvariant patSet s) {g : MatchGoal L} (hg : g ∈ s)
    {p : Position} (hp : p ∈ g.obligation.pos) :
    p ≤ g.announcement.pos := by
  rcases MatchObligation.mem_pos_iff.mp hp with ⟨ℓ', hmem⟩
  rcases (h g hg).2 ℓ' p hmem with ⟨r, _, rfl, _⟩
  exact Position.append_le_left g.announcement.pos r

theorem SubtermOriginInvariant.unique_entry {patSet : Finset (Pattern L)} {s : GoalSet L}
    (h : SubtermOriginInvariant patSet s) {g : MatchGoal L} (hg : g ∈ s)
    {ℓ₁ ℓ₂ : Pattern L} {p : Position}
    (h1 : (ℓ₁, p) ∈ g.obligation.entries) (h2 : (ℓ₂, p) ∈ g.obligation.entries) :
    ℓ₁ = ℓ₂ := by
  rcases (h g hg).2 ℓ₁ p h1 with ⟨r₁, _, hp₁, hsub₁⟩
  rcases (h g hg).2 ℓ₂ p h2 with ⟨r₂, _, hp₂, hsub₂⟩
  have hreq : r₁ = r₂ := (Position.append_cancel_left_iff g.announcement.pos r₁ r₂).mp
    (hp₁.symm.trans hp₂)
  subst hreq
  rw [hsub₁] at hsub₂
  exact Pattern.ext (Option.some.inj hsub₂)

theorem SubtermOriginInvariant.isOver [∀ n, DecidableEq (L.Functions n)]
    {patSet : Finset (Pattern L)} {s : GoalSet L}
    (h : SubtermOriginInvariant patSet s) {g : MatchGoal L} (hg : g ∈ s) :
    g.obligation.IsOver patSet := by
  rw [MatchObligation.isOver_iff]
  rintro ⟨ℓ', p⟩ hmem
  rcases (h g hg).1 with hpat
  rcases (h g hg).2 ℓ' p hmem with ⟨r, hr, _, hsub⟩
  exact mem_subpatternSet_iff.mpr ⟨g.announcement.pattern, hpat,
    Pattern.mem_subpatterns_iff.mpr ⟨r, hr, hsub⟩⟩

theorem SubtermOriginInvariant.rootGoal_pos_mem_domainSet {patSet : Finset (Pattern L)}
    {s : GoalSet L} (h : SubtermOriginInvariant patSet s) {g : MatchGoal L} (hg : g ∈ s)
    (hroot : g.IsRootGoal) {p : Position} (hp : p ∈ g.obligation.pos) :
    p ∈ domainSet patSet := by
  rcases MatchObligation.mem_pos_iff.mp hp with ⟨ℓ', hmem⟩
  rcases (h g hg).2 ℓ' p hmem with ⟨r, hr, hp_eq, _⟩
  rw [MatchGoal.isRootGoal_iff.mp hroot, Position.root_append] at hp_eq
  subst hp_eq
  exact mem_domainSet_iff.mpr ⟨g.announcement.pattern, (h g hg).1, hr⟩

end SubtermOrigin

section Invariants

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- Full inductive invariant maintained across all reachable states. -/
private structure StateInvariant (patSet : Finset (Pattern L)) (s : GoalSet L) : Prop where
  nonempty : s.Nonempty
  hasRoot : HasRootGoal s
  subtermOrigin : SubtermOriginInvariant patSet s
  posIncomparable : ∀ p ∈ posMO s, ∀ q ∈ posMO s, p ≠ q → ¬ Position.Comparable p q
  allFresh : ∀ p ∈ posMO s, ∀ ℓ ∈ patSet, MatchGoal.fresh ℓ p ∈ s

/-- Every position in `pos_MO(deriv(s, f))` either comes from `pos_MO(s) \ {L(s)}` or has the
form `L(s).i` with `1 ≤ i ≤ #f`. -/
theorem mem_posMO_deriv_cases {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {s : GoalSet L} {f : FunSym L} {p : Position} (hp : p ∈ posMO (deriv patSet label s f)) :
    (p ∈ posMO s ∧ p ≠ label s) ∨
      ∃ i : ℕ+, i.val ≤ f.arity ∧ p = (label s).append (Position.singleton i) := by
  rcases mem_posMO_iff.mp hp with ⟨g', hg', hp'⟩
  rcases mem_deriv_iff.mp hg' with hu | hr | hf
  · rcases mem_unchangedGoals_iff.mp hu with ⟨hg, hnot⟩
    left
    refine ⟨mem_posMO_iff.mpr ⟨g', hg, hp'⟩, ?_⟩
    intro heq
    subst heq
    exact hnot hp'
  · rcases mem_reducedGoals_iff.mp hr with ⟨g, hg, _, hne, rfl⟩
    rcases MatchObligation.mem_pos_iff.mp hp' with ⟨ℓ', hmem⟩
    rcases mem_reduceEntries_iff.mp hmem with ⟨hmem_g, hne_lbl⟩ | ⟨_, _, i, hi, _, rfl⟩
    · exact Or.inl ⟨mem_posMO_iff.mpr ⟨g, hg, MatchObligation.mem_pos_iff.mpr ⟨ℓ', hmem_g⟩⟩,
        hne_lbl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rcases mem_freshGoals_iff.mp hf with ⟨ℓ, _, i, hi, rfl⟩
    simp only [MatchGoal.obligation_fresh, MatchObligation.pos_singleton,
      Finset.mem_singleton] at hp'
    exact Or.inr ⟨i, hi, hp'⟩

private theorem subtermOrigin_deriv {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {s : GoalSet L} (hs : SubtermOriginInvariant patSet s) (f : FunSym L) :
    SubtermOriginInvariant patSet (deriv patSet label s f) := by
  intro g' hg'
  rcases mem_deriv_iff.mp hg' with hu | hr | hf
  · exact hs g' (mem_unchangedGoals_iff.mp hu).1
  · rcases mem_reducedGoals_iff.mp hr with ⟨g, hg, _, hne, rfl⟩
    refine ⟨(hs g hg).1, fun ℓ' p hp ↦ ?_⟩
    rcases mem_reduceEntries_iff.mp hp with ⟨hmem, _⟩ | ⟨ℓ₀, hmem₀, i, _, hsub, rfl⟩
    · exact (hs g hg).2 ℓ' p hmem
    · rcases (hs g hg).2 ℓ₀ (label s) hmem₀ with ⟨r₀, _, hlbl, hsub₀⟩
      have hsub_full : g.announcement.pattern.subterm? (r₀.append (Position.singleton i)) =
          some ℓ'.term := by
        change subterm? g.announcement.pattern.term (r₀.append (Position.singleton i)) = _
        have hsub₀' : subterm? g.announcement.pattern.term r₀ = some ℓ₀.term := hsub₀
        rw [subterm?_append, hsub₀']
        exact hsub
      refine ⟨r₀.append (Position.singleton i), mem_termDomain_of_subterm?_eq_some hsub_full, ?_,
        hsub_full⟩
      exact (congrArg (fun x ↦ x.append (Position.singleton i)) hlbl).trans
        (Position.append_assoc g.announcement.pos r₀ (Position.singleton i))
  · rcases mem_freshGoals_iff.mp hf with ⟨ℓ, hℓ, i, _, rfl⟩
    refine ⟨by simpa using hℓ, fun ℓ' p hp ↦ ?_⟩
    simp only [MatchGoal.obligation_fresh, MatchObligation.entries_singleton,
      Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    refine ⟨Position.root, by simp, ?_, ?_⟩
    · simp
    · simp

private theorem posMO_deriv_incomparable {patSet : Finset (Pattern L)}
    {label : GoalSet L → Position} {s : GoalSet L}
    (hlbl : label s ∈ posMO s)
    (hincomp : ∀ p ∈ posMO s, ∀ q ∈ posMO s, p ≠ q → ¬ Position.Comparable p q)
    (f : FunSym L) :
    ∀ p ∈ posMO (deriv patSet label s f), ∀ q ∈ posMO (deriv patSet label s f),
      p ≠ q → ¬ Position.Comparable p q := by
  intro p hp q hq hpq
  rcases mem_posMO_deriv_cases hp with ⟨hp_s, hp_ne⟩ | ⟨i, _, rfl⟩
  · rcases mem_posMO_deriv_cases hq with ⟨hq_s, _⟩ | ⟨j, _, rfl⟩
    · exact hincomp p hp_s q hq_s hpq
    · intro hcomp
      rcases Position.comparable_iff.mp hcomp with hle | hle
      · exact hincomp p hp_s (label s) hlbl hp_ne
          (Position.comparable_iff.mpr (Or.inl (le_trans hle (Position.append_le_left _ _))))
      · exact hincomp p hp_s (label s) hlbl hp_ne
          (Position.comparable_of_le_of_le hle (Position.append_le_left _ _))
  · rcases mem_posMO_deriv_cases hq with ⟨hq_s, hq_ne⟩ | ⟨j, _, rfl⟩
    · intro hcomp
      rcases Position.comparable_iff.mp hcomp with hle | hle
      · exact hincomp q hq_s (label s) hlbl hq_ne
          (Position.comparable_of_le_of_le hle (Position.append_le_left _ _))
      · exact hincomp q hq_s (label s) hlbl hq_ne
          (Position.comparable_iff.mpr (Or.inl (le_trans hle (Position.append_le_left _ _))))
    · have hij : i ≠ j := by
        intro heq
        subst heq
        exact hpq rfl
      exact Position.append_singleton_not_comparable hij

private theorem allFresh_deriv {patSet : Finset (Pattern L)} {label : GoalSet L → Position}
    {s : GoalSet L} (hfresh : ∀ p ∈ posMO s, ∀ ℓ ∈ patSet, MatchGoal.fresh ℓ p ∈ s)
    (f : FunSym L) :
    ∀ p ∈ posMO (deriv patSet label s f), ∀ ℓ ∈ patSet,
      MatchGoal.fresh ℓ p ∈ deriv patSet label s f := by
  intro p hp ℓ hℓ
  rcases mem_posMO_deriv_cases hp with ⟨hp_s, hp_ne⟩ | ⟨i, hi, rfl⟩
  · apply mem_deriv_iff.mpr
    left
    refine mem_unchangedGoals_iff.mpr ⟨hfresh p hp_s ℓ hℓ, ?_⟩
    simp [hp_ne.symm]
  · apply mem_deriv_iff.mpr
    right
    right
    exact mem_freshGoals_iff.mpr ⟨ℓ, hℓ, i, hi, rfl⟩

/-- Lifting a goal set whose obligations satisfy `p ≤ q` prefixes every `pos_MO` element by
`gcp(K)`. -/
theorem mem_posMO_liftState_iff {K : GoalSet L} (hK : K.Nonempty)
    (hle : ∀ g ∈ K, ∀ p ∈ g.obligation.pos, p ≤ g.announcement.pos) {p : Position} :
    p ∈ posMO (liftState K hK) ↔ (gcpGoals K hK).append p ∈ posMO K := by
  simp only [mem_posMO_iff, mem_liftState_iff]
  constructor
  · rintro ⟨g', ⟨g, hg, rfl⟩, hp⟩
    have hg_le : ∀ r ∈ g.obligation.pos, r ≤ gcpGoals K hK := fun r hr ↦
      le_trans (hle g hg r hr) (announcement_le_gcpGoals hK hg)
    rw [liftGoal_obligation, mem_liftObligation_pos_iff_of_le hg_le] at hp
    exact ⟨g, hg, hp⟩
  · rintro ⟨g, hg, hp⟩
    have hg_le : ∀ r ∈ g.obligation.pos, r ≤ gcpGoals K hK := fun r hr ↦
      le_trans (hle g hg r hr) (announcement_le_gcpGoals hK hg)
    refine ⟨liftGoal (gcpGoals K hK) g, ⟨g, hg, rfl⟩, ?_⟩
    rw [liftGoal_obligation, mem_liftObligation_pos_iff_of_le hg_le]
    exact hp

private theorem stateInvariant_init {patSet : Finset (Pattern L)} (hL : patSet.Nonempty) :
    StateInvariant patSet (initState patSet) where
  nonempty := initState_nonempty hL
  hasRoot := initState_hasRootGoal hL
  subtermOrigin := by
    intro g hg
    rcases mem_initState_iff.mp hg with ⟨ℓ, hℓ, rfl⟩
    refine ⟨by simpa using hℓ, fun ℓ' p hp ↦ ?_⟩
    simp only [MatchGoal.obligation_fresh, MatchObligation.entries_singleton,
      Finset.mem_singleton, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    refine ⟨Position.root, by simp, ?_, ?_⟩
    · simp
    · simp
  posIncomparable := by
    intro p hp q hq hpq
    rw [posMO_initState hL, Finset.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hpq
  allFresh := by
    intro p hp ℓ hℓ
    rw [posMO_initState hL, Finset.mem_singleton] at hp
    subst hp
    exact mem_initState_iff.mpr ⟨ℓ, hℓ, rfl⟩

private theorem stateInvariant_step {patSet : Finset (Pattern L)}
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s s' : GoalSet L} {f : FunSym L} {p : Position}
    (hs : StateInvariant patSet s) (hstep : (s', p) ∈ stepDelta patSet label s f) :
    StateInvariant patSet s' := by
  rcases mem_stepDelta_iff.mp hstep with ⟨K, hK, rfl, rfl⟩
  have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
  have hKsub : K ⊆ deriv patSet label s f := depClasses_subset_of_mem hK
  have hKconn : ∀ g₁ ∈ K, ∀ g₂ ∈ K, DepRel K g₁ g₂ := by
    rcases mem_depClasses_iff.mp hK with ⟨g₀, _, rfl⟩
    exact depClass_connected
  have hlbl_mem : label s ∈ posMO s := by
    rcases hvalid.exists_rootGoal hs.hasRoot with ⟨g, hg, _, hpos⟩
    exact mem_posMO_iff.mpr ⟨g, hg, hpos⟩
  have horig_deriv : SubtermOriginInvariant patSet (deriv patSet label s f) :=
    subtermOrigin_deriv hs.subtermOrigin f
  have hle_K : ∀ g ∈ K, ∀ r ∈ g.obligation.pos, r ≤ g.announcement.pos := fun g hg r hr ↦
    horig_deriv.le_announcement (hKsub hg) hr
  have hincomp_deriv := posMO_deriv_incomparable (patSet := patSet) hlbl_mem hs.posIncomparable f
  have hfresh_deriv := allFresh_deriv (label := label) hs.allFresh f
  refine ⟨liftState_nonempty K hKne, ?_, ?_, ?_, ?_⟩
  · rcases exists_goal_gcp_of_connected hKne hKconn hle_K with ⟨g, hg, hgcp⟩
    refine hasRootGoal_iff.mpr ⟨liftGoal (gcpGoals K hKne) g,
      mem_liftState_iff.mpr ⟨g, hg, rfl⟩, ?_⟩
    rw [MatchGoal.isRootGoal_iff, liftGoal_announcement, hgcp]
    exact Position.stripPrefix_self _
  · intro g' hg'
    rcases mem_liftState_iff.mp hg' with ⟨g, hg, rfl⟩
    have hg_le : ∀ r ∈ g.obligation.pos, r ≤ gcpGoals K hKne := fun r hr ↦
      le_trans (hle_K g hg r hr) (announcement_le_gcpGoals hKne hg)
    have hq_le : g.announcement.pos ≤ gcpGoals K hKne := announcement_le_gcpGoals hKne hg
    refine ⟨by simpa [liftGoal_announcement] using (horig_deriv g (hKsub hg)).1, fun ℓ' q hq ↦ ?_⟩
    rw [liftGoal_obligation, mem_liftObligation_entries_iff_of_le hg_le] at hq
    rcases (horig_deriv g (hKsub hg)).2 ℓ' ((gcpGoals K hKne).append q) hq with
      ⟨r, hr, hpeq, hsub⟩
    refine ⟨r, by simpa [liftGoal_announcement] using hr, ?_,
      by simpa [liftGoal_announcement] using hsub⟩
    rw [liftGoal_announcement]
    have hcancel : (gcpGoals K hKne).append q =
        (gcpGoals K hKne).append
          ((Position.stripPrefix (gcpGoals K hKne) g.announcement.pos).append r) := by
      rw [← Position.append_assoc, Position.append_stripPrefix hq_le]
      exact hpeq
    exact (Position.append_cancel_left_iff _ _ _).mp hcancel
  · intro p₁ hp₁ p₂ hp₂ hne
    have hp₁' : (gcpGoals K hKne).append p₁ ∈ posMO (deriv patSet label s f) :=
      posMO_mono hKsub ((mem_posMO_liftState_iff hKne hle_K).mp hp₁)
    have hp₂' : (gcpGoals K hKne).append p₂ ∈ posMO (deriv patSet label s f) :=
      posMO_mono hKsub ((mem_posMO_liftState_iff hKne hle_K).mp hp₂)
    have hne' : (gcpGoals K hKne).append p₁ ≠ (gcpGoals K hKne).append p₂ := by
      intro h
      exact hne ((Position.append_cancel_left_iff _ _ _).mp h)
    intro hcomp
    apply hincomp_deriv _ hp₁' _ hp₂' hne'
    rcases Position.comparable_iff.mp hcomp with h12 | h21
    · exact Position.comparable_iff.mpr
        (Or.inl ((Position.append_le_append_left_iff _ _ _).mpr h12))
    · exact Position.comparable_iff.mpr
        (Or.inr ((Position.append_le_append_left_iff _ _ _).mpr h21))
  · intro q hq ℓ hℓ
    have hqK : (gcpGoals K hKne).append q ∈ posMO K :=
      (mem_posMO_liftState_iff hKne hle_K).mp hq
    have hqD : (gcpGoals K hKne).append q ∈ posMO (deriv patSet label s f) :=
      posMO_mono hKsub hqK
    have hfresh_mem : MatchGoal.fresh ℓ ((gcpGoals K hKne).append q) ∈ deriv patSet label s f :=
      hfresh_deriv _ hqD ℓ hℓ
    rcases mem_posMO_iff.mp hqK with ⟨g₁, hg₁, hq₁⟩
    have hdep : DepRel (deriv patSet label s f) g₁
        (MatchGoal.fresh ℓ ((gcpGoals K hKne).append q)) :=
      depRel_of_directDep (directDep_iff.mpr ⟨hKsub hg₁, hfresh_mem,
        ⟨(gcpGoals K hKne).append q, Finset.mem_inter.mpr ⟨hq₁, by simp⟩⟩⟩)
    have hfresh_K : MatchGoal.fresh ℓ ((gcpGoals K hKne).append q) ∈ K := by
      have hmem : MatchGoal.fresh ℓ ((gcpGoals K hKne).append q) ∈
          depClass (deriv patSet label s f) g₁ :=
        mem_depClass_iff.mpr ⟨hfresh_mem, hdep⟩
      rwa [← depClass_eq_of_mem hK hg₁] at hmem
    have hlift_eq :
        liftGoal (gcpGoals K hKne) (MatchGoal.fresh ℓ ((gcpGoals K hKne).append q)) =
          MatchGoal.fresh ℓ q := by
      apply MatchGoal.ext
      · apply MatchObligation.ext
        ext ⟨ℓ', r⟩
        have hle_single : ∀ r' ∈ (MatchGoal.fresh ℓ ((gcpGoals K hKne).append q)).obligation.pos,
            r' ≤ gcpGoals K hKne := by
          intro r' hr'
          simp only [MatchGoal.obligation_fresh, MatchObligation.pos_singleton,
            Finset.mem_singleton] at hr'
          subst hr'
          exact Position.append_le_left _ _
        rw [liftGoal_obligation, mem_liftObligation_entries_iff_of_le hle_single]
        simp
      · rw [liftGoal_announcement]
        apply MatchAnnouncement.ext <;> simp
    exact mem_liftState_iff.mpr ⟨_, hfresh_K, hlift_eq⟩

private theorem stateInvariant_of_reachable {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    StateInvariant patSet s := by
  induction hreach with
  | init => exact stateInvariant_init hL
  | step _ hstep ih => exact stateInvariant_step hvalid ih hstep

/-- Every reachable state satisfies the subterm-origin invariant. -/
theorem reachable_subtermOrigin {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    SubtermOriginInvariant patSet s :=
  (stateInvariant_of_reachable hL hvalid hreach).subtermOrigin

/-- For every reachable state `s` and symbol `f`, `deriv(s, f)` satisfies the subterm-origin
invariant. -/
theorem reachable_deriv_subtermOrigin {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) (f : FunSym L) :
    SubtermOriginInvariant patSet (deriv patSet label s f) :=
  subtermOrigin_deriv (reachable_subtermOrigin hL hvalid hreach) f

/-- Every reachable state is non-empty. -/
theorem reachable_nonempty {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    s.Nonempty :=
  (stateInvariant_of_reachable hL hvalid hreach).nonempty

/-- Proposition `prop:matchobligations`, item 1: for every goal `mo → ℓ@p` in a reachable state,
every position in `pos(mo)` is below `p`. -/
theorem reachable_obligation_le_announcement {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s)
    {g : MatchGoal L} (hg : g ∈ s) {p : Position} (hp : p ∈ g.obligation.pos) :
    p ≤ g.announcement.pos :=
  (reachable_subtermOrigin hL hvalid hreach).le_announcement hg hp

/-- Proposition `prop:matchobligations`, item 2: distinct positions in `pos_MO(s)` of a reachable
state are incomparable. -/
theorem reachable_posMO_incomparable {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s)
    {p q : Position} (hp : p ∈ posMO s) (hq : q ∈ posMO s) (hne : p ≠ q) :
    ¬ Position.Comparable p q :=
  (stateInvariant_of_reachable hL hvalid hreach).posIncomparable p hp q hq hne

/-- Corollary (Section 5): every reachable state has a root goal. -/
theorem reachable_hasRootGoal {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    HasRootGoal s :=
  (stateInvariant_of_reachable hL hvalid hreach).hasRoot

/-- For every reachable state `s`, `L(s) ∈ pos_MO(s)`. -/
theorem reachable_label_mem_posMO {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    label s ∈ posMO s := by
  rcases hvalid.exists_rootGoal (reachable_hasRootGoal hL hvalid hreach) with ⟨g, hg, _, hpos⟩
  exact mem_posMO_iff.mpr ⟨g, hg, hpos⟩

/-- For every reachable state `s`, `L(s) ∈ 𝒟(patSet)`. -/
theorem reachable_label_mem_domainSet {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    label s ∈ domainSet patSet := by
  rcases hvalid.exists_rootGoal (reachable_hasRootGoal hL hvalid hreach) with ⟨g, hg, hroot, hpos⟩
  exact (reachable_subtermOrigin hL hvalid hreach).rootGoal_pos_mem_domainSet hg hroot hpos

/-- Section 7 complexity bound: every reachable state label has length at most the maximal
pattern depth `d`. -/
theorem reachable_label_length_le_maxPatternDepth {patSet : Finset (Pattern L)}
    (hL : patSet.Nonempty) {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    (label s).length ≤ maxPatternDepth patSet :=
  length_le_maxPatternDepth (reachable_label_mem_domainSet hL hvalid hreach)

/-- Proposition `prop:matchobligations`, item 3: distinct positions in `pos_MO(deriv(s, f))` for
a reachable state `s` are incomparable. -/
theorem reachable_deriv_posMO_incomparable {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) (f : FunSym L)
    {p q : Position} (hp : p ∈ posMO (deriv patSet label s f))
    (hq : q ∈ posMO (deriv patSet label s f)) (hne : p ≠ q) :
    ¬ Position.Comparable p q :=
  posMO_deriv_incomparable (reachable_label_mem_posMO hL hvalid hreach)
    (fun _ ha _ hb hab ↦ reachable_posMO_incomparable hL hvalid hreach ha hb hab) f p hp q hq hne

/-- Lemma `lem:rootgoal`: for every reachable state `s`, function symbol `f`, and dependency
equivalence class `K ∈ [deriv(s, f)]_~`, there is a goal `mo → ℓ@gcp(K)` in `K`. -/
theorem exists_goal_gcp_mem_depClass {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) (f : FunSym L)
    {K : GoalSet L} (hK : K ∈ depClasses (deriv patSet label s f)) :
    ∃ g ∈ K, g.announcement.pos = gcpGoals K (depClasses_nonempty_of_mem hK) := by
  have hKconn : ∀ g₁ ∈ K, ∀ g₂ ∈ K, DepRel K g₁ g₂ := by
    rcases mem_depClasses_iff.mp hK with ⟨g₀, _, rfl⟩
    exact depClass_connected
  have horig : SubtermOriginInvariant patSet (deriv patSet label s f) :=
    subtermOrigin_deriv (reachable_subtermOrigin hL hvalid hreach) f
  exact exists_goal_gcp_of_connected (depClasses_nonempty_of_mem hK) hKconn
    (fun g hg p hp ↦ horig.le_announcement (depClasses_subset_of_mem hK hg) hp)

/-- Proposition `prop:allfresh`: whenever a reachable state `s` has a match obligation on position
`p`, it also contains the fresh match goal `ℓ@p → ℓ@p` for every `ℓ ∈ patSet`. -/
theorem reachable_allFresh {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s)
    {p : Position} (hp : p ∈ posMO s) {ℓ : Pattern L} (hℓ : ℓ ∈ patSet) :
    MatchGoal.fresh ℓ p ∈ s :=
  (stateInvariant_of_reachable hL hvalid hreach).allFresh p hp ℓ hℓ

end Invariants

section ReachablePositions

variable {L : FirstOrder.Language.{u, v}}

/-- The set `ℛ` of reachable positions from Lemma `lem:positionbound`:
`{p ∈ ℙ | ∃ q ∈ 𝒟(patSet), ∃ r ∈ ℙ, ∃ i, 1 ≤ i ≤ N ∧ r.p = q.i}`. -/
def reachablePositions (patSet : Finset (Pattern L)) (N : ℕ) : Set Position :=
  {p | ∃ q ∈ domainSet patSet, ∃ r : Position, ∃ i : ℕ+,
    i.val ≤ N ∧ r.append p = q.append (Position.singleton i)}

theorem mem_reachablePositions_iff {patSet : Finset (Pattern L)} {N : ℕ} {p : Position} :
    p ∈ reachablePositions patSet N ↔
      ∃ q ∈ domainSet patSet, ∃ r : Position, ∃ i : ℕ+,
        i.val ≤ N ∧ r.append p = q.append (Position.singleton i) :=
  Iff.rfl

/-- Explicit finite enumeration of `reachablePositions patSet N`. -/
def reachablePositionsFinset (patSet : Finset (Pattern L)) (N : ℕ) : Finset Position :=
  (domainSet patSet).biUnion fun q ↦
    (Finset.univ : Finset (Fin N)).biUnion fun j ↦
      Position.suffixes (q.append (Position.singleton ⟨j.val + 1, Nat.succ_pos _⟩))

theorem mem_reachablePositionsFinset_iff {patSet : Finset (Pattern L)} {N : ℕ} {p : Position} :
    p ∈ reachablePositionsFinset patSet N ↔ p ∈ reachablePositions patSet N := by
  simp only [reachablePositionsFinset, reachablePositions, Set.mem_ofPred_eq,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Position.mem_suffixes_iff]
  constructor
  · rintro ⟨q, hq, j, r, hr⟩
    exact ⟨q, hq, r, ⟨j.val + 1, Nat.succ_pos _⟩, by change j.val + 1 ≤ N; omega, hr⟩
  · rintro ⟨q, hq, r, i, hi, hr⟩
    have hpos : 0 < i.val := i.pos
    have hlt : i.val - 1 < N := by omega
    refine ⟨q, hq, ⟨i.val - 1, hlt⟩, r, ?_⟩
    have hieq : (⟨i.val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = i := by
      apply PNat.eq
      change i.val - 1 + 1 = i.val
      omega
    simpa [hieq] using hr

theorem reachablePositions_suffix_closed {patSet : Finset (Pattern L)} {N : ℕ}
    {a p : Position} (h : a.append p ∈ reachablePositions patSet N) :
    p ∈ reachablePositions patSet N := by
  rcases h with ⟨q, hq, r, i, hi, hr⟩
  exact ⟨q, hq, r.append a, i, hi, by rw [Position.append_assoc, hr]⟩

theorem root_mem_reachablePositions_of_pos {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {N : ℕ} (hN : 0 < N) : Position.root ∈ reachablePositions patSet N :=
  ⟨Position.root, root_mem_domainSet hL, Position.singleton 1, 1, hN, by simp⟩

end ReachablePositions

section Termination

variable {L : FirstOrder.Language.{u, v}} [∀ n, DecidableEq (L.Functions n)]

/-- Unconditional position bound (valid for all finite signatures, including constants-only
signatures with `maxArity L = 0`): for every reachable state `s`, `pos_MO(s) ⊆ {ε} ∪ ℛ`. -/
theorem reachable_posMO_subset_insert_root_reachablePositions [Fintype (FunSym L)]
    {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    ∀ p ∈ posMO s, p = Position.root ∨ p ∈ reachablePositions patSet (maxArity L) := by
  induction hreach with
  | init =>
    intro p hp
    rw [posMO_initState hL, Finset.mem_singleton] at hp
    exact Or.inl hp
  | @step s s' f pstep hreach_s hstep ih =>
    rcases mem_stepDelta_iff.mp hstep with ⟨K, hK, rfl, rfl⟩
    have hKne : K.Nonempty := depClasses_nonempty_of_mem hK
    have horig_deriv : SubtermOriginInvariant patSet (deriv patSet label s f) :=
      subtermOrigin_deriv (reachable_subtermOrigin hL hvalid hreach_s) f
    have hle_K : ∀ g ∈ K, ∀ r ∈ g.obligation.pos, r ≤ g.announcement.pos := fun g hg r hr ↦
      horig_deriv.le_announcement (depClasses_subset_of_mem hK hg) hr
    intro p hp
    have hpK : (gcpGoals K hKne).append p ∈ posMO K :=
      (mem_posMO_liftState_iff hKne hle_K).mp hp
    have hpD : (gcpGoals K hKne).append p ∈ posMO (deriv patSet label s f) :=
      posMO_mono (depClasses_subset_of_mem hK) hpK
    rcases mem_posMO_deriv_cases hpD with ⟨hp_s, _⟩ | ⟨i, hi, heq⟩
    · rcases ih _ hp_s with hroot | hR
      · left
        have hlen := congrArg Position.length hroot
        simp only [Position.length_append, Position.length_root] at hlen
        exact Position.ext (List.eq_nil_of_length_eq_zero (by change p.length = 0; omega))
      · exact Or.inr (reachablePositions_suffix_closed hR)
    · right
      have hlbl_dom : label s ∈ domainSet patSet :=
        reachable_label_mem_domainSet hL hvalid hreach_s
      have hiN : i.val ≤ maxArity L := le_trans hi (arity_le_maxArity f)
      exact ⟨label s, hlbl_dom, gcpGoals K hKne, i, hiN, heq⟩

/-- Lemma `lem:positionbound`: when the signature contains at least one non-constant symbol
(`0 < maxArity L`), every reachable state `s` satisfies `pos_MO(s) ⊆ ℛ`. -/
theorem reachable_posMO_subset_reachablePositions [Fintype (FunSym L)]
    {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    (hN : 0 < maxArity L)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label)
    {s : GoalSet L} (hreach : ReachableState patSet label s) :
    ∀ p ∈ posMO s, p ∈ reachablePositions patSet (maxArity L) := by
  intro p hp
  rcases reachable_posMO_subset_insert_root_reachablePositions hL hvalid hreach p hp with
    rfl | hR
  · exact root_mem_reachablePositions_of_pos hL hN
  · exact hR

/-- Corollary (Section 5): there are finitely many reachable states for any finite signature and
finite non-empty pattern set. -/
theorem finite_reachableStates [Finite (FunSym L)]
    {patSet : Finset (Pattern L)} (hL : patSet.Nonempty)
    {label : GoalSet L → Position} (hvalid : IsValidLabeling label) :
    Set.Finite {s : GoalSet L | ReachableState patSet label s} := by
  let _ : Fintype (FunSym L) := Fintype.ofFinite (FunSym L)
  let Rfin : Finset Position :=
    insert Position.root (reachablePositionsFinset patSet (maxArity L))
  let Pfin : Finset Position := Rfin.biUnion Position.prefixes
  let pairPool : Finset (Pattern L × Position) := subpatternSet patSet ×ˢ Rfin
  let moPool : Finset (MatchObligation L) :=
    pairPool.powerset.biUnion fun E ↦
      if hne : E.Nonempty then {⟨E, hne⟩} else ∅
  let maPool : Finset (MatchAnnouncement L) :=
    (patSet ×ˢ Pfin).image fun ep ↦ ⟨ep.1, ep.2⟩
  let goalPool : Finset (MatchGoal L) :=
    (moPool ×ˢ maPool).image fun gm ↦ ⟨gm.1, gm.2⟩
  have hsub : {s : GoalSet L | ReachableState patSet label s} ⊆
      (goalPool.powerset : Set (GoalSet L)) := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro g hg
    have horig := reachable_subtermOrigin hL hvalid hs
    have hR := reachable_posMO_subset_insert_root_reachablePositions hL hvalid hs
    have hmo_sub : g.obligation.entries ⊆ pairPool := by
      rintro ⟨ℓ', p⟩ hmem
      refine Finset.mem_product.mpr ⟨(MatchObligation.isOver_iff.mp (horig.isOver hg)) _ hmem, ?_⟩
      have hp_pos : p ∈ posMO s :=
        mem_posMO_iff.mpr ⟨g, hg, MatchObligation.mem_pos_iff.mpr ⟨ℓ', hmem⟩⟩
      rcases hR p hp_pos with rfl | hRp
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_reachablePositionsFinset_iff.mpr hRp)
    have hmo_mem : g.obligation ∈ moPool := by
      simp only [moPool, Finset.mem_biUnion, Finset.mem_powerset]
      refine ⟨g.obligation.entries, hmo_sub, ?_⟩
      simp only [dite_eq_left_of_eq_true (eq_true g.obligation.nonempty), Finset.mem_singleton]
    have hma_pos : g.announcement.pos ∈ Pfin := by
      rcases g.obligation.pos_nonempty with ⟨p₀, hp₀⟩
      have hp₀_R : p₀ ∈ Rfin := by
        have hp₀_s : p₀ ∈ posMO s := mem_posMO_iff.mpr ⟨g, hg, hp₀⟩
        rcases hR p₀ hp₀_s with rfl | hRp
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_reachablePositionsFinset_iff.mpr hRp)
      exact Finset.mem_biUnion.mpr ⟨p₀, hp₀_R,
        Position.mem_prefixes_iff.mpr (horig.le_announcement hg hp₀)⟩
    have hma_mem : g.announcement ∈ maPool := by
      simp only [maPool, Finset.mem_image, Finset.mem_product]
      exact ⟨(g.announcement.pattern, g.announcement.pos), ⟨(horig g hg).1, hma_pos⟩, rfl⟩
    simp only [goalPool, Finset.mem_image, Finset.mem_product]
    exact ⟨(g.obligation, g.announcement), ⟨hmo_mem, hma_mem⟩, rfl⟩
  exact goalPool.powerset.finite_toSet.subset hsub

/-- The finite set automaton constructed from a pattern set `patSet` and a valid state labeling
`label` (Sections 4–5). -/
@[expose]
noncomputable def constructedAutomaton [Finite (FunSym L)]
    (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) :
    SetAutomaton L patSet where
  states := (finite_reachableStates hL hvalid).toFinset
  states_nonempty := fun _ hs ↦
    reachable_nonempty hL hvalid ((Set.Finite.mem_toFinset _).mp hs)
  states_valid := fun _ hs _ hg ↦
    let horig := reachable_subtermOrigin hL hvalid ((Set.Finite.mem_toFinset _).mp hs)
    ⟨horig.isOver hg, horig.pattern_mem hg⟩
  init := initState patSet
  init_mem := (Set.Finite.mem_toFinset _).mpr ReachableState.init
  label := label
  delta := stepDelta patSet label
  delta_closed := fun _ hs _ _ hsp ↦
    (Set.Finite.mem_toFinset _).mpr
      (ReachableState.step ((Set.Finite.mem_toFinset _).mp hs) hsp)
  eta := stepEta label
  eta_pattern_mem := fun _ hs _ _ hma ↦
    (reachable_subtermOrigin hL hvalid ((Set.Finite.mem_toFinset _).mp hs)).pattern_mem
      (mem_stepEta_iff.mp hma)

theorem constructedAutomaton_states [Finite (FunSym L)]
    (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) :
    ((constructedAutomaton patSet hL label hvalid).states : Set (GoalSet L)) =
      {s : GoalSet L | ReachableState patSet label s} := by
  ext s
  simp [constructedAutomaton]

theorem constructedAutomaton_init [Finite (FunSym L)]
    (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) :
    (constructedAutomaton patSet hL label hvalid).init = initState patSet :=
  rfl

theorem constructedAutomaton_label [Finite (FunSym L)]
    (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) :
    (constructedAutomaton patSet hL label hvalid).label = label :=
  rfl

theorem constructedAutomaton_delta [Finite (FunSym L)]
    (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) :
    (constructedAutomaton patSet hL label hvalid).delta = stepDelta patSet label :=
  rfl

theorem constructedAutomaton_eta [Finite (FunSym L)]
    (patSet : Finset (Pattern L)) (hL : patSet.Nonempty)
    (label : GoalSet L → Position) (hvalid : IsValidLabeling label) :
    (constructedAutomaton patSet hL label hvalid).eta = stepEta label :=
  rfl

end Termination

end Papers.arxiv_2106_15311
