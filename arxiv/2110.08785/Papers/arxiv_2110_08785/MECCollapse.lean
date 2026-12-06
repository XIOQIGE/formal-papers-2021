module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08785.Prob01

import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith

/-!
# Maximal End Component (MEC) Decomposition and Collapsing

Formalizes the union and disjointness properties of maximal end components (`def:MEC`,
`main.tex:352-355`) and the `CollapseMECs` preprocessing transformation (`alg:II`,
`main.tex:364-366, 392-394`) in Arnd Hartmanns, "Correct Probabilistic Model Checking with
Floating-Point Arithmetic" (`arXiv:2110.08785`).

## Main definitions

* `MDP.EndComponent.union`: union of two intersecting end components.
* `MDP.mecRel`, `MDP.mecSetoid`, `MDP.MECQuotient`, `MDP.mecQuot`: quotient state space
  identifying states lying in a common end component disjoint from `G`.
* `MDP.collapseMECs`, `MDP.collapseGoal`: quotient MDP obtained by collapsing every MEC
  disjoint from `G` into a single state and removing internal transitions when an outgoing
  transition exists.

## Main results

* `MDP.isMEC_disjoint_or_eq`: distinct MECs have disjoint state sets.
* `MDP.exists_mec_ge`: every end component is contained in a maximal end component.
* `MDP.maxReachProb_const_on_endComponent`: `P_max(◇ G)` is constant on any end component
  disjoint from `G`.
* `MDP.maxReachProb_collapseMECs`: `CollapseMECs` preserves `P_max(◇ G)` at every state.
* `MDP.collapseMECs_noNonTrivialEC`: the collapsed MDP has no non-trivial end components
  outside `S_0 ∪ S_1`, guaranteeing unique Bellman fixpoint for `max` reachability.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_08785

namespace MDP

variable {S : Type*} [Fintype S]

private theorem rtg_subMDP_mono {S₁ S₂ : Finset S} {T₁ T₂ : S → Finset (RatDist S)}
    (hS : S₁ ⊆ S₂) (hT : ∀ s, T₁ s ⊆ T₂ s)
    {u v : S₁} (h : Relation.ReflTransGen (subMDPDigraph S₁ T₁).Adj u v) :
    Relation.ReflTransGen (subMDPDigraph S₂ T₂).Adj ⟨u.1, hS u.2⟩ ⟨v.1, hS v.2⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rw [subMDPDigraph_adj_iff] at hbc ⊢
    obtain ⟨μ, hμ, hpos⟩ := hbc
    exact ⟨μ, hT b.1 hμ, hpos⟩

/-- The union of two intersecting end components is again an end component. -/
noncomputable def EndComponent.union [DecidableEq S] {M : MDP S} (E₁ E₂ : M.EndComponent)
    (hinter : (E₁.states ∩ E₂.states).Nonempty) : M.EndComponent := by
  classical
  refine
    { states := E₁.states ∪ E₂.states
      trans := fun s => E₁.trans s ∪ E₂.trans s
      states_nonempty := by
        obtain ⟨w, hw⟩ := hinter
        exact ⟨w, Finset.mem_union_left _ (Finset.mem_inter.mp hw).1⟩
      trans_subset := fun s => Finset.union_subset (E₁.trans_subset s) (E₂.trans_subset s)
      trans_nonempty := fun s hs => by
        rcases Finset.mem_union.mp hs with h1 | h2
        · obtain ⟨μ, hμ⟩ := E₁.trans_nonempty s h1
          exact ⟨μ, Finset.mem_union_left _ hμ⟩
        · obtain ⟨μ, hμ⟩ := E₂.trans_nonempty s h2
          exact ⟨μ, Finset.mem_union_right _ hμ⟩
      trans_empty_of_notMem := fun s hs => by
        rw [Finset.mem_union] at hs
        push Not at hs
        rw [E₁.trans_empty_of_notMem s hs.1, E₂.trans_empty_of_notMem s hs.2, Finset.union_empty]
      closed := fun s _ μ hμ => by
        rcases Finset.mem_union.mp hμ with h1 | h2
        · have hs1 : s ∈ E₁.states := by
            apply Classical.byContradiction
            intro hns
            rw [E₁.trans_empty_of_notMem s hns] at h1
            exact Finset.notMem_empty μ h1
          exact Finset.Subset.trans (E₁.closed s hs1 μ h1) Finset.subset_union_left
        · have hs2 : s ∈ E₂.states := by
            apply Classical.byContradiction
            intro hns
            rw [E₂.trans_empty_of_notMem s hns] at h2
            exact Finset.notMem_empty μ h2
          exact Finset.Subset.trans (E₂.closed s hs2 μ h2) Finset.subset_union_right
      stronglyConnected := by
        rw [isStronglyConnected_iff]
        obtain ⟨w, hw⟩ := hinter
        have hw1 : w ∈ E₁.states := (Finset.mem_inter.mp hw).1
        have hw2 : w ∈ E₂.states := (Finset.mem_inter.mp hw).2
        have hwU : w ∈ E₁.states ∪ E₂.states := Finset.mem_union_left _ hw1
        intro ⟨u, hu⟩ ⟨v, hv⟩
        have huw : Relation.ReflTransGen
            (subMDPDigraph (E₁.states ∪ E₂.states) (fun s => E₁.trans s ∪ E₂.trans s)).Adj
            ⟨u, hu⟩ ⟨w, hwU⟩ := by
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact rtg_subMDP_mono Finset.subset_union_left (fun _ => Finset.subset_union_left)
              ((isStronglyConnected_iff _).mp E₁.stronglyConnected ⟨u, h1⟩ ⟨w, hw1⟩)
          · exact rtg_subMDP_mono Finset.subset_union_right (fun _ => Finset.subset_union_right)
              ((isStronglyConnected_iff _).mp E₂.stronglyConnected ⟨u, h2⟩ ⟨w, hw2⟩)
        have hwv : Relation.ReflTransGen
            (subMDPDigraph (E₁.states ∪ E₂.states) (fun s => E₁.trans s ∪ E₂.trans s)).Adj
            ⟨w, hwU⟩ ⟨v, hv⟩ := by
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact rtg_subMDP_mono Finset.subset_union_left (fun _ => Finset.subset_union_left)
              ((isStronglyConnected_iff _).mp E₁.stronglyConnected ⟨w, hw1⟩ ⟨v, h1⟩)
          · exact rtg_subMDP_mono Finset.subset_union_right (fun _ => Finset.subset_union_right)
              ((isStronglyConnected_iff _).mp E₂.stronglyConnected ⟨w, hw2⟩ ⟨v, h2⟩)
        exact Relation.ReflTransGen.trans huw hwv }

theorem EndComponent.le_union_left [DecidableEq S] {M : MDP S} (E₁ E₂ : M.EndComponent)
    (hinter : (E₁.states ∩ E₂.states).Nonempty) : E₁ ≤ E₁.union E₂ hinter := by
  classical
  exact ⟨Finset.subset_union_left, fun _ => Finset.subset_union_left⟩

theorem EndComponent.le_union_right [DecidableEq S] {M : MDP S} (E₁ E₂ : M.EndComponent)
    (hinter : (E₁.states ∩ E₂.states).Nonempty) : E₂ ≤ E₁.union E₂ hinter := by
  classical
  exact ⟨Finset.subset_union_right, fun _ => Finset.subset_union_right⟩

/-- Distinct maximal end components have disjoint state sets. -/
theorem isMEC_disjoint_or_eq {M : MDP S} {E₁ E₂ : M.EndComponent}
    (h₁ : M.IsMEC E₁) (h₂ : M.IsMEC E₂) :
    Disjoint E₁.states E₂.states ∨ E₁ = E₂ := by
  classical
  by_cases hdisj : Disjoint E₁.states E₂.states
  · exact Or.inl hdisj
  · right
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨w, hw1, hw2⟩ := hdisj
    have hinter : (E₁.states ∩ E₂.states).Nonempty := ⟨w, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩
    let U := E₁.union E₂ hinter
    have h1eq : E₁ = U := le_antisymm (E₁.le_union_left E₂ hinter)
      ((M.isMEC_iff E₁).mp h₁ U (E₁.le_union_left E₂ hinter))
    have h2eq : E₂ = U := le_antisymm (E₁.le_union_right E₂ hinter)
      ((M.isMEC_iff E₂).mp h₂ U (E₁.le_union_right E₂ hinter))
    exact h1eq.trans h2eq.symm

/-- Every end component is contained in a maximal end component (`def:MEC`). -/
theorem exists_mec_ge {M : MDP S} (E : M.EndComponent) :
    ∃ E' : M.EndComponent, E ≤ E' ∧ M.IsMEC E' := by
  let measure : M.EndComponent → ℕ :=
    fun X => (Fintype.card S - X.states.card) + ∑ s : S, ((M.trans s).card - (X.trans s).card)
  suffices h : ∀ n (X : M.EndComponent), measure X ≤ n →
      ∃ E' : M.EndComponent, X ≤ E' ∧ M.IsMEC E' by
    exact h (measure E) E le_rfl
  intro n
  induction n with
  | zero =>
    intro X hX
    refine ⟨X, le_rfl, (M.isMEC_iff X).mpr fun Y hXY => ?_⟩
    have hS_eq : X.states = Y.states := by
      have hsub : X.states ⊆ Y.states := hXY.1
      have hcardX : X.states.card = Fintype.card S := by
        have hle := Finset.card_le_univ X.states
        dsimp only [measure] at hX
        omega
      have hcardY := Finset.card_le_univ Y.states
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hT_eq : ∀ s, X.trans s = Y.trans s := by
      intro s
      have hsub : X.trans s ⊆ Y.trans s := hXY.2 s
      have hzero : (M.trans s).card - (X.trans s).card = 0 := by
        have hsum0 : ∑ u : S, ((M.trans u).card - (X.trans u).card) = 0 := by
          dsimp only [measure] at hX
          omega
        exact Finset.sum_eq_zero_iff.mp hsum0 s (Finset.mem_univ s)
      have hcardY : (Y.trans s).card ≤ (M.trans s).card := Finset.card_le_card (Y.trans_subset s)
      have hcardX : (X.trans s).card ≤ (M.trans s).card := Finset.card_le_card (X.trans_subset s)
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [EndComponent.ext hS_eq (funext hT_eq)]
  | succ k ih =>
    intro X hX
    by_cases hmec : M.IsMEC X
    · exact ⟨X, le_rfl, hmec⟩
    · rw [M.isMEC_iff] at hmec
      push Not at hmec
      obtain ⟨Y, hXY, hnotYX⟩ := hmec
      have hlt : measure Y < measure X := by
        have hS_le : Fintype.card S - Y.states.card ≤ Fintype.card S - X.states.card :=
          Nat.sub_le_sub_left (Finset.card_le_card hXY.1) _
        have hT_le : ∀ s, (M.trans s).card - (Y.trans s).card ≤
            (M.trans s).card - (X.trans s).card :=
          fun s => Nat.sub_le_sub_left (Finset.card_le_card (hXY.2 s)) _
        have hsum_le : ∑ s : S, ((M.trans s).card - (Y.trans s).card) ≤
            ∑ s : S, ((M.trans s).card - (X.trans s).card) :=
          Finset.sum_le_sum fun s _ => hT_le s
        by_cases hSeq : X.states = Y.states
        · have hex : ∃ s, X.trans s ≠ Y.trans s := by
            apply Classical.byContradiction
            intro hall
            push Not at hall
            exact hnotYX (le_of_eq (EndComponent.ext hSeq (funext hall)).symm)
          obtain ⟨s₀, hs₀⟩ := hex
          have hcard_lt : (X.trans s₀).card < (Y.trans s₀).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXY.2 s₀, hs₀⟩)
          have hY_le : (Y.trans s₀).card ≤ (M.trans s₀).card :=
            Finset.card_le_card (Y.trans_subset s₀)
          have hterm_lt : (M.trans s₀).card - (Y.trans s₀).card <
              (M.trans s₀).card - (X.trans s₀).card := by omega
          have hsum_lt : ∑ s : S, ((M.trans s).card - (Y.trans s).card) <
              ∑ s : S, ((M.trans s).card - (X.trans s).card) :=
            Finset.sum_lt_sum (fun s _ => hT_le s) ⟨s₀, Finset.mem_univ s₀, hterm_lt⟩
          dsimp only [measure]
          omega
        · have hcard_lt : X.states.card < Y.states.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXY.1, hSeq⟩)
          have hY_le := Finset.card_le_univ Y.states
          dsimp only [measure]
          omega
      obtain ⟨E', hYE', hE'mec⟩ := ih Y (by omega)
      exact ⟨E', le_trans hXY hYE', hE'mec⟩

/-- Maximum reachability probability `P_max(◇ G)` is constant on every end component disjoint
from `G`. -/
theorem maxReachProb_const_on_endComponent (M : MDP S) (G : Finset S) (E : M.EndComponent)
    (hdisj : Disjoint E.states G) {s t : S} (hs : s ∈ E.states) (ht : t ∈ E.states) :
    M.maxReachProb G s = M.maxReachProb G t := by
  classical
  let p := M.maxReachProb G
  obtain ⟨u₀, hu₀E, hu₀_min⟩ := Finset.exists_min_image E.states p E.states_nonempty
  have hconst : ∀ v ∈ E.states, p v = p u₀ := by
    intro v hv
    have hpath := (isStronglyConnected_iff _).mp E.stronglyConnected ⟨u₀, hu₀E⟩ ⟨v, hv⟩
    have hstep : ∀ x y : E.states,
        Relation.ReflTransGen (subMDPDigraph E.states E.trans).Adj x y →
        p x.1 = p u₀ → p y.1 = p u₀ := by
      intro x y hxy
      induction hxy with
      | refl => exact id
      | @tail a b _ hab ih =>
        intro hx
        have ha : p a.1 = p u₀ := ih hx
        rw [subMDPDigraph_adj_iff] at hab
        obtain ⟨μ, hμE, hpos⟩ := hab
        have haG : a.1 ∉ G := Finset.disjoint_left.mp hdisj a.2
        have hbell := M.optReachProb_bellman G .max a.1
        have hopt_eq : M.optReachProb G .max = p := funext (M.optReachProb_max G)
        rw [M.bellmanOp_of_notMem G .max _ haG, hopt_eq] at hbell
        have hexp_le : μ.expect p ≤ p a.1 := by
          rw [← hbell]
          exact M.expect_le_transBellmanOp_max p (E.trans_subset a.1 hμE)
        have hge : p u₀ ≤ p b.1 := hu₀_min b.1 b.2
        apply le_antisymm _ hge
        apply Classical.byContradiction
        intro hnot
        push Not at hnot
        have hlt : μ.expect (fun z => -p z) < -p u₀ := by
          refine μ.expect_lt_const_of_lt (c := -p u₀) (fun z hz => ?_)
            ((RatDist.mem_support_iff μ b.1).mpr hpos) (by linarith)
          have hzE : z ∈ E.states := E.closed a.1 a.2 μ hμE hz
          linarith [hu₀_min z hzE]
        have hneg : μ.expect (fun z => -p z) = -μ.expect p := by
          rw [RatDist.expect_eq_sum, RatDist.expect_eq_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z _ => by ring
        linarith
    exact hstep ⟨u₀, hu₀E⟩ ⟨v, hv⟩ hpath rfl
  exact (hconst s hs).trans (hconst t ht).symm

/-- Equivalence relation identifying states that belong to a common end component disjoint
from `G` (`alg:II`, `main.tex:365, 393`). -/
def mecRel (M : MDP S) (G : Finset S) (s t : S) : Prop :=
  s = t ∨ ∃ E : M.EndComponent, Disjoint E.states G ∧ s ∈ E.states ∧ t ∈ E.states

theorem mecRel_equivalence (M : MDP S) (G : Finset S) : Equivalence (M.mecRel G) where
  refl _ := Or.inl rfl
  symm := by
    rintro s t (rfl | ⟨E, hdisj, hs, ht⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨E, hdisj, ht, hs⟩
  trans := by
    classical
    rintro s t u (rfl | ⟨E₁, hd₁, hs₁, ht₁⟩) htu
    · exact htu
    · rcases htu with rfl | ⟨E₂, hd₂, ht₂, hu₂⟩
      · exact Or.inr ⟨E₁, hd₁, hs₁, ht₁⟩
      · have hinter : (E₁.states ∩ E₂.states).Nonempty := ⟨t, Finset.mem_inter.mpr ⟨ht₁, ht₂⟩⟩
        let U := E₁.union E₂ hinter
        have hdU : Disjoint U.states G := Finset.disjoint_union_left.mpr ⟨hd₁, hd₂⟩
        exact Or.inr ⟨U, hdU, Finset.mem_union_left _ hs₁, Finset.mem_union_right _ hu₂⟩

/-- Setoid induced by `mecRel`. -/
def mecSetoid (M : MDP S) (G : Finset S) : Setoid S where
  r := M.mecRel G
  iseqv := M.mecRel_equivalence G

/-- Quotient state space after collapsing MECs disjoint from `G`. -/
@[ext]
structure MECQuotient (M : MDP S) (G : Finset S) where
  /-- Underlying equivalence class of states. -/
  toQuot : Quotient (M.mecSetoid G)

/-- Canonical projection `S → MECQuotient M G`. -/
def mecQuot (M : MDP S) (G : Finset S) (s : S) : M.MECQuotient G :=
  ⟨Quotient.mk (M.mecSetoid G) s⟩

theorem mecQuot_surjective (M : MDP S) (G : Finset S) :
    Function.Surjective (M.mecQuot G) := by
  rintro ⟨q⟩
  obtain ⟨s, rfl⟩ := Quotient.exists_rep q
  exact ⟨s, rfl⟩

theorem mecQuot_eq_iff (M : MDP S) (G : Finset S) (s t : S) :
    M.mecQuot G s = M.mecQuot G t ↔ M.mecRel G s t := by
  let _ := M.init
  constructor
  · intro h
    exact Quotient.exact (congrArg MECQuotient.toQuot h)
  · intro h
    exact MECQuotient.ext (Quotient.sound h)

noncomputable instance instFintypeMECQuotient (M : MDP S) (G : Finset S) :
    Fintype (M.MECQuotient G) := by
  classical
  exact Fintype.ofSurjective (M.mecQuot G) (M.mecQuot_surjective G)

/-- Goal state set in the MEC-collapsed quotient MDP. -/
noncomputable def collapseGoal (M : MDP S) (G : Finset S) : Finset (M.MECQuotient G) := by
  classical
  exact G.image (M.mecQuot G)

theorem mem_collapseGoal_iff (M : MDP S) (G : Finset S) (s : S) :
    M.mecQuot G s ∈ M.collapseGoal G ↔ s ∈ G := by
  classical
  unfold collapseGoal
  rw [Finset.mem_image]
  constructor
  · rintro ⟨g, hg, hEq⟩
    rw [M.mecQuot_eq_iff] at hEq
    rcases hEq with rfl | ⟨E, hdisj, hgE, _⟩
    · exact hg
    · exact (Finset.disjoint_left.mp hdisj hgE hg).elim
  · intro hs
    exact ⟨s, hs, rfl⟩

/-- Preimage equivalence class of a quotient state `q`. -/
noncomputable def mecClass (M : MDP S) (G : Finset S) (q : M.MECQuotient G) : Finset S := by
  classical
  exact Finset.univ.filter (fun s => M.mecQuot G s = q)

theorem mem_mecClass_iff (M : MDP S) (G : Finset S) (q : M.MECQuotient G) (s : S) :
    s ∈ M.mecClass G q ↔ M.mecQuot G s = q := by
  classical
  change s ∈ Finset.univ.filter (fun u => M.mecQuot G u = q) ↔ M.mecQuot G s = q
  simp

theorem mecClass_nonempty (M : MDP S) (G : Finset S) (q : M.MECQuotient G) :
    (M.mecClass G q).Nonempty := by
  obtain ⟨s, hs⟩ := M.mecQuot_surjective G q
  exact ⟨s, (M.mem_mecClass_iff G q s).mpr hs⟩

/-- Leaving transitions of a quotient state `q`: pushed-forward distributions of transitions in
`mecClass G q` whose support does not remain wholly inside `mecClass G q`. -/
noncomputable def mecLeavingTrans (M : MDP S) (G : Finset S) (q : M.MECQuotient G) :
    Finset (RatDist (M.MECQuotient G)) := by
  classical
  exact (M.mecClass G q).biUnion fun s =>
    ((M.trans s).filter (fun μ => ¬(μ.support ⊆ M.mecClass G q))).image
      (RatDist.map (M.mecQuot G))

theorem mem_mecLeavingTrans_iff (M : MDP S) (G : Finset S) (q : M.MECQuotient G)
    (ν : RatDist (M.MECQuotient G)) :
    ν ∈ M.mecLeavingTrans G q ↔
      ∃ s ∈ M.mecClass G q, ∃ μ ∈ M.trans s,
        ¬(μ.support ⊆ M.mecClass G q) ∧
          (by classical exact μ.map (M.mecQuot G)) = ν := by
  classical
  simp only [mecLeavingTrans, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨s, hs, μ, ⟨hμ, hnot⟩, hEq⟩
    exact ⟨s, hs, μ, hμ, hnot, hEq⟩
  · rintro ⟨s, hs, μ, hμ, hnot, hEq⟩
    exact ⟨s, hs, μ, ⟨hμ, hnot⟩, hEq⟩

/-- The MEC-collapsed quotient MDP `CollapseMECs(M, G)` (`alg:II`, `main.tex:365, 393`):
every MEC disjoint from `G` is merged into a single quotient state whose transitions are its
outgoing transitions (or a single self-loop if no outgoing transition exists); goal states become
absorbing singletons. -/
noncomputable def collapseMECs (M : MDP S) (G : Finset S) : MDP (M.MECQuotient G) := by
  classical
  refine
    { init := M.mecQuot G M.init
      trans := fun q =>
        if q ∈ M.collapseGoal G then {RatDist.dirac q}
        else if (M.mecLeavingTrans G q).Nonempty then M.mecLeavingTrans G q
        else {RatDist.dirac q}
      trans_nonempty := fun q => by
        split_ifs with hG hne
        · exact Finset.singleton_nonempty _
        · exact hne
        · exact Finset.singleton_nonempty _ }

theorem collapseMECs_init (M : MDP S) (G : Finset S) :
    (M.collapseMECs G).init = M.mecQuot G M.init := by rfl

theorem dirac_notMem_mecLeavingTrans (M : MDP S) (G : Finset S) (q : M.MECQuotient G) :
    (by classical exact RatDist.dirac q) ∉ M.mecLeavingTrans G q := by
  classical
  intro hmem
  rw [M.mem_mecLeavingTrans_iff] at hmem
  obtain ⟨s, _, μ, _, hnotSub, hEq⟩ := hmem
  rw [Finset.not_subset] at hnotSub
  obtain ⟨t, ht_supp, ht_notC⟩ := hnotSub
  have hqt : M.mecQuot G t ≠ q := by
    rwa [M.mem_mecClass_iff] at ht_notC
  have ht_map : M.mecQuot G t ∈ (μ.map (M.mecQuot G)).support :=
    (RatDist.mem_support_map_iff (M.mecQuot G) μ _).mpr ⟨t, ht_supp, rfl⟩
  have ht_pos : 0 < (μ.map (M.mecQuot G)) (M.mecQuot G t) :=
    (RatDist.mem_support_iff _ _).mp ht_map
  have hdirac : (RatDist.dirac q) (M.mecQuot G t) = 0 := by
    simp only [RatDist.dirac_apply, hqt, ↓reduceIte]
  have h0 : (μ.map (M.mecQuot G)) (M.mecQuot G t) = 0 := by
    rw [hEq, hdirac]
  linarith

/-- `CollapseMECs` preserves maximum reachability probabilities at every state (`main.tex:393`). -/
theorem maxReachProb_collapseMECs (M : MDP S) (G : Finset S) (s : S) :
    (M.collapseMECs G).maxReachProb (M.collapseGoal G) (M.mecQuot G s) = M.maxReachProb G s := by
  classical
  let M' := M.collapseMECs G
  let G' := M.collapseGoal G
  let p := M.maxReachProb G
  let p' := M'.maxReachProb G'
  -- Step 1: `p` descends to `pBar : MECQuotient M G → ℝ`.
  have hp_compat : ∀ a b : S, M.mecRel G a b → p a = p b := by
    rintro a b (rfl | ⟨E, hdisj, ha, hb⟩)
    · rfl
    · exact M.maxReachProb_const_on_endComponent G E hdisj ha hb
  let pBar : M.MECQuotient G → ℝ :=
    fun q => Quotient.liftOn q.toQuot p hp_compat
  have hpBar_quot : ∀ x : S, pBar (M.mecQuot G x) = p x := fun _ => rfl
  -- Step 2: `p' ≤ pBar` because `pBar` is a nonnegative pre-fixpoint of `M'.bellmanOp G' .max`.
  have hle1 : ∀ q : M.MECQuotient G, p' q ≤ pBar q := by
    intro q
    dsimp only [p']
    rw [← optReachProb_max]
    refine M'.optReachProb_le_of_prefixed G' .max (fun r => ?_) (fun r => ?_) q
    · obtain ⟨x, rfl⟩ := M.mecQuot_surjective G r
      rw [hpBar_quot]
      exact M.maxReachProb_nonneg G x
    · obtain ⟨x, rfl⟩ := M.mecQuot_surjective G r
      by_cases hxG : M.mecQuot G x ∈ G'
      · rw [M'.bellmanOp_of_mem G' .max _ hxG, hpBar_quot]
        have hx : x ∈ G := (M.mem_collapseGoal_iff G x).mp hxG
        have hp1 : p x = 1 := by
          dsimp only [p]; rw [← optReachProb_max]; exact M.optReachProb_eq_one_of_mem G .max hx
        linarith
      · rw [M'.bellmanOp_of_notMem G' .max _ hxG]
        obtain ⟨ν, hν, hν_eq⟩ := M'.exists_trans_eq_transBellmanOp .max pBar (M.mecQuot G x)
        rw [← hν_eq]
        have hν_cases : ν ∈ M.mecLeavingTrans G (M.mecQuot G x) ∨
            ν = RatDist.dirac (M.mecQuot G x) := by
          change ν ∈ (if M.mecQuot G x ∈ G' then {RatDist.dirac (M.mecQuot G x)}
            else if (M.mecLeavingTrans G (M.mecQuot G x)).Nonempty then
              M.mecLeavingTrans G (M.mecQuot G x)
            else {RatDist.dirac (M.mecQuot G x)}) at hν
          simp only [hxG, ↓reduceIte] at hν
          split_ifs at hν with hne
          · exact Or.inl hν
          · exact Or.inr (Finset.mem_singleton.mp hν)
        rcases hν_cases with hleave | rfl
        · rw [M.mem_mecLeavingTrans_iff] at hleave
          obtain ⟨t, htC, μ, hμ, _, hmap⟩ := hleave
          have hqt : M.mecQuot G t = M.mecQuot G x := (M.mem_mecClass_iff G _ t).mp htC
          have htG : t ∉ G := fun hg => hxG (hqt ▸ (M.mem_collapseGoal_iff G t).mpr hg)
          have hmap_exp : ν.expect pBar = μ.expect p := by
            rw [← hmap, RatDist.expect_map]
            rfl
          rw [hmap_exp, hpBar_quot, ← hpBar_quot x, ← hqt, hpBar_quot]
          have hbell := M.optReachProb_bellman G .max t
          have hopt_eq : M.optReachProb G .max = p := funext (M.optReachProb_max G)
          rw [M.bellmanOp_of_notMem G .max _ htG, hopt_eq] at hbell
          rw [← hbell]
          exact M.expect_le_transBellmanOp_max p hμ
        · rw [RatDist.expect_dirac]
  -- Step 3: `p ≤ p' ∘ mecQuot` since `p' ∘ mecQuot` is a nonnegative pre-fixpoint of `M.bellmanOp`.
  have hle2 : ∀ x : S, p x ≤ p' (M.mecQuot G x) := by
    intro x
    dsimp only [p]
    rw [← optReachProb_max]
    refine M.optReachProb_le_of_prefixed G .max
      (fun y => M'.maxReachProb_nonneg G' (M.mecQuot G y)) (fun y => ?_) x
    by_cases hyG : y ∈ G
    · rw [M.bellmanOp_of_mem G .max _ hyG]
      have hyG' : M.mecQuot G y ∈ G' := (M.mem_collapseGoal_iff G y).mpr hyG
      have hp1 : p' (M.mecQuot G y) = 1 := by
        dsimp only [p']; rw [← optReachProb_max]; exact M'.optReachProb_eq_one_of_mem G' .max hyG'
      linarith
    · rw [M.bellmanOp_of_notMem G .max _ hyG]
      obtain ⟨μ, hμ, hμ_eq⟩ := M.exists_trans_eq_transBellmanOp .max
        (fun z => p' (M.mecQuot G z)) y
      rw [← hμ_eq]
      by_cases hsub : μ.support ⊆ M.mecClass G (M.mecQuot G y)
      · have heq : μ.expect (fun z => p' (M.mecQuot G z)) = p' (M.mecQuot G y) := by
          rw [RatDist.expect_eq_sum_support]
          calc
            ∑ z ∈ μ.support, ((μ z : ℚ) : ℝ) * p' (M.mecQuot G z)
                = ∑ z ∈ μ.support, ((μ z : ℚ) : ℝ) * p' (M.mecQuot G y) := by
                  refine Finset.sum_congr rfl fun z hz => ?_
                  rw [(M.mem_mecClass_iff G _ z).mp (hsub hz)]
            _ = (∑ z ∈ μ.support, ((μ z : ℚ) : ℝ)) * p' (M.mecQuot G y) :=
                  (Finset.sum_mul _ _ _).symm
            _ = p' (M.mecQuot G y) := by
                  have hsum : (∑ z ∈ μ.support, ((μ z : ℚ) : ℝ)) = 1 := by
                    exact_mod_cast μ.sum_support_eq_one
                  rw [hsum, one_mul]
        linarith
      · have hleave : μ.map (M.mecQuot G) ∈ M.mecLeavingTrans G (M.mecQuot G y) := by
          rw [M.mem_mecLeavingTrans_iff]
          exact ⟨y, (M.mem_mecClass_iff G _ y).mpr rfl, μ, hμ, hsub, rfl⟩
        have hyG' : M.mecQuot G y ∉ G' := fun h => hyG ((M.mem_collapseGoal_iff G y).mp h)
        have htrans : μ.map (M.mecQuot G) ∈ M'.trans (M.mecQuot G y) := by
          change μ.map (M.mecQuot G) ∈ (if M.mecQuot G y ∈ G' then _
            else if (M.mecLeavingTrans G (M.mecQuot G y)).Nonempty then
              M.mecLeavingTrans G (M.mecQuot G y)
            else _)
          have hne_l : (M.mecLeavingTrans G (M.mecQuot G y)).Nonempty := ⟨_, hleave⟩
          simp only [hyG', hne_l, ↓reduceIte]
          exact hleave
        have hbell := M'.optReachProb_bellman G' .max (M.mecQuot G y)
        have hopt'_eq : M'.optReachProb G' .max = p' := funext (M'.optReachProb_max G')
        rw [M'.bellmanOp_of_notMem G' .max _ hyG', hopt'_eq] at hbell
        rw [← RatDist.expect_map]
        exact le_trans (M'.expect_le_transBellmanOp_max p' htrans) (le_of_eq hbell)
  exact le_antisymm (hle1 (M.mecQuot G s)) (hle2 s)

/-- Any equivalence class `mecClass G q` with at least two elements is the state set of an
end component of `M` disjoint from `G`. -/
private theorem exists_endComponent_of_mecClass_nontrivial (M : MDP S) (G : Finset S)
    (q : M.MECQuotient G) (hcard : 2 ≤ (M.mecClass G q).card) :
    ∃ E : M.EndComponent, E.states = M.mecClass G q ∧ Disjoint E.states G := by
  classical
  obtain ⟨s₀, hs₀⟩ := M.mecClass_nonempty G q
  have hother : ∃ t ∈ M.mecClass G q, t ≠ s₀ := by
    apply Classical.byContradiction
    intro hnone
    push Not at hnone
    have hsub : M.mecClass G q ⊆ {s₀} := fun t ht => Finset.mem_singleton.mpr (hnone t ht)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨t₀, ht₀, ht₀_ne⟩ := hother
  have hrel0 : M.mecRel G s₀ t₀ :=
    (M.mecQuot_eq_iff G s₀ t₀).mp
      (((M.mem_mecClass_iff G q s₀).mp hs₀).trans ((M.mem_mecClass_iff G q t₀).mp ht₀).symm)
  rcases hrel0 with hEq | ⟨E₀, hd₀, hs₀E₀, _⟩
  · exact (ht₀_ne hEq.symm).elim
  · -- Grow `E₀` by adjoining an end component for every element of `mecClass G q`.
    have hgrow : ∀ (A : Finset S), A ⊆ M.mecClass G q →
        ∃ E : M.EndComponent, Disjoint E.states G ∧ s₀ ∈ E.states ∧ A ⊆ E.states := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨E₀, hd₀, hs₀E₀, Finset.empty_subset _⟩
      | @insert a A' ha ih =>
        intro hsub
        obtain ⟨E, hdE, hs₀E, hA'E⟩ := ih (Finset.Subset.trans (Finset.subset_insert a A') hsub)
        have haC : a ∈ M.mecClass G q := hsub (Finset.mem_insert_self a A')
        by_cases has₀ : a = s₀
        · refine ⟨E, hdE, hs₀E, ?_⟩
          rw [Finset.insert_subset_iff]
          exact ⟨has₀ ▸ hs₀E, hA'E⟩
        · have hrel : M.mecRel G s₀ a :=
            (M.mecQuot_eq_iff G s₀ a).mp
              (((M.mem_mecClass_iff G q s₀).mp hs₀).trans ((M.mem_mecClass_iff G q a).mp haC).symm)
          rcases hrel with hEq | ⟨Ea, hda, hs₀Ea, haEa⟩
          · exact (has₀ hEq.symm).elim
          · have hinter : (E.states ∩ Ea.states).Nonempty :=
              ⟨s₀, Finset.mem_inter.mpr ⟨hs₀E, hs₀Ea⟩⟩
            let U := E.union Ea hinter
            refine ⟨U, Finset.disjoint_union_left.mpr ⟨hdE, hda⟩,
              Finset.mem_union_left _ hs₀E, ?_⟩
            rw [Finset.insert_subset_iff]
            exact ⟨Finset.mem_union_right _ haEa, Finset.Subset.trans hA'E Finset.subset_union_left⟩
    obtain ⟨E, hdE, hs₀E, hCE⟩ := hgrow (M.mecClass G q) Finset.Subset.rfl
    have hEC : E.states ⊆ M.mecClass G q := by
      intro x hx
      rw [M.mem_mecClass_iff]
      have hrel : M.mecRel G x s₀ := Or.inr ⟨E, hdE, hx, hs₀E⟩
      exact ((M.mecQuot_eq_iff G x s₀).mpr hrel).trans ((M.mem_mecClass_iff G q s₀).mp hs₀)
    exact ⟨E, Finset.Subset.antisymm hEC hCE, hdE⟩

/-- `CollapseMECs(M, G)` eliminates all non-trivial end components outside `S_0 ∪ S_1`
(`alg:II`, `main.tex:365, 392-394`), ensuring uniqueness of the `max` Bellman fixpoint. -/
theorem collapseMECs_noNonTrivialEC (M : MDP S) (G : Finset S) :
    (M.collapseMECs G).NoNonTrivialEC (M.collapseGoal G) := by
  classical
  let M' := M.collapseMECs G
  let G' := M.collapseGoal G
  rw [M'.noNonTrivialEC_iff G']
  intro E' hdisj01
  have hdisjG' : Disjoint E'.states G' :=
    Disjoint.mono_right (Finset.Subset.trans (M'.subset_probOneStates G' .max)
      Finset.subset_union_right) hdisj01
  have hdisj0 : Disjoint E'.states (M'.probZeroStates G' .max) :=
    Disjoint.mono_right Finset.subset_union_left hdisj01
  by_cases hcard1 : E'.states.card ≤ 1
  · -- Singleton end component `{q}` in `M'` must have `dirac q ∈ M'.trans q`, forcing `q ∈ S_0`.
    obtain ⟨q, hqE⟩ := E'.states_nonempty
    have hE'eq : E'.states = {q} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hqE)
        (by simpa using hcard1)).symm
    have hqG' : q ∉ G' := Finset.disjoint_left.mp hdisjG' hqE
    obtain ⟨ν, hνE⟩ := E'.trans_nonempty q hqE
    have hνM' : ν ∈ M'.trans q := E'.trans_subset q hνE
    have hν_supp : ν.support ⊆ {q} := hE'eq ▸ E'.closed q hqE ν hνE
    have hν_eq : ν = RatDist.dirac q := by
      apply DFunLike.ext
      intro r
      by_cases hr : r = q
      · subst hr
        simp only [RatDist.dirac_apply, ↓reduceIte]
        have hsum1 := ν.sum_support_eq_one
        have hsupp_eq : ν.support = {r} := by
          apply Finset.eq_of_subset_of_card_le hν_supp
          have hne : ν.support.Nonempty := by
            apply Classical.byContradiction
            intro hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hsum1
            norm_num at hsum1
          simpa using Finset.one_le_card.mpr hne
        rw [hsupp_eq, Finset.sum_singleton] at hsum1
        exact hsum1
      · simp only [RatDist.dirac_apply, hr, ↓reduceIte]
        have hr_not : r ∉ ν.support := fun h => hr (Finset.mem_singleton.mp (hν_supp h))
        exact RatDist.apply_eq_zero_of_notMem_support hr_not
    have hno_leave : ¬(M.mecLeavingTrans G q).Nonempty := by
      intro hne
      have htrans_eq : M'.trans q = M.mecLeavingTrans G q := by
        change (if q ∈ G' then _ else if (M.mecLeavingTrans G q).Nonempty then
          M.mecLeavingTrans G q else _) = _
        simp only [hqG', ↓reduceIte, hne]
      rw [htrans_eq, hν_eq] at hνM'
      exact M.dirac_notMem_mecLeavingTrans G q hνM'
    have htrans_dirac : M'.trans q = {RatDist.dirac q} := by
      change (if q ∈ G' then _ else if (M.mecLeavingTrans G q).Nonempty then
        M.mecLeavingTrans G q else _) = _
      simp only [hqG', ↓reduceIte, hno_leave]
    have hq_zero : M'.optReachProb G' .max q = 0 := by
      apply le_antisymm _ (M'.optReachProb_nonneg G' .max q)
      let w : M.MECQuotient G → ℝ := fun r => if r = q then 0 else 1
      have hw : M'.optReachProb G' .max q ≤ w q := by
        refine M'.optReachProb_le_of_prefixed G' .max
          (fun r => by dsimp only [w]; split_ifs <;> norm_num) (fun r => ?_) q
        by_cases hrq : r = q
        · subst hrq
          rw [M'.bellmanOp_of_notMem G' .max _ hqG']
          dsimp only [w]
          simp only [↓reduceIte]
          obtain ⟨μ, hμ, hμ_eq⟩ := M'.exists_trans_eq_transBellmanOp .max w r
          rw [← hμ_eq]
          rw [htrans_dirac, Finset.mem_singleton] at hμ
          subst hμ
          rw [RatDist.expect_dirac]
          simp [w]
        · dsimp only [w]
          simp only [hrq, ↓reduceIte]
          by_cases hrG : r ∈ G'
          · rw [M'.bellmanOp_of_mem G' .max _ hrG]
          · rw [M'.bellmanOp_of_notMem G' .max _ hrG]
            obtain ⟨μ, _, hμ_eq⟩ := M'.exists_trans_eq_transBellmanOp .max w r
            rw [← hμ_eq]
            calc
              μ.expect w ≤ μ.expect (fun _ => 1) :=
                μ.expect_mono fun z => by dsimp only [w]; split_ifs <;> norm_num
              _ = 1 := μ.expect_const 1
      simpa [w] using hw
    have hq0 : q ∈ M'.probZeroStates G' .max := (M'.mem_probZeroStates_iff G' .max q).mpr hq_zero
    exact Finset.disjoint_left.mp hdisj0 hqE hq0
  · -- Multi-state `E'` lifts to a single end component in `M`, contradicting `|E'| ≥ 2`.
    push Not at hcard1
    let S' : Finset S := Finset.univ.filter (fun s => M.mecQuot G s ∈ E'.states)
    have hS'_disj : Disjoint S' G := by
      rw [Finset.disjoint_left]
      intro s hsS hsG
      have hqE : M.mecQuot G s ∈ E'.states := (Finset.mem_filter.mp hsS).2
      have hqG : M.mecQuot G s ∈ G' := (M.mem_collapseGoal_iff G s).mpr hsG
      exact Finset.disjoint_left.mp hdisjG' hqE hqG
    have hq_leave : ∀ q ∈ E'.states, E'.trans q ⊆ M.mecLeavingTrans G q := by
      intro q hqE
      have hqG' : q ∉ G' := Finset.disjoint_left.mp hdisjG' hqE
      have hne_leave : (M.mecLeavingTrans G q).Nonempty := by
        apply Classical.byContradiction
        intro hno
        have htrans_eq : M'.trans q = {RatDist.dirac q} := by
          change (if q ∈ G' then _ else if (M.mecLeavingTrans G q).Nonempty then
            M.mecLeavingTrans G q else _) = _
          simp only [hqG', ↓reduceIte, hno]
        -- With only `dirac q`, `q` cannot reach any distinct state in `E'`.
        have hother : ∃ r ∈ E'.states, r ≠ q := by
          apply Classical.byContradiction
          intro hall
          push Not at hall
          have hsub : E'.states ⊆ {q} := fun r hr => Finset.mem_singleton.mpr (hall r hr)
          have hc := Finset.card_le_card hsub
          simp at hc
          omega
        obtain ⟨r, hrE, hrq⟩ := hother
        have hpath := (isStronglyConnected_iff _).mp E'.stronglyConnected ⟨q, hqE⟩ ⟨r, hrE⟩
        have hstay : ∀ x y : E'.states,
            Relation.ReflTransGen (subMDPDigraph E'.states E'.trans).Adj x y →
            x.1 = q → y.1 = q := by
          intro x y hxy
          induction hxy with
          | refl => exact id
          | @tail a b _ hab ih =>
            intro hx
            have ha : a.1 = q := ih hx
            rw [subMDPDigraph_adj_iff] at hab
            obtain ⟨ν, hνE, hpos⟩ := hab
            have hνM' : ν ∈ M'.trans q := ha ▸ E'.trans_subset a.1 hνE
            rw [htrans_eq, Finset.mem_singleton] at hνM'
            subst hνM'
            rw [RatDist.dirac_apply] at hpos
            by_cases hbq : b.1 = q
            · exact hbq
            · simp only [hbq, ↓reduceIte] at hpos
              exact (lt_irrefl (0 : ℚ) hpos).elim
        exact hrq (hstay ⟨q, hqE⟩ ⟨r, hrE⟩ hpath rfl)
      have htrans_eq : M'.trans q = M.mecLeavingTrans G q := by
        change (if q ∈ G' then _ else if (M.mecLeavingTrans G q).Nonempty then
          M.mecLeavingTrans G q else _) = _
        simp only [hqG', ↓reduceIte, hne_leave]
      exact htrans_eq ▸ E'.trans_subset q
    let T' : S → Finset (RatDist S) :=
      fun s => if s ∈ S' then (M.trans s).filter (fun μ => μ.support ⊆ S') else ∅
    have hT'_sub : ∀ s, T' s ⊆ M.trans s := by
      intro s
      dsimp only [T']
      split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
    have hS'_ne : S'.Nonempty := by
      obtain ⟨q, hqE⟩ := E'.states_nonempty
      obtain ⟨s, hs⟩ := M.mecQuot_surjective G q
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs ▸ hqE⟩⟩
    have hlift_edge : ∀ q ∈ E'.states, ∀ ν ∈ E'.trans q,
        ∃ u ∈ M.mecClass G q, ∃ μ ∈ T' u, (μ.map (M.mecQuot G)) = ν := by
      intro q hqE ν hνE
      have hνL := hq_leave q hqE hνE
      rw [M.mem_mecLeavingTrans_iff] at hνL
      obtain ⟨u, huC, μ, hμ, _, hmap⟩ := hνL
      have huS' : u ∈ S' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, ((M.mem_mecClass_iff G q u).mp huC) ▸ hqE⟩
      have hμ_supp : μ.support ⊆ S' := by
        intro v hv
        have hv_map : M.mecQuot G v ∈ ν.support := by
          rw [← hmap]
          exact (RatDist.mem_support_map_iff (M.mecQuot G) μ _).mpr ⟨v, hv, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, E'.closed q hqE ν hνE hv_map⟩
      exact ⟨u, huC, μ, by simp [T', huS', hμ, hμ_supp], hmap⟩
    have hclass_sc : ∀ q ∈ E'.states, ∀ a b : S,
        ∀ (ha : a ∈ M.mecClass G q) (hb : b ∈ M.mecClass G q),
        ∀ (haS : a ∈ S') (hbS : b ∈ S'),
          Relation.ReflTransGen (subMDPDigraph S' T').Adj ⟨a, haS⟩ ⟨b, hbS⟩ := by
      intro q hqE a b ha hb haS hbS
      by_cases hab : a = b
      · subst hab
        exact Relation.ReflTransGen.refl
      · have hcard2 : 2 ≤ (M.mecClass G q).card := by
          have hsub : ({a, b} : Finset S) ⊆ M.mecClass G q := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact ha
            · exact (Finset.mem_singleton.mp hxb) ▸ hb
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hab] at hc
          exact hc
        obtain ⟨Eq, hEq_states, _⟩ := M.exists_endComponent_of_mecClass_nontrivial G q hcard2
        have hEq_sub : Eq.states ⊆ S' := by
          intro x hx
          rw [hEq_states, M.mem_mecClass_iff] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx ▸ hqE⟩
        have hEq_Tsub : ∀ x, Eq.trans x ⊆ T' x := by
          intro x μ hμ
          have hxEq : x ∈ Eq.states := by
            apply Classical.byContradiction
            intro hnx
            rw [Eq.trans_empty_of_notMem x hnx] at hμ
            exact Finset.notMem_empty μ hμ
          have hxS' : x ∈ S' := hEq_sub hxEq
          simp only [T', hxS', ↓reduceIte, Finset.mem_filter]
          exact ⟨Eq.trans_subset x hμ, Finset.Subset.trans (Eq.closed x hxEq μ hμ) hEq_sub⟩
        have haEq : a ∈ Eq.states := hEq_states ▸ ha
        have hbEq : b ∈ Eq.states := hEq_states ▸ hb
        exact rtg_subMDP_mono hEq_sub hEq_Tsub
          ((isStronglyConnected_iff _).mp Eq.stronglyConnected ⟨a, haEq⟩ ⟨b, hbEq⟩)
    have hT'_ne : ∀ s ∈ S', (T' s).Nonempty := by
      intro s hsS'
      have hqE : M.mecQuot G s ∈ E'.states := (Finset.mem_filter.mp hsS').2
      by_cases hcard2 : 2 ≤ (M.mecClass G (M.mecQuot G s)).card
      · obtain ⟨Eq, hEq_states, _⟩ :=
          M.exists_endComponent_of_mecClass_nontrivial G (M.mecQuot G s) hcard2
        have hsEq : s ∈ Eq.states := hEq_states ▸ (M.mem_mecClass_iff G _ s).mpr rfl
        obtain ⟨μ, hμ⟩ := Eq.trans_nonempty s hsEq
        have hμ_supp : μ.support ⊆ S' := fun x hx => by
          have hxC : x ∈ M.mecClass G (M.mecQuot G s) := hEq_states ▸ Eq.closed s hsEq μ hμ hx
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, ((M.mem_mecClass_iff G _ x).mp hxC) ▸ hqE⟩
        exact ⟨μ, by simp [T', hsS', Eq.trans_subset s hμ, hμ_supp]⟩
      · obtain ⟨ν, hνE⟩ := E'.trans_nonempty (M.mecQuot G s) hqE
        obtain ⟨u, huC, μ, hμT', _⟩ := hlift_edge (M.mecQuot G s) hqE ν hνE
        have hus : u = s := by
          apply Classical.byContradiction
          intro hne
          have hsub : ({u, s} : Finset S) ⊆ M.mecClass G (M.mecQuot G s) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact huC
            · exact (Finset.mem_singleton.mp hxs) ▸ (M.mem_mecClass_iff G _ s).mpr rfl
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at hc
          omega
        exact ⟨μ, hus ▸ hμT'⟩
    have hS'_sc : IsStronglyConnected (subMDPDigraph S' T') := by
      rw [isStronglyConnected_iff]
      intro ⟨a, haS'⟩ ⟨b, hbS'⟩
      have haE : M.mecQuot G a ∈ E'.states := (Finset.mem_filter.mp haS').2
      have hbE : M.mecQuot G b ∈ E'.states := (Finset.mem_filter.mp hbS').2
      have hqpath := (isStronglyConnected_iff _).mp E'.stronglyConnected
        ⟨M.mecQuot G a, haE⟩ ⟨M.mecQuot G b, hbE⟩
      have hlift_path : ∀ q₁ q₂ : E'.states,
          Relation.ReflTransGen (subMDPDigraph E'.states E'.trans).Adj q₁ q₂ →
          ∀ x y : S, (hxC : x ∈ M.mecClass G q₁.1) → (hyC : y ∈ M.mecClass G q₂.1) →
          (hxS : x ∈ S') → (hyS : y ∈ S') →
            Relation.ReflTransGen (subMDPDigraph S' T').Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := by
        intro q₁ q₂ hpath
        induction hpath with
        | refl =>
          intro x y hxC hyC hxS hyS
          exact hclass_sc q₁.1 q₁.2 x y hxC hyC hxS hyS
        | @tail r₁ r₂ _ hr₁₂ ih =>
          intro x y hxC hyC hxS hyS
          rw [subMDPDigraph_adj_iff] at hr₁₂
          obtain ⟨ν, hνE, hpos⟩ := hr₁₂
          obtain ⟨u, huC, μ, hμT', hmap⟩ := hlift_edge r₁.1 r₁.2 ν hνE
          have hr₂_supp : r₂.1 ∈ (μ.map (M.mecQuot G)).support :=
            hmap ▸ (RatDist.mem_support_iff ν r₂.1).mpr hpos
          obtain ⟨v, hv_supp, hv_quot⟩ :=
            (RatDist.mem_support_map_iff (M.mecQuot G) μ r₂.1).mp hr₂_supp
          have huS : u ∈ S' :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, ((M.mem_mecClass_iff G _ u).mp huC) ▸ r₁.2⟩
          have hvC : v ∈ M.mecClass G r₂.1 := (M.mem_mecClass_iff G r₂.1 v).mpr hv_quot
          have hvS : v ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_quot ▸ r₂.2⟩
          have hx_u := ih x u hxC huC hxS huS
          have hu_v : (subMDPDigraph S' T').Adj ⟨u, huS⟩ ⟨v, hvS⟩ := by
            rw [subMDPDigraph_adj_iff]
            exact ⟨μ, hμT', (RatDist.mem_support_iff μ v).mp hv_supp⟩
          have hv_y := hclass_sc r₂.1 r₂.2 v y hvC hyC hvS hyS
          exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail hx_u hu_v) hv_y
      exact hlift_path ⟨M.mecQuot G a, haE⟩ ⟨M.mecQuot G b, hbE⟩ hqpath a b
        ((M.mem_mecClass_iff G _ a).mpr rfl) ((M.mem_mecClass_iff G _ b).mpr rfl) haS' hbS'
    let Ebig : M.EndComponent :=
      { states := S'
        trans := T'
        states_nonempty := hS'_ne
        trans_subset := hT'_sub
        trans_nonempty := hT'_ne
        trans_empty_of_notMem := fun s hs => by simp [T', hs]
        closed := fun s hs μ hμ => by
          simp only [T', hs, ↓reduceIte, Finset.mem_filter] at hμ
          exact hμ.2
        stronglyConnected := hS'_sc }
    -- Every two states in `E'.states` lift into `Ebig`, so they must be equal in `MECQuotient`!
    obtain ⟨q₁, hq₁E⟩ := E'.states_nonempty
    have hother : ∃ q₂ ∈ E'.states, q₂ ≠ q₁ := by
      apply Classical.byContradiction
      intro hall
      push Not at hall
      have hsub : E'.states ⊆ {q₁} := fun r hr => Finset.mem_singleton.mpr (hall r hr)
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    obtain ⟨q₂, hq₂E, hq₂₁⟩ := hother
    obtain ⟨s₁, hs₁⟩ := M.mecQuot_surjective G q₁
    obtain ⟨s₂, hs₂⟩ := M.mecQuot_surjective G q₂
    have hs₁S' : s₁ ∈ Ebig.states := Finset.mem_filter.mpr ⟨Finset.mem_univ s₁, hs₁ ▸ hq₁E⟩
    have hs₂S' : s₂ ∈ Ebig.states := Finset.mem_filter.mpr ⟨Finset.mem_univ s₂, hs₂ ▸ hq₂E⟩
    have hrel : M.mecRel G s₂ s₁ := Or.inr ⟨Ebig, hS'_disj, hs₂S', hs₁S'⟩
    have hqeq : q₂ = q₁ := hs₂ ▸ hs₁ ▸ (M.mecQuot_eq_iff G s₂ s₁).mpr hrel
    exact hq₂₁ hqeq

end MDP

end Papers.arxiv_2110_08785
