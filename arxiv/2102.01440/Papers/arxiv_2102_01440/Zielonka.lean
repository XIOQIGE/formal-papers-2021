module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Lapauw, Maurice Bruynooghe, Marc
   Denecker, "Justifications and a Reconstruction of Parity Game Solving Algorithms",
   arXiv:2102.01440v1, https://arxiv.org/abs/2102.01440v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01440.JustifyOp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Nested Fixpoint Iteration and Zielonka's Algorithm via `Justify`

This module formalizes the first two algorithm reconstructions in Section 5 (`sec:recursive`,
lines 656–762) of Ruben Lapauw, Maurice Bruynooghe, and Marc Denecker, *Justifications and a
Reconstruction of Parity Game Solving Algorithms* (`arXiv:2102.01440v1`).

## Main definitions

- `Papers.arxiv_2102_01440.AgreesOutside`: locality predicate stating that two justifications
  have identical outgoing edges and hypotheses on all nodes outside a subgame `S`.
- `Papers.arxiv_2102_01440.fixpointPolicy` and `fixpointSolve` (Algorithm 1, `alg:fpi`):
  nested fixpoint iteration selecting an unjustified node of minimal priority at each step.
- `Papers.arxiv_2102_01440.ZielonkaInv`, `zielonka`, and `zielonkaSolve` (Algorithm 2,
  `alg:ZielJust`): recursive Zielonka solver reconstructed via `Justify` steps.

## Main results

- `Papers.arxiv_2102_01440.fixpointSolve_solves`: Algorithm 1 terminates and solves `PG`.
- `Papers.arxiv_2102_01440.zielonka_subgame_hasMove`: every subgame `V_SSG` entered by
  Zielonka's algorithm has no dead ends (lines 735–739).
- `Papers.arxiv_2102_01440.zielonkaSolve_solves`: Algorithm 2 preserves invariants (1)–(3),
  terminates, and solves `PG`.
-/

public section

namespace Papers.arxiv_2102_01440

universe u

variable {V : Type u}

/-! ### Shared Locality and Subgame Helpers -/

/-- Two justifications agree on all nodes outside `S` (both outgoing edges and hypothesis). -/
def AgreesOutside {PG : ParityGame V} (S : Set V) (J J' : Justification PG) : Prop :=
  ∀ u : V, u ∉ S → (∀ w : V, J'.graph.Adj u w ↔ J.graph.Adj u w) ∧ J'.hyp u = J.hyp u

theorem agreesOutside_refl {PG : ParityGame V} (S : Set V) (J : Justification PG) :
    AgreesOutside S J J :=
  fun _ _ ↦ ⟨fun _ ↦ Iff.rfl, rfl⟩

theorem agreesOutside_trans {PG : ParityGame V} {S : Set V} {J₁ J₂ J₃ : Justification PG}
    (h12 : AgreesOutside S J₁ J₂) (h23 : AgreesOutside S J₂ J₃) :
    AgreesOutside S J₁ J₃ :=
  fun u hu ↦ ⟨fun w ↦ (h23 u hu).1 w |>.trans ((h12 u hu).1 w),
    (h23 u hu).2.trans (h12 u hu).2⟩

theorem agreesOutside_mono {PG : ParityGame V} {S₁ S₂ : Set V} {J J' : Justification PG}
    (hsub : S₁ ⊆ S₂) (h : AgreesOutside S₁ J J') : AgreesOutside S₂ J J' :=
  fun u hu ↦ h u fun h1 ↦ hu (hsub h1)

theorem agreesOutside_isJustified_iff {PG : ParityGame V} {S : Set V} {J J' : Justification PG}
    (h : AgreesOutside S J J') {u : V} (hu : u ∉ S) :
    J'.IsJustified u ↔ J.IsJustified u := by
  rw [Justification.isJustified_iff, Justification.isJustified_iff]
  exact exists_congr fun w ↦ (h u hu).1 w

/-- If `J` and `J'` agree outside `S` and `u` cannot reach `S` in `J`, then
`J'.level u = J.level u`. -/
theorem agreesOutside_level_eq {PG : ParityGame V} {S : Set V} {J J' : Justification PG}
    (h : AgreesOutside S J J') {u : V}
    (hno_reach : ∀ x : V, J.Reaches u x → x ∉ S) :
    J'.level u = J.level u := by
  have hreach_iff : ∀ x : V, J'.Reaches u x ↔ J.Reaches u x := by
    intro x
    rw [Justification.reaches_iff, Justification.reaches_iff]
    constructor
    · intro hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hadj ih =>
        have hb : b ∉ S := hno_reach b ((Justification.reaches_iff J u b).mpr ih)
        exact ih.tail (((h b hb).1 c).mp hadj)
    · intro hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c hrb hadj ih =>
        have hb : b ∉ S := hno_reach b ((Justification.reaches_iff J u b).mpr hrb)
        exact ih.tail (((h b hb).1 c).mpr hadj)
  have hparams : J'.reachableParams u = J.reachableParams u := by
    ext x
    simp only [Justification.mem_reachableParams_iff, hreach_iff]
    constructor
    · rintro ⟨hr, hunj⟩
      have hx : x ∉ S := hno_reach x hr
      refine ⟨hr, (Justification.isUnjustified_iff J x).mpr fun hj ↦ ?_⟩
      exact (Justification.isUnjustified_iff J' x).mp hunj
        ((agreesOutside_isJustified_iff h hx).mpr hj)
    · rintro ⟨hr, hunj⟩
      have hx : x ∉ S := hno_reach x hr
      refine ⟨hr, (Justification.isUnjustified_iff J' x).mpr fun hj ↦ ?_⟩
      exact (Justification.isUnjustified_iff J x).mp hunj
        ((agreesOutside_isJustified_iff h hx).mp hj)
  exact Justification.level_eq_of_reachableParams_eq hparams

/-- Maximum priority of a nonempty subset `S ⊆ V` in a finite parity game. -/
noncomputable def maxPrioOn [Fintype V] (PG : ParityGame V) (S : Set V)
    (hS : S.Nonempty) :
    { p : ℕ // (∃ v ∈ S, PG.priority v = p) ∧ ∀ v ∈ S, PG.priority v ≤ p } := by
  classical
  let fs : Finset V := Finset.univ.filter fun v ↦ v ∈ S
  have hfs : fs.Nonempty := by
    obtain ⟨v, hv⟩ := hS
    exact ⟨v, by simp [fs, hv]⟩
  let imgs : Finset ℕ := fs.image PG.priority
  have himgs : imgs.Nonempty := hfs.image PG.priority
  let p := imgs.max' himgs
  refine ⟨p, ?_, ?_⟩
  · have hp_mem : p ∈ imgs := Finset.max'_mem imgs himgs
    obtain ⟨v, hv_fs, hpv⟩ := Finset.mem_image.mp hp_mem
    exact ⟨v, (Finset.mem_filter.mp hv_fs).2, hpv⟩
  · intro v hv
    exact Finset.le_max' imgs (PG.priority v)
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)

/-- When `J.Executable v dj` and `v ∈ S`, if no node outside `S` reaches `v` in `J` (when
`H(v) ≠ α`), then `justify h` agrees with `J` outside `S`. -/
theorem justify_agreesOutside {PG : ParityGame V} {J : Justification PG}
    {v : V} {dj : Set V} (h : J.Executable v dj) {S : Set V} (hvS : v ∈ S)
    (hreach_in : J.hyp v ≠ h.winner → ∀ w : V, J.Reaches w v → w ∈ S) :
    AgreesOutside S J (Justification.justify h) := by
  by_cases hHv : J.hyp v = h.winner
  · rw [Justification.justify_eq_update_of_hyp_eq h hHv]
    intro u hu
    have huv : u ≠ v := fun heq ↦ hu (heq ▸ hvS)
    exact ⟨fun w ↦ Justification.update_adj_ne_iff J v dj _ (J.hyp v) huv w,
      Justification.update_hyp_ne J v dj _ (J.hyp v) huv⟩
  · rw [Justification.justify_eq_reset_update_of_hyp_ne h hHv]
    intro u hu
    have huv : u ≠ v := fun heq ↦ hu (heq ▸ hvS)
    have hu_not_reach : u ∉ J.reaching v := fun hr ↦
      hu (hreach_in hHv u ((J.mem_reaching_iff v u).mp hr))
    constructor
    · intro w
      rw [Justification.update_adj_ne_iff _ v dj _ h.winner huv w,
        Justification.resetSet_adj_iff]
      simp [hu_not_reach]
    · rw [Justification.update_hyp_ne _ v dj _ h.winner huv,
        Justification.resetSet_hyp_not_mem _ _ _ hu_not_reach]

/-- After `justify h` on `v`: `v` is justified with hypothesis `h.winner`. -/
theorem justify_isJustified_and_hyp {PG : ParityGame V} {J : Justification PG}
    {v : V} {dj : Set V} (h : J.Executable v dj) :
    (Justification.justify h).IsJustified v ∧ (Justification.justify h).hyp v = h.winner := by
  obtain ⟨w, hw⟩ := h.winsBy.isDJ.nonempty
  by_cases hHv : J.hyp v = h.winner
  · rw [Justification.justify_eq_update_of_hyp_eq h hHv]
    refine ⟨(Justification.isJustified_iff _ v).mpr
      ⟨w, (Justification.update_adj_eq_iff _ v dj _ _ w).mpr hw⟩, ?_⟩
    rw [Justification.update_hyp_eq, hHv]
  · rw [Justification.justify_eq_reset_update_of_hyp_ne h hHv]
    exact ⟨(Justification.isJustified_iff _ v).mpr
      ⟨w, (Justification.update_adj_eq_iff _ v dj _ _ w).mpr hw⟩,
      Justification.update_hyp_eq _ _ _ _ _⟩

/-- Level monotonicity and exact-level laws for `Justification.justify`. -/
theorem justify_level_ge {PG : ParityGame V} {J : Justification PG}
    {v : V} {dj : Set V} (h : J.Executable v dj) :
    (J.hyp v = h.winner →
      (∀ u : V, J.level u ≤ (Justification.justify h).level u) ∧
      J.djLevel dj ≤ (Justification.justify h).level v) ∧
    (J.hyp v ≠ h.winner →
      (∀ u : V, ¬ J.Reaches u v → (Justification.justify h).level u = J.level u) ∧
      (∀ u : V, J.Reaches u v → u ≠ v → (Justification.justify h).IsUnjustified u) ∧
      (Justification.justify h).level v = J.djLevel dj) := by
  set α := h.winner
  have hwins : PG.WinsBy J.hyp α v dj := h.winsBy
  have hdj_adj : ∀ w ∈ dj, PG.graph.Adj v w := fun _ hw ↦ hwins.isDJ.adj hw
  have hdj_ne : dj.Nonempty := hwins.isDJ.nonempty
  constructor
  · intro hHv
    rw [Justification.justify_eq_update_of_hyp_eq h hHv]
    set J' := J.update v dj hdj_adj (J.hyp v)
    have hv_just' : J'.IsJustified v := by
      rw [Justification.isJustified_iff]
      obtain ⟨w, hw⟩ := hdj_ne
      exact ⟨w, (Justification.update_adj_eq_iff J v dj hdj_adj (J.hyp v) w).mpr hw⟩
    have hstep_from_v : ∀ ⦃y : V⦄, J'.Reaches v y → y ≠ v → ∃ u ∈ dj, J.Reaches u y := by
      intro y hy hne
      rw [Justification.reaches_iff] at hy
      induction hy with
      | refl => exact absurd rfl hne
      | @tail b c _ hadj ih =>
        rcases (Justification.update_adj_iff J v dj hdj_adj (J.hyp v) b c).mp hadj with
          ⟨rfl, hc⟩ | ⟨hb_ne, hadj_old⟩
        · exact ⟨c, hc, J.reaches_refl c⟩
        · obtain ⟨u, hu_dj, hub⟩ := ih hb_ne
          exact ⟨u, hu_dj, Justification.reaches_trans hub (J.reaches_single hadj_old)⟩
    have hstep_any : ∀ ⦃w y : V⦄, J'.Reaches w y →
        J.Reaches w y ∨ (J.Reaches w v ∧ ∃ u ∈ dj, J.Reaches u y) := by
      intro w y hy
      rw [Justification.reaches_iff] at hy
      induction hy with
      | refl => exact Or.inl (J.reaches_refl w)
      | @tail b c _ hadj ih =>
        rcases (Justification.update_adj_iff J v dj hdj_adj (J.hyp v) b c).mp hadj with
          ⟨rfl, hc⟩ | ⟨_, hadj_old⟩
        · rcases ih with h1 | ⟨h1, _⟩
          · exact Or.inr ⟨h1, c, hc, J.reaches_refl c⟩
          · exact Or.inr ⟨h1, c, hc, J.reaches_refl c⟩
        · rcases ih with h1 | ⟨h1, u, hu, huy⟩
          · exact Or.inl (Justification.reaches_trans h1 (J.reaches_single hadj_old))
          · exact Or.inr ⟨h1, u, hu, Justification.reaches_trans huy (J.reaches_single hadj_old)⟩
    constructor
    · intro w
      rw [Justification.le_level_iff]
      intro x hx
      obtain ⟨hx_reach, hx_unj'⟩ := (J'.mem_reachableParams_iff w x).mp hx
      have hx_ne : x ≠ v := by
        rintro rfl
        exact (Justification.isUnjustified_iff _ _).mp hx_unj' hv_just'
      have hx_unj : J.IsUnjustified x := by
        rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
        rintro ⟨u, hu⟩
        exact (Justification.isUnjustified_iff _ _).mp hx_unj'
          ((Justification.isJustified_iff _ _).mpr
            ⟨u, (Justification.update_adj_ne_iff J v dj hdj_adj (J.hyp v) hx_ne u).mpr hu⟩)
      rcases hstep_any hx_reach with h1 | ⟨h1, u, hu_dj, hux⟩
      · exact Justification.level_le_of_mem_reachableParams
          ((J.mem_reachableParams_iff w x).mpr ⟨h1, hx_unj⟩)
      · exact le_trans (Justification.level_le_of_reaches h1)
          (le_trans h.level_le_djLevel
            (le_trans (Justification.djLevel_le_of_mem hu_dj)
              (Justification.level_le_of_mem_reachableParams
                ((J.mem_reachableParams_iff u x).mpr ⟨hux, hx_unj⟩))))
    · rw [Justification.le_level_iff]
      intro x hx
      obtain ⟨hx_reach, hx_unj'⟩ := (J'.mem_reachableParams_iff v x).mp hx
      have hx_ne : x ≠ v := by
        rintro rfl
        exact (Justification.isUnjustified_iff _ _).mp hx_unj' hv_just'
      have hx_unj : J.IsUnjustified x := by
        rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
        rintro ⟨u, hu⟩
        exact (Justification.isUnjustified_iff _ _).mp hx_unj'
          ((Justification.isJustified_iff _ _).mpr
            ⟨u, (Justification.update_adj_ne_iff J v dj hdj_adj (J.hyp v) hx_ne u).mpr hu⟩)
      obtain ⟨u, hu_dj, hux⟩ := hstep_from_v hx_reach hx_ne
      exact le_trans (Justification.djLevel_le_of_mem hu_dj)
        (Justification.level_le_of_mem_reachableParams
          ((J.mem_reachableParams_iff u x).mpr ⟨hux, hx_unj⟩))
  · intro hHv
    rw [Justification.justify_eq_reset_update_of_hyp_ne h hHv]
    set R := J.reaching v
    set J₁ := J.resetSet R PG.defaultHyp
    set J' := J₁.update v dj hdj_adj α
    have hv_mem_R : v ∈ R := J.self_mem_reaching v
    have hdj_disj : ∀ w ∈ dj, ¬ J.Reaches w v := by
      intro w hw_dj hw_R
      have h1 : J.level w ≤ (PG.priority v : ENat) := by
        rw [← Justification.level_of_isUnjustified (h.isUnjustified_of_hyp_ne hHv)]
        exact Justification.level_le_of_reaches hw_R
      exact not_lt_of_ge (le_trans (Justification.djLevel_le_of_mem hw_dj) h1)
        (h.priority_lt_djLevel_of_hyp_ne hHv)
    have hagree : AgreesOutside R J J' := by
      intro u hu
      have huv : u ≠ v := fun heq' ↦ hu (heq' ▸ hv_mem_R)
      constructor
      · intro w
        rw [Justification.update_adj_ne_iff J₁ v dj hdj_adj α huv w,
          Justification.resetSet_adj_iff]
        simp [hu]
      · rw [Justification.update_hyp_ne J₁ v dj hdj_adj α huv,
          Justification.resetSet_hyp_not_mem J R PG.defaultHyp hu]
    have hlev_out : ∀ u : V, ¬ J.Reaches u v → J'.level u = J.level u := by
      intro u hu
      apply agreesOutside_level_eq hagree
      intro x hux hxv
      exact hu (Justification.reaches_trans hux ((J.mem_reaching_iff v x).mp hxv))
    refine ⟨hlev_out, ?_, ?_⟩
    · intro u huv hne
      rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
      rintro ⟨w, hw⟩
      have hw₁ := (Justification.update_adj_ne_iff J₁ v dj hdj_adj α hne w).mp hw
      exact ((Justification.resetSet_adj_iff J R PG.defaultHyp u w).mp hw₁).1
        ((J.mem_reaching_iff v u).mpr huv)
    · apply le_antisymm
      · rw [Justification.le_djLevel_iff]
        intro u hu_dj
        rw [← hlev_out u (hdj_disj u hu_dj)]
        exact Justification.level_le_of_adj
          ((Justification.update_adj_eq_iff J₁ v dj hdj_adj α u).mpr hu_dj)
      · rw [Justification.le_level_iff]
        intro x hx
        obtain ⟨hx_reach, hx_unj'⟩ := (J'.mem_reachableParams_iff v x).mp hx
        have hv_just' : J'.IsJustified v := by
          rw [Justification.isJustified_iff]
          obtain ⟨w, hw⟩ := hdj_ne
          exact ⟨w, (Justification.update_adj_eq_iff J₁ v dj hdj_adj α w).mpr hw⟩
        have hx_ne : x ≠ v := by
          rintro rfl
          exact (Justification.isUnjustified_iff _ _).mp hx_unj' hv_just'
        have hstep_v : ∃ u ∈ dj, J'.Reaches u x := by
          have hwalk := (Justification.reaches_iff J' v x).mp hx_reach
          cases hwalk using Relation.ReflTransGen.head_induction_on with
          | refl => exact absurd rfl hx_ne
          | @head a b hab hbx _ =>
            have ha_dj : b ∈ dj :=
              (Justification.update_adj_eq_iff J₁ v dj hdj_adj α b).mp hab
            exact ⟨b, ha_dj, (Justification.reaches_iff J' b x).mpr hbx⟩
        obtain ⟨u, hu_dj, hux⟩ := hstep_v
        exact le_trans (Justification.djLevel_le_of_mem hu_dj)
          (by
            rw [← hlev_out u (hdj_disj u hu_dj)]
            exact Justification.level_le_of_mem_reachableParams
              ((J'.mem_reachableParams_iff u x).mpr ⟨hux, hx_unj'⟩))

/-! ### Algorithm 1 (`alg:fpi`, lines 668–701): Nested Fixpoint Iteration -/

/-- Step-selection policy of Algorithm 1 (`alg:fpi`): selects an unjustified node `v` of minimal
priority `p = min { Pr(u) | u is unjustified }` and a winning direct justification for `v`. -/
noncomputable def fixpointPolicy (PG : ParityGame V) :
    Justification.StepPolicy PG := by
  classical
  intro J hs hun
  have hne : (PG.priority '' { u : V | J.IsUnjustified u }).Nonempty := by
    obtain ⟨u, hu⟩ := hun
    exact ⟨PG.priority u, u, hu, rfl⟩
  let p := WellFounded.min Nat.lt_wfRel.wf (PG.priority '' { u : V | J.IsUnjustified u }) hne
  have hp_mem : p ∈ PG.priority '' { u : V | J.IsUnjustified u } :=
    WellFounded.min_mem Nat.lt_wfRel.wf _ hne
  let v : V := hp_mem.choose
  have hv_unj : J.IsUnjustified v := hp_mem.choose_spec.1
  have hpv : PG.priority v = p := hp_mem.choose_spec.2
  have hmin : ∀ u : V, J.IsUnjustified u → PG.priority v ≤ PG.priority u := by
    intro u hu
    rw [hpv]
    by_contra hlt
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf (PG.priority '' { u : V | J.IsUnjustified u })
      ⟨u, hu, rfl⟩ (Nat.lt_of_not_ge hlt)
  have hex := hs.exists_executable_of_min_priority hv_unj hmin
  exact ⟨(v, hex.choose), hex.choose_spec⟩

/-- Algorithm 1 (`alg:fpi`, lines 688–700): `Fixpoint(G)` starts from `(V, ∅, H_d)` and
repeatedly justifies an unjustified node of minimal priority until all nodes are justified. -/
noncomputable def fixpointSolve [Fintype V] (PG : ParityGame V) : Justification PG :=
  (Justification.iterateJustify (fixpointPolicy PG)
    (Justification.emptySafe PG) (Justification.emptySafe_safe PG)).1

/-- Correctness and termination of Algorithm 1 (`alg:fpi`, lines 671–676): `Fixpoint(G)`
returns a safe justification with no unjustified nodes, hence solves `G`. -/
theorem fixpointSolve_solves [Fintype V] (PG : ParityGame V) :
    let J := fixpointSolve PG
    ∃ (hs : J.Safe), (∀ v : V, J.IsJustified v) ∧
      PG.IsSolution J.hyp
        (J.inducedStrategy hs.winning.weaklyWinning .even)
        (J.inducedStrategy hs.winning.weaklyWinning .odd) := by
  have h := Justification.iterate_justify_from_empty_solves (fixpointPolicy PG)
  exact ⟨h.1, h.2.1, h.2.2⟩

/-! ### Algorithm 2 (`alg:ZielJust`, lines 704–762): Zielonka's Algorithm -/

/-- Main loop invariants of Algorithm 2 (`alg:ZielJust`, lines 734–740) on subgame `V_SG`
with maximal priority `p` and `α = p mod 2`. -/
structure ZielonkaInv (PG : ParityGame V) (V_SG : Set V) (p : ℕ)
    (J : Justification PG) : Prop where
  /-- Invariant (1): `J` is safe. -/
  safe : J.Safe
  /-- Every node of `V_SG` has priority `≤ p`. -/
  max_prio : ∀ v ∈ V_SG, PG.priority v ≤ p
  /-- Invariant (2): every justified node has justification level `≥ p`. -/
  justified_level_ge : ∀ w : V, J.IsJustified w → (p : ENat) ≤ J.level w
  /-- Every node outside `V_SG` has justification level `≥ p + 1` (so no node outside `V_SG`
  can reach an unjustified node in `V_SG`, and all external parameters have priority `> p`). -/
  outside_level_gt : ∀ u : V, u ∉ V_SG → ((p + 1 : ℕ) : ENat) ≤ J.level u
  /-- Invariant (3): `ᾱ` has no winning direct justification of level `≥ p + 1` for any
  unjustified node in `V_SG`. -/
  no_oppon_gt : ∀ v ∈ V_SG, J.IsUnjustified v → ∀ dj : Set V,
    PG.WinsBy J.hyp (Player.ofPriority p).opponent v dj →
    ¬ ((p + 1 : ℕ) : ENat) ≤ J.djLevel dj

/-- First inner loop of Algorithm 2 (lines 712–714): greedily justify unjustified nodes in
`V_SG` for `α = p mod 2` with `jl(dj) ≥ p`. -/
private noncomputable def zielonkaAttractAlpha [Fintype V] (PG : ParityGame V)
    (V_SG : Set V) (p : ℕ) (J : Justification PG) (hinv : ZielonkaInv PG V_SG p J) :
    { J' : Justification PG //
      ZielonkaInv PG V_SG p J' ∧
      AgreesOutside V_SG J J' ∧
      (J' = J ∨ J.sizeLt J') ∧
      (∀ v ∈ V_SG, J'.IsUnjustified v → ∀ dj : Set V,
        PG.WinsBy J'.hyp (Player.ofPriority p) v dj → ¬ (p : ENat) ≤ J'.djLevel dj) } := by
  classical
  set α := Player.ofPriority p
  let C : Justification PG → Type u := fun J ↦
    ZielonkaInv PG V_SG p J →
    { J' : Justification PG //
      ZielonkaInv PG V_SG p J' ∧
      AgreesOutside V_SG J J' ∧
      (J' = J ∨ J.sizeLt J') ∧
      (∀ v ∈ V_SG, J'.IsUnjustified v → ∀ dj : Set V,
        PG.WinsBy J'.hyp α v dj → ¬ (p : ENat) ≤ J'.djLevel dj) }
  exact WellFounded.fix (C := C) (Justification.wf_sizeGt PG)
    (fun J ih hinv ↦
      if hex : ∃ v ∈ V_SG, ∃ dj : Set V,
          J.IsUnjustified v ∧ PG.WinsBy J.hyp α v dj ∧ (p : ENat) ≤ J.djLevel dj then
        let v := hex.choose
        have hvS : v ∈ V_SG := hex.choose_spec.1
        let dj := hex.choose_spec.2.choose
        have hv_unj : J.IsUnjustified v := hex.choose_spec.2.choose_spec.1
        have hwins : PG.WinsBy J.hyp α v dj := hex.choose_spec.2.choose_spec.2.1
        have hlev : (p : ENat) ≤ J.djLevel dj := hex.choose_spec.2.choose_spec.2.2
        have hEx : J.Executable v dj :=
          ⟨hinv.safe, ⟨α, hwins⟩, fun _ ↦ by
            rw [Justification.level_of_isUnjustified hv_unj]
            exact le_trans (Nat.cast_le.mpr (hinv.max_prio v hvS)) hlev,
           fun hj ↦ absurd hj ((Justification.isUnjustified_iff J v).mp hv_unj)⟩
        let J₁ := Justification.justify hEx
        have hwin_eq : hEx.winner = α := hEx.winner_eq_of_winsBy hwins
        have hv_spec₁ := justify_isJustified_and_hyp hEx
        -- Crucial observation: if `H(v) ≠ α`, then `Pr(v) < p`, so `J↓_v = {v}`!
        have hreach_singleton : J.hyp v ≠ hEx.winner → ∀ w : V, J.Reaches w v → w = v := by
          intro hne w hw
          by_contra hwv
          have hw_just : J.IsJustified w := by
            rw [Justification.reaches_iff] at hw
            cases hw using Relation.ReflTransGen.head_induction_on with
            | refl => exact absurd rfl hwv
            | head hadj _ _ => exact (Justification.isJustified_iff J w).mpr ⟨_, hadj⟩
          have h1 : (p : ENat) ≤ J.level w := hinv.justified_level_ge w hw_just
          have h2 : J.level w ≤ (PG.priority v : ENat) := by
            rw [← Justification.level_of_isUnjustified hv_unj]
            exact Justification.level_le_of_reaches hw
          have hp_lt : PG.priority v < p := by
            refine lt_of_le_of_ne (hinv.max_prio v hvS) ?_
            intro heq
            apply hne
            rw [hinv.safe.unjustified_hyp v hv_unj, PG.defaultHyp_eq, heq, hwin_eq]
          exact not_lt_of_ge (le_trans h1 h2) (Nat.cast_lt.mpr hp_lt)
        have hagree₁ : AgreesOutside V_SG J J₁ :=
          justify_agreesOutside hEx hvS fun hne w hw ↦ (hreach_singleton hne w hw) ▸ hvS
        have hagree_v : AgreesOutside {v} J J₁ :=
          justify_agreesOutside hEx (Set.mem_singleton v)
            fun hne w hw ↦ Set.mem_singleton_iff.mpr (hreach_singleton hne w hw)
        have hinv₁ : ZielonkaInv PG V_SG p J₁ := by
          refine ⟨Justification.justify_safe hEx, hinv.max_prio, ?_, ?_, ?_⟩
          · intro w hwj
            have hjl := justify_level_ge hEx
            by_cases hHv : J.hyp v = hEx.winner
            · by_cases hwv : w = v
              · subst hwv
                exact le_trans hlev (hjl.1 hHv).2
              · have hw_old : J.IsJustified w :=
                  (agreesOutside_isJustified_iff hagree_v hwv).mp hwj
                exact le_trans (hinv.justified_level_ge w hw_old) ((hjl.1 hHv).1 w)
            · by_cases hwv : w = v
              · subst hwv
                rw [(hjl.2 hHv).2.2]
                exact hlev
              · have hnot_r : ¬ J.Reaches w v := fun hr ↦ hwv (hreach_singleton hHv w hr)
                have hw_old : J.IsJustified w :=
                  (agreesOutside_isJustified_iff hagree_v hwv).mp hwj
                rw [(hjl.2 hHv).1 w hnot_r]
                exact hinv.justified_level_ge w hw_old
          · intro u hu
            have hjl := justify_level_ge hEx
            by_cases hHv : J.hyp v = hEx.winner
            · exact le_trans (hinv.outside_level_gt u hu) ((hjl.1 hHv).1 u)
            · have hnot_r : ¬ J.Reaches u v := fun hr ↦ hu ((hreach_singleton hHv u hr) ▸ hvS)
              rw [(hjl.2 hHv).1 u hnot_r]
              exact hinv.outside_level_gt u hu
          · intro u huS hu_unj dj' hwins' hlev'
            have huv : u ≠ v := fun heq ↦
              (Justification.isUnjustified_iff J₁ u).mp hu_unj (heq ▸ hv_spec₁.1)
            have hu_unj_old : J.IsUnjustified u := by
              rw [Justification.isUnjustified_iff]
              intro hj
              exact (Justification.isUnjustified_iff J₁ u).mp hu_unj
                ((agreesOutside_isJustified_iff hagree_v huv).mpr hj)
            have hwins_old : PG.WinsBy J.hyp α.opponent u dj' := by
              refine ⟨hwins'.isDJ, fun w hw ↦ ?_⟩
              have hw_ne_v : w ≠ v := fun heq ↦ by
                have hH1 : J₁.hyp w = α := heq ▸ (hv_spec₁.2.trans hwin_eq)
                exact Player.ne_opponent α (hH1.symm.trans (hwins'.hyp_eq w hw))
              have hEq := (hagree_v w hw_ne_v).2
              rw [← hEq]
              exact hwins'.hyp_eq w hw
            have hlev_old : ((p + 1 : ℕ) : ENat) ≤ J.djLevel dj' := by
              rw [Justification.le_djLevel_iff]
              intro w hw
              have h1 : ((p + 1 : ℕ) : ENat) ≤ J₁.level w :=
                le_trans hlev' (Justification.djLevel_le_of_mem hw)
              have hw_ne_v : w ≠ v := fun heq ↦ by
                have hH1 : J₁.hyp w = α := heq ▸ (hv_spec₁.2.trans hwin_eq)
                exact Player.ne_opponent α (hH1.symm.trans (hwins'.hyp_eq w hw))
              have hno_reach : ∀ x : V, J.Reaches w x → x ∉ ({v} : Set V) := by
                intro x hwx hxv
                rw [Set.mem_singleton_iff.mp hxv] at hwx
                by_cases hHv : J.hyp v = hEx.winner
                · have hH_eq := hinv.safe.winning.weaklyWinning.hyp_eq_of_reaches hwx
                  rw [hwins_old.hyp_eq w hw, hHv, hwin_eq] at hH_eq
                  exact Player.opponent_ne α hH_eq
                · exact hw_ne_v (hreach_singleton hHv w hwx)
              have hsame := agreesOutside_level_eq hagree_v hno_reach
              rwa [hsame] at h1
            exact hinv.no_oppon_gt u huS hu_unj_old dj' hwins_old hlev_old
        have hlt : J.sizeLt J₁ := Justification.justify_sizeLt hEx
        let res := ih J₁ hlt hinv₁
        ⟨res.1, res.2.1, agreesOutside_trans hagree₁ res.2.2.1, Or.inr (by
          rcases res.2.2.2.1 with heq | hlt2
          · rw [heq]; exact hlt
          · exact Justification.sizeLt_trans hlt hlt2), res.2.2.2.2⟩
      else
        ⟨J, hinv, agreesOutside_refl V_SG J, Or.inl rfl, fun v hvS hv_unj dj hwins hlev ↦
          hex ⟨v, hvS, dj, hv_unj, hwins, hlev⟩⟩)
    J hinv

/-- Second inner loop of Algorithm 2 (lines 719–721): attract unjustified nodes in `V_SG` for
`ᾱ` with `jl(dj) ≥ p + 1`, resetting dependent nodes inside `V_SG`. -/
private noncomputable def zielonkaAttractOppon [Fintype V] (PG : ParityGame V)
    (V_SG : Set V) (p : ℕ) (J : Justification PG)
    (hs : J.Safe) (hmax : ∀ v ∈ V_SG, PG.priority v ≤ p)
    (hge : ∀ w : V, J.IsJustified w → (p : ENat) ≤ J.level w)
    (hout : ∀ u : V, u ∉ V_SG → ((p + 1 : ℕ) : ENat) ≤ J.level u) :
    { J' : Justification PG //
      ZielonkaInv PG V_SG p J' ∧
      AgreesOutside V_SG J J' ∧
      (J' = J ∨ J.sizeLt J') } := by
  classical
  set α := Player.ofPriority p
  let C : Justification PG → Type u := fun J ↦
    J.Safe → (∀ w : V, J.IsJustified w → (p : ENat) ≤ J.level w) →
    (∀ u : V, u ∉ V_SG → ((p + 1 : ℕ) : ENat) ≤ J.level u) →
    { J' : Justification PG //
      ZielonkaInv PG V_SG p J' ∧ AgreesOutside V_SG J J' ∧ (J' = J ∨ J.sizeLt J') }
  exact WellFounded.fix (C := C) (Justification.wf_sizeGt PG)
    (fun J ih hs hge hout ↦
      if hex : ∃ v ∈ V_SG, ∃ dj : Set V,
          J.IsUnjustified v ∧ PG.WinsBy J.hyp α.opponent v dj ∧
          ((p + 1 : ℕ) : ENat) ≤ J.djLevel dj then
        let v := hex.choose
        have hvS : v ∈ V_SG := hex.choose_spec.1
        let dj := hex.choose_spec.2.choose
        have hv_unj : J.IsUnjustified v := hex.choose_spec.2.choose_spec.1
        have hwins : PG.WinsBy J.hyp α.opponent v dj := hex.choose_spec.2.choose_spec.2.1
        have hlev : ((p + 1 : ℕ) : ENat) ≤ J.djLevel dj := hex.choose_spec.2.choose_spec.2.2
        have hEx : J.Executable v dj :=
          ⟨hs, ⟨α.opponent, hwins⟩, fun _ ↦ by
            rw [Justification.level_of_isUnjustified hv_unj]
            exact le_trans (Nat.cast_le.mpr (Nat.le_succ_of_le (hmax v hvS))) hlev,
           fun hj ↦ absurd hj ((Justification.isUnjustified_iff J v).mp hv_unj)⟩
        let J₁ := Justification.justify hEx
        have hreach_in : ∀ w : V, J.Reaches w v → w ∈ V_SG := by
          intro w hw
          by_contra hw_out
          have h1 := hout w hw_out
          have h2 : J.level w ≤ (PG.priority v : ENat) := by
            rw [← Justification.level_of_isUnjustified hv_unj]
            exact Justification.level_le_of_reaches hw
          have h3 : (PG.priority v : ENat) < ((p + 1 : ℕ) : ENat) :=
            Nat.cast_lt.mpr (Nat.lt_succ_of_le (hmax v hvS))
          exact not_lt_of_ge (le_trans h1 h2) h3
        have hagree₁ : AgreesOutside V_SG J J₁ :=
          justify_agreesOutside hEx hvS fun _ w hw ↦ hreach_in w hw
        have hge₁ : ∀ w : V, J₁.IsJustified w → (p : ENat) ≤ J₁.level w := by
          intro w hwj
          have hjl := justify_level_ge hEx
          by_cases hHv : J.hyp v = hEx.winner
          · by_cases hwv : w = v
            · subst hwv
              exact le_trans (Nat.cast_le.mpr (Nat.le_succ p)) (le_trans hlev (hjl.1 hHv).2)
            · have hagree_v := justify_agreesOutside hEx (Set.mem_singleton v)
                fun hne _ _ ↦ absurd hHv hne
              have hw_old := (agreesOutside_isJustified_iff hagree_v hwv).mp hwj
              exact le_trans (hge w hw_old) ((hjl.1 hHv).1 w)
          · by_cases hwv : w = v
            · subst hwv
              rw [(hjl.2 hHv).2.2]
              exact le_trans (Nat.cast_le.mpr (Nat.le_succ p)) hlev
            · have hnot_r : ¬ J.Reaches w v := fun hr ↦
                (Justification.isUnjustified_iff J₁ w).mp ((hjl.2 hHv).2.1 w hr hwv) hwj
              have hw_old : J.IsJustified w := by
                have hagree_r : AgreesOutside (J.reaching v) J J₁ :=
                  justify_agreesOutside hEx (J.self_mem_reaching v)
                    fun _ u hr ↦ (J.mem_reaching_iff v u).mpr hr
                have hw_not_R : w ∉ J.reaching v :=
                  fun hr ↦ hnot_r ((J.mem_reaching_iff v w).mp hr)
                exact (agreesOutside_isJustified_iff hagree_r hw_not_R).mp hwj
              rw [(hjl.2 hHv).1 w hnot_r]
              exact hge w hw_old
        have hout₁ : ∀ u : V, u ∉ V_SG → ((p + 1 : ℕ) : ENat) ≤ J₁.level u := by
          intro u hu
          have hjl := justify_level_ge hEx
          by_cases hHv : J.hyp v = hEx.winner
          · exact le_trans (hout u hu) ((hjl.1 hHv).1 u)
          · have hnot_r : ¬ J.Reaches u v := fun hr ↦ hu (hreach_in u hr)
            rw [(hjl.2 hHv).1 u hnot_r]
            exact hout u hu
        have hlt : J.sizeLt J₁ := Justification.justify_sizeLt hEx
        let res := ih J₁ hlt (Justification.justify_safe hEx) hge₁ hout₁
        ⟨res.1, res.2.1, agreesOutside_trans hagree₁ res.2.2.1, Or.inr (by
          rcases res.2.2.2 with heq | hlt2
          · rw [heq]; exact hlt
          · exact Justification.sizeLt_trans hlt hlt2)⟩
      else
        ⟨J, ⟨hs, hmax, hge, hout, fun v hvS hv_unj dj hwins hlev ↦
            hex ⟨v, hvS, dj, hv_unj, hwins, hlev⟩⟩,
          agreesOutside_refl V_SG J, Or.inl rfl⟩)
    J hs hge hout

/-- Subgame totality property (Section 5, lines 735–739): after the first attraction loop of
Zielonka's algorithm, every node of `V_SSG = { v ∈ V_SG | Pr(v) < p ∧ v unjustified }` has at
least one outgoing move remaining inside `V_SSG`. -/
theorem zielonka_subgame_hasMove {PG : ParityGame V} {V_SG : Set V} {p : ℕ}
    {J : Justification PG} (hinv : ZielonkaInv PG V_SG p J)
    (hno_alpha : ∀ v ∈ V_SG, J.IsUnjustified v → ∀ dj : Set V,
      PG.WinsBy J.hyp (Player.ofPriority p) v dj → ¬ (p : ENat) ≤ J.djLevel dj) :
    let V_SSG := { v ∈ V_SG | PG.priority v < p ∧ J.IsUnjustified v }
    ∀ v ∈ V_SSG, ∃ w ∈ V_SSG, PG.graph.Adj v w := by
  intro V_SSG v ⟨hvS, _, hv_unj⟩
  by_contra hnone
  push Not at hnone
  have hnbr_ge : ∀ w : V, PG.graph.Adj v w → (p : ENat) ≤ J.level w := by
    intro w hadj
    have hw_not : w ∉ V_SSG := fun hw ↦ hnone w hw hadj
    by_cases hwj : J.IsJustified w
    · exact hinv.justified_level_ge w hwj
    · have hw_unj : J.IsUnjustified w := (Justification.isUnjustified_iff J w).mpr hwj
      rw [Justification.level_of_isUnjustified hw_unj]
      by_cases hwS : w ∈ V_SG
      · have hnot_lt : ¬ PG.priority w < p := fun hlt ↦ hw_not ⟨hwS, hlt, hw_unj⟩
        exact Nat.cast_le.mpr (Nat.le_of_not_lt hnot_lt)
      · have := hinv.outside_level_gt w hwS
        rw [Justification.level_of_isUnjustified hw_unj] at this
        exact le_trans (Nat.cast_le.mpr (Nat.le_succ p)) this
  obtain ⟨β, dj, hwins⟩ := PG.exists_winsBy J.hyp v
  have hdj_ge : (p : ENat) ≤ J.djLevel dj := by
    rw [Justification.le_djLevel_iff]
    intro w hw
    exact hnbr_ge w (hwins.isDJ.adj hw)
  rcases Player.eq_or_eq_opponent (Player.ofPriority p) β with rfl | rfl
  · exact hno_alpha v hvS hv_unj dj hwins hdj_ge
  · have hgt : (p : ENat) < J.djLevel dj := by
      refine lt_of_le_of_ne hdj_ge ?_
      intro heq
      obtain ⟨w, hw_dj, hlw⟩ :=
        Justification.exists_mem_of_djLevel_eq_coe hwins.isDJ.nonempty heq.symm
      obtain ⟨u, hu_par, hpu⟩ := Justification.exists_param_of_level_eq_coe hlw
      obtain ⟨hreach, hu_unj⟩ := (J.mem_reachableParams_iff w u).mp hu_par
      have hHu : J.hyp u = (Player.ofPriority p).opponent :=
        (hinv.safe.winning.weaklyWinning.hyp_eq_of_reaches hreach).symm.trans
          (hwins.hyp_eq w hw_dj)
      have hHu_def : J.hyp u = Player.ofPriority p := by
        rw [hinv.safe.unjustified_hyp u hu_unj, PG.defaultHyp_eq, hpu]
      exact Player.ne_opponent (Player.ofPriority p) (hHu_def.symm.trans hHu)
    have hge1 : ((p + 1 : ℕ) : ENat) ≤ J.djLevel dj := by
      cases hdl : J.djLevel dj with
      | top => exact le_top
      | coe q =>
        rw [hdl] at hgt
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
    exact hinv.no_oppon_gt v hvS hv_unj dj hwins hge1

/-- Algorithm 2 (`alg:ZielJust`, lines 708–723): recursive Zielonka solver via `Justify`,
returning a safe justification in which every node of `V_SG` is justified and all nodes outside
`V_SG` are untouched. -/
noncomputable def zielonka [Fintype V] (PG : ParityGame V) :
    (p : ℕ) → (V_SG : Set V) → (J : Justification PG) → ZielonkaInv PG V_SG p J →
    { J' : Justification PG //
      J'.Safe ∧
      (∀ v ∈ V_SG, J'.IsJustified v) ∧
      AgreesOutside V_SG J J' ∧
      (J' = J ∨ J.sizeLt J') } := by
  classical
  refine WellFounded.fix (C := fun p ↦ (V_SG : Set V) → (J : Justification PG) →
      ZielonkaInv PG V_SG p J →
      { J' : Justification PG //
        J'.Safe ∧ (∀ v ∈ V_SG, J'.IsJustified v) ∧
        AgreesOutside V_SG J J' ∧ (J' = J ∨ J.sizeLt J') })
    Nat.lt_wfRel.wf fun p recP V_SG J hinv ↦ ?_
  let CLoop : Justification PG → Type u := fun J ↦
    ZielonkaInv PG V_SG p J →
    { J' : Justification PG //
      J'.Safe ∧ (∀ v ∈ V_SG, J'.IsJustified v) ∧
      AgreesOutside V_SG J J' ∧ (J' = J ∨ J.sizeLt J') }
  exact WellFounded.fix (C := CLoop) (Justification.wf_sizeGt PG)
    (fun J loopJ hinv ↦
      let step1 := zielonkaAttractAlpha PG V_SG p J hinv
      let J₁ := step1.1
      have hinv₁ : ZielonkaInv PG V_SG p J₁ := step1.2.1
      have hagree₁ : AgreesOutside V_SG J J₁ := step1.2.2.1
      have hord₁ : J₁ = J ∨ J.sizeLt J₁ := step1.2.2.2.1
      have hno_alpha : ∀ v ∈ V_SG, J₁.IsUnjustified v → ∀ dj : Set V,
          PG.WinsBy J₁.hyp (Player.ofPriority p) v dj → ¬ (p : ENat) ≤ J₁.djLevel dj :=
        step1.2.2.2.2
      let V_SSG : Set V := { v ∈ V_SG | PG.priority v < p ∧ J₁.IsUnjustified v }
      if hne : V_SSG.Nonempty then
        let mp := maxPrioOn PG V_SSG hne
        have hp'_lt : mp.1 < p := by
          obtain ⟨v, hv_ssg, hpv⟩ := mp.2.1
          rw [← hpv]
          exact hv_ssg.2.1
        have hsub : V_SSG ⊆ V_SG := fun _ hv ↦ hv.1
        have hinv_ssg : ZielonkaInv PG V_SSG mp.1 J₁ := by
          refine ⟨hinv₁.safe, mp.2.2, ?_, ?_, ?_⟩
          · intro w hwj
            exact le_trans (Nat.cast_le.mpr (le_of_lt hp'_lt)) (hinv₁.justified_level_ge w hwj)
          · intro u hu_not
            have hp_ge : ((mp.1 + 1 : ℕ) : ENat) ≤ (p : ENat) :=
              Nat.cast_le.mpr (Nat.succ_le_of_lt hp'_lt)
            by_cases huj : J₁.IsJustified u
            · exact le_trans hp_ge (hinv₁.justified_level_ge u huj)
            · have hu_unj : J₁.IsUnjustified u := (Justification.isUnjustified_iff J₁ u).mpr huj
              rw [Justification.level_of_isUnjustified hu_unj]
              by_cases huS : u ∈ V_SG
              · have hnot_lt : ¬ PG.priority u < p := fun hlt ↦ hu_not ⟨huS, hlt, hu_unj⟩
                exact le_trans hp_ge (Nat.cast_le.mpr (Nat.le_of_not_lt hnot_lt))
              · have := hinv₁.outside_level_gt u huS
                rw [Justification.level_of_isUnjustified hu_unj] at this
                exact le_trans hp_ge (le_trans (Nat.cast_le.mpr (Nat.le_succ p)) this)
          · intro v hv_ssg hv_unj dj hwins hlev
            have hdj_ge_p : (p : ENat) ≤ J₁.djLevel dj := by
              rw [Justification.le_djLevel_iff]
              intro w hw
              rw [Justification.le_level_iff]
              intro u hu_par
              obtain ⟨_, hu_unj⟩ := (J₁.mem_reachableParams_iff w u).mp hu_par
              have hu_gt : ((mp.1 + 1 : ℕ) : ENat) ≤ (PG.priority u : ENat) :=
                le_trans hlev (le_trans (Justification.djLevel_le_of_mem hw)
                  (Justification.level_le_of_mem_reachableParams hu_par))
              have hu_not_ssg : u ∉ V_SSG := fun hu_in ↦
                not_lt_of_ge (mp.2.2 u hu_in) (Nat.lt_of_succ_le (Nat.cast_le.mp hu_gt))
              by_cases huS : u ∈ V_SG
              · have hnot_lt : ¬ PG.priority u < p := fun hlt ↦ hu_not_ssg ⟨huS, hlt, hu_unj⟩
                exact Nat.cast_le.mpr (Nat.le_of_not_lt hnot_lt)
              · have := hinv₁.outside_level_gt u huS
                rw [Justification.level_of_isUnjustified hu_unj] at this
                exact le_trans (Nat.cast_le.mpr (Nat.le_succ p)) this
            rcases Player.eq_or_eq_opponent (Player.ofPriority p)
                (Player.ofPriority mp.1).opponent with heq | heq
            · rw [heq] at hwins
              exact hno_alpha v hv_ssg.1 hv_unj dj hwins hdj_ge_p
            · rw [heq] at hwins
              have hgt : (p : ENat) < J₁.djLevel dj := by
                refine lt_of_le_of_ne hdj_ge_p ?_
                intro heqp
                obtain ⟨w, hw_dj, hlw⟩ :=
                  Justification.exists_mem_of_djLevel_eq_coe hwins.isDJ.nonempty heqp.symm
                obtain ⟨u, hu_par, hpu⟩ :=
                  Justification.exists_param_of_level_eq_coe hlw
                obtain ⟨hreach, hu_unj⟩ := (J₁.mem_reachableParams_iff w u).mp hu_par
                have hHu : J₁.hyp u = (Player.ofPriority p).opponent :=
                  (hinv₁.safe.winning.weaklyWinning.hyp_eq_of_reaches hreach).symm.trans
                    (hwins.hyp_eq w hw_dj)
                have hHu_def : J₁.hyp u = Player.ofPriority p := by
                  rw [hinv₁.safe.unjustified_hyp u hu_unj, PG.defaultHyp_eq, hpu]
                exact Player.ne_opponent (Player.ofPriority p) (hHu_def.symm.trans hHu)
              have hge1 : ((p + 1 : ℕ) : ENat) ≤ J₁.djLevel dj := by
                cases hdl : J₁.djLevel dj with
                | top => exact le_top
                | coe q =>
                  rw [hdl] at hgt
                  exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
              exact hinv₁.no_oppon_gt v hv_ssg.1 hv_unj dj hwins hge1
        let recRes := recP mp.1 hp'_lt V_SSG J₁ hinv_ssg
        have hs₂ : recRes.1.Safe := recRes.2.1
        have hall₂ : ∀ v ∈ V_SSG, recRes.1.IsJustified v := recRes.2.2.1
        have hagree₂_ssg : AgreesOutside V_SSG J₁ recRes.1 := recRes.2.2.2.1
        have hagree₂ : AgreesOutside V_SG J₁ recRes.1 := agreesOutside_mono hsub hagree₂_ssg
        have hord₂_strict : J₁.sizeLt recRes.1 := by
          rcases recRes.2.2.2.2 with heq | hlt
          · exfalso
            obtain ⟨v₀, hv₀⟩ := hne
            have hj := hall₂ v₀ hv₀
            rw [heq] at hj
            exact (Justification.isUnjustified_iff J₁ v₀).mp hv₀.2.2 hj
          · exact hlt
        have hge₂ : ∀ w : V, recRes.1.IsJustified w → (p : ENat) ≤ recRes.1.level w := by
          intro w _
          rw [Justification.le_level_iff]
          intro u hu_par
          obtain ⟨_, hu_unj⟩ := (recRes.1.mem_reachableParams_iff w u).mp hu_par
          have hu_not_ssg : u ∉ V_SSG := fun hu_in ↦
            (Justification.isUnjustified_iff recRes.1 u).mp hu_unj (hall₂ u hu_in)
          have hu_unj₁ : J₁.IsUnjustified u := by
            rw [Justification.isUnjustified_iff]
            intro hj
            exact (Justification.isUnjustified_iff recRes.1 u).mp hu_unj
              ((agreesOutside_isJustified_iff hagree₂_ssg hu_not_ssg).mpr hj)
          by_cases huS : u ∈ V_SG
          · have hnot_lt : ¬ PG.priority u < p := fun hlt ↦ hu_not_ssg ⟨huS, hlt, hu_unj₁⟩
            exact Nat.cast_le.mpr (Nat.le_of_not_lt hnot_lt)
          · have := hinv₁.outside_level_gt u huS
            rw [Justification.level_of_isUnjustified hu_unj₁] at this
            exact le_trans (Nat.cast_le.mpr (Nat.le_succ p)) this
        have hout₂ : ∀ u : V, u ∉ V_SG → ((p + 1 : ℕ) : ENat) ≤ recRes.1.level u := by
          intro u hu
          have hno_reach : ∀ x : V, J₁.Reaches u x → x ∉ V_SSG := by
            intro x hux hx_ssg
            have h1 := hinv₁.outside_level_gt u hu
            have h2 : J₁.level u ≤ (PG.priority x : ENat) := by
              rw [← Justification.level_of_isUnjustified hx_ssg.2.2]
              exact Justification.level_le_of_reaches hux
            have h3 : (PG.priority x : ENat) < ((p + 1 : ℕ) : ENat) :=
              Nat.cast_lt.mpr (Nat.lt_succ_of_le (le_of_lt hx_ssg.2.1))
            exact not_lt_of_ge (le_trans h1 h2) h3
          rw [agreesOutside_level_eq hagree₂_ssg hno_reach]
          exact hinv₁.outside_level_gt u hu
        let step3 := zielonkaAttractOppon PG V_SG p recRes.1 hs₂ hinv₁.max_prio hge₂ hout₂
        have hlt_J_J₃ : J.sizeLt step3.1 := by
          have hlt_J_J₂ : J.sizeLt recRes.1 := by
            rcases hord₁ with heq | hlt1
            · rw [← heq]; exact hord₂_strict
            · exact Justification.sizeLt_trans hlt1 hord₂_strict
          rcases step3.2.2.2 with heq | hlt3
          · rw [heq]; exact hlt_J_J₂
          · exact Justification.sizeLt_trans hlt_J_J₂ hlt3
        let nextRes := loopJ step3.1 hlt_J_J₃ step3.2.1
        ⟨nextRes.1, nextRes.2.1, nextRes.2.2.1,
          agreesOutside_trans hagree₁
            (agreesOutside_trans hagree₂ (agreesOutside_trans step3.2.2.1 nextRes.2.2.2.1)),
          Or.inr (by
            rcases nextRes.2.2.2.2 with heq | hlt4
            · rw [heq]; exact hlt_J_J₃
            · exact Justification.sizeLt_trans hlt_J_J₃ hlt4)⟩
      else
        have hall_just : ∀ v ∈ V_SG, J₁.IsJustified v := by
          intro v hvS
          by_contra hv_not_just
          have hv_unj : J₁.IsUnjustified v :=
            (Justification.isUnjustified_iff J₁ v).mpr hv_not_just
          have hnot_lt : ¬ PG.priority v < p := fun hlt ↦ hne ⟨v, hvS, hlt, hv_unj⟩
          have hpv : PG.priority v = p :=
            le_antisymm (hinv₁.max_prio v hvS) (Nat.le_of_not_lt hnot_lt)
          have hmin : ∀ u : V, J₁.IsUnjustified u → PG.priority v ≤ PG.priority u := by
            intro u hu_unj
            rw [hpv]
            by_cases huS : u ∈ V_SG
            · exact Nat.le_of_not_lt fun hlt ↦ hne ⟨u, huS, hlt, hu_unj⟩
            · have := hinv₁.outside_level_gt u huS
              rw [Justification.level_of_isUnjustified hu_unj] at this
              exact le_trans (Nat.le_succ p) (Nat.cast_le.mp this)
          obtain ⟨dj, hEx⟩ := hinv₁.safe.exists_executable_of_min_priority hv_unj hmin
          rcases Player.eq_or_eq_opponent (Player.ofPriority p) hEx.winner with hα | hα_opp
          · have hwins : PG.WinsBy J₁.hyp (Player.ofPriority p) v dj := hα ▸ hEx.winsBy
            have hlev : (p : ENat) ≤ J₁.djLevel dj := by
              have := hEx.le_djLevel_of_unjustified hv_unj
              rwa [Justification.level_of_isUnjustified hv_unj, hpv] at this
            exact hno_alpha v hvS hv_unj dj hwins hlev
          · have hwins : PG.WinsBy J₁.hyp (Player.ofPriority p).opponent v dj :=
              hα_opp ▸ hEx.winsBy
            have hne_hyp : J₁.hyp v ≠ hEx.winner := by
              rw [hinv₁.safe.unjustified_hyp v hv_unj, PG.defaultHyp_eq, hpv, hα_opp]
              exact Player.ne_opponent (Player.ofPriority p)
            have hgt := hEx.priority_lt_djLevel_of_hyp_ne hne_hyp
            rw [hpv] at hgt
            have hge1 : ((p + 1 : ℕ) : ENat) ≤ J₁.djLevel dj := by
              cases hdl : J₁.djLevel dj with
              | top => exact le_top
              | coe q =>
                rw [hdl] at hgt
                exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hgt))
            exact hinv₁.no_oppon_gt v hvS hv_unj dj hwins hge1
        ⟨J₁, hinv₁.safe, hall_just, hagree₁, hord₁⟩)
    J hinv

/-- Top-level entry point of Algorithm 2 (`alg:ZielJust`, line 707):
`Zielonka((V, ∅, H_d), V)`. -/
noncomputable def zielonkaSolve [Fintype V] (PG : ParityGame V) : Justification PG :=
  (zielonka PG PG.maxPriority Set.univ (Justification.emptySafe PG) (by
    refine ⟨Justification.emptySafe_safe PG, fun v _ ↦ PG.priority_le_maxPriority v, ?_, ?_, ?_⟩
    · intro w hw
      exact False.elim ((Justification.isUnjustified_iff _ _).mp
        (Justification.emptySafe_isUnjustified PG w) hw)
    · intro u hu
      exact False.elim (hu (Set.mem_univ u))
    · intro v _ _ dj hwins hlev
      obtain ⟨w, hw⟩ := hwins.isDJ.nonempty
      have h1 : (Justification.emptySafe PG).djLevel dj ≤ (PG.priority w : ENat) := by
        rw [← Justification.level_of_isUnjustified (Justification.emptySafe_isUnjustified PG w)]
        exact Justification.djLevel_le_of_mem hw
      have h2 : (PG.priority w : ENat) < ((PG.maxPriority + 1 : ℕ) : ENat) :=
        Nat.cast_lt.mpr (Nat.lt_succ_of_le (PG.priority_le_maxPriority w))
      exact not_lt_of_ge (le_trans hlev h1) h2)).1

/-- Correctness and termination of Algorithm 2 (`alg:ZielJust`, lines 744–749):
`Zielonka((V, ∅, H_d), V)` returns a safe justification with all nodes justified, solving `G`. -/
theorem zielonkaSolve_solves [Fintype V] (PG : ParityGame V) :
    let J := zielonkaSolve PG
    ∃ (hs : J.Safe), (∀ v : V, J.IsJustified v) ∧
      PG.IsSolution J.hyp
        (J.inducedStrategy hs.winning.weaklyWinning .even)
        (J.inducedStrategy hs.winning.weaklyWinning .odd) := by
  have hinv0 : ZielonkaInv PG Set.univ PG.maxPriority (Justification.emptySafe PG) := by
    refine ⟨Justification.emptySafe_safe PG, fun v _ ↦ PG.priority_le_maxPriority v, ?_, ?_, ?_⟩
    · intro w hw
      exact False.elim ((Justification.isUnjustified_iff _ _).mp
        (Justification.emptySafe_isUnjustified PG w) hw)
    · intro u hu
      exact False.elim (hu (Set.mem_univ u))
    · intro v _ _ dj hwins hlev
      obtain ⟨w, hw⟩ := hwins.isDJ.nonempty
      have h1 : (Justification.emptySafe PG).djLevel dj ≤ (PG.priority w : ENat) := by
        rw [← Justification.level_of_isUnjustified (Justification.emptySafe_isUnjustified PG w)]
        exact Justification.djLevel_le_of_mem hw
      have h2 : (PG.priority w : ENat) < ((PG.maxPriority + 1 : ℕ) : ENat) :=
        Nat.cast_lt.mpr (Nat.lt_succ_of_le (PG.priority_le_maxPriority w))
      exact not_lt_of_ge (le_trans hlev h1) h2
  set res := zielonka PG PG.maxPriority Set.univ (Justification.emptySafe PG) hinv0
  have hall : ∀ v : V, res.1.IsJustified v := fun v ↦ res.2.2.1 v (Set.mem_univ v)
  exact ⟨res.2.1, hall, res.2.1.winning.solves_game hall⟩

end Papers.arxiv_2102_01440
