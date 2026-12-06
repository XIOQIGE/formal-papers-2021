module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for "The Harmless Set Problem"

This module defines the mathematical objects and computational decision problems studied in
Ajinkya Gaikwad and Soumen Maity, *The Harmless Set Problem* (`arXiv:2111.06267`):

* `IsHarmlessSet`, `HasHarmlessSet`, `majorityThreshold`: harmless sets and majority thresholds
  (Section 1, Definition 1, `main.tex:169–194`).
* `IsTwinCover`, `HasTwinCoverLe`, `twinCoverNum`: twin covers and twin-cover number
  (Section 3, `main.tex:546–554`).
* `HasHeightLeThreeForest`, `deletionToHeightThreeTreesNum`, `deletionToPathwidthThreeNum`,
  `deletionToTreedepthThreeNum`: vertex deletion parameters into bounded-height trees and
  bounded pathwidth/treedepth components (Section 5, `main.tex:1226–1478`).
* `HarmlessSetInstance`, `HarmlessSet`, `MajorityHarmlessSetInstance`, `MajorityHarmlessSet`,
  `BipartiteHarmlessSetInstance`, `PlanarHarmlessSetInstance`: binary-encoded decision problems
  compatible with `Cslib.Complexity.FPT`, `Cslib.Complexity.XP`, and `Cslib.Complexity.WHard`.
* `fig1Graph` and `fig1Graph_treewidth_le_two`: Example 1 (Figure 1, `main.tex:263`), a concrete
  8-vertex graph admitting a tree decomposition of width 2.
-/

public section

namespace Papers.arxiv_2111_06267

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM

/-! ### Harmless sets and majority thresholds -/

section HarmlessSet

variable {V : Type*}

/-- The number of neighbors of `v` in a finite vertex subset `S` of a simple graph `G`. -/
@[expose] noncomputable def degIn (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  (S.filter (G.Adj v)).card

/-- A finite subset `S` of vertices of `G` is a *harmless set* with respect to threshold function
`t : V → ℕ` if every vertex `v : V` has strictly fewer than `t v` neighbors in `S`
(Section 1, Definition 1, `main.tex:169`). -/
@[expose] def IsHarmlessSet (G : SimpleGraph V) (t : V → ℕ) (S : Finset V) : Prop :=
  ∀ v : V, degIn G S v < t v

/-- `G` admits a harmless set of size at least `k` for threshold function `t`. -/
@[expose] def HasHarmlessSet (G : SimpleGraph V) (t : V → ℕ) (k : ℕ) : Prop :=
  ∃ S : Finset V, IsHarmlessSet G t S ∧ k ≤ S.card

/-- Compute `degIn G S v` with any decidable adjacency instance. -/
theorem degIn_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    degIn G S v = (S.filter (G.Adj v)).card := by
  unfold degIn
  dsimp only
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- If `S` is a harmless set and `S' ⊆ S`, then `S'` is also a harmless set. -/
theorem IsHarmlessSet.subset {G : SimpleGraph V} {t : V → ℕ} {S S' : Finset V}
    (hS : IsHarmlessSet G t S) (hsub : S' ⊆ S) : IsHarmlessSet G t S' := by
  classical
  intro v
  calc degIn G S' v = (S'.filter (G.Adj v)).card := degIn_eq_card_filter G S' v
    _ ≤ (S.filter (G.Adj v)).card := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ = degIn G S v := (degIn_eq_card_filter G S v).symm
    _ < t v := hS v

/-- The empty set is harmless whenever every threshold is positive. -/
theorem isHarmlessSet_empty {G : SimpleGraph V} {t : V → ℕ} (ht : ∀ v, 1 ≤ t v) :
    IsHarmlessSet G t ∅ := by
  classical
  intro v
  rw [degIn_eq_card_filter]
  simp only [Finset.filter_empty, Finset.card_empty]
  exact ht v

/-- Monotonicity of harmless sets under increasing thresholds. -/
theorem IsHarmlessSet.mono_threshold {G : SimpleGraph V} {t₁ t₂ : V → ℕ} {S : Finset V}
    (hS : IsHarmlessSet G t₁ S) (hle : ∀ v, t₁ v ≤ t₂ v) : IsHarmlessSet G t₂ S :=
  fun v => lt_of_lt_of_le (hS v) (hle v)

/-- `degIn` is preserved under graph isomorphisms. -/
theorem degIn_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) (v : V) :
    degIn H (S.map e.toEquiv.toEmbedding) (e v) = degIn G S v := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter]
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hw ⊢
    obtain ⟨⟨u, hu, rfl⟩, hadj⟩ := hw
    refine ⟨?_, ?_⟩
    · simpa using hu
    · rw [← e.map_rel_iff]
      simpa using hadj
  · intro w₁ _ w₂ _ h
    exact e.symm.injective h
  · intro u hu
    simp only [Finset.mem_filter] at hu
    refine ⟨e u, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨⟨u, hu.1, rfl⟩, e.map_rel_iff.mpr hu.2⟩

/-- `HasHarmlessSet` is invariant under graph isomorphisms. -/
theorem hasHarmlessSet_iso_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : W → ℕ) (k : ℕ) :
    HasHarmlessSet G (t ∘ e) k ↔ HasHarmlessSet H t k := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hcard⟩
    intro w
    have h := hS (e.symm w)
    have hdeg := degIn_map_iso e S (e.symm w)
    rw [e.apply_symm_apply] at hdeg
    rw [hdeg]
    simpa [Function.comp_apply] using h
  · rintro ⟨S, hS, hcard⟩
    refine ⟨S.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hcard⟩
    intro v
    have h := hS (e v)
    have hdeg := degIn_map_iso e.symm S (e v)
    rw [e.symm_apply_apply] at hdeg
    rw [hdeg]
    exact h

/-- The majority threshold `⌈d(v)/2⌉ = (d(v) + 1) / 2` (Section 1, `main.tex:194`;
Section 4, `main.tex:729, 1200, 1222`). For natural numbers `a` and `d`, `a < (d + 1) / 2`
is equivalent to `2 * a < d`, i.e., `a < d / 2` over `ℚ`. -/
@[expose] noncomputable def majorityThreshold (G : SimpleGraph V) [Fintype V] (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  (G.degree v + 1) / 2

/-- Compute `majorityThreshold G v` with any decidable adjacency instance. -/
theorem majorityThreshold_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    majorityThreshold G v = (G.degree v + 1) / 2 := by
  unfold majorityThreshold
  dsimp only
  have hdeg : ∀ (inst₁ inst₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := fun inst₁ inst₂ => by
    rw [Subsingleton.elim inst₁ inst₂]
  rw [hdeg _ _]

/-- Arithmetic characterization of the strict majority threshold inequality. -/
private theorem lt_ceil_half_iff (a d : ℕ) : a < (d + 1) / 2 ↔ 2 * a < d := by
  omega

/-- Majority threshold equivalence with strict half-degree bound `2 * degIn G S v < G.degree v`. -/
theorem lt_majorityThreshold_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degIn G S v < majorityThreshold G v ↔ 2 * degIn G S v < G.degree v := by
  unfold majorityThreshold
  have hdeg : ∀ (inst₁ inst₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v inst₁ = @SimpleGraph.degree V G v inst₂ := by
    intro inst₁ inst₂
    rw [Subsingleton.elim inst₁ inst₂]
  rw [hdeg _ _]
  exact lt_ceil_half_iff _ _

/-- Equivalence of `majorityThreshold` with `(a : ℚ) < (d : ℚ) / 2`. -/
theorem lt_majorityThreshold_iff_rat [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degIn G S v < majorityThreshold G v ↔ (degIn G S v : ℚ) < (G.degree v : ℚ) / 2 := by
  rw [lt_majorityThreshold_iff]
  constructor <;> intro h
  · have hq : (2 * degIn G S v : ℚ) < (G.degree v : ℚ) := by exact_mod_cast h
    linarith
  · have hq : ((2 * degIn G S v : ℕ) : ℚ) < (G.degree v : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq

end HarmlessSet

/-! ### Twin cover (Section 3, `main.tex:546`) -/

section TwinCover

variable {V : Type*}

/-- Two vertices `u, v` are *true twins* in `G` if they are adjacent and share all other
neighbors (`N[u] = N[v]`). -/
abbrev AreTrueTwins (G : SimpleGraph V) (u v : V) : Prop :=
  G.IsTrueTwin u v

/-- A set `X ⊆ V` is a *twin cover* of `G` if every edge `{a, b}` either meets `X` or joins
a pair of true twins (Section 3, `main.tex:546`). -/
@[expose] def IsTwinCover (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj a b → a ∈ X ∨ b ∈ X ∨ G.AreTwins a b

/-- `G` has a twin cover of cardinality at most `k`. -/
@[expose] def HasTwinCoverLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ X : Set V, X.Finite ∧ X.ncard ≤ k ∧ IsTwinCover G X

/-- The *twin-cover number* of a finite graph `G` is the minimum size of a twin cover
(Section 3, `main.tex:552`). -/
noncomputable def twinCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasTwinCoverLe G k}

/-- `Set.univ` is always a twin cover. -/
theorem isTwinCover_univ (G : SimpleGraph V) : IsTwinCover G Set.univ :=
  fun _ _ _ => Or.inl trivial

/-- Every finite graph has a twin cover of size at most `Nat.card V`. -/
theorem hasTwinCoverLe_natCard [Finite V] (G : SimpleGraph V) :
    HasTwinCoverLe G (Nat.card V) :=
  ⟨Set.univ, Set.finite_univ, by rw [Set.ncard_univ], isTwinCover_univ G⟩

/-- A finite graph achieves a twin cover of size at most `twinCoverNum G`. -/
theorem hasTwinCoverLe_twinCoverNum [Finite V] (G : SimpleGraph V) :
    HasTwinCoverLe G (twinCoverNum G) :=
  Nat.sInf_mem (s := {k : ℕ | HasTwinCoverLe G k}) ⟨Nat.card V, hasTwinCoverLe_natCard G⟩

/-- Characterization `twinCoverNum G ≤ k ↔ HasTwinCoverLe G k`. -/
theorem twinCoverNum_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    twinCoverNum G ≤ k ↔ HasTwinCoverLe G k := by
  constructor
  · intro h
    obtain ⟨X, hfin, hcard, htc⟩ := hasTwinCoverLe_twinCoverNum G
    exact ⟨X, hfin, hcard.trans h, htc⟩
  · intro h
    exact Nat.sInf_le (s := {k : ℕ | HasTwinCoverLe G k}) h

private theorem twinCoverNum_le_of_iso {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    twinCoverNum G ≤ twinCoverNum H := by
  rw [twinCoverNum_le_iff]
  obtain ⟨X, hfin, hcard, htc⟩ := hasTwinCoverLe_twinCoverNum H
  refine ⟨e.symm '' X, hfin.image _, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ e.symm.injective]
    exact hcard
  · intro a b hab
    rcases htc (e.map_rel_iff.mpr hab) with ha | hb | htw
    · exact Or.inl ⟨e a, ha, by simp⟩
    · exact Or.inr (Or.inl ⟨e b, hb, by simp⟩)
    · exact Or.inr (Or.inr (e.areTwins_iff.mp htw))

/-- Twin-cover number is invariant under graph isomorphisms. -/
theorem twinCoverNum_iso_eq {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    twinCoverNum G = twinCoverNum H :=
  le_antisymm (twinCoverNum_le_of_iso e) (twinCoverNum_le_of_iso e.symm)

end TwinCover

/-! ### Deletion sets to bounded-height trees, pathwidth, and treedepth (Section 5) -/

section DeletionParams

variable {V : Type*}

/-- A *treedepth decomposition* of depth at most `d` (Nešetřil–Ossona de Mendez, *Sparsity*,
Section 6.2) is a rooted-forest parent map `parent : V → V` with depth labels `depth : V → ℕ`
such that every vertex has `depth v < d`, every non-root `v` (`parent v ≠ v`) has
`depth (parent v) < depth v`, and every edge `{u, v}` of `G` connects an ancestor and descendant
in the parent forest. -/
@[expose] def HasTreedepthLe (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (parent : V → V) (depth : V → ℕ),
    (∀ v, depth v < d) ∧
    (∀ v, parent v ≠ v → depth (parent v) < depth v) ∧
    (∀ ⦃u v : V⦄, G.Adj u v → (∃ k, parent^[k] u = v) ∨ (∃ k, parent^[k] v = u))

/-- The *treedepth* of a finite simple graph `G` is the minimum depth `d` of a treedepth
decomposition of `G`. -/
noncomputable def treedepth (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | HasTreedepthLe G d}

/-- Every graph on a finite vertex type `V` has treedepth at most `Nat.card V` (linear chain). -/
theorem hasTreedepthLe_natCard [Finite V] (G : SimpleGraph V) :
    HasTreedepthLe G (Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let parent : V → V := fun v =>
    if h : (e v).val = 0 then v else e.symm ⟨(e v).val - 1, by omega⟩
  let depth : V → ℕ := fun v => (e v).val
  refine ⟨parent, depth, fun v => by rw [Nat.card_eq_fintype_card]; exact (e v).isLt, ?_, ?_⟩
  · intro v hne
    dsimp only [parent, depth] at hne ⊢
    split_ifs at hne with h0
    · exact (hne rfl).elim
    · simp only [h0, ↓reduceDIte, Equiv.apply_symm_apply]
      omega
  · have hpar : ∀ x : V, (e x).val ≠ 0 → e (parent x) = ⟨(e x).val - 1, by omega⟩ := by
      intro x hx
      simp [parent, hx]
    have hiter : ∀ (k : ℕ) (v : V), k ≤ (e v).val →
        e (parent^[k] v) = ⟨(e v).val - k, by omega⟩ := by
      intro k
      induction k with
      | zero => intro v _; exact Fin.ext (by simp)
      | succ k ih =>
        intro v hk
        rw [Function.iterate_succ_apply']
        have hstep := ih v (by omega)
        have hstep_val : (e (parent^[k] v)).val = (e v).val - k := congrArg Fin.val hstep
        have hne0 : (e (parent^[k] v)).val ≠ 0 := by omega
        rw [hpar _ hne0]
        apply Fin.ext
        dsimp only
        omega
    intro u v _
    by_cases huv : (e u).val ≤ (e v).val
    · refine Or.inr ⟨(e v).val - (e u).val, ?_⟩
      apply e.injective
      rw [hiter _ v (Nat.sub_le _ _)]
      exact Fin.ext (by simp; omega)
    · refine Or.inl ⟨(e u).val - (e v).val, ?_⟩
      apply e.injective
      rw [hiter _ u (Nat.sub_le _ _)]
      exact Fin.ext (by simp; omega)

/-- Characterization `treedepth G ≤ d ↔ HasTreedepthLe G d`. -/
theorem treedepth_le_iff [Finite V] {G : SimpleGraph V} {d : ℕ} :
    treedepth G ≤ d ↔ HasTreedepthLe G d := by
  constructor
  · intro hle
    obtain ⟨parent, depth, hd, hp, hadj⟩ :=
      Nat.sInf_mem (s := {k : ℕ | HasTreedepthLe G k}) ⟨Nat.card V, hasTreedepthLe_natCard G⟩
    exact ⟨parent, depth, fun v => lt_of_lt_of_le (hd v) hle, hp, hadj⟩
  · exact fun h => Nat.sInf_le (s := {k : ℕ | HasTreedepthLe G k}) h

/-- Adding a single deleted vertex increases treedepth by at most `1`. -/
theorem hasTreedepthLe_of_induce_compl_singleton {G : SimpleGraph V} (v₀ : V) {d : ℕ}
    (h : HasTreedepthLe (G.induce ({v₀}ᶜ : Set V)) d) : HasTreedepthLe G (d + 1) := by
  classical
  obtain ⟨par, dep, hdep, hpar, hadj⟩ := h
  let par' : V → V := fun v =>
    if hv : v = v₀ then v₀
    else
      let p := par ⟨v, hv⟩
      if p.val = v then v₀ else p.val
  let dep' : V → ℕ := fun v => if hv : v = v₀ then 0 else dep ⟨v, hv⟩ + 1
  have hdec : ∀ v : V, par' v ≠ v → dep' (par' v) < dep' v := by
    intro v hne
    by_cases h0 : v = v₀
    · exfalso; apply hne; simp [par', h0]
    · have hv_mem : v ∈ ({v₀}ᶜ : Set V) := h0
      have hdep_v : dep' v = dep ⟨v, hv_mem⟩ + 1 := by simp [dep', h0]
      rw [hdep_v]
      by_cases hp : (par ⟨v, hv_mem⟩).val = v
      · have hpar'_v : par' v = v₀ := by simp [par', h0, hp]
        rw [hpar'_v]
        simp [dep']
      · have hpar'_v : par' v = (par ⟨v, hv_mem⟩).val := by simp [par', h0, hp]
        rw [hpar'_v]
        have hne0 : (par ⟨v, hv_mem⟩).val ≠ v₀ := (par ⟨v, hv_mem⟩).2
        have hdep_p : dep' (par ⟨v, hv_mem⟩).val = dep (par ⟨v, hv_mem⟩) + 1 := by
          simp [dep', hne0]
        rw [hdep_p]
        have hne_sub : par ⟨v, hv_mem⟩ ≠ ⟨v, hv_mem⟩ := fun heq => hp (congrArg Subtype.val heq)
        have hlt := hpar ⟨v, hv_mem⟩ hne_sub
        omega
  have hreach_v0 : ∀ (m : ℕ) (v : V), dep' v ≤ m → ∃ k, par'^[k] v = v₀ := by
    intro m
    induction m with
    | zero =>
      intro v hv
      by_cases h0 : v = v₀
      · exact ⟨0, h0⟩
      · simp [dep', h0] at hv
    | succ m ih =>
      intro v hv
      by_cases h0 : v = v₀
      · exact ⟨0, h0⟩
      · have hpar'_ne : par' v ≠ v := by
          dsimp only [par']
          simp only [h0, ↓reduceDIte]
          split_ifs with hp
          · exact Ne.symm h0
          · exact hp
        have hlt := hdec v hpar'_ne
        obtain ⟨k, hk⟩ := ih (par' v) (by omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hlift : ∀ (k : ℕ) (a b : ({v₀}ᶜ : Set V)),
      par^[k] a = b → ∃ j, par'^[j] a.val = b.val := by
    intro k
    induction k with
    | zero => intro a b h; exact ⟨0, congrArg Subtype.val h⟩
    | succ k ih =>
      intro a b hk
      by_cases hfix : par a = a
      · have hstep : par^[k] a = b := by rwa [Function.iterate_succ_apply, hfix] at hk
        exact ih a b hstep
      · have hpar_eq : par' a.val = (par a).val := by
          have ha0 : a.val ≠ v₀ := a.2
          have hne_val : (par a).val ≠ a.val := fun h => hfix (Subtype.ext h)
          simp [par', ha0, hne_val]
        have hstep : par^[k] (par a) = b := by
          rwa [Function.iterate_succ_apply] at hk
        obtain ⟨j, hj⟩ := ih (par a) b hstep
        exact ⟨j + 1, by rw [Function.iterate_succ_apply, hpar_eq]; exact hj⟩
  refine ⟨par', dep', ?_, hdec, ?_⟩
  · intro v; dsimp only [dep']; split_ifs with h0
    · omega
    · have := hdep ⟨v, h0⟩; omega
  · intro u v huv
    by_cases hu : u = v₀
    · subst hu; exact Or.inr (hreach_v0 (dep' v) v le_rfl)
    · by_cases hv : v = v₀
      · subst hv; exact Or.inl (hreach_v0 (dep' u) u le_rfl)
      · have hsub_adj : (G.induce ({v₀}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
        rcases hadj hsub_adj with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inl (hlift k ⟨u, hu⟩ ⟨v, hv⟩ hk)
        · exact Or.inr (hlift k ⟨v, hv⟩ ⟨u, hu⟩ hk)

/-- Helper: adding `n` deleted vertices increases treedepth by at most `n`. -/
private theorem hasTreedepthLe_of_induce_compl_card :
    ∀ (n : ℕ) {W : Type*} [Finite W] (G : SimpleGraph W) (D : Finset W) {d : ℕ},
      D.card = n → HasTreedepthLe (G.induce (D : Set W)ᶜ) d → HasTreedepthLe G (d + n)
  | 0, W, _, G, D, d, hcard, h => by
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    subst hD
    obtain ⟨par, dep, hd, hp, hadj⟩ := h
    let e : W ≃ (((∅ : Finset W) : Set W)ᶜ : Set W) :=
      ⟨fun v => ⟨v, by simp⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun v => (par (e v)).val, fun v => dep (e v), fun v => by simpa using hd (e v), ?_, ?_⟩
    · intro v hne; exact hp (e v) (fun heq => hne (congrArg Subtype.val heq))
    · have hiter : ∀ k (x : W), (fun w => (par (e w)).val)^[k] x = (par^[k] (e x)).val := by
        intro k; induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
      intro u v huv
      have hadj' : (G.induce ((∅ : Finset W) : Set W)ᶜ).Adj (e u) (e v) := huv
      rcases hadj hadj' with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨k, by rw [hiter]; exact congrArg Subtype.val hk⟩
      · exact Or.inr ⟨k, by rw [hiter]; exact congrArg Subtype.val hk⟩
  | n + 1, W, _, G, D, d, hcard, h => by
    classical
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    let S := D.erase a
    have hScard : S.card = n := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    let S' : Finset {v : W // v ∈ ({a}ᶜ : Set W)} :=
      S.attach.map ⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩,
        fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hS'card : S'.card = n := by rw [Finset.card_map, Finset.card_attach, hScard]
    let iso : ((G.induce ({a}ᶜ : Set W)).induce (S' : Set {v : W // v ∈ ({a}ᶜ : Set W)})ᶜ) ≃g
        G.induce (D : Set W)ᶜ :=
      { toFun := fun x => ⟨x.val.val, by
          intro hD
          by_cases hxa : x.val.val = a
          · exact x.val.2 hxa
          · apply x.2
            simp only [Finset.mem_coe, S', Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨x.val.val, Finset.mem_erase.mpr ⟨hxa, hD⟩⟩, Subtype.ext rfl⟩⟩
        invFun := fun y => ⟨⟨y.val, fun h => y.2 (h ▸ ha)⟩, by
          intro hS'
          simp only [Finset.mem_coe, S', Finset.mem_map, Finset.mem_attach, true_and] at hS'
          obtain ⟨⟨z, hz⟩, heq⟩ := hS'
          have hyz : z = y.val := congrArg Subtype.val heq
          exact y.2 (hyz ▸ Finset.mem_of_mem_erase hz)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hsub : HasTreedepthLe
        ((G.induce ({a}ᶜ : Set W)).induce (S' : Set {v : W // v ∈ ({a}ᶜ : Set W)})ᶜ) d := by
      obtain ⟨par, dep, hd, hp, hadj⟩ := h
      refine ⟨fun u => iso.symm (par (iso u)), fun u => dep (iso u), fun u => hd (iso u), ?_, ?_⟩
      · intro u hne
        have hne' : par (iso u) ≠ iso u := fun heq =>
          hne (by dsimp only; rw [heq, iso.symm_apply_apply])
        have h1 := hp (iso u) hne'
        dsimp only
        rwa [iso.apply_symm_apply]
      · have hiter : ∀ k x,
            (fun u => iso.symm (par (iso u)))^[k] x = iso.symm (par^[k] (iso x)) := by
          intro k; induction k with
          | zero => intro x; exact (iso.symm_apply_apply x).symm
          | succ k ihk =>
            intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
              iso.apply_symm_apply]
        intro u v huv
        rcases hadj (iso.map_rel_iff.mpr huv) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inl ⟨k, by rw [hiter, hk, iso.symm_apply_apply]⟩
        · exact Or.inr ⟨k, by rw [hiter, hk, iso.symm_apply_apply]⟩
    have hGa := hasTreedepthLe_of_induce_compl_card n (G.induce ({a}ᶜ : Set W)) S' hS'card hsub
    simpa [Nat.add_assoc] using hasTreedepthLe_of_induce_compl_singleton a hGa

/-- Treedepth increases by at most `|D|` when restoring a finite vertex deletion set `D`. -/
theorem treedepth_le_induce_compl_add_ncard [Finite V] (G : SimpleGraph V) (D : Set V) :
    treedepth G ≤ treedepth (G.induce Dᶜ) + D.ncard := by
  classical
  have hfin : D.Finite := Set.toFinite D
  let S : Finset V := hfin.toFinset
  have hS : (S : Set V) = D := Set.Finite.coe_toFinset hfin
  rw [← hS, Set.ncard_coe_finset, treedepth_le_iff]
  exact hasTreedepthLe_of_induce_compl_card S.card G S rfl (treedepth_le_iff.mp le_rfl)

/-- Helper: adding `n` deleted vertices increases pathwidth by at most `n`. -/
private theorem hasPathwidthLe_of_induce_compl_card :
    ∀ (n : ℕ) {W : Type*} [Finite W] (G : SimpleGraph W) (D : Finset W) {d : ℕ},
      D.card = n → (G.induce (D : Set W)ᶜ).HasPathwidthLe d → G.HasPathwidthLe (d + n)
  | 0, W, _, G, D, d, hcard, h => by
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    subst hD
    let iso : G ≃g G.induce ((∅ : Finset W) : Set W)ᶜ :=
      { toFun := fun v => ⟨v, by simp⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact (iso.hasPathwidthLe_iff).mpr h
  | n + 1, W, _, G, D, d, hcard, h => by
    classical
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    let S := D.erase a
    have hScard : S.card = n := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    let S' : Finset {v : W // v ∈ ({a}ᶜ : Set W)} :=
      S.attach.map ⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.2).1⟩,
        fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hS'card : S'.card = n := by rw [Finset.card_map, Finset.card_attach, hScard]
    let iso : ((G.induce ({a}ᶜ : Set W)).induce (S' : Set {v : W // v ∈ ({a}ᶜ : Set W)})ᶜ) ≃g
        G.induce (D : Set W)ᶜ :=
      { toFun := fun x => ⟨x.val.val, by
          intro hD
          by_cases hxa : x.val.val = a
          · exact x.val.2 hxa
          · apply x.2
            simp only [Finset.mem_coe, S', Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨x.val.val, Finset.mem_erase.mpr ⟨hxa, hD⟩⟩, Subtype.ext rfl⟩⟩
        invFun := fun y => ⟨⟨y.val, fun h => y.2 (h ▸ ha)⟩, by
          intro hS'
          simp only [Finset.mem_coe, S', Finset.mem_map, Finset.mem_attach, true_and] at hS'
          obtain ⟨⟨z, hz⟩, heq⟩ := hS'
          have hyz : z = y.val := congrArg Subtype.val heq
          exact y.2 (hyz ▸ Finset.mem_of_mem_erase hz)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hsub := (iso.hasPathwidthLe_iff).mpr h
    have hGa := hasPathwidthLe_of_induce_compl_card n (G.induce ({a}ᶜ : Set W)) S' hS'card hsub
    simpa [Nat.add_assoc] using SimpleGraph.HasPathwidthLe.of_induce_compl_singleton hGa

/-- Pathwidth increases by at most `|D|` when restoring a finite vertex deletion set `D`. -/
theorem pathwidth_le_induce_compl_add_ncard [Finite V] (G : SimpleGraph V) (D : Set V) :
    G.pathwidth ≤ (G.induce Dᶜ).pathwidth + D.ncard := by
  classical
  have hfin : D.Finite := Set.toFinite D
  let S : Finset V := hfin.toFinset
  have hS : (S : Set V) = D := Set.Finite.coe_toFinset hfin
  rw [← hS, Set.ncard_coe_finset, SimpleGraph.pathwidth_le_iff]
  exact hasPathwidthLe_of_induce_compl_card S.card G S rfl (SimpleGraph.pathwidth_le_iff.mp le_rfl)

/-- A graph `H` is a *forest of trees of height at most `3`* if it is acyclic and admits a
rooted parent map `parent : V → V` with depth labels `depth : V → ℕ` in `{0, 1, 2}` such that
every edge of `H` is a parent-child edge. -/
@[expose] def IsHeightLeThreeForest (H : SimpleGraph V) : Prop :=
  H.IsAcyclic ∧
    ∃ (parent : V → V) (depth : V → ℕ),
      (∀ v, depth v ≤ 2) ∧
      (∀ v, parent v ≠ v → depth (parent v) < depth v) ∧
      (∀ ⦃u v : V⦄, H.Adj u v → parent u = v ∨ parent v = u)

/-- Every height-at-most-3 forest is acyclic. -/
theorem IsHeightLeThreeForest.isAcyclic {H : SimpleGraph V}
    (hH : IsHeightLeThreeForest H) : H.IsAcyclic := hH.1

/-- Every height-at-most-3 forest has treedepth at most `3`. -/
theorem IsHeightLeThreeForest.treedepth_le_three [Finite V] {H : SimpleGraph V}
    (hH : IsHeightLeThreeForest H) : treedepth H ≤ 3 := by
  obtain ⟨_, par, dep, hd, hp, hadj⟩ := hH
  rw [treedepth_le_iff]
  refine ⟨par, dep, fun v => by have := hd v; omega, hp, fun u v huv => ?_⟩
  rcases hadj huv with h | h
  · exact Or.inl ⟨1, h⟩
  · exact Or.inr ⟨1, h⟩

/-- Every height-at-most-3 forest has pathwidth at most `3` (in fact at most `2`): order vertices
by a base-`(n + 1)` integer code of their root-to-vertex path so every vertex's ancestor bag of
size `≤ 3` satisfies linear interpolation. -/
theorem IsHeightLeThreeForest.pathwidth_le_three [Finite V] {H : SimpleGraph V}
    (hH : IsHeightLeThreeForest H) : H.pathwidth ≤ 3 := by
  classical
  obtain ⟨_, par, dep, hd, hp, hadj⟩ := hH
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hE : IsEmpty V
  · rw [SimpleGraph.pathwidth_le_iff]
    exact ⟨1, fun _ => ∅, ⟨by omega, by ext v; exact (IsEmpty.false v).elim,
      fun u _ _ => (IsEmpty.false u).elim, fun _ _ _ _ _ => by simp⟩,
      fun _ => ⟨Set.finite_empty, by simp⟩⟩
  rw [not_isEmpty_iff] at hE
  have hpar0 : ∀ v, dep v = 0 → par v = v := by
    intro v hv; by_contra hne; have := hp v hne; omega
  have hpar2_fix : ∀ x, par (par (par x)) = par (par x) := by
    intro x
    by_cases h1 : par x = x
    · simp [h1]
    have hd1 : dep (par x) ≤ 1 := by have := hd x; have := hp x h1; omega
    by_cases h2 : par (par x) = par x
    · simp [h2]
    have hd2 : dep (par (par x)) = 0 := by have := hp (par x) h2; omega
    exact hpar0 _ hd2
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let B : ℕ := Fintype.card V + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hdig : ∀ v : V, 1 ≤ (e v).val + 1 ∧ (e v).val + 1 < B := fun v =>
    ⟨by omega, Nat.add_lt_add_right (e v).isLt 1⟩
  let d0 : V → ℕ := fun v => (e (par (par v))).val + 1
  let d1 : V → ℕ := fun v =>
    if par v = v then 0 else if par (par v) = par v then (e v).val + 1 else (e (par v)).val + 1
  let d2 : V → ℕ := fun v =>
    if par v = v then 0 else if par (par v) = par v then 0 else (e v).val + 1
  have hd0_lt : ∀ v, d0 v < B := fun v => (hdig _).2
  have hd1_lt : ∀ v, d1 v < B := fun v => by
    dsimp only [d1]; split_ifs <;> [exact hB_pos; exact (hdig _).2; exact (hdig _).2]
  have hd2_lt : ∀ v, d2 v < B := fun v => by
    dsimp only [d2]; split_ifs <;> [exact hB_pos; exact hB_pos; exact (hdig _).2]
  let code : V → ℕ := fun v => B * (B * d0 v + d1 v) + d2 v
  have hcode_divB : ∀ v, code v / B = B * d0 v + d1 v := fun v => by
    dsimp only [code]
    rw [Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (hd2_lt v), Nat.add_zero]
  have hcode_modB : ∀ v, code v % B = d2 v := fun v => by
    dsimp only [code]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hd2_lt v)]
  have hcode_divB2 : ∀ v, code v / (B * B) = d0 v := fun v => by
    rw [← Nat.div_div_eq_div_mul, hcode_divB, Nat.mul_add_div hB_pos,
      Nat.div_eq_of_lt (hd1_lt v), Nat.add_zero]
  have hcode_d1 : ∀ v, (code v / B) % B = d1 v := fun v => by
    rw [hcode_divB, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd1_lt v)]
  have hcode_inj : Function.Injective code := by
    intro u v h
    have h0 : d0 u = d0 v := by rw [← hcode_divB2 u, ← hcode_divB2 v, h]
    have h1 : d1 u = d1 v := by rw [← hcode_d1 u, ← hcode_d1 v, h]
    have h2 : d2 u = d2 v := by rw [← hcode_modB u, ← hcode_modB v, h]
    have he_eq : ∀ a b : V, (e a).val + 1 = (e b).val + 1 → a = b := fun a b hab =>
      e.injective (Fin.ext (by omega))
    by_cases hu1 : par u = u <;> by_cases hv1 : par v = v
    · simp only [d0, hu1, hv1] at h0; exact he_eq u v h0
    · exfalso; have hdu : d1 u = 0 := by simp [d1, hu1]
      have hdv : 1 ≤ d1 v := by
        dsimp only [d1]; simp only [hv1, ↓reduceIte]; split_ifs <;> exact (hdig _).1
      omega
    · exfalso; have hdv : d1 v = 0 := by simp [d1, hv1]
      have hdu : 1 ≤ d1 u := by
        dsimp only [d1]; simp only [hu1, ↓reduceIte]; split_ifs <;> exact (hdig _).1
      omega
    · by_cases hu2 : par (par u) = par u <;> by_cases hv2 : par (par v) = par v
      · simp only [d1, hu1, hv1, hu2, hv2, ↓reduceIte] at h1; exact he_eq u v h1
      · exfalso; have hdu : d2 u = 0 := by simp [d2, hu1, hu2]
        have hdv : 1 ≤ d2 v := by simp [d2, hv1, hv2]
        omega
      · exfalso; have hdv : d2 v = 0 := by simp [d2, hv1, hv2]
        have hdu : 1 ≤ d2 u := by simp [d2, hu1, hu2]
        omega
      · simp only [d2, hu1, hv1, hu2, hv2, ↓reduceIte] at h2; exact he_eq u v h2
  have hanc_div : ∀ w v : V,
      (w = v ∨ w = par v ∨ w = par (par v)) ↔
        (if par w = w then code v / (B * B) = d0 w
         else if par (par w) = par w then code v / B = B * d0 w + d1 w
         else code v = code w) := by
    intro w v
    have he_eq : ∀ a b : V, (e a).val + 1 = (e b).val + 1 ↔ a = b := fun a b =>
      ⟨fun hab => e.injective (Fin.ext (by omega)), fun hab => by rw [hab]⟩
    by_cases hw1 : par w = w
    · simp only [hw1, ↓reduceIte, hcode_divB2, d0, he_eq]
      constructor
      · rintro (rfl | rfl | rfl)
        · simp [hw1]
        · exact hw1
        · rfl
      · intro h; exact Or.inr (Or.inr h.symm)
    · by_cases hw2 : par (par w) = par w
      · simp only [hw1, hw2, ↓reduceIte, hcode_divB]
        constructor
        · rintro (rfl | rfl | rfl)
          · rfl
          · have hv1 : par v ≠ v := fun h => hw1 (congrArg par h)
            by_cases hv2 : par (par v) = par v
            · exact (hw1 hv2).elim
            · simp [d0, d1, hv1, hv2, hw2]
          · exact (hw1 (hpar2_fix v)).elim
        · intro h
          have h1 : d1 v = d1 w := by
            have := congrArg (· % B) h
            rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd1_lt v),
              Nat.mod_eq_of_lt (hd1_lt w)] at this
            exact this
          by_cases hv1 : par v = v
          · exfalso; have hdv : d1 v = 0 := by simp [d1, hv1]
            have hdw : 1 ≤ d1 w := by simp [d1, hw1, hw2]
            omega
          · by_cases hv2 : par (par v) = par v
            · simp only [d1, hv1, hv2, hw1, hw2, ↓reduceIte, he_eq] at h1
              exact Or.inl h1.symm
            · simp only [d1, hv1, hv2, hw1, hw2, ↓reduceIte, he_eq] at h1
              exact Or.inr (Or.inl h1.symm)
      · simp only [hw1, hw2, ↓reduceIte]
        constructor
        · rintro (rfl | rfl | rfl)
          · rfl
          · exact (hw2 (hpar2_fix v)).elim
          · exact (hw1 (hpar2_fix v)).elim
        · intro h; exact Or.inl (hcode_inj h.symm)
  have : Std.Antisymm (fun u v : V => code u ≤ code v) :=
    ⟨fun _ _ h1 h2 => hcode_inj (le_antisymm h1 h2)⟩
  have : Std.Total (fun u v : V => code u ≤ code v) := ⟨fun u v => le_total (code u) (code v)⟩
  have : IsTrans V (fun u v : V => code u ≤ code v) := ⟨fun _ _ _ => le_trans⟩
  let verts : List V := Finset.univ.sort (fun u v => code u ≤ code v)
  have hverts_len : verts.length = Fintype.card V := by
    rw [Finset.length_sort, Finset.card_univ]
  have hverts_pos : 1 ≤ verts.length := by
    rw [hverts_len]; exact Fintype.card_pos
  have hverts_sorted : verts.Pairwise (fun u v => code u ≤ code v) :=
    Finset.pairwise_sort _ _
  have hverts_mem : ∀ v : V, v ∈ verts := fun v => (Finset.mem_sort _).mpr (Finset.mem_univ v)
  let bag : Fin verts.length → Set V := fun i =>
    {verts[i.val], par verts[i.val], par (par verts[i.val])}
  rw [SimpleGraph.pathwidth_le_iff]
  refine ⟨verts.length, bag, ⟨hverts_pos, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hverts_mem v)
    exact ⟨⟨i, hi⟩, Set.mem_insert _ _⟩
  · intro u v huv
    rcases hadj huv with hpar_uv | hpar_vu
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hverts_mem u)
      refine ⟨⟨i, hi⟩, Set.mem_insert _ _, ?_⟩
      rw [← hpar_uv]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hverts_mem v)
      refine ⟨⟨i, hi⟩, ?_, Set.mem_insert _ _⟩
      rw [← hpar_vu]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · intro i j k hij hjk w ⟨hw_i, hw_k⟩
    have hi_c := (hanc_div w verts[i.val]).mp (by simpa [bag] using hw_i)
    have hk_c := (hanc_div w verts[k.val]).mp (by simpa [bag] using hw_k)
    have hle_ij : code verts[i.val] ≤ code verts[j.val] := by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hverts_sorted i.val j.val i.isLt j.isLt hlt
    have hle_jk : code verts[j.val] ≤ code verts[k.val] := by
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hverts_sorted j.val k.val j.isLt k.isLt hlt
    have hj_c : (if par w = w then code verts[j.val] / (B * B) = d0 w
        else if par (par w) = par w then code verts[j.val] / B = B * d0 w + d1 w
        else code verts[j.val] = code w) := by
      split_ifs at hi_c hk_c ⊢
      · exact le_antisymm
          ((Nat.div_le_div_right hle_jk).trans_eq hk_c)
          (hi_c.symm.trans_le (Nat.div_le_div_right hle_ij))
      · exact le_antisymm
          ((Nat.div_le_div_right hle_jk).trans_eq hk_c)
          (hi_c.symm.trans_le (Nat.div_le_div_right hle_ij))
      · exact le_antisymm (hle_jk.trans_eq hk_c) (hi_c.symm.trans_le hle_ij)
    simpa [bag] using (hanc_div w verts[j.val]).mpr hj_c
  · intro i
    have hfin : (bag i).Finite := Set.toFinite _
    refine ⟨hfin, ?_⟩
    let s : Finset V := {verts[i.val], par verts[i.val], par (par verts[i.val])}
    have hcoe : (s : Set V) = bag i := by simp [s, bag]
    rw [← hcoe, Set.ncard_coe_finset]
    have h1 : s.card ≤ ({par verts[i.val], par (par verts[i.val])} : Finset V).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ({par verts[i.val], par (par verts[i.val])} : Finset V).card ≤
        ({par (par verts[i.val])} : Finset V).card + 1 := Finset.card_insert_le _ _
    simp only [Finset.card_singleton] at h2
    omega

/-- Minimum size of a vertex deletion set `D ⊆ V` such that `G - D` is a forest of trees of
height at most `3` (Section 5, Theorem 4, `main.tex:1272`). -/
noncomputable def deletionToHeightThreeTreesNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Set V, D.Finite ∧ D.ncard ≤ k ∧
    IsHeightLeThreeForest (G.induce Dᶜ)}

/-- Upper bound on `deletionToHeightThreeTreesNum G` from an explicit deletion set `D`. -/
theorem deletionToHeightThreeTreesNum_le {G : SimpleGraph V} {k : ℕ}
    (D : Set V) (hfin : D.Finite) (hcard : D.ncard ≤ k)
    (hfor : IsHeightLeThreeForest (G.induce Dᶜ)) :
    deletionToHeightThreeTreesNum G ≤ k :=
  Nat.sInf_le ⟨D, hfin, hcard, hfor⟩

/-- Minimum size of a vertex deletion set `D ⊆ V` such that `G - D` has pathwidth at most `3`
(Section 5, Theorem 5, `main.tex:1473`). -/
noncomputable def deletionToPathwidthThreeNum [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Set V, D.Finite ∧ D.ncard ≤ k ∧
    (G.induce Dᶜ).pathwidth ≤ 3}

/-- Minimum size of a vertex deletion set `D ⊆ V` such that `G - D` has treedepth at most `3`
(Section 5, Theorem 5, `main.tex:1473`). -/
noncomputable def deletionToTreedepthThreeNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Set V, D.Finite ∧ D.ncard ≤ k ∧
    treedepth (G.induce Dᶜ) ≤ 3}

/-- Witness extraction for `deletionToHeightThreeTreesNum`. -/
theorem exists_deletionToHeightThreeTrees [Finite V] (G : SimpleGraph V) :
    ∃ D : Set V, D.Finite ∧ D.ncard ≤ deletionToHeightThreeTreesNum G ∧
      IsHeightLeThreeForest (G.induce Dᶜ) :=
  Nat.sInf_mem
    (s := {k : ℕ | ∃ D : Set V, D.Finite ∧ D.ncard ≤ k ∧ IsHeightLeThreeForest (G.induce Dᶜ)})
    ⟨Nat.card V, Set.univ, Set.finite_univ, by rw [Set.ncard_univ],
      ⟨fun ⟨_, hv⟩ => (hv trivial).elim,
        fun ⟨_, hv⟩ => (hv trivial).elim, fun ⟨_, hv⟩ => (hv trivial).elim,
        fun ⟨_, hv⟩ => (hv trivial).elim, fun ⟨_, hv⟩ => (hv trivial).elim,
        fun ⟨_, hv⟩ => (hv trivial).elim⟩⟩

/-- Every deletion set into height-≤ 3 trees bounds the feedback vertex set number. -/
theorem feedbackVertexNum_le_deletionToHeightThreeTreesNum [Finite V] (G : SimpleGraph V) :
    G.feedbackVertexNum ≤ (deletionToHeightThreeTreesNum G : ℕ∞) := by
  obtain ⟨D, hfin, hcard, hfor⟩ := exists_deletionToHeightThreeTrees G
  have hfvs : G.IsFeedbackVertexSet D := hfor.isAcyclic
  calc G.feedbackVertexNum ≤ D.encard := hfvs.feedbackVertexNum_le
    _ = (D.ncard : ℕ∞) := hfin.cast_ncard_eq.symm
    _ ≤ (deletionToHeightThreeTreesNum G : ℕ∞) := by exact_mod_cast hcard

/-- Every deletion set into height-≤ 3 trees bounds `treedepth` by `k + 3`. -/
theorem treedepth_le_deletionToHeightThreeTreesNum_add_three [Finite V] (G : SimpleGraph V) :
    treedepth G ≤ deletionToHeightThreeTreesNum G + 3 := by
  obtain ⟨D, _, hcard, hfor⟩ := exists_deletionToHeightThreeTrees G
  have h1 := treedepth_le_induce_compl_add_ncard G D
  have h2 := hfor.treedepth_le_three
  omega

/-- Every deletion set into height-≤ 3 trees bounds `pathwidth` by `k + 3`. -/
theorem pathwidth_le_deletionToHeightThreeTreesNum_add_three [Finite V] (G : SimpleGraph V) :
    G.pathwidth ≤ deletionToHeightThreeTreesNum G + 3 := by
  obtain ⟨D, _, hcard, hfor⟩ := exists_deletionToHeightThreeTrees G
  have h1 := pathwidth_le_induce_compl_add_ncard G D
  have h2 := hfor.pathwidth_le_three
  omega

/-- `deletionToPathwidthThreeNum G ≤ deletionToHeightThreeTreesNum G`. -/
theorem deletionToPathwidthThreeNum_le_heightThree [Finite V] (G : SimpleGraph V) :
    deletionToPathwidthThreeNum G ≤ deletionToHeightThreeTreesNum G := by
  obtain ⟨D, hfin, hcard, hfor⟩ := exists_deletionToHeightThreeTrees G
  exact Nat.sInf_le ⟨D, hfin, hcard, hfor.pathwidth_le_three⟩

/-- `deletionToTreedepthThreeNum G ≤ deletionToHeightThreeTreesNum G`. -/
theorem deletionToTreedepthThreeNum_le_heightThree [Finite V] (G : SimpleGraph V) :
    deletionToTreedepthThreeNum G ≤ deletionToHeightThreeTreesNum G := by
  obtain ⟨D, hfin, hcard, hfor⟩ := exists_deletionToHeightThreeTrees G
  exact Nat.sInf_le ⟨D, hfin, hcard, hfor.treedepth_le_three⟩

end DeletionParams

/-! ### Computational problem definitions and binary encodings -/

section ComputationalProblems

/-- An instance of the **Harmless Set** problem (Section 1, `main.tex:186`):
a graph `G` on declared vertices, a list `thresholds` assigning a threshold to each vertex of
`G.distinctVertices`, and a target size `k`. -/
@[ext]
structure HarmlessSetInstance where
  /-- The underlying finite graph. -/
  graph : Cslib.Complexity.Graph
  /-- Threshold values for the distinct declared vertices of `graph`. -/
  thresholds : List ℕ
  /-- The target minimum cardinality of the harmless set. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `HarmlessSetInstance`. -/
enc_structure encHarmlessSetInstance : HarmlessSetInstance where
  graph : encGraph,
  thresholds : (encList encNat),
  k : encNat

attribute [local fun_prop] encHarmlessSetInstance_graph_polyTime
  encHarmlessSetInstance_thresholds_polyTime
  encHarmlessSetInstance_k_polyTime
  encHarmlessSetInstance_mk_polyTime

/-- The underlying `SimpleGraph` on the declared vertices of a `HarmlessSetInstance`. -/
@[expose] def HarmlessSetInstance.toSimpleGraph (x : HarmlessSetInstance) :
    SimpleGraph {v // v ∈ x.graph.vertices} :=
  x.graph.induced

/-- Equation lemma for `HarmlessSetInstance.toSimpleGraph`. -/
theorem HarmlessSetInstance.toSimpleGraph_def (x : HarmlessSetInstance) :
    x.toSimpleGraph = x.graph.induced := rfl

/-- The `Fin n`-indexed version of `x.toSimpleGraph`, isomorphic to `x.toSimpleGraph`. -/
@[expose] def HarmlessSetInstance.finGraph (x : HarmlessSetInstance) :
    SimpleGraph (Fin x.graph.distinctVertices.length) :=
  x.graph.induced.comap x.graph.vertexEquiv

/-- Equation lemma for `HarmlessSetInstance.finGraph`. -/
theorem HarmlessSetInstance.finGraph_def (x : HarmlessSetInstance) :
    x.finGraph = x.graph.induced.comap x.graph.vertexEquiv := rfl

/-- Canonical graph isomorphism between `x.finGraph` and `x.toSimpleGraph`. -/
@[expose] def HarmlessSetInstance.finGraphIso (x : HarmlessSetInstance) :
    x.finGraph ≃g x.toSimpleGraph :=
  SimpleGraph.Iso.comap x.graph.vertexEquiv x.graph.induced

/-- Decidable adjacency on `x.finGraph`. -/
instance HarmlessSetInstance.instDecidableRelFinGraphAdj (x : HarmlessSetInstance) :
    DecidableRel x.finGraph.Adj := fun i j =>
  decidable_of_iff (x.graph.adjBool (x.graph.distinctVertices.getD i 0)
    (x.graph.distinctVertices.getD j 0) = true) (by
    simp only [finGraph, comap_adj, Graph.induced_adj, Graph.adjBool_eq_true_iff,
      Graph.vertexEquiv_apply])

/-- The threshold assigned to declared vertex `v` of `x`. -/
@[expose] def HarmlessSetInstance.thresholdOf (x : HarmlessSetInstance)
    (v : {v // v ∈ x.graph.vertices}) : ℕ :=
  x.thresholds.getD (x.graph.vertexEquiv.symm v).val 0

/-- Equation lemma for `HarmlessSetInstance.thresholdOf`. -/
theorem HarmlessSetInstance.thresholdOf_def (x : HarmlessSetInstance)
    (v : {v // v ∈ x.graph.vertices}) :
    x.thresholdOf v = x.thresholds.getD (x.graph.vertexEquiv.symm v).val 0 := rfl

/-- Threshold function indexed by `Fin x.graph.distinctVertices.length`. -/
@[expose] def HarmlessSetInstance.finThreshold (x : HarmlessSetInstance)
    (i : Fin x.graph.distinctVertices.length) : ℕ :=
  x.thresholds.getD i.val 0

/-- Equation lemma for `HarmlessSetInstance.finThreshold`. -/
theorem HarmlessSetInstance.finThreshold_def (x : HarmlessSetInstance)
    (i : Fin x.graph.distinctVertices.length) :
    x.finThreshold i = x.thresholds.getD i.val 0 := rfl

/-- Threshold compatibility under `finGraphIso`. -/
theorem HarmlessSetInstance.thresholdOf_finGraphIso (x : HarmlessSetInstance)
    (i : Fin x.graph.distinctVertices.length) :
    x.thresholdOf (x.finGraphIso i) = x.finThreshold i := by
  have h : x.finGraphIso i = x.graph.vertexEquiv i := rfl
  rw [thresholdOf, finThreshold, h, Equiv.symm_apply_apply]

/-- Input validity condition `1 ≤ t(v) ≤ d(v)` for every vertex `v` (Section 1, `main.tex:187`). -/
@[expose] noncomputable def HarmlessSetInstance.ValidThresholds (x : HarmlessSetInstance) : Prop :=
  let _ := Classical.decRel x.toSimpleGraph.Adj
  ∀ v : {v // v ∈ x.graph.vertices},
    1 ≤ x.thresholdOf v ∧ x.thresholdOf v ≤ x.toSimpleGraph.degree v

/-- The **Harmless Set** decision problem: valid threshold instances admitting a harmless set
of size at least `k` (Section 1, `main.tex:186–190`). -/
@[expose] def HarmlessSet : Set HarmlessSetInstance :=
  {x | x.ValidThresholds ∧ HasHarmlessSet x.toSimpleGraph x.thresholdOf x.k}

/-- Membership in `HarmlessSet` via `finGraph`. -/
theorem mem_HarmlessSet_iff_finGraph (x : HarmlessSetInstance) :
    x ∈ HarmlessSet ↔
      (∀ i : Fin x.graph.distinctVertices.length,
        1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i) ∧
      HasHarmlessSet x.finGraph x.finThreshold x.k := by
  classical
  have hdeg : ∀ i : Fin x.graph.distinctVertices.length,
      x.toSimpleGraph.degree (x.finGraphIso i) = x.finGraph.degree i := fun i => by
    have h1 := x.finGraphIso.degree_eq i
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card] at h1 ⊢
    exact h1.trans (Fintype.card_congr (Equiv.refl _))
  have hvalid : x.ValidThresholds ↔
      ∀ i : Fin x.graph.distinctVertices.length,
        1 ≤ x.finThreshold i ∧ x.finThreshold i ≤ x.finGraph.degree i := by
    unfold HarmlessSetInstance.ValidThresholds
    dsimp only
    constructor
    · intro hv i
      have h := hv (x.finGraphIso i)
      rw [x.thresholdOf_finGraphIso, hdeg] at h
      exact h
    · intro hv v
      have h := hv (x.finGraphIso.symm v)
      have h1 : x.finGraphIso (x.finGraphIso.symm v) = v := x.finGraphIso.apply_symm_apply v
      have h2 := hdeg (x.finGraphIso.symm v)
      rw [h1] at h2
      have h3 := x.thresholdOf_finGraphIso (x.finGraphIso.symm v)
      rw [h1] at h3
      rw [h3, h2]
      exact h
  have hhs : HasHarmlessSet x.finGraph x.finThreshold x.k ↔
      HasHarmlessSet x.toSimpleGraph x.thresholdOf x.k := by
    have hcomp : x.thresholdOf ∘ x.finGraphIso = x.finThreshold := by
      funext i; exact x.thresholdOf_finGraphIso i
    rw [← hcomp]
    exact hasHarmlessSet_iso_iff x.finGraphIso x.thresholdOf x.k
  exact and_congr hvalid hhs.symm

/-- An instance of **Harmless Set with majority thresholds** (Section 4, `main.tex:702`). -/
@[ext]
structure MajorityHarmlessSetInstance where
  /-- The underlying finite graph. -/
  graph : Cslib.Complexity.Graph
  /-- The target minimum cardinality of the harmless set. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `MajorityHarmlessSetInstance`. -/
enc_structure encMajorityHarmlessSetInstance : MajorityHarmlessSetInstance where
  graph : encGraph,
  k : encNat

attribute [local fun_prop] encMajorityHarmlessSetInstance_graph_polyTime
  encMajorityHarmlessSetInstance_k_polyTime
  encMajorityHarmlessSetInstance_mk_polyTime

/-- The underlying `SimpleGraph` of a `MajorityHarmlessSetInstance`. -/
@[expose] def MajorityHarmlessSetInstance.toSimpleGraph (x : MajorityHarmlessSetInstance) :
    SimpleGraph {v // v ∈ x.graph.vertices} :=
  x.graph.induced

/-- Equation lemma for `MajorityHarmlessSetInstance.toSimpleGraph`. -/
theorem MajorityHarmlessSetInstance.toSimpleGraph_def (x : MajorityHarmlessSetInstance) :
    x.toSimpleGraph = x.graph.induced := rfl

/-- The **Majority Harmless Set** decision problem: instances admitting a harmless set of size
at least `k` under majority thresholds `t(v) = ⌈d(v)/2⌉` (with every vertex having positive
degree so `1 ≤ t(v) ≤ d(v)`). -/
@[expose] def MajorityHarmlessSet : Set MajorityHarmlessSetInstance :=
  {x | HasHarmlessSet x.toSimpleGraph (majorityThreshold x.toSimpleGraph) x.k}

/-- Restricted subtype of bipartite `HarmlessSetInstance`s (Section 5, Theorems 4 and 5). -/
abbrev BipartiteHarmlessSetInstance : Type :=
  {x : HarmlessSetInstance // x.toSimpleGraph.IsBipartite}

/-- Encoding of `BipartiteHarmlessSetInstance` inherited from `encHarmlessSetInstance`. -/
@[expose] def encBipartiteHarmlessSetInstance : BipartiteHarmlessSetInstance ↪ List Bool :=
  ⟨fun x => encHarmlessSetInstance x.val,
    fun _ _ h => Subtype.ext (encHarmlessSetInstance.injective h)⟩

/-- **Harmless Set** restricted to bipartite graphs. -/
@[expose] def BipartiteHarmlessSet : Set BipartiteHarmlessSetInstance :=
  {x | x.val ∈ HarmlessSet}

/-- Restricted subtype of Wagner-planar `HarmlessSetInstance`s (Section 7, Theorem 7). -/
abbrev PlanarHarmlessSetInstance : Type :=
  {x : HarmlessSetInstance // x.toSimpleGraph.IsWagnerPlanar}

/-- Encoding of `PlanarHarmlessSetInstance` inherited from `encHarmlessSetInstance`. -/
@[expose] def encPlanarHarmlessSetInstance : PlanarHarmlessSetInstance ↪ List Bool :=
  ⟨fun x => encHarmlessSetInstance x.val,
    fun _ _ h => Subtype.ext (encHarmlessSetInstance.injective h)⟩

/-- **Harmless Set** restricted to planar graphs. -/
@[expose] def PlanarHarmlessSet : Set PlanarHarmlessSetInstance :=
  {x | x.val ∈ HarmlessSet}

end ComputationalProblems

/-! ### Example 1 (Figure 1, `main.tex:263`): an 8-vertex graph of treewidth at most 2 -/

section ExampleOne

/-- Edges of the 8-vertex graph in Figure 1 (`main.tex:241–253`), with vertices
`0=a, 1=b, 2=c, 3=d, 4=e, 5=f, 6=g, 7=h`. -/
private def fig1Adj (u v : Fin 8) : Bool :=
  let p := (u.val, v.val)
  let q := (v.val, u.val)
  let es : List (ℕ × ℕ) :=
    [(0, 1), (1, 3), (1, 2), (0, 3), (3, 2), (3, 7),
     (7, 4), (7, 2), (2, 6), (5, 6), (7, 6), (2, 5)]
  es.contains p || es.contains q

/-- The 8-vertex graph of Example 1 (Figure 1, `main.tex:215–265`). -/
def fig1Graph : SimpleGraph (Fin 8) where
  Adj u v := fig1Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

private instance : DecidableRel fig1Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (fig1Adj u v = true))

/-- The 7-node decomposition tree of Figure 1 (`main.tex:226–240`). -/
private def fig1TreeAdj (i j : Fin 7) : Bool :=
  let es : List (ℕ × ℕ) := [(0, 1), (0, 2), (2, 3), (3, 4), (3, 5), (4, 6)]
  es.contains (i.val, j.val) || es.contains (j.val, i.val)

private def fig1Tree : SimpleGraph (Fin 7) where
  Adj i j := fig1TreeAdj i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

private instance : DecidableRel fig1Tree.Adj := fun i j =>
  inferInstanceAs (Decidable (fig1TreeAdj i j = true))

private def fig1BagFinset : Fin 7 → Finset (Fin 8)
  | 0 => {1, 3}
  | 1 => {0, 1, 3}
  | 2 => {1, 2, 3}
  | 3 => {2, 3, 7}
  | 4 => {2, 6, 7}
  | 5 => {4, 7}
  | 6 => {2, 5, 6}

private lemma fig1Tree_connected : fig1Tree.Connected := by
  refine SimpleGraph.Connected.mk fun i j => ?_
  have hreach0 : ∀ k : Fin 7, fig1Tree.Reachable 0 k := by
    have h01 : fig1Tree.Adj 0 1 := by decide
    have h02 : fig1Tree.Adj 0 2 := by decide
    have h23 : fig1Tree.Adj 2 3 := by decide
    have h34 : fig1Tree.Adj 3 4 := by decide
    have h35 : fig1Tree.Adj 3 5 := by decide
    have h46 : fig1Tree.Adj 4 6 := by decide
    intro k
    fin_cases k
    · exact .refl _
    · exact h01.reachable
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
    · exact (h02.reachable.trans h23.reachable).trans h34.reachable
    · exact (h02.reachable.trans h23.reachable).trans h35.reachable
    · exact ((h02.reachable.trans h23.reachable).trans h34.reachable).trans h46.reachable
  exact (hreach0 i).symm.trans (hreach0 j)

private lemma fig1Tree_isTree : fig1Tree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨fig1Tree_connected, ?_⟩
  have hcard : Nat.card fig1Tree.edgeSet = 6 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    decide
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

private def fig1RootBag : Fin 8 → Fin 7
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 5
  | 5 => 6
  | 6 => 4
  | 7 => 3

/-- Example 1 (`main.tex:263`): the 8-vertex graph of Figure 1 has treewidth at most `2`,
witnessed by the 7-bag tree decomposition of Figure 1. -/
theorem fig1Graph_treewidth_le_two : fig1Graph.treewidth ≤ 2 := by
  rw [SimpleGraph.treewidth_le_iff]
  refine ⟨7, fig1Tree, fun t => (fig1BagFinset t : Set (Fin 8)), ⟨fig1Tree_isTree, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨fig1RootBag v, by fin_cases v <;> decide⟩
  · intro u v huv
    have h : ∀ u v : Fin 8, fig1Graph.Adj u v →
        ∃ t : Fin 7, u ∈ fig1BagFinset t ∧ v ∈ fig1BagFinset t := by decide
    exact h u v huv
  · intro v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have h01 : fig1Tree.Adj 0 1 := by decide
    have h02 : fig1Tree.Adj 0 2 := by decide
    have h23 : fig1Tree.Adj 2 3 := by decide
    have h34 : fig1Tree.Adj 3 4 := by decide
    have h35 : fig1Tree.Adj 3 5 := by decide
    have h46 : fig1Tree.Adj 4 6 := by decide
    have hroot : v ∈ (fig1BagFinset (fig1RootBag v) : Set (Fin 8)) := by
      fin_cases v <;> decide
    have hreach : ∀ (t : Fin 7) (ht : v ∈ (fig1BagFinset t : Set (Fin 8))),
        (fig1Tree.induce {b : Fin 7 | v ∈ (fig1BagFinset b : Set (Fin 8))}).Reachable
          ⟨fig1RootBag v, hroot⟩ ⟨t, ht⟩ := by
      intro t ht
      fin_cases v
      · fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first | exact .refl _ | exact absurd ht (by decide)
      · fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first
          | exact .refl _
          | exact SimpleGraph.Adj.reachable h01
          | exact absurd ht (by decide)
      · let S : Set (Fin 7) := {b : Fin 7 | (2 : Fin 8) ∈ (fig1BagFinset b : Set (Fin 8))}
        have h23' : (fig1Tree.induce S).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := h23
        have h34' : (fig1Tree.induce S).Adj ⟨3, by decide⟩ ⟨4, by decide⟩ := h34
        have h46' : (fig1Tree.induce S).Adj ⟨4, by decide⟩ ⟨6, by decide⟩ := h46
        fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first
          | exact .refl _
          | exact h23'.reachable
          | exact h23'.reachable.trans h34'.reachable
          | exact (h23'.reachable.trans h34'.reachable).trans h46'.reachable
          | exact absurd ht (by decide)
      · let S : Set (Fin 7) := {b : Fin 7 | (3 : Fin 8) ∈ (fig1BagFinset b : Set (Fin 8))}
        have h01' : (fig1Tree.induce S).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := h01
        have h02' : (fig1Tree.induce S).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := h02
        have h23' : (fig1Tree.induce S).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := h23
        fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first
          | exact .refl _
          | exact h01'.reachable
          | exact h02'.reachable
          | exact h02'.reachable.trans h23'.reachable
          | exact absurd ht (by decide)
      · fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first | exact .refl _ | exact absurd ht (by decide)
      · fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first | exact .refl _ | exact absurd ht (by decide)
      · let S : Set (Fin 7) := {b : Fin 7 | (6 : Fin 8) ∈ (fig1BagFinset b : Set (Fin 8))}
        have h46' : (fig1Tree.induce S).Adj ⟨4, by decide⟩ ⟨6, by decide⟩ := h46
        fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first | exact .refl _ | exact h46'.reachable | exact absurd ht (by decide)
      · let S : Set (Fin 7) := {b : Fin 7 | (7 : Fin 8) ∈ (fig1BagFinset b : Set (Fin 8))}
        have h34' : (fig1Tree.induce S).Adj ⟨3, by decide⟩ ⟨4, by decide⟩ := h34
        have h35' : (fig1Tree.induce S).Adj ⟨3, by decide⟩ ⟨5, by decide⟩ := h35
        fin_cases t <;> simp only [fig1BagFinset, Finset.mem_coe] at ht
        all_goals first
          | exact .refl _
          | exact h34'.reachable
          | exact h35'.reachable
          | exact absurd ht (by decide)
    exact (hreach t₁ ht₁).symm.trans (hreach t₂ ht₂)
  · intro t
    refine ⟨(fig1BagFinset t).finite_toSet, ?_⟩
    rw [Set.ncard_coe_finset]
    fin_cases t <;> decide

end ExampleOne

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Non-degenerate witness: `K_3` with thresholds `2` admits a harmless set of size `1`,
while `K_3` with thresholds `1` does not admit a harmless set of size `1`. -/
theorem harmlessSet_nonvacuity_witness :
    HasHarmlessSet (completeGraph (Fin 3)) (fun _ => 2) 1 ∧
    ¬ HasHarmlessSet (completeGraph (Fin 3)) (fun _ => 1) 1 := by
  constructor
  · refine ⟨{0}, ?_, by decide⟩
    intro v
    rw [degIn_eq_card_filter]
    fin_cases v <;> decide
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hne : ∃ v : Fin 3, v ≠ u := by
      fin_cases u
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨v, hvu⟩ := hne
    have hlt := hS v
    rw [degIn_eq_card_filter] at hlt
    have hmem : u ∈ S.filter ((completeGraph (Fin 3)).Adj v) := by
      simp [Finset.mem_filter, hu, hvu]
    have hpos : 0 < (S.filter ((completeGraph (Fin 3)).Adj v)).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    dsimp only at hlt
    omega

end NonVacuity

end Papers.arxiv_2111_06267
