module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Levasseur, ""Pass the Buck" on a
   Rooted Tree", arXiv:2101.02572, https://arxiv.org/abs/2101.02572. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.StochasticAbacus
public import PaperLib.Combinatorics.InternalPartition.TreePartition
public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Tactic.FinCases

/-!
# Core Definitions for "Pass the Buck" on a Rooted Tree

This module defines the paper's Section 3 quantities on canonical `SimpleGraph` and
`SimpleGraph.abacusRestoration` carriers, together with the constructive `rootedJoin` operation
modeling `RootedTree(r, T₁, ..., Tₘ)` and its canonical isomorphism to the child-sector
decomposition of any rooted tree `(T, hT, r)`.

## Main declarations

- `Papers.arxiv_2101_02572.restorationFun`, `Papers.arxiv_2101_02572.restorationNumber`,
  `Papers.arxiv_2101_02572.treePeriod`: the restoration function `R_T(v)`, restoration number
  `R(T)`, and period `P(T)` (via `SimpleGraph.optionTreeOfForest T {r}`).
- `Papers.arxiv_2101_02572.disjointGraph`, `Papers.arxiv_2101_02572.rootedJoin`,
  `Papers.arxiv_2101_02572.isTree_rootedJoin`,
  `Papers.arxiv_2101_02572.rootedJoinChildSectorsIso`: constructive rooted subtree joining
  `RootedTree(v, T₁, ..., Tₘ)` and its graph isomorphism with any rooted tree `(T, hT, v)`.

## Source correspondence

Formalizes Section 3 definitions (`x:section:s-direct-computation`, lines 537–553) of
Kenneth Levasseur, *"Pass the Buck" on a Rooted Tree*, `arXiv:2101.02572`
(`PassTheBuckRootedTree_source.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_02572

open Finset Matrix ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### 1. Restoration Function, Restoration Number, and Period -/

section ScopedInstances

/-- Scoped decidable adjacency on `SimpleGraph.optionTreeOfForest`. -/
scoped instance instDecidableRelOptionTreeOfForest {V : Type*} (F : SimpleGraph V)
    [DecidableRel F.Adj] (roots : Set V) [DecidablePred (· ∈ roots)] :
    DecidableRel (SimpleGraph.optionTreeOfForest F roots).Adj := fun a b ↦
  match a, b with
  | some u, some v => inferInstanceAs (Decidable (F.Adj u v))
  | none, some r => inferInstanceAs (Decidable (r ∈ roots))
  | some r, none => inferInstanceAs (Decidable (r ∈ roots))
  | none, none => isFalse (SimpleGraph.optionTreeOfForest_adj_none F roots)

end ScopedInstances

section RestorationDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

/-- The restoration function `R_T(w)` of `T` rooted at `r`: the number of chips deposited in
`w`'s absorbing vertex upon first return of the stochastic abacus to critical loading. -/
noncomputable def restorationFun (r w : V) : ℕ := T.abacusRestoration r w

/-- Definitional equation for `restorationFun`. -/
theorem restorationFun_def (r w : V) :
    restorationFun T r w = T.abacusRestoration r w := by rfl

/-- Pointwise evaluation of `restorationFun`. -/
@[simp, grind =]
theorem restorationFun_apply (r w : V) :
    restorationFun T r w = T.abacusRestoration r w := by rfl

/-- The restoration number `R(T)` of `T` rooted at `r`, equal to `R_T(r)`. -/
noncomputable def restorationNumber (r : V) : ℕ := T.abacusRestoration r r

/-- Definitional equation for `restorationNumber`. -/
theorem restorationNumber_def (r : V) :
    restorationNumber T r = T.abacusRestoration r r := by rfl

/-- `restorationNumber T r` coincides with the root value `restorationFun T r r`. -/
@[simp, grind =]
theorem restorationNumber_eq_restorationFun (r : V) :
    restorationNumber T r = restorationFun T r r := by rfl

/-- The period `P(T)` of a rooted tree `(T, r)`: the restoration number of the tree obtained by
attaching a new root `none` having `(T, r)` as its sole child subtree. -/
noncomputable def treePeriod (r : V) : ℕ :=
  restorationNumber (SimpleGraph.optionTreeOfForest T {r}) none

/-- Definitional equation for `treePeriod`. -/
theorem treePeriod_def (r : V) :
    treePeriod T r = restorationNumber (SimpleGraph.optionTreeOfForest T {r}) none := by rfl

/-- At the root `r`, `restorationFun T r r` is strictly positive. -/
theorem restorationFun_pos_root (r : V) : 0 < restorationFun T r r :=
  T.abacusRestoration_root_pos r

/-- The restoration number `restorationNumber T r` is strictly positive. -/
theorem restorationNumber_pos (r : V) : 0 < restorationNumber T r :=
  T.abacusRestoration_root_pos r

/-- The period `treePeriod T r` is strictly positive. -/
theorem treePeriod_pos (r : V) : 0 < treePeriod T r :=
  (SimpleGraph.optionTreeOfForest T {r}).abacusRestoration_root_pos none

/-- Note (`x:section:s-direct-computation`, line 553): in `T' = RootedTree(none; T)`, the
restoration value at `none` equals `P(T)`. -/
theorem restorationFun_optionTreeOfForest_none (r : V) :
    restorationFun (SimpleGraph.optionTreeOfForest T {r}) none none = treePeriod T r := by
  rfl

/-- Total restoration chip count over all vertices equals `T.restorationTotal r`. -/
theorem sum_restorationFun_eq_restorationTotal (r : V) :
    ∑ w : V, restorationFun T r w = T.restorationTotal r := by
  rw [T.restorationTotal_def]; rfl

/-- The total restoration chip count `∑ w, restorationFun T r w` is strictly positive. -/
theorem sum_restorationFun_pos (r : V) : 0 < ∑ w : V, restorationFun T r w := by
  rw [sum_restorationFun_eq_restorationTotal]; exact T.restorationTotal_pos r

/-- Upon first positive return to critical loading at step `T.restorationTotal r`, the
abacus sink at `w` holds `restorationFun T r w` chips (and `r` has fired `restorationNumber T r`
times). -/
theorem restorationFun_eq_abacusStepSinks (r w : V) :
    T.abacusStepSinks r (T.restorationTotal r) w = restorationFun T r w ∧
      T.abacusStepConfig r (T.restorationTotal r) = T.criticalLoading ∧
      ∀ k : ℕ, 0 < k → k < T.restorationTotal r →
        T.abacusStepConfig r k ≠ T.criticalLoading :=
  ⟨congrFun (T.abacusStepSinks_restorationTotal r) w, T.abacusStepConfig_restorationTotal r,
    fun _ hk0 hk ↦ T.abacusStepConfig_ne_criticalLoading_of_pos_of_lt r hk0 hk⟩

variable {T} in
/-- In any connected finite simple graph, every vertex has strictly positive restoration value
`0 < restorationFun T r w`. -/
theorem restorationFun_pos_of_connected (hconn : T.Connected) (r w : V) :
    0 < restorationFun T r w := by
  have step : ∀ {u v : V}, T.Adj u v → 0 < restorationFun T r u → 0 < restorationFun T r v := by
    intro u v huv hu
    by_cases hv : v = r
    · rw [hv]; exact restorationFun_pos_root T r
    · have hrow := congrFun (T.augLaplacian_mulVec_abacusRestoration r) v
      rw [T.augLaplacian_mulVec_apply, Pi.smul_apply, Pi.single_apply] at hrow
      simp only [hv, ↓reduceIte, smul_eq_mul, mul_zero] at hrow
      have humem : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr huv.symm
      have hle : (T.abacusRestoration r u : ℤ) ≤
          ∑ x ∈ T.neighborFinset v, (T.abacusRestoration r x : ℤ) :=
        Finset.single_le_sum (fun x _ ↦ Int.natCast_nonneg _) humem
      have hle_lhs : (0 : ℤ) < ((T.degree v : ℤ) + 1) * (T.abacusRestoration r v : ℤ) := by
        have hupos : (0 : ℤ) < (T.abacusRestoration r u : ℤ) := Int.natCast_pos.mpr hu
        omega
      rcases Nat.eq_zero_or_pos (T.abacusRestoration r v) with hv0 | hvpos
      · simp [hv0] at hle_lhs
      · exact hvpos
  obtain ⟨p⟩ := hconn r w
  suffices ∀ {a b : V}, T.Walk a b → 0 < restorationFun T r a → 0 < restorationFun T r b from
    this p (restorationFun_pos_root T r)
  intro a b q
  induction q with
  | nil => exact id
  | cons hadj _ ih => intro ha; exact ih (step hadj ha)

variable {T} in
/-- In a finite tree, `restorationFun T r w` is strictly positive at every vertex `w`. -/
theorem restorationFun_pos (hT : T.IsTree) (r w : V) : 0 < restorationFun T r w :=
  restorationFun_pos_of_connected hT.connected r w

/-- **Note (`x:section:s-direct-computation`, lines 545–548)**: the probability that vertex `w`
wins Pass the Buck starting from `r` equals `R_T(w) / ∑ u, R_T(u)`. -/
theorem passTheBuckWinProb_eq_restorationFun (r w : V) :
    T.passTheBuckWinProb r w =
      (restorationFun T r w : ℝ) / ∑ u : V, (restorationFun T r u : ℝ) := by
  rw [T.passTheBuckWinProb_eq_abacusRestoration r w, ← sum_restorationFun_eq_restorationTotal]
  push_cast; rfl

/-- Path-measure Markov-chain characterization of Pass-the-Buck winning probability in terms
of `restorationFun`. -/
theorem markovChainLaw_passTheBuck_eq_restorationFun [MeasurableSpace (V ⊕ V)]
    [MeasurableSingletonClass (V ⊕ V)] (r w : V) :
    TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac (Sum.inl r)) T.passTheBuckKernel
        {ω : ℕ → V ⊕ V | MeasureTheory.hittingAfter (fun k ω ↦ ω k) {Sum.inr w} 0 ω ≠ ⊤} =
      ENNReal.ofReal ((restorationFun T r w : ℝ) / ∑ u : V, (restorationFun T r u : ℝ)) := by
  rw [T.markovChainLaw_passTheBuck_hittingAfter_eq, passTheBuckWinProb_eq_restorationFun]

end RestorationDefs

section IsoTransfer

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {T : SimpleGraph V} {T' : SimpleGraph W} [DecidableRel T.Adj] [DecidableRel T'.Adj]

/-- Graph isomorphisms preserve `restorationFun`. -/
theorem restorationFun_comp_iso (e : T ≃g T') (r v : V) :
    restorationFun T' (e r) (e v) = restorationFun T r v := by
  have h := congrFun (e.abacusRestoration_comp r) v
  simpa only [Function.comp_apply, restorationFun_apply] using h

/-- Graph isomorphisms preserve `restorationNumber`. -/
theorem restorationNumber_comp_iso (e : T ≃g T') (r : V) :
    restorationNumber T' (e r) = restorationNumber T r :=
  restorationFun_comp_iso e r r

/-- Graph isomorphisms preserve `treePeriod`. -/
theorem treePeriod_comp_iso (e : T ≃g T') (r : V) :
    treePeriod T' (e r) = treePeriod T r := by
  let eOpt : SimpleGraph.optionTreeOfForest T {r} ≃g
      SimpleGraph.optionTreeOfForest T' {e r} :=
    { toFun := Option.map e
      invFun := Option.map e.symm
      left_inv := fun x ↦ by cases x <;> simp
      right_inv := fun x ↦ by cases x <;> simp
      map_rel_iff' := by
        rintro (_ | u) (_ | v)
        · simp
        · simp [SimpleGraph.optionTreeOfForest_adj_none_some, Set.mem_singleton_iff]
        · simp [SimpleGraph.optionTreeOfForest_adj_some_none, Set.mem_singleton_iff]
        · simp [SimpleGraph.optionTreeOfForest_adj_some, e.map_rel_iff] }
  rw [treePeriod_def, treePeriod_def]
  exact restorationNumber_comp_iso eOpt none

end IsoTransfer

/-! ### 2. Constructive Rooted-Subtree Joining and Child-Sector Decomposition -/

section DisjointForest

variable {ι : Type*} {W : ι → Type*} (F : ∀ i : ι, SimpleGraph (W i))

/-- Disjoint union simple graph of a family `F : ∀ i : ι, SimpleGraph (W i)` on `Σ i, W i`. -/
def disjointGraph : SimpleGraph (Σ i : ι, W i) where
  Adj p q := ∃ h : p.1 = q.1, (F q.1).Adj (h ▸ p.2) q.2
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h
    subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ ⟨_, hadj⟩
    exact (F i).loopless.irrefl u hadj⟩

/-- Definitional equation for `disjointGraph` adjacency. -/
theorem disjointGraph_adj_iff (p q : Σ i : ι, W i) :
    (disjointGraph F).Adj p q ↔ ∃ h : p.1 = q.1, (F q.1).Adj (h ▸ p.2) q.2 := by
  rfl

/-- Same-fiber characterization of `disjointGraph` adjacency. -/
@[simp, grind =]
theorem disjointGraph_adj_same (i : ι) (u v : W i) :
    (disjointGraph F).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (F i).Adj u v := by
  rw [disjointGraph_adj_iff]
  exact ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

/-- Distinct fibers have no edges in `disjointGraph F`. -/
theorem not_disjointGraph_adj_of_ne {p q : Σ i : ι, W i} (hne : p.1 ≠ q.1) :
    ¬ (disjointGraph F).Adj p q := fun ⟨h, _⟩ ↦ hne h

/-- Scoped decidable adjacency on `disjointGraph F`. -/
scoped instance instDecidableRelDisjointGraph [DecidableEq ι]
    [∀ i : ι, DecidableRel (F i).Adj] : DecidableRel (disjointGraph F).Adj := fun p q ↦
  if h : p.1 = q.1 then
    decidable_of_iff ((F q.1).Adj (h ▸ p.2) q.2)
      ⟨fun hadj ↦ (disjointGraph_adj_iff F p q).mpr ⟨h, hadj⟩,
       fun hadj ↦ by
         obtain ⟨h', hadj'⟩ := (disjointGraph_adj_iff F p q).mp hadj
         have hpi : h = h' := rfl
         rw [hpi]; exact hadj'⟩
  else isFalse fun hadj ↦ by
    obtain ⟨h', _⟩ := (disjointGraph_adj_iff F p q).mp hadj
    exact h h'

/-- Scoped decidable membership in the root-selection set of `disjointGraph F`. -/
scoped instance instDecidablePredRootSet (roots : ∀ i : ι, W i)
    [∀ i : ι, DecidableEq (W i)] :
    DecidablePred (· ∈ {p : Σ i : ι, W i | p.2 = roots p.1}) := fun p ↦
  inferInstanceAs (Decidable (p.2 = roots p.1))

private lemma walk_fst_eq {p q : Σ i : ι, W i} (w : (disjointGraph F).Walk p q) :
    p.1 = q.1 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

private lemma mem_support_fst_eq {p q : Σ i : ι, W i} (w : (disjointGraph F).Walk p q)
    {z : Σ i : ι, W i} (hz : z ∈ w.support) : z.1 = p.1 := by
  induction w with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
  | cons hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · rfl
    · exact (ih hrest).trans hadj.1.symm

private def fiberIso (i : ι) :
    F i ≃g (disjointGraph F).induce ({p : Σ j : ι, W j | p.1 = i} : Set _) where
  toFun u := ⟨⟨i, u⟩, rfl⟩
  invFun := fun ⟨⟨j, u⟩, hj⟩ ↦ hj ▸ u
  left_inv _ := rfl
  right_inv := fun ⟨⟨j, u⟩, hj⟩ ↦ by cases hj; rfl
  map_rel_iff' := by intro u v; exact disjointGraph_adj_same F i u v

private def fiberHom (i : ι) : F i →g disjointGraph F where
  toFun u := ⟨i, u⟩
  map_rel' h := (disjointGraph_adj_same F i _ _).mpr h

/-- If every `F i` is a tree and `roots i` selects a root in each fiber, then `disjointGraph F`
together with `{p | p.2 = roots p.1}` is a rooted forest. -/
theorem isRootedForest_disjointGraph (hF : ∀ i : ι, (F i).IsTree) (roots : ∀ i : ι, W i) :
    (disjointGraph F).IsRootedForest {p : Σ i : ι, W i | p.2 = roots p.1} := by
  refine ⟨fun ⟨i, u⟩ c hc ↦ ?_, fun comp ↦ ?_⟩
  · let S : Set (Σ j : ι, W j) := {p : Σ j : ι, W j | p.1 = i}
    let emb : (disjointGraph F).induce S ↪g disjointGraph F :=
      SimpleGraph.Embedding.induce (G := disjointGraph F) S
    have hc_ind : (c.induce S (fun z hz ↦ mem_support_fst_eq F c hz)).IsCycle := by
      rw [← Walk.isCycle_map_iff_of_injective (f := emb.toHom) emb.injective, Walk.map_induce]
      exact hc
    exact (hF i).isAcyclic _ (hc_ind.map (f := (fiberIso F i).symm.toHom)
      (RelIso.injective (fiberIso F i).symm))
  · obtain ⟨⟨i, v⟩, hrep⟩ := Quot.exists_rep comp
    have hreach : (disjointGraph F).Reachable ⟨i, roots i⟩ ⟨i, v⟩ :=
      ((hF i).connected (roots i) v).map (fiberHom F i)
    refine ⟨⟨i, roots i⟩, ⟨rfl, hrep ▸ ConnectedComponent.sound hreach⟩, fun q ⟨hq, hqcomp⟩ ↦ ?_⟩
    obtain ⟨w⟩ := ConnectedComponent.exact (hqcomp.trans hrep.symm)
    have hqi : q.1 = i := walk_fst_eq F w
    rcases q with ⟨j, u⟩
    dsimp only at hqi
    subst hqi
    have hqu : u = roots j := hq
    rw [hqu]

/-- Constructive rooted join `RootedTree(none, F₁, ..., Fₘ)` attaching a new root `none` to
`roots i` of each subtree `F i`. -/
def rootedJoin (roots : ∀ i : ι, W i) : SimpleGraph (Option (Σ i : ι, W i)) :=
  SimpleGraph.optionTreeOfForest (disjointGraph F) {p : Σ i : ι, W i | p.2 = roots p.1}

/-- Definitional equation for `rootedJoin`. -/
theorem rootedJoin_def (roots : ∀ i : ι, W i) :
    rootedJoin F roots =
      SimpleGraph.optionTreeOfForest (disjointGraph F) {p : Σ i : ι, W i | p.2 = roots p.1} :=
  by rfl

/-- Scoped decidable adjacency on `rootedJoin F roots`. -/
scoped instance instDecidableRelRootedJoin [DecidableEq ι] (roots : ∀ i : ι, W i)
    [∀ i : ι, DecidableEq (W i)] [∀ i : ι, DecidableRel (F i).Adj] :
    DecidableRel (rootedJoin F roots).Adj := by
  rw [rootedJoin_def]; infer_instance

@[simp, grind =]
theorem rootedJoin_adj_none_some (roots : ∀ i : ι, W i) (p : Σ i : ι, W i) :
    (rootedJoin F roots).Adj none (some p) ↔ p.2 = roots p.1 := by
  rfl

@[simp, grind =]
theorem rootedJoin_adj_some_none (roots : ∀ i : ι, W i) (p : Σ i : ι, W i) :
    (rootedJoin F roots).Adj (some p) none ↔ p.2 = roots p.1 := by
  rfl

@[simp, grind =]
theorem rootedJoin_adj_some_same (roots : ∀ i : ι, W i) (i : ι) (u v : W i) :
    (rootedJoin F roots).Adj (some ⟨i, u⟩) (some ⟨i, v⟩) ↔ (F i).Adj u v :=
  disjointGraph_adj_same F i u v

/-- Distinct-fiber vertices are not adjacent in `rootedJoin F roots`. -/
theorem not_rootedJoin_adj_some_of_ne (roots : ∀ i : ι, W i) {p q : Σ i : ι, W i}
    (hne : p.1 ≠ q.1) : ¬ (rootedJoin F roots).Adj (some p) (some q) :=
  not_disjointGraph_adj_of_ne F hne

/-- The virtual root `none` is not self-adjacent in `rootedJoin F roots`. -/
theorem rootedJoin_adj_none (roots : ∀ i : ι, W i) :
    ¬ (rootedJoin F roots).Adj none none :=
  SimpleGraph.optionTreeOfForest_adj_none _ _

/-- `rootedJoin F roots` is a tree whenever each component `F i` is a tree. -/
theorem isTree_rootedJoin (hF : ∀ i : ι, (F i).IsTree) (roots : ∀ i : ι, W i) :
    (rootedJoin F roots).IsTree :=
  SimpleGraph.isTree_optionTreeOfForest (isRootedForest_disjointGraph F hF roots)

end DisjointForest

section RootedJoinDegree

variable {ι : Type*} {W : ι → Type*} (F : ∀ i : ι, SimpleGraph (W i)) (roots : ∀ i : ι, W i)
variable [Fintype ι] [DecidableEq ι] [∀ i : ι, Fintype (W i)] [∀ i : ι, DecidableEq (W i)]
variable [∀ i : ι, DecidableRel (F i).Adj]

/-- The neighbor finset of the new root `none` in `rootedJoin F roots`. -/
theorem rootedJoin_neighborFinset_none :
    (rootedJoin F roots).neighborFinset none =
      (Finset.univ : Finset ι).image fun i ↦ some ⟨i, roots i⟩ := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
  cases x with
  | none =>
    simp only [reduceCtorEq, exists_false, iff_false]
    exact rootedJoin_adj_none F roots
  | some p =>
    rw [rootedJoin_adj_none_some]
    constructor
    · intro hp; refine ⟨p.1, ?_⟩; rcases p with ⟨i, u⟩; dsimp only at hp; rw [hp]
    · rintro ⟨i, hi⟩; have hp := Option.some.inj hi; subst hp; rfl

/-- The degree of the new root `none` in `rootedJoin F roots` equals `Fintype.card ι`. -/
theorem rootedJoin_degree_none :
    (rootedJoin F roots).degree none = Fintype.card ι := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, rootedJoin_neighborFinset_none,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Sigma.mk.inj_iff.mp (Option.some.inj h)).1,
    Finset.card_univ]

/-- The neighbor finset of a child root `some ⟨k, roots k⟩` in `rootedJoin F roots`. -/
theorem rootedJoin_neighborFinset_some_root (k : ι) :
    (rootedJoin F roots).neighborFinset (some ⟨k, roots k⟩) =
      insert none (((F k).neighborFinset (roots k)).image fun u ↦ some ⟨k, u⟩) := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
  cases x with
  | none => simp
  | some p =>
    rcases p with ⟨j, u⟩
    simp only [reduceCtorEq, Option.some.injEq, Sigma.mk.inj_iff, false_or]
    constructor
    · intro hadj
      by_cases hjk : k = j
      · subst hjk; rw [rootedJoin_adj_some_same] at hadj; exact ⟨u, hadj, rfl, HEq.rfl⟩
      · exact False.elim (not_rootedJoin_adj_some_of_ne F roots hjk hadj)
    · rintro ⟨v, hv, rfl, hveq⟩
      cases eq_of_heq hveq
      exact (rootedJoin_adj_some_same F roots k (roots k) v).mpr hv

/-- The degree of a child root `some ⟨k, roots k⟩` in `rootedJoin F roots` is
`(F k).degree (roots k) + 1`. -/
theorem rootedJoin_degree_some_root (k : ι) :
    (rootedJoin F roots).degree (some ⟨k, roots k⟩) = (F k).degree (roots k) + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, rootedJoin_neighborFinset_some_root,
    Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The neighbor finset of a non-root vertex `some ⟨k, w⟩` (`w ≠ roots k`) in
`rootedJoin F roots`. -/
theorem rootedJoin_neighborFinset_some_ne (k : ι) {w : W k} (hw : w ≠ roots k) :
    (rootedJoin F roots).neighborFinset (some ⟨k, w⟩) =
      ((F k).neighborFinset w).image fun u ↦ some ⟨k, u⟩ := by
  ext x
  simp only [mem_neighborFinset, Finset.mem_image]
  cases x with
  | none =>
    simp [hw]
  | some p =>
    rcases p with ⟨j, u⟩
    simp only [Option.some.injEq, Sigma.mk.inj_iff]
    constructor
    · intro hadj
      by_cases hjk : k = j
      · subst hjk; rw [rootedJoin_adj_some_same] at hadj; exact ⟨u, hadj, rfl, HEq.rfl⟩
      · exact False.elim (not_rootedJoin_adj_some_of_ne F roots hjk hadj)
    · rintro ⟨v, hv, rfl, hveq⟩
      cases eq_of_heq hveq
      exact (rootedJoin_adj_some_same F roots k w v).mpr hv

/-- The degree of a non-root vertex `some ⟨k, w⟩` (`w ≠ roots k`) in `rootedJoin F roots` is
`(F k).degree w`. -/
theorem rootedJoin_degree_some_ne (k : ι) {w : W k} (hw : w ≠ roots k) :
    (rootedJoin F roots).degree (some ⟨k, w⟩) = (F k).degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, rootedJoin_neighborFinset_some_ne F roots k hw,
    Finset.card_image_of_injective _ fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2,
    SimpleGraph.card_neighborFinset_eq_degree]

end RootedJoinDegree

section ChildSectorIso

private noncomputable def rootedJoinChildSectorsEquiv {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) (v : V) :
    Option (Σ c : hT.children v v, hT.sector v c.1) ≃ V where
  toFun := fun
    | none => v
    | some ⟨_, w⟩ => w.1
  invFun x := by
    classical
    exact if hx : x = v then none
      else some ((hT.sigmaChildrenSectorEquiv v v).symm
        ⟨x, hT.mem_sector_iff.mpr (hT.isAncestor_root v x), hx⟩)
  left_inv x := by
    classical
    cases x with
    | none => simp
    | some p =>
      rcases p with ⟨c, w⟩
      have hne : w.1 ≠ v := fun h ↦ hT.notMem_sector_of_isChild c.2 (by simpa [h] using w.2)
      simp only [hne, ↓reduceDIte]
      congr 1
      exact (hT.sigmaChildrenSectorEquiv v v).left_inv ⟨c, w⟩
  right_inv x := by
    classical
    by_cases hx : x = v <;> simp [hx]

/-- Canonical isomorphism between the constructive `rootedJoin` of the child sectors of `(T, v)`
and `T` itself, sending `none ↦ v` and `some ⟨c, w⟩ ↦ w.1`. -/
noncomputable def rootedJoinChildSectorsIso {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (v : V) :
    rootedJoin (fun c : hT.children v v ↦ T.induce (hT.sector v c.1))
        (fun c : hT.children v v ↦ ⟨c.1, hT.self_mem_sector v c.1⟩) ≃g T where
  toEquiv := rootedJoinChildSectorsEquiv T hT v
  map_rel_iff' := by
    rintro (_ | ⟨c₁, ⟨w₁, hw₁⟩⟩) (_ | ⟨c₂, ⟨w₂, hw₂⟩⟩)
    · simp [rootedJoinChildSectorsEquiv]
    · simp only [rootedJoinChildSectorsEquiv, Equiv.coe_fn_mk, rootedJoin_adj_none_some]
      constructor
      · intro hadj
        have hchild : hT.IsChild v v w₂ := ⟨hadj, hT.isAncestor_root v w₂⟩
        have hne : w₂ ≠ v := hadj.ne.symm
        obtain ⟨c, _, hcuniq⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := w₂)).mp
            ⟨hT.mem_sector_iff.mpr (hT.isAncestor_root v w₂), hne⟩
        have hc1 : c₂.1 = c := hcuniq c₂.1 ⟨c₂.2, hw₂⟩
        have hc2 : w₂ = c := hcuniq w₂ ⟨hchild, hT.self_mem_sector v w₂⟩
        exact Subtype.ext (hc2.trans hc1.symm)
      · intro hw
        have hw' : w₂ = c₂.1 := congrArg Subtype.val hw
        rw [hw']; exact c₂.2.adj
    · simp only [rootedJoinChildSectorsEquiv, Equiv.coe_fn_mk, rootedJoin_adj_some_none]
      constructor
      · intro hadj
        have hchild : hT.IsChild v v w₁ := ⟨hadj.symm, hT.isAncestor_root v w₁⟩
        have hne : w₁ ≠ v := hadj.ne
        obtain ⟨c, _, hcuniq⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := v) (u := v) (v := w₁)).mp
            ⟨hT.mem_sector_iff.mpr (hT.isAncestor_root v w₁), hne⟩
        have hc1 : c₁.1 = c := hcuniq c₁.1 ⟨c₁.2, hw₁⟩
        have hc2 : w₁ = c := hcuniq w₁ ⟨hchild, hT.self_mem_sector v w₁⟩
        exact Subtype.ext (hc2.trans hc1.symm)
      · intro hw
        have hw' : w₁ = c₁.1 := congrArg Subtype.val hw
        rw [hw']; exact c₁.2.adj.symm
    · simp only [rootedJoinChildSectorsEquiv, Equiv.coe_fn_mk, rootedJoin_def,
        SimpleGraph.optionTreeOfForest_adj_some, disjointGraph_adj_iff]
      constructor
      · intro hadj
        by_cases hceq : c₁ = c₂
        · exact ⟨hceq, by subst hceq; exact hadj⟩
        · exfalso
          have hne : c₁.1 ≠ c₂.1 := fun h ↦ hceq (Subtype.ext h)
          have hdisj := hT.disjoint_sector_of_isChild_ne c₁.2 c₂.2 hne
          rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hadj with h12 | h21
          · exact Set.disjoint_left.mp hdisj (hT.isAncestor_trans hw₁ h12.isAncestor) hw₂
          · exact Set.disjoint_left.mp hdisj hw₁ (hT.isAncestor_trans hw₂ h21.isAncestor)
      · rintro ⟨hceq, hadj⟩; cases hceq; exact hadj

@[simp]
theorem rootedJoinChildSectorsIso_none {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (v : V) :
    rootedJoinChildSectorsIso T hT v none = v := by
  rfl

@[simp]
theorem rootedJoinChildSectorsIso_some {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (v : V)
    (c : hT.children v v) (w : hT.sector v c.1) :
    rootedJoinChildSectorsIso T hT v (some ⟨c, w⟩) = w.1 := by
  rfl

/-- At the root `v` of a tree `T`, `hT.children v v` equals the neighbor set `T.neighborSet v`,
and `hT.childrenFinset v v = T.neighborFinset v`. -/
theorem childrenFinset_root_eq_neighborFinset {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (v : V) :
    hT.childrenFinset v v = T.neighborFinset v := by
  ext w
  simp [IsTree.mem_childrenFinset_iff, IsTree.isChild_def, mem_neighborFinset]

end ChildSectorIso

end Papers.arxiv_2101_02572
