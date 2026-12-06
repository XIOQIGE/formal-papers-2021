module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Alberto Ravagnani, "The
   Curious Case of the Diamond Network", arXiv:2107.02144 (v1),
   https://arxiv.org/abs/2107.02144. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02144.Preliminaries

import Mathlib.Data.Fintype.Pi

/-!
# The Singleton Cut-Set Bound and Non-Antichain Erratum

This module formalizes Theorem II.8 (``, the Singleton Cut-Set Bound) from Section II
of Allison Beemer and Alberto Ravagnani, *"The Curious Case of the Diamond Network"*
(`arXiv:2107.02144v1`), together with an explicit counterexample showing that the pairwise
incomparability (antichain) condition on edge-cuts from Ravagnani–Kschischang (2018) is strictly
required.

## Main declarations

- `Papers.arxiv_2107_02144.singletonCutValue`: the Singleton cut value
  `|E' \ U| + max(0, |E' ∩ U| - 2t)`.
- `Papers.arxiv_2107_02144.IsDisconnectingEdgeSet`,
  `Papers.arxiv_2107_02144.IsEdgeCut`,
  `Papers.arxiv_2107_02144.isEdgeCut_of_isForwardCut`: disconnecting edge sets and antichain
  edge-cuts under `edgePrecedes`.
- `Papers.arxiv_2107_02144.card_le_pow_singletonCutValue_of_isEdgeCut`,
  `Papers.arxiv_2107_02144.oneShotCapacity_le_singletonCutValue_of_isEdgeCut`: Theorem II.8
  (``), proved directly via `AdversarialNetwork.evalEdgeOut` and well-founded
  acyclic edge induction without vertex-level order assumptions.
- `Papers.arxiv_2107_02144.counterexampleNetwork`,
  `Papers.arxiv_2107_02144.counterexampleNetwork_isSingleSource`,
  `Papers.arxiv_2107_02144.counterexampleAdversary`,
  `Papers.arxiv_2107_02144.counterexampleCut`,
  `Papers.arxiv_2107_02144.counterexampleCut_isDisconnecting`,
  `Papers.arxiv_2107_02144.counterexampleCut_minimal`,
  `Papers.arxiv_2107_02144.nonAntichainCounterexample_capacity_gt_cutValue`:
  4-vertex, 8-edge network satisfying Definition II.1 (A)–(F) where an inclusion-minimal
  non-antichain disconnecting edge set has Singleton cut value `1` while the one-shot capacity over
  `Bool × Bool` (`|A| = 4`) is at least `3 / 2`.

## Source correspondence

- Section II (``, `BR.tex` lines 301–309): Theorem II.8 (``).
-/

public section

namespace Papers.arxiv_2107_02144

open InformationTheory DirectedMultigraph

/-! ### Singleton cut values, disconnecting edge sets, and antichain edge-cuts -/

/-- The Singleton cut value `|E' \ U| + max(0, |E' ∩ U| - 2t)` of `E'` under `adv = (U, t)`. -/
def singletonCutValue {E : Type*} [DecidableEq E] (adv : RestrictedAdversary E)
    (E' : Finset E) : ℕ :=
  (E' \ adv.vulnerable).card + ((E' ∩ adv.vulnerable).card - 2 * adv.budget)

@[grind =] theorem singletonCutValue_def {E : Type*} [DecidableEq E]
    (adv : RestrictedAdversary E) (E' : Finset E) :
    singletonCutValue adv E' =
      (E' \ adv.vulnerable).card + ((E' ∩ adv.vulnerable).card - 2 * adv.budget) := by rfl

/-- `singletonCutValue adv` is monotone with respect to edge-set inclusion `E₁ ⊆ E₂`. -/
theorem singletonCutValue_mono {E : Type*} [DecidableEq E] {adv : RestrictedAdversary E}
    {E₁ E₂ : Finset E} (h : E₁ ⊆ E₂) :
    singletonCutValue adv E₁ ≤ singletonCutValue adv E₂ := by
  have h₁ : (E₁ \ adv.vulnerable).card ≤ (E₂ \ adv.vulnerable).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff h Finset.Subset.rfl)
  have h₂ : (E₁ ∩ adv.vulnerable).card ≤ (E₂ ∩ adv.vulnerable).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right h)
  rw [singletonCutValue_def, singletonCutValue_def]
  omega

/-- An edge subset `E' ⊆ E` is a disconnecting edge set between `N.source` and `t` if no
directed walk from `N.source` to `t` avoids `E'`. -/
def IsDisconnectingEdgeSet {V E : Type*} (N : AdversarialNetwork V E)
    (t : V) (E' : Finset E) : Prop :=
  ¬ N.graph.ReachesAvoiding (E' : Set E) N.source t

@[simp, grind =] theorem isDisconnectingEdgeSet_def {V E : Type*}
    (N : AdversarialNetwork V E) (t : V) (E' : Finset E) :
    IsDisconnectingEdgeSet N t E' ↔ ¬ N.graph.ReachesAvoiding (E' : Set E) N.source t := Iff.rfl

theorem isDisconnectingEdgeSet_iff_forall_walk {V E : Type*} [Fintype E]
    (N : AdversarialNetwork V E) (t : V) (E' : Finset E) :
    IsDisconnectingEdgeSet N t E' ↔
      ∀ p : N.graph.DirectedWalk Finset.univ N.source t, ∃ e ∈ E', e ∈ walkEdges p := by
  rw [isDisconnectingEdgeSet_def, reachesAvoiding_iff_exists_walk]
  push Not
  exact ⟨fun h p ↦ by obtain ⟨e, hp, he⟩ := h p; exact ⟨e, he, hp⟩,
    fun h p ↦ by obtain ⟨e, he, hp⟩ := h p; exact ⟨e, hp, he⟩⟩

/-- An edge subset `E' ⊆ E` is an edge-cut between `N.source` and `t` if removing `E'`
separates `N.source` from `t` and `E'` is an antichain under edge precedence `e₁ ≼ e₂`. -/
def IsEdgeCut {V E : Type*} [Fintype E] (N : AdversarialNetwork V E) (t : V)
    (E' : Finset E) : Prop :=
  IsDisconnectingEdgeSet N t E' ∧ ∀ e₁ ∈ E', ∀ e₂ ∈ E', edgePrecedes N e₁ e₂ → e₁ = e₂

@[simp, grind =] theorem isEdgeCut_def {V E : Type*} [Fintype E]
    (N : AdversarialNetwork V E) (t : V) (E' : Finset E) :
    IsEdgeCut N t E' ↔
      IsDisconnectingEdgeSet N t E' ∧
        ∀ e₁ ∈ E', ∀ e₂ ∈ E', edgePrecedes N e₁ e₂ → e₁ = e₂ := Iff.rfl

/-- Every forward vertex cut `∂⁺W` separating `N.source` from `t` is an antichain edge-cut
`IsEdgeCut N t (N.graph.forwardCutEdges W)`. -/
theorem isEdgeCut_of_isForwardCut {V E : Type*} [Fintype E] [DecidableEq V]
    {N : AdversarialNetwork V E} {t : V} {W : Finset V}
    (hW : N.graph.IsForwardCut N.source t W) :
    IsEdgeCut N t (N.graph.forwardCutEdges W) := by
  rw [isForwardCut_iff] at hW
  refine ⟨?_, ?_⟩
  · intro hreach
    have hstay : ∀ {v : V}, N.graph.ReachesAvoiding (N.graph.forwardCutEdges W : Set E)
        N.source v → v ∈ W := by
      intro v hv
      rw [reachesAvoiding_def] at hv
      induction hv with
      | refl => exact hW.1
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨e, he, hsx, hty⟩
        rw [← hty]
        by_contra hyW
        exact he (Finset.mem_coe.mpr
          ((N.graph.mem_forwardCutEdges W e).mpr ⟨hsx.symm ▸ ih, hyW⟩))
    exact hW.2.1 (hstay hreach)
  · intro e₁ he₁ e₂ he₂ hprec
    rw [edgePrecedes_def] at hprec
    rcases hprec with rfl | hr
    · rfl
    · exfalso
      have htgt₁ : N.graph.tgt e₁ ∉ W := ((N.graph.mem_forwardCutEdges W e₁).mp he₁).2
      have hsrc₂ : N.graph.src e₂ ∈ W := ((N.graph.mem_forwardCutEdges W e₂).mp he₂).1
      have hback : ∀ {u v : V}, N.graph.ReachesIn Finset.univ u v → v ∈ W → u ∈ W := by
        intro u v huv hv
        rw [reachesIn_def] at huv
        induction huv with
        | refl => exact hv
        | @tail a b _ hab ih =>
          rcases hab with ⟨e, _, hsa, htb⟩
          exact ih (hsa ▸ hW.2.2 e (htb ▸ hv))
      exact htgt₁ (hback hr hsrc₂)

/-! ### Theorem II.8: The Singleton Cut-Set Bound on antichain edge-cuts -/

private theorem walkEdges_append {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E} :
    ∀ {u v w : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w),
      walkEdges (p.append q) = walkEdges p ++ walkEdges q
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons _ _ _ _ p, q => by simp [DirectedWalk.append, walkEdges_append p q]

private theorem evalEdgeOut_eq_of_eq_on_disconnecting {V E A : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty A]
    (N : AdversarialNetwork V E) (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    {E' : Finset E} (x₁ x₂ : N.graph.outEdges N.source → A)
    {err₁ err₂ : E → Option A} (hc₁ : ∀ e, e ∉ E' → err₁ e = none)
    (hc₂ : ∀ e, e ∉ E' → err₂ e = none)
    (heq : ∀ e' ∈ E',
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x₁ err₁ e' =
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x₂ err₂ e') :
    ∀ e : E,
      (∀ p : N.graph.DirectedWalk Finset.univ N.source (N.graph.src e),
        ∃ e' ∈ E', e' ∈ walkEdges p ++ [e]) →
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x₁ err₁ e =
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x₂ err₂ e := by
  intro e
  induction e using hacyc.edgeStep_wf.induction with
  | h e ih =>
    intro hP
    by_cases he' : e ∈ E'
    · exact heq e he'
    · have hsrc : N.graph.src e ≠ N.source := by
        intro hs
        have hP' : ∀ p : N.graph.DirectedWalk Finset.univ N.source N.source,
            ∃ e' ∈ E', e' ∈ walkEdges p ++ [e] := hs ▸ hP
        rcases hP' (.nil N.source) with ⟨e', he'E, he'Mem⟩
        rw [walkEdges_nil, List.nil_append, List.mem_singleton] at he'Mem
        exact he' (he'Mem ▸ he'E)
      have hnotU : e ∉ N.graph.outEdges N.source := by
        rw [N.graph.mem_outEdges]; exact hsrc
      rw [N.evalEdgeOut_none A hacyc F _ x₁ err₁ (hc₁ e he'),
        N.evalEdgeOut_none A hacyc F _ x₂ err₂ (hc₂ e he')]
      by_cases hv : N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals
      · rw [N.evalEdgeIn_intermediate A hacyc F _ x₁ err₁ hnotU hv.1 hv.2,
          N.evalEdgeIn_intermediate A hacyc F _ x₂ err₂ hnotU hv.1 hv.2]
        refine congrArg (fun g ↦ F (N.graph.src e) hv.1 hv.2 g
          ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩) (funext fun e_in ↦ ?_)
        have hstep : N.graph.tgt e_in.1 = N.graph.src e :=
          (N.graph.mem_inEdges (N.graph.src e) e_in.1).mp e_in.2
        refine ih e_in.1 hstep fun p ↦ ?_
        rcases hP (p.append (.cons e_in.1 (Finset.mem_univ _) rfl hstep (.nil _))) with
          ⟨e', he'E, he'Mem⟩
        have hwalk : walkEdges (p.append (.cons e_in.1 (Finset.mem_univ _) rfl hstep (.nil _))) =
            walkEdges p ++ [e_in.1] := walkEdges_append p _
        rw [hwalk, List.append_assoc, List.singleton_append, List.mem_append] at he'Mem
        rcases he'Mem with h₁ | h₂
        · exact ⟨e', he'E, List.mem_append_left _ h₁⟩
        · rcases List.mem_cons.mp h₂ with rfl | h₃
          · exact ⟨e_in.1, he'E, List.mem_append_right _ (List.mem_singleton_self _)⟩
          · rw [List.mem_singleton] at h₃
            exact (he' (h₃ ▸ he'E)).elim
      · rw [N.evalEdgeIn_nonintermediate A hacyc F _ x₁ err₁ hnotU hv,
          N.evalEdgeIn_nonintermediate A hacyc F _ x₂ err₂ hnotU hv]

private theorem evalEdgeOut_eq_on_antichain {V E A : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty A]
    (N : AdversarialNetwork V E) (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    {E' : Finset E} (hanti : ∀ e₁ ∈ E', ∀ e₂ ∈ E', edgePrecedes N e₁ e₂ → e₁ = e₂)
    (x : N.graph.outEdges N.source → A) {err : E → Option A} (herr : ∀ e, e ∉ E' → err e = none)
    {e' : E} (he' : e' ∈ E') :
    N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x err e' =
      match err e' with
      | some a => a
      | none => N.evalEdgeIn A hacyc F (N.graph.outEdges N.source) x (fun _ ↦ none) e' := by
  have hbefore : ∀ e : E, N.graph.ReachesIn Finset.univ (N.graph.tgt e) (N.graph.src e') →
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x err e =
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x (fun _ ↦ none) e := by
    intro e
    induction e using hacyc.edgeStep_wf.induction with
    | h e ih =>
      intro hr
      have hne : e ≠ e' := ne_of_reachesIn_tgt_src hacyc hr
      have he_notE' : e ∉ E' := fun heE ↦
        hne (hanti e heE e' he' ((edgePrecedes_def N e e').mpr (Or.inr hr)))
      rw [N.evalEdgeOut_none A hacyc F _ x err (herr e he_notE'),
        N.evalEdgeOut_none A hacyc F _ x (fun _ ↦ none) rfl]
      by_cases heU : e ∈ N.graph.outEdges N.source
      · rw [N.evalEdgeIn_mem A hacyc F _ x err heU,
          N.evalEdgeIn_mem A hacyc F _ x (fun _ ↦ none) heU]
      · by_cases hv : N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals
        · rw [N.evalEdgeIn_intermediate A hacyc F _ x err heU hv.1 hv.2,
            N.evalEdgeIn_intermediate A hacyc F _ x (fun _ ↦ none) heU hv.1 hv.2]
          refine congrArg (fun g ↦ F (N.graph.src e) hv.1 hv.2 g
            ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩) (funext fun e_in ↦ ?_)
          have hstep : N.graph.tgt e_in.1 = N.graph.src e :=
            (N.graph.mem_inEdges (N.graph.src e) e_in.1).mp e_in.2
          have hr_in : N.graph.ReachesIn Finset.univ (N.graph.tgt e_in.1) (N.graph.src e') := by
            rw [hstep]
            exact (ReachesIn.single (Finset.mem_univ e)).trans hr
          exact ih e_in.1 hstep hr_in
        · rw [N.evalEdgeIn_nonintermediate A hacyc F _ x err heU hv,
            N.evalEdgeIn_nonintermediate A hacyc F _ x (fun _ ↦ none) heU hv]
  cases hc : err e' with
  | some a => exact N.evalEdgeOut_some A hacyc F _ x err hc
  | none =>
    rw [N.evalEdgeOut_none A hacyc F _ x err hc]
    by_cases heU : e' ∈ N.graph.outEdges N.source
    · rw [N.evalEdgeIn_mem A hacyc F _ x err heU,
        N.evalEdgeIn_mem A hacyc F _ x (fun _ ↦ none) heU]
    · by_cases hv : N.graph.src e' ≠ N.source ∧ N.graph.src e' ∉ N.terminals
      · rw [N.evalEdgeIn_intermediate A hacyc F _ x err heU hv.1 hv.2,
          N.evalEdgeIn_intermediate A hacyc F _ x (fun _ ↦ none) heU hv.1 hv.2]
        refine congrArg (fun g ↦ F (N.graph.src e') hv.1 hv.2 g
          ⟨e', (N.graph.mem_outEdges (N.graph.src e') e').mpr rfl⟩) (funext fun e_in ↦ ?_)
        have hstep : N.graph.tgt e_in.1 = N.graph.src e' :=
          (N.graph.mem_inEdges (N.graph.src e') e_in.1).mp e_in.2
        have hr_in : N.graph.ReachesIn Finset.univ (N.graph.tgt e_in.1) (N.graph.src e') := by
          rw [hstep]
        exact hbefore e_in.1 hr_in
      · rw [N.evalEdgeIn_nonintermediate A hacyc F _ x err heU hv,
          N.evalEdgeIn_nonintermediate A hacyc F _ x (fun _ ↦ none) heU hv]

/-- **The Singleton Cut-Set Bound (Cardinality Form)** (Theorem II.8, ``):
for every finite alphabet `A`, terminal `t ∈ N.terminals`, and antichain edge-cut `E'` between
`N.source` and `t`, every unambiguous outer code `C` for `(N, adv, F)` satisfies
`|C| ≤ |A|^{|E' \ U| + max(0, |E' ∩ U| - 2t)}`. -/
theorem card_le_pow_singletonCutValue_of_isEdgeCut {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic)
    {t : V} (ht : t ∈ N.terminals) {E' : Finset E} (hcut : IsEdgeCut N t E')
    {F : N.NetworkCode A} {C : Finset (N.graph.outEdges N.source → A)}
    (hC : N.IsUnambiguousCode adv A hacyc F (C : Set _)) :
    C.card ≤ (Fintype.card A) ^ (singletonCutValue adv E') := by
  classical
  let sig : (N.graph.outEdges N.source → A) → E → A :=
    fun x e ↦ N.evalEdgeIn A hacyc F (N.graph.outEdges N.source) x (fun _ ↦ none) e
  let W₁ : Finset E := E' \ adv.vulnerable
  have hsub_len : (E' ∩ adv.vulnerable).card - 2 * adv.budget ≤
      (E' ∩ adv.vulnerable).card := Nat.sub_le _ _
  rcases Finset.exists_subset_card_eq hsub_len with ⟨W₂, hW₂_sub, hW₂_card⟩
  let W : Finset E := W₁ ∪ W₂
  have hdisj_W : Disjoint W₁ W₂ := by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    exact (Finset.mem_sdiff.mp he₁).2 (Finset.mem_inter.mp (hW₂_sub he₂)).2
  have hW_card : W.card = singletonCutValue adv E' := by
    rw [Finset.card_union_of_disjoint hdisj_W, hW₂_card, singletonCutValue_def]
  let proj : C → (W → A) := fun x e ↦ sig x.1 e.1
  have hinj : Function.Injective proj := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hproj
    ext1; by_contra hne
    have hagree_W : ∀ e ∈ W, sig x₁ e = sig x₂ e := fun e he ↦ congr_fun hproj ⟨e, he⟩
    let Δ : Finset E := (E' ∩ adv.vulnerable).filter (fun e ↦ sig x₁ e ≠ sig x₂ e)
    have hΔ_sub : Δ ⊆ (E' ∩ adv.vulnerable) \ W₂ := by
      intro e he; rw [Finset.mem_filter] at he
      exact Finset.mem_sdiff.mpr
        ⟨he.1, fun heW₂ ↦ he.2 (hagree_W e (Finset.mem_union_right W₁ heW₂))⟩
    have hΔ_card : Δ.card ≤ 2 * adv.budget := by
      calc Δ.card
        _ ≤ ((E' ∩ adv.vulnerable) \ W₂).card := Finset.card_le_card hΔ_sub
        _ = (E' ∩ adv.vulnerable).card - W₂.card := Finset.card_sdiff_of_subset hW₂_sub
        _ = (E' ∩ adv.vulnerable).card -
              ((E' ∩ adv.vulnerable).card - 2 * adv.budget) := by rw [hW₂_card]
        _ ≤ 2 * adv.budget := by omega
    rcases Finset.exists_subset_card_eq (Nat.min_le_left Δ.card adv.budget) with
      ⟨corrupted₁, hc₁_sub, hc₁_card⟩
    let corrupted₂ : Finset E := Δ \ corrupted₁
    let err₁ : E → Option A := fun e ↦ if e ∈ corrupted₁ then some (sig x₂ e) else none
    let err₂ : E → Option A := fun e ↦ if e ∈ corrupted₂ then some (sig x₁ e) else none
    have hc₁_adm : adv.IsAdmissible err₁ := by
      rw [RestrictedAdversary.isAdmissible_iff_filter]
      have hsupp : (Finset.univ.filter fun e ↦ (err₁ e).isSome) ⊆ corrupted₁ := by
        intro e he
        by_contra hnot
        have hs := (Finset.mem_filter.mp he).2
        simp [err₁, hnot] at hs
      refine ⟨fun e he ↦ ?_, (Finset.card_le_card hsupp).trans (by omega)⟩
      exact (Finset.mem_inter.mp (Finset.mem_filter.mp (hc₁_sub (hsupp he))).1).2
    have hc₂_adm : adv.IsAdmissible err₂ := by
      rw [RestrictedAdversary.isAdmissible_iff_filter]
      have hsupp : (Finset.univ.filter fun e ↦ (err₂ e).isSome) ⊆ corrupted₂ := by
        intro e he
        by_contra hnot
        have hs := (Finset.mem_filter.mp he).2
        simp [err₂, hnot] at hs
      have hcard₂ : corrupted₂.card = Δ.card - corrupted₁.card :=
        Finset.card_sdiff_of_subset hc₁_sub
      refine ⟨fun e he ↦ ?_, (Finset.card_le_card hsupp).trans (by omega)⟩
      exact (Finset.mem_inter.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (hsupp he)).1).1).2
    have hc₁_E' : ∀ e, e ∉ E' → err₁ e = none := fun e he ↦ by
      have hnc : e ∉ corrupted₁ := fun hc ↦
        he (Finset.mem_inter.mp (Finset.mem_filter.mp (hc₁_sub hc)).1).1
      simp [err₁, hnc]
    have hc₂_E' : ∀ e, e ∉ E' → err₂ e = none := fun e he ↦ by
      have hnc : e ∉ corrupted₂ := fun hc ↦
        he (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).1).1
      simp [err₂, hnc]
    have htrans_eq :
        (fun e' : N.graph.inEdges t ↦
          N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x₁ err₁ e'.1) =
        (fun e' : N.graph.inEdges t ↦
          N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x₂ err₂ e'.1) := by
      ext ⟨e', he'⟩
      refine evalEdgeOut_eq_of_eq_on_disconnecting N hacyc F x₁ x₂ hc₁_E' hc₂_E' (fun e heE' ↦ ?_)
        e' fun p ↦ ?_
      · rw [evalEdgeOut_eq_on_antichain N hacyc F hcut.2 x₁ hc₁_E' heE',
          evalEdgeOut_eq_on_antichain N hacyc F hcut.2 x₂ hc₂_E' heE']
        by_cases h1 : e ∈ corrupted₁
        · have h2 : e ∉ corrupted₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 h1
          simp [sig, err₁, err₂, h1, h2]
        · by_cases h2 : e ∈ corrupted₂
          · simp [sig, err₁, err₂, h1, h2]
          · simp only [err₁, err₂, h1, h2, ↓reduceIte]
            have hnotΔ : e ∉ Δ := fun hΔ ↦ h2 (Finset.mem_sdiff.mpr ⟨hΔ, h1⟩)
            by_cases hvul : e ∈ adv.vulnerable
            · by_contra hne_sig
              exact hnotΔ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨heE', hvul⟩, hne_sig⟩)
            · exact hagree_W e (Finset.mem_union_left W₂ (Finset.mem_sdiff.mpr ⟨heE', hvul⟩))
      · have hdst : N.graph.tgt e' = t := (N.graph.mem_inEdges t e').mp he'
        have hwalk := (isDisconnectingEdgeSet_iff_forall_walk N t E').mp hcut.1
          (p.append (.cons e' (Finset.mem_univ _) rfl hdst (.nil _)))
        have hw : walkEdges (p.append (.cons e' (Finset.mem_univ _) rfl hdst (.nil _))) =
            walkEdges p ++ [e'] := walkEdges_append p _
        rwa [hw] at hwalk
    have hdisj := (AdversarialNetwork.isUnambiguousCode_iff N adv A hacyc F (C : Set _)).mp hC t ht
    rw [AdversarialChannel.isUnambiguous_iff] at hdisj
    have hd := hdisj x₁ hx₁ x₂ hx₂ hne
    rw [Set.disjoint_left] at hd
    exact hd
      ((N.mem_transferChannel_iff adv A hacyc F _ _ _ _).mpr ⟨err₁, hc₁_adm, rfl⟩)
      ((N.mem_transferChannel_iff adv A hacyc F _ _ _ _).mpr ⟨err₂, hc₂_adm, htrans_eq⟩)
  calc C.card
    _ = Fintype.card C := (Fintype.card_coe C).symm
    _ ≤ Fintype.card (W → A) := Fintype.card_le_of_injective proj hinj
    _ = (Fintype.card A) ^ W.card := by rw [Fintype.card_fun, Fintype.card_coe]
    _ = (Fintype.card A) ^ (singletonCutValue adv E') := by rw [hW_card]

/-- **The Singleton Cut-Set Bound** (Theorem II.8, ``):
for any finite alphabet `A` with `|A| ≥ 2`, any terminal `t ∈ N.terminals`, and any antichain
edge-cut `E'` between `N.source` and `t`,
`C₁(N, adv) ≤ |E' \ U| + max(0, |E' ∩ U| - 2t)`. -/
theorem oneShotCapacity_le_singletonCutValue_of_isEdgeCut {V E : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (hA : 2 ≤ Fintype.card A)
    {t : V} (ht : t ∈ N.terminals) {E' : Finset E} (hcut : IsEdgeCut N t E') :
    N.oneShotCapacity adv A hacyc ≤ (singletonCutValue adv E' : ℝ) := by
  obtain ⟨_, C, hne, hcard, hC⟩ :=
    N.exists_isUnambiguousCode_card_eq_maxCodeCard adv A hacyc
  rw [N.oneShotCapacity_def, ← hcard]
  have hcard_le : (C.card : ℝ) ≤ (Fintype.card A : ℝ) ^ (singletonCutValue adv E') := by
    exact_mod_cast card_le_pow_singletonCutValue_of_isEdgeCut N adv A hacyc ht hcut hC
  have hb : (1 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  calc Real.logb (Fintype.card A) C.card
    _ ≤ Real.logb (Fintype.card A) ((Fintype.card A : ℝ) ^ (singletonCutValue adv E')) :=
        Real.logb_le_logb_of_le hb hpos hcard_le
    _ = (singletonCutValue adv E' : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one]

/-! ### Counterexample to Theorem II.8 without the antichain condition on `E'` -/

/-- Source vertex map for the 4-vertex, 8-edge non-antichain counterexample network. -/
def counterexampleSrc : Fin 8 → Node4
  | 0 => .S | 1 => .S | 2 => .S | 3 => .V1 | 4 => .V1 | 5 => .V1 | 6 => .V2 | 7 => .V2

/-- Destination vertex map for the 4-vertex, 8-edge non-antichain counterexample network. -/
def counterexampleDst : Fin 8 → Node4
  | 0 => .V1 | 1 => .V2 | 2 => .V2 | 3 => .V2 | 4 => .T | 5 => .T | 6 => .T | 7 => .T

/-- The 4-vertex, 8-edge communication network witnessing that the antichain condition in
`IsEdgeCut` cannot be omitted from the Singleton Cut-Set Bound (`BR.tex` lines 301–309). -/
def counterexampleNetwork : AdversarialNetwork Node4 (Fin 8) where
  graph := ⟨counterexampleSrc, counterexampleDst⟩
  source := .S
  terminals := {.T}

theorem counterexampleNetwork_isAcyclic : counterexampleNetwork.graph.IsAcyclic :=
  isAcyclic_of_level Node4.level (by decide)

theorem counterexampleNetwork_isSingleSource : IsSingleSourceNetwork counterexampleNetwork := by
  rw [isSingleSourceNetwork_def]
  refine ⟨counterexampleNetwork_isAcyclic, ⟨.T, by decide⟩, by decide, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_singleton.mp ht with rfl
    exact (ReachesIn.single (Finset.mem_univ (0 : Fin 8))).trans
      (ReachesIn.single (Finset.mem_univ (4 : Fin 8)))
  · intro v hvS hvT
    cases v with
    | S => exact (hvS rfl).elim
    | V1 => exact ⟨ReachesIn.single (Finset.mem_univ (0 : Fin 8)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (4 : Fin 8))⟩⟩
    | V2 => exact ⟨ReachesIn.single (Finset.mem_univ (1 : Fin 8)),
        ⟨.T, by decide, ReachesIn.single (Finset.mem_univ (6 : Fin 8))⟩⟩
    | T => exact (hvT (by decide)).elim

/-- Adversary for the counterexample network, capable of corrupting at most `1` edge from
`{0, 6}`. -/
def counterexampleAdversary : RestrictedAdversary (Fin 8) :=
  { vulnerable := {0, 6}, budget := 1 }

/-- Inclusion-minimal disconnecting edge set `E' = {0, 6, 7}` (`{S → V₁} ∪ {V₂ → T}`). -/
def counterexampleCut : Finset (Fin 8) := {0, 6, 7}

private theorem ce_src_eq_V2 (e : Fin 8) (h : counterexampleSrc e = .V2) : e = 6 ∨ e = 7 := by
  revert e h; decide

private theorem ce_src_eq_S (e : Fin 8) (h : counterexampleSrc e = .S) :
    e = 0 ∨ e = 1 ∨ e = 2 := by
  revert e h; decide

private theorem ce_mem_cut (e : Fin 8) (h : e ∈ counterexampleCut) : e = 0 ∨ e = 6 ∨ e = 7 := by
  revert e h; decide

/-- `counterexampleCut = {0, 6, 7}` disconnects `S` from `T` in `counterexampleNetwork`. -/
theorem counterexampleCut_isDisconnecting :
    IsDisconnectingEdgeSet counterexampleNetwork .T counterexampleCut := by
  rw [isDisconnectingEdgeSet_iff_forall_walk]
  have hFromV2 : ∀ p : counterexampleNetwork.graph.DirectedWalk Finset.univ .V2 .T,
      ∃ e ∈ counterexampleCut, e ∈ walkEdges p := by
    intro p
    cases p with
    | cons e _ hs _ _ =>
      rcases ce_src_eq_V2 e hs with rfl | rfl
      · exact ⟨6, by decide, List.mem_cons_self⟩
      · exact ⟨7, by decide, List.mem_cons_self⟩
  intro p
  cases p with
  | cons e _ hs ht q =>
    rcases ce_src_eq_S e hs with rfl | rfl | rfl
    · exact ⟨0, by decide, List.mem_cons_self⟩
    · subst ht
      rcases hFromV2 q with ⟨e', he'Cut, he'Mem⟩
      exact ⟨e', he'Cut, List.mem_cons_of_mem 1 he'Mem⟩
    · subst ht
      rcases hFromV2 q with ⟨e', he'Cut, he'Mem⟩
      exact ⟨e', he'Cut, List.mem_cons_of_mem 2 he'Mem⟩

/-- `counterexampleCut = {0, 6, 7}` is an inclusion-minimal disconnecting edge set between `S` and
`T`: no proper subset `E'' ⊂ counterexampleCut` disconnects `S` from `T`. -/
theorem counterexampleCut_minimal (E'' : Finset (Fin 8)) (hss : E'' ⊂ counterexampleCut) :
    ¬ IsDisconnectingEdgeSet counterexampleNetwork .T E'' := by
  rcases Finset.exists_of_ssubset hss with ⟨e, heCut, heNot⟩
  rw [isDisconnectingEdgeSet_iff_forall_walk]
  push Not
  rcases ce_mem_cut e heCut with rfl | rfl | rfl
  · refine ⟨.cons 0 (Finset.mem_univ _) rfl rfl
      (.cons 4 (Finset.mem_univ _) rfl rfl (.nil Node4.T)), fun e' he'E he'Mem ↦ ?_⟩
    change e' ∈ [0, 4] at he'Mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'Mem
    rcases he'Mem with rfl | rfl
    · exact heNot he'E
    · have : (4 : Fin 8) ∈ counterexampleCut := hss.1 he'E; revert this; decide
  · refine ⟨.cons 1 (Finset.mem_univ _) rfl rfl
      (.cons 6 (Finset.mem_univ _) rfl rfl (.nil Node4.T)), fun e' he'E he'Mem ↦ ?_⟩
    change e' ∈ [1, 6] at he'Mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'Mem
    rcases he'Mem with rfl | rfl
    · have : (1 : Fin 8) ∈ counterexampleCut := hss.1 he'E; revert this; decide
    · exact heNot he'E
  · refine ⟨.cons 1 (Finset.mem_univ _) rfl rfl
      (.cons 7 (Finset.mem_univ _) rfl rfl (.nil Node4.T)), fun e' he'E he'Mem ↦ ?_⟩
    change e' ∈ [1, 7] at he'Mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'Mem
    rcases he'Mem with rfl | rfl
    · have : (1 : Fin 8) ∈ counterexampleCut := hss.1 he'E; revert this; decide
    · exact heNot he'E

/-- `counterexampleCut = {0, 6, 7}` is NOT an antichain under edge precedence (`e₀ ≺ e₇`). -/
theorem counterexampleCut_not_antichain :
    ¬ IsEdgeCut counterexampleNetwork .T counterexampleCut := by
  intro hcut
  have hprec : edgePrecedes counterexampleNetwork 0 7 :=
    (edgePrecedes_def _ _ _).mpr (Or.inr (ReachesIn.single (Finset.mem_univ (3 : Fin 8))))
  have h07 : (0 : Fin 8) = 7 := hcut.2 0 (by decide) 7 (by decide) hprec
  revert h07; decide

/-- `counterexampleCut = {0, 6, 7}` has Singleton cut value equal to `1`. -/
@[simp] theorem singletonCutValue_counterexampleCut :
    singletonCutValue counterexampleAdversary counterexampleCut = 1 := by decide

/-- Network code for `counterexampleNetwork` over `A = Bool × Bool`:
`V₁` forwards edge `0` along `{3, 4, 5}`, while `V₂` forwards edge `1` on edge `6` and sends
`(x₂.1, decide (e₃ = e₁))` on edge `7`. -/
def counterexampleNetCode : counterexampleNetwork.NetworkCode (Bool × Bool) :=
  fun v _ _ inp e ↦
    match v with
    | .V1 => inp ⟨0, by decide⟩
    | .V2 =>
      if e.1 = 6 then inp ⟨1, by decide⟩
      else ((inp ⟨2, by decide⟩).1, decide (inp ⟨3, by decide⟩ = inp ⟨1, by decide⟩))
    | _ => (false, false)

/-- Encoding of `m = ((b₁, b₂), b₃) ∈ (Bool × Bool) × Bool` on `out(S) = {0, 1, 2}`. -/
def counterexampleEncode (m : (Bool × Bool) × Bool) :
    counterexampleNetwork.graph.outEdges counterexampleNetwork.source → Bool × Bool :=
  fun e ↦ if e.1 = 0 then m.1 else if e.1 = 1 then m.1 else (m.2, false)

private theorem counterexampleEncode_injective : Function.Injective counterexampleEncode := by
  intro ⟨ab₁, c₁⟩ ⟨ab₂, c₂⟩ h
  have h0 := congr_fun h ⟨0, by decide⟩
  have h2 := congr_fun h ⟨2, by decide⟩
  dsimp [counterexampleEncode] at h0 h2
  ext
  · exact congr_arg Prod.fst h0
  · exact congr_arg Prod.snd h0
  · exact congr_arg Prod.fst h2

/-- The outer code `C ⊆ (Bool × Bool)^{out(S)}` of cardinality `8` for `counterexampleNetwork`. -/
def counterexampleOuterCode :
    Finset (counterexampleNetwork.graph.outEdges counterexampleNetwork.source → Bool × Bool) :=
  Finset.univ.image counterexampleEncode

@[simp] theorem card_counterexampleOuterCode : counterexampleOuterCode.card = 8 := by
  rw [counterexampleOuterCode, Finset.card_image_of_injective _ counterexampleEncode_injective,
    Finset.card_univ]
  decide

/-- Terminal decoder for `counterexampleNetwork` over `Bool × Bool`. -/
def counterexampleDecode (y : counterexampleNetwork.graph.inEdges .T → Bool × Bool) :
    (Bool × Bool) × Bool :=
  if (y ⟨7, by decide⟩).2 then (y ⟨4, by decide⟩, (y ⟨7, by decide⟩).1)
  else (y ⟨6, by decide⟩, (y ⟨7, by decide⟩).1)

private theorem evalOut_ce_zero (m : (Bool × Bool) × Bool) (err : Fin 8 → Option (Bool × Bool)) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 0 =
      match err 0 with | some a => a | none => m.1 := by
  cases h : err 0 with
  | some a => simp [h]
  | none =>
    rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h,
      counterexampleNetwork.evalEdgeIn_mem _ counterexampleNetwork_isAcyclic _ _ _ err (by decide)]
    rfl

private theorem evalOut_ce_one (m : (Bool × Bool) × Bool) {err : Fin 8 → Option (Bool × Bool)}
    (h1 : err 1 = none) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 1 = m.1 := by
  rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h1,
    counterexampleNetwork.evalEdgeIn_mem _ counterexampleNetwork_isAcyclic _ _ _ err (by decide)]
  rfl

private theorem evalOut_ce_two (m : (Bool × Bool) × Bool) {err : Fin 8 → Option (Bool × Bool)}
    (h2 : err 2 = none) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 2 = (m.2, false) := by
  rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h2,
    counterexampleNetwork.evalEdgeIn_mem _ counterexampleNetwork_isAcyclic _ _ _ err (by decide)]
  rfl

private theorem evalOut_ce_three (m : (Bool × Bool) × Bool) {err : Fin 8 → Option (Bool × Bool)}
    (h3 : err 3 = none) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 3 = match err 0 with | some a => a | none => m.1 := by
  rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h3,
    counterexampleNetwork.evalEdgeIn_intermediate _ counterexampleNetwork_isAcyclic _ _ _ err
      (by decide) (by decide) (by decide)]
  exact evalOut_ce_zero m err

private theorem evalOut_ce_four (m : (Bool × Bool) × Bool) {err : Fin 8 → Option (Bool × Bool)}
    (h4 : err 4 = none) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 4 = match err 0 with | some a => a | none => m.1 := by
  rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h4,
    counterexampleNetwork.evalEdgeIn_intermediate _ counterexampleNetwork_isAcyclic _ _ _ err
      (by decide) (by decide) (by decide)]
  exact evalOut_ce_zero m err

private theorem evalOut_ce_six (m : (Bool × Bool) × Bool) {err : Fin 8 → Option (Bool × Bool)}
    (h1 : err 1 = none) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 6 = match err 6 with | some a => a | none => m.1 := by
  cases h6 : err 6 with
  | some a => simp [h6]
  | none =>
    rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h6,
      counterexampleNetwork.evalEdgeIn_intermediate _ counterexampleNetwork_isAcyclic _ _ _ err
        (by decide) (by decide) (by decide)]
    change (counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 1) = _
    exact evalOut_ce_one m h1

private theorem evalOut_ce_seven (m : (Bool × Bool) × Bool) {err : Fin 8 → Option (Bool × Bool)}
    (h1 : err 1 = none) (h2 : err 2 = none) (h3 : err 3 = none) (h7 : err 7 = none) :
    counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 7 =
      (m.2, decide ((match err 0 with | some a => a | none => m.1) = m.1)) := by
  rw [counterexampleNetwork.evalEdgeOut_none _ counterexampleNetwork_isAcyclic _ _ _ err h7,
    counterexampleNetwork.evalEdgeIn_intermediate _ counterexampleNetwork_isAcyclic _ _ _ err
      (by decide) (by decide) (by decide)]
  change (((counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
      counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
      (counterexampleEncode m) err 2).1),
    decide (counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
        counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
        (counterexampleEncode m) err 3 =
      counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
        counterexampleNetCode (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
        (counterexampleEncode m) err 1)) = _
  rw [evalOut_ce_one m h1, evalOut_ce_two m h2, evalOut_ce_three m h3]

/-- For every message `m` and admissible error pattern `err`, `counterexampleDecode` recovers
`m`. -/
theorem counterexampleDecode_evalOut (m : (Bool × Bool) × Bool)
    {err : Fin 8 → Option (Bool × Bool)} (hadm : counterexampleAdversary.IsAdmissible err) :
    counterexampleDecode
      (fun e' : counterexampleNetwork.graph.inEdges .T ↦
        counterexampleNetwork.evalEdgeOut (Bool × Bool) counterexampleNetwork_isAcyclic
          counterexampleNetCode
          (counterexampleNetwork.graph.outEdges counterexampleNetwork.source)
          (counterexampleEncode m) err e'.1) = m := by
  rw [RestrictedAdversary.isAdmissible_iff_filter] at hadm
  rcases hadm with ⟨hsub, hcard⟩
  have hnot : ∀ e : Fin 8, e ∉ ({0, 6} : Finset (Fin 8)) → err e = none := by
    intro e he
    by_contra hne
    have hmem : e ∈ ({0, 6} : Finset (Fin 8)) :=
      hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.mpr hne⟩)
    exact he hmem
  have h1 : err 1 = none := hnot 1 (by decide)
  have h2 : err 2 = none := hnot 2 (by decide)
  have h3 : err 3 = none := hnot 3 (by decide)
  have h4 : err 4 = none := hnot 4 (by decide)
  have h7 : err 7 = none := hnot 7 (by decide)
  simp only [counterexampleDecode, evalOut_ce_four m h4, evalOut_ce_six m h1,
    evalOut_ce_seven m h1 h2 h3 h7]
  by_cases heq : (match err 0 with | some a => a | none => m.1) = m.1
  · simp only [heq, decide_true, ↓reduceIte]
  · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0_some : (err 0).isSome := by
      cases h0 : err 0 <;> simp_all
    have h6_none : err 6 = none := by
      by_contra h6_ne
      have h6_some : (err 6).isSome := Option.isSome_iff_ne_none.mpr h6_ne
      have hpair : ({0, 6} : Finset (Fin 8)) ⊆
          Finset.univ.filter (fun e : Fin 8 ↦ (err e).isSome) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_some⟩
        · rcases Finset.mem_singleton.mp he with rfl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6_some⟩
      have h2le : 2 ≤ (Finset.univ.filter (fun e : Fin 8 ↦ (err e).isSome)).card :=
        le_trans (by decide : 2 ≤ ({0, 6} : Finset (Fin 8)).card) (Finset.card_le_card hpair)
      change _ ≤ 1 at hcard
      omega
    simp [h6_none]

/-- `counterexampleOuterCode` (of cardinality `8`) is unambiguous for
`(counterexampleNetwork, counterexampleAdversary, counterexampleNetCode)`. -/
theorem counterexampleOuterCode_isUnambiguous :
    counterexampleNetwork.IsUnambiguousCode counterexampleAdversary (Bool × Bool)
      counterexampleNetwork_isAcyclic counterexampleNetCode
      (counterexampleOuterCode : Set _) := by
  rw [AdversarialNetwork.isUnambiguousCode_iff]
  intro t ht
  rcases Finset.mem_singleton.mp ht with rfl
  rw [AdversarialChannel.isUnambiguous_iff]
  intro x₁ hx₁ x₂ hx₂ hne
  rcases Finset.mem_coe.mp hx₁ |> Finset.mem_image.mp with ⟨m₁, _, rfl⟩
  rcases Finset.mem_coe.mp hx₂ |> Finset.mem_image.mp with ⟨m₂, _, rfl⟩
  rw [Set.disjoint_left]
  rintro y hy₁ hy₂
  rw [AdversarialNetwork.mem_transferChannel_iff] at hy₁ hy₂
  rcases hy₁ with ⟨err₁, hadm₁, rfl⟩
  rcases hy₂ with ⟨err₂, hadm₂, hEq⟩
  have hd₁ := counterexampleDecode_evalOut m₁ hadm₁
  have hd₂ := counterexampleDecode_evalOut m₂ hadm₂
  rw [← hEq] at hd₂
  exact hne (by rw [← hd₁, hd₂])

/-- Over `A = Bool × Bool` (`|A| = 4 ≥ 2`), the one-shot capacity of
`(counterexampleNetwork, counterexampleAdversary)` is at least `3 / 2`, strictly exceeding the
Singleton cut value `1` of the inclusion-minimal non-antichain disconnecting edge set
`counterexampleCut = {0, 6, 7}`. -/
theorem nonAntichainCounterexample_capacity_gt_cutValue :
    (singletonCutValue counterexampleAdversary counterexampleCut : ℝ) < (3 : ℝ) / 2 ∧
      (3 : ℝ) / 2 ≤ counterexampleNetwork.oneShotCapacity counterexampleAdversary
        (Bool × Bool) counterexampleNetwork_isAcyclic := by
  refine ⟨?_, ?_⟩
  · rw [singletonCutValue_counterexampleCut]; norm_num
  · have hA : Fintype.card (Bool × Bool) = 4 := by decide
    have hle := counterexampleNetwork.logb_card_le_oneShotCapacity counterexampleAdversary
      (Bool × Bool) counterexampleNetwork_isAcyclic (by omega) counterexampleNetCode
      (C := counterexampleOuterCode)
      ⟨counterexampleEncode ((false, false), false),
        Finset.mem_image.mpr ⟨((false, false), false), Finset.mem_univ _, rfl⟩⟩
      counterexampleOuterCode_isUnambiguous
    rw [hA, card_counterexampleOuterCode] at hle
    change Real.logb 4 8 ≤ _ at hle
    have hlog : Real.logb 4 8 = (3 : ℝ) / 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [Real.logb, h4, h8, Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
      have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
      field_simp [hlog2]
    linarith

end Papers.arxiv_2107_02144
