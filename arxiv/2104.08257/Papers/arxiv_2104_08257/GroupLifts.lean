module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08257.CycleProjMatroid
public import Papers.arxiv_2104_08257.LiftConstruction
public import PaperLib.Combinatorics.Matroid.Truncation

import all Papers.arxiv_2104_08257.LabeledGraph
import all PaperLib.Combinatorics.Graph.CycleMatroid
import all TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import all TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import all PaperLib.Combinatorics.Matroid.Quotient
import all PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Higher-Rank Lifts of $\mathbb{Z}_p^j$-Labeled Complete Graphs

This module formalizes Proposition `perfect`, Theorem `groups construction`, and the Section 4
characterization conjecture from Section 4 (*The Construction for $\mathbb{Z}_p^j$-Labeled
Graphs*) of Zach Walsh, *A New Matroid Lift Construction and an Application to Group-Labeled
Graphs* (`arXiv:2104.08257`), constructing rank-$i$ lifts of $M(K_n^{\mathbb{Z}_p^j})$ for
every prime $p$, $n \ge 3$, $j \ge 2$, and $1 \le i \le j$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_08257.cycleProjMatroid_satisfiesCircuitClosure`,
  `Papers.arxiv_2104_08257.cycleProjMatroid_satisfiesCircuitClosure_of_isQuotient`,
  `Papers.arxiv_2104_08257.groups_construction`: verification of condition `(*)` for
  $N(n, j, p, \mathrm{PG}((j/i) - 1, p^i))$ (Proposition `perfect`) and construction of rank-$i$
  lifts of $M(K_n^{\mathbb{Z}_p^j})$ respecting balanced cycles (Theorem `groups construction`).
* `Papers.arxiv_2104_08257.GroupLiftCharacterizationConjecture`,
  `Papers.arxiv_2104_08257.groupLiftCharacterizationConjecture_def`: the Section 4 conjecture
  characterizing all lifts of $M(K_n^{\mathbb{Z}_p^j})$ whose circuits contain every balanced cycle.
-/

public section

open Set Graph Matroid
open scoped Graph Matroid Set.Notation LinearAlgebra.Projectivization

namespace Papers.arxiv_2104_08257

section PerfectAndConstruction

variable {V E Γ : Type*}

private lemma step_src_mk {G : Graph V E} {dir : E → V × V} (e : E) (f : Bool) (h : e ∈ E(G)) :
    (⟨e, f, h⟩ : OrientedStep G dir).src = if f then (dir e).1 else (dir e).2 := rfl

private lemma step_dst_mk {G : Graph V E} {dir : E → V × V} (e : E) (f : Bool) (h : e ∈ E(G)) :
    (⟨e, f, h⟩ : OrientedStep G dir).dst = if f then (dir e).2 else (dir e).1 := rfl

private lemma step_rev_mk {G : Graph V E} {dir : E → V × V} (e : E) (f : Bool) (h : e ∈ E(G)) :
    (⟨e, f, h⟩ : OrientedStep G dir).rev = ⟨e, !f, h⟩ := rfl

private noncomputable def orientedStepOfIsLink {G : Graph V E} {dir : E → V × V}
    {e : E} {u v : V} (h : G.IsLink e u v) : OrientedStep G dir := by
  classical
  exact ⟨e, decide (u = (dir e).1 ∧ v = (dir e).2), h.edge_mem⟩

private lemma orientedStepOfIsLink_src {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) : (orientedStepOfIsLink (dir := dir) h).src = u := by
  classical
  simp only [orientedStepOfIsLink, step_src_mk, decide_eq_true_eq]
  split_ifs with hfwd
  · exact hfwd.1.symm
  · exact ((h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem)).resolve_left hfwd).1.symm

private lemma orientedStepOfIsLink_dst {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) : (orientedStepOfIsLink (dir := dir) h).dst = v := by
  classical
  simp only [orientedStepOfIsLink, step_dst_mk, decide_eq_true_eq]
  split_ifs with hfwd
  · exact hfwd.2.symm
  · exact ((h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem)).resolve_left hfwd).2.symm

private lemma orientedStepOfIsLink_symm {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) (huv : u ≠ v) :
    orientedStepOfIsLink (dir := dir) h.symm = (orientedStepOfIsLink (dir := dir) h).rev := by
  classical
  simp only [orientedStepOfIsLink]
  ext
  · rfl
  · rw [step_rev_mk]
    rcases h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [huv, huv.symm]

private noncomputable def toOrientedWalk {G : Graph V E} {dir : E → V × V} :
    ∀ {u v : V}, G.Walk u v → List (OrientedStep G dir)
  | _, _, .nil => []
  | _, _, .cons _ h p => orientedStepOfIsLink h :: toOrientedWalk p

private lemma toOrientedWalk_edges {G : Graph V E} {dir : E → V × V} {u v : V} (p : G.Walk u v) :
    (toOrientedWalk (dir := dir) p).map OrientedStep.edge = p.edges := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.edges_nil]
  | cons _ _ _ ih => simp [toOrientedWalk, orientedStepOfIsLink, Walk.edges_cons, ih]

private lemma toOrientedWalk_srcs {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u v : V} (p : G.Walk u v) :
    (toOrientedWalk (dir := dir) p).map OrientedStep.src = p.support.dropLast := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.support_nil]
  | cons e h p ih =>
    cases p with
    | nil =>
      simp [toOrientedWalk, orientedStepOfIsLink_src hdir, Walk.support_cons, Walk.support_nil]
    | cons e' h' p' =>
      rw [toOrientedWalk, List.map_cons, orientedStepOfIsLink_src hdir, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
      exact congrArg (_ :: ·) ih

private lemma toOrientedWalk_append {G : Graph V E} {dir : E → V × V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    toOrientedWalk (dir := dir) (p.append q) = toOrientedWalk p ++ toOrientedWalk q := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.nil_append]
  | cons _ _ _ ih => simp [toOrientedWalk, Walk.cons_append, ih]

private lemma toOrientedWalk_reverse_of_isPath {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) :
    toOrientedWalk (dir := dir) p.reverse = (toOrientedWalk p).reverse.map OrientedStep.rev := by
  induction p with
  | nil => simp [toOrientedWalk]
  | @cons a b c e h p' ih =>
    obtain ⟨hp', ha⟩ := (Walk.isPath_cons e h p').mp hp
    have hab : a ≠ b := fun hEq ↦ ha (hEq ▸ p'.start_mem_support)
    rw [Walk.reverse_cons, toOrientedWalk_append, ih hp', IsLink.toWalk_eq_cons, toOrientedWalk,
      toOrientedWalk]
    conv_rhs => rw [toOrientedWalk, List.reverse_cons, List.map_append, List.map_singleton]
    exact congrArg (_ ++ ·) (congrArg List.singleton (orientedStepOfIsLink_symm hdir h hab))

private lemma toOrientedWalk_isSimpleClosedWalk {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) :
    IsSimpleClosedWalk G dir (walkEdgeSet p) (toOrientedWalk p) := by
  have hne : toOrientedWalk (dir := dir) p ≠ [] := by
    cases p with | nil => exact (hp.ne_nil rfl).elim | cons _ _ _ => simp [toOrientedWalk]
  have hchain : ∀ {a b : V} (q : G.Walk a b),
      (toOrientedWalk (dir := dir) q).IsChain (fun s₁ s₂ ↦ s₁.dst = s₂.src) := by
    intro a b q; induction q with
    | nil => exact List.IsChain.nil
    | cons _ h q' ih =>
      cases q' with
      | nil => simp [toOrientedWalk]
      | cons _ h' q'' =>
        rw [toOrientedWalk, toOrientedWalk, List.isChain_cons_cons]
        exact ⟨(orientedStepOfIsLink_dst hdir h).trans (orientedStepOfIsLink_src hdir h').symm, ih⟩
  have hhead : ((toOrientedWalk (dir := dir) p).head hne).src = u := by
    cases p with | nil => exact (hp.ne_nil rfl).elim | cons _ h _ =>
      simp [toOrientedWalk, orientedStepOfIsLink_src hdir]
  have hlast : ∀ {a b : V} (q : G.Walk a b) (hq : toOrientedWalk (dir := dir) q ≠ []),
      ((toOrientedWalk (dir := dir) q).getLast hq).dst = b := by
    intro a b q; induction q with
    | nil => intro hq; exact (hq rfl).elim
    | cons _ h q' ih =>
      intro _; cases q' with
      | nil => simp [toOrientedWalk, orientedStepOfIsLink_dst hdir]
      | cons _ h' q'' =>
        simp only [toOrientedWalk]; exact ih (by simp [toOrientedWalk])
  refine ⟨hne, hchain p, hhead.trans (hlast p hne).symm,
    (toOrientedWalk_edges p).symm ▸ (Walk.isTrail_def p).mp hp.isTrail, ?_, ?_⟩
  · ext e; simp [toOrientedWalk_edges]
  · rw [toOrientedWalk_srcs hdir]
    exact (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_tail_nodup

private lemma transversal_sdiff_indep_and_span {α : Type*} {M : Matroid α} [M.RankFinite]
    {𝒞' : Set (Set α)} (h𝒞' : IsPerfectCircuitSet M 𝒞') {t : 𝒞' → α}
    (ht_mem : ∀ C : 𝒞', t C ∈ C.1) (ht_not : ∀ C : 𝒞', t C ∉ ⋃₀ (𝒞' \ {C.1})) :
    M.Indep ((⋃₀ 𝒞') \ Set.range t) ∧ ⋃₀ 𝒞' ⊆ M.closure ((⋃₀ 𝒞') \ Set.range t) ∧
      M.rk ((⋃₀ 𝒞') \ Set.range t) = ((⋃₀ 𝒞') \ Set.range t).ncard := by
  have ht_inj : Function.Injective t := fun C₁ C₂ heq ↦ by_contra fun hne ↦
    ht_not C₂ (heq ▸ mem_sUnion.mpr ⟨C₁.1, ⟨C₁.2, fun h ↦ hne (Subtype.ext h)⟩, ht_mem C₁⟩)
  have _ : Finite 𝒞' := h𝒞'.finite.to_subtype
  let T' : Set α := Set.range t
  let B : Set α := (⋃₀ 𝒞') \ T'
  have hT'_card : T'.ncard = 𝒞'.ncard := by
    dsimp only [T']
    rw [← image_univ, ncard_image_of_injective _ ht_inj, ncard_univ, Nat.card_coe_set_eq]
  have hT'_sub : Set.range t ⊆ ⋃₀ 𝒞' := by
    rintro _ ⟨C, rfl⟩; exact mem_sUnion.mpr ⟨C.1, C.2, ht_mem C⟩
  have hB_card : B.ncard = M.rk (⋃₀ 𝒞') := by
    have hpart := ncard_sdiff_add_ncard_of_subset hT'_sub h𝒞'.sUnion_finite
    dsimp only [B, T'] at hpart hT'_card ⊢
    have := h𝒞'.sUnion_ncard_eq; omega
  have hU_cl_B : ⋃₀ 𝒞' ⊆ M.closure B := fun z hzU ↦ by
    by_cases hzT : z ∈ T'
    · obtain ⟨C, rfl⟩ := hzT
      have hdiff : C.1 \ {t C} ⊆ B := fun y ⟨hyC, hne⟩ ↦ ⟨mem_sUnion.mpr ⟨C.1, C.2, hyC⟩, by
        rintro ⟨C', rfl⟩
        by_cases hCC' : C' = C
        · exact hne (congrArg t hCC')
        · exact ht_not C' (mem_sUnion.mpr ⟨C.1, ⟨C.2, fun h ↦ hCC' (Subtype.ext h.symm)⟩, hyC⟩)⟩
      exact M.closure_subset_closure hdiff
        ((h𝒞'.isCircuit C.2).mem_closure_sdiff_singleton_of_mem (ht_mem C))
    · exact M.mem_closure_of_mem' ⟨hzU, hzT⟩
        ((sUnion_subset fun D hD ↦ (h𝒞'.isCircuit hD).subset_ground) hzU)
  have hB_fin : B.Finite := h𝒞'.sUnion_finite.subset sdiff_subset
  have hB_sub_E : B ⊆ M.E :=
    sdiff_subset.trans (sUnion_subset fun D hD ↦ (h𝒞'.isCircuit hD).subset_ground)
  have hrk : M.rk B = B.ncard := le_antisymm (rk_le_ncard hB_fin)
    (hB_card ▸ (M.rk_mono hU_cl_B).trans_eq (M.rk_closure_eq B))
  obtain ⟨J, hJ⟩ := M.exists_isBasis B hB_sub_E
  have hJB : J = B := eq_of_subset_of_ncard_le hJ.subset (by rw [← hJ.rk_eq_ncard, hrk]) hB_fin
  have hB_ind : M.Indep B := hJB ▸ hJ.indep
  exact ⟨hB_ind, hU_cl_B, hrk⟩

private lemma isPerfectCircuitSet_subset {α : Type*} {M : Matroid α} [M.RankFinite]
    {𝒞' 𝒞'' : Set (Set α)} (h𝒞' : IsPerfectCircuitSet M 𝒞') (hsub : 𝒞'' ⊆ 𝒞') :
    IsPerfectCircuitSet M 𝒞'' := by
  have hex : ∀ C : 𝒞', ∃ x, x ∈ C.1 ∧ x ∉ ⋃₀ (𝒞' \ {C.1}) := fun C ↦ by
    by_contra! hno; exact h𝒞'.not_subset_sUnion_sdiff C.2 fun x hx ↦ hno x hx
  let t : 𝒞' → α := fun C ↦ (hex C).choose
  have ht_mem : ∀ C : 𝒞', t C ∈ C.1 := fun C ↦ (hex C).choose_spec.1
  have ht_not : ∀ C : 𝒞', t C ∉ ⋃₀ (𝒞' \ {C.1}) := fun C ↦ (hex C).choose_spec.2
  have ht_inj : Function.Injective t := fun C₁ C₂ heq ↦ by_contra fun hne ↦
    ht_not C₂ (heq ▸ mem_sUnion.mpr ⟨C₁.1, ⟨C₁.2, fun h ↦ hne (Subtype.ext h)⟩, ht_mem C₁⟩)
  obtain ⟨hB_ind, _, _⟩ := transversal_sdiff_indep_and_span h𝒞' ht_mem ht_not
  let B := (⋃₀ 𝒞') \ Set.range t
  let B'' := B ∩ ⋃₀ 𝒞''
  have hB''_ind : M.Indep B'' := hB_ind.inter_right _
  have hU''_fin : (⋃₀ 𝒞'').Finite := h𝒞'.sUnion_finite.subset (sUnion_mono hsub)
  have hU''_cl : ⋃₀ 𝒞'' ⊆ M.closure B'' := fun z hzU'' ↦ by
    by_cases hzB : z ∈ B''
    · exact M.mem_closure_of_mem' hzB
        ((sUnion_subset fun D hD ↦ (h𝒞'.isCircuit (hsub hD)).subset_ground) hzU'')
    · obtain ⟨D, hD𝒞'', hzD⟩ := mem_sUnion.mp hzU''
      have hD_cl : D \ {t ⟨D, hsub hD𝒞''⟩} ⊆ B'' := fun y ⟨hyD, hne⟩ ↦ ⟨⟨mem_sUnion.mpr
        ⟨D, hsub hD𝒞'', hyD⟩, by
          rintro ⟨C', rfl⟩
          by_cases hCD : C' = ⟨D, hsub hD𝒞''⟩; · exact hne (congrArg t hCD)
          · exact ht_not C' (mem_sUnion.mpr
              ⟨D, ⟨hsub hD𝒞'', fun h ↦ hCD (Subtype.ext h.symm)⟩, hyD⟩)⟩,
        mem_sUnion.mpr ⟨D, hD𝒞'', hyD⟩⟩
      have hz_eq : z = t ⟨D, hsub hD𝒞''⟩ := by_contra fun hne ↦ hzB ⟨⟨mem_sUnion.mpr
        ⟨D, hsub hD𝒞'', hzD⟩, by
          rintro ⟨C', rfl⟩
          by_cases hCD : C' = ⟨D, hsub hD𝒞''⟩; · exact hne (congrArg t hCD)
          · exact ht_not C' (mem_sUnion.mpr
              ⟨D, ⟨hsub hD𝒞'', fun h ↦ hCD (Subtype.ext h.symm)⟩, hzD⟩)⟩, hzU''⟩
      rw [hz_eq]
      exact M.closure_subset_closure hD_cl
        ((h𝒞'.isCircuit (hsub hD𝒞'')).mem_closure_sdiff_singleton_of_mem (ht_mem ⟨D, hsub hD𝒞''⟩))
  have hrk_U'' : M.rk (⋃₀ 𝒞'') = B''.ncard := le_antisymm
    ((M.rk_mono hU''_cl).trans_eq ((M.rk_closure_eq B'').trans hB''_ind.rk_eq_ncard))
    (hB''_ind.rk_eq_ncard ▸ M.rk_mono inter_subset_right)
  have hsdiff_eq : (⋃₀ 𝒞'') \ B'' = t '' {C : 𝒞' | C.1 ∈ 𝒞''} := by
    ext z; simp only [B'', B, mem_sdiff, mem_inter_iff, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨hzU'', hznot⟩ ↦ ?_, fun ⟨C, hC𝒞'', hEq⟩ ↦ hEq ▸
      ⟨mem_sUnion.mpr ⟨C.1, hC𝒞'', ht_mem C⟩, fun h ↦ h.1.2 ⟨C, rfl⟩⟩⟩
    obtain ⟨C, rfl⟩ : z ∈ Set.range t :=
      by_contra fun hzT ↦ hznot ⟨⟨sUnion_mono hsub hzU'', hzT⟩, hzU''⟩
    obtain ⟨D, hD𝒞'', htD⟩ := mem_sUnion.mp hzU''
    exact ⟨C, by_contra fun hnot ↦ ht_not C
      (mem_sUnion.mpr ⟨D, ⟨hsub hD𝒞'', fun h ↦ hnot (h ▸ hD𝒞'')⟩, htD⟩), rfl⟩
  have hsdiff_card : ((⋃₀ 𝒞'') \ B'').ncard = 𝒞''.ncard := by
    rw [hsdiff_eq, ncard_image_of_injective _ ht_inj, ncard_def, ncard_def]
    exact Nat.card_congr
      { toFun := fun (C : {C : 𝒞' // C.1 ∈ 𝒞''}) ↦ ⟨C.1.1, C.2⟩
        invFun := fun C ↦ ⟨⟨C.1, hsub C.2⟩, C.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpart := ncard_inter_add_ncard_sdiff_eq_ncard (⋃₀ 𝒞'') B hU''_fin
  rw [inter_comm] at hpart
  have hsdiff_eq2 : (⋃₀ 𝒞'') \ B = (⋃₀ 𝒞'') \ B'' := by
    ext z; simp [B'']
  rw [hsdiff_eq2, hsdiff_card] at hpart
  change B''.ncard + 𝒞''.ncard = (⋃₀ 𝒞'').ncard at hpart
  exact ⟨fun C hC ↦ h𝒞'.isCircuit (hsub hC), h𝒞'.finite.subset hsub, hU''_fin, by omega,
    fun C hC hCsub' ↦ h𝒞'.not_subset_sUnion_sdiff (hsub hC)
      (hCsub'.trans (sUnion_mono (sdiff_subset_sdiff_left hsub)))⟩

private lemma splitFirstNotMem {V E : Type*} {G : Graph V E} (S : Set E) :
    ∀ {a b : V} (p : G.Walk a b), (∃ e ∈ p.edges, e ∉ S) →
      ∃ (w z : V) (q : G.Walk a w) (e : E) (he : G.IsLink e w z) (r : G.Walk z b),
        p = q.append (Walk.cons e he r) ∧ (∀ f ∈ q.edges, f ∈ S) ∧ e ∉ S
  | _, _, .nil, ⟨_, he, _⟩ => by simp [Walk.edges_nil] at he
  | _, _, .cons e h p, ⟨f, hf, hfS⟩ => by
    by_cases heS : e ∈ S
    · rw [Walk.edges_cons, List.mem_cons] at hf
      obtain ⟨w, z, q, e', he', r, rfl, hqS, he'S⟩ :=
        splitFirstNotMem S p ⟨f, hf.resolve_left fun hfe ↦ hfS (hfe ▸ heS), hfS⟩
      refine ⟨w, z, Walk.cons e h q, e', he', r, (Walk.cons_append ..).symm, ?_, he'S⟩
      intro g hg; rw [Walk.edges_cons, List.mem_cons] at hg
      exact hg.elim (fun hge ↦ hge ▸ heS) (hqS g)
    · exact ⟨_, _, .nil, e, h, p, (Walk.nil_append _).symm, by simp [Walk.edges_nil], heS⟩

private lemma exists_initialSegment_to_set {V E : Type*} {G : Graph V E} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → b ∈ S →
      ∃ (z : V) (q : G.Walk a z),
        q.IsPath ∧ z ∈ S ∧ (∀ w ∈ q.support, w ≠ z → w ∉ S) ∧
        q.support ⊆ p.support ∧ q.edges ⊆ p.edges
  | a, _, .nil, _, hb => ⟨a, .nil, (Walk.isPath_def _).mpr (List.nodup_singleton a), hb,
      fun w hw hwa _ ↦ hwa (List.mem_singleton.mp (Walk.support_nil ▸ hw)),
      fun _ h ↦ h, fun _ h ↦ h⟩
  | a, _, .cons e h p', hp, hb => by
    classical
    exact if ha : a ∈ S then ⟨a, .nil, (Walk.isPath_def _).mpr (List.nodup_singleton a), ha,
      fun w hw hwa _ ↦ hwa (List.mem_singleton.mp (Walk.support_nil ▸ hw)),
      by simp [Walk.support_cons], by simp⟩
    else by
      obtain ⟨hp', ha_not⟩ := (Walk.isPath_cons e h p').mp hp
      obtain ⟨z, q, hq, hzS, hinter, hsupp, hedges⟩ := exists_initialSegment_to_set p' hp' hb
      refine ⟨z, Walk.cons e h q, (Walk.isPath_cons e h q).mpr ⟨hq, fun hza ↦ ha_not (hsupp hza)⟩,
        hzS, ?_, ?_, ?_⟩
      · intro w hw hwz hwS; rw [Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (fun hwa ↦ ha (hwa ▸ hwS)) fun hwq ↦ hinter w hwq hwz hwS
      · intro w hw; rw [Walk.support_cons, List.mem_cons] at hw ⊢; exact hw.imp_right (hsupp ·)
      · intro f hf; rw [Walk.edges_cons, List.mem_cons] at hf ⊢; exact hf.imp_right (hedges ·)

private lemma split_isCycle_at_vertices {V E : Type*} {G : Graph V E} {u₀ : V}
    (p : G.Walk u₀ u₀) (hp : p.IsCycle)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : x ≠ y) :
    ∃ (P Q : G.Walk x y), P.IsPath ∧ Q.IsPath ∧ P.InternallyDisjoint Q ∧
      Disjoint (walkEdgeSet P) (walkEdgeSet Q) ∧
      walkEdgeSet P ∪ walkEdgeSet Q = walkEdgeSet p := by
  classical
  obtain ⟨q₁, q₂, hpq⟩ := Walk.mem_support_iff_exists_append.mp hx
  let p' : G.Walk x x := q₂.append q₁
  have hp' : p'.IsCycle := by
    have hpe : p.edges = q₁.edges ++ q₂.edges := by rw [hpq, Walk.edges_append]
    have hps : p.support.dropLast = q₁.support.dropLast ++ q₂.support.dropLast := by
      rw [hpq, Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil q₂.support_ne_nil]
    have hne : p' ≠ .nil := fun hnil ↦ hp.ne_nil (Walk.length_eq_zero_iff.mp (by
      have hl : p'.length = 0 := by rw [hnil, Walk.length_nil]
      rw [Walk.length_append] at hl; rw [hpq, Walk.length_append]; omega)).eq_nil
    have hd : p.support.dropLast.Nodup :=
      p.tail_support_perm_dropLast_support.nodup_iff.mp hp.support_tail_nodup
    rw [hps] at hd
    have hperm : p'.support.tail.Perm (q₂.support.dropLast ++ q₁.support.dropLast) :=
      p'.tail_support_perm_dropLast_support.trans (by
        rw [Walk.support_append_eq_support_dropLast_append,
          List.dropLast_append_of_ne_nil q₁.support_ne_nil])
    rw [Walk.isCycle_def, Walk.edges_append]
    exact ⟨hne, (List.perm_append_comm.nodup_iff).mp (hpe ▸ (Walk.isTrail_def p).mp hp.isTrail),
      hperm.nodup_iff.mpr ((List.perm_append_comm.nodup_iff).mp hd)⟩
  have hy' : y ∈ p'.support := by
    have : y ∈ q₁.support ++ q₂.support.tail := by rwa [hpq, Walk.support_append] at hy
    rw [Walk.support_append]; rcases List.mem_append.mp this with hy₁ | hy₂
    · cases q₁ with
      | nil => rw [Walk.support_nil, List.mem_singleton] at hy₁; exact (hxy hy₁.symm).elim
      | cons _ _ _ =>
        rw [Walk.support_cons, List.mem_cons] at hy₁
        rcases hy₁ with rfl | hy₁'
        · exact List.mem_append_left _ q₂.end_mem_support
        · exact List.mem_append_right _ (by simpa [Walk.support_cons] using hy₁')
    · exact List.mem_append_left _ (List.mem_of_mem_tail hy₂)
  cases hp'eq : p' with
  | nil => exact (hp'.ne_nil hp'eq).elim
  | @cons _ z _ e₀ he₀ p'' =>
    rw [hp'eq] at hp' hy'
    obtain ⟨hp''_path, _⟩ := (Walk.cons_isCycle_iff e₀ he₀ p'').mp hp'
    rw [Walk.support_cons, List.mem_cons] at hy'
    have hy'' : y ∈ p''.support := hy'.resolve_left hxy.symm
    let P : G.Walk x y := Walk.cons e₀ he₀ (p''.takeUntil y hy'')
    let R : G.Walk y x := p''.dropUntil y hy''
    have hPR : P.append R = Walk.cons e₀ he₀ p'' := by
      simp [P, R, Walk.cons_append, p''.takeUntil_append_dropUntil hy'']
    have hPR_cyc : (P.append R).IsCycle := hPR.symm ▸ hp'
    have hx_not_take : x ∉ (p''.takeUntil y hy'').support := by
      intro hx_t
      obtain ⟨qa, qb, hteq⟩ := Walk.mem_support_iff_exists_append.mp hx_t
      have hnd := hp''_path.support_nodup
      rw [← p''.takeUntil_append_dropUntil hy'', hteq, ← Walk.append_assoc,
        Walk.support_append] at hnd
      have hx_tail : x ∈ (qb.append R).support.tail := by
        cases hqbR : qb.append R with
        | nil =>
          have hl : (qb.append R).length = 0 := by rw [hqbR, Walk.length_nil]
          rw [Walk.length_append] at hl
          exact (hxy (Walk.eq_of_length_eq_zero (by omega : qb.length = 0))).elim
        | @cons _ _ _ _ _ p_tail => exact p_tail.end_mem_support
      exact List.disjoint_of_nodup_append hnd qa.end_mem_support hx_tail
    refine ⟨P, R.reverse,
      (Walk.isPath_cons e₀ he₀ _).mpr ⟨hp''_path.takeUntil hy'', hx_not_take⟩,
      (Walk.isPath_reverse R).mpr (hp''_path.dropUntil hy''), ?_, ?_, ?_⟩
    · rw [Walk.internallyDisjoint_def]; intro v hvP hvQ
      have hvR : v ∈ R.support := by rwa [Walk.support_reverse, List.mem_reverse] at hvQ
      by_cases hvx : v = x; · exact Or.inl hvx
      by_cases hvy : v = y; · exact Or.inr hvy
      have hvPt := (List.mem_cons.mp (Walk.cons_tail_support P ▸ hvP)).resolve_left hvx
      have hvRt := (List.mem_cons.mp (Walk.cons_tail_support R ▸ hvR)).resolve_left hvy
      have hdisj := hPR_cyc.support_tail_nodup
      rw [Walk.support_append, List.tail_append_of_ne_nil P.support_ne_nil] at hdisj
      exact ((List.nodup_append.mp hdisj).2.2 v hvPt v hvRt rfl).elim
    · rw [disjoint_left]; intro e heP heQ
      rw [mem_walkEdgeSet_iff, Walk.edges_reverse, List.mem_reverse] at heQ
      have hdisj := (Walk.isTrail_def _).mp hPR_cyc.isTrail; rw [Walk.edges_append] at hdisj
      exact (List.nodup_append.mp hdisj).2.2 e heP e heQ rfl
    · rw [walkEdgeSet_reverse, ← walkEdgeSet_append, hPR, ← hp'eq]
      ext f; simp only [p', mem_walkEdgeSet_iff, hpq, Walk.edges_append, List.mem_append, or_comm]

private lemma mem_support_of_walkEdgeSet_subset {V E : Type*} {G : Graph V E} {u₀ a b : V}
    {p : G.Walk u₀ u₀} {Q : G.Walk a b} (ha : a ∈ p.support)
    (hQsub : walkEdgeSet Q ⊆ walkEdgeSet p) {x : V} (hxQ : x ∈ Q.support) :
    x ∈ p.support := by
  induction Q with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hxQ; exact hxQ ▸ ha
  | @cons a m b e he Q' ih =>
    rw [Walk.support_cons, List.mem_cons] at hxQ
    refine hxQ.elim (fun h ↦ h ▸ ha)
      (ih (p.mem_support_of_isLink_of_mem_edges he.symm (hQsub (by simp))) fun f hf ↦ hQsub ?_)
    simp only [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons]; exact Or.inr hf

private lemma circuit_subset_sUnion_sdiff_of_disjoint_private {α : Type*} {M : Matroid α}
    [M.RankFinite] {𝒞' : Set (Set α)} (h𝒞' : IsPerfectCircuitSet M 𝒞')
    {x : 𝒞' → α} (hx_mem : ∀ D : 𝒞', x D ∈ D.1)
    (hx_not : ∀ D : 𝒞', x D ∉ ⋃₀ (𝒞' \ {D.1}))
    {T : Set α} (hT_eq : T = (⋃₀ 𝒞') \ Set.range x) (hrk_T : M.rk T = T.ncard)
    {C₀ : Set α} (hC₀ : M.IsCircuit C₀) (hC₀_U : C₀ ⊆ ⋃₀ 𝒞')
    {D_excl : 𝒞'} (hx_not_C₀ : x D_excl ∉ C₀) :
    C₀ ⊆ ⋃₀ (𝒞' \ {D_excl.1}) := by
  intro e heC₀; by_contra hnot
  have heD : e ∈ D_excl.1 := by
    obtain ⟨D, hD𝒞', heD⟩ := mem_sUnion.mp (hC₀_U heC₀)
    by_cases hDD : D = D_excl.1
    · exact hDD ▸ heD
    · exact (hnot (mem_sUnion.mpr ⟨D, ⟨hD𝒞', hDD⟩, heD⟩)).elim
  have heT : e ∈ T := by
    rw [hT_eq]; refine ⟨hC₀_U heC₀, ?_⟩
    rintro ⟨D', rfl⟩
    by_cases hDD' : D' = D_excl
    · exact hx_not_C₀ (hDD' ▸ heC₀)
    · exact hx_not D'
        (mem_sUnion.mpr ⟨D_excl.1, ⟨D_excl.2, fun h ↦ hDD' (Subtype.ext h.symm)⟩, heD⟩)
  let S := T \ {e}
  have hX_sdiff_cl : Set.range x \ {x D_excl} ⊆ M.closure S := by
    rintro _ ⟨⟨D, rfl⟩, hneD⟩
    have hDD : D ≠ D_excl := fun hEq ↦ hneD (congrArg x hEq)
    have hdiff : D.1 \ {x D} ⊆ S := fun z ⟨hzD, hzne⟩ ↦ ⟨by
      rw [hT_eq]; refine ⟨mem_sUnion.mpr ⟨D.1, D.2, hzD⟩, ?_⟩
      rintro ⟨D', rfl⟩
      by_cases hDD' : D' = D
      · exact hzne (congrArg x hDD')
      · exact hx_not D' (mem_sUnion.mpr ⟨D.1, ⟨D.2, fun h ↦ hDD' (Subtype.ext h.symm)⟩, hzD⟩),
      fun hze ↦ hnot (mem_sUnion.mpr ⟨D.1, ⟨D.2, fun hEq ↦ hDD (Subtype.ext hEq)⟩, hze ▸ hzD⟩)⟩
    exact M.closure_subset_closure hdiff
      ((h𝒞'.isCircuit D.2).mem_closure_sdiff_singleton_of_mem (hx_mem D))
  have hU_sub_E : ⋃₀ 𝒞' ⊆ M.E := sUnion_subset fun D hD ↦ (h𝒞'.isCircuit hD).subset_ground
  have hC₀_sdiff_cl : C₀ \ {e} ⊆ M.closure S := fun z ⟨hzC₀, hzne⟩ ↦ by
    by_cases hzX : z ∈ Set.range x
    · exact hX_sdiff_cl ⟨hzX, fun hEq ↦ hx_not_C₀ (hEq ▸ hzC₀)⟩
    · exact M.mem_closure_of_mem' ⟨by rw [hT_eq]; exact ⟨hC₀_U hzC₀, hzX⟩, hzne⟩
        (hU_sub_E (hC₀_U hzC₀))
  have hT_cl_S : T ⊆ M.closure S := fun z hzT ↦ by
    by_cases hze : z = e
    · exact hze ▸ M.closure_subset_closure_of_subset_closure hC₀_sdiff_cl
        (hC₀.mem_closure_sdiff_singleton_of_mem heC₀)
    · exact M.mem_closure_of_mem' ⟨hzT, hze⟩ (hU_sub_E ((hT_eq ▸ hzT).1))
  have hT_fin : T.Finite := h𝒞'.sUnion_finite.subset (hT_eq ▸ sdiff_subset)
  have hrk_le : M.rk T ≤ S.ncard := (M.rk_mono hT_cl_S).trans
    ((M.rk_closure_eq S).trans_le (rk_le_ncard hT_fin.sdiff))
  have hS_card := ncard_sdiff_singleton_add_one heT hT_fin
  dsimp only [S] at hrk_le; omega

/-- **Proposition `perfect`**: for every prime $p$, $n \ge 3$, $j \ge 2$ (in fact all $j > 0$),
and positive divisor $i \mid j$, the matroid $N(n, j, p, \mathrm{PG}((j/i) - 1, p^i))$ satisfies
the circuit-closure condition `(*)` on $M(K_n^{\mathbb{Z}_p^j})$. -/
theorem cycleProjMatroid_satisfiesCircuitClosure (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i)
    (hij : i ∣ j) (hj : 0 < j) :
    SatisfiesCircuitClosure
      (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid
      (cycleProjMatroid n j p i hi hij hj
        (projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i))) := by
  classical
  let Γ := Multiplicative (Fin j → ZMod p)
  let G := completeLabeledGraph n Γ
  let M := G.cycleMatroid
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  let K := projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i)
  let N := cycleProjMatroid n j p i hi hij hj K
  have hdir : ∀ e ∈ E(G), G.IsLink e (canonicalDir n Γ e).1 (canonicalDir n Γ e).2 :=
    fun e _ ↦ canonicalDir_isLink n Γ e
  have hK_univ : K.E = Set.univ := projGeomMatroid_ground _ _
  refine ⟨cycleProjMatroid_ground n j p i hi hij hj K, fun 𝒞' h𝒞' ↦ ?_⟩
  suffices hind : ∀ (k : ℕ) (𝒞' : Set (Set (LabeledEdge n Γ))),
      IsPerfectCircuitSet M 𝒞' → 𝒞'.ncard = k →
      ∀ {C : Set (LabeledEdge n Γ)}, M.IsCircuit C → C ⊆ ⋃₀ 𝒞' → C ∈ N.closure 𝒞' from
    fun C hC hsub ↦ hind 𝒞'.ncard 𝒞' h𝒞' rfl hC hsub
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro 𝒞' h𝒞' hk C hC hCsub
    have hCE : C ∈ N.E := by dsimp only [N]; rw [cycleProjMatroid_ground]; exact hC
    by_cases hC_in : C ∈ 𝒞'
    · exact N.mem_closure_of_mem' hC_in hCE
    by_cases hC_bal : C ∈ completeBalancedCycles n Γ
    · have hloop : N.IsLoop C :=
        (cycleProjMatroid_isLoop_iff_of_loopless n j p i hi hij hj hK_univ hC).mpr hC_bal
      exact N.closure_subset_closure (empty_subset 𝒞') (hloop.mem_closure ∅)
    by_cases hex_sub : ∃ D ∈ 𝒞', C ⊆ ⋃₀ (𝒞' \ {D})
    · obtain ⟨D, hD𝒞', hCsub'⟩ := hex_sub
      have hcard_lt : (𝒞' \ {D}).ncard < k := by
        rw [← hk]; exact ncard_sdiff_singleton_lt_of_mem hD𝒞' h𝒞'.finite
      exact N.closure_subset_closure sdiff_subset
        (ih _ hcard_lt (𝒞' \ {D}) (isPerfectCircuitSet_subset h𝒞' sdiff_subset) rfl hC hCsub')
    push Not at hex_sub
    have hpriv : ∀ D ∈ 𝒞', ∃ e, e ∈ D ∩ C ∧ e ∉ ⋃₀ (𝒞' \ {D}) := fun D hD ↦ by
      by_contra! hno; refine hex_sub D hD fun e heC ↦ ?_
      obtain ⟨D', hD'𝒞', heD'⟩ := mem_sUnion.mp (hCsub heC)
      by_cases hEq : D' = D
      · exact hno e ⟨hEq ▸ heD', heC⟩
      · exact mem_sUnion.mpr ⟨D', ⟨hD'𝒞', hEq⟩, heD'⟩
    let x : 𝒞' → LabeledEdge n Γ := fun D ↦ (hpriv D.1 D.2).choose
    have hx_mem : ∀ D : 𝒞', x D ∈ D.1 ∩ C := fun D ↦ (hpriv D.1 D.2).choose_spec.1
    have hx_not : ∀ D : 𝒞', x D ∉ ⋃₀ (𝒞' \ {D.1}) := fun D ↦ (hpriv D.1 D.2).choose_spec.2
    have hx_inj : Function.Injective x := fun D₁ D₂ hEq ↦ by_contra fun hne ↦
      hx_not D₂ (hEq ▸ mem_sUnion.mpr ⟨D₁.1, ⟨D₁.2, fun h ↦ hne (Subtype.ext h)⟩, (hx_mem D₁).1⟩)
    let X : Set (LabeledEdge n Γ) := Set.range x
    have hX_card : X.ncard = 𝒞'.ncard := by
      have _ : Finite 𝒞' := h𝒞'.finite.to_subtype
      dsimp only [X]
      rw [← image_univ, ncard_image_of_injective _ hx_inj, ncard_univ, Nat.card_coe_set_eq]
    have hX_sub_C : X ⊆ C := by rintro _ ⟨D, rfl⟩; exact (hx_mem D).2
    have hX_sub_U : X ⊆ ⋃₀ 𝒞' := hX_sub_C.trans hCsub
    have hcard_ge2 : 2 ≤ 𝒞'.ncard := by
      by_contra hlt2
      rcases Nat.eq_or_lt_of_le (by omega : 𝒞'.ncard ≤ 1) with h1 | h0
      · obtain ⟨D₀, rfl⟩ := ncard_eq_one.mp h1; rw [sUnion_singleton] at hCsub
        exact hC_in
          ((h𝒞'.isCircuit (mem_singleton D₀)).eq_of_dep_subset hC.dep hCsub ▸ mem_singleton D₀)
      · obtain ⟨e, heC⟩ := hC.nonempty
        have hemp : 𝒞' = ∅ := (ncard_eq_zero h𝒞'.finite).mp (by omega)
        have := hCsub heC; simp [hemp] at this
    let T : Set (LabeledEdge n Γ) := (⋃₀ 𝒞') \ X
    have hT_sub_U : T ⊆ ⋃₀ 𝒞' := sdiff_subset
    obtain ⟨hT_ind, hU_cl_T, hrk_T_card⟩ :=
      transversal_sdiff_indep_and_span h𝒞' (fun D ↦ (hx_mem D).1) hx_not
    have hX_cl_T : X ⊆ M.closure T := hX_sub_U.trans hU_cl_T
    have hT_card : T.ncard = M.rk T := hrk_T_card.symm
    have hF : (G.restrict T).IsForest := (cycleMatroid_indep_iff.mp hT_ind).2
    obtain ⟨u₀, _, p₀, hp₀, hp₀C⟩ := cycleMatroid_isCircuit_iff.mp hC
    have hp₀_edges : walkEdgeSet p₀ = C := hp₀C
    obtain ⟨D₀⟩ : Nonempty 𝒞' := nonempty_coe_sort.mpr (nonempty_of_ncard_ne_zero (by omega))
    let e₀ := x D₀
    have he₀X : e₀ ∈ X := ⟨D₀, rfl⟩
    have he₀C : e₀ ∈ C := hX_sub_C he₀X
    let v₁₀ := (canonicalDir n Γ e₀).1
    let v₂₀ := (canonicalDir n Γ e₀).2
    have he₀_link : G.IsLink e₀ v₁₀ v₂₀ := canonicalDir_isLink n Γ e₀
    have hv₁₂_ne : v₁₀ ≠ v₂₀ := fun hEq ↦ by
      have hdiag : e₀.1.1 = s(v₁₀, v₁₀) := hEq ▸ he₀_link
      exact e₀.1.2 (hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hv₁₀_p₀ : v₁₀ ∈ p₀.support :=
      p₀.mem_support_of_isLink_of_mem_edges he₀_link (mem_walkEdgeSet_iff.mp (hp₀_edges ▸ he₀C))
    have hv₂₀_p₀ : v₂₀ ∈ p₀.support :=
      p₀.mem_support_of_isLink_of_mem_edges he₀_link.symm
        (mem_walkEdgeSet_iff.mp (hp₀_edges ▸ he₀C))
    have he₀_not_T : e₀ ∉ T := fun h ↦ h.2 he₀X
    have he₀_reach : (G.restrict T).Reachable v₁₀ v₂₀ := by
      refine hF.reachable_restrict_of_not_isForest_insert he₀_link he₀_not_T fun hF1 ↦ ?_
      have hInd1 : M.Indep (insert e₀ T) := cycleMatroid_indep_iff.mpr ⟨subset_univ _, hF1⟩
      exact ((hT_ind.insert_indep_iff_of_notMem he₀_not_T).mp hInd1).2 (hX_cl_T he₀X)
    obtain ⟨P_T, hPT_path⟩ := he₀_reach.exists_isPath
    let P : G.Walk v₁₀ v₂₀ := P_T.mapLe restrict_le
    have hP_path : P.IsPath := hPT_path.mapLe restrict_le
    have hP_T : walkEdgeSet P ⊆ T := fun f hf ↦ by
      rw [mem_walkEdgeSet_iff, Walk.edges_mapLe_eq_edges] at hf
      exact (P_T.edges_subset_edgeSet hf).2
    have hex_out : ∃ f ∈ P.edges, f ∉ C := by
      by_contra! hallC
      have hP_sdiff : walkEdgeSet P ⊆ C \ X := fun f hf ↦ ⟨hallC f hf, (hP_T hf).2⟩
      have hC₀ : M.IsCircuit (insert e₀ (walkEdgeSet P)) := by
        have := path_pair_isCircuit (mem_univ v₁₀) hv₁₂_ne (he₀_link.isPath_toWalk_iff.mpr hv₁₂_ne)
          hP_path (fun w hw _ ↦ by
            simp only [IsLink.toWalk_eq_cons, Walk.support_cons, Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hw; exact hw)
          (disjoint_left.mpr fun f hf hP' ↦ by
            simp only [mem_walkEdgeSet_iff, IsLink.toWalk_eq_cons, Walk.edges_cons,
              Walk.edges_nil, List.mem_singleton] at hf
            exact he₀_not_T (hf ▸ hP_T hP'))
        have heq : walkEdgeSet he₀_link.toWalk ∪ walkEdgeSet P = insert e₀ (walkEdgeSet P) := by
          ext f; simp [IsLink.toWalk_eq_cons]
        rwa [heq] at this
      have hEqC : insert e₀ (walkEdgeSet P) = C :=
        hC.eq_of_dep_subset hC₀.dep (insert_subset he₀C hallC)
      have hX_le1 : X.ncard ≤ 1 := by
        have hsub1 : X ⊆ {e₀} := fun f hfX ↦ mem_singleton_iff.mpr
          ((mem_insert_iff.mp (hEqC ▸ hX_sub_C hfX)).resolve_right fun hfP ↦ (hP_sdiff hfP).2 hfX)
        rw [← ncard_singleton e₀]; exact ncard_le_ncard hsub1 (finite_singleton e₀)
      omega
    obtain ⟨v₁, m₀, p_pre, f₀, hf₀, p_post, hP_eq, hpre_C, hf₀_not_C⟩ :=
      splitFirstNotMem C P hex_out
    have hv₁_p₀ : v₁ ∈ p₀.support :=
      mem_support_of_walkEdgeSet_subset hv₁₀_p₀ (fun f hf ↦ hp₀_edges ▸ hpre_C f hf)
        p_pre.end_mem_support
    have h_app : (p_pre.append (Walk.cons f₀ hf₀ p_post)).IsPath := hP_eq ▸ hP_path
    rw [Walk.isPath_def, Walk.support_append] at h_app
    have hpost_p : p_post.IsPath := (Walk.isPath_def _).mpr (List.nodup_append.mp h_app).2.1
    have hv₁_not_post : v₁ ∉ p_post.support := fun h ↦
      (List.nodup_append.mp h_app).2.2 v₁ p_pre.end_mem_support v₁ h rfl
    obtain ⟨v₁', q_seg, hq_path, hv₁'_p₀, hq_inter, hq_supp, hq_edges⟩ :=
      exists_initialSegment_to_set (S := {x | x ∈ p₀.support}) p_post hpost_p hv₂₀_p₀
    let P' : G.Walk v₁ v₁' := Walk.cons f₀ hf₀ q_seg
    have hP'_path : P'.IsPath := (Walk.isPath_cons f₀ hf₀ q_seg).mpr
      ⟨hq_path, fun hmem ↦ hv₁_not_post (hq_supp hmem)⟩
    have hv₁v₁'_ne : v₁ ≠ v₁' := fun hEq ↦ hv₁_not_post (hq_supp (hEq ▸ q_seg.end_mem_support))
    have hP'_T : walkEdgeSet P' ⊆ T := fun f hf ↦ hP_T (by
      rw [mem_walkEdgeSet_iff, hP_eq, Walk.edges_append, Walk.edges_cons]
      rw [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons] at hf
      exact hf.elim (fun h ↦ List.mem_append_right _ (h ▸ List.mem_cons_self))
        (fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ (hq_edges h))))
    have hP'_disj_C : Disjoint (walkEdgeSet P') C := by
      rw [disjoint_left]; intro f hfP' hfC
      rw [mem_walkEdgeSet_iff, Walk.edges_cons, List.mem_cons] at hfP'
      rcases hfP' with rfl | hfq
      · exact hf₀_not_C hfC
      · obtain ⟨a, b, hab, q₁, q₂, hqeq⟩ := Walk.mem_edges_iff_exists_append.mp hfq
        have ha_q : a ∈ q_seg.support := by
          rw [hqeq, Walk.support_append, Walk.support_cons]; simp
        have ha_p₀ : a ∈ p₀.support :=
          p₀.mem_support_of_isLink_of_mem_edges hab (mem_walkEdgeSet_iff.mp (hp₀_edges ▸ hfC))
        have hav₁' : a ≠ v₁' := fun hEq ↦ by
          subst hEq; have hnd := hq_path.support_nodup
          rw [hqeq, Walk.support_append, Walk.support_cons] at hnd
          exact List.disjoint_of_nodup_append hnd q₁.end_mem_support (by simp [q₂.end_mem_support])
        exact hq_inter a ha_q hav₁' ha_p₀
    obtain ⟨P₁, P₂, hP₁_path, hP₂_path, hint₁₂, hed₁₂, hP₁₂_eq⟩ :=
      split_isCycle_at_vertices p₀ hp₀ hv₁_p₀ hv₁'_p₀ hv₁v₁'_ne
    have hP₁₂_C : walkEdgeSet P₁ ∪ walkEdgeSet P₂ = C := by
      change walkEdgeSet P₁ ∪ walkEdgeSet P₂ = walkEdgeSet p₀ at hP₁₂_eq; rwa [hp₀_edges] at hP₁₂_eq
    have hint_P' : ∀ {Q : G.Walk v₁ v₁'}, walkEdgeSet Q ⊆ C → P'.InternallyDisjoint Q := by
      intro Q hQC w hwP' hwQ
      by_cases hwv₁ : w = v₁; · exact Or.inl hwv₁
      by_cases hwv₁' : w = v₁'; · exact Or.inr hwv₁'
      have hw_q : w ∈ q_seg.support :=
        (List.mem_cons.mp (by simpa [P', Walk.support_cons] using hwP')).resolve_left hwv₁
      have hQ_p₀ : walkEdgeSet Q ⊆ walkEdgeSet p₀ := by rw [hp₀_edges]; exact hQC
      exact (hq_inter w hw_q hwv₁' (mem_support_of_walkEdgeSet_subset hv₁_p₀ hQ_p₀ hwQ)).elim
    have hint₁' : P₁.InternallyDisjoint P' := (hint_P' (hP₁₂_C ▸ subset_union_left)).symm
    have hint₂' : P'.InternallyDisjoint P₂ := hint_P' (hP₁₂_C ▸ subset_union_right)
    have hdisj₁' : Disjoint (walkEdgeSet P₁) (walkEdgeSet P') :=
      ((hP₁₂_C ▸ hP'_disj_C).mono_right subset_union_left).symm
    have hdisj₂' : Disjoint (walkEdgeSet P') (walkEdgeSet P₂) :=
      (hP₁₂_C ▸ hP'_disj_C).mono_right subset_union_right
    let C₁ := walkEdgeSet P₁ ∪ walkEdgeSet P'
    let C₂ := walkEdgeSet P' ∪ walkEdgeSet P₂
    have hC₁ : M.IsCircuit C₁ :=
      path_pair_isCircuit (mem_univ v₁) hv₁v₁'_ne hP₁_path hP'_path hint₁' hdisj₁'
    have hC₂ : M.IsCircuit C₂ :=
      path_pair_isCircuit (mem_univ v₁) hv₁v₁'_ne hP'_path hP₂_path hint₂' hdisj₂'
    have hex₁ : ∃ e₁ ∈ walkEdgeSet P₁, e₁ ∈ X := by
      by_contra! hnoX; exact hC₁.not_indep (hT_ind.subset (union_subset
        (fun e he ↦ ⟨hCsub (hP₁₂_C ▸ Or.inl he), hnoX e he⟩) hP'_T))
    have hex₂ : ∃ e₂ ∈ walkEdgeSet P₂, e₂ ∈ X := by
      by_contra! hnoX; exact hC₂.not_indep (hT_ind.subset (union_subset hP'_T
        (fun e he ↦ ⟨hCsub (hP₁₂_C ▸ Or.inr he), hnoX e he⟩)))
    obtain ⟨e₁, he₁P₁, D₁, rfl⟩ := hex₁
    obtain ⟨e₂, he₂P₂, D₂, rfl⟩ := hex₂
    have hx₂_not_C₁ : x D₂ ∉ C₁ := by
      rintro (h1 | h2); · exact disjoint_left.mp hed₁₂ h1 he₂P₂
      · exact (hP'_T h2).2 ⟨D₂, rfl⟩
    have hx₁_not_C₂ : x D₁ ∉ C₂ := by
      rintro (h1 | h2); · exact (hP'_T h1).2 ⟨D₁, rfl⟩
      · exact disjoint_left.mp hed₁₂ he₁P₁ h2
    have hC₁_sub_sdiff : C₁ ⊆ ⋃₀ (𝒞' \ {D₂.1}) :=
      circuit_subset_sUnion_sdiff_of_disjoint_private h𝒞' (fun D ↦ (hx_mem D).1) hx_not
        rfl hT_card.symm hC₁
        (union_subset (fun _ h ↦ hCsub (hP₁₂_C ▸ Or.inl h)) (fun _ h ↦ hT_sub_U (hP'_T h)))
        hx₂_not_C₁
    have hC₂_sub_sdiff : C₂ ⊆ ⋃₀ (𝒞' \ {D₁.1}) :=
      circuit_subset_sUnion_sdiff_of_disjoint_private h𝒞' (fun D ↦ (hx_mem D).1) hx_not
        rfl hT_card.symm hC₂
        (union_subset (fun _ h ↦ hT_sub_U (hP'_T h)) (fun _ h ↦ hCsub (hP₁₂_C ▸ Or.inr h)))
        hx₁_not_C₂
    have hC₁_cl : C₁ ∈ N.closure 𝒞' := N.closure_subset_closure sdiff_subset
      (ih _ (by rw [← hk]; exact ncard_sdiff_singleton_lt_of_mem D₂.2 h𝒞'.finite)
        (𝒞' \ {D₂.1}) (isPerfectCircuitSet_subset h𝒞' sdiff_subset) rfl hC₁ hC₁_sub_sdiff)
    have hC₂_cl : C₂ ∈ N.closure 𝒞' := N.closure_subset_closure sdiff_subset
      (ih _ (by rw [← hk]; exact ncard_sdiff_singleton_lt_of_mem D₁.2 h𝒞'.finite)
        (𝒞' \ {D₁.1}) (isPerfectCircuitSet_subset h𝒞' sdiff_subset) rfl hC₂ hC₂_sub_sdiff)
    have hC_cl_pair : C ∈ N.closure {C₁, C₂} := by
      let γ₁ := walkGain (canonicalGain n Γ) (toOrientedWalk (dir := canonicalDir n Γ) P₁)
      let γ' := walkGain (canonicalGain n Γ) (toOrientedWalk (dir := canonicalDir n Γ) P')
      let γ₂ := walkGain (canonicalGain n Γ) (toOrientedWalk (dir := canonicalDir n Γ) P₂)
      have hgain_pair : ∀ {Q₁ Q₂ : G.Walk v₁ v₁'}, Q₁.IsPath → Q₂.IsPath →
          Q₁.InternallyDisjoint Q₂ → Disjoint (walkEdgeSet Q₁) (walkEdgeSet Q₂) →
          walkGain (canonicalGain n Γ) (toOrientedWalk (dir := canonicalDir n Γ) Q₁) *
            (walkGain (canonicalGain n Γ) (toOrientedWalk (dir := canonicalDir n Γ) Q₂))⁻¹ ∈
            cycleGains G (canonicalDir n Γ) (canonicalGain n Γ)
              (walkEdgeSet Q₁ ∪ walkEdgeSet Q₂) := by
        intro Q₁ Q₂ hQ₁ hQ₂ hintQ hdisjQ
        refine ⟨toOrientedWalk (dir := canonicalDir n Γ) (Q₁.append Q₂.reverse), ?_, ?_⟩
        · have hscw := toOrientedWalk_isSimpleClosedWalk hdir
            (path_pair_isCycle hv₁v₁'_ne hQ₁ hQ₂ hintQ hdisjQ)
          rwa [walkEdgeSet_append, walkEdgeSet_reverse] at hscw
        · rw [toOrientedWalk_append, walkGain_append,
            toOrientedWalk_reverse_of_isPath hdir hQ₂, walkGain_reverse_rev]
      have hgain_C : γ₁ * γ₂⁻¹ ∈ cycleGains G (canonicalDir n Γ) (canonicalGain n Γ) C := by
        rw [← hP₁₂_C]; exact hgain_pair hP₁_path hP₂_path hint₁₂ hed₁₂
      have hgain_C₁ : γ₁ * γ'⁻¹ ∈ cycleGains G (canonicalDir n Γ) (canonicalGain n Γ) C₁ :=
        hgain_pair hP₁_path hP'_path hint₁' hdisj₁'
      have hgain_C₂ : γ' * γ₂⁻¹ ∈ cycleGains G (canonicalDir n Γ) (canonicalGain n Γ) C₂ :=
        hgain_pair hP'_path hP₂_path hint₂' hdisj₂'
      let f := elemAbelianToFieldVec p j i hi hij
      have hv_lin : f (γ₁ * γ₂⁻¹) = f (γ₁ * γ'⁻¹) + f (γ' * γ₂⁻¹) := by
        dsimp only [f]
        rw [elemAbelianToFieldVec_mul, elemAbelianToFieldVec_mul, elemAbelianToFieldVec_mul,
          elemAbelianToFieldVec_inv, elemAbelianToFieldVec_inv]
        abel
      have hv_ne : f (γ₁ * γ₂⁻¹) ≠ 0 := elemAbelianToFieldVec_ne_zero p j i hi hij
        (ne_one_of_mem_cycleGains_of_not_balanced hC hC_bal hgain_C)
      have hC₁E : C₁ ∈ N.E := by dsimp only [N]; rw [cycleProjMatroid_ground]; exact hC₁
      have hC₂E : C₂ ∈ N.E := by dsimp only [N]; rw [cycleProjMatroid_ground]; exact hC₂
      have hpair_sub : ({C₁, C₂} : Set _) ⊆ N.E :=
        insert_subset hC₁E (singleton_subset_iff.mpr hC₂E)
      rw [N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set {C₁, C₂}) hCE,
        cycleProjMatroid_rk_eq n j p i hi hij hj K (insert_subset hCE hpair_sub),
        cycleProjMatroid_rk_eq n j p i hi hij hj K hpair_sub]
      have himg_of_eq : ∀ {D₀ : Set (LabeledEdge n Γ)}, D₀ ∈ ({C₁, C₂} : Set _) →
          D₀ ∉ completeBalancedCycles n Γ →
          cycleProjMap n j p i hi hij hj C = cycleProjMap n j p i hi hij hj D₀ →
          cycleProjMap n j p i hi hij hj ''
            {D ∈ insert C ({C₁, C₂} : Set _) | D ∉ completeBalancedCycles n Γ} =
          cycleProjMap n j p i hi hij hj ''
            {D ∈ ({C₁, C₂} : Set _) | D ∉ completeBalancedCycles n Γ} := by
        intro D₀ hD₀ hD₀b hg_eq; ext q
        simp only [mem_image, mem_ofPred_eq, mem_insert_iff]
        refine ⟨?_, fun ⟨D, ⟨hD, hDb⟩, hq⟩ ↦ ⟨D, ⟨Or.inr hD, hDb⟩, hq⟩⟩
        rintro ⟨D, ⟨rfl | hD, hDb⟩, rfl⟩
        · exact ⟨D₀, ⟨hD₀, hD₀b⟩, hg_eq.symm⟩
        · exact ⟨D, ⟨hD, hDb⟩, rfl⟩
      have hbal_gain : ∀ {D g}, D ∈ completeBalancedCycles n Γ →
          g ∈ cycleGains G (canonicalDir n Γ) (canonicalGain n Γ) D → g = 1 := fun hDb hg ↦ by
        rcases cycleGains_subsingleton_up_to_inv hdir (canonicalGain n Γ) hDb.2 hg with
          h | h <;> simp_all
      by_cases hC₁_bal : C₁ ∈ completeBalancedCycles n Γ
      · have hv_eq : f (γ₁ * γ₂⁻¹) = f (γ' * γ₂⁻¹) := by
          rw [hv_lin, hbal_gain hC₁_bal hgain_C₁]; dsimp only [f]
          rw [elemAbelianToFieldVec_one, zero_add]
        have hC₂_nbal : C₂ ∉ completeBalancedCycles n Γ := fun hC₂b ↦ hv_ne (by
          rw [hv_eq, hbal_gain hC₂b hgain_C₂]; exact elemAbelianToFieldVec_one p j i hi hij)
        have hg_eq : cycleProjMap n j p i hi hij hj C = cycleProjMap n j p i hi hij hj C₂ := by
          rw [cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC hC_bal hgain_C,
            cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC₂ hC₂_nbal hgain_C₂]
          congr 1
        rw [himg_of_eq (Or.inr rfl) hC₂_nbal hg_eq]
      · by_cases hC₂_bal : C₂ ∈ completeBalancedCycles n Γ
        · have hv_eq : f (γ₁ * γ₂⁻¹) = f (γ₁ * γ'⁻¹) := by
            rw [hv_lin, hbal_gain hC₂_bal hgain_C₂]; dsimp only [f]
            rw [elemAbelianToFieldVec_one, add_zero]
          have hg_eq : cycleProjMap n j p i hi hij hj C = cycleProjMap n j p i hi hij hj C₁ := by
            rw [cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC hC_bal hgain_C,
              cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC₁ hC₁_bal hgain_C₁]
            congr 1
          rw [himg_of_eq (Or.inl rfl) hC₁_bal hg_eq]
        · have hs1 : {D ∈ insert C ({C₁, C₂} : Set _) | D ∉ completeBalancedCycles n Γ} =
              insert C {C₁, C₂} := by
            ext D; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> assumption⟩⟩
          have hs2 : {D ∈ ({C₁, C₂} : Set _) | D ∉ completeBalancedCycles n Γ} = {C₁, C₂} := by
            ext D; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> assumption⟩⟩
          rw [hs1, hs2, image_insert_eq, image_pair]
          set pC := cycleProjMap n j p i hi hij hj C
          set p₁ := cycleProjMap n j p i hi hij hj C₁
          set p₂ := cycleProjMap n j p i hi hij hj C₂
          have hv₁_ne := elemAbelianToFieldVec_ne_zero p j i hi hij
            (ne_one_of_mem_cycleGains_of_not_balanced hC₁ hC₁_bal hgain_C₁)
          have hv₂_ne := elemAbelianToFieldVec_ne_zero p j i hi hij
            (ne_one_of_mem_cycleGains_of_not_balanced hC₂ hC₂_bal hgain_C₂)
          have hpC_eq := cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC hC_bal hgain_C
          have hp₁_eq :=
            cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC₁ hC₁_bal hgain_C₁
          have hp₂_eq :=
            cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC₂ hC₂_bal hgain_C₂
          obtain ⟨c, hc⟩ :=
            Projectivization.exists_smul_eq_mk_rep (GaloisField p i) (f (γ₁ * γ₂⁻¹)) hv_ne
          obtain ⟨c₁, hc₁⟩ :=
            Projectivization.exists_smul_eq_mk_rep (GaloisField p i) (f (γ₁ * γ'⁻¹)) hv₁_ne
          obtain ⟨c₂, hc₂⟩ :=
            Projectivization.exists_smul_eq_mk_rep (GaloisField p i) (f (γ' * γ₂⁻¹)) hv₂_ne
          have hrep_comb : pC.rep = (c.1 * c₁⁻¹.1) • p₁.rep + (c.1 * c₂⁻¹.1) • p₂.rep := by
            dsimp only [pC, p₁, p₂]
            rw [hpC_eq, hp₁_eq, hp₂_eq, ← hc, ← hc₁, ← hc₂, hv_lin, smul_add]
            simp only [Units.smul_def, smul_smul, mul_assoc, Units.inv_mul, mul_one]
          have hpC_cl : pC ∈ K.closure {p₁, p₂} := by
            rw [mem_projGeomMatroid_closure_iff, hrep_comb]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₁, Or.inl rfl, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₂, Or.inr rfl, rfl⟩))
          exact (K.mem_closure_iff_rk_insert_eq (K.isRkFinite_set {p₁, p₂}) (mem_univ pC)).mp
            hpC_cl
    exact N.closure_subset_closure_of_subset_closure
      (insert_subset hC₁_cl (singleton_subset_iff.mpr hC₂_cl)) hC_cl_pair

/-- Corollary of `cycleProjMatroid_satisfiesCircuitClosure` and `project_satisfiesCircuitClosure`:
for any quotient `K'` of $\mathrm{PG}((j/i) - 1, p^i)$, `cycleProjMatroid n j p i hi hij hj K'`
satisfies condition `(*)` on $M(K_n^{\mathbb{Z}_p^j})$. -/
theorem cycleProjMatroid_satisfiesCircuitClosure_of_isQuotient (n j p i : ℕ) [Fact p.Prime]
    (hi : 0 < i) (hij : i ∣ j) (hj : 0 < j)
    {K' : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))}
    (hq : K'.IsQuotient (projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i))) :
    SatisfiesCircuitClosure
      (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid
      (cycleProjMatroid n j p i hi hij hj K') :=
  project_satisfiesCircuitClosure (cycleProjMatroid_satisfiesCircuitClosure n j p i hi hij hj)
    (cycleProjMatroid_isQuotient n j p i hi hij hj hq)

private lemma cycleProjMap_surj_of_three_le {n j p i : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (hi : 0 < i) (hij : i ∣ j) (hj : 0 < j) :
    Set.univ ⊆ cycleProjMap n j p i hi hij hj ''
      {C ∈ (cycleProjMatroid n j p i hi hij hj
          (projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i))).E |
        C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} := by
  let Γ := Multiplicative (Fin j → ZMod p)
  let G := completeLabeledGraph n Γ
  have hdir : ∀ e ∈ E(G), G.IsLink e (canonicalDir n Γ e).1 (canonicalDir n Γ e).2 :=
    fun e _ ↦ canonicalDir_isLink n Γ e
  intro q _
  let α : Γ := Multiplicative.ofAdd ((elemAbelianLinearEquiv p j i hi hij).symm q.rep)
  have hα_ne : α ≠ 1 := fun h1 ↦ by
    have h2 : (elemAbelianLinearEquiv p j i hi hij).symm q.rep = 0 := by
      simpa [α] using congrArg Multiplicative.toAdd h1
    exact q.rep_ne_zero ((elemAbelianLinearEquiv p j i hi hij).symm.injective
      (h2.trans (map_zero _).symm))
  have hfα : elemAbelianToFieldVec p j i hi hij α = q.rep :=
    (elemAbelianLinearEquiv p j i hi hij).apply_symm_apply q.rep
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have h01 : v₀ < v₁ := by simp [v₀, v₁]
  have h12 : v₁ < v₂ := by simp [v₁, v₂]
  have h02 : v₀ < v₂ := h01.trans h12
  have hv01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  have hv12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₁, v₂] at this; omega
  have hv02 : v₀ ≠ v₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₂] at this; omega
  let e₀₁ := labeledEdge v₀ v₁ (ne_of_lt h01) α
  let e₁₂ := labeledEdge v₁ v₂ (ne_of_lt h12) (1 : Γ)
  let e₀₂ := labeledEdge v₀ v₂ (ne_of_lt h02) (1 : Γ)
  let C : Set (LabeledEdge n Γ) := {e₀₁, e₁₂, e₀₂}
  have hne₀₁_₁₂ : e₀₁ ≠ e₁₂ := fun hEq ↦ by
    have hs : (s(v₀, v₁) : Sym2 (Fin n)) = s(v₁, v₂) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs; omega
  have hne₁₂_₀₂ : e₁₂ ≠ e₀₂ := fun hEq ↦ by
    have hs : (s(v₁, v₂) : Sym2 (Fin n)) = s(v₀, v₂) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs; omega
  have hne₀₁_₀₂ : e₀₁ ≠ e₀₂ := fun hEq ↦ by
    have hs : (s(v₀, v₁) : Sym2 (Fin n)) = s(v₀, v₂) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs; omega
  let p_cyc : G.Walk v₀ v₀ :=
    Walk.cons e₀₁ (labeledEdge_isLink v₀ v₁ (ne_of_lt h01) α)
      (Walk.cons e₁₂ (labeledEdge_isLink v₁ v₂ (ne_of_lt h12) 1)
        (labeledEdge_isLink v₀ v₂ (ne_of_lt h02) 1).symm.toWalk)
  have hv_nd : [v₀, v₁, v₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    exact ⟨not_or.mpr ⟨hv01, hv02⟩, hv12, False.elim⟩
  have hp_isCyc : p_cyc.IsCycle := by
    simp only [p_cyc, IsLink.toWalk_eq_cons, Walk.isCycle_def, Walk.edges_cons, Walk.edges_nil,
      Walk.support_cons, Walk.support_nil, List.tail_cons, ne_eq, reduceCtorEq, not_false_eq_true,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      true_and]
    exact ⟨⟨not_or.mpr ⟨hne₀₁_₁₂, hne₀₁_₀₂⟩, hne₁₂_₀₂⟩,
      not_or.mpr ⟨hv12, hv01.symm⟩, hv02.symm⟩
  have hpC : walkEdgeSet p_cyc = C := by
    ext e; simp only [p_cyc, C, mem_walkEdgeSet_iff, IsLink.toWalk_eq_cons, Walk.edges_cons,
      Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff,
      mem_singleton_iff]; tauto
  have hC_circ : G.cycleMatroid.IsCircuit C :=
    cycleMatroid_isCircuit_iff.mpr ⟨v₀, mem_univ v₀, p_cyc, hp_isCyc, hpC⟩
  let s₀₁ : OrientedStep G (canonicalDir n Γ) := ⟨e₀₁, true, mem_univ _⟩
  let s₁₂ : OrientedStep G (canonicalDir n Γ) := ⟨e₁₂, true, mem_univ _⟩
  let s₂₀ : OrientedStep G (canonicalDir n Γ) := ⟨e₀₂, false, mem_univ _⟩
  have hs₀₁_src : s₀₁.src = v₀ := congrArg Prod.fst (canonicalDir_labeledEdge_of_lt h01 α)
  have hs₀₁_dst : s₀₁.dst = v₁ := congrArg Prod.snd (canonicalDir_labeledEdge_of_lt h01 α)
  have hs₁₂_src : s₁₂.src = v₁ := congrArg Prod.fst (canonicalDir_labeledEdge_of_lt h12 (1 : Γ))
  have hs₁₂_dst : s₁₂.dst = v₂ := congrArg Prod.snd (canonicalDir_labeledEdge_of_lt h12 (1 : Γ))
  have hs₂₀_src : s₂₀.src = v₂ := congrArg Prod.snd (canonicalDir_labeledEdge_of_lt h02 (1 : Γ))
  have hs₂₀_dst : s₂₀.dst = v₀ := congrArg Prod.fst (canonicalDir_labeledEdge_of_lt h02 (1 : Γ))
  have hgain : α ∈ cycleGains G (canonicalDir n Γ) (canonicalGain n Γ) C := by
    refine ⟨[s₀₁, s₁₂, s₂₀], ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [hs₀₁_dst, hs₁₂_src, hs₁₂_dst, hs₂₀_src]
    · simp [hs₀₁_src, hs₂₀_dst]
    · simp [s₀₁, s₁₂, s₂₀, hne₀₁_₁₂, hne₀₁_₀₂, hne₁₂_₀₂]
    · ext e; simp only [List.map_cons, List.map_nil, mem_ofPred_eq, List.mem_cons,
        List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff, s₀₁, s₁₂, s₂₀, C]
    · simp only [List.map_cons, List.map_nil, hs₀₁_src, hs₁₂_src, hs₂₀_src]; exact hv_nd
    · rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, stepGain_def, stepGain_def,
        stepGain_def]
      change α * (1 * (1⁻¹ * 1)) = α
      simp
  have hC_nbal : C ∉ completeBalancedCycles n Γ := fun hCb ↦ by
    rcases cycleGains_subsingleton_up_to_inv hdir (canonicalGain n Γ) hCb.2 hgain with
      h | h <;> simp_all
  have hCE : C ∈ (cycleProjMatroid n j p i hi hij hj
      (projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i))).E := by
    rw [cycleProjMatroid_ground]; exact hC_circ
  refine ⟨C, ⟨hCE, hC_nbal⟩, ?_⟩
  rw [cycleProjMap_eq_mk_of_mem_cycleGains n j p i hi hij hj hC_circ hC_nbal hgain]
  simp [hfα]

/-- **Theorem `groups construction`**: for every prime $p$, $n \ge 3$, $j \ge 2$, and
$1 \le i \le j$, taking $K$ to be the rank-$i$ truncation of $\mathrm{PG}(j - 1, p)$ (the
$(j - i)$-th truncation of $\mathrm{PG}(j - 1, p)$), the lift matroid
$M = M(K_n^{\mathbb{Z}_p^j})^{N(n, j, p, K)}$ is a rank-$i$ lift of $M(K_n^{\mathbb{Z}_p^j})$
such that a cycle of $K_n^{\mathbb{Z}_p^j}$ is a circuit of $M$ if and only if it is balanced. -/
theorem groups_construction (n j p i : ℕ) [Fact p.Prime] (hn : 3 ≤ n) (hj : 2 ≤ j)
    (hi1 : 1 ≤ i) (hij : i ≤ j) :
    let hi₀ : 0 < 1 := Nat.one_pos
    let hi₀j : 1 ∣ j := one_dvd j
    let hj₀ : 0 < j := by omega
    let K := (projGeomMatroid (GaloisField p 1) (Fin (j / 1) → GaloisField p 1)).truncation i
    let N := cycleProjMatroid n j p 1 hi₀ hi₀j hj₀ K
    let hN : SatisfiesCircuitClosure
        (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid N :=
      cycleProjMatroid_satisfiesCircuitClosure_of_isQuotient n j p 1 hi₀ hi₀j hj₀
        (truncation_isQuotient _ i)
    let M := liftMatroid
        (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid N hN
    M.IsLift (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid ∧
      M.rank =
        (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.rank + i ∧
      ∀ C, (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C →
        (M.IsCircuit C ↔ C ∈ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))) := by
  intro hi₀ hi₀j hj₀ K N hN M
  let Γ := Multiplicative (Fin j → ZMod p)
  let G := completeLabeledGraph n Γ
  let PG := projGeomMatroid (GaloisField p 1) (Fin (j / 1) → GaloisField p 1)
  have _ : G.cycleMatroid.Finite := ⟨Set.toFinite G.cycleMatroid.E⟩
  have hPG_rank : PG.rank = j := by
    rw [projGeomMatroid_rank_eq_finrank, Module.finrank_pi, Fintype.card_fin, Nat.div_one]
  have hsurj : cycleProjMap n j p 1 hi₀ hi₀j hj₀ ''
      {C ∈ N.E | C ∉ completeBalancedCycles n Γ} = Set.univ := by
    have hs := cycleProjMap_surj_of_three_le (p := p) hn hi₀ hi₀j hj₀
    dsimp only [N]
    rw [cycleProjMatroid_ground] at hs ⊢
    exact Subset.antisymm (subset_univ _) hs
  have hN_rank : N.rank = i := by
    rw [cycleProjMatroid_rank_eq, hsurj]; change (PG.truncation i).rk Set.univ = i
    rw [truncation_rk_eq,
      ← projGeomMatroid_ground (GaloisField p 1) (Fin (j / 1) → GaloisField p 1),
      rk_ground, hPG_rank]
    exact min_eq_right hij
  have _ : K.Loopless := loopless_iff_forall_not_isLoop.mpr fun e _ hl ↦ hl.dep.not_indep (by
    have hePG : e ∈ PG.E :=
      projGeomMatroid_ground (GaloisField p 1) (Fin (j / 1) → GaloisField p 1) ▸ mem_univ e
    rw [truncation_indep_iff, encard_singleton]
    exact ⟨(PG.isNonloop_of_loopless hePG).indep, Nat.one_le_cast.mpr hi1⟩)
  refine ⟨liftMatroid_isLift hN, by rw [liftMatroid_rank_eq hN, hN_rank], fun C hC ↦ ?_⟩
  rw [← cycleProjMatroid_isLoop_iff_of_loopless n j p 1 hi₀ hi₀j hj₀ (truncation_ground PG i) hC]
  have hC_sub_G : C ⊆ G.cycleMatroid.E := hC.subset_ground
  have hCE : C ∈ N.E := by dsimp only [N]; rw [cycleProjMatroid_ground]; exact hC
  have hrkC : G.cycleMatroid.rk C = C.ncard - 1 := by
    obtain ⟨e, he⟩ := hC.nonempty
    rw [← G.cycleMatroid.rk_closure_eq C, ← hC.closure_sdiff_singleton_eq e,
      G.cycleMatroid.rk_closure_eq, (hC.sdiff_singleton_indep he).rk_eq_ncard,
      ncard_sdiff_singleton_of_mem he]
  dsimp only [Γ, G] at hrkC
  have hC_card_pos : 1 ≤ C.ncard := hC.nonempty.ncard_pos hC.finite
  refine ⟨fun hCM ↦ ?_, fun hNloop ↦ ?_⟩
  · rw [← singleton_isCircuit, isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff,
      singleton_subset_iff]
    refine ⟨⟨fun hsing ↦ hCM.not_indep ((liftMatroid_indep_iff hN).mpr
      ⟨hC_sub_G, {C}, fun D hD ↦ ?_, hsing, by rw [ncard_singleton]; omega⟩), hCE⟩, fun x hx ↦ ?_⟩
    · rw [mem_singleton_iff.mp hD, G.cycleMatroid.restrict_isCircuit_iff hC_sub_G]
      exact ⟨hC, Subset.rfl⟩
    · rw [mem_singleton_iff.mp hx, Set.sdiff_self]; exact N.empty_indep
  · rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff]
    refine ⟨⟨fun hMind ↦ ?_, hC_sub_G⟩, fun e heC ↦ (liftMatroid_indep_iff hN).mpr
      ⟨sdiff_subset.trans hC_sub_G, ∅, fun _ h ↦ h.elim, N.empty_indep, ?_⟩⟩
    · obtain ⟨_, 𝒞', h𝒞'_circ, h𝒞'_ind, h𝒞'_card⟩ := (liftMatroid_indep_iff hN).mp hMind
      obtain ⟨D, rfl⟩ := ncard_eq_one.mp (by omega : 𝒞'.ncard = 1)
      obtain ⟨hDM, hDC⟩ := (G.cycleMatroid.restrict_isCircuit_iff hC_sub_G).mp
        (h𝒞'_circ D (mem_singleton D))
      rw [hC.eq_of_dep_subset hDM.dep hDC] at h𝒞'_ind
      exact hNloop.dep.not_indep h𝒞'_ind
    · rw [(hC.sdiff_singleton_indep heC).rk_eq_ncard, ncard_empty, add_zero]

end PerfectAndConstruction

section Conjecture

/-- **Section 4 Conjecture (`arXiv:2104.08257`, Section 4)**: for every prime $p$ and integers
$n \ge 3$ and $j \ge 2$, every lift $M$ of $M(K_n^{\mathbb{Z}_p^j})$ in which every balanced cycle
of $K_n^{\mathbb{Z}_p^j}$ is a circuit of $M$ is isomorphic to
$M(K_n^{\mathbb{Z}_p^j})^{N(n, j, p, K)}$ for some positive divisor $i \mid j$ and some
projection (quotient) $K$ of $\mathrm{PG}((j/i) - 1, p^i)$. -/
@[expose]
def GroupLiftCharacterizationConjecture : Prop :=
  ∀ (n j p : ℕ) [Fact p.Prime] (hj : 2 ≤ j), 3 ≤ n →
    ∀ (M : Matroid (LabeledEdge n (Multiplicative (Fin j → ZMod p)))),
      M.IsLift (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid →
      (∀ C ∈ completeBalancedCycles n (Multiplicative (Fin j → ZMod p)), M.IsCircuit C) →
      ∃ (i : ℕ) (hi : 0 < i) (hij : i ∣ j)
        (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i)))
        (hK : K.IsQuotient (projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i))),
        M.IsIso
          (liftMatroid (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid
            (cycleProjMatroid n j p i hi hij (Nat.lt_of_lt_of_le Nat.zero_lt_two hj) K)
            (cycleProjMatroid_satisfiesCircuitClosure_of_isQuotient n j p i hi hij
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hj) hK))

/-- Unfolding characterization of `GroupLiftCharacterizationConjecture`. -/
theorem groupLiftCharacterizationConjecture_def :
    GroupLiftCharacterizationConjecture ↔
      ∀ (n j p : ℕ) [Fact p.Prime] (hj : 2 ≤ j), 3 ≤ n →
        ∀ (M : Matroid (LabeledEdge n (Multiplicative (Fin j → ZMod p)))),
          M.IsLift (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid →
          (∀ C ∈ completeBalancedCycles n (Multiplicative (Fin j → ZMod p)), M.IsCircuit C) →
          ∃ (i : ℕ) (hi : 0 < i) (hij : i ∣ j)
            (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i)))
            (hK : K.IsQuotient
              (projGeomMatroid (GaloisField p i) (Fin (j / i) → GaloisField p i))),
            M.IsIso (liftMatroid
              (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid
              (cycleProjMatroid n j p i hi hij (Nat.lt_of_lt_of_le Nat.zero_lt_two hj) K)
              (cycleProjMatroid_satisfiesCircuitClosure_of_isQuotient n j p i hi hij
                (Nat.lt_of_lt_of_le Nat.zero_lt_two hj) hK)) := Iff.rfl

end Conjecture

end Papers.arxiv_2104_08257
