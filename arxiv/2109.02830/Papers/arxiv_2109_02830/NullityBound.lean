module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.PathCyclePendant

/-!
# Upper Bound on Signed Nullity via Pendant Count and Cyclomatic Number (Lemma 2.8)

Formalizes compiled Lemma 2.8 (`\label{le:2.9}`, Lean identifier `lemma_2_9`) of Yong Lu and
Qi Wu, *"The rank of a signed graph in terms of girth"* (`arXiv:2109.02830v1`), together with the
disconnected counterexample $2C_4$ showing necessity of connectedness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.lemma_2_9`, `lemma_2_9_int`: for every connected signed graph
  `(G, σ)` of order at least $2$ that is not a cycle, $\eta(G, \sigma) \le p(G) + 2c(G) - 1$.
* `Papers.arxiv_2109_02830.signedNullity_le_three_of_bicyclic_no_pendants`: specialization
  $\eta(G, \sigma) \le 3$ for connected pendant-free bicyclic signed graphs.
* `Papers.arxiv_2109_02830.lemma_2_9_disconnected_counterexample`: disconnected counterexample
  $2C_4$ ($\eta = 4$, $p = 0$, $c = 2$).

## Source correspondence

* Section 2, compiled Lemma 2.8 (`\label{le:2.9}`, lines 177–179) of
  `The_rank_of_a_signed_graph_in_terms_of_girth.tex`, `arXiv:2109.02830v1`.
  See `README.md` (`## Formalization Notes`) regarding the connectedness and order hypotheses.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Component Decomposition and Vertex-Deletion Identities -/

section ComponentHelpers

private lemma signedNullity_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂)
    (hσ : ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = σ₁ s(u, v)) :
    signedNullity G₁ σ₁ = signedNullity G₂ σ₂ := by
  have hrk := IsSwitchingEquiv.signedRank_eq (G₁ := G₁) (σ₁ := σ₁) (G₂ := G₂) (σ₂ := σ₂) <| by
    rw [isSwitchingEquiv_def]
    exact ⟨e, fun _ ↦ 1, fun _ _ huv ↦ by simp [hσ huv]⟩
  have hc := Fintype.card_congr e.toEquiv
  have h1 := signedRank_add_signedNullity G₁ σ₁
  have h2 := signedRank_add_signedNullity G₂ σ₂
  omega

private lemma signedNullity_le_two_of_isCycleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hC : IsCycleGraph G) : signedNullity G σ ≤ 2 := by
  have hn : 3 ≤ Fintype.card V := ((isCycleGraph_def G).mp hC).1
  have hrn := signedRank_add_signedNullity G σ
  by_cases hbal : IsSignedBalanced G σ
  · have hrk := lemma_2_2_a G σ hC hbal
    split_ifs at hrk <;> omega
  · have hrk := lemma_2_2_b G σ hC hbal
    split_ifs at hrk <;> omega

private lemma cyclomaticNum_add_card_verts {U : Type*} [Fintype U] (K : SimpleGraph U)
    (hK : K.Connected) : cyclomaticNum K + Fintype.card U = Nat.card K.edgeSet + 1 := by
  classical
  let _ : Fintype K.edgeSet := Fintype.ofFinite _
  rw [cyclomaticNum_eq_cyclomaticNumber]
  have h := hK.cyclomaticNumber_add_card_verts
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card (α := K.edgeSet)] at h
  exact h

private lemma cyclomaticNum_eq_one_of_isCycleGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hConn : G.Connected) (hC : IsCycleGraph G) : cyclomaticNum G = 1 := by
  classical
  have hadd := cyclomaticNum_add_card_verts G hConn
  rw [isCycleGraph_def] at hC
  rcases hC with ⟨hn, ⟨e⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  have hdeg : ∀ v : V, G.degree v = 2 := fun v ↦ by
    rw [← e.degree_eq v]
    have hcyc_deg : ∀ u : Fin (Fintype.card V), (cycleGraph (Fintype.card V)).degree u = 2 := by
      rw [hm]; exact fun u ↦ cycleGraph_degree_three_le
    exact hcyc_deg (e v)
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card (α := G.edgeSet)] at hsum
  omega

private def sigmaComponentEquiv {W : Type*} (H : SimpleGraph W) :
    (Σ c : H.ConnectedComponent, c) ≃ W where
  toFun p := p.2.1
  invFun w := ⟨H.connectedComponentMk w, ⟨w, ConnectedComponent.connectedComponentMk_mem⟩⟩
  left_inv p := by
    rcases p with ⟨c, ⟨w, hw⟩⟩
    have hc : H.connectedComponentMk w = c := (c.mem_supp_iff w).mp hw
    subst hc; rfl
  right_inv _ := rfl

private lemma component_fun_congr {W : Type*} (H : SimpleGraph W)
    (y : ∀ c : H.ConnectedComponent, c → ℝ) {c₁ c₂ : H.ConnectedComponent}
    (hc : c₁ = c₂) (v₁ : c₁) (v₂ : c₂) (hv : v₁.1 = v₂.1) : y c₁ v₁ = y c₂ v₂ := by
  subst hc
  cases Subtype.ext hv
  rfl

private lemma signedAdjLin_component_apply {W : Type*} [Fintype W] (H : SimpleGraph W)
    (τ : Sym2 W → ℤˣ) (x : W → ℝ) (c : H.ConnectedComponent) [Fintype c] (w : c) :
    signedAdjLin H τ x w.1 =
      signedAdjLin c.toSimpleGraph (fun e ↦ τ (e.map Subtype.val)) (fun z ↦ x z.1) w := by
  classical
  rw [signedAdjLin_apply, signedAdjLin_apply]
  let f : W → ℝ := fun z ↦ signedAdjMatrix H τ w.1 z * x z
  have hsum : ∑ z : W, f z = ∑ z : c, f z.1 := by
    let _ : ∀ c' : H.ConnectedComponent, Fintype c' := fun _ ↦ Fintype.ofFinite _
    have hs : ∑ p : (Σ c' : H.ConnectedComponent, c'), f p.2.1 = ∑ z : W, f z :=
      (sigmaComponentEquiv H).sum_comp f
    rw [← hs, Fintype.sum_sigma (f := fun p : (Σ c' : H.ConnectedComponent, c') ↦ f p.2.1),
      Finset.sum_eq_single c (fun c' _ hne ↦ Finset.sum_eq_zero fun z _ ↦ by
        have hnot : ¬ H.Adj w.1 z.1 := fun hadj ↦ hne <| by
          have hm := (c.mem_supp_congr_adj hadj).mp w.2
          exact (c'.mem_supp_iff z.1).mp z.2 ▸ (c.mem_supp_iff z.1).mp hm
        simp [f, signedAdjMatrix_apply_of_not_adj hnot])
        (fun hc ↦ absurd (Finset.mem_univ c) hc)]
    congr 1
    exact congrArg (@Finset.univ c) (Subsingleton.elim _ _)
  rw [show ∑ z : W, signedAdjMatrix H τ w.1 z * x z = ∑ z : W, f z from rfl, hsum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only [f]
  by_cases hadj : c.toSimpleGraph.Adj w z
  · have hadjH : H.Adj w.1 z.1 := (ConnectedComponent.toSimpleGraph_adj c w.2 z.2).mp hadj
    rw [signedAdjMatrix_apply_of_adj hadj, signedAdjMatrix_apply_of_adj hadjH]; rfl
  · have hadjH : ¬ H.Adj w.1 z.1 :=
      fun h ↦ hadj ((ConnectedComponent.toSimpleGraph_adj c w.2 z.2).mpr h)
    rw [signedAdjMatrix_apply_of_not_adj hadj, signedAdjMatrix_apply_of_not_adj hadjH]

private lemma signedNullity_eq_sum_components {W : Type*} [Fintype W] (H : SimpleGraph W)
    (τ : Sym2 W → ℤˣ) [Fintype H.ConnectedComponent]
    [∀ c : H.ConnectedComponent, Fintype c] :
    signedNullity H τ = ∑ c : H.ConnectedComponent,
      signedNullity c.toSimpleGraph (fun e : Sym2 c ↦ τ (e.map Subtype.val)) := by
  classical
  let τ_c (c : H.ConnectedComponent) : Sym2 c → ℤˣ := fun e ↦ τ (e.map Subtype.val)
  let res : LinearMap.ker (signedAdjLin H τ) →ₗ[ℝ]
      (Π c : H.ConnectedComponent, LinearMap.ker (signedAdjLin c.toSimpleGraph (τ_c c))) :=
    { toFun := fun x c ↦ ⟨fun z ↦ x.1 z.1, funext fun z ↦ by
        have hx := congrFun x.2 z.1
        rw [Pi.zero_apply, signedAdjLin_component_apply H τ x.1 c z] at hx
        exact hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective res := by
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      ext w
      exact congrFun (congrArg Subtype.val (congrFun hx (H.connectedComponentMk w)))
        ⟨w, ConnectedComponent.connectedComponentMk_mem⟩
    · refine ⟨⟨fun w ↦ (y (H.connectedComponentMk w)).1
          ⟨w, ConnectedComponent.connectedComponentMk_mem⟩,
        funext fun w ↦ ?_⟩, ?_⟩
      · have hw_mem : w ∈ (H.connectedComponentMk w).supp :=
          ConnectedComponent.connectedComponentMk_mem
        rw [Pi.zero_apply, signedAdjLin_component_apply H τ _ (H.connectedComponentMk w)
          ⟨w, hw_mem⟩]
        have heq : (fun z : H.connectedComponentMk w ↦
            (y (H.connectedComponentMk z.1)).1
              ⟨z.1, ConnectedComponent.connectedComponentMk_mem⟩) =
            (y (H.connectedComponentMk w)).1 := funext fun z ↦ by
          have hc : H.connectedComponentMk z.1 = H.connectedComponentMk w :=
            ((H.connectedComponentMk w).mem_supp_iff z.1).mp z.2
          exact component_fun_congr H (fun c ↦ (y c).1) hc _ z rfl
        rw [heq]
        exact congrFun (y (H.connectedComponentMk w)).2 ⟨w, hw_mem⟩
      · ext c z
        have hc : H.connectedComponentMk z.1 = c := (c.mem_supp_iff z.1).mp z.2
        exact component_fun_congr H (fun c ↦ (y c).1) hc _ z rfl
  rw [signedNullity_def, (LinearEquiv.ofBijective res hbij).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [signedNullity_def]

private lemma walk_to_compl_adj {V : Type*} {G : SimpleGraph V} (x : V) {u v : V}
    (p : G.Walk u v) (hv : v = x) (hu : u ≠ x) :
    ∃ w : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Reachable ⟨u, hu⟩ w ∧ G.Adj x w.1 := by
  induction p with
  | nil => exact absurd hv hu
  | @cons u y v hadj rest ih =>
    by_cases hy : y = x
    · exact ⟨⟨u, hu⟩, .rfl, hy ▸ hadj.symm⟩
    · rcases ih hv hy with ⟨w, hreach, had⟩
      have hadjH : (G.induce ({x}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨y, hy⟩ := hadj
      exact ⟨w, Reachable.trans (Adj.reachable hadjH) hreach, had⟩

private noncomputable def compCutAdj {V : Type*} (G : SimpleGraph V) (x : V)
    (c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent) : ℕ :=
  Nat.card { w : c // G.Adj x w.1.1 }

private lemma exists_adj_of_pos_compCutAdj {V : Type*} {G : SimpleGraph V} {x : V}
    {c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent} (h : 0 < compCutAdj G x c) :
    ∃ w : c, G.Adj x w.1.1 := by
  dsimp only [compCutAdj] at h
  obtain ⟨⟨w, had⟩⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨w, had⟩

private lemma one_le_compCutAdj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) (x : V) (c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent) :
    1 ≤ compCutAdj G x c := by
  obtain ⟨⟨w₀, hw₀ne⟩, hw₀⟩ := c.nonempty_supp
  obtain ⟨p⟩ := hConn w₀ x
  obtain ⟨w, hreach, had⟩ := walk_to_compl_adj x p rfl hw₀ne
  have hwc : w ∈ c.supp := by
    have h1 : (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨w₀, hw₀ne⟩ = c :=
      (c.mem_supp_iff ⟨w₀, hw₀ne⟩).mp hw₀
    have h2 := ConnectedComponent.sound hreach
    rw [h1] at h2
    exact (c.mem_supp_iff w).mpr h2.symm
  dsimp only [compCutAdj]
  exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨w, hwc⟩, had⟩⟩, inferInstance⟩

private lemma degree_eq_sum_ite {U : Type*} [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (u : U) : H.degree u = ∑ z : U, (if H.Adj u z then 1 else 0) := by
  have hfilt : H.neighborFinset u = Finset.univ.filter (fun z ↦ H.Adj u z) := by
    ext z; simp [SimpleGraph.mem_neighborFinset]
  rw [← H.card_neighborFinset_eq_degree, hfilt, Finset.card_filter]

private lemma degree_eq_sum_compCutAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) [Fintype (G.induce ({x}ᶜ : Set V)).ConnectedComponent] :
    G.degree x = ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, compCutAdj G x c := by
  classical
  let H := G.induce ({x}ᶜ : Set V)
  let _ : ∀ c : H.ConnectedComponent, Fintype c := fun _ ↦ Fintype.ofFinite _
  have hdeg : G.degree x = ∑ y : V, (if G.Adj x y then 1 else 0) := degree_eq_sum_ite G x
  have hsplit : ∑ y : V, (if G.Adj x y then 1 else 0) =
      ∑ w : ({x}ᶜ : Set V), (if G.Adj x w.1 then 1 else 0) := by
    have hs := (Equiv.Set.sumCompl ({x} : Set V)).sum_comp
      (fun y ↦ if G.Adj x y then (1 : ℕ) else 0)
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at hs
    have hdef : ((default : ({x} : Set V)) : V) = x := (default : ({x} : Set V)).2
    have hl : (if G.Adj x ((Equiv.Set.sumCompl ({x} : Set V)) (Sum.inl default)) then 1 else 0) =
        0 := by
      simp only [Equiv.Set.sumCompl_apply_inl, hdef, G.loopless.irrefl x, ite_false]
    have hr : ∑ w : ({x}ᶜ : Set V),
        (if G.Adj x ((Equiv.Set.sumCompl ({x} : Set V)) (Sum.inr w)) then (1 : ℕ) else 0) =
        ∑ w : ({x}ᶜ : Set V), (if G.Adj x w.1 then 1 else 0) :=
      Finset.sum_congr rfl fun w _ ↦ by
        simp only [Equiv.Set.sumCompl_apply_inr]
        by_cases h : G.Adj x w.1 <;> simp [h]
    rw [hl, zero_add, hr] at hs
    exact hs.symm
  have hcomp : ∑ w : ({x}ᶜ : Set V), (if G.Adj x w.1 then 1 else 0) =
      ∑ c : H.ConnectedComponent, compCutAdj G x c := by
    rw [← (sigmaComponentEquiv H).sum_comp (fun w ↦ if G.Adj x w.1 then (1 : ℕ) else 0),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.card_filter, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
    rfl
  exact hdeg.trans (hsplit.trans hcomp)

private lemma natCard_edgeSet_compl_add_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    Nat.card G.edgeSet = Nat.card (G.induce ({x}ᶜ : Set V)).edgeSet + G.degree x := by
  classical
  let H := G.induce ({x}ᶜ : Set V)
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  rw [← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, ← Set.toFinset_card G.edgeSet,
    ← Set.toFinset_card H.edgeSet]
  change G.edgeFinset.card = H.edgeFinset.card + G.degree x
  have hpart := (Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e : Sym2 V ↦ x ∈ e)).symm
  have hinc : (G.edgeFinset.filter fun e : Sym2 V ↦ x ∈ e).card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_bij (fun y _ ↦ s(x, y)) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
      (fun e he ↦ ?_)).symm
    · rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hy, Sym2.mem_mk_left x y⟩
    · rw [SimpleGraph.mem_neighborFinset] at hy₁
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd h2.symm hy₁.ne
    · rcases Finset.mem_filter.mp he with ⟨hed, hx⟩
      induction e using Sym2.ind with | _ a b =>
      rw [G.mem_edgeFinset] at hed
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset x b).mpr hed, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset x a).mpr hed.symm, Sym2.eq_swap⟩
  have hrest : (G.edgeFinset.filter fun e : Sym2 V ↦ x ∉ e).card = H.edgeFinset.card := by
    refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_)
      (fun e₁ _ e₂ _ heq ↦ Sym2.map.injective Subtype.val_injective heq) fun e he ↦ ?_).symm
    · induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr he, fun hx ↦ ?_⟩
      rcases Sym2.mem_map.mp hx with ⟨z, _, hz⟩
      exact z.2 hz
    · rcases Finset.mem_filter.mp he with ⟨hed, hx⟩
      induction e using Sym2.ind with | _ a b =>
      rw [G.mem_edgeFinset] at hed
      have ha : a ∈ ({x}ᶜ : Set V) := fun h ↦ hx (h ▸ Sym2.mem_mk_left a b)
      have hb : b ∈ ({x}ᶜ : Set V) := fun h ↦ hx (h ▸ Sym2.mem_mk_right a b)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), H.mem_edgeFinset.mpr hed, rfl⟩
  omega

private lemma natCard_edgeSet_eq_sum_components {W : Type*} [Finite W] (H : SimpleGraph W)
    [Fintype H.ConnectedComponent] :
    Nat.card H.edgeSet = ∑ c : H.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let _ : ∀ c : H.ConnectedComponent, Fintype c.toSimpleGraph.edgeSet := fun _ ↦ Fintype.ofFinite _
  have h1 := Fintype.card_congr H.edgeSetEquivSigmaConnectedComponent
  rw [Fintype.card_sigma] at h1
  rw [← Fintype.card_eq_nat_card, h1]
  refine Finset.sum_congr rfl fun c _ ↦ Fintype.card_eq_nat_card

private lemma cyclomaticNum_compl_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hConn : G.Connected) (x : V)
    [Fintype (G.induce ({x}ᶜ : Set V)).ConnectedComponent]
    [∀ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, Fintype c] :
    cyclomaticNum G =
      ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, cyclomaticNum c.toSimpleGraph +
      ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, (compCutAdj G x c - 1) := by
  classical
  let H := G.induce ({x}ᶜ : Set V)
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hG := cyclomaticNum_add_card_verts G hConn
  have hV : Fintype.card V = 1 + ∑ c : H.ConnectedComponent, Fintype.card c := by
    have hs := Fintype.card_congr (Equiv.Set.sumCompl ({x} : Set V))
    rw [Fintype.card_sum, Fintype.card_unique] at hs
    have hc := Fintype.card_congr (sigmaComponentEquiv H)
    rw [Fintype.card_sigma] at hc
    omega
  have hE : Nat.card G.edgeSet =
      ∑ c : H.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet +
      ∑ c : H.ConnectedComponent, compCutAdj G x c := by
    rw [natCard_edgeSet_compl_add_degree G x, natCard_edgeSet_eq_sum_components H,
      degree_eq_sum_compCutAdj G x]
  have hc_sum : ∀ c : H.ConnectedComponent,
      cyclomaticNum c.toSimpleGraph + Fintype.card c = Nat.card c.toSimpleGraph.edgeSet + 1 :=
    fun c ↦ cyclomaticNum_add_card_verts c.toSimpleGraph c.connected_toSimpleGraph
  have hsum_eq : ∑ c : H.ConnectedComponent, (cyclomaticNum c.toSimpleGraph + Fintype.card c) =
      ∑ c : H.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + 1) :=
    Finset.sum_congr rfl fun c _ ↦ hc_sum c
  have hr_eq : ∑ c : H.ConnectedComponent, compCutAdj G x c =
      ∑ c : H.ConnectedComponent, (1 + (compCutAdj G x c - 1)) :=
    Finset.sum_congr rfl fun c _ ↦ by
      have h1 := one_le_compCutAdj hConn x c
      omega
  dsimp only [H] at hV hE hsum_eq hr_eq
  rw [Finset.sum_add_distrib] at hsum_eq hr_eq
  rw [Finset.sum_add_distrib] at hsum_eq
  omega

private lemma component_degree_add_adj_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) (c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent)
    [DecidableRel c.toSimpleGraph.Adj] [Fintype c] (w : c) :
    G.degree w.1.1 = c.toSimpleGraph.degree w + (if G.Adj x w.1.1 then 1 else 0) := by
  classical
  have hd : c.toSimpleGraph.degree w = ∑ z : c, (if c.toSimpleGraph.Adj w z then 1 else 0) :=
    degree_eq_sum_ite c.toSimpleGraph w
  let H := G.induce ({x}ᶜ : Set V)
  have hGw : G.degree w.1.1 = ∑ z : V, (if G.Adj w.1.1 z then 1 else 0) :=
    degree_eq_sum_ite G w.1.1
  have hsplit : ∑ z : V, (if G.Adj w.1.1 z then 1 else 0) =
      (if G.Adj x w.1.1 then 1 else 0) +
        ∑ z : ({x}ᶜ : Set V), (if G.Adj w.1.1 z.1 then 1 else 0) := by
    have hs := (Equiv.Set.sumCompl ({x} : Set V)).sum_comp
      (fun z ↦ if G.Adj w.1.1 z then (1 : ℕ) else 0)
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at hs
    have hdef : ((default : ({x} : Set V)) : V) = x := (default : ({x} : Set V)).2
    have hl :
        (if G.Adj w.1.1 ((Equiv.Set.sumCompl ({x} : Set V)) (Sum.inl default)) then 1 else 0) =
        (if G.Adj x w.1.1 then 1 else 0) := by
      simp only [Equiv.Set.sumCompl_apply_inl, hdef]
      by_cases hadj : G.Adj x w.1.1 <;> simp [hadj, G.adj_comm]
    have hr : ∑ z : ({x}ᶜ : Set V),
        (if G.Adj w.1.1 ((Equiv.Set.sumCompl ({x} : Set V)) (Sum.inr z)) then (1 : ℕ) else 0) =
        ∑ z : ({x}ᶜ : Set V), (if G.Adj w.1.1 z.1 then 1 else 0) :=
      Finset.sum_congr rfl fun z _ ↦ by
        simp only [Equiv.Set.sumCompl_apply_inr]
        by_cases h : G.Adj w.1.1 z.1 <;> simp [h]
    rw [hl, hr] at hs
    exact hs.symm
  have hcomp_c : ∑ z : ({x}ᶜ : Set V), (if G.Adj w.1.1 z.1 then 1 else 0) =
      ∑ z : c, (if G.Adj w.1.1 z.1.1 then 1 else 0) := by
    let _ : ∀ c' : H.ConnectedComponent, Fintype c' := fun _ ↦ Fintype.ofFinite _
    have hcomp : ∑ z : ({x}ᶜ : Set V), (if G.Adj w.1.1 z.1 then 1 else 0) =
        ∑ c' : H.ConnectedComponent, ∑ z : c', (if G.Adj w.1.1 z.1.1 then 1 else 0) := by
      rw [← (sigmaComponentEquiv H).sum_comp (fun z ↦ if G.Adj w.1.1 z.1 then (1 : ℕ) else 0),
        Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h : G.Adj w.1.1 z.1.1 <;> simp [sigmaComponentEquiv, h]
    have hsingle : ∑ c' : H.ConnectedComponent, ∑ z : c', (if G.Adj w.1.1 z.1.1 then 1 else 0) =
        ∑ z : c, (if G.Adj w.1.1 z.1.1 then 1 else 0) := by
      refine Finset.sum_eq_single c (fun c' _ hne ↦ Finset.sum_eq_zero fun z _ ↦ ?_)
        (fun hc ↦ absurd (Finset.mem_univ c) hc)
      have hnot : ¬ G.Adj w.1.1 z.1.1 := fun hadj ↦ hne <| by
        have hadjH : H.Adj w.1 z.1 := hadj
        have hm := (c.mem_supp_congr_adj hadjH).mp w.2
        exact (c'.mem_supp_iff z.1).mp z.2 ▸ (c.mem_supp_iff z.1).mp hm
      simp [hnot]
    rw [hcomp, hsingle]
    congr 1
    exact congrArg (@Finset.univ c) (Subsingleton.elim _ _)
  have hcw : ∑ z : c, (if G.Adj w.1.1 z.1.1 then 1 else 0) = c.toSimpleGraph.degree w := by
    rw [hd]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have heq : c.toSimpleGraph.Adj w z ↔ G.Adj w.1.1 z.1.1 :=
      ConnectedComponent.toSimpleGraph_adj c w.2 z.2
    by_cases hadj : c.toSimpleGraph.Adj w z
    · simp [hadj, heq.mp hadj]
    · simp [hadj, mt heq.mpr hadj]
  omega

private lemma pendantCount_component_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) (c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent) [Fintype c] :
    pendantCount c.toSimpleGraph ≤ Nat.card { w : c // G.IsPendant w.1.1 } + compCutAdj G x c := by
  classical
  let _ : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
  rw [pendantCount_eq_filter_isPendant]
  have hsub : Finset.univ.filter (fun w : c ↦ c.toSimpleGraph.IsPendant w) ⊆
      (Finset.univ.filter fun w : c ↦ G.IsPendant w.1.1) ∪
      (Finset.univ.filter fun w : c ↦ G.Adj x w.1.1) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hdeg := component_degree_add_adj_eq G x c w
    have hpw : c.toSimpleGraph.degree w = 1 := (SimpleGraph.isPendant_iff).mp hw.2
    by_cases had : G.Adj x w.1.1
    · exact Or.inr ⟨Finset.mem_univ _, had⟩
    · refine Or.inl ⟨Finset.mem_univ _, (SimpleGraph.isPendant_iff).mpr ?_⟩
      simp [had] at hdeg
      omega
  have hp_eq : (Finset.univ.filter fun w : c ↦ G.IsPendant w.1.1).card =
      Nat.card { w : c // G.IsPendant w.1.1 } :=
    (Fintype.card_subtype _).symm.trans Fintype.card_eq_nat_card
  have hc_eq : (Finset.univ.filter fun w : c ↦ G.Adj x w.1.1).card = compCutAdj G x c :=
    (Fintype.card_subtype _).symm.trans Fintype.card_eq_nat_card
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma sum_pendant_compl_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V)
    [Fintype (G.induce ({x}ᶜ : Set V)).ConnectedComponent] :
    (∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent,
      Nat.card { w : c // G.IsPendant w.1.1 }) ≤ pendantCount G := by
  classical
  let H := G.induce ({x}ᶜ : Set V)
  let _ : ∀ c : H.ConnectedComponent, Fintype c := fun _ ↦ Fintype.ofFinite _
  have hcard_c (c : H.ConnectedComponent) :
      Nat.card { w : c // G.IsPendant w.1.1 } =
      ∑ w : c, if G.IsPendant w.1.1 then (1 : ℕ) else 0 := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype, Finset.card_filter]
  have hsig : ∑ c : H.ConnectedComponent, Nat.card { w : c // G.IsPendant w.1.1 } =
      ∑ p : (Σ c : H.ConnectedComponent, c), if G.IsPendant p.2.1.1 then (1 : ℕ) else 0 := by
    rw [Fintype.sum_sigma (f := fun p : (Σ c : H.ConnectedComponent, c) ↦
      if G.IsPendant p.2.1.1 then (1 : ℕ) else 0)]
    exact Finset.sum_congr rfl fun c _ ↦ hcard_c c
  have heq : ∑ c : H.ConnectedComponent, Nat.card { w : c // G.IsPendant w.1.1 } =
      ∑ w : ({x}ᶜ : Set V), if G.IsPendant w.1 then (1 : ℕ) else 0 := by
    rw [hsig]
    exact (sigmaComponentEquiv H).sum_comp
      (fun w : ({x}ᶜ : Set V) ↦ if G.IsPendant w.1 then (1 : ℕ) else 0)
  rw [heq, pendantCount_eq_filter_isPendant, Finset.card_filter]
  have hs := (Equiv.Set.sumCompl ({x} : Set V)).sum_comp
    (fun z : V ↦ if G.IsPendant z then (1 : ℕ) else 0)
  rw [Fintype.sum_sum_type, Fintype.sum_unique] at hs
  have hr : ∑ a₂ : ({x}ᶜ : Set V),
      (if G.IsPendant ((Equiv.Set.sumCompl ({x} : Set V)) (Sum.inr a₂)) then (1 : ℕ) else 0) =
      ∑ i : ({x}ᶜ : Set V), (if G.IsPendant i.1 then 1 else 0) :=
    Finset.sum_congr rfl fun a₂ _ ↦ by
      simp only [Equiv.Set.sumCompl_apply_inr]
      exact congrArg (fun d ↦ @ite ℕ (G.IsPendant a₂.1) d 1 0) (Subsingleton.elim _ _)
  rw [hr] at hs
  omega

end ComponentHelpers

/-! ### 2. Inductive Proof of Lemma 2.9 -/

section Lemma29

private lemma card_eq_two_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (h2 : Fintype.card V = 2) :
    signedNullity G σ + 1 ≤ pendantCount G + 2 * cyclomaticNum G := by
  classical
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hmem : ∀ z : V, z = u ∨ z = v := fun z ↦ by
    by_contra! hne
    have hsub : ({u, v, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    have hc : ({u, v, z} : Finset V).card = 3 := by
      have huz : u ∉ ({v, z} : Finset V) := by simp [huv, hne.1.symm]
      rw [Finset.card_insert_of_notMem huz, Finset.card_pair hne.2.symm]
    omega
  have hadj : G.Adj u v := by
    obtain ⟨p⟩ := hConn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ b _ h _ =>
      rcases hmem b with rfl | rfl
      · exact absurd rfl h.ne
      · exact h
  have hdeg_u : G.degree u = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnu : G.neighborFinset u = {v} := by
      ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hmem z with rfl | rfl
      · exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd h huv⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hadj⟩
    rw [hnu, Finset.card_singleton]
  have hdeg_v : G.degree v = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hnv : G.neighborFinset v = {u} := by
      ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hmem z with rfl | rfl
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hadj.symm⟩
      · exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd h huv.symm⟩
    rw [hnv, Finset.card_singleton]
  have hp : 2 ≤ pendantCount G := by
    rw [pendantCount_eq_filter_isPendant]
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ.filter fun w : V ↦ G.IsPendant w := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (SimpleGraph.isPendant_iff).mpr ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | h1
      · exact hdeg_u
      · rw [Finset.mem_singleton.mp h1]; exact hdeg_v
    simpa [Finset.card_pair huv] using Finset.card_le_card hsub
  have hrk : 2 ≤ signedRank G σ := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := (signedAdjMatrix G σ).submatrix ![u, v] ![u, v]
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        signedAdjMatrix_diag, zero_mul, zero_sub, signedAdjMatrix_apply_of_adj hadj,
        signedAdjMatrix_apply_of_adj hadj.symm, Sym2.eq_swap]
      rcases Int.units_eq_one_or (σ s(u, v)) with h | h <;> simp [h]
    have h1 := (signedAdjMatrix G σ).rank_submatrix_le ![u, v] ![u, v]
    rw [← signedRank_def, Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at h1
    exact h1
  have hrn := signedRank_add_signedNullity G σ
  omega

private lemma signedNullity_del_neighbor_of_pendant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Sym2 V → ℤˣ) {u v : V} (hu : G.IsPendant u) (huv : G.Adj u v)
    [Fintype ({v}ᶜ : Set V)] :
    signedNullity (G.induce ({v}ᶜ : Set V)) (induceSign σ ({v}ᶜ : Set V)) =
      1 + signedNullity G σ := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  let u₀ : ({v}ᶜ : Set V) := ⟨u, huv.ne⟩
  have hnu : ∀ z : ({v}ᶜ : Set V), ¬ H.Adj u₀ z := fun z hadj ↦ by
    have hz : z.1 ∈ G.neighborFinset u := (G.mem_neighborFinset u z.1).mpr hadj
    rw [hu.neighborFinset_eq_singleton huv, Finset.mem_singleton] at hz
    exact z.2 hz
  have hdisc : ∀ a ∈ ({u₀} : Set ({v}ᶜ : Set V)), ∀ b ∉ ({u₀} : Set ({v}ᶜ : Set V)),
      ¬ H.Adj a b := fun a ha b _ hadj ↦ hnu b (Set.mem_singleton_iff.mp ha ▸ hadj)
  have hsplit := signedNullity_eq_add_of_disconnect H (induceSign σ ({v}ᶜ : Set V)) {u₀} hdisc
  have hsing : signedNullity (H.induce ({u₀} : Set ({v}ᶜ : Set V)))
      (induceSign (induceSign σ ({v}ᶜ : Set V)) {u₀}) = 1 := by
    have hzero : signedAdjMatrix (H.induce ({u₀} : Set ({v}ᶜ : Set V)))
        (induceSign (induceSign σ ({v}ᶜ : Set V)) {u₀}) = 0 := by
      ext a b
      exact signedAdjMatrix_apply_of_not_adj fun hadj ↦ by
        have ha : a.1 = u₀ := Set.mem_singleton_iff.mp a.2
        have hadj' : H.Adj a.1 b.1 := hadj
        rw [ha] at hadj'
        exact hnu b.1 hadj'
    have hrk : signedRank (H.induce ({u₀} : Set ({v}ᶜ : Set V)))
        (induceSign (induceSign σ ({v}ᶜ : Set V)) {u₀}) = 0 := by
      rw [signedRank_def, hzero, Matrix.rank_zero]
    have hrn := signedRank_add_signedNullity (H.induce ({u₀} : Set ({v}ᶜ : Set V)))
      (induceSign (induceSign σ ({v}ᶜ : Set V)) {u₀})
    rw [hrk, zero_add, Fintype.card_unique] at hrn
    exact hrn
  let e : H.induce ({u₀}ᶜ : Set ({v}ᶜ : Set V)) ≃g G.induce ({u, v}ᶜ : Set V) :=
    { toFun := fun z ↦ ⟨z.1.1, fun hz ↦ by
        rcases hz with h1 | h2
        · exact z.2 (Subtype.ext h1)
        · exact z.1.2 h2⟩
      invFun := fun z ↦ ⟨⟨z.1, fun hz ↦ z.2 (Or.inr hz)⟩, fun hz ↦
        z.2 (Or.inl (congrArg Subtype.val hz))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hiso : signedNullity (H.induce ({u₀}ᶜ : Set ({v}ᶜ : Set V)))
      (induceSign (induceSign σ ({v}ᶜ : Set V)) ({u₀}ᶜ : Set ({v}ᶜ : Set V))) =
      signedNullity (G.induce ({u, v}ᶜ : Set V)) (induceSign σ ({u, v}ᶜ : Set V)) :=
    signedNullity_eq_of_iso e fun _ _ _ ↦ by
      simp only [induceSign_mk]
      rfl
  have hpair := signedNullity_induce_compl_pair_of_pendant G σ (u := u) (v := v) fun w ↦ by
    rw [← G.mem_neighborFinset, hu.neighborFinset_eq_singleton huv, Finset.mem_singleton]
  rw [hsplit, hsing, hiso, hpair]

private lemma exists_cut_pair_of_forall_two_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hConn : G.Connected) (hdeg2 : ∀ z : V, 2 ≤ G.degree z)
    (hNotCyc : ¬ IsCycleGraph G) :
    (∃ x : V, 2 + Nat.card (G.induce ({x}ᶜ : Set V)).ConnectedComponent ≤ G.degree x) ∨
    (∃ v₁ x : V, G.Adj v₁ x ∧ G.degree v₁ = 2 ∧ 3 ≤ G.degree x ∧
      (G.induce ({v₁}ᶜ : Set V)).Connected) := by
  classical
  by_cases hAllConn : ∀ z : V, (G.induce ({z}ᶜ : Set V)).Connected
  · by_cases hreg : G.IsRegularOfDegree 2
    · exact absurd ((isCycleGraph_def G).mpr
        (SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hConn hreg))
        hNotCyc
    · simp only [SimpleGraph.IsRegularOfDegree, not_forall] at hreg
      rcases hreg with ⟨x, hne⟩
      have hdx : 3 ≤ G.degree x := by have := hdeg2 x; omega
      have hc1 : Nat.card (G.induce ({x}ᶜ : Set V)).ConnectedComponent = 1 :=
        SimpleGraph.card_connectedComponent_eq_one_iff.mpr (hAllConn x)
      exact Or.inl ⟨x, by omega⟩
  · push Not at hAllConn
    let P : ℕ → Prop := fun k ↦ ∃ (x : V)
      (C : (G.induce ({x}ᶜ : Set V)).ConnectedComponent),
      ¬ (G.induce ({x}ᶜ : Set V)).Connected ∧ Fintype.card C = k
    have hPex : ∃ k, P k := by
      rcases hAllConn with ⟨x₀, hx₀⟩
      have hne : Nonempty ({x₀}ᶜ : Set V) := by
        have hpos : 0 < (G.neighborFinset x₀).card := by
          rw [G.card_neighborFinset_eq_degree]; have := hdeg2 x₀; omega
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
        exact ⟨⟨y₀, ((G.mem_neighborFinset x₀ y₀).mp hy₀).ne'⟩⟩
      let C₀ := (G.induce ({x₀}ᶜ : Set V)).connectedComponentMk hne.some
      exact ⟨Fintype.card C₀, x₀, C₀, hx₀, rfl⟩
    let k₀ := Nat.find hPex
    rcases Nat.find_spec hPex with ⟨x, C, hxDis, hk₀⟩
    have hC2 : 2 ≤ Fintype.card C := by
      by_contra hle
      obtain ⟨y, hy⟩ := C.nonempty_supp
      have hne1 : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩
      have hc1 : Fintype.card C = 1 := by omega
      have hsub : ∀ z : C, z = ⟨y, hy⟩ := fun z ↦
        (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim z ⟨y, hy⟩
      have hr := one_le_compCutAdj hConn x C
      have hadj : G.Adj x y.1 := by
        obtain ⟨w, hw⟩ := exists_adj_of_pos_compCutAdj (by omega : 0 < compCutAdj G x C)
        simpa [hsub w] using hw
      have hny : G.neighborFinset y.1 = {x} := by
        ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun hyz ↦ ?_, fun hzx ↦ hzx ▸ hadj.symm⟩
        by_contra hzx
        have hzc : (⟨z, hzx⟩ : ({x}ᶜ : Set V)) ∈ C.supp :=
          (C.mem_supp_congr_adj (by exact hyz : (G.induce ({x}ᶜ : Set V)).Adj y ⟨z, hzx⟩)).mp hy
        have heq := congrArg (fun a : C ↦ a.1.1) (hsub ⟨⟨z, hzx⟩, hzc⟩)
        exact absurd (heq ▸ hyz) (G.loopless.irrefl y.1)
      have hydeg : G.degree y.1 = 1 := by
        rw [← G.card_neighborFinset_eq_degree, hny, Finset.card_singleton]
      have := hdeg2 y.1
      omega
    have hCompConn : ∀ y ∈ C.supp, (G.induce ({y.1}ᶜ : Set V)).Connected := fun y hy ↦ by
      by_contra hyDis
      let Hy := G.induce ({y.1}ᶜ : Set V)
      have hxne : x ≠ y.1 := fun h ↦ y.2 h.symm
      let x₀ : ({y.1}ᶜ : Set V) := ⟨x, hxne⟩
      let D₀ := Hy.connectedComponentMk x₀
      have hR_sub : ∀ z : ({y.1}ᶜ : Set V), z.1 ∉ (Subtype.val '' C.supp : Set V) →
          z ∈ D₀.supp := by
        intro z hz
        by_cases hzx : z.1 = x
        · have heq : z = x₀ := Subtype.ext hzx
          rw [heq]; exact ConnectedComponent.connectedComponentMk_mem
        · let Hx := G.induce ({x}ᶜ : Set V)
          let Cz := Hx.connectedComponentMk ⟨z.1, hzx⟩
          have hneC : Cz ≠ C := fun heqc ↦
            hz ⟨⟨z.1, hzx⟩, by rw [← heqc]; exact ConnectedComponent.connectedComponentMk_mem, rfl⟩
          have hrCz := one_le_compCutAdj hConn x Cz
          obtain ⟨w, hw⟩ := exists_adj_of_pos_compCutAdj (by omega : 0 < compCutAdj G x Cz)
          have hreachCz : Cz.toSimpleGraph.Reachable
              ⟨⟨z.1, hzx⟩, ConnectedComponent.connectedComponentMk_mem⟩ w :=
            Cz.connected_toSimpleGraph _ _
          have hwalk_in_Hy : ∀ {a b : Cz}, Cz.toSimpleGraph.Reachable a b →
              ∃ a' b' : ({y.1}ᶜ : Set V), a'.1 = a.1.1 ∧ b'.1 = b.1.1 ∧ Hy.Reachable a' b' := by
            intro a b hr
            obtain ⟨p⟩ := hr
            induction p with
            | @nil u =>
              have huy : u.1.1 ≠ y.1 := fun heq ↦ hneC <| by
                have h1 := (Cz.mem_supp_iff u.1).mp u.2
                have h2 := (C.mem_supp_iff y).mp hy
                rw [← h1, ← h2]; congr 1; exact Subtype.ext heq
              exact ⟨⟨u.1.1, huy⟩, ⟨u.1.1, huy⟩, rfl, rfl, .rfl⟩
            | @cons u v _ huv _ ih =>
              have huy : u.1.1 ≠ y.1 := fun heq ↦ hneC <| by
                have h1 := (Cz.mem_supp_iff u.1).mp u.2
                have h2 := (C.mem_supp_iff y).mp hy
                rw [← h1, ← h2]; congr 1; exact Subtype.ext heq
              rcases ih with ⟨b', c', hb', hc', hr'⟩
              have hadj : Hy.Adj ⟨u.1.1, huy⟩ b' := by
                change G.Adj u.1.1 b'.1
                rw [hb']
                exact (ConnectedComponent.toSimpleGraph_adj Cz u.2 v.2).mp huv
              exact ⟨⟨u.1.1, huy⟩, c', rfl, hc', Reachable.trans (Adj.reachable hadj) hr'⟩
          obtain ⟨z', w', hzz', hww', hrzw⟩ := hwalk_in_Hy hreachCz
          have hz_eq : z' = z := Subtype.ext hzz'
          have hwx : Hy.Adj w' x₀ := by change G.Adj w'.1 x; rw [hww']; exact hw.symm
          have hrzx : Hy.Reachable z x₀ := Reachable.trans (hz_eq ▸ hrzw) (Adj.reachable hwx)
          exact (D₀.mem_supp_iff z).mpr (ConnectedComponent.sound hrzx)
      have hnot_subsingleton : ¬ Subsingleton Hy.ConnectedComponent := by
        intro hsub
        apply hyDis
        exact { preconnected := fun a b ↦ ConnectedComponent.exact (hsub.elim _ _),
                nonempty := ⟨x₀⟩ }
      obtain ⟨D₁, D₂, hD₁₂⟩ := not_subsingleton_iff_nontrivial.mp hnot_subsingleton
      let D := if D₁ = D₀ then D₂ else D₁
      have hD_ne : D ≠ D₀ := by dsimp [D]; split_ifs with h <;> [exact h ▸ hD₁₂.symm; exact h]
      have hD_sub : ∀ z : D, ∃ z' : C, z'.1.1 = z.1.1 := fun z ↦ by
        by_contra! hnot
        have hzD₀ : z.1 ∈ D₀.supp := hR_sub z.1 fun ⟨w, hw, hwz⟩ ↦ hnot ⟨w, hw⟩ hwz
        have heq1 := (D.mem_supp_iff z.1).mp z.2
        have heq0 := (D₀.mem_supp_iff z.1).mp hzD₀
        exact hD_ne (heq1.symm.trans heq0)
      have hD_card : Fintype.card D < Fintype.card C := by
        let f : D → C := fun z ↦ (hD_sub z).choose
        have hfinj : Function.Injective f := fun a b hab ↦ by
          have ha : (f a).1.1 = a.1.1 := (hD_sub a).choose_spec
          have hb : (f b).1.1 = b.1.1 := (hD_sub b).choose_spec
          exact Subtype.ext (Subtype.ext (by rw [← ha, ← hb, hab]))
        have hy_not_in_range : (⟨y, hy⟩ : C) ∉ Set.range f := by
          rintro ⟨z, hz⟩
          have hspec : (f z).1.1 = z.1.1 := (hD_sub z).choose_spec
          rw [hz] at hspec
          exact z.1.2 hspec.symm
        exact Fintype.card_lt_of_injective_of_notMem f hfinj hy_not_in_range
      have hk_le : k₀ ≤ Fintype.card D := Nat.find_min' hPex ⟨y.1, D, hyDis, rfl⟩
      omega
    by_cases hC3 : ∃ y ∈ C.supp, 3 ≤ G.degree y.1
    · rcases hC3 with ⟨y, hy, hdy⟩
      have hc1 : Nat.card (G.induce ({y.1}ᶜ : Set V)).ConnectedComponent = 1 :=
        SimpleGraph.card_connectedComponent_eq_one_iff.mpr (hCompConn y hy)
      exact Or.inl ⟨y.1, by omega⟩
    · push Not at hC3
      have hCdeg2 : ∀ y : C, G.degree y.1.1 = 2 := fun y ↦ by
        have h1 := hdeg2 y.1.1
        have h2 := hC3 y.1 y.2
        omega
      have hrEven : Even (compCutAdj G x C) := by
        have hhand := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
        have hsplit : ∑ w : C, G.degree w.1.1 = ∑ w : C,
            (C.toSimpleGraph.degree w + (if G.Adj x w.1.1 then 1 else 0)) :=
          Finset.sum_congr (congrArg (@Finset.univ C) (Subsingleton.elim _ _))
            fun w _ ↦ component_degree_add_adj_eq G x C w
        simp_rw [hCdeg2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          Finset.sum_add_distrib] at hsplit
        have hcut : (∑ w : C, if G.Adj x w.1.1 then (1 : ℕ) else 0) = compCutAdj G x C := by
          rw [← Finset.card_filter, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
          rfl
        refine ⟨Fintype.card C - C.toSimpleGraph.edgeFinset.card, ?_⟩
        omega
      have hrC2 : 2 ≤ compCutAdj G x C := by
        have hr1 := one_le_compCutAdj hConn x C
        rcases hrEven with ⟨m, hm⟩
        omega
      have hHx_nt : Nontrivial (G.induce ({x}ᶜ : Set V)).ConnectedComponent := by
        refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ hxDis ?_
        obtain ⟨y, _⟩ := C.nonempty_supp
        exact { preconnected := fun a b ↦ ConnectedComponent.exact (hsub.elim _ _),
                nonempty := ⟨y⟩ }
      obtain ⟨C', hC'⟩ := exists_ne C
      have hrC' := one_le_compCutAdj hConn x C'
      have hdeg_x : 3 ≤ G.degree x := by
        rw [degree_eq_sum_compCutAdj G x]
        have hsum2 : compCutAdj G x C + compCutAdj G x C' ≤
            ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, compCutAdj G x c := by
          have hsub : ({C, C'} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
          have hs := Finset.sum_le_sum_of_subset (f := compCutAdj G x) hsub
          rwa [Finset.sum_pair hC'.symm] at hs
        omega
      obtain ⟨v₁, hv₁⟩ := exists_adj_of_pos_compCutAdj (by omega : 0 < compCutAdj G x C)
      exact Or.inr ⟨v₁.1.1, x, hv₁.symm, hCdeg2 v₁, hdeg_x, hCompConn v₁.1 v₁.2⟩

private lemma lemma_2_9_ind : ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ), Fintype.card V = n → G.Connected → 2 ≤ Fintype.card V →
      ¬ IsCycleGraph G → signedNullity G σ + 1 ≤ pendantCount G + 2 * cyclomaticNum G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G σ hn_eq hConn hn hNotCyc
    by_cases h2 : Fintype.card V = 2
    · exact card_eq_two_bound G σ hConn h2
    · have h3 : 3 ≤ Fintype.card V := by omega
      have hdel_bound : ∀ x : V,
          signedNullity (G.induce ({x}ᶜ : Set V)) (induceSign σ ({x}ᶜ : Set V)) +
            ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, (compCutAdj G x c - 1) ≤
            pendantCount G + 2 * cyclomaticNum G := by
        intro x
        let H := G.induce ({x}ᶜ : Set V)
        have hcomp_b : ∀ c : H.ConnectedComponent,
            signedNullity c.toSimpleGraph (fun e : Sym2 c ↦ induceSign σ ({x}ᶜ : Set V)
              (e.map Subtype.val)) + 1 ≤
            Nat.card { w : c // G.IsPendant w.1.1 } + compCutAdj G x c +
              2 * cyclomaticNum c.toSimpleGraph := by
          intro c
          let τ_c : Sym2 c → ℤˣ := fun e ↦ induceSign σ ({x}ᶜ : Set V) (e.map Subtype.val)
          have hr_ge : 1 ≤ compCutAdj G x c := one_le_compCutAdj hConn x c
          by_cases hc1 : Fintype.card c = 1
          · obtain ⟨w, hw_mem⟩ := c.nonempty_supp
            have hsub : ∀ z : c, z = ⟨w, hw_mem⟩ := fun z ↦
              (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim z ⟨w, hw_mem⟩
            have hnull : signedNullity c.toSimpleGraph τ_c ≤ 1 := by
              have hrn := signedRank_add_signedNullity c.toSimpleGraph τ_c; omega
            dsimp only [τ_c] at hnull
            have hdeg_c : c.toSimpleGraph.degree ⟨w, hw_mem⟩ = 0 := by
              rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
              ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
              intro hadj; rw [hsub z] at hadj; exact c.toSimpleGraph.loopless.irrefl _ hadj
            have hadj_x : G.Adj x w.1 := by
              obtain ⟨z, hz⟩ := exists_adj_of_pos_compCutAdj (by omega : 0 < compCutAdj G x c)
              simpa [hsub z] using hz
            have hdeg_G : G.degree w.1 = 1 := by
              have hcd := component_degree_add_adj_eq G x c ⟨w, hw_mem⟩
              rw [hdeg_c, zero_add] at hcd
              simpa [hadj_x] using hcd
            have hpend : 1 ≤ Nat.card { z : c // G.IsPendant z.1.1 } :=
              Nat.card_pos_iff.mpr
                ⟨⟨⟨⟨w, hw_mem⟩, (SimpleGraph.isPendant_iff).mpr hdeg_G⟩⟩, inferInstance⟩
            omega
          · obtain ⟨w₀, hw₀_mem⟩ := c.nonempty_supp
            have hne1 : Fintype.card c ≠ 0 :=
              Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨w₀, hw₀_mem⟩⟩)
            have hc2 : 2 ≤ Fintype.card c := by omega
            by_cases hCyc : IsCycleGraph c.toSimpleGraph
            · have hnull := signedNullity_le_two_of_isCycleGraph c.toSimpleGraph τ_c hCyc
              dsimp only [τ_c] at hnull
              have hcyc1 := cyclomaticNum_eq_one_of_isCycleGraph c.toSimpleGraph
                c.connected_toSimpleGraph hCyc
              omega
            · have hcard_lt : Fintype.card c < n := by
                have hle1 : Fintype.card c ≤ Fintype.card ({x}ᶜ : Set V) := by
                  refine Fintype.card_le_of_injective Subtype.val Subtype.val_injective
                have hV : Fintype.card V = 1 + Fintype.card ({x}ᶜ : Set V) := by
                  have hs := Fintype.card_congr (Equiv.Set.sumCompl ({x} : Set V))
                  rw [Fintype.card_sum, Fintype.card_unique] at hs
                  exact hs.symm
                omega
              have hih := ih (Fintype.card c) hcard_lt c.toSimpleGraph τ_c rfl
                c.connected_toSimpleGraph hc2 hCyc
              dsimp only [τ_c] at hih
              have hpend := pendantCount_component_le G x c
              omega
        have hsum_b : ∑ c : H.ConnectedComponent, (signedNullity c.toSimpleGraph
            (fun e : Sym2 c ↦ induceSign σ ({x}ᶜ : Set V) (e.map Subtype.val)) + 1) ≤
            ∑ c : H.ConnectedComponent, (Nat.card { w : c // G.IsPendant w.1.1 } +
              (1 + (compCutAdj G x c - 1)) + 2 * cyclomaticNum c.toSimpleGraph) :=
          Finset.sum_le_sum fun c _ ↦ by
            have hr_ge : 1 ≤ compCutAdj G x c := one_le_compCutAdj hConn x c
            have h1 := hcomp_b c
            omega
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          ← Finset.mul_sum] at hsum_b
        rw [← signedNullity_eq_sum_components H (induceSign σ ({x}ᶜ : Set V))] at hsum_b
        dsimp only [H] at hsum_b
        have hcyc_eq := cyclomaticNum_compl_eq G hConn x
        have hpend_le := sum_pendant_compl_le G x
        omega
      by_cases hPend : ∃ u : V, G.IsPendant u
      · rcases hPend with ⟨u, hu⟩
        obtain ⟨v, huv, _⟩ := hu.existsUnique_adj
        have hdel := signedNullity_del_neighbor_of_pendant G σ hu huv
        have hvb := hdel_bound v
        omega
      · push Not at hPend
        have hdeg2 : ∀ z : V, 2 ≤ G.degree z := fun z ↦ by
          have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          have hpos : 0 < G.degree z := hConn.preconnected.degree_pos_of_nontrivial z
          have hnp : G.degree z ≠ 1 := fun h1 ↦ hPend z ((SimpleGraph.isPendant_iff).mpr h1)
          omega
        rcases exists_cut_pair_of_forall_two_le_degree G hConn hdeg2 hNotCyc with
          ⟨x, hx⟩ | ⟨v₁, x, hadj, hv₁2, hx3, hHConn⟩
        · have hcut : 2 ≤ ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent,
              (compCutAdj G x c - 1) := by
            have hsum_r : ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent, compCutAdj G x c =
                G.degree x := (degree_eq_sum_compCutAdj G x).symm
            have hsum_1 : ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent,
                compCutAdj G x c = ∑ c : (G.induce ({x}ᶜ : Set V)).ConnectedComponent,
                (1 + (compCutAdj G x c - 1)) :=
              Finset.sum_congr rfl fun c _ ↦ by have := one_le_compCutAdj hConn x c; omega
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              mul_one] at hsum_1
            rw [← Fintype.card_eq_nat_card] at hx
            omega
          have hnull := signedNullity_le_induce_compl_singleton_add_one G σ x
          have hvb := hdel_bound x
          omega
        · let H₁ := G.induce ({v₁}ᶜ : Set V)
          have hcard_H1 : Fintype.card ({v₁}ᶜ : Set V) < n := by
            have hV := Fintype.card_congr (Equiv.Set.sumCompl ({v₁} : Set V))
            rw [Fintype.card_sum, Fintype.card_unique] at hV
            omega
          have hcard_H1_ge2 : 2 ≤ Fintype.card ({v₁}ᶜ : Set V) := by
            have hV := Fintype.card_congr (Equiv.Set.sumCompl ({v₁} : Set V))
            rw [Fintype.card_sum, Fintype.card_unique] at hV
            omega
          have hcyc_H1 : cyclomaticNum G = cyclomaticNum H₁ + 1 := by
            have h1 := cyclomaticNum_compl_eq G hConn v₁
            have hc1 : Fintype.card H₁.ConnectedComponent = 1 :=
              Nat.card_eq_fintype_card.symm.trans
                (SimpleGraph.card_connectedComponent_eq_one_iff.mpr hHConn)
            have hdeg_sum := degree_eq_sum_compCutAdj G v₁
            have hsum1 : ∀ c : H₁.ConnectedComponent,
                compCutAdj G v₁ c - 1 = 1 := fun c ↦ by
              have hsing : ∀ c' : H₁.ConnectedComponent, c' = c :=
                fun c' ↦ (Fintype.card_le_one_iff.mp (by omega)) c' c
              have hsc : ∑ c' : H₁.ConnectedComponent, compCutAdj G v₁ c' = compCutAdj G v₁ c :=
                Finset.sum_eq_single c (fun c' _ hne ↦ absurd (hsing c') hne)
                  (fun hc ↦ absurd (Finset.mem_univ c) hc)
              rw [← hdeg_sum, hv₁2] at hsc
              omega
            have heq : cyclomaticNum H₁ = ∑ c : H₁.ConnectedComponent,
                cyclomaticNum c.toSimpleGraph := by
              let c₀ : H₁.ConnectedComponent := H₁.connectedComponentMk hHConn.nonempty.some
              have hsing : ∀ c' : H₁.ConnectedComponent, c' = c₀ :=
                fun c' ↦ (Fintype.card_le_one_iff.mp (by omega)) c' c₀
              have hsc : ∑ c' : H₁.ConnectedComponent, cyclomaticNum c'.toSimpleGraph =
                  cyclomaticNum c₀.toSimpleGraph :=
                Finset.sum_eq_single c₀ (fun c' _ hne ↦ absurd (hsing c') hne)
                  (fun hc ↦ absurd (Finset.mem_univ c₀) hc)
              rw [hsc]
              let e : H₁ ≃g c₀.toSimpleGraph :=
                { toFun := fun z ↦ ⟨z, (c₀.mem_supp_iff z).mpr
                    (Fintype.card_le_one_iff.mp (by omega) _ _)⟩
                  invFun := fun z ↦ z.1
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl
                  map_rel_iff' := Iff.rfl }
              let _ : Fintype H₁.edgeSet := Fintype.ofFinite _
              let _ : Fintype c₀.toSimpleGraph.edgeSet := Fintype.ofFinite _
              rw [cyclomaticNum_eq_cyclomaticNumber, cyclomaticNum_eq_cyclomaticNumber]
              exact e.cyclomaticNumber_eq
            rw [h1, heq]
            have hs1 : ∑ c : H₁.ConnectedComponent, (compCutAdj G v₁ c - 1) = 1 := by
              simp_rw [hsum1, Finset.sum_const, Finset.card_univ, hc1, smul_eq_mul]
            rw [hs1]
          have hnull_H1 : signedNullity H₁ (induceSign σ ({v₁}ᶜ : Set V)) ≤
              2 * cyclomaticNum H₁ := by
            by_cases hCycH1 : IsCycleGraph H₁
            · have hn2 := signedNullity_le_two_of_isCycleGraph H₁ (induceSign σ ({v₁}ᶜ : Set V))
                hCycH1
              have hc1 := cyclomaticNum_eq_one_of_isCycleGraph H₁ hHConn hCycH1
              omega
            · have hpH1 : pendantCount H₁ ≤ 1 := by
                rw [pendantCount_eq_filter_isPendant]
                refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
                rw [Finset.mem_filter] at hw₁ hw₂
                have hdeg_rel : ∀ w : ({v₁}ᶜ : Set V),
                    G.degree w.1 = H₁.degree w + (if G.Adj v₁ w.1 then 1 else 0) := by
                  intro w
                  have h1 : G.degree w.1 = ∑ z : V, (if G.Adj w.1 z then 1 else 0) :=
                    degree_eq_sum_ite G w.1
                  have h2 : H₁.degree w = ∑ z : ({v₁}ᶜ : Set V), (if H₁.Adj w z then 1 else 0) :=
                    degree_eq_sum_ite H₁ w
                  have hs := (Equiv.Set.sumCompl ({v₁} : Set V)).sum_comp
                    (fun z ↦ if G.Adj w.1 z then (1 : ℕ) else 0)
                  rw [Fintype.sum_sum_type, Fintype.sum_unique] at hs
                  have hdef : ((default : ({v₁} : Set V)) : V) = v₁ :=
                    (default : ({v₁} : Set V)).2
                  have hl : (if G.Adj w.1 ((Equiv.Set.sumCompl ({v₁} : Set V)) (Sum.inl default))
                      then 1 else 0) = (if G.Adj v₁ w.1 then 1 else 0) := by
                    simp only [Equiv.Set.sumCompl_apply_inl, hdef]
                    by_cases had : G.Adj v₁ w.1 <;> simp [had, G.adj_comm]
                  have hr : ∑ z : ({v₁}ᶜ : Set V),
                      (if G.Adj w.1 ((Equiv.Set.sumCompl ({v₁} : Set V)) (Sum.inr z))
                        then (1 : ℕ) else 0) =
                      ∑ z : ({v₁}ᶜ : Set V), (if H₁.Adj w z then 1 else 0) :=
                    Finset.sum_congr rfl fun z _ ↦ by
                      simp only [Equiv.Set.sumCompl_apply_inr, H₁, SimpleGraph.induce_adj]
                      by_cases h : G.Adj w.1 z.1 <;> simp [h]
                  rw [hl, hr] at hs
                  omega
                have hdw1 := hdeg_rel w₁
                have hdw2 := hdeg_rel w₂
                have hp1 : H₁.degree w₁ = 1 := (SimpleGraph.isPendant_iff).mp hw₁.2
                have hp2 : H₁.degree w₂ = 1 := (SimpleGraph.isPendant_iff).mp hw₂.2
                have had1 : G.Adj v₁ w₁.1 := by
                  by_contra hnot
                  have := hdeg2 w₁.1
                  simp [hnot] at hdw1; omega
                have had2 : G.Adj v₁ w₂.1 := by
                  by_contra hnot
                  have := hdeg2 w₂.1
                  simp [hnot] at hdw2; omega
                have hne1 : w₁.1 ≠ x := by
                  intro heq; rw [heq] at hdw1; split_ifs at hdw1; omega
                have hne2 : w₂.1 ≠ x := by
                  intro heq; rw [heq] at hdw2; split_ifs at hdw2; omega
                by_contra hne12
                have hsub : ({x, w₁.1, w₂.1} : Finset V) ⊆ G.neighborFinset v₁ := by
                  intro z hz
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases Finset.mem_insert.mp hz with rfl | hz1
                  · exact hadj
                  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                    · exact had1
                    · rw [Finset.mem_singleton.mp hz2]; exact had2
                have h3' := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h ↦ hne12 (Subtype.ext h)),
                  G.card_neighborFinset_eq_degree, hv₁2] at h3'
                · omega
                · simp [hne1.symm, hne2.symm]
              have hih := ih (Fintype.card ({v₁}ᶜ : Set V)) hcard_H1 H₁
                (induceSign σ ({v₁}ᶜ : Set V)) rfl hHConn hcard_H1_ge2 hCycH1
              omega
          have hnull := signedNullity_le_induce_compl_singleton_add_one G σ v₁
          dsimp only [H₁] at hnull_H1 hcyc_H1
          omega

/-- **Lemma 2.9** (`\label{le:2.9}`, lines 177–179): if `(G, σ)` is a connected signed graph of
order at least `2` that is not a cycle, then `signedNullity G σ + 1 ≤ pendantCount G +
2 * cyclomaticNum G`. -/
theorem lemma_2_9 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hn : 2 ≤ Fintype.card V) (hNotCyc : ¬ IsCycleGraph G) :
    signedNullity G σ + 1 ≤ pendantCount G + 2 * cyclomaticNum G :=
  lemma_2_9_ind (Fintype.card V) G σ rfl hConn hn hNotCyc

/-- Integer form of Lemma 2.9: `η(G, σ) ≤ p(G) + 2c(G) - 1`. -/
theorem lemma_2_9_int {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hn : 2 ≤ Fintype.card V) (hNotCyc : ¬ IsCycleGraph G) :
    (signedNullity G σ : ℤ) ≤ (pendantCount G : ℤ) + 2 * (cyclomaticNum G : ℤ) - 1 := by
  have h := lemma_2_9 G σ hConn hn hNotCyc
  omega

/-- Every connected pendant-free bicyclic signed graph satisfies `signedNullity G σ ≤ 3`. -/
theorem signedNullity_le_three_of_bicyclic_no_pendants {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (hConn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hp : pendantCount G = 0) (hc : cyclomaticNum G = 2) : signedNullity G σ ≤ 3 := by
  have hNotCyc : ¬ IsCycleGraph G := fun hC ↦ by
    have h1 := cyclomaticNum_eq_one_of_isCycleGraph G hConn hC
    omega
  have h := lemma_2_9 G σ hConn hn hNotCyc
  omega

end Lemma29

/-! ### 3. Disconnected Counterexample (`2C_4`) to Omitted Connectedness -/

section Counterexample

private def twoC4Graph : SimpleGraph (Fin 8) where
  Adj u v :=
    (u.1, v.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4)] ∨
    (v.1, u.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4)]
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance instDecidableRelTwoC4 : DecidableRel twoC4Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1, v.1) ∈ _ ∨ (v.1, u.1) ∈ _))

private lemma twoC4Graph_walk_lt_four {u v : Fin 8} (p : twoC4Graph.Walk u v) (hu : u.1 < 4) :
    v.1 < 4 := by
  induction p with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih
    fin_cases a <;> fin_cases b <;> simp_all [twoC4Graph]

private lemma twoC4Graph_reach_zero_or_four (u : Fin 8) :
    (u.1 < 4 ∧ twoC4Graph.Reachable u 0) ∨ (4 ≤ u.1 ∧ twoC4Graph.Reachable u 4) := by
  fin_cases u
  · exact Or.inl ⟨by decide, .rfl⟩
  · exact Or.inl ⟨by decide, Adj.reachable (by decide : twoC4Graph.Adj 1 0)⟩
  · exact Or.inl ⟨by decide, Reachable.trans
      (Adj.reachable (by decide : twoC4Graph.Adj 2 1))
      (Adj.reachable (by decide : twoC4Graph.Adj 1 0))⟩
  · exact Or.inl ⟨by decide, Adj.reachable (by decide : twoC4Graph.Adj 3 0)⟩
  · exact Or.inr ⟨by decide, .rfl⟩
  · exact Or.inr ⟨by decide, Adj.reachable (by decide : twoC4Graph.Adj 5 4)⟩
  · exact Or.inr ⟨by decide, Reachable.trans
      (Adj.reachable (by decide : twoC4Graph.Adj 6 5))
      (Adj.reachable (by decide : twoC4Graph.Adj 5 4))⟩
  · exact Or.inr ⟨by decide, Adj.reachable (by decide : twoC4Graph.Adj 7 4)⟩

private lemma twoC4_row_sum (x : Fin 8 → ℝ) (u a b : Fin 8) (hab : a ≠ b)
    (hadj : ∀ v : Fin 8, twoC4Graph.Adj u v ↔ v = a ∨ v = b) :
    signedAdjLin twoC4Graph (fun _ ↦ 1) x u = x a + x b := by
  have hsub : ({a, b} : Finset (Fin 8)).sum
      (fun v ↦ signedAdjMatrix twoC4Graph (fun _ ↦ 1) u v * x v) =
      ∑ v : Fin 8, signedAdjMatrix twoC4Graph (fun _ ↦ 1) u v * x v :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
      rw [signedAdjMatrix_apply_of_not_adj (by rw [hadj]; simpa using hv), zero_mul]
  rw [signedAdjLin_apply, ← hsub, Finset.sum_pair hab,
    signedAdjMatrix_apply_of_adj ((hadj a).mpr (Or.inl rfl)),
    signedAdjMatrix_apply_of_adj ((hadj b).mpr (Or.inr rfl))]
  simp

/-- Counterexample (`2C_4`) showing that connectedness in `lemma_2_9` cannot be dropped:
`twoC4Graph` has no isolated vertices, is not a cycle graph, and satisfies `η = 4`, `p = 0`,
`c = 2`, violating `η + 1 ≤ p + 2c`. -/
theorem lemma_2_9_disconnected_counterexample :
    ∃ (G : SimpleGraph (Fin 8)) (σ : Sym2 (Fin 8) → ℤˣ),
      HasNoIsolatedVertices G ∧ ¬ IsCycleGraph G ∧ signedNullity G σ = 4 ∧
        pendantCount G = 0 ∧ cyclomaticNum G = 2 ∧
        ¬ (signedNullity G σ + 1 ≤ pendantCount G + 2 * cyclomaticNum G) := by
  classical
  let σ : Sym2 (Fin 8) → ℤˣ := fun _ ↦ 1
  have hker_iff : ∀ x : Fin 8 → ℝ, x ∈ LinearMap.ker (signedAdjLin twoC4Graph σ) ↔
      x 0 + x 2 = 0 ∧ x 1 + x 3 = 0 ∧ x 4 + x 6 = 0 ∧ x 5 + x 7 = 0 := by
    intro x
    have r0 := twoC4_row_sum x 0 1 3 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r1 := twoC4_row_sum x 1 0 2 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r2 := twoC4_row_sum x 2 1 3 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r3 := twoC4_row_sum x 3 0 2 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r4 := twoC4_row_sum x 4 5 7 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r5 := twoC4_row_sum x 5 4 6 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r6 := twoC4_row_sum x 6 5 7 (by decide) (fun v ↦ by fin_cases v <;> decide)
    have r7 := twoC4_row_sum x 7 4 6 (by decide) (fun v ↦ by fin_cases v <;> decide)
    constructor
    · intro hx
      have e1 := congrFun hx 1; have e0 := congrFun hx 0
      have e5 := congrFun hx 5; have e4 := congrFun hx 4
      rw [Pi.zero_apply] at e1 e0 e5 e4
      exact ⟨r1 ▸ e1, r0 ▸ e0, r5 ▸ e5, r4 ▸ e4⟩
    · rintro ⟨h02, h13, h46, h57⟩
      ext u; rw [Pi.zero_apply]
      fin_cases u <;> [exact r0.trans h13; exact r1.trans h02; exact r2.trans h13;
        exact r3.trans h02; exact r4.trans h57; exact r5.trans h46;
        exact r6.trans h57; exact r7.trans h46]
  have hnull : signedNullity twoC4Graph σ = 4 := by
    let φ : LinearMap.ker (signedAdjLin twoC4Graph σ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun x ↦ ![x.1 0, x.1 1, x.1 4, x.1 5]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }
    have hbij : Function.Bijective φ := by
      refine ⟨?_, fun f ↦ ?_⟩
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
        rcases (hker_iff x.1).mp x.2 with ⟨h02, h13, h46, h57⟩
        have h0 : x.1 0 = 0 := congrFun hx 0
        have h1 : x.1 1 = 0 := congrFun hx 1
        have h4 : x.1 4 = 0 := congrFun hx 2
        have h5 : x.1 5 = 0 := congrFun hx 3
        have h2 : x.1 2 = 0 := by linarith
        have h3 : x.1 3 = 0 := by linarith
        have h6 : x.1 6 = 0 := by linarith
        have h7 : x.1 7 = 0 := by linarith
        ext u
        fin_cases u
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact h7
      · let vec : Fin 8 → ℝ := ![f 0, f 1, -f 0, -f 1, f 2, f 3, -f 2, -f 3]
        refine ⟨⟨vec, (hker_iff vec).mpr ⟨by simp [vec], by simp [vec], by simp [vec],
          by simp [vec]⟩⟩, by ext i; fin_cases i <;> rfl⟩
    rw [signedNullity_def, (LinearEquiv.ofBijective φ hbij).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  have hdeg2 : ∀ v : Fin 8, twoC4Graph.degree v = 2 := fun v ↦ by
    rw [← twoC4Graph.card_neighborFinset_eq_degree]
    have hfilt : twoC4Graph.neighborFinset v =
        @Finset.filter (Fin 8) (fun w ↦ twoC4Graph.Adj v w) (instDecidableRelTwoC4 v)
          Finset.univ := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt]
    fin_cases v <;> decide
  have hpend : pendantCount twoC4Graph = 0 := by
    rw [pendantCount_eq_filter_isPendant, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [SimpleGraph.isPendant_iff, hdeg2 v]
    decide
  have hcyc : cyclomaticNum twoC4Graph = 2 := by
    let _ : Fintype twoC4Graph.edgeSet := Fintype.ofFinite _
    rw [cyclomaticNum_eq_cyclomaticNumber, SimpleGraph.cyclomaticNumber_def]
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card]
    have hed : Nat.card twoC4Graph.edgeSet = 8 := by
      have hsum := twoC4Graph.sum_degrees_eq_twice_card_edges
      simp_rw [hdeg2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_eq_nat_card] at hsum
      omega
    let eCC : twoC4Graph.ConnectedComponent ≃ Bool :=
      { toFun := ConnectedComponent.lift (fun u : Fin 8 ↦ decide (u.1 < 4)) fun a b p _ ↦ by
          by_cases ha : a.1 < 4
          · have hb := twoC4Graph_walk_lt_four p ha
            simp [ha, hb]
          · have hb : ¬ b.1 < 4 := fun hb' ↦ ha (twoC4Graph_walk_lt_four p.reverse hb')
            simp [ha, hb]
        invFun := fun b ↦ if b then twoC4Graph.connectedComponentMk 0
          else twoC4Graph.connectedComponentMk 4
        left_inv := ConnectedComponent.ind fun u ↦ by
          dsimp only
          rw [ConnectedComponent.lift_mk]
          rcases twoC4Graph_reach_zero_or_four u with ⟨h1, hr⟩ | ⟨h1, hr⟩
          · rw [decide_eq_true h1]; simp [(ConnectedComponent.sound hr).symm]
          · rw [decide_eq_false (by omega)]; simp [(ConnectedComponent.sound hr).symm]
        right_inv := fun b ↦ by cases b <;> simp [ConnectedComponent.lift_mk] }
    have hcc : Nat.card twoC4Graph.ConnectedComponent = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr eCC, Fintype.card_bool]
    rw [hed, hcc, Nat.card_fin]
  refine ⟨twoC4Graph, σ, ?_, ?_, hnull, hpend, hcyc, by omega⟩
  · rw [hasNoIsolatedVertices_def]
    intro v; fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩
  · rw [isCycleGraph_def]; rintro ⟨_, ⟨e⟩⟩
    have hrc : ∀ k : ℕ, (hk : k < 8) → (cycleGraph 8).Reachable 0 ⟨k, hk⟩ := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ .rfl
      | succ m ih =>
        intro hm
        refine Reachable.trans (ih (by omega)) (Adj.reachable ?_)
        rw [cycleGraph_adj]; right
        rw [sub_eq_iff_eq_add']
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
    have h04 : (cycleGraph 8).Reachable (e 0) (e 4) :=
      (hrc (e 0).1 (e 0).2).symm.trans (hrc (e 4).1 (e 4).2)
    have hr04 : twoC4Graph.Reachable 0 4 := (e.reachable_iff).mp h04
    obtain ⟨p⟩ := hr04
    exact absurd (twoC4Graph_walk_lt_four p (by decide)) (by decide)

/-- Counterexample (`K_1`) showing that the `2 ≤ Fintype.card V` order hypothesis in `lemma_2_9`
cannot be dropped: the connected single-vertex graph is not a cycle and has `η = 1`, `p = 0`,
`c = 0`, violating `η ≤ p + 2c - 1` (in `ℤ` as well as `η + 1 ≤ p + 2c` in `ℕ`). -/
theorem lemma_2_9_single_vertex_counterexample :
    ∃ (G : SimpleGraph (Fin 1)) (σ : Sym2 (Fin 1) → ℤˣ),
      G.Connected ∧ ¬ IsCycleGraph G ∧ signedNullity G σ = 1 ∧
        pendantCount G = 0 ∧ cyclomaticNum G = 0 ∧
        ¬ ((signedNullity G σ : ℤ) ≤
          (pendantCount G : ℤ) + 2 * (cyclomaticNum G : ℤ) - 1) := by
  classical
  let G : SimpleGraph (Fin 1) := ⊥
  let σ : Sym2 (Fin 1) → ℤˣ := fun _ ↦ 1
  have hConn : G.Connected :=
    ⟨fun x y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]⟩
  have hNotCyc : ¬ IsCycleGraph G := fun hC ↦ by
    have := ((isCycleGraph_def G).mp hC).1
    simp at this
  have hzero : signedAdjMatrix G σ = 0 := by
    ext u v
    exact signedAdjMatrix_apply_of_not_adj (by simp [G])
  have hrk : signedRank G σ = 0 := by rw [signedRank_def, hzero, Matrix.rank_zero]
  have hnull : signedNullity G σ = 1 := by
    have hrn := signedRank_add_signedNullity G σ
    rw [hrk, Fintype.card_fin] at hrn
    omega
  have hpend : pendantCount G = 0 := by
    rw [pendantCount_eq_filter_isPendant, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [SimpleGraph.isPendant_iff]
    simp [G]
  have hcyc : cyclomaticNum G = 0 := by
    rw [cyclomaticNum_eq_cyclomaticNumber, SimpleGraph.cyclomaticNumber_bot]
  exact ⟨G, σ, hConn, hNotCyc, hnull, hpend, hcyc, by omega⟩

end Counterexample

end Papers.arxiv_2109_02830
