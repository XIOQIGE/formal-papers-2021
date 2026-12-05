module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.PartitionTrees
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

/-!
# Trivially Perfect Completion and `VPT-sum`

This module formalizes Theorem `thm:VPTeqTPC` (`main.tex:491-493`) of `arXiv:2105.12093`:
a finite graph `G` (connected or disconnected) admits a trivially perfect completion with at most
`k` added edges if and only if `VPT-sum(G) ≤ k + n(G) + m(G)`.

## Main results

* `edgeFinset_card_closureGraph_add_card`: for any vertex partition tree `T`, the edge count of
  its ancestor-closure `T.closureGraph` plus `|V|` equals `T.vptSum`.
* `vptSum_of_eq_closureGraph`, `vptSumForest_of_isTriviallyPerfect`: for any trivially perfect
  graph `G`, `VPT-sum(G) = m(G) + n(G)`.
* `vptSumForest_le_of_le_of_isTriviallyPerfect`: monotonicity `vptSumForest G ≤ vptSumForest G'`
  whenever `G ≤ G'` and `G'` is trivially perfect.
* `exists_triviallyPerfectCompletion_iff_vptSumForest_le`: Theorem (`thm:VPTeqTPC`,
  `main.tex:491-493`).
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

private lemma sum_over_components_tp {V : Type u} [Fintype V] (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] (f : V → ℕ) :
    ∑ v : V, f v =
      ∑ C : H.ConnectedComponent,
        (have : Fintype C := by classical exact Fintype.ofFinite _
         ∑ x : C, f x.1) := by
  classical
  have h1 : ∀ C : H.ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _
       ∑ x : C, f x.1) =
      ∑ v ∈ Finset.univ.filter (fun v : V => H.connectedComponentMk v = C), f v := by
    intro C
    let _ : Fintype C := Fintype.ofFinite _
    refine Finset.sum_bij (fun (x : C) _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  simp_rw [h1]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f).symm

private def homOfLE {W : Type u} {H₁ H₂ : SimpleGraph W} (h : H₁ ≤ H₂) : H₁ →g H₂ :=
  { toFun := id
    map_rel' := fun hab => h hab }

/-- The number of edges of the ancestor-closure `T.closureGraph` plus `|V|` equals `T.vptSum`. -/
theorem edgeFinset_card_closureGraph_add_card {V : Type u} [Fintype V] {G : SimpleGraph V}
    (T : VertexPartitionTree G) [DecidableRel T.closureGraph.Adj] :
    T.closureGraph.edgeFinset.card + Fintype.card V = T.vptSum := by
  classical
  have hstrict : ∀ v : V,
      (Finset.univ.filter (fun u : V => u ≠ v ∧ T.IsAncestor u v)).card + 1 = T.vertexDepth v := by
    intro v
    have hanc := T.card_ancestors_eq_vertexDepth v
    have hv_mem : v ∈ Finset.univ.filter (fun u : V => T.IsAncestor u v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.isAncestor_refl v⟩
    have herase : (Finset.univ.filter (fun u : V => T.IsAncestor u v)).erase v =
        Finset.univ.filter (fun u : V => u ≠ v ∧ T.IsAncestor u v) := by
      ext u
      simp [Finset.mem_erase, Finset.mem_filter]
    rw [← herase, Finset.card_erase_add_one hv_mem, hanc]
  have hedge : T.closureGraph.edgeFinset.card =
      ∑ v : V, (Finset.univ.filter (fun u : V => u ≠ v ∧ T.IsAncestor u v)).card := by
    let P : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ T.IsAncestor p.1 p.2)
    have hcard_P : P.card =
        ∑ v : V, (Finset.univ.filter (fun u : V => u ≠ v ∧ T.IsAncestor u v)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    rw [← hcard_P]
    symm
    refine Finset.card_bij (fun (p : V × V) _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hne, hanc⟩
      exact T.closureGraph.mem_edgeFinset.mpr (T.closureGraph_adj.mpr ⟨hne, Or.inl hanc⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨hne₁, hanc₁⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨_, hanc₂⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [← h1, ← h2] at hanc₂
        exact absurd (hanc₁.antisymm hanc₂) hne₁
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases T.closureGraph_adj.mp (T.closureGraph.mem_edgeFinset.mp he) with ⟨hne, h | h⟩
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, h⟩, Sym2.eq_swap⟩
  rw [VertexPartitionTree.vptSum_eq_sum, hedge]
  calc (∑ v : V, (Finset.univ.filter (fun u : V => u ≠ v ∧ T.IsAncestor u v)).card) +
        Fintype.card V
      = ∑ v : V, ((Finset.univ.filter (fun u : V => u ≠ v ∧ T.IsAncestor u v)).card + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    _ = ∑ v : V, T.vertexDepth v := Finset.sum_congr rfl fun v _ => hstrict v

/-- For a connected trivially perfect graph `G` with generating tree `T`,
`VPT-sum(G) = m(G) + n(G)`. -/
theorem vptSum_of_eq_closureGraph {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (T : VertexPartitionTree G) (hG : G = T.closureGraph) :
    vptSum G = G.edgeFinset.card + Fintype.card V := by
  classical
  apply le_antisymm
  · have h1 := vptSum_le T
    have h2 := edgeFinset_card_closureGraph_add_card T
    have heq : G.edgeFinset = T.closureGraph.edgeFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset, hG]
    rw [heq]
    omega
  · obtain ⟨T', hT'⟩ := exists_vptSum_eq T.connected
    rw [← hT']
    have hsub : G.edgeFinset ⊆ T'.closureGraph.edgeFinset := by
      intro e he
      rcases e with ⟨a, b⟩
      exact T'.closureGraph.mem_edgeFinset.mpr (T'.le_closureGraph (G.mem_edgeFinset.mp he))
    have hle := Finset.card_le_card hsub
    have h2 := edgeFinset_card_closureGraph_add_card T'
    omega

/-- For any finite trivially perfect graph `G` (connected or disconnected),
`vptSumForest G = m(G) + n(G)`. -/
theorem vptSumForest_of_isTriviallyPerfect {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hTP : IsTriviallyPerfect G) :
    vptSumForest G = G.edgeFinset.card + Fintype.card V := by
  classical
  let _ : Fintype G.ConnectedComponent := fintypeConnectedComponent G
  rw [vptSumForest_eq_sum]
  have hcomp : ∀ C : G.ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph) =
      (have : Fintype C := Fintype.ofFinite _;
        C.toSimpleGraph.edgeFinset.card + Fintype.card C) := by
    intro C
    let _ : Fintype C := Fintype.ofFinite _
    obtain ⟨T, hT⟩ := (isTriviallyPerfect_iff.mp hTP) C
    exact vptSum_of_eq_closureGraph T hT
  simp_rw [hcomp, Finset.sum_add_distrib]
  have hV : ∑ C : G.ConnectedComponent, (have : Fintype C := Fintype.ofFinite _; Fintype.card C) =
      Fintype.card V := by
    have h1 := sum_over_components_tp G (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hE : ∑ C : G.ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _; C.toSimpleGraph.edgeFinset.card) =
      G.edgeFinset.card := by
    let P : Finset (Σ C : G.ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; C.toSimpleGraph.edgeFinset)) := Finset.univ
    have hcard_P : P.card = ∑ C : G.ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; C.toSimpleGraph.edgeFinset.card) := by
      simp only [P, Finset.card_univ, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun C _ => ?_
      let _ : Fintype C := Fintype.ofFinite _
      exact Fintype.card_coe _
    rw [← hcard_P]
    refine Finset.card_bij (fun p _ => Sym2.map Subtype.val p.2.1) ?_ ?_ ?_
    · intro ⟨C, ⟨e, he⟩⟩ _
      let _ : Fintype C := Fintype.ofFinite _
      rcases e with ⟨a, b⟩
      exact G.mem_edgeFinset.mpr (C.toSimpleGraph.mem_edgeFinset.mp he)
    · intro ⟨C₁, ⟨e₁, he₁⟩⟩ _ ⟨C₂, ⟨e₂, he₂⟩⟩ _ heq
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
      have heq' : s(a₁.1, b₁.1) = s(a₂.1, b₂.1) := heq
      have hC : C₁ = C₂ := by
        rcases Sym2.eq_iff.mp heq' with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact a₁.2.symm.trans (by rw [ha]; exact a₂.2)
        · exact a₁.2.symm.trans (by rw [ha]; exact b₂.2)
      subst hC
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he
      set C := G.connectedComponentMk a
      have hb : b ∈ C.supp := ConnectedComponent.sound hadj.symm.reachable
      have heC : s((⟨a, rfl⟩ : C), (⟨b, hb⟩ : C)) ∈
          (have : Fintype C := Fintype.ofFinite _; C.toSimpleGraph.edgeFinset) := by
        let _ : Fintype C := Fintype.ofFinite _
        exact C.toSimpleGraph.mem_edgeFinset.mpr hadj
      exact ⟨⟨C, ⟨s(⟨a, rfl⟩, ⟨b, hb⟩), heC⟩⟩, Finset.mem_univ _, rfl⟩
  rw [← hV, ← hE]

/-- Monotonicity of `vptSumForest`: if `G ≤ G'` and `G'` is trivially perfect, then
`vptSumForest G ≤ vptSumForest G'`. -/
theorem vptSumForest_le_of_le_of_isTriviallyPerfect {V : Type u} [Fintype V]
    {G G' : SimpleGraph V} (hle : G ≤ G') (hTP : IsTriviallyPerfect G') :
    vptSumForest G ≤ vptSumForest G' := by
  classical
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (H H' : SimpleGraph W),
      Fintype.card W ≤ n → H ≤ H' → IsTriviallyPerfect H' →
      vptSumForest H ≤ vptSumForest H' from
    this (Fintype.card V) G G' le_rfl hle hTP
  intro n
  induction n with
  | zero =>
    intro W _ H H' hn _ _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
    let _ : Fintype H'.ConnectedComponent := fintypeConnectedComponent H'
    have : IsEmpty H.ConnectedComponent := ⟨fun C => isEmptyElim C.out⟩
    rw [vptSumForest_eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.zero_le _
  | succ n ih =>
    intro W _ H H' hn hle hTP
    let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent H
    let _ : Fintype H'.ConnectedComponent := fintypeConnectedComponent H'
    -- Decompose `H` along the connected components of `H'`
    have hsplit_H : vptSumForest H =
        ∑ C' : H'.ConnectedComponent,
          (have : Fintype C' := Fintype.ofFinite _
           vptSumForest (H.induce C'.supp)) := by
      rw [vptSumForest_eq_sum]
      let mapC : H.ConnectedComponent → H'.ConnectedComponent := fun C =>
        C.lift (fun w => H'.connectedComponentMk w) (fun _ _ hab _ =>
          ConnectedComponent.sound ⟨hab.map (homOfLE hle)⟩)
      rw [← Finset.sum_fiberwise_of_maps_to (g := mapC) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun C' _ => ?_
      let _ : Fintype C' := Fintype.ofFinite _
      let _ : Fintype (H.induce C'.supp).ConnectedComponent := fintypeConnectedComponent _
      rw [vptSumForest_eq_sum]
      have hmapC_out : ∀ C : H.ConnectedComponent, mapC C = H'.connectedComponentMk C.out := by
        intro C
        have h := congrArg mapC C.out_eq.symm
        exact h
      refine Finset.sum_bij
        (fun (C : H.ConnectedComponent)
            (hC : C ∈ Finset.univ.filter (fun C => mapC C = C')) =>
          (H.induce C'.supp).connectedComponentMk ⟨C.out, (hmapC_out C).symm.trans
            (Finset.mem_filter.mp hC).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro C₁ hC₁ C₂ hC₂ heq
        obtain ⟨p⟩ := ConnectedComponent.exact heq
        have hr : H.Reachable C₁.out C₂.out := ⟨p.map (Embedding.induce C'.supp).toHom⟩
        exact C₁.out_eq.symm.trans ((ConnectedComponent.sound hr).trans C₂.out_eq)
      · intro K _
        set C := H.connectedComponentMk K.out.1
        have hmapC : mapC C = C' := K.out.2
        refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapC⟩, ?_⟩
        obtain ⟨p⟩ := ConnectedComponent.exact C.out_eq
        have hp_in : ∀ w ∈ p.support, w ∈ C'.supp := fun w hw => by
          have hr : H.Reachable C.out w := ⟨p.takeUntil w hw⟩
          have hr' : H'.Reachable C.out w := hr.map (homOfLE hle)
          exact (ConnectedComponent.sound hr'.symm).trans ((hmapC_out C).symm.trans hmapC)
        have hrK : (H.induce C'.supp).Reachable
            ⟨C.out, hp_in C.out (Walk.start_mem_support p)⟩ K.out :=
          ⟨p.induce C'.supp hp_in⟩
        exact (ConnectedComponent.sound hrK).trans K.out_eq
      · intro C hC
        let _ : Fintype C := Fintype.ofFinite _
        set K := (H.induce C'.supp).connectedComponentMk
          ⟨C.out, (hmapC_out C).symm.trans (Finset.mem_filter.mp hC).2⟩
        let _ : Fintype K := Fintype.ofFinite _
        have hmemC : ∀ x : C, x.1 ∈ C'.supp := fun x => by
          have hr : H.Reachable x.1 C.out := ConnectedComponent.exact (x.2.trans C.out_eq.symm)
          exact (ConnectedComponent.sound (hr.map (homOfLE hle))).trans
            ((hmapC_out C).symm.trans (Finset.mem_filter.mp hC).2)
        let φ : C.toSimpleGraph ≃g K.toSimpleGraph :=
          { toFun := fun x => ⟨⟨x.1, hmemC x⟩, by
              obtain ⟨p⟩ := ConnectedComponent.exact (x.2.trans C.out_eq.symm)
              have hp_in : ∀ w ∈ p.support, w ∈ C'.supp := fun w hw => by
                have hr : H.Reachable x.1 w := ⟨p.takeUntil w hw⟩
                exact (ConnectedComponent.sound
                  (hr.symm.map (homOfLE hle))).trans (hmemC x)
              exact ConnectedComponent.sound ⟨p.induce C'.supp hp_in⟩⟩
            invFun := fun y => ⟨y.1.1, by
              obtain ⟨p⟩ := ConnectedComponent.exact y.2
              have hr : H.Reachable y.1.1 C.out := ⟨p.map (Embedding.induce C'.supp).toHom⟩
              exact (ConnectedComponent.sound hr).trans C.out_eq⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact vptSum_iso φ
    rw [hsplit_H, vptSumForest_eq_sum]
    refine Finset.sum_le_sum fun C' _ => ?_
    let _ : Fintype C' := Fintype.ofFinite _
    obtain ⟨T', hT'⟩ := (isTriviallyPerfect_iff.mp hTP) C'
    cases T' with
    | node r hconn' children =>
      let HC := H.induce C'.supp
      let _ : Fintype HC.ConnectedComponent := fintypeConnectedComponent HC
      let _ : Fintype (HC.induce ({r}ᶜ : Set C')).ConnectedComponent := fintypeConnectedComponent _
      let _ : Fintype (C'.toSimpleGraph.induce ({r}ᶜ : Set C')).ConnectedComponent :=
        fintypeConnectedComponent _
      set K₀ := HC.connectedComponentMk r
      let _ : Fintype K₀ := Fintype.ofFinite _
      have hHC_le : HC ≤ C'.toSimpleGraph := fun a b hab => hle hab
      have hK₀_le : vptSum K₀.toSimpleGraph ≤ Fintype.card K₀ +
          vptSumForest (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)) := by
        rw [vptSum_eq_rec K₀.connected_toSimpleGraph]
        have hstep := Finset.inf'_le
          (s := Finset.univ)
          (f := fun v : K₀ =>
            have : Fintype (K₀.toSimpleGraph.induce ({v}ᶜ : Set K₀)).ConnectedComponent :=
              fintypeConnectedComponent _
            Fintype.card K₀ +
              ∑ D : (K₀.toSimpleGraph.induce ({v}ᶜ : Set K₀)).ConnectedComponent,
                (have : Fintype D := Fintype.ofFinite _; vptSum D.toSimpleGraph))
          (Finset.mem_univ (⟨r, rfl⟩ : K₀))
        let _ : Fintype (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).ConnectedComponent :=
          fintypeConnectedComponent _
        rw [vptSumForest_eq_sum]
        exact hstep
      have hHC_del : vptSumForest HC ≤
          Fintype.card C' + vptSumForest (HC.induce ({r}ᶜ : Set C')) := by
        rw [vptSumForest_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ K₀)]
        have hcard_K₀ : Fintype.card K₀ ≤ Fintype.card C' := Fintype.card_subtype_le _
        have hsum_del : vptSumForest (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)) +
            ∑ K ∈ Finset.univ.erase K₀,
              (have : Fintype K := Fintype.ofFinite _; vptSum K.toSimpleGraph) =
            vptSumForest (HC.induce ({r}ᶜ : Set C')) := by
          let _ : Fintype (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).ConnectedComponent :=
            fintypeConnectedComponent _
          rw [vptSumForest_eq_sum, vptSumForest_eq_sum]
          let inK₀ : (HC.induce ({r}ᶜ : Set C')).ConnectedComponent → Prop :=
            fun D => HC.connectedComponentMk D.out.1 = K₀
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ inK₀]
          congr 1
          · refine Finset.sum_bij (fun D _ =>
                (HC.induce ({r}ᶜ : Set C')).connectedComponentMk ⟨D.out.1.1, fun h =>
                  D.out.2 (Subtype.ext h)⟩) ?_ ?_ ?_ ?_
            · intro D _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              set D' := (HC.induce ({r}ᶜ : Set C')).connectedComponentMk
                ⟨D.out.1.1, fun h => D.out.2 (Subtype.ext h)⟩
              obtain ⟨p⟩ := ConnectedComponent.exact D'.out_eq
              have hr : HC.Reachable D'.out.1 D.out.1.1 :=
                ⟨p.map (Embedding.induce ({r}ᶜ : Set C')).toHom⟩
              exact (ConnectedComponent.sound hr).trans D.out.1.2
            · intro D₁ _ D₂ _ heq
              obtain ⟨p⟩ := ConnectedComponent.exact heq
              have hp_K₀ : ∀ w ∈ p.support, w.1 ∈ K₀.supp := fun w hw => by
                have hr : HC.Reachable D₁.out.1.1 w.1 :=
                  ⟨(p.takeUntil w hw).map (Embedding.induce ({r}ᶜ : Set C')).toHom⟩
                exact (ConnectedComponent.sound hr.symm).trans D₁.out.1.2
              have hwalk : ∀ {a b : {w : C' // w ∈ ({r}ᶜ : Set C')}}
                  (q : (HC.induce ({r}ᶜ : Set C')).Walk a b)
                  (ha : a.1 ∈ K₀.supp) (hb : b.1 ∈ K₀.supp)
                  (hq : ∀ w ∈ q.support, w.1 ∈ K₀.supp),
                  (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).Walk
                    ⟨⟨a.1, ha⟩, fun h => a.2 (Set.mem_singleton_iff.mpr
                      (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
                    ⟨⟨b.1, hb⟩, fun h => b.2 (Set.mem_singleton_iff.mpr
                      (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ := by
                intro a b q
                induction q with
                | nil => intro ha hb _; exact Walk.nil
                | @cons x y z hxy q ihq =>
                  intro hx hz hq
                  have hy : y.1 ∈ K₀.supp :=
                    hq y (List.mem_cons_of_mem _ (Walk.start_mem_support q))
                  exact Walk.cons
                    (show (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).Adj
                        ⟨⟨x.1, hx⟩, fun h => x.2 (Set.mem_singleton_iff.mpr
                          (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
                        ⟨⟨y.1, hy⟩, fun h => y.2 (Set.mem_singleton_iff.mpr
                          (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ from hxy)
                    (ihq hy hz fun w hw => hq w (List.mem_cons_of_mem _ hw))
              have hreachK : (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).Reachable
                  D₁.out D₂.out := ⟨hwalk p D₁.out.1.2 D₂.out.1.2 hp_K₀⟩
              exact D₁.out_eq.symm.trans ((ConnectedComponent.sound hreachK).trans D₂.out_eq)
            · intro D' hD'
              have hK : HC.connectedComponentMk D'.out.1 = K₀ := (Finset.mem_filter.mp hD').2
              set D := (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).connectedComponentMk
                ⟨⟨D'.out.1, hK⟩, fun h => D'.out.2 (Set.mem_singleton_iff.mpr
                  (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
              refine ⟨D, Finset.mem_univ _, ?_⟩
              obtain ⟨p⟩ := ConnectedComponent.exact D.out_eq
              let mapE : (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)) →g
                  (HC.induce ({r}ᶜ : Set C')) :=
                { toFun := fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩
                  map_rel' := id }
              exact (ConnectedComponent.sound ⟨p.map mapE⟩).trans D'.out_eq
            · intro D _
              let _ : Fintype D := Fintype.ofFinite _
              set D' := (HC.induce ({r}ᶜ : Set C')).connectedComponentMk
                ⟨D.out.1.1, fun h => D.out.2 (Subtype.ext h)⟩
              let _ : Fintype D' := Fintype.ofFinite _
              let mapE : (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)) →g
                  (HC.induce ({r}ᶜ : Set C')) :=
                { toFun := fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩
                  map_rel' := id }
              have hto : ∀ x : D, mapE x.1 ∈ D'.supp := fun x => by
                obtain ⟨p⟩ := ConnectedComponent.exact (x.2.trans D.out_eq.symm)
                exact ConnectedComponent.sound ⟨p.map mapE⟩
              have hinv : ∀ y : D', y.1.1 ∈ K₀.supp := fun y => by
                obtain ⟨p⟩ := ConnectedComponent.exact y.2
                have hr : HC.Reachable y.1.1 D.out.1.1 :=
                  ⟨p.map (Embedding.induce ({r}ᶜ : Set C')).toHom⟩
                exact (ConnectedComponent.sound hr).trans D.out.1.2
              let φ : D.toSimpleGraph ≃g D'.toSimpleGraph :=
                { toFun := fun x => ⟨mapE x.1, hto x⟩
                  invFun := fun y =>
                    ⟨⟨⟨y.1.1, hinv y⟩, fun h => y.1.2 (Set.mem_singleton_iff.mpr
                      (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩, by
                      obtain ⟨p⟩ := ConnectedComponent.exact y.2
                      have hwalk : ∀ {a b : {w : C' // w ∈ ({r}ᶜ : Set C')}}
                          (q : (HC.induce ({r}ᶜ : Set C')).Walk a b)
                          (ha : a.1 ∈ K₀.supp) (hb : b.1 ∈ K₀.supp),
                          (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).Walk
                            ⟨⟨a.1, ha⟩, fun h => a.2 (Set.mem_singleton_iff.mpr
                              (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
                            ⟨⟨b.1, hb⟩, fun h => b.2 (Set.mem_singleton_iff.mpr
                              (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ := by
                        intro a b q
                        induction q with
                        | nil => intro ha hb; exact Walk.nil
                        | @cons x y z hxy q ihq =>
                          intro hx hz
                          have hy : y.1 ∈ K₀.supp :=
                            (ConnectedComponent.sound
                              (Adj.reachable (show HC.Adj x.1 y.1 from hxy)).symm).trans hx
                          exact Walk.cons
                            (show (K₀.toSimpleGraph.induce ({⟨r, rfl⟩}ᶜ : Set K₀)).Adj
                                ⟨⟨x.1, hx⟩, fun h => x.2 (Set.mem_singleton_iff.mpr
                                  (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩
                                ⟨⟨y.1, hy⟩, fun h => y.2 (Set.mem_singleton_iff.mpr
                                  (congrArg Subtype.val (Set.mem_singleton_iff.mp h)))⟩ from hxy)
                            (ihq hy hz)
                      exact (ConnectedComponent.sound
                        ⟨hwalk p (hinv y) D.out.1.2⟩).trans D.out_eq⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_rel_iff' := Iff.rfl }
              exact vptSum_iso φ
          · refine Finset.sum_bij (fun K hK =>
                (HC.induce ({r}ᶜ : Set C')).connectedComponentMk
                  ⟨K.out, fun h => (Finset.mem_erase.mp hK).1 (K.out_eq.symm.trans (h ▸ rfl))⟩)
              ?_ ?_ ?_ ?_
            · intro K hK
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq => ?_⟩
              set D' := (HC.induce ({r}ᶜ : Set C')).connectedComponentMk
                ⟨K.out, fun h => (Finset.mem_erase.mp hK).1 (K.out_eq.symm.trans (h ▸ rfl))⟩
              obtain ⟨p⟩ := ConnectedComponent.exact D'.out_eq
              have hr : HC.Reachable D'.out.1 K.out :=
                ⟨p.map (Embedding.induce ({r}ᶜ : Set C')).toHom⟩
              exact (Finset.mem_erase.mp hK).1 (K.out_eq.symm.trans
                ((ConnectedComponent.sound hr.symm).trans hEq))
            · intro K₁ _ K₂ _ heq
              obtain ⟨p⟩ := ConnectedComponent.exact heq
              have hr : HC.Reachable K₁.out K₂.out :=
                ⟨p.map (Embedding.induce ({r}ᶜ : Set C')).toHom⟩
              exact K₁.out_eq.symm.trans ((ConnectedComponent.sound hr).trans K₂.out_eq)
            · intro D' hD'
              have hne : HC.connectedComponentMk D'.out.1 ≠ K₀ := (Finset.mem_filter.mp hD').2
              set K := HC.connectedComponentMk D'.out.1
              refine ⟨K, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
              obtain ⟨p⟩ := ConnectedComponent.exact K.out_eq
              have hp_ne : ∀ w ∈ p.support, w ≠ r := fun w hw hwr => by
                have hr : HC.Reachable K.out w := ⟨p.takeUntil w hw⟩
                exact hne (K.out_eq.symm.trans ((ConnectedComponent.sound hr).trans (hwr ▸ rfl)))
              exact (ConnectedComponent.sound ⟨p.induce ({r}ᶜ : Set C') hp_ne⟩).trans D'.out_eq
            · intro K hK
              let _ : Fintype K := Fintype.ofFinite _
              have hne : K ≠ K₀ := (Finset.mem_erase.mp hK).1
              set D' := (HC.induce ({r}ᶜ : Set C')).connectedComponentMk
                ⟨K.out, fun h => hne (K.out_eq.symm.trans (h ▸ rfl))⟩
              let _ : Fintype D' := Fintype.ofFinite _
              have hx_ne : ∀ x : K, x.1 ≠ r := fun x hxr => hne (x.2.symm.trans (hxr ▸ rfl))
              let φ : K.toSimpleGraph ≃g D'.toSimpleGraph :=
                { toFun := fun x => ⟨⟨x.1, hx_ne x⟩, by
                    obtain ⟨p⟩ := ConnectedComponent.exact (x.2.trans K.out_eq.symm)
                    have hp_ne : ∀ w ∈ p.support, w ≠ r := fun w hw hwr => by
                      have hr : HC.Reachable x.1 w := ⟨p.takeUntil w hw⟩
                      exact hne (x.2.symm.trans
                        ((ConnectedComponent.sound hr).trans (hwr ▸ rfl)))
                    exact ConnectedComponent.sound ⟨p.induce ({r}ᶜ : Set C') hp_ne⟩⟩
                  invFun := fun y => ⟨y.1.1, by
                    obtain ⟨p⟩ := ConnectedComponent.exact y.2
                    have hr : HC.Reachable y.1.1 K.out :=
                      ⟨p.map (Embedding.induce ({r}ᶜ : Set C')).toHom⟩
                    exact (ConnectedComponent.sound hr).trans K.out_eq⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl
                  map_rel_iff' := Iff.rfl }
              exact vptSum_iso φ
        change vptSum K₀.toSimpleGraph + _ ≤ _
        omega
      have hTP_del : IsTriviallyPerfect (C'.toSimpleGraph.induce ({r}ᶜ : Set C')) := by
        rw [isTriviallyPerfect_iff]
        intro D
        refine ⟨children D, ?_⟩
        ext a b
        have h1 : D.toSimpleGraph.Adj a b ↔ C'.toSimpleGraph.Adj a.1.1 b.1.1 := Iff.rfl
        have h2 : C'.toSimpleGraph.Adj a.1.1 b.1.1 ↔
            (VertexPartitionTree.node r hconn' children).closureGraph.Adj a.1.1 b.1.1 :=
          iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hT') a.1.1) b.1.1)
        rw [h1, h2, VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
        have hne : a.1.1 ≠ b.1.1 ↔ a ≠ b :=
          ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
           fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
        have hanc_iff : ∀ x y : D,
            (VertexPartitionTree.node r hconn' children).IsAncestor x.1.1 y.1.1 ↔
              (children D).IsAncestor x y := by
          intro x y
          simp only [VertexPartitionTree.isAncestor_node]
          constructor
          · rintro (hx | ⟨D₁, _, _, hxD, hyD, h⟩)
            · exact absurd hx x.1.2
            · have hD : D₁ = D := hxD.symm.trans x.2
              subst hD
              exact h
          · intro h
            exact Or.inr ⟨D, x.1.2, y.1.2, x.2, y.2, h⟩
        rw [hne, hanc_iff a b, hanc_iff b a]
      have hcard_del : Fintype.card {w : C' // w ∈ ({r}ᶜ : Set C')} ≤ n := by
        have hlt : Fintype.card {w : C' // w ∈ ({r}ᶜ : Set C')} < Fintype.card C' := by
          have h1 : Fintype.card {w : C' // w ∈ ({r}ᶜ : Set C')} = Fintype.card C' - 1 := by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_subtype_compl,
              Fintype.card_unique]
          have hpos : 0 < Fintype.card C' := Fintype.card_pos_iff.mpr ⟨r⟩
          omega
        have hleC : Fintype.card C' ≤ Fintype.card W := Fintype.card_subtype_le _
        omega
      have hih_del := ih (HC.induce ({r}ᶜ : Set C')) (C'.toSimpleGraph.induce ({r}ᶜ : Set C'))
        hcard_del (fun a b hab => hHC_le hab) hTP_del
      have hvpt_C' : Fintype.card C' + vptSumForest (C'.toSimpleGraph.induce ({r}ᶜ : Set C')) =
          vptSum C'.toSimpleGraph := by
        have hedgeC : C'.toSimpleGraph.edgeFinset =
            (VertexPartitionTree.node r hconn' children).closureGraph.edgeFinset := by
          ext e; simp [SimpleGraph.mem_edgeFinset, hT']
        rw [vptSum_of_eq_closureGraph (.node r hconn' children) hT', hedgeC,
          edgeFinset_card_closureGraph_add_card (.node r hconn' children),
          VertexPartitionTree.vptSum_node, vptSumForest_eq_sum]
        congr 1
        refine Finset.sum_congr rfl fun D _ => ?_
        let _ : Fintype D := Fintype.ofFinite _
        have hD_eq : D.toSimpleGraph = (children D).closureGraph := by
          ext a b
          have h1 : D.toSimpleGraph.Adj a b ↔ C'.toSimpleGraph.Adj a.1.1 b.1.1 := Iff.rfl
          have h2 : C'.toSimpleGraph.Adj a.1.1 b.1.1 ↔
              (VertexPartitionTree.node r hconn' children).closureGraph.Adj a.1.1 b.1.1 :=
            iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hT') a.1.1) b.1.1)
          rw [h1, h2, VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
          have hne : a.1.1 ≠ b.1.1 ↔ a ≠ b :=
            ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
             fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
          have hanc_iff : ∀ x y : D,
              (VertexPartitionTree.node r hconn' children).IsAncestor x.1.1 y.1.1 ↔
                (children D).IsAncestor x y := by
            intro x y
            simp only [VertexPartitionTree.isAncestor_node]
            constructor
            · rintro (hx | ⟨D₁, _, _, hxD, hyD, h⟩)
              · exact absurd hx x.1.2
              · have hD : D₁ = D := hxD.symm.trans x.2
                subst hD
                exact h
            · intro h
              exact Or.inr ⟨D, x.1.2, y.1.2, x.2, y.2, h⟩
          rw [hne, hanc_iff a b, hanc_iff b a]
        have hedgeD : D.toSimpleGraph.edgeFinset = (children D).closureGraph.edgeFinset := by
          ext e; simp [SimpleGraph.mem_edgeFinset, hD_eq]
        change vptSum D.toSimpleGraph = (children D).vptSum
        rw [vptSum_of_eq_closureGraph (children D) hD_eq, hedgeD,
          edgeFinset_card_closureGraph_add_card (children D)]
      change vptSumForest HC ≤ vptSum C'.toSimpleGraph
      omega

/-- **Theorem** (`thm:VPTeqTPC`, `main.tex:491-493`):
for any finite graph `G` (connected or disconnected) and `k : ℕ`, there exists a trivially perfect
completion of `G` with at most `k` added edges if and only if
`VPT-sum(G) ≤ k + n(G) + m(G)`. -/
theorem exists_triviallyPerfectCompletion_iff_vptSumForest_le {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ G' : SimpleGraph V, IsTriviallyPerfectCompletion G G' k) ↔
      vptSumForest G ≤ k + Fintype.card V + G.edgeFinset.card := by
  classical
  constructor
  · rintro ⟨G', hcomp⟩
    obtain ⟨hle, hTP, hcard⟩ := isTriviallyPerfectCompletion_iff.mp hcomp
    have h1 := vptSumForest_le_of_le_of_isTriviallyPerfect hle hTP
    have h2 := vptSumForest_of_isTriviallyPerfect hTP
    omega
  · intro hle
    let _ : Fintype G.ConnectedComponent := fintypeConnectedComponent G
    have hopt : ∀ C : G.ConnectedComponent,
        ∃ T : VertexPartitionTree C.toSimpleGraph,
          (have : Fintype C := Fintype.ofFinite _; T.vptSum = vptSum C.toSimpleGraph) :=
      fun C => by
        let _ : Fintype C := Fintype.ofFinite _
        exact exists_vptSum_eq C.connected_toSimpleGraph
    let G' : SimpleGraph V :=
      { Adj := fun u v =>
          ∃ (C : G.ConnectedComponent) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
            ((hopt C).choose).closureGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨C, hu, hv, hadj⟩ => ⟨C, hv, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨_, _, _, hadj⟩ => hadj.ne rfl⟩ }
    have hG_le : G ≤ G' := by
      intro u v hadj
      set C := G.connectedComponentMk u
      have hv : v ∈ C.supp := ConnectedComponent.sound hadj.symm.reachable
      exact ⟨C, rfl, hv, ((hopt C).choose).le_closureGraph hadj⟩
    have hsame_comp : ∀ u v : V, G'.Reachable u v ↔ G.Reachable u v := by
      intro u v
      constructor
      · intro hr
        obtain ⟨p⟩ := hr
        induction p with
        | nil => exact Reachable.refl _
        | @cons x y z hxy q ihq =>
          rcases hxy with ⟨C, hx, hy, _⟩
          exact (ConnectedComponent.exact (hx.trans hy.symm)).trans ihq
      · exact fun hr => hr.map (homOfLE hG_le)
    have hTP : IsTriviallyPerfect G' := by
      rw [isTriviallyPerfect_iff]
      intro C'
      set C := G.connectedComponentMk C'.out
      have hsupp : ∀ w : V, w ∈ C'.supp ↔ w ∈ C.supp := fun w => by
        simp only [ConnectedComponent.mem_supp_iff, C]
        constructor
        · intro hw
          exact ConnectedComponent.sound ((hsame_comp w C'.out).mp
            (ConnectedComponent.exact (hw.trans C'.out_eq.symm)))
        · intro hw
          exact (ConnectedComponent.sound ((hsame_comp w C'.out).mpr
            (ConnectedComponent.exact hw))).trans C'.out_eq
      have hG'_C : ∀ x y : C, ((hopt C).choose).closureGraph.Adj x y ↔
          C'.toSimpleGraph.Adj ⟨x.1, (hsupp x.1).mpr x.2⟩ ⟨y.1, (hsupp y.1).mpr y.2⟩ := by
        intro x y
        constructor
        · intro h
          exact ⟨C, x.2, y.2, h⟩
        · rintro ⟨C₁, hx₁, hy₁, hadj⟩
          have hC₁ : C₁ = C := hx₁.symm.trans x.2
          subst hC₁
          exact hadj
      let ψ : ((hopt C).choose).closureGraph ≃g C'.toSimpleGraph :=
        { toFun := fun x => ⟨x.1, (hsupp x.1).mpr x.2⟩
          invFun := fun y => ⟨y.1, (hsupp y.1).mp y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => (hG'_C a b).symm }
      have hVPT_cl : ∀ {W : Type u} {H : SimpleGraph W} (T : VertexPartitionTree H),
          ∃ T' : VertexPartitionTree T.closureGraph, T.closureGraph = T'.closureGraph := by
        intro W H T
        induction T with
        | @node W H r hconn children ih =>
          have hconn_cl : (VertexPartitionTree.node r hconn children).closureGraph.Connected :=
            { preconnected := fun a b =>
                (hconn.preconnected a b).map
                  (homOfLE (VertexPartitionTree.le_closureGraph _))
              nonempty := hconn.nonempty }
          have hdel_eq : ∀ D : ((VertexPartitionTree.node r hconn children).closureGraph.induce
              ({r}ᶜ : Set W)).ConnectedComponent,
              ∃ C₀ : (H.induce ({r}ᶜ : Set W)).ConnectedComponent, D.supp = C₀.supp := by
            intro D
            set C₀ := (H.induce ({r}ᶜ : Set W)).connectedComponentMk D.out
            refine ⟨C₀, ?_⟩
            ext x
            simp only [ConnectedComponent.mem_supp_iff, C₀]
            constructor
            · intro hx
              obtain ⟨p⟩ := ConnectedComponent.exact (hx.trans D.out_eq.symm)
              suffices ∀ {a b : {w : W // w ∈ ({r}ᶜ : Set W)}}
                  (q : ((VertexPartitionTree.node r hconn children).closureGraph.induce
                    ({r}ᶜ : Set W)).Walk a b),
                  (H.induce ({r}ᶜ : Set W)).connectedComponentMk a =
                  (H.induce ({r}ᶜ : Set W)).connectedComponentMk b from this p
              intro a b q
              induction q with
              | nil => rfl
              | @cons a c b hac q ihq =>
                rcases (VertexPartitionTree.closureGraph_adj _).mp hac with ⟨_, hanc | hanc⟩
                · rcases hanc with ha | ⟨C₁, _, _, haC, hcC, _⟩
                  · exact absurd ha a.2
                  · exact (haC.trans hcC.symm).trans ihq
                · rcases hanc with hc | ⟨C₁, _, _, hcC, haC, _⟩
                  · exact absurd hc c.2
                  · exact (haC.trans hcC.symm).trans ihq
            · intro hx
              obtain ⟨p⟩ := ConnectedComponent.exact hx
              let liftC : H.induce ({r}ᶜ : Set W) →g
                  (VertexPartitionTree.node r hconn children).closureGraph.induce
                    ({r}ᶜ : Set W) :=
                { toFun := id
                  map_rel' := fun hab => (VertexPartitionTree.le_closureGraph _) hab }
              exact (ConnectedComponent.sound ⟨p.map liftC⟩).trans D.out_eq
          have hch : ∀ D : ((VertexPartitionTree.node r hconn children).closureGraph.induce
              ({r}ᶜ : Set W)).ConnectedComponent,
              ∃ TD : VertexPartitionTree D.toSimpleGraph, D.toSimpleGraph = TD.closureGraph := by
            intro D
            let C₀ := (hdel_eq D).choose
            have hsuppD : D.supp = C₀.supp := (hdel_eq D).choose_spec
            obtain ⟨TC₀, hTC₀⟩ := ih C₀
            let φD : (children C₀).closureGraph ≃g D.toSimpleGraph :=
              { toFun := fun x => ⟨x.1, (Set.ext_iff.mp hsuppD x.1).mpr x.2⟩
                invFun := fun y => ⟨y.1, (Set.ext_iff.mp hsuppD y.1).mp y.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := fun {a b} => by
                  change (VertexPartitionTree.node r hconn children).closureGraph.Adj
                      a.1.1 b.1.1 ↔ (children C₀).closureGraph.Adj a b
                  rw [VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
                  have hne : a.1.1 ≠ b.1.1 ↔ a ≠ b :=
                    ⟨fun h heq => h (congrArg (fun z => z.1.1) heq),
                     fun h heq => h (Subtype.ext (Subtype.ext heq))⟩
                  have hanc_iff : ∀ x y : C₀,
                      (VertexPartitionTree.node r hconn children).IsAncestor x.1.1 y.1.1 ↔
                        (children C₀).IsAncestor x y := by
                    intro x y
                    simp only [VertexPartitionTree.isAncestor_node]
                    constructor
                    · rintro (hx | ⟨C₁, _, _, hxC, hyC, h⟩)
                      · exact absurd hx x.1.2
                      · have hC : C₁ = C₀ := hxC.symm.trans x.2
                        subst hC
                        exact h
                    · intro h
                      exact Or.inr ⟨C₀, x.1.2, y.1.2, x.2, y.2, h⟩
                  rw [hne, hanc_iff a b, hanc_iff b a] }
            refine ⟨TC₀.mapIso φD, ?_⟩
            ext a b
            have h1 : D.toSimpleGraph.Adj a b ↔
                (children C₀).closureGraph.Adj (φD.symm a) (φD.symm b) :=
              φD.symm.map_rel_iff.symm
            have h2 : (children C₀).closureGraph.Adj (φD.symm a) (φD.symm b) ↔
                TC₀.closureGraph.Adj (φD.symm a) (φD.symm b) :=
              iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hTC₀) _) _)
            rw [h1, h2, VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
            have hne : φD.symm a ≠ φD.symm b ↔ a ≠ b := not_congr φD.symm.injective.eq_iff
            have ha1 := VertexPartitionTree.isAncestor_mapIso φD TC₀ (φD.symm a) (φD.symm b)
            have ha2 := VertexPartitionTree.isAncestor_mapIso φD TC₀ (φD.symm b) (φD.symm a)
            simp only [RelIso.apply_symm_apply] at ha1 ha2
            rw [hne, ha1, ha2]
          refine ⟨.node r hconn_cl (fun D => (hch D).choose), ?_⟩
          ext a b
          rw [VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
          by_cases har : a = r
          · subst har
            simp [VertexPartitionTree.isAncestor_node]
          · by_cases hbr : b = r
            · subst hbr
              simp [VertexPartitionTree.isAncestor_node]
            · constructor
              · rintro ⟨hne, h | h⟩
                · refine ⟨hne, ?_⟩
                  rcases h with rfl | ⟨C₀, _, _, haC, hbC, hanc⟩
                  · exact absurd rfl har
                  · set D := ((VertexPartitionTree.node r hconn children).closureGraph.induce
                      ({r}ᶜ : Set W)).connectedComponentMk ⟨a, har⟩
                    have hbD : (⟨b, hbr⟩ : {w : W // w ∈ ({r}ᶜ : Set W)}) ∈ D.supp := by
                      have hstep := (hdel_eq D).choose_spec
                      have haD : (⟨a, har⟩ : {w : W // w ∈ ({r}ᶜ : Set W)}) ∈ D.supp := rfl
                      rw [hstep] at haD
                      have hCeq : (hdel_eq D).choose = C₀ := haD.symm.trans haC
                      rw [hstep, hCeq]
                      exact hbC
                    have hadjD : D.toSimpleGraph.Adj ⟨⟨a, har⟩, rfl⟩ ⟨⟨b, hbr⟩, hbD⟩ :=
                      (VertexPartitionTree.closureGraph_adj _).mpr
                        ⟨hne, Or.inl (Or.inr ⟨C₀, har, hbr, haC, hbC, hanc⟩)⟩
                    have hadjT := (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj
                      (hch D).choose_spec) _) _)).mp hadjD
                    rcases (VertexPartitionTree.closureGraph_adj _).mp hadjT with ⟨_, h1 | h2⟩
                    · exact Or.inl (Or.inr ⟨D, har, hbr, rfl, hbD, h1⟩)
                    · exact Or.inr (Or.inr ⟨D, hbr, har, hbD, rfl, h2⟩)
                · refine ⟨hne, ?_⟩
                  rcases h with rfl | ⟨C₀, _, _, hbC, haC, hanc⟩
                  · exact absurd rfl hbr
                  · set D := ((VertexPartitionTree.node r hconn children).closureGraph.induce
                      ({r}ᶜ : Set W)).connectedComponentMk ⟨a, har⟩
                    have hbD : (⟨b, hbr⟩ : {w : W // w ∈ ({r}ᶜ : Set W)}) ∈ D.supp := by
                      have hstep := (hdel_eq D).choose_spec
                      have haD : (⟨a, har⟩ : {w : W // w ∈ ({r}ᶜ : Set W)}) ∈ D.supp := rfl
                      rw [hstep] at haD
                      have hCeq : (hdel_eq D).choose = C₀ := haD.symm.trans haC
                      rw [hstep, hCeq]
                      exact hbC
                    have hadjD : D.toSimpleGraph.Adj ⟨⟨a, har⟩, rfl⟩ ⟨⟨b, hbr⟩, hbD⟩ :=
                      (VertexPartitionTree.closureGraph_adj _).mpr
                        ⟨hne, Or.inr (Or.inr ⟨C₀, hbr, har, hbC, haC, hanc⟩)⟩
                    have hadjT := (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj
                      (hch D).choose_spec) _) _)).mp hadjD
                    rcases (VertexPartitionTree.closureGraph_adj _).mp hadjT with ⟨_, h1 | h2⟩
                    · exact Or.inl (Or.inr ⟨D, har, hbr, rfl, hbD, h1⟩)
                    · exact Or.inr (Or.inr ⟨D, hbr, har, hbD, rfl, h2⟩)
              · rintro ⟨hne, h | h⟩
                · rcases h with rfl | ⟨D, _, _, haD, hbD, hanc⟩
                  · exact absurd rfl har
                  · have hadjT : ((hch D).choose).closureGraph.Adj
                        ⟨⟨a, har⟩, haD⟩ ⟨⟨b, hbr⟩, hbD⟩ :=
                      (VertexPartitionTree.closureGraph_adj _).mpr
                        ⟨fun heq => hne (congrArg (fun z => z.1.1) heq), Or.inl hanc⟩
                    exact (VertexPartitionTree.closureGraph_adj _).mp
                      ((iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj
                        (hch D).choose_spec) _) _)).mpr hadjT)
                · rcases h with rfl | ⟨D, _, _, hbD, haD, hanc⟩
                  · exact absurd rfl hbr
                  · have hadjT : ((hch D).choose).closureGraph.Adj
                        ⟨⟨a, har⟩, haD⟩ ⟨⟨b, hbr⟩, hbD⟩ :=
                      (VertexPartitionTree.closureGraph_adj _).mpr
                        ⟨fun heq => hne (congrArg (fun z => z.1.1) heq), Or.inr hanc⟩
                    exact (VertexPartitionTree.closureGraph_adj _).mp
                      ((iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj
                        (hch D).choose_spec) _) _)).mpr hadjT)
      obtain ⟨Tcl, hTcl⟩ := hVPT_cl (hopt C).choose
      refine ⟨Tcl.mapIso ψ, ?_⟩
      ext a b
      have h1 : C'.toSimpleGraph.Adj a b ↔
          ((hopt C).choose).closureGraph.Adj (ψ.symm a) (ψ.symm b) := ψ.symm.map_rel_iff.symm
      have h2 : ((hopt C).choose).closureGraph.Adj (ψ.symm a) (ψ.symm b) ↔
          Tcl.closureGraph.Adj (ψ.symm a) (ψ.symm b) :=
        iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj hTcl) _) _)
      rw [h1, h2, VertexPartitionTree.closureGraph_adj, VertexPartitionTree.closureGraph_adj]
      have hne : ψ.symm a ≠ ψ.symm b ↔ a ≠ b := not_congr ψ.symm.injective.eq_iff
      have ha1 := VertexPartitionTree.isAncestor_mapIso ψ Tcl (ψ.symm a) (ψ.symm b)
      have ha2 := VertexPartitionTree.isAncestor_mapIso ψ Tcl (ψ.symm b) (ψ.symm a)
      simp only [RelIso.apply_symm_apply] at ha1 ha2
      rw [hne, ha1, ha2]
    have hmG' : G'.edgeFinset.card + Fintype.card V = vptSumForest G := by
      have h1 := vptSumForest_of_isTriviallyPerfect hTP
      let _ : Fintype G'.ConnectedComponent := fintypeConnectedComponent G'
      rw [← h1, vptSumForest_eq_sum, vptSumForest_eq_sum]
      refine Finset.sum_bij (fun C' _ => G.connectedComponentMk C'.out)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro C₁ _ C₂ _ heq
        exact C₁.out_eq.symm.trans ((ConnectedComponent.sound
          ((hsame_comp C₁.out C₂.out).mpr (ConnectedComponent.exact heq))).trans C₂.out_eq)
      · intro C _
        refine ⟨G'.connectedComponentMk C.out, Finset.mem_univ _, ?_⟩
        exact (ConnectedComponent.sound ((hsame_comp _ C.out).mp
          (ConnectedComponent.exact (G'.connectedComponentMk C.out).out_eq))).trans C.out_eq
      · intro C' _
        let _ : Fintype C' := Fintype.ofFinite _
        set C := G.connectedComponentMk C'.out
        let _ : Fintype C := Fintype.ofFinite _
        have hsupp : ∀ w : V, w ∈ C'.supp ↔ w ∈ C.supp := fun w => by
          simp only [ConnectedComponent.mem_supp_iff, C]
          constructor
          · intro hw
            exact ConnectedComponent.sound ((hsame_comp w C'.out).mp
              (ConnectedComponent.exact (hw.trans C'.out_eq.symm)))
          · intro hw
            exact (ConnectedComponent.sound ((hsame_comp w C'.out).mpr
              (ConnectedComponent.exact hw))).trans C'.out_eq
        let ψ : ((hopt C).choose).closureGraph ≃g C'.toSimpleGraph :=
          { toFun := fun x => ⟨x.1, (hsupp x.1).mpr x.2⟩
            invFun := fun y => ⟨y.1, (hsupp y.1).mp y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := fun {a b} => by
              constructor
              · rintro ⟨C₁, ha₁, hb₁, hadj⟩
                have hC₁ : C₁ = C := ha₁.symm.trans a.2
                subst hC₁
                exact hadj
              · intro hadj
                exact ⟨C, a.2, b.2, hadj⟩ }
        have hcardC : C'.toSimpleGraph.edgeFinset.card =
            ((hopt C).choose).closureGraph.edgeFinset.card := by
          refine Finset.card_bij (fun e _ => Sym2.map ψ.symm e) ?_ ?_ ?_
          · intro e he
            rcases e with ⟨a, b⟩
            exact SimpleGraph.mem_edgeFinset.mpr
              (ψ.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he))
          · intro e₁ _ e₂ _ heq
            exact Sym2.map.injective ψ.symm.injective heq
          · intro e he
            induction e using Sym2.ind with
            | _ a b =>
              exact ⟨s(ψ a, ψ b), SimpleGraph.mem_edgeFinset.mpr
                (ψ.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)),
                by simp [Sym2.map_mk]⟩
        obtain ⟨T', hT'⟩ := (isTriviallyPerfect_iff.mp hTP) C'
        rw [vptSum_of_eq_closureGraph T' hT', hcardC, ← Fintype.card_congr ψ.toEquiv,
          edgeFinset_card_closureGraph_add_card (hopt C).choose, (hopt C).choose_spec]
    refine ⟨G', ?_⟩
    rw [isTriviallyPerfectCompletion_iff]
    exact ⟨hG_le, hTP, by omega⟩

end Papers.arxiv_2105_12093
