module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2112_09028.CoveringEdgePulling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# The All-Loop Causal Representation

This module proves the all-loop causal representation (`eq:SgCR`) of Section 4 of Benincasa and
Torres Bobadilla (`arXiv:2112.09028v2`, `CP_CR.tex`) for the
scattering canonical function `scatteringCanonicalFunction` of any finite connected loopless
multigraph `G : Graph V E`, together with physical-cut properties, linear independence of every
chain in `causalChains G`, and parallel-edge topology invariance.

## Main declarations

- `mem_causalChains_physical`: every chain in `causalChains G` consists of `|V| - 1` distinct,
  nonempty, proper, connected/co-connected cuts.
- `causalChains_linearIndependent`: linear independence of the `|V| - 1` cut indicator vectors of
  each causal chain.
- `allLoop_causal_representation`: the all-loop causal representation (`eq:SgCR`) equating
  `scatteringCanonicalFunction G s₀ x y` with `(∏ e, (2 * y e)⁻¹)` times the sum over
  `causalChains G` of products of physical cut propagators.
- `causalChains_eq_of_siteSimpleGraph_eq`, `causalChains_bananaGraph_eq_lineGraph2`: parallel-edge
  topology invariance of `causalChains`.

## Source correspondence

- `CP_CR.tex:2857-2864`, `eq:SgCR` (all-loop causal representation and parallel-edge invariance)
- `CP_CR.tex:3780-3782` (causal-chain invariance for the $L$-loop 2-site banana graph)
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory

section AllLoopCausalRepresentation

variable {V E : Type*}

/-- Every chain `C ∈ causalChains G` of a connected graph `G` consists of `|V| - 1` distinct
physical cuts: each `C k` is nonempty, proper, connected in `G`, and co-connected in `G`. -/
theorem mem_causalChains_physical [Fintype V] {G : Graph V E}
    (hV : V(G) = Set.univ) (hconn : G.Connected)
    {C : Fin (Fintype.card V - 1) → Set V} (hC : C ∈ causalChains G) :
    (∀ k : Fin (Fintype.card V - 1),
      (C k).Nonempty ∧ C k ≠ Set.univ ∧
      (G.induce (C k)).Connected ∧ (G.induce (Set.univ \ C k)).Connected) ∧
    Function.Injective C := by
  have hconnS : (siteSimpleGraph G).Connected := (connected_iff_siteSimpleGraph hV).mp hconn
  rw [causalChains_def, simpleGraphCausalChains_def, Multiset.mem_bind] at hC
  obtain ⟨ρ, _, hCρ⟩ := hC
  obtain ⟨hcuts, hlin⟩ := coneCausalChains_properties hconnS ρ hCρ
  refine ⟨fun k ↦ ?_, ?_⟩
  · obtain ⟨hne, hprop, _, hc1, hc2⟩ := hcuts k
    exact ⟨hne, hprop, (induce_connected_iff_siteSimpleGraph G (C k)).mpr hc1,
      (induce_connected_iff_siteSimpleGraph G (Set.univ \ C k)).mpr hc2⟩
  · obtain ⟨s₀, _⟩ := hconn.nonempty
    intro i j hij
    have hli := (hlin s₀).injective
    apply hli
    ext s
    simp [hij]

/-- For every chain `C ∈ causalChains G` of a connected graph `G`, the `|V| - 1` cut indicator
vectors form a linearly independent family in `{s : V // s ≠ s₀} → ℝ`. -/
theorem causalChains_linearIndependent [Fintype V] {G : Graph V E}
    (hV : V(G) = Set.univ) (hconn : G.Connected) (s₀ : V)
    {C : Fin (Fintype.card V - 1) → Set V} (hC : C ∈ causalChains G) :
    LinearIndependent ℝ
      (fun k : Fin (Fintype.card V - 1) ↦ fun s : {v : V // v ≠ s₀} ↦
        ((C k).indicator (fun _ ↦ (1 : ℝ)) s.1) -
          ((C k).indicator (fun _ ↦ (1 : ℝ)) s₀)) := by
  have hconnS : (siteSimpleGraph G).Connected := (connected_iff_siteSimpleGraph hV).mp hconn
  rw [causalChains_def, simpleGraphCausalChains_def, Multiset.mem_bind] at hC
  obtain ⟨ρ, _, hCρ⟩ := hC
  exact (coneCausalChains_properties hconnS ρ hCρ).2 s₀

private theorem induce_connected_of_connectedComponent {V E : Type*} {G H : Graph V E}
    (hHG : H ≤ G) (C : H.ConnectedComponent) :
    (G.induce V(C.1)).Connected := by
  rw [induce_connected_iff_siteSimpleGraph, SimpleGraph.connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ?_⟩
  · refine (C.property.connected.reachable ha hb).elim fun w ↦ ?_
    induction w with
    | nil => exact .rfl
    | @cons x y _ e hxy q ih =>
      have hGxy : G.IsLink e x y := hxy.mono (C.property.le.trans hHG)
      by_cases hne : x = y
      · subst hne; exact ih hxy.right_mem hb
      · have hadj : ((siteSimpleGraph G).induce V(C.1)).Adj ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩ :=
          siteSimpleGraph_adj.2 ⟨hne, ⟨e, hGxy⟩⟩
        exact hadj.reachable.trans (ih hxy.right_mem hb)
  · obtain ⟨v, hv⟩ := C.property.connected.nonempty
    exact ⟨⟨v, hv⟩⟩

private theorem cutEnergy_pos_of_connected {V E : Type*} [Fintype V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0) (y : E → ℝ)
    (hcut_pos : ∀ W : Set V, W.Nonempty → W ≠ Set.univ →
      (G.induce W).Connected → (G.induce (Set.univ \ W)).Connected → 0 < cutEnergy G x y W)
    {C : Set V} (hC_ne : C.Nonempty) (hC_prop : C ≠ Set.univ) (hC_conn : (G.induce C).Connected) :
    0 < cutEnergy G x y C := by
  classical
  let K := G.induce (Set.univ \ C)
  have hKG : K ≤ G := Graph.induce_le (by rw [hV]; exact Set.subset_univ _)
  have hVK : V(K) = Set.univ \ C := Graph.vertexSet_induce G (Set.univ \ C)
  have hK_ne : V(K).Nonempty := by
    rw [hVK]
    exact Set.nonempty_iff_ne_empty.2 fun h ↦
      hC_prop (Set.eq_univ_iff_forall.2 fun s ↦ by
        by_contra hs
        exact Set.eq_empty_iff_forall_notMem.1 h s ⟨Set.mem_univ s, hs⟩)
  have : Fintype K.ConnectedComponent := Fintype.ofFinite _
  have hcomp_ne : Nonempty K.ConnectedComponent := by
    obtain ⟨v, hv⟩ := hK_ne
    exact ⟨K.connectedComponentOf v hv⟩
  let W : K.ConnectedComponent → Set V := fun D ↦ Set.univ \ V(D.1)
  have hWD_props : ∀ D : K.ConnectedComponent,
      (W D).Nonempty ∧ W D ≠ Set.univ ∧
      (G.induce (W D)).Connected ∧ (G.induce (Set.univ \ W D)).Connected := by
    intro D
    have hDV_sub : V(D.1) ⊆ Set.univ \ C := hVK ▸ D.property.le.vertexSet_mono
    obtain ⟨c₀, hc₀⟩ := hC_ne
    have hc₀W : c₀ ∈ W D := ⟨Set.mem_univ c₀, fun h ↦ (hDV_sub h).2 hc₀⟩
    obtain ⟨d₀, hd₀⟩ := D.property.connected.nonempty
    have hW_prop : W D ≠ Set.univ := fun htop ↦
      (htop ▸ Set.mem_univ d₀ : d₀ ∈ W D).2 hd₀
    have hcoconn : (G.induce (Set.univ \ W D)).Connected := by
      have hset : Set.univ \ W D = V(D.1) := by ext v; simp [W]
      rw [hset]
      exact induce_connected_of_connectedComponent hKG D
    have hconnW : (G.induce (W D)).Connected := by
      rw [induce_connected_iff_siteSimpleGraph, SimpleGraph.connected_iff]
      have hC_sub : C ⊆ W D := fun c hc ↦ ⟨Set.mem_univ c, fun h ↦ (hDV_sub h).2 hc⟩
      have hconnS := (connected_iff_siteSimpleGraph hV).mp hconn
      have hconnC := (induce_connected_iff_siteSimpleGraph G C).mp hC_conn
      have hreach : ∀ a : W D, ((siteSimpleGraph G).induce (W D)).Reachable a ⟨c₀, hc₀W⟩ := by
        have hwalkC : ∀ {a b : C} (qc : ((siteSimpleGraph G).induce C).Walk a b),
            ((siteSimpleGraph G).induce (W D)).Reachable
              ⟨a.1, hC_sub a.2⟩ ⟨b.1, hC_sub b.2⟩ := by
          intro a b qc
          induction qc with
          | nil => exact .rfl
          | @cons x y _ hxy _ ihc =>
            have hadjW : ((siteSimpleGraph G).induce (W D)).Adj
                ⟨x.1, hC_sub x.2⟩ ⟨y.1, hC_sub y.2⟩ := hxy
            exact hadjW.reachable.trans ihc
        rintro ⟨a, haW⟩
        refine (hconnS a c₀).elim fun p ↦ ?_
        have hwalk : ∀ {u b : V} (q : (siteSimpleGraph G).Walk u b),
            ∀ (hu : u ∈ W D) (hb : b ∈ C),
              ((siteSimpleGraph G).induce (W D)).Reachable ⟨u, hu⟩ ⟨b, hC_sub hb⟩ := by
          intro u b q
          induction q with
          | nil => intro hu _; exact .rfl
          | @cons u v _ huv _ ih =>
            intro huW hbC
            by_cases huC : u ∈ C
            · exact (hconnC ⟨u, huC⟩ ⟨_, hbC⟩).elim fun qc ↦ hwalkC qc
            · have hvW : v ∈ W D := by
                refine ⟨Set.mem_univ v, fun hvD ↦ huW.2 ?_⟩
                have hvC : v ∉ C := (hDV_sub hvD).2
                obtain ⟨e, hGl⟩ := (siteSimpleGraph_adj.1 huv).2
                have hKl : K.IsLink e u v := ⟨hGl, ⟨Set.mem_univ u, huC⟩, ⟨Set.mem_univ v, hvC⟩⟩
                exact (D.property.isClosedSubgraph.mem_iff_of_isLink hKl).2 hvD
              have hadjW : ((siteSimpleGraph G).induce (W D)).Adj ⟨u, huW⟩ ⟨v, hvW⟩ := huv
              exact hadjW.reachable.trans (ih hvW hbC)
        exact hwalk p haW hc₀
      exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm, ⟨⟨c₀, hc₀W⟩⟩⟩
    exact ⟨⟨c₀, hc₀W⟩, hW_prop, hconnW, hcoconn⟩
  have hsum_eq : cutEnergy G x y C = ∑ D : K.ConnectedComponent, cutEnergy G x y (W D) := by
    simp_rw [cutEnergy_eq hE]
    have hV_sum : (∑ s : V, C.indicator x s) =
        ∑ D : K.ConnectedComponent, ∑ s : V, (W D).indicator x s := by
      simp_rw [Set.indicator_apply]
      rw [Finset.sum_comm]
      have hterm : ∀ s : V, (∑ D : K.ConnectedComponent, if s ∈ W D then x s else 0) =
          (∑ _ : K.ConnectedComponent, x s) -
            (∑ D : K.ConnectedComponent, if s ∈ V(D.1) then x s else 0) := by
        intro s
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        by_cases hsD : s ∈ V(D.1) <;> simp [W, hsD]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum, hx0, mul_zero, zero_sub]
      have hcomp_sum : ∀ s : V,
          (∑ D : K.ConnectedComponent, if s ∈ V(D.1) then x s else 0) =
            if s ∈ C then 0 else x s := by
        intro s
        by_cases hsC : s ∈ C
        · rw [ite_eq_left hsC]
          refine Finset.sum_eq_zero fun D _ ↦ ?_
          have hnot : s ∉ V(D.1) := fun h ↦ ((hVK ▸ D.property.le.vertexSet_mono) h).2 hsC
          simp [hnot]
        · have hsK : s ∈ V(K) := by rw [hVK]; exact ⟨Set.mem_univ s, hsC⟩
          rw [ite_eq_right hsC, Finset.sum_eq_single (K.connectedComponentOf s hsK)]
          · simp [K.mem_vertexSet_connectedComponentOf_self hsK]
          · intro D _ hne
            have hnot : s ∉ V(D.1) := fun h ↦ hne (D.eq_connectedComponentOf h)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcomp_sum]
      have hpart : (∑ s : V, if s ∈ C then x s else 0) + (∑ s : V, if s ∈ C then 0 else x s) =
          ∑ s : V, x s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      linarith
    have hE_sum :
        (∑ e : E, {e : E | ∃ u v, G.IsLink e u v ∧ u ∈ C ∧ v ∉ C}.indicator y e) =
        ∑ D : K.ConnectedComponent,
          ∑ e : E, {e : E | ∃ u v, G.IsLink e u v ∧ u ∈ W D ∧ v ∉ W D}.indicator y e := by
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
      have hcross : ∀ S : Set V,
          (∃ u' v', G.IsLink e u' v' ∧ u' ∈ S ∧ v' ∉ S) ↔
            (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := fun S ↦ by
        refine ⟨fun ⟨u', v', hl', hu', hv'⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hlink.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hu', hv'⟩
          · exact Or.inr ⟨hu', hv'⟩
        · rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact ⟨u, v, hlink, hu, hv⟩
          · exact ⟨v, u, hlink.symm, hv, hu⟩
      simp_rw [hcross]
      by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · have hzero : ∀ D : K.ConnectedComponent,
            ¬((u ∈ W D ∧ v ∉ W D) ∨ (v ∈ W D ∧ u ∉ W D)) := by
          intro D
          have huW : u ∈ W D :=
            ⟨Set.mem_univ u, fun h ↦ ((hVK ▸ D.property.le.vertexSet_mono) h).2 huC⟩
          have hvW : v ∈ W D :=
            ⟨Set.mem_univ v, fun h ↦ ((hVK ▸ D.property.le.vertexSet_mono) h).2 hvC⟩
          simp [huW, hvW]
        simp [huC, hvC, hzero]
      · have hvK : v ∈ V(K) := by rw [hVK]; exact ⟨Set.mem_univ v, hvC⟩
        let D₀ := K.connectedComponentOf v hvK
        have hLHS : (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C) := Or.inl ⟨huC, hvC⟩
        rw [ite_eq_left hLHS, Finset.sum_eq_single D₀]
        · have huW : u ∈ W D₀ :=
            ⟨Set.mem_univ u, fun h ↦ ((hVK ▸ D₀.property.le.vertexSet_mono) h).2 huC⟩
          have hvW : v ∉ W D₀ := fun h ↦ h.2 (K.mem_vertexSet_connectedComponentOf_self hvK)
          simp [huW, hvW]
        · intro D _ hne
          have huW : u ∈ W D :=
            ⟨Set.mem_univ u, fun h ↦ ((hVK ▸ D.property.le.vertexSet_mono) h).2 huC⟩
          have hvW : v ∈ W D := ⟨Set.mem_univ v, fun h ↦ hne (D.eq_connectedComponentOf h)⟩
          simp [huW, hvW]
        · intro h; exact absurd (Finset.mem_univ D₀) h
      · have huK : u ∈ V(K) := by rw [hVK]; exact ⟨Set.mem_univ u, huC⟩
        let D₀ := K.connectedComponentOf u huK
        have hLHS : (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C) := Or.inr ⟨hvC, huC⟩
        rw [ite_eq_left hLHS, Finset.sum_eq_single D₀]
        · have hvW : v ∈ W D₀ :=
            ⟨Set.mem_univ v, fun h ↦ ((hVK ▸ D₀.property.le.vertexSet_mono) h).2 hvC⟩
          have huW : u ∉ W D₀ := fun h ↦ h.2 (K.mem_vertexSet_connectedComponentOf_self huK)
          simp [huW, hvW]
        · intro D _ hne
          have hvW : v ∈ W D :=
            ⟨Set.mem_univ v, fun h ↦ ((hVK ▸ D.property.le.vertexSet_mono) h).2 hvC⟩
          have huW : u ∈ W D := ⟨Set.mem_univ u, fun h ↦ hne (D.eq_connectedComponentOf h)⟩
          simp [huW, hvW]
        · intro h; exact absurd (Finset.mem_univ D₀) h
      · have hKl : K.IsLink e u v := ⟨hlink, ⟨Set.mem_univ u, huC⟩, ⟨Set.mem_univ v, hvC⟩⟩
        have hLHS : ¬((u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)) := by simp [huC, hvC]
        rw [ite_eq_right hLHS]
        symm
        refine Finset.sum_eq_zero fun D _ ↦ ?_
        have heq : u ∈ V(D.1) ↔ v ∈ V(D.1) := D.property.isClosedSubgraph.mem_iff_of_isLink hKl
        have heqW : u ∈ W D ↔ v ∈ W D := by simp [W, heq]
        simp [heqW]
    rw [hV_sum, hE_sum, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  refine Finset.sum_pos (fun D _ ↦ ?_) Finset.univ_nonempty
  obtain ⟨h1, h2, h3, h4⟩ := hWD_props D
  exact hcut_pos (W D) h1 h2 h3 h4

private theorem cutEnergy_pos_of_nonempty_ne_univ {V E : Type*} [Fintype V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0) (y : E → ℝ)
    (hcut_pos : ∀ W : Set V, W.Nonempty → W ≠ Set.univ →
      (G.induce W).Connected → (G.induce (Set.univ \ W)).Connected → 0 < cutEnergy G x y W)
    {U : Set V} (hUne : U.Nonempty) (hUprop : U ≠ Set.univ) :
    0 < cutEnergy G x y U := by
  classical
  let H := G.induce U
  have hHG : H ≤ G := Graph.induce_le (by rw [hV]; exact Set.subset_univ _)
  have hVH : V(H) = U := Graph.vertexSet_induce G U
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcomp_ne : Nonempty H.ConnectedComponent := by
    obtain ⟨u, hu⟩ := hUne
    exact ⟨H.connectedComponentOf u (hVH.symm ▸ hu)⟩
  have hsum_eq : cutEnergy G x y U = ∑ C : H.ConnectedComponent, cutEnergy G x y V(C.1) := by
    simp_rw [cutEnergy_eq hE]
    have hV_sum : (∑ s : V, U.indicator x s) =
        ∑ C : H.ConnectedComponent, ∑ s : V, V(C.1).indicator x s := by
      simp_rw [Set.indicator_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsU : s ∈ U
      · have hsH : s ∈ V(H) := hVH.symm ▸ hsU
        rw [ite_eq_left hsU, Finset.sum_eq_single (H.connectedComponentOf s hsH)]
        · simp [H.mem_vertexSet_connectedComponentOf_self hsH]
        · intro C _ hne
          have hnot : s ∉ V(C.1) := fun h ↦ hne (C.eq_connectedComponentOf h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hsU]
        symm
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        have hnot : s ∉ V(C.1) := fun h ↦ hsU (hVH ▸ C.property.le.vertexSet_mono h)
        simp [hnot]
    have hE_sum :
        (∑ e : E, {e : E | ∃ u v, G.IsLink e u v ∧ u ∈ U ∧ v ∉ U}.indicator y e) =
        ∑ C : H.ConnectedComponent,
          ∑ e : E, {e : E | ∃ u v, G.IsLink e u v ∧ u ∈ V(C.1) ∧ v ∉ V(C.1)}.indicator y e := by
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
      have hcross : ∀ S : Set V,
          (∃ u' v', G.IsLink e u' v' ∧ u' ∈ S ∧ v' ∉ S) ↔
            (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := fun S ↦ by
        refine ⟨fun ⟨u', v', hl', hu', hv'⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hlink.eq_and_eq_or_eq_and_eq hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hu', hv'⟩
          · exact Or.inr ⟨hu', hv'⟩
        · rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact ⟨u, v, hlink, hu, hv⟩
          · exact ⟨v, u, hlink.symm, hv, hu⟩
      simp_rw [hcross]
      by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
      · have hHl : H.IsLink e u v := ⟨hlink, huU, hvU⟩
        have hLHS : ¬((u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U)) := by simp [huU, hvU]
        rw [ite_eq_right hLHS]
        symm
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        have heq : u ∈ V(C.1) ↔ v ∈ V(C.1) := C.property.isClosedSubgraph.mem_iff_of_isLink hHl
        simp [heq]
      · have huH : u ∈ V(H) := hVH.symm ▸ huU
        let C₀ := H.connectedComponentOf u huH
        have hLHS : (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := Or.inl ⟨huU, hvU⟩
        rw [ite_eq_left hLHS, Finset.sum_eq_single C₀]
        · have huC : u ∈ V(C₀.1) := H.mem_vertexSet_connectedComponentOf_self huH
          have hvC : v ∉ V(C₀.1) := fun h ↦ hvU (hVH ▸ C₀.property.le.vertexSet_mono h)
          simp [huC, hvC]
        · intro C _ hne
          have huC : u ∉ V(C.1) := fun h ↦ hne (C.eq_connectedComponentOf h)
          have hvC : v ∉ V(C.1) := fun h ↦ hvU (hVH ▸ C.property.le.vertexSet_mono h)
          simp [huC, hvC]
        · intro h; exact absurd (Finset.mem_univ C₀) h
      · have hvH : v ∈ V(H) := hVH.symm ▸ hvU
        let C₀ := H.connectedComponentOf v hvH
        have hLHS : (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := Or.inr ⟨hvU, huU⟩
        rw [ite_eq_left hLHS, Finset.sum_eq_single C₀]
        · have hvC : v ∈ V(C₀.1) := H.mem_vertexSet_connectedComponentOf_self hvH
          have huC : u ∉ V(C₀.1) := fun h ↦ huU (hVH ▸ C₀.property.le.vertexSet_mono h)
          simp [huC, hvC]
        · intro C _ hne
          have hvC : v ∉ V(C.1) := fun h ↦ hne (C.eq_connectedComponentOf h)
          have huC : u ∉ V(C.1) := fun h ↦ huU (hVH ▸ C.property.le.vertexSet_mono h)
          simp [huC, hvC]
        · intro h; exact absurd (Finset.mem_univ C₀) h
      · have hzero : ∀ C : H.ConnectedComponent, ¬((u ∈ V(C.1) ∧ v ∉ V(C.1)) ∨
            (v ∈ V(C.1) ∧ u ∉ V(C.1))) := by
          intro C
          have huC : u ∉ V(C.1) := fun h ↦ huU (hVH ▸ C.property.le.vertexSet_mono h)
          have hvC : v ∉ V(C.1) := fun h ↦ hvU (hVH ▸ C.property.le.vertexSet_mono h)
          simp [huC, hvC]
        simp [huU, hvU, hzero]
    rw [hV_sum, hE_sum, ← Finset.sum_add_distrib]
  rw [hsum_eq]
  refine Finset.sum_pos (fun C _ ↦ ?_) Finset.univ_nonempty
  have hC_sub : V(C.1) ⊆ U := hVH ▸ C.property.le.vertexSet_mono
  have hC_ne : V(C.1).Nonempty := C.property.connected.nonempty
  have hC_prop : V(C.1) ≠ Set.univ := fun htop ↦ hUprop (Set.eq_univ_iff_forall.2 fun s ↦
    hC_sub (htop ▸ Set.mem_univ s))
  exact cutEnergy_pos_of_connected hV hE hconn hx0 y hcut_pos hC_ne hC_prop
    (induce_connected_of_connectedComponent hHG C)

/-- **All-Loop Causal Representation (`eq:SgCR`, `CP_CR.tex:2859-2864`)**: for any finite connected
loopless multigraph `G` on `V` and `E`, on the total-energy conservation locus `∑ s, x s = 0` in the
region where all physical two-channel cut energies are strictly positive, the scattering canonical
function equals the Lorentz-invariant phase-space prefactor `∏ e, (2 * y e)⁻¹` times the sum over
`causalChains G` of products of `(|V| - 1)` physical cut propagators. -/
theorem allLoop_causal_representation [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} {y : E → ℝ}
    (hx0 : ∑ s : V, x s = 0)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    scatteringCanonicalFunction G s₀ x y =
      (∏ e : E, (2 * y e)⁻¹) *
        ((causalChains G).map fun C ↦
          ∏ k : Fin (Fintype.card V - 1), (cutEnergy G x y (C k))⁻¹).sum := by
  rw [scatteringCanonicalFunction_def]
  congr 1
  have hconnS : (siteSimpleGraph G).Connected := (connected_iff_siteSimpleGraph hV).mp hconn
  let F (α : {s : V // s ≠ s₀} → ℝ) : ℝ :=
    Real.exp (-((∑ s : V, x s * extendZero s₀ α s) +
      ∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e))
  have hcone : ∀ ρ : (siteSimpleGraph G).AcyclicOrientation,
      IntegrableOn F (orderCone s₀ ρ) volume ∧
      (∫ α in orderCone s₀ ρ, F α) =
        ((coneCausalChains (siteSimpleGraph G) ρ).map fun C ↦
          ∏ k : Fin (Fintype.card V - 1), (cutEnergy G x y (C k))⁻¹).sum := by
    intro ρ
    have hb0 : ∑ s : V, effectiveSiteWeight G ρ x y s = 0 := by
      rw [sum_effectiveSiteWeight hE ρ x y, hx0]
    have hbpos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U →
        0 < ∑ s : V, U.indicator (effectiveSiteWeight G ρ x y) s := by
      intro U hUne hUprop hUsc
      rw [sum_effectiveSiteWeight_eq_cutEnergy hE ρ x y hUsc]
      exact cutEnergy_pos_of_nonempty_ne_univ hV hE hconn hx0 y hcut_pos hUne hUprop
    obtain ⟨hint_lin, hint_eq⟩ := integrableOn_and_integral_orderCone
      (siteSimpleGraph G) hconnS ρ s₀ (effectiveSiteWeight G ρ x y) hb0 hbpos
    have heq_on : Set.EqOn
        (fun α ↦ Real.exp (-(∑ s : V, effectiveSiteWeight G ρ x y s * extendZero s₀ α s))) F
        (orderCone s₀ ρ) := by
      intro α hα
      simp only [F, linearize_on_orderCone hE x y hα]
    have hint_F : IntegrableOn F (orderCone s₀ ρ) volume :=
      hint_lin.congr_fun heq_on (measurableSet_orderCone s₀ ρ)
    have hval_F : (∫ α in orderCone s₀ ρ, F α) =
        ∫ α in orderCone s₀ ρ,
          Real.exp (-(∑ s : V, effectiveSiteWeight G ρ x y s * extendZero s₀ α s)) :=
      setIntegral_congr_fun (measurableSet_orderCone s₀ ρ) fun α hα ↦ (heq_on hα).symm
    refine ⟨hint_F, ?_⟩
    rw [hval_F, hint_eq]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun C hC ↦ ?_)
    have hprops := coneCausalChains_properties hconnS ρ hC
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [sum_effectiveSiteWeight_eq_cutEnergy hE ρ x y (hprops.1 k).2.2.1]
  have hae : (⋃ ρ ∈ (Finset.univ : Finset (siteSimpleGraph G).AcyclicOrientation),
      orderCone s₀ ρ) =ᵐ[volume] Set.univ := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    exact ae_eq_univ.mpr (ae_mem_iUnion_orderCone (siteSimpleGraph G) s₀)
  change ∫ α : {s : V // s ≠ s₀} → ℝ, F α = _
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    integral_biUnion_finset Finset.univ
      (fun ρ _ ↦ measurableSet_orderCone s₀ ρ)
      (fun ρ₁ _ ρ₂ _ hne ↦ pairwise_disjoint_orderCone s₀ hne)
      (fun ρ _ ↦ (hcone ρ).1)]
  simp_rw [fun ρ ↦ (hcone ρ).2]
  rw [causalChains_def, simpleGraphCausalChains_def, Multiset.map_bind, Multiset.sum_bind,
    Finset.sum_map_val]

/-- **Parallel-edge topology invariance (`CP_CR.tex:2863`)**: two multigraphs on `V` with the same
underlying simple graph have identical causal compatible-channel chains. -/
theorem causalChains_eq_of_siteSimpleGraph_eq {E₁ E₂ : Type*} [Fintype V]
    {G₁ : Graph V E₁} {G₂ : Graph V E₂} (h : siteSimpleGraph G₁ = siteSimpleGraph G₂) :
    causalChains G₁ = causalChains G₂ := by
  rw [causalChains_def, causalChains_def, h]

/-- Adding `L` loop edges between the two sites of `lineGraph2` to form the $L$-loop `bananaGraph L`
leaves `causalChains` completely invariant (`CP_CR.tex:3780-3782`). -/
theorem causalChains_bananaGraph_eq_lineGraph2 (L : ℕ) :
    causalChains (bananaGraph L) = causalChains lineGraph2 := by
  apply causalChains_eq_of_siteSimpleGraph_eq
  ext u v
  simp [siteSimpleGraph_adj, bananaGraph_def, lineGraph2_def, Graph.Adj]

end AllLoopCausalRepresentation

end Papers.arxiv_2112_09028
