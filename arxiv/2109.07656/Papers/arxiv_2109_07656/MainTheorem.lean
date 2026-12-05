module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.ConnectivityCut
public import Papers.arxiv_2109_07656.SpectralUpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sufficient $Q$-Index Condition for $k$-Vertex-Connectedness

This module proves the main signless Laplacian spectral radius sufficient condition for
$k$-vertex-connectedness of graphs with given minimum degree from Zhang, Feng, Liu, and Zhang
("The $Q$-index and connectivity of graphs", `arXiv:2109.07656v1`), together with the classical
minimum-degree connectivity condition cited in the introduction, intended-domain witnesses at
$(n, k, \delta) = (103, 3, 3)$, and a genuine spanning-subgraph counterexample illustrating why
$\mathcal{A}_1(n, k, \delta)$ must denote exact edge deletions $A(n, k, \delta) - E'$ rather than
arbitrary subgraphs $G \subseteq A(n, k, \delta) - E'$. All results hold under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph

/-! ### Classical minimum-degree sufficient condition for $k$-vertex-connectedness -/

section DiracConnectivity

/-- Classical minimum-degree sufficient condition for $k$-vertex-connectedness: if a finite simple
graph `G` of order `n ≥ k + 1` satisfies `δ(G) ≥ (n + k - 2) / 2`, then `G` is
`k`-vertex-connected. -/
theorem dirac_isVertexConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k : ℕ} (hcard : Fintype.card V = n) (hn : k + 1 ≤ n)
    (hmin : ((n : ℝ) + (k : ℝ) - 2) / 2 ≤ (G.minDegree : ℝ)) :
    G.IsVertexConnected k := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, hcard]
    exact_mod_cast hn
  · let S : Finset V := Finset.univ.filter (· ∈ s)
    have hS_coe : (S : Set V) = s := by ext x; simp [S]
    have hS_lt : S.card < k := by
      rw [← hS_coe, Set.encard_coe_eq_coe_finsetCard] at hs
      exact_mod_cast hs
    have hk_pos : 1 ≤ k := by omega
    have hmin_nat : n + k - 2 ≤ 2 * G.minDegree := by
      have hminR : (n : ℝ) + (k : ℝ) - 2 ≤ 2 * (G.minDegree : ℝ) := by linarith
      have hcast : ((n + k - 2 : ℕ) : ℝ) ≤ ((2 * G.minDegree : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
        exact hminR
      exact_mod_cast hcast
    by_cases huv : u = v
    · subst huv; exact Reachable.rfl
    · have huv_ne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      by_cases hadj : G.Adj u.1 v.1
      · exact Adj.reachable hadj
      · let Nu : Finset V := G.neighborFinset u.1 \ S
        let Nv : Finset V := G.neighborFinset v.1 \ S
        have hNu_deg : G.minDegree ≤ Nu.card + S.card := by
          have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset u.1) S
          have hint : (G.neighborFinset u.1 ∩ S).card ≤ S.card :=
            Finset.card_le_card Finset.inter_subset_right
          have hd : G.minDegree ≤ (G.neighborFinset u.1).card := by
            rw [G.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree u.1
          dsimp [Nu]; omega
        have hNv_deg : G.minDegree ≤ Nv.card + S.card := by
          have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset v.1) S
          have hint : (G.neighborFinset v.1 ∩ S).card ≤ S.card :=
            Finset.card_le_card Finset.inter_subset_right
          have hd : G.minDegree ≤ (G.neighborFinset v.1).card := by
            rw [G.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v.1
          dsimp [Nv]; omega
        let U : Finset V := ((Finset.univ \ S).erase u.1).erase v.1
        have hNu_sub : Nu ⊆ U := by
          intro w hw
          obtain ⟨hw_nb, hw_notS⟩ := Finset.mem_sdiff.mp hw
          have hadj_uw : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp hw_nb
          have hwu : w ≠ u.1 := (G.ne_of_adj hadj_uw).symm
          have hwv : w ≠ v.1 := fun h ↦ hadj (h ▸ hadj_uw)
          exact Finset.mem_erase.mpr ⟨hwv,
            Finset.mem_erase.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS⟩⟩⟩
        have hNv_sub : Nv ⊆ U := by
          intro w hw
          obtain ⟨hw_nb, hw_notS⟩ := Finset.mem_sdiff.mp hw
          have hadj_vw : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw_nb
          have hwv : w ≠ v.1 := (G.ne_of_adj hadj_vw).symm
          have hwu : w ≠ u.1 := fun h ↦ hadj (h ▸ hadj_vw.symm)
          exact Finset.mem_erase.mpr ⟨hwv,
            Finset.mem_erase.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS⟩⟩⟩
        have hu_mem : u.1 ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ u.2 (Finset.mem_filter.mp hmem).2⟩
        have hv_mem : v.1 ∈ (Finset.univ \ S).erase u.1 :=
          Finset.mem_erase.mpr ⟨huv_ne.symm,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ v.2 (Finset.mem_filter.mp hmem).2⟩⟩
        have hU_card : U.card + S.card + 2 = n := by
          have hc1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          rw [Finset.card_univ, hcard] at hc1
          dsimp [U]
          rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem]
          omega
        have hunion_le : (Nu ∪ Nv).card ≤ U.card :=
          Finset.card_le_card (Finset.union_subset hNu_sub hNv_sub)
        have hinter_eq := Finset.card_union_add_card_inter Nu Nv
        have hinter_pos : 0 < (Nu ∩ Nv).card := by omega
        obtain ⟨w, hw_inter⟩ := Finset.card_pos.mp hinter_pos
        obtain ⟨hw_u, hw_v⟩ := Finset.mem_inter.mp hw_inter
        obtain ⟨hw_nb_u, hw_notS⟩ := Finset.mem_sdiff.mp hw_u
        have hw_sc : w ∈ sᶜ := by rw [← hS_coe]; exact hw_notS
        have hadj_uw : (G.induce sᶜ).Adj u ⟨w, hw_sc⟩ := (G.mem_neighborFinset u.1 w).mp hw_nb_u
        have hadj_wv : (G.induce sᶜ).Adj ⟨w, hw_sc⟩ v :=
          ((G.mem_neighborFinset v.1 w).mp (Finset.mem_sdiff.mp hw_v).1).symm
        exact hadj_uw.reachable.trans hadj_wv.reachable

end DiracConnectivity

/-! ### Main $Q$-index sufficient condition for $k$-vertex-connectedness -/

section MainResult

/-- Main sufficient condition for $k$-vertex-connectedness via the signless Laplacian spectral
radius: if `G` is a connected graph of order `n ≥ F(k, δ)` with minimum degree `δ(G) = δ ≥ k ≥ 3`
and `q(G) ≥ 2 * (n - δ + k - 3)`, then `G` is `k`-vertex-connected or belongs to
$\mathcal{A}_1(n, k, \delta)$. -/
theorem th15 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hG : G.Connected) (hcard : Fintype.card V = n)
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hmin : G.minDegree = δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ))
    (hq : 2 * ((n : ℝ) - δ + k - 3) ≤ G.signlessLapSpectralRadius) :
    G.IsVertexConnected k ∨ InFamilyA1 n k δ G := by
  classical
  have h25 : 2 * δ + 5 ≤ n + k := two_mul_add_five_le_add_of_thresholdOrder_le hk hkδ hn
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hn_ge2 : 2 ≤ Fintype.card V := by omega
  have hdas := lemma22 G hn_ge2
  rw [hcard] at hdas
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hm_ge : ((n : ℝ) - 2 * δ + 2 * k - 4) * ((n : ℝ) - 1) / 2 ≤ (G.edgeFinset.card : ℝ) := by
    have hle : 2 * ((n : ℝ) - δ + k - 3) ≤
        2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) + (n : ℝ) - 2 := hq.trans hdas
    have hsub : (n : ℝ) - 2 * δ + 2 * k - 4 ≤
        2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsub hn1_pos.le
    rw [div_mul_cancel₀ _ hn1_pos.ne'] at hmul
    linarith
  have hmul_lt_nat := add_two_add_mul_lt hk hkδ hn
  have hmul_lt_real : ((δ : ℝ) - k + 2) * ((δ : ℝ) + 1) < (n : ℝ) - δ - 2 := by
    have hcast : (((δ - k + 2) * (δ + 1) : ℕ) : ℝ) < ((n - δ - 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul_lt_nat
    have ha : ((δ - k + 2 : ℕ) : ℝ) = (δ : ℝ) - k + 2 := by
      have : δ - k + 2 = (δ - k) + 2 := rfl
      rw [this, Nat.cast_add, Nat.cast_sub hkδ]; ring
    have hb : ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) + 1 := by push_cast; ring
    have hc : ((n - δ - 2 : ℕ) : ℝ) = (n : ℝ) - δ - 2 := by
      have : n - δ - 2 = n - (δ + 2) := rfl
      rw [this, Nat.cast_sub hδn]; push_cast; ring
    rwa [Nat.cast_mul, ha, hb, hc] at hcast
  have hm_strict :
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) -
        ((δ : ℝ) - (k : ℝ) + 3) * ((n : ℝ) - (δ : ℝ) - 2) <
      (G.edgeFinset.card : ℝ) := by
    have hid : ((n : ℝ) - 2 * δ + 2 * k - 4) * ((n : ℝ) - 1) / 2 =
        (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) -
          ((δ : ℝ) - (k : ℝ) + 3) * ((n : ℝ) - (δ : ℝ) - 2) +
          (((n : ℝ) - δ - 2) - ((δ : ℝ) - k + 2) * ((δ : ℝ) + 1)) := by ring
    linarith
  rcases lemma23 hG hcard (by omega) hkδ (by omega) hmin hm_strict with hconn | hsub
  · exact Or.inl hconn
  · obtain ⟨E', hE'_sub, ⟨e⟩⟩ :=
      exists_subset_yzEdges_iso_deleteEdges_of_le_extGraphA (by omega) hkδ hmin.ge hsub
    by_cases hcard_le : E'.card ≤ delThreshold k δ
    · exact Or.inr ((inFamilyA1_def n k δ G).mpr
        ⟨E', mem_validEdgesA1_iff.mpr ⟨hE'_sub, hcard_le⟩, ⟨e⟩⟩)
    · exfalso
      obtain ⟨E'', hE''_sub_E', hE''_card⟩ :=
        Finset.exists_subset_card_eq (by omega : delThreshold k δ + 1 ≤ E'.card)
      have hE''_mem : E'' ∈ validEdgesA2 n k δ :=
        mem_validEdgesA2_iff.mpr ⟨hE''_sub_E'.trans hE'_sub, hE''_card⟩
      have hG_le :
          (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ))) ≤
            (extGraphA n k δ).deleteEdges (E'' : Set (Sym2 (ExtVert n k δ))) := by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        exact ⟨huv.1, fun hmem ↦ huv.2 (hE''_sub_E' hmem)⟩
      have hq_le : G.signlessLapSpectralRadius ≤
          ((extGraphA n k δ).deleteEdges
            (E'' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius := by
        rw [e.signlessLapSpectralRadius_eq]
        exact SimpleGraph.signlessLapSpectralRadius_mono hG_le
      have hA2 : InFamilyA2 n k δ
          ((extGraphA n k δ).deleteEdges (E'' : Set (Sym2 (ExtVert n k δ)))) :=
        (inFamilyA2_def n k δ _).mpr ⟨E'', hE''_mem, ⟨SimpleGraph.Iso.refl⟩⟩
      have hq_lt := lemma38 hk hkδ hn hA2
      linarith

/-- Biconditional form of the main theorem: under the hypotheses of `th15`, `G` is
`k`-vertex-connected if and only if `G` does not belong to $\mathcal{A}_1(n, k, \delta)$. -/
theorem th15_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hG : G.Connected) (hcard : Fintype.card V = n)
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hmin : G.minDegree = δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ))
    (hq : 2 * ((n : ℝ) - δ + k - 3) ≤ G.signlessLapSpectralRadius) :
    G.IsVertexConnected k ↔ ¬ InFamilyA1 n k δ G := by
  refine ⟨fun hconn hA1 ↦ ?_, fun hnot ↦ ?_⟩
  · exact hA1.not_isVertexConnected (by omega)
      (add_two_le_of_thresholdOrder_le hk hkδ hn) hconn
  · exact (th15 hG hcard hk hkδ hmin hn hq).resolve_right hnot

end MainResult

/-! ### Intended-domain witnesses and spanning-subgraph counterexample at $(103, 3, 3)$ -/

section Witnesses

/-- Extremal witness at `(n, k, δ) = (103, 3, 3)`: `extGraphA 103 3 3` satisfies all hypotheses of
`th15`, belongs to `InFamilyA1 103 3 3`, and is not `3`-vertex-connected. -/
theorem th15_extremal_witness_103 :
    (extGraphA 103 3 3).Connected ∧
      Fintype.card (ExtVert 103 3 3) = 103 ∧
      (extGraphA 103 3 3).minDegree = 3 ∧
      thresholdOrder 3 3 ≤ (103 : ℤ) ∧
      2 * ((103 : ℝ) - 3 + 3 - 3) ≤ (extGraphA 103 3 3).signlessLapSpectralRadius ∧
      InFamilyA1 103 3 3 (extGraphA 103 3 3) ∧
      ¬ (extGraphA 103 3 3).IsVertexConnected 3 := by
  have hthresh : thresholdOrder 3 3 ≤ (103 : ℤ) := by norm_num [thresholdOrder_def]
  have hA1 : InFamilyA1 103 3 3 (extGraphA 103 3 3) := by
    rw [inFamilyA1_def]
    refine ⟨∅, by simp, ⟨?_⟩⟩
    rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
  refine ⟨connected_extGraphA (by decide),
    card_extVert (by decide) (by decide) (by decide),
    minDegree_extGraphA (by decide) (by decide) (by decide),
    hthresh,
    lemma31 (by decide) (by decide) hthresh hA1,
    hA1,
    not_isVertexConnected_extGraphA (by decide) (by decide)⟩

/-- Non-extremal perturbation of `extGraphA 103 3 3` obtained by deleting the edge between
`Sum.inr (Sum.inl 1)` and `Sum.inl 0` and adding the edge between `Sum.inr (Sum.inl 1)` and
`Sum.inr (Sum.inr 0)`. -/
def perturbedGraphA103 : SimpleGraph (ExtVert 103 3 3) where
  Adj u v :=
    ((extGraphA 103 3 3).Adj u v ∧
        s(u, v) ≠ s((.inr (.inl 1) : ExtVert 103 3 3), .inl 0)) ∨
      s(u, v) = s((.inr (.inl 1) : ExtVert 103 3 3), .inr (.inr 0))
  symm.symm u v h := by
    rcases h with ⟨hA, hne⟩ | heq
    · exact Or.inl ⟨hA.symm, by rwa [Sym2.eq_swap]⟩
    · exact Or.inr (by rwa [Sym2.eq_swap])
  loopless.irrefl u h := by
    rcases h with ⟨hA, _⟩ | heq
    · exact (extGraphA 103 3 3).loopless.irrefl u hA
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> nomatch h'

/-- Definitional unfolding of adjacency in `perturbedGraphA103`. -/
theorem perturbedGraphA103_def :
    perturbedGraphA103.Adj = fun u v ↦
      ((extGraphA 103 3 3).Adj u v ∧
          s(u, v) ≠ s((.inr (.inl 1) : ExtVert 103 3 3), .inl 0)) ∨
        s(u, v) = s((.inr (.inl 1) : ExtVert 103 3 3), .inr (.inr 0)) := (rfl)

@[simp]
theorem perturbedGraphA103_adj {u v : ExtVert 103 3 3} :
    perturbedGraphA103.Adj u v ↔
      ((extGraphA 103 3 3).Adj u v ∧
          s(u, v) ≠ s((.inr (.inl 1) : ExtVert 103 3 3), .inl 0)) ∨
        s(u, v) = s((.inr (.inl 1) : ExtVert 103 3 3), .inr (.inr 0)) := by
  rw [perturbedGraphA103_def]

/-- Decidability of adjacency in `perturbedGraphA103`. -/
instance instDecidableRelPerturbedGraphA103Adj : DecidableRel perturbedGraphA103.Adj :=
  fun _ _ ↦ decidable_of_iff _ perturbedGraphA103_adj.symm

private lemma baseGraphYZ_le_perturbedGraphA103 : baseGraphYZ 103 3 3 ≤ perturbedGraphA103 := by
  intro u v huv
  rw [perturbedGraphA103_adj]
  left
  refine ⟨baseGraphYZ_le_extGraphA 103 3 3 huv, fun heq ↦ ?_⟩
  have hx1_X : (.inr (.inl 1) : ExtVert 103 3 3) ∈ vertX 103 3 3 := mem_vertX_iff.mpr ⟨1, rfl⟩
  rw [baseGraphYZ_adj] at huv
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact Finset.disjoint_left.mp (disjoint_vertX_vertYZ 103 3 3) hx1_X huv.2.1
  · exact Finset.disjoint_left.mp (disjoint_vertX_vertYZ 103 3 3) hx1_X huv.2.2

private lemma connected_perturbedGraphA103 : perturbedGraphA103.Connected := by
  have hy1_adj : ∀ v : ExtVert 103 3 3, v ≠ .inl 1 → perturbedGraphA103.Adj (.inl 1) v := by
    intro v hv
    rw [perturbedGraphA103_adj]
    left
    refine ⟨?_, ?_⟩
    · rcases v with u | u
      · exact extGraphA_adj_inl.mpr (fun h ↦ hv (congrArg Sum.inl h.symm))
      · exact extGraphA_adj_inl_inr 1 u
    · rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> revert h1 <;> decide
  have : Nonempty (ExtVert 103 3 3) := ⟨.inl 1⟩
  refine (connected_iff perturbedGraphA103).2 ⟨fun u v ↦ ?_, inferInstance⟩
  have hreach : ∀ w : ExtVert 103 3 3, perturbedGraphA103.Reachable (.inl 1) w := by
    intro w
    by_cases hw : w = .inl 1
    · rw [hw]
    · exact (hy1_adj w hw).reachable
  exact (hreach u).symm.trans (hreach v)

private lemma degree_perturbedGraphA103_x0 :
    perturbedGraphA103.degree (.inr (.inl 0)) = 3 := by
  have hnb : perturbedGraphA103.neighborFinset (.inr (.inl 0)) =
      {.inl 0, .inl 1, .inr (.inl 1)} := by
    ext v
    rw [mem_neighborFinset, perturbedGraphA103_adj, extGraphA_adj_iff]
    rcases v with u | u | u
    · fin_cases u <;> simp
    · fin_cases u <;> simp
    · simp
  rw [← card_neighborFinset_eq_degree, hnb]
  decide

private lemma degree_perturbedGraphA103_x1 :
    perturbedGraphA103.degree (.inr (.inl 1)) = 3 := by
  have hnb : perturbedGraphA103.neighborFinset (.inr (.inl 1)) =
      {.inl 1, .inr (.inl 0), .inr (.inr 0)} := by
    ext v
    rw [mem_neighborFinset, perturbedGraphA103_adj, extGraphA_adj_iff]
    rcases v with u | u | u
    · fin_cases u <;> simp
    · fin_cases u <;> simp
    · simp
  rw [← card_neighborFinset_eq_degree, hnb]
  decide

private lemma minDegree_perturbedGraphA103 : perturbedGraphA103.minDegree = 3 := by
  have hle : perturbedGraphA103.minDegree ≤ 3 :=
    (perturbedGraphA103.minDegree_le_degree (.inr (.inl 0))).trans_eq degree_perturbedGraphA103_x0
  have : Nonempty (ExtVert 103 3 3) := ⟨.inl 0⟩
  obtain ⟨v, hv⟩ := perturbedGraphA103.exists_minimal_degree_vertex
  have hge : 3 ≤ perturbedGraphA103.degree v := by
    rcases v with u | u | u
    · have hsub : ({.inr (.inr 0), .inr (.inr 1), .inr (.inr 2)} : Finset (ExtVert 103 3 3)) ⊆
          perturbedGraphA103.neighborFinset (.inl u) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset, perturbedGraphA103_adj]
        rcases hw with rfl | rfl | rfl <;>
          exact Or.inl ⟨extGraphA_adj_inl_inr u _, by simp⟩
      have hc : 3 ≤ ({.inr (.inr 0), .inr (.inr 1), .inr (.inr 2)} :
          Finset (ExtVert 103 3 3)).card := by decide
      rw [← card_neighborFinset_eq_degree]
      exact hc.trans (Finset.card_le_card hsub)
    · fin_cases u
      · exact degree_perturbedGraphA103_x0.symm.le
      · exact degree_perturbedGraphA103_x1.symm.le
    · let w : Fin 99 := if u = 0 then 1 else 0
      have hwu : u ≠ w := by dsimp [w]; split_ifs with h <;> omega
      have hsub : ({.inl 0, .inl 1, .inr (.inr w)} : Finset (ExtVert 103 3 3)) ⊆
          perturbedGraphA103.neighborFinset (.inr (.inr u)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset, perturbedGraphA103_adj]
        rcases hz with rfl | rfl | rfl
        · exact Or.inl ⟨extGraphA_adj_inr_inl _ 0, by simp⟩
        · exact Or.inl ⟨extGraphA_adj_inr_inl _ 1, by simp⟩
        · exact Or.inl ⟨extGraphA_adj_inr_inr_inr_inr.mpr hwu, by simp⟩
      have hc : ({.inl 0, .inl 1, .inr (.inr w)} : Finset (ExtVert 103 3 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          Finset.card_singleton]
      rw [← card_neighborFinset_eq_degree]
      exact hc.symm.le.trans (Finset.card_le_card hsub)
  omega

private lemma not_inFamilyA1_perturbedGraphA103 : ¬ InFamilyA1 103 3 3 perturbedGraphA103 := by
  intro hA1
  obtain ⟨E', hE'_mem, ⟨e⟩⟩ := (inFamilyA1_def 103 3 3 perturbedGraphA103).mp hA1
  obtain ⟨hsub, hcard⟩ := mem_validEdgesA1_iff.mp hE'_mem
  have hcard1 : E'.card ≤ 1 := by simpa [delThreshold_def] using hcard
  let G' := (extGraphA 103 3 3).deleteEdges (E' : Set (Sym2 (ExtVert 103 3 3)))
  have hdeg_three_mem_X : ∀ v : ExtVert 103 3 3, G'.degree v = 3 → v ∈ vertX 103 3 3 := by
    intro v hv
    rcases v with u | u | u
    · have hA := degree_le_degree_deleteEdges_add_card (extGraphA 103 3 3) E' (.inl u)
      rw [degree_extGraphA_vertY (by decide) (by decide) (mem_vertY_iff.mpr ⟨u, rfl⟩)] at hA
      change 103 - 1 ≤ G'.degree (.inl u) + E'.card at hA
      omega
    · simp
    · have hA := degree_le_degree_deleteEdges_add_card (extGraphA 103 3 3) E' (.inr (.inr u))
      rw [degree_extGraphA_vertZ (by decide) (mem_vertZ_iff.mpr ⟨u, rfl⟩)] at hA
      change 103 - 3 + 3 - 3 ≤ G'.degree (.inr (.inr u)) + E'.card at hA
      omega
  let x₀ : ExtVert 103 3 3 := .inr (.inl 0)
  let x₁ : ExtVert 103 3 3 := .inr (.inl 1)
  let z₀ : ExtVert 103 3 3 := .inr (.inr 0)
  have hx₀_X : e x₀ ∈ vertX 103 3 3 := by
    apply hdeg_three_mem_X
    rw [e.degree_eq, degree_perturbedGraphA103_x0]
  have hx₁_X : e x₁ ∈ vertX 103 3 3 := by
    apply hdeg_three_mem_X
    rw [e.degree_eq, degree_perturbedGraphA103_x1]
  have hz₀_notX : e z₀ ∉ vertX 103 3 3 := by
    intro hz₀_X
    have hsub3 : ({e x₀, e x₁, e z₀} : Finset (ExtVert 103 3 3)) ⊆ vertX 103 3 3 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hne01 : e x₀ ≠ e x₁ := fun h ↦ (by decide : x₀ ≠ x₁) (e.injective h)
    have hne0z : e x₀ ≠ e z₀ := fun h ↦ (by decide : x₀ ≠ z₀) (e.injective h)
    have hne1z : e x₁ ≠ e z₀ := fun h ↦ (by decide : x₁ ≠ z₀) (e.injective h)
    have hc3 : ({e x₀, e x₁, e z₀} : Finset (ExtVert 103 3 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne0z]),
        Finset.card_insert_of_notMem (by simp [hne1z]), Finset.card_singleton]
    have hle2 := Finset.card_le_card hsub3
    rw [hc3, card_vertX] at hle2
    omega
  have hadj_x1_z0 : perturbedGraphA103.Adj x₁ z₀ := by
    rw [perturbedGraphA103_adj]; exact Or.inr rfl
  have hadj_G'_x1_z0 : G'.Adj (e x₁) (e z₀) := e.map_rel_iff.mpr hadj_x1_z0
  have hz₀_nb : e z₀ ∈ G'.neighborFinset (e x₁) :=
    (G'.mem_neighborFinset _ _).mpr hadj_G'_x1_z0
  rw [neighborFinset_deleteEdges_vertX hsub hx₁_X, Finset.mem_union] at hz₀_nb
  have hz₀_Y : e z₀ ∈ vertY 103 3 3 :=
    hz₀_nb.resolve_left fun h ↦ hz₀_notX (Finset.mem_of_mem_erase h)
  have hz₀_nb_x0 : e z₀ ∈ G'.neighborFinset (e x₀) := by
    rw [neighborFinset_deleteEdges_vertX hsub hx₀_X]
    exact Finset.mem_union_right _ hz₀_Y
  have hadj_x0_z0 : perturbedGraphA103.Adj x₀ z₀ :=
    e.map_rel_iff.mp ((G'.mem_neighborFinset _ _).mp hz₀_nb_x0)
  rw [perturbedGraphA103_adj] at hadj_x0_z0
  rcases hadj_x0_z0 with ⟨hA, _⟩ | heq
  · exact not_extGraphA_adj_inr_inl_inr_inr 0 0 hA
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> revert h1 <;> decide

/-- Connected non-extremal witness at `(n, k, δ) = (103, 3, 3)`: `perturbedGraphA103` satisfies
all hypotheses of `th15`, lies outside `InFamilyA1 103 3 3`, and is therefore
`3`-vertex-connected. -/
theorem th15_connected_witness_103 :
    perturbedGraphA103.Connected ∧
      Fintype.card (ExtVert 103 3 3) = 103 ∧
      perturbedGraphA103.minDegree = 3 ∧
      thresholdOrder 3 3 ≤ (103 : ℤ) ∧
      2 * ((103 : ℝ) - 3 + 3 - 3) ≤ perturbedGraphA103.signlessLapSpectralRadius ∧
      ¬ InFamilyA1 103 3 3 perturbedGraphA103 ∧
      perturbedGraphA103.IsVertexConnected 3 := by
  have hthresh : thresholdOrder 3 3 ≤ (103 : ℤ) := by norm_num [thresholdOrder_def]
  have hcard : Fintype.card (ExtVert 103 3 3) = 103 :=
    card_extVert (by decide) (by decide) (by decide)
  have hq : 2 * ((103 : ℝ) - 3 + 3 - 3) ≤ perturbedGraphA103.signlessLapSpectralRadius := by
    have hbase := signlessLapSpectralRadius_baseGraphYZ (n := 103) (k := 3) (δ := 3)
      (by decide) (by decide)
    have hmono := SimpleGraph.signlessLapSpectralRadius_mono baseGraphYZ_le_perturbedGraphA103
    norm_num at hbase
    linarith
  have hconn3 : perturbedGraphA103.IsVertexConnected 3 :=
    (th15 connected_perturbedGraphA103 hcard (by decide) (by decide)
      minDegree_perturbedGraphA103 hthresh hq).resolve_right not_inFamilyA1_perturbedGraphA103
  exact ⟨connected_perturbedGraphA103, hcard, minDegree_perturbedGraphA103, hthresh, hq,
    not_inFamilyA1_perturbedGraphA103, hconn3⟩

/-- Counterexample showing that if `G ∈ A₁(n, k, δ)` were read literally as an arbitrary spanning
subgraph `G ≤ (extGraphA n k δ).deleteEdges E'` (`|E'| ≤ delThreshold k δ`) rather than an exact
edge-deleted graph `(extGraphA n k δ).deleteEdges E'`, then `lemma31` would fail even for
connected graphs of order `n ≥ F(k, δ)` and minimum degree `δ`: any graph in
`InFamilyA2 103 3 3` is a connected minimum-degree-`3` spanning subgraph of
`(extGraphA 103 3 3).deleteEdges ∅` whose signless Laplacian spectral radius is strictly below
`2 * (103 - 3 + 3 - 3)`. -/
theorem lemma31_literal_subset_counterexample :
    ∃ (G : SimpleGraph (ExtVert 103 3 3)) (_ : DecidableRel G.Adj)
      (E' : Finset (Sym2 (ExtVert 103 3 3))),
      E' ∈ validEdgesA1 103 3 3 ∧
      G.Connected ∧
      Fintype.card (ExtVert 103 3 3) = 103 ∧
      thresholdOrder 3 3 ≤ (103 : ℤ) ∧
      G.minDegree = 3 ∧
      G ≤ (extGraphA 103 3 3).deleteEdges (E' : Set (Sym2 (ExtVert 103 3 3))) ∧
      ¬ (2 * ((103 : ℝ) - 3 + 3 - 3) ≤ G.signlessLapSpectralRadius) := by
  have hthresh : thresholdOrder 3 3 ≤ (103 : ℤ) := by norm_num [thresholdOrder_def]
  obtain ⟨E₂, hE₂⟩ := validEdgesA2_nonempty (n := 103) (k := 3) (δ := 3)
    (by decide) (by decide) hthresh
  let G := (extGraphA 103 3 3).deleteEdges (E₂ : Set (Sym2 (ExtVert 103 3 3)))
  have hA2 : InFamilyA2 103 3 3 G :=
    (inFamilyA2_def 103 3 3 G).mpr ⟨E₂, hE₂, ⟨SimpleGraph.Iso.refl⟩⟩
  refine ⟨G, inferInstance, ∅, by simp,
    hA2.connected (by decide) (by decide) hthresh,
    card_extVert (by decide) (by decide) (by decide),
    hthresh,
    hA2.minDegree_eq (by decide) (by decide) hthresh,
    ?_,
    not_le_of_gt (lemma38 (by decide) (by decide) hthresh hA2)⟩
  rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
  exact SimpleGraph.deleteEdges_le _

/-- Unconditional joint-hypothesis witness for `lemma32` and `lemma38` at `(n, k, δ) = (103, 3, 3)`:
there exists a connected minimum-degree-`3` graph `G` on `103` vertices belonging to
`InFamilyA2 103 3 3`, failing `3`-vertex-connectedness, and satisfying
`2 * (103 - 3 + 3 - 3) - 1 < q(G) < 2 * (103 - 3 + 3 - 3)`. -/
theorem inFamilyA2_witness_103 :
    ∃ (G : SimpleGraph (ExtVert 103 3 3)) (_ : DecidableRel G.Adj),
      G.Connected ∧
      Fintype.card (ExtVert 103 3 3) = 103 ∧
      thresholdOrder 3 3 ≤ (103 : ℤ) ∧
      G.minDegree = 3 ∧
      InFamilyA2 103 3 3 G ∧
      ¬ G.IsVertexConnected 3 ∧
      2 * ((103 : ℝ) - 3 + 3 - 3) - 1 < G.signlessLapSpectralRadius ∧
      G.signlessLapSpectralRadius < 2 * ((103 : ℝ) - 3 + 3 - 3) := by
  have hthresh : thresholdOrder 3 3 ≤ (103 : ℤ) := by norm_num [thresholdOrder_def]
  obtain ⟨E₂, hE₂⟩ := validEdgesA2_nonempty (n := 103) (k := 3) (δ := 3)
    (by decide) (by decide) hthresh
  let G := (extGraphA 103 3 3).deleteEdges (E₂ : Set (Sym2 (ExtVert 103 3 3)))
  have hA2 : InFamilyA2 103 3 3 G :=
    (inFamilyA2_def 103 3 3 G).mpr ⟨E₂, hE₂, ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨G, inferInstance,
    hA2.connected (by decide) (by decide) hthresh,
    card_extVert (by decide) (by decide) (by decide),
    hthresh,
    hA2.minDegree_eq (by decide) (by decide) hthresh,
    hA2,
    hA2.not_isVertexConnected (by decide) (by decide),
    lemma32 (by decide) (by decide) hthresh hA2,
    lemma38 (by decide) (by decide) hthresh hA2⟩

/-- Unconditional joint-hypothesis witness for `lemma33`, `lemma36`, and `lemma37` at
`(n, k, δ) = (103, 3, 3)`: there exist an extremal deletion set `E'` satisfying
`IsMaximalInA2 103 3 3 E'` and a max-one Perron vector `x` satisfying `IsMaxOnePerronVec` on
`extGraphA 103 3 3 - E'`, together with the resulting variation bound of `lemma37`. -/
theorem lemma37_witness_103 :
    ∃ (E' : Finset (Sym2 (ExtVert 103 3 3))) (x : ExtVert 103 3 3 → ℝ),
      thresholdOrder 3 3 ≤ (103 : ℤ) ∧
      IsMaximalInA2 103 3 3 E' ∧
      IsMaxOnePerronVec
        ((extGraphA 103 3 3).deleteEdges (E' : Set (Sym2 (ExtVert 103 3 3)))) x ∧
      (⨆ i : ExtVert 103 3 3, x i) - (⨅ j : ↥(vertYZ 103 3 3), x j) ≤
        (((3 : ℝ) - 3 + 2) * (3 + 3) + 4) /
          (2 * (((extGraphA 103 3 3).deleteEdges
            (E' : Set (Sym2 (ExtVert 103 3 3)))).signlessLapSpectralRadius - 103 + 1)) := by
  have hthresh : thresholdOrder 3 3 ≤ (103 : ℤ) := by norm_num [thresholdOrder_def]
  obtain ⟨E', hMax⟩ := exists_isMaximalInA2 (n := 103) (k := 3) (δ := 3)
    (by decide) (by decide) hthresh
  have hsub : E' ⊆ yzEdges 103 3 3 := (mem_validEdgesA2_iff.mp hMax.mem_validEdgesA2).1
  have hcard : E'.card = delThreshold 3 3 + 1 := (mem_validEdgesA2_iff.mp hMax.mem_validEdgesA2).2
  have hconn := connected_deleteEdges_extGraphA (n := 103) (k := 3) (δ := 3)
    (by decide) (by decide) hthresh hsub hcard.le
  obtain ⟨x, hx⟩ := exists_isMaxOnePerronVec hconn
  exact ⟨E', x, hthresh, hMax, hx, lemma37 (by decide) (by decide) hthresh hMax hx⟩

end Witnesses

end Papers.arxiv_2109_07656
