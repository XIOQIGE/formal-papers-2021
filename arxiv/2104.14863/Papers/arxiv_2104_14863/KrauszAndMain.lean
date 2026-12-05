module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amitava Bhattacharya, Aloysius Godinho,
   Pritam Majumder, Navin Singhi, "Reconstruction of hypergraphs from line graphs and degree
   sequences", arXiv:2104.14863, https://arxiv.org/abs/2104.14863. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14863.ClawsAndCliques

/-!
# Krausz Clique Characterization and Main Line Graph Reconstruction Theorem

This module formalizes the Krausz-type clique-cover characterization of the line graph class
$L_k^{(p)}$, the sufficiency lemmas under the minimum edge-degree threshold $f(k, p) =
p k^3 + (p - 3)k + 1$ and freeness from the finite forbidden family $\mathcal{F}(p, k)$, the
main characterization theorem, and intended-domain positive and negative witnesses.

## Main declarations

- `Papers.arxiv_2104_14863.inLineGraphClass_iff_exists_cliqueCollection`: Krausz-type clique
  collection characterization of $G \in L_k^{(p)}$.
- `Papers.arxiv_2104_14863.exists_clique_ge_of_edge`: every edge in a graph avoiding
  $\mathcal{F}(p, k)$ with minimum edge degree at least $f(k, p)$ lies in a clique of size at
  least `cliqueThreshold k p`.
- `Papers.arxiv_2104_14863.card_adj_maximalClique_le_of_notMem`: any external vertex has at
  most $p k$ neighbors in a maximal clique of size at least `cliqueThreshold k p` when $G$ avoids
  $\mathcal{F}(p, k)$.
- `Papers.arxiv_2104_14863.card_inter_maximalCliques_le`: two distinct maximal cliques of size
  at least `cliqueThreshold k p` intersect in at most $p$ vertices when $G$ avoids
  $\mathcal{F}(p, k)$.
- `Papers.arxiv_2104_14863.card_maximalCliques_containing_le`: every vertex belongs to at most
  $k$ maximal cliques of size at least `cliqueThreshold k p` when $G$ avoids $\mathcal{F}(p, k)$.
- `Papers.arxiv_2104_14863.inLineGraphClass_iff_hasNoForbiddenInduced_of_hasMinEdgeDegree`:
  main equivalence `InLineGraphClass G k p ↔ HasNoForbiddenInduced p k G` under
  `HasMinEdgeDegree G (thresholdPoly k p)`.
- `Papers.arxiv_2104_14863.exists_thresholdPoly_deg_le_four_char`: existential polynomial and
  finite forbidden-family formulation of the main theorem.
- `Papers.arxiv_2104_14863.witness_top_fin_seven_inLineGraphClass` and
  `Papers.arxiv_2104_14863.witness_top_fin_eight_sub_edge`: concrete positive and negative
  intended-domain witnesses at $(k, p) = (2, 1)$ satisfying the minimum edge-degree threshold.

## Source correspondence

- `main.tex` (arXiv:2104.14863):
  - Section 1, Theorem 1.1 (``):
    `inLineGraphClass_iff_hasNoForbiddenInduced_of_hasMinEdgeDegree`,
    `exists_thresholdPoly_deg_le_four_char`.
  - Section 2, Proposition 2.1 (``):
    `inLineGraphClass_iff_exists_cliqueCollection`.
  - Section 2, Lemma 2.6 (``): `exists_clique_ge_of_edge`.
  - Section 2, Lemma 2.7 (``): `card_adj_maximalClique_le_of_notMem`.
  - Section 2, Lemma 2.8 (``): `card_maximalCliques_containing_le`.
  - Section 2, Lemma 2.9 (``): `card_inter_maximalCliques_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2104_14863

public section

open scoped Finset

universe u

/-! ### Private arithmetic, independent-set, and induced-subgraph helpers -/

private lemma thresholdPoly_sub_mul_pred_eq {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    (thresholdPoly k p : ℤ) - ((k : ℤ) - 1) * ((p : ℤ) * (k : ℤ) ^ 2 - 1) =
      (cliqueThreshold k p : ℤ) - 2 := by
  have hk1 : 1 ≤ k := by omega
  have hle3 : 3 * k ≤ p * k ^ 3 + p * k + 1 := by
    have hpk3 : k ^ 3 ≤ p * k ^ 3 := Nat.le_mul_of_pos_left _ hp
    have h4k : 4 * k ≤ k * k * k := by nlinarith
    have hk3 : k ^ 3 = k * k * k := by ring
    omega
  rw [thresholdPoly, Int.ofNat_sub hle3, cliqueThreshold_coe_int hk1 hp]
  push_cast
  ring

private lemma one_add_mul_sub_lt_cliqueThreshold {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    1 + k * (p - 1) + k * (p * k - 1) < cliqueThreshold k p := by
  have hpk : 1 ≤ p * k := Nat.mul_pos hp (by omega)
  zify [hp, hpk]
  rw [cliqueThreshold_coe_int (by omega : 1 ≤ k) hp]
  linarith

private lemma two_add_p_mul_k_le_cliqueThreshold {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    p * k + 2 ≤ cliqueThreshold k p := by
  zify
  rw [cliqueThreshold_coe_int (by omega : 1 ≤ k) hp]
  nlinarith

private lemma isIndepSet_insert_of_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a : V} {s : Finset V} (ha : a ∉ s) :
    G.IsIndepSet ((insert a s : Finset V) : Set V) ↔
      G.IsIndepSet (s : Set V) ∧ ∀ b ∈ s, ¬ G.Adj a b := by
  rw [Finset.coe_insert, ← SimpleGraph.isClique_compl,
    SimpleGraph.isClique_insert_of_notMem (by simpa using ha : a ∉ (s : Set V)),
    SimpleGraph.isClique_compl]
  refine and_congr Iff.rfl (forall₂_congr fun b hb ↦ ?_)
  have hne : a ≠ b := fun heq ↦ ha (heq ▸ hb)
  simp [SimpleGraph.compl_adj, hne]

private def liftSub {V : Type*} (U S : Finset V) (hSU : S ⊆ U) : Finset ↑(U : Set V) :=
  S.attach.map ⟨fun u ↦ ⟨u.1, hSU u.2⟩, by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (Subtype.mk.inj h)⟩

private lemma mem_liftSub_iff {V : Type*} {U S : Finset V} {hSU : S ⊆ U} {v : ↑(U : Set V)} :
    v ∈ liftSub U S hSU ↔ v.1 ∈ S := by
  simp only [liftSub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ heq ▸ ha, fun hv ↦ ⟨v.1, hv, Subtype.ext rfl⟩⟩

private lemma card_liftSub {V : Type*} {U S : Finset V} (hSU : S ⊆ U) :
    (liftSub U S hSU).card = S.card := by
  rw [liftSub, Finset.card_map, Finset.card_attach]

private lemma isClique_liftSub {V : Type*} {G : SimpleGraph V} {U S : Finset V}
    (hSU : S ⊆ U) (hS : G.IsClique (S : Set V)) :
    (G.induce (U : Set V)).IsClique
      ((liftSub U S hSU : Finset ↑(U : Set V)) : Set ↑(U : Set V)) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, mem_liftSub_iff] at ha hb
  exact hS ha hb (Subtype.coe_ne_coe.mpr hab)

/-! ### Krausz clique characterization -/

section Krausz

/-- A finite graph belongs to the line graph class `InLineGraphClass G k p` (`1 ≤ p`)
if and only if its edges can be covered by a finite collection of cliques `K : Fin r → Finset V`
such that every vertex lies in at most `k` cliques and any two distinct-index cliques share at
most `p` vertices. -/
theorem inLineGraphClass_iff_exists_cliqueCollection
    {V : Type u} [Finite V] [DecidableEq V] {G : SimpleGraph V} {k p : ℕ} (hp : 1 ≤ p) :
    InLineGraphClass G k p ↔
      ∃ (r : ℕ) (K : Fin r → Finset V),
        (∀ i, G.IsClique (K i : Set V)) ∧
        (∀ u v : V, G.Adj u v → ∃ i, u ∈ K i ∧ v ∈ K i) ∧
        (∀ v : V, (Finset.univ.filter (fun i ↦ v ∈ K i)).card ≤ k) ∧
        (∀ i j : Fin r, i ≠ j → (K i ∩ K j).card ≤ p) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨X, E, H, hunif, hpair, ⟨iso⟩⟩
    let r : ℕ := #H.verts
    let eV : H.verts ≃ Fin r := H.verts.equivFin
    let K : Fin r → Finset V := fun i ↦
      Finset.univ.filter (fun v : V ↦ (eV.symm i).1 ∈ H.inc (iso v).1)
    refine ⟨r, K, ?_, ?_, ?_, ?_⟩
    · intro i u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      have hne : iso u ≠ iso v := iso.injective.ne huv
      exact iso.map_rel_iff.mp
        (MultiHypergraph.lineGraph_adj_iff_exists.mpr ⟨hne, (eV.symm i).1, hu.2, hv.2⟩)
    · intro u v huv
      obtain ⟨_, x, hxu, hxv⟩ :=
        MultiHypergraph.lineGraph_adj_iff_exists.mp (iso.map_rel_iff.mpr huv)
      have hxV : x ∈ H.verts := H.inc_subset_verts (iso u).2 hxu
      refine ⟨eV ⟨x, hxV⟩, ?_, ?_⟩ <;>
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, eV.symm_apply_apply]
      · exact hxu
      · exact hxv
    · intro v
      have hcard_le : (Finset.univ.filter (fun i ↦ v ∈ K i)).card ≤ #(H.inc (iso v).1) := by
        refine Finset.card_le_card_of_injOn (fun i ↦ (eV.symm i).1) ?_ ?_
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_filter] at hi
          exact (Finset.mem_filter.mp hi.2).2
        · intro i _ j _ hij
          exact eV.symm.injective (Subtype.ext hij)
      exact hcard_le.trans_eq (hunif _ (iso v).2)
    · intro i j hij
      have hxne : (eV.symm i).1 ≠ (eV.symm j).1 := fun h ↦ hij (eV.symm.injective (Subtype.ext h))
      have hcard_le : (K i ∩ K j).card ≤ #(H.pairIncEdges (eV.symm i).1 (eV.symm j).1) := by
        refine Finset.card_le_card_of_injOn (fun v ↦ ((iso v : H.edges) : E)) ?_ ?_
        · intro v hv
          rw [Finset.mem_coe, Finset.mem_inter] at hv
          have hvi := (Finset.mem_filter.mp hv.1).2
          have hvj := (Finset.mem_filter.mp hv.2).2
          exact MultiHypergraph.mem_pairIncEdges_iff.mpr ⟨(iso v).2, hvi, hvj⟩
        · intro v₁ _ v₂ _ heq
          exact iso.injective (Subtype.ext heq)
      rw [← MultiHypergraph.pairDegree_def] at hcard_le
      exact hcard_le.trans ((MultiHypergraph.pairDegree_le_maxPairDegree hxne).trans hpair)
  · rintro ⟨r, K, hcl, hcov, hdeg, hinter⟩
    let g : V → ℕ := fun v ↦ (Finset.univ.filter (fun i : Fin r ↦ v ∈ K i)).card
    let X : Type u := ULift.{u} (Fin r) ⊕ Σ v : V, ULift.{u} (Fin (k - g v))
    let embL : Fin r ↪ X :=
      ⟨fun i ↦ Sum.inl ⟨i⟩, fun _ _ h ↦ congrArg ULift.down (Sum.inl.inj h)⟩
    let embR (v : V) : Fin (k - g v) ↪ X :=
      ⟨fun j ↦ Sum.inr ⟨v, ⟨j⟩⟩, fun _ _ h ↦ by
        have h1 := (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        rw [heq_eq_eq] at h1
        exact congrArg ULift.down h1⟩
    let H : MultiHypergraph X V :=
      { verts := Finset.univ
        edges := Finset.univ
        inc := fun v ↦
          ((Finset.univ.filter (fun i : Fin r ↦ v ∈ K i)).map embL) ∪
            (Finset.univ.map (embR v))
        inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
        inc_eq_empty_of_notMem := fun v hv ↦ False.elim (hv (Finset.mem_univ v)) }
    have hmem_incL : ∀ (v : V) (i : Fin r), Sum.inl ⟨i⟩ ∈ H.inc v ↔ v ∈ K i := by
      intro v i
      simp only [H, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨j, hj, hEq⟩ | ⟨_, hEq⟩)
        · have hij : j = i := congrArg ULift.down (Sum.inl.inj hEq)
          exact hij ▸ hj
        · cases hEq
      · intro hvi
        exact Or.inl ⟨i, hvi, rfl⟩
    have hmem_incR : ∀ (v w : V) (j : Fin (k - g w)),
        Sum.inr ⟨w, ⟨j⟩⟩ ∈ H.inc v → v = w := by
      intro v w j hmem
      simp only [H, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with ⟨_, _, hEq⟩ | ⟨_, hEq⟩
      · cases hEq
      · exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hEq)).1
    have hunif : H.IsUniform k := by
      intro v _
      have hdisj : Disjoint
          ((Finset.univ.filter (fun i : Fin r ↦ v ∈ K i)).map embL)
          (Finset.univ.map (embR v)) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨_, _, hEq⟩
        cases hEq
      change #(((Finset.univ.filter (fun i : Fin r ↦ v ∈ K i)).map embL) ∪
          (Finset.univ.map (embR v))) = k
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_fin]
      change g v + (k - g v) = k
      exact Nat.add_sub_of_le (hdeg v)
    have hpair : H.maxPairDegree ≤ p := by
      rw [MultiHypergraph.maxPairDegree_le_iff]
      intro x₁ x₂ hne
      rcases x₁ with i | ⟨v₀, j₀⟩
      · rcases i with ⟨i⟩
        rcases x₂ with j | ⟨v₀, j₀⟩
        · rcases j with ⟨j⟩
          have hij : i ≠ j := fun h ↦ hne (by rw [h])
          have hcard_le : #(H.pairIncEdges (Sum.inl ⟨i⟩) (Sum.inl ⟨j⟩)) ≤ (K i ∩ K j).card := by
            refine Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h ↦ h)
            intro v hv
            rw [Finset.mem_coe, MultiHypergraph.mem_pairIncEdges_iff] at hv
            exact Finset.mem_inter.mpr ⟨(hmem_incL v i).mp hv.2.1, (hmem_incL v j).mp hv.2.2⟩
          rw [MultiHypergraph.pairDegree_def]
          exact hcard_le.trans (hinter i j hij)
        · rcases j₀ with ⟨j₀⟩
          have hsub : H.pairIncEdges (Sum.inl ⟨i⟩) (Sum.inr ⟨v₀, ⟨j₀⟩⟩) ⊆ {v₀} := by
            intro v hv
            rw [MultiHypergraph.mem_pairIncEdges_iff] at hv
            rw [Finset.mem_singleton]
            exact hmem_incR v v₀ j₀ hv.2.2
          rw [MultiHypergraph.pairDegree_def]
          exact (Finset.card_le_card hsub).trans ((Finset.card_singleton v₀).symm ▸ hp)
      · rcases j₀ with ⟨j₀⟩
        have hsub : H.pairIncEdges (Sum.inr ⟨v₀, ⟨j₀⟩⟩) x₂ ⊆ {v₀} := by
          intro v hv
          rw [MultiHypergraph.mem_pairIncEdges_iff] at hv
          rw [Finset.mem_singleton]
          exact hmem_incR v v₀ j₀ hv.2.1
        rw [MultiHypergraph.pairDegree_def]
        exact (Finset.card_le_card hsub).trans ((Finset.card_singleton v₀).symm ▸ hp)
    let iso : G ≃g H.lineGraph :=
      { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro u v
          rw [MultiHypergraph.lineGraph_adj_iff_exists]
          constructor
          · rintro ⟨huv, x, hxu, hxv⟩
            have hne : u ≠ v := fun h ↦ huv (Subtype.ext h)
            rcases x with i | ⟨w, ⟨j⟩⟩
            · rcases i with ⟨i⟩
              exact hcl i ((hmem_incL u i).mp hxu) ((hmem_incL v i).mp hxv) hne
            · have huw : u = w := hmem_incR u w j hxu
              have hvw : v = w := hmem_incR v w j hxv
              exact False.elim (hne (huw.trans hvw.symm))
          · intro huv
            obtain ⟨i, hui, hvi⟩ := hcov u v huv
            refine ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Sum.inl ⟨i⟩, ?_, ?_⟩
            · exact (hmem_incL u i).mpr hui
            · exact (hmem_incL v i).mpr hvi }
    exact ⟨X, V, H, hunif, hpair, ⟨iso⟩⟩

end Krausz

/-! ### Edge-covering cliques, external-neighbor bounds, and clique intersections -/

section SufficiencyLemmas

/-- In a finite graph avoiding `forbiddenFamily p k` (`2 ≤ k`, `1 ≤ p`) with minimum edge degree
at least `thresholdPoly k p`, every edge `G.Adj x y` lies in a clique of size at least
`cliqueThreshold k p`. -/
theorem exists_clique_ge_of_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hfree : HasNoForbiddenInduced p k G)
    (hdeg : HasMinEdgeDegree G (thresholdPoly k p))
    {x y : V} (hxy : G.Adj x y) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧ x ∈ K ∧ y ∈ K ∧ cliqueThreshold k p ≤ K.card := by
  classical
  let Nx : Finset V := G.neighborFinset x
  have hyNx : y ∈ Nx := (G.mem_neighborFinset x y).mpr hxy
  let S₀ : Finset (Finset V) :=
    Finset.univ.filter (fun J : Finset V ↦ J ⊆ Nx ∧ y ∈ J ∧ G.IsIndepSet (J : Set V))
  have hyS₀ : {y} ∈ S₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.singleton_subset_iff.mpr hyNx, Finset.mem_singleton_self y,
      by simp [SimpleGraph.IsIndepSet]⟩
  obtain ⟨I₀, hI₀mem, hI₀max⟩ := Finset.exists_max_image S₀ Finset.card ⟨{y}, hyS₀⟩
  rcases Finset.mem_filter.mp hI₀mem with ⟨_, hI₀Nx, hyI₀, hI₀indep⟩
  let W₀ : Finset V := I₀.erase y
  have hI₀_max_adj : ∀ u ∈ Nx, u ∉ I₀ → (∀ w ∈ W₀, ¬ G.Adj u w) → G.Adj y u := by
    intro u huNx huI₀ huW₀
    by_contra hnadj
    have hall : ∀ w ∈ I₀, ¬ G.Adj u w := by
      intro w hw
      by_cases hwy : w = y
      · subst hwy; exact fun h ↦ hnadj h.symm
      · exact huW₀ w (Finset.mem_erase.mpr ⟨hwy, hw⟩)
    have hinsS₀ : insert u I₀ ∈ S₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_subset_iff.mpr ⟨huNx, hI₀Nx⟩,
        Finset.mem_insert_of_mem hyI₀, ?_⟩
      exact (isIndepSet_insert_of_notMem huI₀).mpr ⟨hI₀indep, hall⟩
    have hle := hI₀max (insert u I₀) hinsS₀
    rw [Finset.card_insert_of_notMem huI₀] at hle
    omega
  let S₁ : Finset (Finset V) :=
    Finset.univ.filter (fun J : Finset V ↦ J ⊆ Nx ∧ W₀ ⊆ J ∧ G.IsIndepSet (J : Set V))
  have hI₀S₁ : I₀ ∈ S₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hI₀Nx, Finset.erase_subset y I₀, hI₀indep⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image S₁ Finset.card ⟨I₀, hI₀S₁⟩
  rcases Finset.mem_filter.mp hImem with ⟨_, hINx, hW₀I, hIindep⟩
  have hI_le_k : I.card ≤ k := by
    by_contra hlt
    push Not at hlt
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    let eJ : Fin (k + 1) ↪ V :=
      ⟨fun i ↦ ((J.equivFinOfCardEq hJcard).symm i).1,
        fun _ _ h ↦ (J.equivFinOfCardEq hJcard).symm.injective (Subtype.ext h)⟩
    have hclaw : ∃ (c : V) (f : Fin (k + 1) ↪ V),
        (∀ i, G.Adj c (f i)) ∧ (∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) := by
      refine ⟨x, eJ, fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · exact (G.mem_neighborFinset x _).mp (hINx (hJI ((J.equivFinOfCardEq hJcard).symm i).2))
      · have hne : ((J.equivFinOfCardEq hJcard).symm i).1 ≠
            ((J.equivFinOfCardEq hJcard).symm j).1 := eJ.injective.ne hij
        exact hIindep (hJI ((J.equivFinOfCardEq hJcard).symm i).2)
          (hJI ((J.equivFinOfCardEq hJcard).symm j).2) hne
    exact ((isInducedSubgraphFree_clawGraph_iff G (k + 1)).mp
      hfree.isInducedSubgraphFree_claw) hclaw
  have hW₀_lt_I : W₀.card < I.card := by
    have hI₀le := hImax I₀ hI₀S₁
    have hW₀card : W₀.card + 1 = I₀.card := by
      rw [Finset.card_erase_of_mem hyI₀]
      have hpos : 1 ≤ I₀.card := Finset.card_pos.mpr ⟨y, hyI₀⟩
      omega
    omega
  have hdiff_ne : (I \ W₀).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact (Finset.card_le_card hempty).not_gt hW₀_lt_I
  obtain ⟨z, hzdiff⟩ := hdiff_ne
  rcases Finset.mem_sdiff.mp hzdiff with ⟨hzI, hzW₀⟩
  have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp (hINx hzI)
  let W : Finset V := I.erase z
  have hWcard : W.card ≤ k - 1 := by
    rw [Finset.card_erase_of_mem hzI]
    omega
  have hW₀W : W₀ ⊆ W := fun w hw ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hzW₀ (heq ▸ hw), hW₀I hw⟩
  have hW_nadj_z : ∀ w ∈ W, ¬ G.Adj z w := fun w hw ↦
    hIindep hzI (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
  let A : Finset V :=
    (Nx ∩ G.neighborFinset z).filter (fun a ↦ ∀ w ∈ W, ¬ G.Adj w a)
  have hTw_le : ∀ w ∈ W, #(Nx ∩ G.neighborFinset z ∩ G.neighborFinset w) ≤ p * k ^ 2 - 1 := by
    intro w hw
    let Tw : Finset V := Nx ∩ G.neighborFinset z ∩ G.neighborFinset w
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (hINx (Finset.mem_of_mem_erase hw))
    have hxTw : x ∉ Tw := fun h ↦ by
      have hxN := (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1
      exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp hxN)
    have hzw : z ≠ w := (Finset.ne_of_mem_erase hw).symm
    have hznadjw : ¬ G.Adj z w := hW_nadj_z w hw
    by_contra hlt
    push Not at hlt
    change p * k ^ 2 - 1 < Tw.card at hlt
    have hpk2_pos : 1 ≤ p * k ^ 2 := Nat.mul_pos hp (by nlinarith)
    have hins_card : p * k ^ 2 + 1 ≤ (insert x Tw).card := by
      rw [Finset.card_insert_of_notMem hxTw]
      omega
    obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hins_card
    have hzM : z ∉ M := fun hz ↦ by
      rcases Finset.mem_insert.mp (hMsub hz) with rfl | hzTw
      · exact G.ne_of_adj hxz rfl
      · have hzz := (Finset.mem_inter.mp (Finset.mem_inter.mp hzTw).1).2
        exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hzz)
    have hwM : w ∉ M := fun hwM ↦ by
      rcases Finset.mem_insert.mp (hMsub hwM) with rfl | hwTw
      · exact G.ne_of_adj hxw rfl
      · have hww := (Finset.mem_inter.mp hwTw).2
        exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp hww)
    let U : Finset V := insert z (insert w M)
    have hUcard : U.card = p * k ^ 2 + 3 := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hzw (Finset.mem_insert.mp h |>.elim id
          (fun hm ↦ False.elim (hzM hm)))),
        Finset.card_insert_of_notMem hwM, hMcard]
    have hF1 : IsF1Graph p k (G.induce (U : Set V)) := by
      refine ⟨by simpa [Fintype.card_coe] using hUcard,
        ⟨z, Finset.mem_insert_self z _⟩,
        ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_self w M)⟩,
        fun h ↦ hzw (congrArg Subtype.val h), hznadjw, ?_⟩
      intro v hvu hvv
      have hvz : v.1 ≠ z := fun h ↦ hvu (Subtype.ext h)
      have hvw : v.1 ≠ w := fun h ↦ hvv (Subtype.ext h)
      have hvM : v.1 ∈ M :=
        (Finset.mem_insert.mp ((Finset.mem_insert.mp v.2).resolve_left hvz)).resolve_left hvw
      rcases Finset.mem_insert.mp (hMsub hvM) with rfl | hvTw
      · exact ⟨hxz.symm, hxw.symm⟩
      · have hvz_adj : G.Adj z v.1 :=
          (G.mem_neighborFinset z v.1).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hvTw).1).2
        have hvw_adj : G.Adj w v.1 :=
          (G.mem_neighborFinset w v.1).mp (Finset.mem_inter.mp hvTw).2
        exact ⟨hvz_adj, hvw_adj⟩
    exact ((SimpleGraph.isInducedSubgraphFree_iff _ _).mp
      (hfree.isInducedSubgraphFree_of_isF1Graph hF1)).false (SimpleGraph.Embedding.induce _)
  have hsub_cov : Nx ∩ G.neighborFinset z ⊆
      A ∪ W.biUnion (fun w ↦ Nx ∩ G.neighborFinset z ∩ G.neighborFinset w) := by
    intro a ha
    by_cases haA : ∀ w ∈ W, ¬ G.Adj w a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, haA⟩)
    · push Not at haA
      rcases haA with ⟨w, hw, hwa⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩)
      exact Finset.mem_inter.mpr ⟨ha, (G.mem_neighborFinset w a).mpr hwa⟩
  have hdeg_xz : thresholdPoly k p ≤ #(Nx ∩ G.neighborFinset z) :=
    hasMinEdgeDegree_iff.mp hdeg x z hxz
  have hcov_card : #(Nx ∩ G.neighborFinset z) ≤ A.card + W.card * (p * k ^ 2 - 1) := by
    calc
      #(Nx ∩ G.neighborFinset z)
          ≤ #(A ∪ W.biUnion (fun w ↦ Nx ∩ G.neighborFinset z ∩ G.neighborFinset w)) :=
          Finset.card_le_card hsub_cov
      _ ≤ A.card + #(W.biUnion (fun w ↦ Nx ∩ G.neighborFinset z ∩ G.neighborFinset w)) :=
          Finset.card_union_le _ _
      _ ≤ A.card + ∑ w ∈ W, #(Nx ∩ G.neighborFinset z ∩ G.neighborFinset w) :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ A.card + ∑ _w ∈ W, (p * k ^ 2 - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun w hw ↦ hTw_le w hw) _
      _ = A.card + W.card * (p * k ^ 2 - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hA_card : cliqueThreshold k p - 2 ≤ A.card := by
    have hmul : W.card * (p * k ^ 2 - 1) ≤ (k - 1) * (p * k ^ 2 - 1) :=
      Nat.mul_le_mul_right _ hWcard
    have hid := thresholdPoly_sub_mul_pred_eq hk hp
    have h1k : 1 ≤ k := by omega
    have hpk2 : 1 ≤ p * k ^ 2 := Nat.mul_pos hp (by nlinarith)
    have h4 : 4 ≤ cliqueThreshold k p := four_le_cliqueThreshold hk hp
    zify [h1k, hpk2, show 2 ≤ cliqueThreshold k p by omega] at hdeg_xz hcov_card hmul ⊢
    linarith
  let K : Finset V := insert x (insert y (insert z A))
  have hxA : x ∉ A := fun h ↦ by
    have hxN := (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
    exact G.loopless.irrefl x ((G.mem_neighborFinset x x).mp hxN)
  have hzA : z ∉ A := fun h ↦ by
    have hzN := (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2
    exact G.loopless.irrefl z ((G.mem_neighborFinset z z).mp hzN)
  have hxz_ne : x ≠ z := G.ne_of_adj hxz
  have hKcard : cliqueThreshold k p ≤ K.card := by
    have hsub : insert x (insert z A) ⊆ K := by
      intro u hu
      rcases Finset.mem_insert.mp hu with hux | hu
      · rw [hux]; exact Finset.mem_insert_self x _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
    have hxins : x ∉ insert z A := fun h ↦
      Finset.mem_insert.mp h |>.elim hxz_ne hxA
    have hcard_xzA : (insert x (insert z A)).card = A.card + 2 := by
      rw [Finset.card_insert_of_notMem hxins, Finset.card_insert_of_notMem hzA]
    have h4 : 4 ≤ cliqueThreshold k p := four_le_cliqueThreshold hk hp
    have hle := Finset.card_le_card hsub
    omega
  have ha_notMem_W : ∀ a ∈ A, a ∉ W := fun a ha haW ↦ by
    have haz : G.Adj z a := (G.mem_neighborFinset z a).mp
      (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
    exact hIindep hzI (Finset.mem_of_mem_erase haW) (G.ne_of_adj haz) haz
  have hy_adj_of_A : ∀ a ∈ A, a ≠ y → G.Adj y a := fun a ha hay ↦ by
    have haNx : a ∈ Nx := (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).1
    have haI₀ : a ∉ I₀ := fun haI₀ ↦
      ha_notMem_W a ha (hW₀W (Finset.mem_erase.mpr ⟨hay, haI₀⟩))
    have haW₀ : ∀ w ∈ W₀, ¬ G.Adj a w := fun w hw h ↦
      (Finset.mem_filter.mp ha).2 w (hW₀W hw) h.symm
    exact hI₀_max_adj a haNx haI₀ haW₀
  have hy_adj_z : z ≠ y → G.Adj y z := fun hzy ↦ by
    have hzI₀ : z ∉ I₀ := fun hzI₀ ↦ hzW₀ (Finset.mem_erase.mpr ⟨hzy, hzI₀⟩)
    exact hI₀_max_adj z (hINx hzI) hzI₀ (fun w hw ↦ hW_nadj_z w (hW₀W hw))
  have hA_clique : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → G.Adj a₁ a₂ := by
    intro a₁ ha₁ a₂ ha₂ ha_ne
    by_contra hnadj
    have ha₁Nx : a₁ ∈ Nx := (Finset.mem_inter.mp (Finset.mem_filter.mp ha₁).1).1
    have ha₂Nx : a₂ ∈ Nx := (Finset.mem_inter.mp (Finset.mem_filter.mp ha₂).1).1
    have ha₁W : a₁ ∉ W := ha_notMem_W a₁ ha₁
    have ha₂W : a₂ ∉ W := ha_notMem_W a₂ ha₂
    let I' : Finset V := insert a₁ (insert a₂ W)
    have hI'indep : G.IsIndepSet (I' : Set V) := by
      have ha₁_ins : a₁ ∉ insert a₂ W := fun h ↦
        Finset.mem_insert.mp h |>.elim ha_ne ha₁W
      rw [isIndepSet_insert_of_notMem ha₁_ins, isIndepSet_insert_of_notMem ha₂W]
      refine ⟨⟨hIindep.mono (Finset.erase_subset z I), ?_⟩, ?_⟩
      · intro w hw h
        exact (Finset.mem_filter.mp ha₂).2 w hw h.symm
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbW
        · exact hnadj
        · exact fun h ↦ (Finset.mem_filter.mp ha₁).2 b hbW h.symm
    have hWNx : W ⊆ Nx := (Finset.erase_subset z I).trans hINx
    have hI'S₁ : I' ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.insert_subset_iff.mpr
        ⟨ha₁Nx, Finset.insert_subset_iff.mpr ⟨ha₂Nx, hWNx⟩⟩,
        hW₀W.trans ((Finset.subset_insert a₂ W).trans (Finset.subset_insert a₁ _)), hI'indep⟩
    have hI'card : I'.card = I.card + 1 := by
      have ha₁_ins : a₁ ∉ insert a₂ W := fun h ↦
        Finset.mem_insert.mp h |>.elim ha_ne ha₁W
      rw [Finset.card_insert_of_notMem ha₁_ins, Finset.card_insert_of_notMem ha₂W,
        Finset.card_erase_of_mem hzI]
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨z, hzI⟩
      omega
    have hle := hImax I' hI'S₁
    omega
  have hKclique : G.IsClique (K : Set V) := by
    intro u hu v hv huv
    have hmem : ∀ t ∈ K, t = x ∨ t = y ∨ t = z ∨ t ∈ A := fun t ht ↦ by
      simpa [K] using ht
    rcases hmem u hu with hux | huy | huz | huA <;>
      rcases hmem v hv with hvx | hvy | hvz | hvA
    · exact False.elim (huv (hux.trans hvx.symm))
    · exact hux ▸ hvy ▸ hxy
    · exact hux ▸ hvz ▸ hxz
    · rw [hux]
      exact (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hvA).1).1
    · exact huy ▸ hvx ▸ hxy.symm
    · exact False.elim (huv (huy.trans hvy.symm))
    · rw [huy, hvz]
      exact hy_adj_z (fun h ↦ huv (huy.trans (hvz.trans h).symm))
    · rw [huy]
      exact hy_adj_of_A v hvA (fun h ↦ huv (huy.trans h.symm))
    · exact huz ▸ hvx ▸ hxz.symm
    · rw [huz, hvy]
      exact (hy_adj_z (fun h ↦ huv (huz.trans (h.trans hvy.symm)))).symm
    · exact False.elim (huv (huz.trans hvz.symm))
    · rw [huz]
      exact (G.mem_neighborFinset z v).mp (Finset.mem_inter.mp (Finset.mem_filter.mp hvA).1).2
    · rw [hvx]
      exact ((G.mem_neighborFinset x u).mp
        (Finset.mem_inter.mp (Finset.mem_filter.mp huA).1).1).symm
    · rw [hvy]
      exact (hy_adj_of_A u huA (fun h ↦ huv (h.trans hvy.symm))).symm
    · rw [hvz]
      exact ((G.mem_neighborFinset z u).mp
        (Finset.mem_inter.mp (Finset.mem_filter.mp huA).1).2).symm
    · exact hA_clique u huA v hvA huv
  exact ⟨K, hKclique, Finset.mem_insert_self x _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self y _), hKcard⟩

/-- Any vertex `x ∉ K` outside a maximal clique `K` of size at least `cliqueThreshold k p` in
a graph avoiding `forbiddenFamily p k` (`2 ≤ k`, `1 ≤ p`) is adjacent to at most `p * k` vertices
of `K`. -/
theorem card_adj_maximalClique_le_of_notMem {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hfree : HasNoForbiddenInduced p k G) {K : Finset V} (hK : IsMaximalClique G K)
    (hcard : cliqueThreshold k p ≤ K.card) {x : V} (hx : x ∉ K) :
    #(K.filter (fun u ↦ G.Adj x u)) ≤ p * k := by
  classical
  by_contra hlt
  push Not at hlt
  let N : Finset V := K.filter (fun u ↦ G.Adj x u)
  obtain ⟨N', hN'N, hN'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  obtain ⟨u₀, hu₀K, hnadj⟩ := hK.exists_not_adj_of_notMem hx
  have hu₀N' : u₀ ∉ N' := fun hu₀ ↦
    hnadj (Finset.mem_filter.mp (hN'N hu₀)).2
  let B : Finset V := insert u₀ N'
  have hBK : B ⊆ K := Finset.insert_subset_iff.mpr
    ⟨hu₀K, hN'N.trans (Finset.filter_subset _ K)⟩
  have hBcard : B.card = p * k + 2 := by
    rw [Finset.card_insert_of_notMem hu₀N', hN'card]
  have hB_le : B.card ≤ cliqueThreshold k p :=
    hBcard ▸ two_add_p_mul_k_le_cliqueThreshold hk hp
  have hrem_le : cliqueThreshold k p - B.card ≤ (K \ B).card := by
    rw [Finset.card_sdiff_of_subset hBK]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem_le
  let S : Finset V := B ∪ R
  have hBR_disj : Disjoint B R := Finset.disjoint_left.mpr fun _ hvB hvR ↦
    (Finset.mem_sdiff.mp (hRsub hvR)).2 hvB
  have hSK : S ⊆ K := Finset.union_subset hBK (hRsub.trans Finset.sdiff_subset)
  have hScard : S.card = cliqueThreshold k p := by
    rw [Finset.card_union_of_disjoint hBR_disj, hRcard]
    omega
  have hxS : x ∉ S := fun hxS ↦ hx (hSK hxS)
  let U : Finset V := insert x S
  have hUcard : U.card = cliqueThreshold k p + 1 := by
    rw [Finset.card_insert_of_notMem hxS, hScard]
  let KS : Finset ↑(U : Set V) := liftSub U S (Finset.subset_insert x S)
  let xU : ↑(U : Set V) := ⟨x, Finset.mem_insert_self x S⟩
  have hxU_notMem : xU ∉ KS := fun h ↦ hxS (mem_liftSub_iff.mp h)
  have hKS_max : IsMaximalClique (G.induce (U : Set V)) KS := by
    refine ⟨isClique_liftSub _ (hK.1.subset (Finset.coe_subset.mpr hSK)), fun K' hK' hKS' ↦ ?_⟩
    refine Finset.Subset.antisymm (fun v hvK' ↦ ?_) hKS'
    by_cases hvx : v = xU
    · subst hvx
      have hu₀S : u₀ ∈ S := Finset.mem_union_left R (Finset.mem_insert_self u₀ N')
      have hu₀KS : (⟨u₀, Finset.subset_insert x S hu₀S⟩ : ↑(U : Set V)) ∈ K' :=
        hKS' (mem_liftSub_iff.mpr hu₀S)
      have hne : xU ≠ ⟨u₀, Finset.subset_insert x S hu₀S⟩ := by
        intro h
        have heq : x = u₀ := congrArg Subtype.val h
        exact hx (heq ▸ hu₀K)
      exact False.elim (hnadj (hK' hvK' hu₀KS hne))
    · have hvU : v.1 ∈ U := v.2
      have hvx' : v.1 ≠ x := fun h ↦ hvx (Subtype.ext h)
      have hvS : v.1 ∈ S := (Finset.mem_insert.mp hvU).resolve_left hvx'
      exact mem_liftSub_iff.mpr hvS
  have hdeg_le : p * k + 1 ≤ #(KS.filter (fun u ↦ (G.induce (U : Set V)).Adj xU u)) := by
    have hN'S : N' ⊆ S := (Finset.subset_insert u₀ N').trans Finset.subset_union_left
    have hN'U : N' ⊆ U := hN'S.trans (Finset.subset_insert x S)
    let L' := liftSub U N' hN'U
    have hsub : L' ⊆ KS.filter (fun u ↦ (G.induce (U : Set V)).Adj xU u) := by
      intro v hv
      have hvN' : v.1 ∈ N' := mem_liftSub_iff.mp hv
      exact Finset.mem_filter.mpr
        ⟨mem_liftSub_iff.mpr (hN'S hvN'), (Finset.mem_filter.mp (hN'N hvN')).2⟩
    have hcard_eq : L'.card = N'.card := card_liftSub hN'U
    have hle := Finset.card_le_card hsub
    omega
  have hF2 : IsF2Graph p k (G.induce (U : Set V)) := by
    rw [isF2Graph_iff]
    refine ⟨by simpa [Fintype.card_coe] using hUcard, KS, xU, hKS_max,
      (card_liftSub _).trans hScard, hxU_notMem, hdeg_le⟩
  exact ((SimpleGraph.isInducedSubgraphFree_iff _ _).mp
    (hfree.isInducedSubgraphFree_of_isF2Graph hF2)).false (SimpleGraph.Embedding.induce _)

/-- Any two distinct maximal cliques `K₁ ≠ K₂` of size at least `cliqueThreshold k p` in a
graph avoiding `forbiddenFamily p k` (`2 ≤ k`, `1 ≤ p`) intersect in at most `p` vertices. -/
theorem card_inter_maximalCliques_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hfree : HasNoForbiddenInduced p k G)
    {K₁ K₂ : Finset V} (hK₁ : IsMaximalClique G K₁) (hK₂ : IsMaximalClique G K₂)
    (hne : K₁ ≠ K₂) (hc₁ : cliqueThreshold k p ≤ K₁.card)
    (hc₂ : cliqueThreshold k p ≤ K₂.card) :
    (K₁ ∩ K₂).card ≤ p := by
  classical
  by_contra hlt
  push Not at hlt
  have hnot_sub : ¬ (K₂ ⊆ K₁) := fun hsub ↦ hne (hK₂.2 K₁ hK₁.1 hsub)
  obtain ⟨w, hwK₂, hwK₁⟩ := Finset.not_subset.mp hnot_sub
  have hinter_le_pk : (K₁ ∩ K₂).card ≤ p * k := by
    have hsub : K₁ ∩ K₂ ⊆ K₁.filter (fun u ↦ G.Adj w u) := by
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huK₁, huK₂⟩
      have huw : w ≠ u := fun h ↦ hwK₁ (h ▸ huK₁)
      exact Finset.mem_filter.mpr ⟨huK₁, hK₂.1 hwK₂ huK₂ huw⟩
    exact (Finset.card_le_card hsub).trans
      (card_adj_maximalClique_le_of_notMem hk hp hfree hK₁ hc₁ hwK₁)
  have hinter_lt : (K₁ ∩ K₂).card < cliqueThreshold k p :=
    hinter_le_pk.trans_lt (p_mul_k_lt_cliqueThreshold hk hp)
  have hrem₁ : cliqueThreshold k p - (K₁ ∩ K₂).card ≤ (K₁ \ (K₁ ∩ K₂)).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left]
    omega
  have hrem₂ : cliqueThreshold k p - (K₁ ∩ K₂).card ≤ (K₂ \ (K₁ ∩ K₂)).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]
    omega
  obtain ⟨R₁, hR₁sub, hR₁card⟩ := Finset.exists_subset_card_eq hrem₁
  obtain ⟨R₂, hR₂sub, hR₂card⟩ := Finset.exists_subset_card_eq hrem₂
  let S₁ : Finset V := (K₁ ∩ K₂) ∪ R₁
  let S₂ : Finset V := (K₁ ∩ K₂) ∪ R₂
  have hS₁_K₁ : S₁ ⊆ K₁ :=
    Finset.union_subset Finset.inter_subset_left (hR₁sub.trans Finset.sdiff_subset)
  have hS₂_K₂ : S₂ ⊆ K₂ :=
    Finset.union_subset Finset.inter_subset_right (hR₂sub.trans Finset.sdiff_subset)
  have hS₁card : S₁.card = cliqueThreshold k p := by
    have hdisj : Disjoint (K₁ ∩ K₂) R₁ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (hR₁sub h2)).2 h1
    rw [Finset.card_union_of_disjoint hdisj, hR₁card]
    omega
  have hS₂card : S₂.card = cliqueThreshold k p := by
    have hdisj : Disjoint (K₁ ∩ K₂) R₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp (hR₂sub h2)).2 h1
    rw [Finset.card_union_of_disjoint hdisj, hR₂card]
    omega
  have hS_inter : S₁ ∩ S₂ = K₁ ∩ K₂ := by
    apply Finset.Subset.antisymm
    · exact Finset.inter_subset_inter hS₁_K₁ hS₂_K₂
    · exact Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
  have hSne : S₁ ≠ S₂ := by
    intro heq
    have hcard_eq : (K₁ ∩ K₂).card = cliqueThreshold k p := by
      rw [← hS_inter, ← heq, Finset.inter_self, hS₁card]
    omega
  let U : Finset V := S₁ ∪ S₂
  have hUcard : U.card < 2 * cliqueThreshold k p := by
    have hsum : U.card + (K₁ ∩ K₂).card = S₁.card + S₂.card := by
      dsimp only [U]
      rw [← hS_inter]
      exact Finset.card_union_add_card_inter S₁ S₂
    rw [hS₁card, hS₂card] at hsum
    omega
  let T₁ : Finset ↑(U : Set V) := liftSub U S₁ Finset.subset_union_left
  let T₂ : Finset ↑(U : Set V) := liftSub U S₂ Finset.subset_union_right
  have hT_max : ∀ (K S : Finset V) (hK : IsMaximalClique G K) (hc : cliqueThreshold k p ≤ K.card)
      (hSK : S ⊆ K) (hScard : S.card = cliqueThreshold k p) (hSU : S ⊆ U)
      (hnotK : ∀ v ∈ U, v ∉ S → v ∉ K),
      IsMaximalClique (G.induce (U : Set V)) (liftSub U S hSU) := by
    intro K S hK hc hSK hScard hSU hnotK
    refine ⟨isClique_liftSub hSU (hK.1.subset (Finset.coe_subset.mpr hSK)), fun T' hT' hsub ↦ ?_⟩
    refine Finset.Subset.antisymm (fun v hvT' ↦ ?_) hsub
    by_contra hv_notMem
    have hvS : v.1 ∉ S := fun h ↦ hv_notMem (mem_liftSub_iff.mpr h)
    have hvK : v.1 ∉ K := hnotK v.1 v.2 hvS
    have hv_adj : S ⊆ K.filter (fun u ↦ G.Adj v.1 u) := by
      intro u huS
      have huT' : (⟨u, hSU huS⟩ : ↑(U : Set V)) ∈ T' := hsub (mem_liftSub_iff.mpr huS)
      have hne_vu : v ≠ ⟨u, hSU huS⟩ := fun h ↦ hvS ((congrArg Subtype.val h) ▸ huS)
      exact Finset.mem_filter.mpr ⟨hSK huS, hT' hvT' huT' hne_vu⟩
    have hle_pk : S.card ≤ p * k :=
      (Finset.card_le_card hv_adj).trans
        (card_adj_maximalClique_le_of_notMem hk hp hfree hK hc hvK)
    have hlt_thr := p_mul_k_lt_cliqueThreshold hk hp
    omega
  have hnotK₁ : ∀ v ∈ U, v ∉ S₁ → v ∉ K₁ := by
    intro v hvU hvS₁ hvK₁
    rcases Finset.mem_union.mp hvU with hv1 | hv2
    · exact hvS₁ hv1
    · exact hvS₁ (Finset.mem_union_left R₁ (Finset.mem_inter.mpr ⟨hvK₁, hS₂_K₂ hv2⟩))
  have hnotK₂ : ∀ v ∈ U, v ∉ S₂ → v ∉ K₂ := by
    intro v hvU hvS₂ hvK₂
    rcases Finset.mem_union.mp hvU with hv1 | hv2
    · exact hvS₂ (Finset.mem_union_left R₂ (Finset.mem_inter.mpr ⟨hS₁_K₁ hv1, hvK₂⟩))
    · exact hvS₂ hv2
  have hT₁max := hT_max K₁ S₁ hK₁ hc₁ hS₁_K₁ hS₁card Finset.subset_union_left hnotK₁
  have hT₂max := hT_max K₂ S₂ hK₂ hc₂ hS₂_K₂ hS₂card Finset.subset_union_right hnotK₂
  have hTne : T₁ ≠ T₂ := by
    intro heq
    apply hSne
    ext v
    constructor
    · intro hv
      have hmem : (⟨v, Finset.mem_union_left S₂ hv⟩ : ↑(U : Set V)) ∈ T₁ :=
        mem_liftSub_iff.mpr hv
      rw [heq] at hmem
      exact mem_liftSub_iff.mp hmem
    · intro hv
      have hmem : (⟨v, Finset.mem_union_right S₁ hv⟩ : ↑(U : Set V)) ∈ T₂ :=
        mem_liftSub_iff.mpr hv
      rw [← heq] at hmem
      exact mem_liftSub_iff.mp hmem
  have hTinter : p + 1 ≤ (T₁ ∩ T₂).card := by
    have hIU : K₁ ∩ K₂ ⊆ U :=
      (Finset.subset_union_left (s₂ := R₁)).trans Finset.subset_union_left
    let TI := liftSub U (K₁ ∩ K₂) hIU
    have hsub : TI ⊆ T₁ ∩ T₂ := by
      intro v hv
      have hvI : v.1 ∈ K₁ ∩ K₂ := mem_liftSub_iff.mp hv
      exact Finset.mem_inter.mpr
        ⟨mem_liftSub_iff.mpr (Finset.mem_union_left R₁ hvI),
          mem_liftSub_iff.mpr (Finset.mem_union_left R₂ hvI)⟩
    have hle := Finset.card_le_card hsub
    rw [card_liftSub hIU] at hle
    omega
  have hF3 : IsF3Graph p k (G.induce (U : Set V)) := by
    rw [isF3Graph_iff]
    refine ⟨by simpa [Fintype.card_coe] using hUcard, T₁, T₂, hT₁max, hT₂max, hTne,
      (card_liftSub _).trans hS₁card, (card_liftSub _).trans hS₂card, hTinter⟩
  exact ((SimpleGraph.isInducedSubgraphFree_iff _ _).mp
    (hfree.isInducedSubgraphFree_of_isF3Graph hF3)).false (SimpleGraph.Embedding.induce _)

/-- In a finite graph avoiding `forbiddenFamily p k` (`2 ≤ k`, `1 ≤ p`), every vertex belongs to
at most `k` maximal cliques of size at least `cliqueThreshold k p`. -/
theorem card_maximalCliques_containing_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (hfree : HasNoForbiddenInduced p k G) (x : V) :
    #((@Finset.filter (Finset V)
      (fun K ↦ IsMaximalClique G K ∧ cliqueThreshold k p ≤ K.card)
      (Classical.decPred _) Finset.univ).filter (fun K ↦ x ∈ K)) ≤ k := by
  classical
  let Kset : Finset (Finset V) :=
    @Finset.filter (Finset V) (fun K ↦ IsMaximalClique G K ∧ cliqueThreshold k p ≤ K.card)
      (Classical.decPred _) Finset.univ
  let Kx : Finset (Finset V) := Kset.filter (fun K ↦ x ∈ K)
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSKx, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  let eS : Fin (k + 1) ≃ S := (S.equivFinOfCardEq hScard).symm
  let K : Fin (k + 1) → Finset V := fun i ↦ (eS i).1
  have hKmem : ∀ i, K i ∈ Kset ∧ x ∈ K i := fun i ↦
    Finset.mem_filter.mp (hSKx (eS i).2)
  have hKmax : ∀ i, IsMaximalClique G (K i) := fun i ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hKmem i).1).2.1
  have hKcard : ∀ i, cliqueThreshold k p ≤ (K i).card := fun i ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hKmem i).1).2.2
  have hxK : ∀ i, x ∈ K i := fun i ↦ (hKmem i).2
  have hKinj : Function.Injective K := fun _ _ h ↦ eS.injective (Subtype.ext h)
  have hbuild : ∀ (r : ℕ) (hr : r ≤ k + 1),
      ∃ a : Fin r → V,
        (∀ i : Fin r, a i ∈ K ⟨i.1, lt_of_lt_of_le i.2 hr⟩) ∧
        (∀ i : Fin r, a i ≠ x) ∧
        (∀ (i : Fin r) (j : Fin (k + 1)), i.1 ≠ j.1 → a i ∉ K j) ∧
        (∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ¬ G.Adj (a i₁) (a i₂)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ r ih =>
      intro hr
      obtain ⟨a, haK, hax, ha_notMem, ha_indep⟩ := ih (Nat.le_of_succ_le hr)
      let r₀ : Fin (k + 1) := ⟨r, hr⟩
      let badInter : Finset V :=
        (Finset.univ.erase r₀).biUnion (fun j ↦ (K r₀ ∩ K j).erase x)
      let badAdj : Finset V :=
        (Finset.univ : Finset (Fin r)).biUnion
          (fun i ↦ ((K r₀).filter (fun u ↦ G.Adj (a i) u)).erase x)
      let bad : Finset V := insert x (badInter ∪ badAdj)
      have hbadInter : badInter.card ≤ k * (p - 1) := by
        calc
          badInter.card
              ≤ ∑ j ∈ Finset.univ.erase r₀, ((K r₀ ∩ K j).erase x).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.univ.erase r₀, (p - 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjne : r₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
              have hle := card_inter_maximalCliques_le hk hp hfree (hKmax r₀) (hKmax j)
                (hKinj.ne hjne) (hKcard r₀) (hKcard j)
              have hxinter : x ∈ K r₀ ∩ K j := Finset.mem_inter.mpr ⟨hxK r₀, hxK j⟩
              rw [Finset.card_erase_of_mem hxinter]
              omega
          _ = k * (p - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]
      have hbadAdj : badAdj.card ≤ k * (p * k - 1) := by
        calc
          badAdj.card
              ≤ ∑ i : Fin r, (((K r₀).filter (fun u ↦ G.Adj (a i) u)).erase x).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin r, (p * k - 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              let i₀ : Fin (k + 1) := ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩
              have hne : i₀.1 ≠ r₀.1 := Nat.ne_of_lt i.2
              have hanot : a i ∉ K r₀ := ha_notMem i r₀ hne
              have hadj_ax : G.Adj (a i) x :=
                (hKmax i₀).1 (haK i) (hxK i₀) (hax i)
              have hxfilt : x ∈ (K r₀).filter (fun u ↦ G.Adj (a i) u) :=
                Finset.mem_filter.mpr ⟨hxK r₀, hadj_ax⟩
              have hle := card_adj_maximalClique_le_of_notMem hk hp hfree (hKmax r₀)
                (hKcard r₀) hanot
              rw [Finset.card_erase_of_mem hxfilt]
              omega
          _ = r * (p * k - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ k * (p * k - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hr)
      have hbad_lt : bad.card < (K r₀).card := by
        have h1 : bad.card ≤ 1 + badInter.card + badAdj.card := by
          have h1' : bad.card ≤ (badInter ∪ badAdj).card + 1 :=
            Finset.card_insert_le x (badInter ∪ badAdj)
          have h2' := Finset.card_union_le badInter badAdj
          omega
        have h2 : bad.card ≤ 1 + k * (p - 1) + k * (p * k - 1) := by omega
        have hlt_thr := one_add_mul_sub_lt_cliqueThreshold hk hp
        have hKr := hKcard r₀
        omega
      have hdiff_ne : (K r₀ \ bad).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact (Finset.card_le_card hempty).not_gt hbad_lt
      obtain ⟨y, hy⟩ := hdiff_ne
      rcases Finset.mem_sdiff.mp hy with ⟨hyK, hybad⟩
      have hyx : y ≠ x := fun h ↦ hybad (h ▸ Finset.mem_insert_self x _)
      have hy_notMem : ∀ j : Fin (k + 1), r₀.1 ≠ j.1 → y ∉ K j := fun j hne hyKj ↦ by
        have hj_mem : j ∈ Finset.univ.erase r₀ :=
          Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Fin.val h).symm, Finset.mem_univ j⟩
        apply hybad
        refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, hj_mem, Finset.mem_erase.mpr ⟨hyx, Finset.mem_inter.mpr ⟨hyK, hyKj⟩⟩⟩))
      have hy_nadj : ∀ i : Fin r, ¬ G.Adj (a i) y := fun i hadj ↦ by
        apply hybad
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_erase.mpr
            ⟨hyx, Finset.mem_filter.mpr ⟨hyK, hadj⟩⟩⟩))
      let a' : Fin (r + 1) → V := fun i ↦
        if h : i.1 < r then a ⟨i.1, h⟩ else y
      refine ⟨a', ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only [a']
        split_ifs with hi
        · exact haK ⟨i.1, hi⟩
        · have hir : i.1 = r := by omega
          simpa [r₀, hir] using hyK
      · intro i
        dsimp only [a']
        split_ifs with hi
        · exact hax ⟨i.1, hi⟩
        · exact hyx
      · intro i j hij
        dsimp only [a']
        split_ifs with hi
        · exact ha_notMem ⟨i.1, hi⟩ j hij
        · have hir : i.1 = r := by omega
          have hrj : r₀.1 ≠ j.1 := by simpa [r₀, hir] using hij
          exact hy_notMem j hrj
      · have ha'_lt : ∀ (i : Fin (r + 1)) (hi : i.1 < r), a' i = a ⟨i.1, hi⟩ := fun i hi ↦ by
          dsimp only [a']; split_ifs; rfl
        have ha'_ge : ∀ (i : Fin (r + 1)), ¬ i.1 < r → a' i = y := fun i hi ↦ by
          dsimp only [a']; split_ifs; rfl
        intro i₁ i₂ hne
        by_cases h₁ : i₁.1 < r
        · by_cases h₂ : i₂.1 < r
          · rw [ha'_lt i₁ h₁, ha'_lt i₂ h₂]
            exact ha_indep ⟨i₁.1, h₁⟩ ⟨i₂.1, h₂⟩ fun h ↦ hne (Fin.ext (Fin.mk.inj h))
          · rw [ha'_lt i₁ h₁, ha'_ge i₂ h₂]
            exact hy_nadj ⟨i₁.1, h₁⟩
        · by_cases h₂ : i₂.1 < r
          · rw [ha'_ge i₁ h₁, ha'_lt i₂ h₂]
            exact fun h ↦ hy_nadj ⟨i₂.1, h₂⟩ h.symm
          · exact False.elim (hne (Fin.ext (by omega)))
  obtain ⟨a, haK, hax, ha_notMem, ha_indep⟩ := hbuild (k + 1) le_rfl
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    have hjK : a j ∈ K j := by simpa using haK j
    exact ha_notMem i j hne_val (hij.symm ▸ hjK)
  have hclaw : ∃ (c : V) (f : Fin (k + 1) ↪ V),
      (∀ i, G.Adj c (f i)) ∧ (∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) := by
    refine ⟨x, ⟨a, ha_inj⟩, fun i ↦ ?_, fun i j hij ↦ ha_indep i j hij⟩
    exact (hKmax i).1 (hxK i) (haK i) (hax i).symm
  exact ((isInducedSubgraphFree_clawGraph_iff G (k + 1)).mp
    hfree.isInducedSubgraphFree_claw) hclaw

end SufficiencyLemmas

/-! ### Main characterization theorem and existential polynomial form -/

section MainTheorem

/-- **Main characterization theorem**: for `2 ≤ k` and `1 ≤ p`, any finite graph `G` with
minimum edge degree at least `thresholdPoly k p` belongs to `InLineGraphClass G k p` if and only
if `G` avoids all forbidden induced subgraphs in `forbiddenFamily p k`. -/
theorem inLineGraphClass_iff_hasNoForbiddenInduced_of_hasMinEdgeDegree
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k p : ℕ}
    (hk : 2 ≤ k) (hp : 1 ≤ p) (hdeg : HasMinEdgeDegree G (thresholdPoly k p)) :
    InLineGraphClass G k p ↔ HasNoForbiddenInduced p k G := by
  classical
  refine ⟨hasNoForbiddenInduced_of_inLineGraphClass hk hp, fun hfree ↦ ?_⟩
  rw [inLineGraphClass_iff_exists_cliqueCollection hp]
  let Kset : Finset (Finset V) :=
    @Finset.filter (Finset V) (fun K ↦ IsMaximalClique G K ∧ cliqueThreshold k p ≤ K.card)
      (Classical.decPred _) Finset.univ
  let eK : Kset ≃ Fin #Kset := Kset.equivFin
  let K : Fin #Kset → Finset V := fun i ↦ (eK.symm i).1
  refine ⟨#Kset, K, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (eK.symm i).2).2.1.1
  · intro u v huv
    obtain ⟨C, hCclique, huC, hvC, hCcard⟩ := exists_clique_ge_of_edge hk hp hfree hdeg huv
    obtain ⟨M, hCM, hMmax⟩ := exists_superset_isMaximalClique hCclique
    have hMcard : cliqueThreshold k p ≤ M.card := hCcard.trans (Finset.card_le_card hCM)
    have hMmem : M ∈ Kset :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ M, hMmax, hMcard⟩
    have hKM : K (eK ⟨M, hMmem⟩) = M := congrArg Subtype.val (eK.symm_apply_apply ⟨M, hMmem⟩)
    refine ⟨eK ⟨M, hMmem⟩, ?_, ?_⟩
    · rw [hKM]; exact hCM huC
    · rw [hKM]; exact hCM hvC
  · intro v
    have hcard_le : (Finset.univ.filter (fun i : Fin #Kset ↦ v ∈ K i)).card ≤
        #(Kset.filter (fun M ↦ v ∈ M)) := by
      refine Finset.card_le_card_of_injOn (fun i ↦ (eK.symm i).1) ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        exact Finset.mem_filter.mpr ⟨(eK.symm i).2, hi.2⟩
      · intro i _ j _ hij
        exact eK.symm.injective (Subtype.ext hij)
    convert hcard_le.trans (card_maximalCliques_containing_le hk hp hfree v)
  · intro i j hij
    have hne : K i ≠ K j := fun h ↦ hij (eK.symm.injective (Subtype.ext h))
    have hKi := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (eK.symm i).2
    have hKj := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (eK.symm j).2
    exact card_inter_maximalCliques_le hk hp hfree hKi.2.1 hKj.2.1 hne hKi.2.2 hKj.2.2

/-- Existential bivariate polynomial (`totalDegree ≤ 4`) and finite forbidden-family
characterization of `InLineGraphClass · k p` above the minimum edge-degree threshold. -/
theorem exists_thresholdPoly_deg_le_four_char :
    ∃ f : MvPolynomial (Fin 2) ℤ, f.totalDegree ≤ 4 ∧
      ∀ (k p : ℕ), 2 ≤ k → 1 ≤ p →
        ∃ (M : ℕ) (F : Finset (Σ n : Fin M, SimpleGraph (Fin n))),
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            HasMinEdgeDegree G (MvPolynomial.eval ![(k : ℤ), (p : ℤ)] f).toNat →
              (InLineGraphClass G k p ↔ ∀ H ∈ F, G.IsInducedSubgraphFree H.2) := by
  refine ⟨thresholdMvPoly, thresholdMvPoly_totalDegree_le_four, fun k p hk hp ↦ ?_⟩
  refine ⟨forbiddenMaxOrder p k + 1, forbiddenFamily p k, fun {V} _ G _ hdeg ↦ ?_⟩
  rw [eval_thresholdMvPoly (by omega : 1 ≤ k) hp, Int.toNat_natCast] at hdeg
  exact (inLineGraphClass_iff_hasNoForbiddenInduced_of_hasMinEdgeDegree hk hp hdeg).trans
    (hasNoForbiddenInduced_def p k G)

end MainTheorem

/-! ### Intended-domain non-vacuity witnesses -/

section Witnesses

/-- Positive intended-domain witness: at `(k, p) = (2, 1)` (`thresholdPoly 2 1 = 5`), the
complete graph `K_7` on `Fin 7` satisfies `HasMinEdgeDegree`, belongs to `InLineGraphClass · 2 1`,
and avoids all forbidden induced subgraphs in `forbiddenFamily 1 2`. -/
theorem witness_top_fin_seven_inLineGraphClass :
    InLineGraphClass (⊤ : SimpleGraph (Fin 7)) 2 1 ∧
      HasMinEdgeDegree (⊤ : SimpleGraph (Fin 7)) (thresholdPoly 2 1) ∧
      HasNoForbiddenInduced 1 2 (⊤ : SimpleGraph (Fin 7)) := by
  have hdeg : HasMinEdgeDegree (⊤ : SimpleGraph (Fin 7)) (thresholdPoly 2 1) := by
    rw [hasMinEdgeDegree_iff]
    intro x y hxy
    have hsub : (Finset.univ : Finset (Fin 7)) \ {x, y} ⊆
        (⊤ : SimpleGraph (Fin 7)).neighborFinset x ∩
          (⊤ : SimpleGraph (Fin 7)).neighborFinset y := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨_, hvn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (Ne.symm hvn.1),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (Ne.symm hvn.2)⟩
    have hcard_le := Finset.card_le_card hsub
    have hcard_sdiff : ((Finset.univ : Finset (Fin 7)) \ {x, y}).card = 5 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hxy,
        Finset.card_univ, Fintype.card_fin]
    have hthr : thresholdPoly 2 1 = 5 := by decide
    omega
  have hline : InLineGraphClass (⊤ : SimpleGraph (Fin 7)) 2 1 := by
    rw [inLineGraphClass_iff_exists_cliqueCollection (by decide : 1 ≤ 1)]
    refine ⟨1, fun _ ↦ Finset.univ, fun _ ↦ SimpleGraph.IsClique.top _,
      fun u v _ ↦ ⟨0, Finset.mem_univ u, Finset.mem_univ v⟩,
      fun _ ↦ by simp, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  have hfree : HasNoForbiddenInduced 1 2 (⊤ : SimpleGraph (Fin 7)) :=
    (inLineGraphClass_iff_hasNoForbiddenInduced_of_hasMinEdgeDegree
      (by decide) (by decide) hdeg).mp hline
  exact ⟨hline, hdeg, hfree⟩

/-- Negative intended-domain witness: removing one edge from `K_8` produces a graph satisfying
`HasMinEdgeDegree G (thresholdPoly 2 1)` (`= 5`) which contains an induced member of
`mathcal{F}_1(1, 2)` and therefore does not belong to `InLineGraphClass G 2 1`. -/
theorem witness_top_fin_eight_sub_edge :
    let G : SimpleGraph (Fin 8) :=
      (⊤ : SimpleGraph (Fin 8)) \ SimpleGraph.fromEdgeSet {s((0 : Fin 8), 1)}
    (∀ [DecidableRel G.Adj], HasMinEdgeDegree G (thresholdPoly 2 1)) ∧
      ¬ HasNoForbiddenInduced 1 2 G ∧
      ¬ InLineGraphClass G 2 1 := by
  classical
  intro G
  have hadj_iff : ∀ u v : Fin 8, G.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s((0 : Fin 8), 1) := by
    intro u v
    simp only [G, SimpleGraph.sdiff_adj, SimpleGraph.top_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, ne_eq, not_and, not_not]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun heq ↦ hne (h heq)⟩
    · rintro ⟨hne, hne01⟩
      exact ⟨hne, fun heq ↦ False.elim (hne01 heq)⟩
  have hdeg : ∀ [DecidableRel G.Adj], HasMinEdgeDegree G (thresholdPoly 2 1) := by
    intro _
    rw [hasMinEdgeDegree_iff]
    intro x y hxy
    rcases (hadj_iff x y).mp hxy with ⟨hxy_ne, hxy_01⟩
    let bad : Finset (Fin 8) :=
      if x = 0 ∨ y = 0 then {x, y, 1}
      else if x = 1 ∨ y = 1 then {x, y, 0}
      else {x, y}
    have hbad_le : bad.card ≤ 3 := by
      dsimp only [bad]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      · exact (Finset.card_insert_le _ _).trans (by simp)
    have hsub : Finset.univ \ bad ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
      intro v hv
      have hv_not : v ∉ bad := (Finset.mem_sdiff.mp hv).2
      have hbad_mem : ∀ z ∈ ({x, y} : Finset (Fin 8)), z ∈ bad := fun z hz ↦ by
        dsimp only [bad]
        split_ifs <;> simp at hz ⊢ <;> tauto
      have hvx : v ≠ x := fun h ↦ hv_not (h ▸ hbad_mem x (Finset.mem_insert_self _ _))
      have hvy : v ≠ y := fun h ↦ hv_not (h ▸ hbad_mem y (by simp))
      have hx_adj : G.Adj x v := by
        rw [hadj_iff]
        refine ⟨hvx.symm, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_not (by simp [bad])
        · exact hv_not (by dsimp only [bad]; split_ifs <;> simp_all)
      have hy_adj : G.Adj y v := by
        rw [hadj_iff]
        refine ⟨hvy.symm, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_not (by simp [bad])
        · exact hv_not (by dsimp only [bad]; split_ifs <;> simp_all)
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset x v).mpr hx_adj, (G.mem_neighborFinset y v).mpr hy_adj⟩
    have hcard_le := Finset.card_le_card hsub
    have hcard_sdiff : 5 ≤ (Finset.univ \ bad).card := by
      have hsub_u : bad ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub_u, Finset.card_univ, Fintype.card_fin]
      omega
    have hthr : thresholdPoly 2 1 = 5 := by decide
    omega
  have hnot_free : ¬ HasNoForbiddenInduced 1 2 G := by
    intro hfree
    let U : Finset (Fin 8) := Finset.univ.erase 7
    have hUcard : U.card = 1 * 2 ^ 2 + 3 := by decide
    have h0U : (0 : Fin 8) ∈ U := by decide
    have h1U : (1 : Fin 8) ∈ U := by decide
    have hF1 : IsF1Graph 1 2 (G.induce (U : Set (Fin 8))) := by
      refine ⟨by simpa [Fintype.card_coe] using hUcard, ⟨0, h0U⟩, ⟨1, h1U⟩,
        fun h ↦ absurd (Subtype.mk.inj h) (by decide), ?_, ?_⟩
      · change ¬ G.Adj 0 1
        rw [hadj_iff]
        exact fun h ↦ h.2 rfl
      · intro w hw0 hw1
        have hw0' : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
        have hw1' : w.1 ≠ 1 := fun h ↦ hw1 (Subtype.ext h)
        change G.Adj 0 w.1 ∧ G.Adj 1 w.1
        rw [hadj_iff, hadj_iff]
        refine ⟨⟨hw0'.symm, fun heq ↦ ?_⟩, ⟨hw1'.symm, fun heq ↦ ?_⟩⟩
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h01, _⟩
          · exact hw1' h
          · exact absurd h01 (by decide)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h10, _⟩ | ⟨_, h⟩
          · exact absurd h10 (by decide)
          · exact hw0' h
    exact ((SimpleGraph.isInducedSubgraphFree_iff _ _).mp
      (hfree.isInducedSubgraphFree_of_isF1Graph hF1)).false (SimpleGraph.Embedding.induce _)
  have hnot_line : ¬ InLineGraphClass G 2 1 := fun hline ↦
    hnot_free (hasNoForbiddenInduced_of_inLineGraphClass (by decide) (by decide) hline)
  exact ⟨hdeg, hnot_free, hnot_line⟩

end Witnesses

end

end Papers.arxiv_2104_14863
