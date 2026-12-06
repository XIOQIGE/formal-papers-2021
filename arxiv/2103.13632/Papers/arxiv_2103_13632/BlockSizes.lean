module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13632.ClassSizes
public import Papers.arxiv_2103_13632.MixedStructure
public import Papers.arxiv_2103_13632.Spectral
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Restricted Gain Graphs, Block Factorization, and Cactus Class Sizes

This module formalizes restricted gain graphs, block-product factorization of switching
equivalence
classes, and the cactus switching-class cardinality formula from Section 4 (`main.tex:525-551`) of
Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of
mixed graphs* (`arXiv:2103.13632`), under standard Lean axioms:

- **Restricted gain graphs and Remark 4.5** (`main.tex:525-529`): definition of restricted gain
  graphs $G^R$ over a finite gain set $R \subseteq \Gamma$ and fundamental-cycle characterization of
  switching equivalence.
- **Block-product Theorem 4.6** (`main.tex:531-540`): block-factorization identity
  $|[G^R]| = \prod_B |[G_B^R]|$ across the blocks of `G`.
- **Cactus class-size corollary** (`main.tex:542-551`): for any mixed cactus graph $G^\phi$,
  $|[G^\phi]| = 3^{|S|} \prod_{C \in \mathcal{C}(G)} \alpha_{\zeta(C)}(|C|)$.

## Main declarations

- `Papers.arxiv_2103_13632.RestrictedGainGraph`,
  `Papers.arxiv_2103_13632.RestrictedGainGraph.isSwitchingEquiv_iff_forall_fundamentalCycle`,
  `Papers.arxiv_2103_13632.RestrictedGainGraph.card_switchingClass_eq_prod_blocks`:
  restricted gain graphs $G^R$ and the block-product formula $|[G^R]| = \prod_B |[G_B^R]|$.
- `Papers.arxiv_2103_13632.allCycles`, `Papers.arxiv_2103_13632.mixedCycleAlpha`,
  `Papers.arxiv_2103_13632.MixedGraph.card_switchingClass_of_isCactus`: switching class size
  formula for mixed cactus graphs.

## Source correspondence

- Restricted gain graphs & Remark 4.5 (`main.tex:525-529`):
  `RestrictedGainGraph`, `RestrictedGainGraph.isSwitchingEquiv_iff_forall_fundamentalCycle`.
- Theorem 4.6 (`main.tex:531-540`):
  `RestrictedGainGraph.card_switchingClass_eq_prod_blocks`.
- Cactus corollary (`main.tex:542-551`):
  `MixedGraph.card_switchingClass_of_isCactus`.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix
open scoped Finset

section RestrictedGainGraphsAndBlocks

/-- A *restricted gain graph* $G^R$ over gain subgroup `Γ : Subgroup Circle`, finite edge-gain set
`R : Finset ℂ`, and underlying simple graph `G : SimpleGraph V`. -/
@[ext]
structure RestrictedGainGraph (Γ : Subgroup Circle) (R : Finset ℂ) {V : Type*}
    (G : SimpleGraph V) where
  /-- Underlying Hermitian gain matrix in `ℋ_V(Γ)`. -/
  matrix : Matrix V V ℂ
  /-- Membership of `matrix` in `InHermitianGainSet Γ`. -/
  inHermitianGainSet : InHermitianGainSet Γ matrix
  /-- The graph of `matrix` equals `G`. -/
  matrixGraph_eq : matrixGraph matrix = G
  /-- Every adjacent pair `(u, v)` in `G` has gain `matrix u v ∈ R`. -/
  entry_mem : ∀ u v, G.Adj u v → matrix u v ∈ R

namespace RestrictedGainGraph

variable {Γ : Subgroup Circle} {R : Finset ℂ} {V : Type*} {G : SimpleGraph V}

/-- Two restricted gain graphs on `G` are switching equivalent if their matrices are switching
equivalent over `Γ`. -/
@[expose] def IsSwitchingEquiv [Fintype V] [DecidableEq V]
    (X Y : RestrictedGainGraph Γ R G) : Prop :=
  Papers.arxiv_2103_13632.IsSwitchingEquiv Γ X.matrix Y.matrix

@[simp, grind =]
theorem isSwitchingEquiv_iff [Fintype V] [DecidableEq V]
    {X Y : RestrictedGainGraph Γ R G} :
    X.IsSwitchingEquiv Y ↔ Papers.arxiv_2103_13632.IsSwitchingEquiv Γ X.matrix Y.matrix := Iff.rfl

/-- The switching equivalence class `[G^R]` inside `RestrictedGainGraph Γ R G`. -/
@[expose] def switchingClass [Fintype V] [DecidableEq V]
    (X : RestrictedGainGraph Γ R G) : Set (RestrictedGainGraph Γ R G) :=
  {Y | X.IsSwitchingEquiv Y}

@[simp, grind =]
theorem mem_switchingClass_iff [Fintype V] [DecidableEq V]
    {X Y : RestrictedGainGraph Γ R G} :
    Y ∈ X.switchingClass ↔ X.IsSwitchingEquiv Y := Iff.rfl

/-- Finiteness of `RestrictedGainGraph Γ R G` on any finite vertex type. -/
noncomputable instance instFiniteRestrictedGainGraph [Finite V] :
    Finite (RestrictedGainGraph Γ R G) := by
  cases nonempty_fintype V
  classical
  let S : Finset ℂ := insert 0 R
  let f : RestrictedGainGraph Γ R G → (V × V → S) := fun X p ↦
    ⟨X.matrix p.1 p.2, by
      by_cases h : G.Adj p.1 p.2
      · exact Finset.mem_insert_of_mem (X.entry_mem p.1 p.2 h)
      · have h0 : X.matrix p.1 p.2 = 0 := by
          by_contra hne
          exact h (X.matrixGraph_eq ▸ X.inHermitianGainSet.matrixGraph_adj_iff.mpr hne)
        exact h0 ▸ Finset.mem_insert_self 0 R⟩
  refine Finite.of_injective f fun X Y hXY ↦ ?_
  ext u v
  exact congrArg Subtype.val (congrFun hXY (u, v))

/-- **Fundamental-cycle characterization of switching equivalence on restricted gain graphs**:
two restricted gain graphs with the same underlying graph and gain set are switching equivalent if
and only if they assign the same gain to every cycle in a fundamental cycle basis of `G`. -/
theorem isSwitchingEquiv_iff_forall_fundamentalCycle [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} (X Y : RestrictedGainGraph Γ R G) (hF : IsMaximalForest G F) :
    X.IsSwitchingEquiv Y ↔
      ∀ u v (huv : G.Adj u v) (hnf : ¬ F.Adj u v),
        walkGain X.matrix (fundamentalCycleOfForest hF huv hnf) =
          walkGain Y.matrix (fundamentalCycleOfForest hF huv hnf) :=
  Papers.arxiv_2103_13632.isSwitchingEquiv_iff_forall_fundamentalCycle
    X.inHermitianGainSet Y.inHermitianGainSet X.matrixGraph_eq Y.matrixGraph_eq hF

/-- Cycle characterization of switching equivalence on restricted gain graphs. -/
theorem isSwitchingEquiv_iff_forall_cycle [Fintype V] [DecidableEq V]
    (X Y : RestrictedGainGraph Γ R G) :
    X.IsSwitchingEquiv Y ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → walkGain X.matrix c = walkGain Y.matrix c :=
  Papers.arxiv_2103_13632.isSwitchingEquiv_iff_forall_cycle
    X.inHermitianGainSet Y.inHermitianGainSet X.matrixGraph_eq Y.matrixGraph_eq

/-- Restriction of a restricted gain graph `X : RestrictedGainGraph Γ R G` to an induced subgraph
`G.induce B`. -/
def restrictInduce (X : RestrictedGainGraph Γ R G) (B : Set V) :
    RestrictedGainGraph Γ R (G.induce B) :=
  let A : Matrix B B ℂ := X.matrix.submatrix Subtype.val Subtype.val
  have hIn : InHermitianGainSet Γ A :=
    inHermitianGainSet_iff.mpr
      ⟨Matrix.ext fun u v ↦ by
          simp [A, Matrix.conjTranspose_apply, X.inHermitianGainSet.isHermitian.apply],
        fun v ↦ X.inHermitianGainSet.diag_eq_zero v.1,
        fun u v ↦ X.inHermitianGainSet.entry_eq_zero_or_mem u.1 v.1⟩
  { matrix := A
    inHermitianGainSet := hIn
    matrixGraph_eq := by
      ext u v
      refine hIn.matrixGraph_adj_iff.trans ?_
      change X.matrix u.1 v.1 ≠ 0 ↔ G.Adj u.1 v.1
      rw [← X.inHermitianGainSet.matrixGraph_adj_iff (u := u.1) (v := v.1), X.matrixGraph_eq]
    entry_mem := fun u v huv ↦ X.entry_mem u.1 v.1 huv }

end RestrictedGainGraph

/-- Canonical equivalence between `MixedGraph G` and
`RestrictedGainGraph fourthRootsSubgroup mixedGainFinset G`. -/
noncomputable def MixedGraph.equivRestrictedGainGraph {V : Type*} (G : SimpleGraph V) :
    MixedGraph G ≃ RestrictedGainGraph fourthRootsSubgroup mixedGainFinset G where
  toFun M := ⟨M.hermitianMatrix, M.hermitianMatrix_inHermitianGainSet,
    M.matrixGraph_hermitianMatrix, fun _ _ h ↦ M.hermitianMatrix_apply_mem_mixedGainFinset h⟩
  invFun X := MixedGraph.ofHermitianMatrix X.inHermitianGainSet X.matrixGraph_eq X.entry_mem
  left_inv _ := MixedGraph.hermitianMatrix_injective
    (MixedGraph.hermitianMatrix_ofHermitianMatrix _ _ _)
  right_inv _ := RestrictedGainGraph.ext
    (MixedGraph.hermitianMatrix_ofHermitianMatrix _ _ _)

/-- Switching-class equivalence between `MixedGraph` and `RestrictedGainGraph`. -/
noncomputable def MixedGraph.switchingClassEquivRestricted {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : MixedGraph G) :
    M.switchingClass ≃ (MixedGraph.equivRestrictedGainGraph G M).switchingClass where
  toFun N := ⟨MixedGraph.equivRestrictedGainGraph G N.1, N.2⟩
  invFun Y := ⟨(MixedGraph.equivRestrictedGainGraph G).symm Y.1, by
    change Papers.arxiv_2103_13632.IsSwitchingEquiv fourthRootsSubgroup M.hermitianMatrix
      (MixedGraph.ofHermitianMatrix Y.1.inHermitianGainSet Y.1.matrixGraph_eq
        Y.1.entry_mem).hermitianMatrix
    rw [MixedGraph.hermitianMatrix_ofHermitianMatrix]
    exact Y.2⟩
  left_inv N := Subtype.ext ((MixedGraph.equivRestrictedGainGraph G).left_inv N.1)
  right_inv Y := Subtype.ext ((MixedGraph.equivRestrictedGainGraph G).right_inv Y.1)

/-- The finite set of all blocks (as `Finset V`) of a finite simple graph `G`. -/
noncomputable def blocksFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  @Finset.filter _ (fun B : Finset V ↦ G.IsBlock (B : Set V)) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_blocksFinset_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : Finset V} :
    B ∈ blocksFinset G ↔ G.IsBlock (B : Set V) := by
  classical simp [blocksFinset]

private lemma exists_isBlock_superset_of_isCycle {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ B, G.IsBlock B ∧ {z | z ∈ c.support} ⊆ B := by
  cases hc_eq : c with
  | nil => exact (hc.ne_nil hc_eq).elim
  | @cons _ b _ hab p =>
    have hc' : (Walk.cons hab p).IsCycle := hc_eq ▸ hc
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p hab).mp hc').1
    have hset : ({u, b} : Set V) ∪ {y | y ∈ p.support} = {z | z ∈ (Walk.cons hab p).support} := by
      ext z
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl fun hzb ↦ Or.inr (hzb ▸ p.start_mem_support))
        Or.inr, fun h ↦ h.elim (fun hzu ↦ Or.inl (Or.inl hzu)) Or.inr⟩
    have hconn : (G.induce ({z | z ∈ (Walk.cons hab p).support})).Connected :=
      (Walk.cons hab p).connected_induce_support
    have hcut : ∀ x, ¬ (G.induce ({z | z ∈ (Walk.cons hab p).support})).IsCutVertex x := by
      rw [← hset]
      exact hp.not_isCutVertex_induce_union_support
        (G.induce_pair_connected_of_adj hab) (G.not_isCutVertex_induce_pair u b)
        (by simp) (by simp)
    obtain ⟨B, hB, hsub⟩ := G.exists_isBlock_superset hconn hcut
    exact ⟨B, hB, by simpa [hc_eq] using hsub⟩

private lemma walkGain_induce {V : Type*} {G : SimpleGraph V} {B : Set V}
    (A : Matrix V V ℂ) {x y : B} (w : (G.induce B).Walk x y) :
    walkGain (A.submatrix Subtype.val Subtype.val) w =
      walkGain A (w.map (SimpleGraph.Embedding.induce B).toHom) := by
  induction w with
  | nil => rfl
  | cons _ _ ih =>
    rw [Walk.map_cons, walkGain_cons, walkGain_cons, Matrix.submatrix_apply, ih]
    rfl

/-- **Block-product theorem for restricted gain graphs**: if `B` ranges over the blocks of a
finite simple graph `G`, then for any restricted gain graph `X : RestrictedGainGraph Γ R G`,
`Nat.card X.switchingClass = ∏ B ∈ blocksFinset G, Nat.card (X.restrictInduce ↑B).switchingClass`.
-/
theorem RestrictedGainGraph.card_switchingClass_eq_prod_blocks
    {Γ : Subgroup Circle} {R : Finset ℂ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (X : RestrictedGainGraph Γ R G) :
    Nat.card X.switchingClass =
      ∏ B ∈ blocksFinset G, Nat.card (X.restrictInduce (B : Set V)).switchingClass := by
  classical
  let BType := blocksFinset G
  have huniq : ∀ {u v : V}, G.Adj u v →
      ∃! b : BType, u ∈ (b.1 : Set V) ∧ v ∈ (b.1 : Set V) := by
    intro u v huv
    obtain ⟨B, ⟨hB, huvB⟩, hun⟩ := huv.existsUnique_isBlock_superset_pair
    refine ⟨⟨B.toFinset, mem_blocksFinset_iff.mpr (by simpa using hB)⟩,
      ⟨by simpa using huvB (by simp), by simpa using huvB (by simp)⟩, ?_⟩
    rintro ⟨C, hC⟩ ⟨huC, hvC⟩
    have hCB : (C : Set V) = B := hun (C : Set V) ⟨mem_blocksFinset_iff.mp hC, fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact huC
      · exact Set.mem_singleton_iff.mp hx' ▸ hvC⟩
    exact Subtype.ext (by ext x; simp [← hCB])
  let glue : (∀ b : BType, RestrictedGainGraph Γ R (G.induce (b.1 : Set V))) →
      RestrictedGainGraph Γ R G := fun fam ↦
    let A : Matrix V V ℂ := Matrix.of fun u v ↦
      if h : G.Adj u v then
        let b := (huniq h).choose
        have hu : u ∈ (b.1 : Set V) := (huniq h).choose_spec.1.1
        have hv : v ∈ (b.1 : Set V) := (huniq h).choose_spec.1.2
        (fam b).matrix ⟨u, hu⟩ ⟨v, hv⟩
      else 0
    have hA_eval : ∀ {u v : V} (h : G.Adj u v) (b : BType)
        (hu : u ∈ (b.1 : Set V)) (hv : v ∈ (b.1 : Set V)),
        A u v = (fam b).matrix ⟨u, hu⟩ ⟨v, hv⟩ := fun {u v} h b hu hv ↦ by
      have hbeq : b = (huniq h).choose := (huniq h).choose_spec.2 b ⟨hu, hv⟩
      subst hbeq
      simp [A, h]
    have hA_herm : A.IsHermitian := by
      ext u v
      rw [Matrix.conjTranspose_apply]
      by_cases h : G.Adj u v
      · obtain ⟨b, ⟨hu, hv⟩, -⟩ := huniq h
        rw [hA_eval h.symm b hv hu, hA_eval h b hu hv]
        exact (fam b).inHermitianGainSet.isHermitian.apply ⟨u, hu⟩ ⟨v, hv⟩
      · have hs : ¬ G.Adj v u := fun hs ↦ h hs.symm
        simp [A, h, hs]
    have hA_in : InHermitianGainSet Γ A := by
      refine inHermitianGainSet_iff.mpr ⟨hA_herm, fun v ↦ by simp [A], fun u v ↦ ?_⟩
      by_cases h : G.Adj u v
      · obtain ⟨b, ⟨hu, hv⟩, -⟩ := huniq h
        rw [hA_eval h b hu hv]
        exact (fam b).inHermitianGainSet.entry_eq_zero_or_mem ⟨u, hu⟩ ⟨v, hv⟩
      · exact Or.inl (by simp [A, h])
    have hA_graph : matrixGraph A = G := by
      ext u v
      rw [hA_in.matrixGraph_adj_iff]
      by_cases h : G.Adj u v
      · obtain ⟨b, ⟨hu, hv⟩, -⟩ := huniq h
        rw [hA_eval h b hu hv]
        have hadjB : (G.induce (b.1 : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := h
        rw [← (fam b).matrixGraph_eq, (fam b).inHermitianGainSet.matrixGraph_adj_iff] at hadjB
        exact ⟨fun _ ↦ h, fun _ ↦ hadjB⟩
      · simp [A, h]
    ⟨A, hA_in, hA_graph, fun u v h ↦ by
      obtain ⟨b, ⟨hu, hv⟩, -⟩ := huniq h
      rw [hA_eval h b hu hv]
      exact (fam b).entry_mem ⟨u, hu⟩ ⟨v, hv⟩ h⟩
  have hglue_restrict : ∀ fam (b : BType), (glue fam).restrictInduce (b.1 : Set V) = fam b :=
    fun fam b ↦ by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      change (glue fam).matrix u v = (fam b).matrix ⟨u, hu⟩ ⟨v, hv⟩
      by_cases h : G.Adj u v
      · have hbeq : b = (huniq h).choose := (huniq h).choose_spec.2 b ⟨hu, hv⟩
        subst hbeq
        dsimp only [glue]
        rw [Matrix.of_apply, dite_eq_left h]
      · have h0 : (fam b).matrix ⟨u, hu⟩ ⟨v, hv⟩ = 0 := by
          by_contra hne
          have hadjB := (fam b).matrixGraph_eq ▸
            (fam b).inHermitianGainSet.matrixGraph_adj_iff.mpr hne
          exact h hadjB
        dsimp only [glue]
        rw [Matrix.of_apply, dite_eq_right h, h0]
  have hrestrict_glue : ∀ Y : RestrictedGainGraph Γ R G,
      glue (fun b ↦ Y.restrictInduce (b.1 : Set V)) = Y := fun Y ↦ by
    ext u v
    by_cases h : G.Adj u v
    · dsimp only [glue, RestrictedGainGraph.restrictInduce]
      rw [Matrix.of_apply, dite_eq_left h, Matrix.submatrix_apply]
    · have h0 : Y.matrix u v = 0 := by
        by_contra hne
        exact h (Y.matrixGraph_eq ▸ Y.inHermitianGainSet.matrixGraph_adj_iff.mpr hne)
      dsimp only [glue]
      rw [Matrix.of_apply, dite_eq_right h, h0]
  have hsw_iff : ∀ Y : RestrictedGainGraph Γ R G,
      X.IsSwitchingEquiv Y ↔
        ∀ b : BType,
          (X.restrictInduce (b.1 : Set V)).IsSwitchingEquiv (Y.restrictInduce (b.1 : Set V)) := by
    intro Y
    rw [X.isSwitchingEquiv_iff_forall_cycle Y]
    constructor
    · intro hall b
      rw [(X.restrictInduce (b.1 : Set V)).isSwitchingEquiv_iff_forall_cycle
        (Y.restrictInduce (b.1 : Set V))]
      intro x c hc
      rw [RestrictedGainGraph.restrictInduce, RestrictedGainGraph.restrictInduce,
        walkGain_induce, walkGain_induce]
      exact hall x.1 (c.map (SimpleGraph.Embedding.induce (b.1 : Set V)).toHom)
        (hc.map Subtype.val_injective)
    · intro hblocks u c hc
      obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset_of_isCycle hc
      let b : BType := ⟨B.toFinset, mem_blocksFinset_iff.mpr (by simpa using hB)⟩
      have hsub' : ∀ z ∈ c.support, z ∈ (b.1 : Set V) := fun z hz ↦ by
        simpa [b] using hsub hz
      let cB : (G.induce (b.1 : Set V)).Walk
          ⟨u, hsub' u c.start_mem_support⟩ ⟨u, hsub' u c.start_mem_support⟩ :=
        c.induce (b.1 : Set V) hsub'
      have hmap_gen : ∀ {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ (b.1 : Set V)),
          (p.induce (b.1 : Set V) hp).map (SimpleGraph.Embedding.induce (b.1 : Set V)).toHom = p :=
        fun p hp ↦ by
          induction p with
          | nil => rfl
          | cons _ _ ih => simp [Walk.induce, ih]
      have hmap : cB.map (SimpleGraph.Embedding.induce (b.1 : Set V)).toHom = c :=
        hmap_gen c hsub'
      have hcB : cB.IsCycle := by
        rw [Walk.isCycle_def] at hc ⊢
        refine ⟨⟨?_⟩, fun hnil ↦ hc.2.1 (by rw [← hmap, hnil]; rfl), ?_⟩
        · have he : (cB.map (SimpleGraph.Embedding.induce (b.1 : Set V)).toHom).edges.Nodup :=
            hmap.symm ▸ hc.1.1
          rw [Walk.edges_map] at he
          exact he.of_map _
        · have hs :
              (cB.map (SimpleGraph.Embedding.induce (b.1 : Set V)).toHom).support.tail.Nodup :=
            hmap.symm ▸ hc.2.2
          rw [Walk.support_map, ← List.map_tail] at hs
          exact hs.of_map _
      have hb_eq := ((X.restrictInduce (b.1 : Set V)).isSwitchingEquiv_iff_forall_cycle
        (Y.restrictInduce (b.1 : Set V))).mp (hblocks b)
        ⟨u, hsub' u c.start_mem_support⟩ cB hcB
      rw [RestrictedGainGraph.restrictInduce, RestrictedGainGraph.restrictInduce,
        walkGain_induce, walkGain_induce, hmap] at hb_eq
      exact hb_eq
  let eClass : X.switchingClass ≃
      ∀ b : BType, (X.restrictInduce (b.1 : Set V)).switchingClass :=
    { toFun := fun Y b ↦ ⟨Y.1.restrictInduce (b.1 : Set V), (hsw_iff Y.1).mp Y.2 b⟩
      invFun := fun fam ↦ ⟨glue (fun b ↦ (fam b).1), (hsw_iff _).mpr fun b ↦ by
        rw [hglue_restrict (fun b ↦ (fam b).1) b]
        exact (fam b).2⟩
      left_inv := fun Y ↦ Subtype.ext (hrestrict_glue Y.1)
      right_inv := fun fam ↦ funext fun b ↦ Subtype.ext (hglue_restrict (fun b ↦ (fam b).1) b) }
  rw [Nat.card_congr eClass, Nat.card_pi, ← Finset.prod_coe_sort (blocksFinset G)]

end RestrictedGainGraphsAndBlocks

section CactusClassSizeCorollary

open scoped Fin.CommRing

variable {V : Type*}

/-- The finite set $\mathcal{C}(G)$ of all undirected cycles `s(c, c⁻¹)` in `G`. -/
@[expose] noncomputable def allCycles [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Sym2 (Equiv.Perm V)) :=
  (@Finset.filter _ (IsGraphDicycle G) (Classical.decPred _) Finset.univ).image (fun c ↦ s(c, c⁻¹))

theorem allCycles_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    allCycles G = (@Finset.filter _ (IsGraphDicycle G) (Classical.decPred _) Finset.univ).image
      (fun c ↦ s(c, c⁻¹)) := rfl

@[simp, grind =]
theorem mem_allCycles_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : Sym2 (Equiv.Perm V)} : C ∈ allCycles G ↔ ∃ c, IsGraphDicycle G c ∧ C = s(c, c⁻¹) := by
  classical
  simp only [allCycles_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨c, hc, hEq⟩ ↦ ⟨c, hc, hEq.symm⟩, fun ⟨c, hc, hEq⟩ ↦ ⟨c, hc, hEq.symm⟩⟩

/-- Orientation-invariant cycle factor $\alpha_{\zeta_{G^\phi}(C)}(|C|)$ on an undirected cycle
`C : Sym2 (Equiv.Perm V)`. -/
@[expose] noncomputable def mixedCycleAlpha [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : MixedGraph G) (C : Sym2 (Equiv.Perm V)) : ℕ := by
  classical
  exact if h : ∃ c, IsGraphDicycle G c ∧ C = s(c, c⁻¹) then
    alphaCount #h.choose.support (dicycleGain M.hermitianMatrix h.choose) else 0

theorem mixedCycleAlpha_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : MixedGraph G) (C : Sym2 (Equiv.Perm V)) :
    mixedCycleAlpha M C = by
      classical
      exact if h : ∃ c, IsGraphDicycle G c ∧ C = s(c, c⁻¹) then
        alphaCount #h.choose.support (dicycleGain M.hermitianMatrix h.choose) else 0 := by
  classical exact Eq.refl (mixedCycleAlpha M C)

theorem mixedCycleAlpha_pair_inv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : MixedGraph G) {c : Equiv.Perm V} (hc : IsGraphDicycle G c) :
    mixedCycleAlpha M s(c, c⁻¹) = alphaCount #c.support (dicycleGain M.hermitianMatrix c) := by
  classical
  have hex : ∃ c', IsGraphDicycle G c' ∧ s(c, c⁻¹) = s(c', c'⁻¹) := ⟨c, hc, rfl⟩
  change (if h : ∃ c', IsGraphDicycle G c' ∧ s(c, c⁻¹) = s(c', c'⁻¹) then
      alphaCount #h.choose.support (dicycleGain M.hermitianMatrix h.choose) else 0) = _
  rw [dite_eq_left hex]
  rcases Sym2.eq_iff.mp hex.choose_spec.2 with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [← h1]
  · have hinv : hex.choose = c⁻¹ := inv_eq_iff_eq_inv.mp h1.symm
    rw [hinv, Equiv.Perm.support_inv, dicycleGain_inv_of_isHermitian M.hermitianMatrix_isHermitian,
      alphaCount_conj]

private def MixedGraph.restrictInduce {G : SimpleGraph V} (M : MixedGraph G) (B : Set V) :
    MixedGraph (G.induce B) where
  edgeSet := {p | M.rel p.1.1 p.2.1}
  underlying_iff' u v := M.underlying_iff u.1 v.1

private lemma MixedGraph.hermitianMatrix_restrictInduce {G : SimpleGraph V}
    (M : MixedGraph G) (B : Set V) :
    (M.restrictInduce B).hermitianMatrix = M.hermitianMatrix.submatrix Subtype.val Subtype.val := by
  ext u v; rw [Matrix.submatrix_apply]
  by_cases h1 : M.rel u.1 v.1 <;> by_cases h2 : M.rel v.1 u.1
  · rw [hermitianMatrix_apply_of_both (M := M.restrictInduce B) h1 h2,
      hermitianMatrix_apply_of_both h1 h2]
  · rw [hermitianMatrix_apply_of_fwd (M := M.restrictInduce B) h1 h2,
      hermitianMatrix_apply_of_fwd h1 h2]
  · rw [hermitianMatrix_apply_of_bwd (M := M.restrictInduce B) h1 h2,
      hermitianMatrix_apply_of_bwd h1 h2]
  · have hnG : ¬ G.Adj u.1 v.1 := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
    have hnB : ¬ (G.induce B).Adj u v := hnG
    rw [hermitianMatrix_apply_of_not_adj (M := M.restrictInduce B) hnB,
      hermitianMatrix_apply_of_not_adj hnG]

private def MixedGraph.mapIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (M : MixedGraph G) : MixedGraph H where
  edgeSet := {p | M.rel (φ.symm p.1) (φ.symm p.2)}
  underlying_iff' _ _ := (M.underlying_iff _ _).trans φ.symm.map_rel_iff

private lemma MixedGraph.mapIso_rel {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (M : MixedGraph G) (u v : W) :
    (M.mapIso φ).rel u v ↔ M.rel (φ.symm u) (φ.symm v) :=
  Iff.rfl

private lemma MixedGraph.hermitianMatrix_mapIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (M : MixedGraph G) (u v : W) :
    (M.mapIso φ).hermitianMatrix u v = M.hermitianMatrix (φ.symm u) (φ.symm v) := by
  by_cases h1 : M.rel (φ.symm u) (φ.symm v) <;> by_cases h2 : M.rel (φ.symm v) (φ.symm u)
  · rw [hermitianMatrix_apply_of_both (M := M.mapIso φ) h1 h2,
      hermitianMatrix_apply_of_both h1 h2]
  · rw [hermitianMatrix_apply_of_fwd (M := M.mapIso φ) h1 h2,
      hermitianMatrix_apply_of_fwd h1 h2]
  · rw [hermitianMatrix_apply_of_bwd (M := M.mapIso φ) h1 h2,
      hermitianMatrix_apply_of_bwd h1 h2]
  · have hnG : ¬ G.Adj (φ.symm u) (φ.symm v) := by
      rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
    have hnH : ¬ H.Adj u v := fun h ↦ hnG (φ.symm.map_rel_iff.mpr h)
    rw [hermitianMatrix_apply_of_not_adj (M := M.mapIso φ) hnH,
      hermitianMatrix_apply_of_not_adj hnG]

private lemma MixedGraph.card_switchingClass_mapIso {W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (M : MixedGraph G) :
    Nat.card (M.mapIso φ).switchingClass = Nat.card M.switchingClass := by
  have hsw : ∀ N : MixedGraph G,
      (M.mapIso φ).IsSwitchingEquiv (N.mapIso φ) ↔ M.IsSwitchingEquiv N := fun N ↦ by
    simp only [MixedGraph.isSwitchingEquiv_iff, isSwitchingEquiv_iff_entrywise]
    refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨fun u ↦ θ (φ u), fun u v ↦ ?_⟩,
      fun ⟨θ, hθ⟩ ↦ ⟨fun u ↦ θ (φ.symm u), fun u v ↦ ?_⟩⟩
    · have h := hθ (φ u) (φ v); simpa [hermitianMatrix_mapIso] using h
    · simpa [hermitianMatrix_mapIso] using hθ (φ.symm u) (φ.symm v)
  refine Nat.card_congr
    { toFun := fun Y ↦ ⟨Y.1.mapIso φ.symm, by
        have hmap_inv : (Y.1.mapIso φ.symm).mapIso φ = Y.1 := by
          ext u v; simp [MixedGraph.mapIso_rel]
        have hY : (M.mapIso φ).IsSwitchingEquiv ((Y.1.mapIso φ.symm).mapIso φ) := by
          rw [hmap_inv]; exact Y.2
        exact (hsw _).mp hY⟩
      invFun := fun N ↦ ⟨N.1.mapIso φ, (hsw N.1).mpr N.2⟩
      left_inv := fun Y ↦ Subtype.ext (by ext u v; simp [MixedGraph.mapIso_rel])
      right_inv := fun N ↦ Subtype.ext (by ext u v; simp [MixedGraph.mapIso_rel]) }

private lemma isGraphDicycle_cycleGraph_eq {n : ℕ} [NeZero n]
    {c : Equiv.Perm (Fin n)} (hc : IsGraphDicycle (cycleGraph n) c) :
    c = Equiv.addRight 1 ∨ c = (Equiv.addRight 1)⁻¹ := by
  have hfwd : ∀ {d : Equiv.Perm (Fin n)}, IsGraphDicycle (cycleGraph n) d →
      ∀ {u : Fin n}, u ∈ d.support → d u = u + 1 → d = Equiv.addRight 1 := by
    intro d hd u hu hdu
    have hiter : ∀ k : ℕ, u + (k : Fin n) ∈ d.support ∧
        d (u + (k : Fin n)) = u + (k : Fin n) + 1 := fun k ↦ by
      induction k with
      | zero => rw [Nat.cast_zero, add_zero]; exact ⟨hu, hdu⟩
      | succ k ih =>
        have hcast : u + ((k + 1 : ℕ) : Fin n) = u + (k : Fin n) + 1 := by push_cast; ring
        rw [hcast]
        have hmem : u + (k : Fin n) + 1 ∈ d.support := by
          rw [← ih.2]; exact Equiv.Perm.apply_mem_support.mpr ih.1
        refine ⟨hmem, ?_⟩
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hd.adj_apply hmem) with h1 | h2
        · exact h1
        · exfalso
          have hdd : d (d (u + (k : Fin n))) = u + (k : Fin n) := by
            rw [ih.2]; exact add_right_cancel h2.symm
          exact hd.apply_apply_ne_self ih.1 hdd
    ext x
    have hx : x = u + ((x - u).1 : Fin n) := by simp
    have hstep := (hiter (x - u).1).2
    rw [← hx] at hstep; exact congrArg Fin.val hstep
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by linarith [hc.three_le_card_support] : 0 < #c.support)
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (hc.adj_apply hu) with h1 | h2
  · exact Or.inl (hfwd hc hu h1)
  · right
    have hcu_mem : c u ∈ c⁻¹.support := by
      rw [Equiv.Perm.support_inv]; exact Equiv.Perm.apply_mem_support.mpr hu
    have hcu_eq : c⁻¹ (c u) = c u + 1 := by
      change c.symm (c u) = c u + 1; rw [c.symm_apply_apply u]; exact h2
    exact inv_eq_iff_eq_inv.mp (hfwd hc.inv hcu_mem hcu_eq)

private lemma isGraphDicycle_addRight_cycleGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    IsGraphDicycle (cycleGraph n) (Equiv.addRight (1 : Fin n)) := by
  let r : Equiv.Perm (Fin n) := Equiv.addRight 1
  have h1ne : (1 : Fin n) ≠ 0 := Fin.ne_of_val_ne (by
    change 1 % n ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.one_ne_zero)
  have hne : ∀ x : Fin n, r x ≠ x := fun x hx ↦
    h1ne (add_left_cancel (a := x) (by simpa [r] using hx.symm))
  have hsupp : r.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ Equiv.Perm.mem_support.mpr (hne x)
  have hr_pow : ∀ (k : ℕ) (x : Fin n), (r ^ k) x = x + (k : Fin n) := fun k x ↦ by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (x + (k : Fin n)) + 1 = x + ((k + 1 : ℕ) : Fin n)
      push_cast; ring
  have hcyc : r.IsCycle := ⟨0, hne 0, fun y _ ↦ ⟨(y.1 : ℤ), by simp [hr_pow]⟩⟩
  exact ⟨hcyc, by rw [hsupp, Finset.card_fin]; exact hn,
    fun u _ ↦ TauCeti.cycleGraph_adj_add_one hn u⟩

private lemma card_switchingClass_subsingleton_block [DecidableEq V]
    {G : SimpleGraph V} (M : MixedGraph G) {B : Finset V} (hsub : (B : Set V).Subsingleton) :
    Nat.card (M.restrictInduce (B : Set V)).switchingClass = 1 := by
  classical
  let _ : Subsingleton (B : Set V) := hsub.coe_sort
  let GB := G.induce (B : Set V)
  have hacyc : GB.IsAcyclic := fun u c hc ↦ by
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ huv _ => exact huv.ne (Subsingleton.elim u v)
  have hempty : bridgeFinset GB = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨heE, -⟩ := mem_bridgeFinset_iff.mp he
    induction e using Sym2.ind with
    | _ x y => exact (GB.mem_edgeSet.mp heE).ne (Subsingleton.elim x y)
  rw [MixedGraph.card_switchingClass_eq_three_pow_of_isAcyclic hacyc, hempty, Finset.card_empty,
    pow_zero]

private lemma card_switchingClass_edge_block [DecidableEq V]
    {G : SimpleGraph V} (M : MixedGraph G) {B : Finset V} (hEB : G.IsEdgeBlock (B : Set V)) :
    Nat.card (M.restrictInduce (B : Set V)).switchingClass = 3 := by
  classical
  obtain ⟨_, ⟨φ⟩⟩ := SimpleGraph.isEdgeBlock_iff_nonempty_iso_completeGraph_two.mp hEB
  rw [← MixedGraph.card_switchingClass_mapIso φ (M.restrictInduce (B : Set V))]
  have hacyc2 : (completeGraph (Fin 2)).IsAcyclic := fun u c hc ↦ by
    have h3 := hc.three_le_length
    have hsupp_len : c.support.length = c.length + 1 := Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by rw [List.length_tail]; omega
    have hle2 : c.support.tail.length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup hc.support_nodup]
      exact (Finset.card_le_univ _).trans (by simp)
    omega
  have hcard_br2 : #(bridgeFinset (completeGraph (Fin 2))) = 1 := by
    have h01_adj : (completeGraph (Fin 2)).Adj 0 1 := by decide
    have h01_br : (completeGraph (Fin 2)).IsBridge s(0, 1) :=
      isAcyclic_iff_forall_adj_isBridge.mp hacyc2 h01_adj
    have hbr_eq : bridgeFinset (completeGraph (Fin 2)) = {s(0, 1)} := by
      ext e; rw [mem_bridgeFinset_iff, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ a b =>
        fin_cases a <;> fin_cases b
        · simp
        · simp [h01_br]
        · rw [Sym2.eq_swap]; simp [h01_br]
        · simp
    rw [hbr_eq, Finset.card_singleton]
  rw [MixedGraph.card_switchingClass_eq_three_pow_of_isAcyclic hacyc2, hcard_br2, pow_one]

private lemma card_edgeBlocks_eq_card_bridgeFinset [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (@Finset.filter _ (fun B : Finset V ↦ G.IsEdgeBlock (B : Set V))
      (Classical.decPred _) (blocksFinset G)).card = #(bridgeFinset G) := by
  classical
  refine Finset.card_nbij Sym2.toFinset
    (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ hEq ↦ Sym2.ext fun x ↦ by
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq])
    (fun B hB ↦ ?_) |>.symm
  · obtain ⟨heE, hbr⟩ := mem_bridgeFinset_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp heE
      have hset : (s(u, v).toFinset : Set V) = {u, v} := by ext x; simp
      have hblk : G.IsBlock ({u, v} : Set V) := hbr.isBlock_pair huv
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mem_blocksFinset_iff.mpr (hset ▸ hblk), ?_⟩)
      rw [hset]; exact (SimpleGraph.isEdgeBlock_iff).mpr ⟨hblk, Set.ncard_pair huv.ne⟩
  · obtain ⟨hBm, hEB⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
    have hB_blk := mem_blocksFinset_iff.mp hBm
    have h2 := (SimpleGraph.isEdgeBlock_iff.mp hEB).2
    obtain ⟨u, v, huv_ne, hBset⟩ := Set.ncard_eq_two.mp h2
    have huB : u ∈ (B : Set V) := hBset ▸ by simp
    have hvB : v ∈ (B : Set V) := hBset ▸ by simp
    obtain ⟨w, hw, hadj⟩ := hB_blk.exists_adj_of_mem_of_ne huB hvB huv_ne
    have hwv : w = v := by
      rw [hBset] at hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · exact (hadj.ne rfl).elim
      · exact Set.mem_singleton_iff.mp hw'
    subst hwv
    have hbr : G.IsBridge s(u, w) := by
      rw [G.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hadj)]
      intro z p hp hmem
      obtain ⟨C, hC, hsub⟩ := exists_isBlock_superset_of_isCycle hp
      have hu_mem : u ∈ p.support := p.fst_mem_support_of_mem_edges hmem
      have hw_mem : w ∈ p.support := p.snd_mem_support_of_mem_edges hmem
      have hCB : C = (B : Set V) :=
        hC.eq_of_adj_mem hB_blk hadj (hsub hu_mem) (hsub hw_mem) huB hvB
      rw [hCB, hBset] at hsub
      have hsupp_len : p.support.length = p.length + 1 := Walk.length_support p
      have htail_len : p.support.tail.length = p.length := by rw [List.length_tail]; omega
      have hcard3 : 3 ≤ p.support.tail.toFinset.card := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, htail_len]; exact hp.three_le_length
      have hsub_fin : p.support.tail.toFinset ⊆ ({u, w} : Finset V) := fun x hx ↦ by
        have hx' : x ∈ ({u, w} : Set V) := hsub (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
        simpa using hx'
      have hle2 : p.support.tail.toFinset.card ≤ 2 :=
        (Finset.card_le_card hsub_fin).trans (Finset.card_insert_le u {w})
      omega
    refine ⟨s(u, w), Finset.mem_coe.mpr
      (mem_bridgeFinset_iff.mpr ⟨G.mem_edgeSet.mpr hadj, hbr⟩), ?_⟩
    ext x; rw [Sym2.mem_toFinset, ← Finset.mem_coe, hBset]; simp

private noncomputable def cactusCycleOfBlock [DecidableEq V] (G : SimpleGraph V)
    (B : Finset V) : Sym2 (Equiv.Perm V) := by
  classical
  exact if hCB : G.IsCycleBlock (B : Set V) then
    let i := (SimpleGraph.isCycleBlock_iff.mp hCB).2.choose
    have hi : 3 ≤ i := (SimpleGraph.isCycleBlock_iff.mp hCB).2.choose_spec.1
    let φ : G.induce (B : Set V) ≃g cycleGraph i :=
      (SimpleGraph.isCycleBlock_iff.mp hCB).2.choose_spec.2.some
    let _ : NeZero i := ⟨by omega⟩
    let τ : Equiv.Perm (B : Set V) := φ.toEquiv.symm.permCongr (Equiv.addRight (1 : Fin i))
    s(τ.ofSubtype, (τ.ofSubtype)⁻¹)
  else s(1, 1)

private lemma cactusCycleOfBlock_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : MixedGraph G) {B : Finset V} (hCB : G.IsCycleBlock (B : Set V)) :
    ∃ c : Equiv.Perm V,
      cactusCycleOfBlock G B = s(c, c⁻¹) ∧ IsGraphDicycle G c ∧ c.support = B ∧
      Nat.card (M.restrictInduce (B : Set V)).switchingClass = mixedCycleAlpha M s(c, c⁻¹) ∧
      (∀ c' : Equiv.Perm V, IsGraphDicycle G c' → c'.support ⊆ B → s(c', c'⁻¹) = s(c, c⁻¹)) := by
  classical
  let i := (SimpleGraph.isCycleBlock_iff.mp hCB).2.choose
  have hi : 3 ≤ i := (SimpleGraph.isCycleBlock_iff.mp hCB).2.choose_spec.1
  let φ : G.induce (B : Set V) ≃g cycleGraph i :=
    (SimpleGraph.isCycleBlock_iff.mp hCB).2.choose_spec.2.some
  let eB : (B : Set V) ≃ Fin i := φ.toEquiv
  let _ : NeZero i := ⟨by omega⟩
  let r : Equiv.Perm (Fin i) := Equiv.addRight (1 : Fin i)
  let τ : Equiv.Perm (B : Set V) := eB.symm.permCongr r
  let c : Equiv.Perm V := τ.ofSubtype
  have hEq_cyc : cactusCycleOfBlock G B = s(c, c⁻¹) := by
    simp only [cactusCycleOfBlock, hCB, ↓reduceDIte]; rfl
  have hr_dic : IsGraphDicycle (cycleGraph i) r := isGraphDicycle_addRight_cycleGraph hi
  have h1ne : (1 : Fin i) ≠ 0 := Fin.ne_of_val_ne (by
    change 1 % i ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.one_ne_zero)
  have hr_ne : ∀ k : Fin i, r k ≠ k := fun k hk ↦
    h1ne (add_left_cancel (a := k) (by simpa [r] using hk.symm))
  have hτ_ne : ∀ x : (B : Set V), τ x ≠ x := fun x hx ↦ hr_ne (eB x) (by
    have h1 := congrArg eB hx; simpa [τ, Equiv.permCongr_apply] using h1)
  have hc_pow : ∀ (n : ℕ) (x : (B : Set V)), (c ^ n) x.1 = ((τ ^ n) x).1 := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      exact Equiv.Perm.ofSubtype_apply_of_mem τ ((τ ^ n) x).2
  have hτ_pow : ∀ (n : ℕ) (k : Fin i), (τ ^ n) (eB.symm k) = eB.symm (k + (n : Fin i)) :=
    fun n k ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hstep : τ (eB.symm (k + (n : Fin i))) = eB.symm (k + (n : Fin i) + 1) := by
          simp [τ, r, Equiv.permCongr_apply]
        rw [hstep]; congr 1; push_cast; ring
  have hc_supp : c.support = B := by
    ext v; rw [Equiv.Perm.mem_support]
    by_cases hv : v ∈ (B : Set V)
    · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hv]
      exact ⟨fun _ ↦ hv, fun _ hEq ↦ hτ_ne ⟨v, hv⟩ (Subtype.ext hEq)⟩
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hv]
      have hv' : v ∉ B := hv; simp [hv']
  have hc_cyc : c.IsCycle := by
    refine ⟨(eB.symm 0).1, ?_, fun y hy ↦ ?_⟩
    · intro hEq; rw [Equiv.Perm.ofSubtype_apply_of_mem τ (eB.symm 0).2] at hEq
      exact hτ_ne (eB.symm 0) (Subtype.ext hEq)
    · have hyB : y ∈ (B : Set V) := hc_supp ▸ (Equiv.Perm.mem_support.mpr hy)
      let k : Fin i := eB ⟨y, hyB⟩
      refine ⟨(k.1 : ℤ), ?_⟩
      change (c ^ k.1) (eB.symm 0).1 = y
      rw [hc_pow, hτ_pow, zero_add, Fin.cast_val_eq_self]
      exact congrArg Subtype.val (eB.symm_apply_apply ⟨y, hyB⟩)
  have hc_card : #c.support = i := by
    rw [hc_supp, ← Fintype.card_coe B]
    change Fintype.card (B : Set V) = i
    rw [Fintype.card_congr eB, Fintype.card_fin]
  have hc_adj : ∀ v ∈ c.support, G.Adj v (c v) := fun v hv ↦ by
    have hvB : v ∈ (B : Set V) := hc_supp ▸ hv
    rw [show c v = (τ ⟨v, hvB⟩).1 from Equiv.Perm.ofSubtype_apply_of_mem τ hvB]
    change (G.induce (B : Set V)).Adj ⟨v, hvB⟩ (τ ⟨v, hvB⟩)
    rw [← φ.map_rel_iff]
    have hφτ : φ (τ ⟨v, hvB⟩) = φ ⟨v, hvB⟩ + 1 := by
      change eB (eB.symm (r (eB ⟨v, hvB⟩))) = eB ⟨v, hvB⟩ + 1; rw [eB.apply_symm_apply]; rfl
    rw [hφτ]; exact TauCeti.cycleGraph_adj_add_one hi _
  have hc_dic : IsGraphDicycle G c := ⟨hc_cyc, hc_card ▸ hi, hc_adj⟩
  have hf_eq : Nat.card (M.restrictInduce (B : Set V)).switchingClass =
      mixedCycleAlpha M s(c, c⁻¹) := by
    rw [mixedCycleAlpha_pair_inv M hc_dic, hc_card,
      ← MixedGraph.card_switchingClass_mapIso φ (M.restrictInduce (B : Set V)),
      MixedGraph.card_switchingClass_cycleGraph_eq_alphaCount hi, walkGain_cycleGraphWalk hi]
    congr 1; rw [dicycleGain_def]
    refine Finset.prod_nbij (fun k : Fin i ↦ (eB.symm k).1)
      (fun k _ ↦ by rw [hc_supp]; exact (eB.symm k).2)
      (fun _ _ _ _ hEq ↦ eB.symm.injective (Subtype.ext hEq))
      (fun v hv ↦ by
        have hvB : v ∈ (B : Set V) := hc_supp ▸ hv
        exact ⟨eB ⟨v, hvB⟩, Finset.mem_univ _, congrArg Subtype.val (eB.symm_apply_apply ⟨v, hvB⟩)⟩)
      (fun k _ ↦ by
        rw [MixedGraph.hermitianMatrix_mapIso]
        change (M.restrictInduce (B : Set V)).hermitianMatrix (φ.symm k) (φ.symm (k + 1)) =
          M.hermitianMatrix (eB.symm k).1 (c (eB.symm k).1)
        have hφk : φ.symm k = eB.symm k := rfl
        have hφk1 : φ.symm (k + 1) = eB.symm (k + 1) := rfl
        have hck : c (eB.symm k).1 = (eB.symm (k + 1)).1 := by
          rw [show c (eB.symm k).1 = (τ (eB.symm k)).1 from
            Equiv.Perm.ofSubtype_apply_of_mem τ (eB.symm k).2]
          congr 1; simp [τ, r, Equiv.permCongr_apply]
        rw [hφk, hφk1, hck, MixedGraph.hermitianMatrix_restrictInduce, Matrix.submatrix_apply])
  refine ⟨c, hEq_cyc, hc_dic, hc_supp, hf_eq, fun c' hc' hsub' ↦ ?_⟩
  have hmemB : ∀ x : V, c' x ∈ (B : Set V) ↔ x ∈ (B : Set V) := fun x ↦ by
    by_cases hx : x ∈ c'.support
    · exact ⟨fun _ ↦ hsub' hx, fun _ ↦ hsub' (Equiv.Perm.apply_mem_support.mpr hx)⟩
    · rw [Equiv.Perm.notMem_support.mp hx]
  let τ' : Equiv.Perm (B : Set V) := c'.subtypePerm hmemB
  let r' : Equiv.Perm (Fin i) := eB.permCongr τ'
  have hc'_eq_of : c' = τ'.ofSubtype := by
    ext x; by_cases hx : x ∈ (B : Set V)
    · exact (Equiv.Perm.ofSubtype_apply_of_mem τ' hx).symm
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ' hx]
      exact Equiv.Perm.notMem_support.mp (fun h ↦ hx (hsub' h))
  have hc'_pow : ∀ (n : ℕ) (x : (B : Set V)), (c' ^ n) x.1 = ((τ' ^ n) x).1 := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; rfl
  have hr'_pow : ∀ (n : ℕ) (x : (B : Set V)), (r' ^ n) (eB x) = eB ((τ' ^ n) x) := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [r', Equiv.permCongr_apply]
  have hr'_cyc : r'.IsCycle := by
    obtain ⟨x₀, hx₀, -⟩ := hc'.isCycle
    have hx₀B : x₀ ∈ (B : Set V) := hsub' (Equiv.Perm.mem_support.mpr hx₀)
    refine ⟨eB ⟨x₀, hx₀B⟩, fun hEq ↦ hx₀ ?_, fun y hy ↦ ?_⟩
    · have h1 := congrArg (fun k ↦ (eB.symm k).1) hEq
      simpa [r', τ', Equiv.permCongr_apply] using h1
    · have hy_ne : c' (eB.symm y).1 ≠ (eB.symm y).1 := fun hEq ↦ hy <| by
        have hτeq : τ' (eB.symm y) = eB.symm y := Subtype.ext hEq
        simp [r', Equiv.permCongr_apply, hτeq]
      obtain ⟨m, hm⟩ := hc'.isCycle.exists_pow_eq hx₀ hy_ne
      refine ⟨(m : ℤ), ?_⟩
      change (r' ^ m) (eB ⟨x₀, hx₀B⟩) = y; rw [hr'_pow]; apply eB.symm.injective; ext
      rw [eB.symm_apply_apply, ← hc'_pow m ⟨x₀, hx₀B⟩]; exact hm
  have hr'_supp_card : #r'.support = #c'.support := by
    refine Finset.card_nbij (fun k : Fin i ↦ (eB.symm k).1)
      (fun k hk ↦ by
        have hk' := Equiv.Perm.mem_support.mp hk
        exact Equiv.Perm.mem_support.mpr fun hEq ↦ hk' <| by
          have hτeq : τ' (eB.symm k) = eB.symm k := Subtype.ext hEq
          simp [r', Equiv.permCongr_apply, hτeq])
      (fun _ _ _ _ hEq ↦ eB.symm.injective (Subtype.ext hEq))
      (fun v hv ↦ ⟨eB ⟨v, hsub' hv⟩, Finset.mem_coe.mpr (Equiv.Perm.mem_support.mpr fun hEq ↦
        Equiv.Perm.mem_support.mp hv <| by
          have h1 := congrArg (fun k ↦ (eB.symm k).1) hEq
          simpa [r', τ', Equiv.permCongr_apply] using h1),
        congrArg Subtype.val (eB.symm_apply_apply ⟨v, hsub' hv⟩)⟩)
  have hr'_dic : IsGraphDicycle (cycleGraph i) r' :=
    ⟨hr'_cyc, hr'_supp_card ▸ hc'.three_le_card_support, fun k hk ↦ by
      have hv_mem : (eB.symm k).1 ∈ c'.support := by
        rw [Equiv.Perm.mem_support] at hk ⊢; intro hEq; apply hk
        have hτeq : τ' (eB.symm k) = eB.symm k := Subtype.ext hEq
        simp [r', Equiv.permCongr_apply, hτeq]
      have hadjB : (G.induce (B : Set V)).Adj (eB.symm k) (τ' (eB.symm k)) := hc'.adj_apply hv_mem
      have hadj_fin := φ.map_rel_iff.mpr hadjB
      change (cycleGraph i).Adj (eB (eB.symm k)) (eB (τ' (eB.symm k))) at hadj_fin
      simpa [r', Equiv.permCongr_apply] using hadj_fin⟩
  rcases isGraphDicycle_cycleGraph_eq hr'_dic with hr'1 | hr'2
  · have hτ'eq : τ' = τ := by
      have h1 : (eB.symm.permCongr r') = eB.symm.permCongr r := congrArg _ hr'1
      ext x; have h2 := congrArg (fun p : Equiv.Perm (B : Set V) ↦ p x) h1
      simpa [r', τ, Equiv.permCongr_apply] using h2
    rw [hc'_eq_of, hτ'eq]
  · have hτ'eq : τ' = τ⁻¹ := by
      have h1 : (eB.symm.permCongr r') = eB.symm.permCongr r⁻¹ := congrArg _ hr'2
      have hinv : eB.symm.permCongr r⁻¹ = τ⁻¹ := map_inv (Equiv.permCongrHom eB.symm) r
      ext x; have h2 := congrArg (fun p : Equiv.Perm (B : Set V) ↦ p x) (h1.trans hinv)
      simpa [r', Equiv.permCongr_apply] using h2
    have hc'eq : c' = c⁻¹ := by rw [hc'_eq_of, hτ'eq]; exact map_inv Equiv.Perm.ofSubtype τ
    rw [hc'eq, inv_inv, Sym2.eq_swap]

private lemma exists_adj_of_mem_support_walk {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : 0 < p.length) {v : V} (hv : v ∈ p.support) : ∃ z, G.Adj z v := by
  induction p with
  | nil => simp at hp
  | @cons x y w hxy q ih =>
    rcases List.mem_cons.mp hv with rfl | hvq
    · exact ⟨y, hxy.symm⟩
    · by_cases hqn : q.Nil
      · cases hqn; rcases List.mem_singleton.mp hvq with rfl; exact ⟨x, hxy⟩
      · have hpos : 0 < q.length := Nat.pos_of_ne_zero fun h0 ↦
          hqn (Walk.length_eq_zero_iff.mp h0)
        exact ih hpos hvq

private lemma exists_cycleBlock_of_isGraphDicycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCactus) {c : Equiv.Perm V} (hc : IsGraphDicycle G c) :
    ∃ B ∈ @Finset.filter _ (fun B : Finset V ↦ G.IsCycleBlock (B : Set V))
        (Classical.decPred _) (blocksFinset G), c.support ⊆ B := by
  classical
  let Gc : SimpleGraph V :=
    { Adj := fun x y ↦ (x ∈ c.support ∧ y = c x) ∨ (y ∈ c.support ∧ x = c y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨hx, heq⟩ | ⟨hx, heq⟩ <;> exact Equiv.Perm.mem_support.mp hx heq.symm⟩ }
  have hGc_le : Gc ≤ G := fun _ _ h ↦ by
    rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hc.adj_apply hx
    · exact (hc.adj_apply hy).symm
  have hc_Gc : IsGraphDicycle Gc c :=
    ⟨hc.isCycle, hc.three_le_card_support, fun _ hu ↦ Or.inl ⟨hu, rfl⟩⟩
  obtain ⟨u₀, hu₀⟩ :=
    Finset.card_pos.mp (by linarith [hc.three_le_card_support] : 0 < #c.support)
  obtain ⟨wc, hwc_cyc, hwc_len, -⟩ := dicycle_to_walk hc_Gc hu₀
  have hwc_sub : wc.support.tail.toFinset ⊆ c.support := fun v hv ↦ by
    have hv_supp : v ∈ wc.support := List.mem_of_mem_tail (List.mem_toFinset.mp hv)
    obtain ⟨_, ⟨hz, rfl⟩ | ⟨hv_c, _⟩⟩ :=
      exists_adj_of_mem_support_walk wc (by linarith [hwc_cyc.three_le_length]) hv_supp
    · exact Equiv.Perm.apply_mem_support.mpr hz
    · exact hv_c
  have hwc_eq : wc.support.tail.toFinset = c.support :=
    Finset.eq_of_subset_of_card_le hwc_sub <| by
      rw [List.toFinset_card_of_nodup hwc_cyc.support_nodup]
      have hlen_s : wc.support.length = wc.length + 1 := Walk.length_support wc
      rw [List.length_tail, hlen_s, hwc_len]; simp
  have hwG_cyc : (wc.mapLe hGc_le).IsCycle := hwc_cyc.map Function.injective_id
  obtain ⟨Bset, hB_blk, hB_sub_w⟩ := exists_isBlock_superset_of_isCycle hwG_cyc
  let B : Finset V := Bset.toFinset
  have hB_coe : (B : Set V) = Bset := Set.coe_toFinset Bset
  have hc_sub_B : c.support ⊆ B := fun v hv ↦ by
    rw [← Finset.mem_coe, hB_coe]
    have hv' : v ∈ wc.support.tail := List.mem_toFinset.mp (hwc_eq.symm ▸ hv)
    have hv_map : v ∈ (wc.mapLe hGc_le).support := by
      rw [Walk.mapLe, Walk.support_map]; simpa using List.mem_of_mem_tail hv'
    exact hB_sub_w hv_map
  have hB_card3 : 3 ≤ #B := (hc.three_le_card_support).trans (Finset.card_le_card hc_sub_B)
  rcases (SimpleGraph.isCactus_iff.mp hG).2 (B : Set V) (hB_coe ▸ hB_blk) with hS | hE | hC'
  · exfalso; have hle1 : #B ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ hS ha hb; omega
  · exfalso; have h2 := (SimpleGraph.isEdgeBlock_iff.mp hE).2
    rw [Set.ncard_coe_finset] at h2; omega
  · exact ⟨B, Finset.mem_filter.mpr ⟨mem_blocksFinset_iff.mpr (hB_coe ▸ hB_blk), hC'⟩, hc_sub_B⟩

/-- **Cactus switching class size formula**: if `G` is a cactus graph (`G.IsCactus`) and
`M : MixedGraph G`, then
`Nat.card M.switchingClass = 3 ^ #(bridgeFinset G) * ∏ C ∈ allCycles G, mixedCycleAlpha M C`. -/
theorem MixedGraph.card_switchingClass_of_isCactus [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.IsCactus) (M : MixedGraph G) :
    Nat.card M.switchingClass =
      3 ^ #(bridgeFinset G) * ∏ C ∈ allCycles G, mixedCycleAlpha M C := by
  classical
  let X := MixedGraph.equivRestrictedGainGraph G M
  rw [Nat.card_congr M.switchingClassEquivRestricted, X.card_switchingClass_eq_prod_blocks]
  have hterm_eq : ∀ B : Finset V,
      Nat.card (X.restrictInduce (B : Set V)).switchingClass =
        Nat.card (M.restrictInduce (B : Set V)).switchingClass := fun B ↦ by
    have hMX :
        MixedGraph.equivRestrictedGainGraph (G.induce (B : Set V)) (M.restrictInduce (B : Set V)) =
          X.restrictInduce (B : Set V) := by
      ext u v; exact congrFun (congrFun (M.hermitianMatrix_restrictInduce (B : Set V)) u) v
    rw [← hMX]
    exact (Nat.card_congr (M.restrictInduce (B : Set V)).switchingClassEquivRestricted).symm
  rw [Finset.prod_congr rfl (fun B _ ↦ hterm_eq B)]
  let f : Finset V → ℕ := fun B ↦ Nat.card (M.restrictInduce (B : Set V)).switchingClass
  change ∏ B ∈ blocksFinset G, f B = _
  let E_blk := (blocksFinset G).filter (fun B : Finset V ↦ G.IsEdgeBlock (B : Set V))
  let C_blk := (blocksFinset G).filter (fun B : Finset V ↦ G.IsCycleBlock (B : Set V))
  let S_blk := (blocksFinset G).filter (fun B : Finset V ↦ (B : Set V).Subsingleton)
  have hdisj_EC : Disjoint E_blk C_blk := Finset.disjoint_left.mpr fun B hE hC ↦ by
    have h2 : (B : Set V).ncard = 2 :=
      ((SimpleGraph.isEdgeBlock_iff).mp (Finset.mem_filter.mp hE).2).2
    obtain ⟨_, i, hi, ⟨φ⟩⟩ := (SimpleGraph.isCycleBlock_iff).mp (Finset.mem_filter.mp hC).2
    have hcardB : #B = i := by
      rw [← Fintype.card_coe B]; change Fintype.card (B : Set V) = i
      rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
    rw [Set.ncard_coe_finset] at h2; omega
  have hdisj_SE : Disjoint S_blk E_blk := Finset.disjoint_left.mpr fun B hS hE ↦ by
    have hle1 : #B ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ (Finset.mem_filter.mp hS).2 ha hb
    have h2 : (B : Set V).ncard = 2 :=
      ((SimpleGraph.isEdgeBlock_iff).mp (Finset.mem_filter.mp hE).2).2
    rw [Set.ncard_coe_finset] at h2; omega
  have hdisj_SC : Disjoint S_blk C_blk := Finset.disjoint_left.mpr fun B hS hC ↦ by
    have hle1 : #B ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ (Finset.mem_filter.mp hS).2 ha hb
    obtain ⟨_, i, hi, ⟨φ⟩⟩ := (SimpleGraph.isCycleBlock_iff).mp (Finset.mem_filter.mp hC).2
    have hcardB : #B = i := by
      rw [← Fintype.card_coe B]; change Fintype.card (B : Set V) = i
      rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
    omega
  have hunion : blocksFinset G = S_blk ∪ (E_blk ∪ C_blk) := by
    ext B; simp only [S_blk, E_blk, C_blk, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hB ↦ ?_, fun h ↦ h.elim And.left (fun h' ↦ h'.elim And.left And.left)⟩
    rcases (SimpleGraph.isCactus_iff.mp hG).2 (B : Set V) (mem_blocksFinset_iff.mp hB) with
      hs | he | hc
    · exact Or.inl ⟨hB, hs⟩
    · exact Or.inr (Or.inl ⟨hB, he⟩)
    · exact Or.inr (Or.inr ⟨hB, hc⟩)
  rw [hunion, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj_SE, hdisj_SC⟩),
    Finset.prod_union hdisj_EC]
  have hprod_S : ∏ B ∈ S_blk, f B = 1 := Finset.prod_eq_one fun B hB ↦
    card_switchingClass_subsingleton_block M (Finset.mem_filter.mp hB).2
  rw [hprod_S, one_mul]
  congr 1
  · have hE_val : ∀ B ∈ E_blk, f B = 3 := fun B hB ↦
      card_switchingClass_edge_block M (Finset.mem_filter.mp hB).2
    rw [Finset.prod_congr rfl hE_val, Finset.prod_const, card_edgeBlocks_eq_card_bridgeFinset G]
  · refine Finset.prod_nbij (cactusCycleOfBlock G)
      (fun B hB ↦ by
        obtain ⟨c, hEq, hc, -, -, -⟩ := cactusCycleOfBlock_spec M (Finset.mem_filter.mp hB).2
        exact hEq ▸ mem_allCycles_iff.mpr ⟨c, hc, rfl⟩)
      (fun B₁ hB₁ B₂ hB₂ hEq ↦ by
        obtain ⟨c₁, hEq₁, -, hs₁, -, -⟩ := cactusCycleOfBlock_spec M (Finset.mem_filter.mp hB₁).2
        obtain ⟨c₂, hEq₂, -, hs₂, -, -⟩ := cactusCycleOfBlock_spec M (Finset.mem_filter.mp hB₂).2
        have hcs : cycleSupport (cactusCycleOfBlock G B₁) =
            cycleSupport (cactusCycleOfBlock G B₂) := congrArg cycleSupport hEq
        rwa [hEq₁, hEq₂, cycleSupport_pair_inv, cycleSupport_pair_inv, hs₁, hs₂] at hcs)
      (fun C hC ↦ by
        obtain ⟨c, hc, rfl⟩ := mem_allCycles_iff.mp hC
        obtain ⟨B, hB_C, hc_sub_B⟩ := exists_cycleBlock_of_isGraphDicycle hG hc
        obtain ⟨c₀, hEq₀, -, -, -, huniq₀⟩ :=
          cactusCycleOfBlock_spec M (Finset.mem_filter.mp hB_C).2
        exact ⟨B, Finset.mem_coe.mpr hB_C, hEq₀.trans (huniq₀ c hc hc_sub_B).symm⟩)
      (fun B hB ↦ by
        obtain ⟨c, hEq, -, -, hf_eq, -⟩ := cactusCycleOfBlock_spec M (Finset.mem_filter.mp hB).2
        dsimp only [f]; rw [hEq, hf_eq])

end CactusClassSizeCorollary

attribute [nolint defsWithUnderscore] MixedGraph.equivRestrictedGainGraph
  MixedGraph.switchingClassEquivRestricted RestrictedGainGraph.IsSwitchingEquiv
  RestrictedGainGraph.matrix RestrictedGainGraph.restrictInduce RestrictedGainGraph.switchingClass
  allCycles blocksFinset mixedCycleAlpha

end Papers.arxiv_2103_13632
