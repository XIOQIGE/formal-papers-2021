module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.Defs
public import Papers.arxiv_2111_05780.TreeCubeHamiltonian
public import Papers.arxiv_2111_05780.TreePartition

/-!
# Metric $k$-PBST Approximation and $k$-PTSP Extension (Section 4.1, Theorem 8; Section 1.2)

This module formalizes Section 4.1 (**Theorem 8**, `main.tex:427-441`) and the
associated Section 1.2 bottleneck TSP extension (`main.tex:139-141`) of Biniaz, Maheshwari, and
Smid (`arXiv:2111.05780`):

* `pbstApproxFactor_mono`: monotonicity of `α(k)` (`2` for `k ≤ 3`, `3` for `k ≥ 4`).
* `exists_kPBST_approx_of_mst` and `exists_kPBST_approx` (**Theorem 8**):
  combining the MST longest-edge cut recursion with `balanced_tree_partition` (**Theorem 9**)
  produces a `k`-PBST solution of bottleneck at most `pbstApproxFactor k * opt.bottleneck` for
  every feasible `k`-PBST solution `opt` (`2`-approximation for `k = 2, 3` and `3`-approximation
  for `k ≥ 4`).
* `PTSPSolution` and `exists_kPTSP_approx` (**Section 1.2**): converting each tree of the
  `k`-PBST solution into a bottleneck tour via Karaganis's theorem (`T³` is Hamiltonian) yields a
  `3 * pbstApproxFactor k`-approximation (`6` for `k = 2, 3` and `9` for `k ≥ 4`) for metric
  `k`-PTSP.
-/

public section

namespace Papers.arxiv_2111_05780

/-! ### Monotonicity and auxiliary tree-transport helpers -/

/-- `pbstApproxFactor` is monotone non-decreasing in `k`. -/
theorem pbstApproxFactor_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    pbstApproxFactor k₁ ≤ pbstApproxFactor k₂ := by
  by_cases h1 : k₁ ≤ 3
  · rw [pbstApproxFactor_of_le_three h1]
    exact two_le_pbstApproxFactor k₂
  · rw [pbstApproxFactor_of_four_le (by omega), pbstApproxFactor_of_four_le (by omega)]

private theorem isTree_comap_equiv_pbst {α β : Type*} [Finite α] [Finite β]
    {G : SimpleGraph α} (hG : G.IsTree) (f : β ≃ α) : (G.comap f).IsTree := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨r⟩ := hG.connected.nonempty
  let p : β → β := fun x => f.symm (hG.parent r (f x))
  have hpt : (SimpleGraph.parentGraph p).IsTree := by
    refine isTree_parentGraph_of_rank_lt (f.symm r) p (fun x => rootedDepth hG r (f x))
      (by simp [p]) ?_
    intro x hx
    have hfx : f x ≠ r := fun h => hx (f.injective (by simp [h]))
    simp only [p, Equiv.apply_symm_apply]
    have hpar := rootedDepth_parent hG r hfx
    omega
  have hEq : G.comap f = SimpleGraph.parentGraph p := by
    ext x y
    simp only [SimpleGraph.comap_adj, SimpleGraph.parentGraph_adj, hG.adj_iff_parent r]
    constructor
    · rintro (⟨hx, hpx⟩ | ⟨hy, hpy⟩)
      · refine ⟨fun hEq => ?_, Or.inl (by simp [p, hpx])⟩
        rw [hEq] at hpx; exact (hG.adj_parent r (hEq ▸ hx)).ne hpx.symm
      · refine ⟨fun hEq => ?_, Or.inr (by simp [p, hpy])⟩
        rw [← hEq] at hpy; exact (hG.adj_parent r (hEq.symm ▸ hy)).ne hpy.symm
    · rintro ⟨hne, h1 | h2⟩
      · have hx : f x ≠ r := fun h => hne (by
          rw [← h1]; simp only [p, h, hG.parent_self]; exact (f.symm_apply_eq.mpr h.symm).symm)
        exact Or.inl ⟨hx, by simpa [p] using congrArg f h1⟩
      · have hy : f y ≠ r := fun h => hne (by
          rw [← h2]; simp only [p, h, hG.parent_self]; exact f.symm_apply_eq.mpr h.symm)
        exact Or.inr ⟨hy, by simpa [p] using congrArg f h2⟩
  rw [hEq]
  exact hpt

private theorem pbst_bottleneck_cast {V : Type*} [PseudoMetricSpace V]
    {k₁ k₂ n : ℕ} (hk : k₁ = k₂) (sol : PBSTSolution V k₁ n) :
    (hk ▸ sol : PBSTSolution V k₂ n).bottleneck = sol.bottleneck := by
  subst hk
  rfl

private theorem pbst_biUnion_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    {k n : ℕ} (sol : PBSTSolution V k n) (hcard : Fintype.card V = k * n) :
    Finset.univ.biUnion sol.verts = Finset.univ := by
  have hc : (Finset.univ.biUnion sol.verts).card = (Finset.univ : Finset V).card := by
    rw [Finset.card_biUnion (fun a _ b _ h => sol.pairwiseDisjoint h)]
    simp [sol.cardVerts, hcard]
  exact Finset.eq_univ_of_card _ hc

private theorem mst_edge_le_pbst_of_crosses {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T)
    {u v : V} (huv : T.Adj u v) {k n : ℕ} (opt : PBSTSolution V k n) {c : Fin k}
    {a b : V} (haV : a ∈ opt.verts c) (hbV : b ∈ opt.verts c)
    (haS : a ∈ SimpleGraph.edgeSide T u v) (hbS : b ∉ SimpleGraph.edgeSide T u v) :
    dist u v ≤ opt.bottleneck := by
  obtain ⟨p⟩ := (opt.isTree c).connected ⟨a, haV⟩ ⟨b, hbV⟩
  have hwalk : ∀ {x y : opt.verts c} (q : (opt.tree c).Walk x y),
      x.1 ∈ SimpleGraph.edgeSide T u v → y.1 ∉ SimpleGraph.edgeSide T u v →
      dist u v ≤ bottleneck (opt.tree c) := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons x₁ y₁ z hxy r ih =>
      intro hx hz
      by_cases hy : y₁.1 ∈ SimpleGraph.edgeSide T u v
      · exact ih hy hz
      · exact (mst_cut_weight_le hMST huv hx hy).trans
          (by simpa [Subtype.dist_eq] using dist_le_bottleneck hxy)
  exact (hwalk p haS hbS).trans (opt.bottleneck_tree_le c)

private theorem exists_combinePBST {V : Type*} [Fintype V] [PseudoMetricSpace V] [DecidableEq V]
    (S₁ : Finset V) {k₁ k₂ n : ℕ}
    (sol₁ : PBSTSolution S₁ k₁ n) (sol₂ : PBSTSolution (S₁ᶜ : Finset V) k₂ n) :
    ∃ sol : PBSTSolution V (k₁ + k₂) n,
      sol.bottleneck ≤ max sol₁.bottleneck sol₂.bottleneck := by
  classical
  let emb₁ : S₁ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let emb₂ : (S₁ᶜ : Finset V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let liftSet₁ : Fin k₁ → Finset V := fun c => (sol₁.verts c).map emb₁
  let liftSet₂ : Fin k₂ → Finset V := fun c => (sol₂.verts c).map emb₂
  let verts : Fin (k₁ + k₂) → Finset V := Fin.addCases liftSet₁ liftSet₂
  have hverts_left : ∀ c : Fin k₁, verts (Fin.castAdd k₂ c) = liftSet₁ c := fun c =>
    Fin.addCases_left c
  have hverts_right : ∀ c : Fin k₂, verts (Fin.natAdd k₁ c) = liftSet₂ c := fun c =>
    Fin.addCases_right c
  let eqv₁ : ∀ c : Fin k₁, sol₁.verts c ≃ verts (Fin.castAdd k₂ c) := fun c =>
    { toFun := fun x => ⟨x.1.1, by rw [hverts_left]; exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        have hy : y.1 ∈ liftSet₁ c := hverts_left c ▸ y.2
        ⟨(Finset.mem_map.mp hy).choose, (Finset.mem_map.mp hy).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hm : x.1 ∈ liftSet₁ c := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hm).choose_spec.2)
      right_inv := fun ⟨y, hy⟩ => by
        have hy' : y ∈ liftSet₁ c := hverts_left c ▸ hy
        exact Subtype.ext (Finset.mem_map.mp hy').choose_spec.2 }
  let eqv₂ : ∀ c : Fin k₂, sol₂.verts c ≃ verts (Fin.natAdd k₁ c) := fun c =>
    { toFun := fun x => ⟨x.1.1, by rw [hverts_right]; exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        have hy : y.1 ∈ liftSet₂ c := hverts_right c ▸ y.2
        ⟨(Finset.mem_map.mp hy).choose, (Finset.mem_map.mp hy).choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hm : x.1 ∈ liftSet₂ c := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hm).choose_spec.2)
      right_inv := fun ⟨y, hy⟩ => by
        have hy' : y ∈ liftSet₂ c := hverts_right c ▸ hy
        exact Subtype.ext (Finset.mem_map.mp hy').choose_spec.2 }
  let tree : ∀ c : Fin (k₁ + k₂), SimpleGraph (verts c) :=
    Fin.addCases (motive := fun c => SimpleGraph (verts c))
      (fun c => (sol₁.tree c).comap (eqv₁ c).symm)
      (fun c => (sol₂.tree c).comap (eqv₂ c).symm)
  have hisTree : ∀ c : Fin (k₁ + k₂), (tree c).IsTree := by
    refine Fin.addCases (motive := fun c => (tree c).IsTree) ?_ ?_
    · intro c; dsimp only [tree]; rw [Fin.addCases_left]
      exact isTree_comap_equiv_pbst (sol₁.isTree c) (eqv₁ c).symm
    · intro c; dsimp only [tree]; rw [Fin.addCases_right]
      exact isTree_comap_equiv_pbst (sol₂.isTree c) (eqv₂ c).symm
  have hdisj : Pairwise fun a b : Fin (k₁ + k₂) => Disjoint (verts a) (verts b) := by
    intro a b hab
    refine Fin.addCases (motive := fun x => x ≠ b → Disjoint (verts x) (verts b)) ?_ ?_ a hab
    · intro i hi
      refine Fin.addCases (motive := fun y => Fin.castAdd k₂ i ≠ y →
          Disjoint (verts (Fin.castAdd k₂ i)) (verts y)) ?_ ?_ b hi
      · intro j hj
        have hij : i ≠ j := fun h => hj (by rw [h])
        rw [hverts_left, hverts_left, Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hx2
        exact Finset.disjoint_left.mp (sol₁.pairwiseDisjoint hij) hy₁
          ((Subtype.ext hEq.symm : y₁ = y₂) ▸ hy₂)
      · intro j _
        rw [hverts_left, hverts_right, Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨y₂, _, hEq⟩ := Finset.mem_map.mp hx2
        have hval : y₂.1 = y₁.1 := hEq
        exact Finset.mem_compl.mp y₂.2 (hval.symm ▸ y₁.2)
    · intro i hi
      refine Fin.addCases (motive := fun y => Fin.natAdd k₁ i ≠ y →
          Disjoint (verts (Fin.natAdd k₁ i)) (verts y)) ?_ ?_ b hi
      · intro j _
        rw [hverts_right, hverts_left, Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨y₂, _, hEq⟩ := Finset.mem_map.mp hx2
        have hval : y₁.1 = y₂.1 := hEq.symm
        exact Finset.mem_compl.mp y₁.2 (hval.symm ▸ y₂.2)
      · intro j hj
        have hij : i ≠ j := fun h => hj (by rw [h])
        rw [hverts_right, hverts_right, Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨y₂, hy₂, hEq⟩ := Finset.mem_map.mp hx2
        exact Finset.disjoint_left.mp (sol₂.pairwiseDisjoint hij) hy₁
          ((Subtype.ext hEq.symm : y₁ = y₂) ▸ hy₂)
  have hcard : ∀ c : Fin (k₁ + k₂), (verts c).card = n := by
    refine Fin.addCases (motive := fun c => (verts c).card = n) ?_ ?_
    · intro c; simp [verts, liftSet₁, sol₁.cardVerts c]
    · intro c; simp [verts, liftSet₂, sol₂.cardVerts c]
  let sol : PBSTSolution V (k₁ + k₂) n := ⟨verts, tree, hisTree, hdisj, hcard⟩
  refine ⟨sol, ?_⟩
  have hnn : 0 ≤ max sol₁.bottleneck sol₂.bottleneck :=
    le_trans sol₁.bottleneck_nonneg (le_max_left _ _)
  rw [PBSTSolution.bottleneck_le_iff _ hnn]
  refine Fin.addCases (motive := fun c =>
      bottleneck (sol.tree c) ≤ max sol₁.bottleneck sol₂.bottleneck) ?_ ?_
  · intro c
    refine le_trans ?_ (le_trans (sol₁.bottleneck_tree_le c) (le_max_left _ _))
    rw [bottleneck_le_iff (bottleneck_nonneg _)]
    intro x y hxy
    have hx' : x.1 ∈ liftSet₁ c := hverts_left c ▸ x.2
    have hy' : y.1 ∈ liftSet₁ c := hverts_left c ▸ y.2
    have hx_val : ((eqv₁ c).symm x).1.1 = x.1 := (Finset.mem_map.mp hx').choose_spec.2
    have hy_val : ((eqv₁ c).symm y).1.1 = y.1 := (Finset.mem_map.mp hy').choose_spec.2
    have hxy' : (sol₁.tree c).Adj ((eqv₁ c).symm x) ((eqv₁ c).symm y) := by
      simpa [sol, tree, Fin.addCases_left] using hxy
    have hd := dist_le_bottleneck hxy'
    simpa [Subtype.dist_eq, hx_val, hy_val] using hd
  · intro c
    refine le_trans ?_ (le_trans (sol₂.bottleneck_tree_le c) (le_max_right _ _))
    rw [bottleneck_le_iff (bottleneck_nonneg _)]
    intro x y hxy
    have hx' : x.1 ∈ liftSet₂ c := hverts_right c ▸ x.2
    have hy' : y.1 ∈ liftSet₂ c := hverts_right c ▸ y.2
    have hx_val : ((eqv₂ c).symm x).1.1 = x.1 := (Finset.mem_map.mp hx').choose_spec.2
    have hy_val : ((eqv₂ c).symm y).1.1 = y.1 := (Finset.mem_map.mp hy').choose_spec.2
    have hxy' : (sol₂.tree c).Adj ((eqv₂ c).symm x) ((eqv₂ c).symm y) := by
      simpa [sol, tree, Fin.addCases_right] using hxy
    have hd := dist_le_bottleneck hxy'
    simpa [Subtype.dist_eq, hx_val, hy_val] using hd

private theorem exists_restricted_pbst {V : Type*} [PseudoMetricSpace V]
    {k k' n : ℕ} (opt : PBSTSolution V k n)
    (S : Finset V) (C : Finset (Fin k)) (hC_card : C.card = k')
    (hC_sub : ∀ c ∈ C, opt.verts c ⊆ S) :
    ∃ opt' : PBSTSolution S k' n, opt'.bottleneck ≤ opt.bottleneck := by
  classical
  have hcard_C : Fintype.card C = k' := by rw [Fintype.card_coe, hC_card]
  let idx : Fin k' ≃ C := (Fintype.equivFinOfCardEq hcard_C).symm
  let verts' : Fin k' → Finset S := fun i =>
    Finset.univ.filter fun x : S => x.1 ∈ opt.verts (idx i).1
  let heqv : ∀ i : Fin k', verts' i ≃ opt.verts (idx i).1 := fun i =>
    { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun y =>
        ⟨⟨y.1, hC_sub (idx i).1 (idx i).2 y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let tree' : ∀ i : Fin k', SimpleGraph (verts' i) := fun i =>
    (opt.tree (idx i).1).comap (heqv i)
  have hisTree' : ∀ i : Fin k', (tree' i).IsTree := fun i =>
    isTree_comap_equiv_pbst (opt.isTree (idx i).1) (heqv i)
  have hdisj' : Pairwise fun i j : Fin k' => Disjoint (verts' i) (verts' j) := by
    intro i j hij
    have hne : (idx i).1 ≠ (idx j).1 := fun h => hij (idx.injective (Subtype.ext h))
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (opt.pairwiseDisjoint hne)
      (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hcard' : ∀ i : Fin k', (verts' i).card = n := fun i => by
    rw [← Fintype.card_coe, Fintype.card_congr (heqv i), Fintype.card_coe, opt.cardVerts]
  let opt' : PBSTSolution S k' n := ⟨verts', tree', hisTree', hdisj', hcard'⟩
  refine ⟨opt', ?_⟩
  rw [PBSTSolution.bottleneck_le_iff _ opt.bottleneck_nonneg]
  intro i
  refine le_trans ?_ (opt.bottleneck_tree_le (idx i).1)
  rw [bottleneck_le_iff (bottleneck_nonneg _)]
  intro x y hxy
  have hd : dist (heqv i x) (heqv i y) ≤ bottleneck (opt.tree (idx i).1) :=
    dist_le_bottleneck (G := opt.tree (idx i).1) hxy
  simpa [Subtype.dist_eq, heqv] using hd

/-! ### Theorem 8: MST cut recursion + Balanced Tree Partitioning -/

/-- **MST-driven recursive $k$-PBST construction (`main.tex:432-436`)**: Given an MST `T` of the
complete metric graph on `k * n` vertices (`k ≥ 1`, `n ≥ 1`), there exists a `k`-PBST solution
`sol` whose bottleneck is at most `pbstApproxFactor k * bottleneck T` and at most
`pbstApproxFactor k * opt.bottleneck` for every feasible `k`-PBST solution `opt`. -/
theorem exists_kPBST_approx_of_mst {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hcard : Fintype.card V = k * n)
    {T : SimpleGraph V} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph V) edgeDist T) :
    ∃ sol : PBSTSolution V k n,
      sol.bottleneck ≤ (pbstApproxFactor k : ℝ) * bottleneck T ∧
      ∀ opt : PBSTSolution V k n,
        sol.bottleneck ≤ (pbstApproxFactor k : ℝ) * opt.bottleneck := by
  classical
  induction k using Nat.strong_induction_on generalizing V with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨sol, hdist⟩ := balanced_tree_partition hMST.1.2 (by omega) hn hcard
      have hsol_T : sol.bottleneck ≤ (pbstApproxFactor 1 : ℝ) * bottleneck T := by
        rw [PBSTSolution.bottleneck_le_iff _
          (mul_nonneg (Nat.cast_nonneg _) (bottleneck_nonneg T))]
        intro c
        exact bottleneck_le_mul_of_forall_dist_le hMST.1.2.connected (hdist c)
      refine ⟨sol, hsol_T, fun opt => ?_⟩
      have hV0 : opt.verts 0 = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [opt.cardVerts 0, hcard]; omega)
      let eqv0 : V ≃ opt.verts 0 :=
        { toFun := fun x => ⟨x, hV0 ▸ Finset.mem_univ x⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let H : SimpleGraph V := (opt.tree 0).comap eqv0
      have hH_conn : H.Connected := (isTree_comap_equiv_pbst (opt.isTree 0) eqv0).connected
      have hT_le_H : bottleneck T ≤ bottleneck H := mst_bottleneck_le_of_connected hMST hH_conn
      have hH_le_opt : bottleneck H ≤ opt.bottleneck := by
        refine le_trans ?_ (opt.bottleneck_tree_le 0)
        rw [bottleneck_le_iff (bottleneck_nonneg _)]
        intro x y hxy
        have hd : dist (eqv0 x) (eqv0 y) ≤ bottleneck (opt.tree 0) :=
          dist_le_bottleneck (G := opt.tree 0) hxy
        simpa [Subtype.dist_eq, eqv0] using hd
      exact hsol_T.trans (mul_le_mul_of_nonneg_left (hT_le_H.trans hH_le_opt) (Nat.cast_nonneg _))
    · have hk2 : 2 ≤ k := by omega
      have hcard2 : 2 ≤ Fintype.card V := by
        have : 2 * 1 ≤ k * n := Nat.mul_le_mul hk2 hn
        omega
      obtain ⟨u, v, huv, hlong⟩ := exists_longest_edge_of_isTree hMST.1.2 hcard2
      set S₁ : Finset V := SimpleGraph.edgeSide T u v
      have hu_S₁ : u ∈ S₁ := SimpleGraph.mem_edgeSide_self u v
      have hv_nS₁ : v ∉ S₁ := SimpleGraph.notMem_edgeSide_of_isAcyclic hMST.1.2.isAcyclic huv
      have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨u, hu_S₁⟩
      have hS₁c_pos : 1 ≤ S₁ᶜ.card := Finset.card_pos.mpr ⟨v, Finset.mem_compl.mpr hv_nS₁⟩
      by_cases hdvd : n ∣ S₁.card
      · obtain ⟨k₁, hk₁_eq⟩ := hdvd
        have hk₁_pos : 1 ≤ k₁ := by
          rcases Nat.eq_zero_or_pos k₁ with rfl | hpos
          · simp only [mul_zero] at hk₁_eq; omega
          · exact hpos
        have hk₁_lt : k₁ < k := by
          have : S₁.card + S₁ᶜ.card = Fintype.card V := Finset.card_add_card_compl S₁
          have : S₁.card < k * n := by omega
          nlinarith
        set k₂ : ℕ := k - k₁
        have hk₂_pos : 1 ≤ k₂ := by omega
        have hk₂_lt : k₂ < k := by omega
        have hS₁_card : Fintype.card S₁ = k₁ * n := by rw [Fintype.card_coe, hk₁_eq, mul_comm]
        have hS₂_card : Fintype.card (S₁ᶜ : Finset V) = k₂ * n := by
          have : S₁.card + S₁ᶜ.card = Fintype.card V := Finset.card_add_card_compl S₁
          rw [Fintype.card_coe]
          have hmul : k₁ * n + k₂ * n = k * n := by
            rw [← Nat.add_mul, show k₁ + k₂ = k by omega]
          have hk₁_eq' : S₁.card = k₁ * n := hk₁_eq.trans (mul_comm n k₁)
          omega
        have hMST₁ := mst_induce_edgeSide_isMST hMST huv
        have hSc_eq : SimpleGraph.edgeSide T v u = S₁ᶜ := SimpleGraph.edgeSide_swap hMST.1.2 huv
        have hMST₂ : SimpleGraph.IsMST (⊤ : SimpleGraph (S₁ᶜ : Finset V)) edgeDist
            (T.induce ((S₁ᶜ : Finset V) : Set V)) := by
          have h := mst_induce_edgeSide_isMST hMST huv.symm
          rwa [hSc_eq] at h
        obtain ⟨sol₁, hsol₁_T, hsol₁_opt⟩ := ih k₁ hk₁_lt hk₁_pos hS₁_card hMST₁
        obtain ⟨sol₂, hsol₂_T, hsol₂_opt⟩ := ih k₂ hk₂_lt hk₂_pos hS₂_card hMST₂
        obtain ⟨sol0, hsol0_le⟩ := exists_combinePBST S₁ sol₁ sol₂
        have hk_sum : k₁ + k₂ = k := by omega
        let sol : PBSTSolution V k n := hk_sum ▸ sol0
        have hsol_le_max : sol.bottleneck ≤ max sol₁.bottleneck sol₂.bottleneck := by
          rw [pbst_bottleneck_cast hk_sum sol0]; exact hsol0_le
        have hα1 : (pbstApproxFactor k₁ : ℝ) ≤ (pbstApproxFactor k : ℝ) := by
          exact_mod_cast pbstApproxFactor_mono (by omega : k₁ ≤ k)
        have hα2 : (pbstApproxFactor k₂ : ℝ) ≤ (pbstApproxFactor k : ℝ) := by
          exact_mod_cast pbstApproxFactor_mono (by omega : k₂ ≤ k)
        have hsol_T : sol.bottleneck ≤ (pbstApproxFactor k : ℝ) * bottleneck T := by
          refine hsol_le_max.trans (max_le ?_ ?_)
          · calc sol₁.bottleneck
                ≤ (pbstApproxFactor k₁ : ℝ) * bottleneck (T.induce (S₁ : Set V)) := hsol₁_T
              _ ≤ (pbstApproxFactor k : ℝ) * bottleneck T :=
                mul_le_mul hα1 (bottleneck_induce_le T S₁) (bottleneck_nonneg _)
                  (Nat.cast_nonneg _)
          · calc sol₂.bottleneck
                ≤ (pbstApproxFactor k₂ : ℝ) * bottleneck (T.induce ((S₁ᶜ : Finset V) : Set V)) :=
                  hsol₂_T
              _ ≤ (pbstApproxFactor k : ℝ) * bottleneck T :=
                mul_le_mul hα2 (bottleneck_induce_le T S₁ᶜ) (bottleneck_nonneg _)
                  (Nat.cast_nonneg _)
        refine ⟨sol, hsol_T, fun opt => ?_⟩
        by_cases hcross : ∃ (c : Fin k) (a b : V),
            a ∈ opt.verts c ∧ b ∈ opt.verts c ∧ a ∈ S₁ ∧ b ∉ S₁
        · obtain ⟨c, a, b, haV, hbV, haS, hbS⟩ := hcross
          have hT_le : bottleneck T ≤ opt.bottleneck := by
            rw [← hlong]
            exact mst_edge_le_pbst_of_crosses hMST huv opt haV hbV haS hbS
          exact hsol_T.trans (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _))
        · push Not at hcross
          have hno : ∀ c : Fin k, opt.verts c ⊆ S₁ ∨ Disjoint (opt.verts c) S₁ := by
            intro c
            by_cases hex : ∃ a ∈ opt.verts c, a ∈ S₁
            · obtain ⟨a, haV, haS⟩ := hex
              exact Or.inl fun b hbV => hcross c a b haV hbV haS
            · push Not at hex
              exact Or.inr (Finset.disjoint_left.mpr fun a haV haS => hex a haV haS)
          let C₁ : Finset (Fin k) := Finset.univ.filter fun c => opt.verts c ⊆ S₁
          have hC₁_sub : ∀ c ∈ C₁, opt.verts c ⊆ S₁ := fun c hc => (Finset.mem_filter.mp hc).2
          have hC₁_disj : ∀ c ∉ C₁, Disjoint (opt.verts c) S₁ := fun c hc =>
            (hno c).resolve_left fun hsub => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hsub⟩)
          have hS₁_eq : C₁.biUnion opt.verts = S₁ := by
            ext x
            simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨c, hc, hxc⟩; exact hC₁_sub c hc hxc
            · intro hxS
              have hxU : x ∈ Finset.univ.biUnion opt.verts := by
                rw [pbst_biUnion_eq_univ opt hcard]; exact Finset.mem_univ x
              obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hxU
              by_cases hc : c ∈ C₁
              · exact ⟨c, hc, hxc⟩
              · exact absurd hxS (Finset.disjoint_left.mp (hC₁_disj c hc) hxc)
          have hC₁_card : C₁.card = k₁ := by
            have hc : S₁.card = C₁.card * n := by
              rw [← hS₁_eq, Finset.card_biUnion (fun a _ b _ h => opt.pairwiseDisjoint h)]
              simp [opt.cardVerts]
            have : C₁.card * n = k₁ * n := by rw [← hc, hk₁_eq, mul_comm]
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) this
          have hC₂_card : C₁ᶜ.card = k₂ := by
            rw [Finset.card_compl, Fintype.card_fin, hC₁_card]
          have hC₂_sub : ∀ c ∈ C₁ᶜ, opt.verts c ⊆ S₁ᶜ := fun c hc x hx =>
            Finset.mem_compl.mpr (Finset.disjoint_left.mp (hC₁_disj c (Finset.mem_compl.mp hc)) hx)
          obtain ⟨opt₁, hopt₁⟩ := exists_restricted_pbst opt S₁ C₁ hC₁_card hC₁_sub
          obtain ⟨opt₂, hopt₂⟩ := exists_restricted_pbst opt S₁ᶜ C₁ᶜ hC₂_card hC₂_sub
          refine hsol_le_max.trans (max_le ?_ ?_)
          · calc sol₁.bottleneck ≤ (pbstApproxFactor k₁ : ℝ) * opt₁.bottleneck := hsol₁_opt opt₁
              _ ≤ (pbstApproxFactor k : ℝ) * opt.bottleneck :=
                mul_le_mul hα1 hopt₁ opt₁.bottleneck_nonneg (Nat.cast_nonneg _)
          · calc sol₂.bottleneck ≤ (pbstApproxFactor k₂ : ℝ) * opt₂.bottleneck := hsol₂_opt opt₂
              _ ≤ (pbstApproxFactor k : ℝ) * opt.bottleneck :=
                mul_le_mul hα2 hopt₂ opt₂.bottleneck_nonneg (Nat.cast_nonneg _)
      · -- `¬ (n ∣ S₁.card)`: every feasible `opt` must cross `(S₁, S₁ᶜ)`, so `bottleneck T ≤ opt`.
        obtain ⟨sol, hdist⟩ := balanced_tree_partition hMST.1.2 hk hn hcard
        have hsol_T : sol.bottleneck ≤ (pbstApproxFactor k : ℝ) * bottleneck T := by
          rw [PBSTSolution.bottleneck_le_iff _
            (mul_nonneg (Nat.cast_nonneg _) (bottleneck_nonneg T))]
          intro c
          exact bottleneck_le_mul_of_forall_dist_le hMST.1.2.connected (hdist c)
        refine ⟨sol, hsol_T, fun opt => ?_⟩
        have hT_le : bottleneck T ≤ opt.bottleneck := by
          by_contra hlt
          have hno : ∀ c : Fin k, opt.verts c ⊆ S₁ ∨ Disjoint (opt.verts c) S₁ := by
            intro c
            by_cases hex : ∃ a ∈ opt.verts c, a ∈ S₁
            · obtain ⟨a, haV, haS⟩ := hex
              refine Or.inl fun b hbV => ?_
              by_contra hbS
              have hle := mst_edge_le_pbst_of_crosses hMST huv opt haV hbV haS hbS
              rw [hlong] at hle
              exact hlt hle
            · push Not at hex
              exact Or.inr (Finset.disjoint_left.mpr fun a haV haS => hex a haV haS)
          let C₁ : Finset (Fin k) := Finset.univ.filter fun c => opt.verts c ⊆ S₁
          have hS₁_eq : C₁.biUnion opt.verts = S₁ := by
            ext x
            simp only [Finset.mem_biUnion]
            constructor
            · rintro ⟨c, hc, hxc⟩; exact (Finset.mem_filter.mp hc).2 hxc
            · intro hxS
              have hxU : x ∈ Finset.univ.biUnion opt.verts := by
                rw [pbst_biUnion_eq_univ opt hcard]; exact Finset.mem_univ x
              obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.mp hxU
              by_cases hc : c ∈ C₁
              · exact ⟨c, hc, hxc⟩
              · have hdj := (hno c).resolve_left fun hs =>
                  hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hs⟩)
                exact absurd hxS (Finset.disjoint_left.mp hdj hxc)
          have hcard_S₁ : S₁.card = C₁.card * n := by
            rw [← hS₁_eq, Finset.card_biUnion (fun a _ b _ h => opt.pairwiseDisjoint h)]
            simp [opt.cardVerts]
          exact hdvd ⟨C₁.card, by rw [hcard_S₁, mul_comm]⟩
        exact hsol_T.trans (mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _))

/-- **Theorem 8 (`\label{PBST-thr}`, metric approximation guarantee)**: For every `k ≥ 1` (in
particular `k ≥ 2`) and `n ≥ 1`, every finite pseudometric space `V` of size `k * n` admits a
`k`-PBST solution `sol` with `sol.bottleneck ≤ pbstApproxFactor k * opt.bottleneck` for every
feasible `k`-PBST solution `opt` (`2`-approximation for `k = 2, 3`; `3`-approximation for
`k ≥ 4`). -/
theorem exists_kPBST_approx {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hcard : Fintype.card V = k * n) :
    ∃ sol : PBSTSolution V k n,
      ∀ opt : PBSTSolution V k n,
        sol.bottleneck ≤ (pbstApproxFactor k : ℝ) * opt.bottleneck := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.mul_pos hk hn)
  obtain ⟨T, hMST⟩ := exists_mst_complete V
  obtain ⟨sol, _, hopt⟩ := exists_kPBST_approx_of_mst hk hn hcard hMST
  exact ⟨sol, hopt⟩

/-! ### Section 1.2 TSP Extension: $k$-PTSP ($6$-approx for $k = 2, 3$; $9$-approx for $k \ge 4$) -/

/-- A feasible solution to the $k$-partition bottleneck TSP ($k$-PTSP) problem on `V`: `k`
pairwise vertex-disjoint bottleneck tours each visiting exactly `n` points. -/
@[ext]
structure PTSPSolution (V : Type*) (k n : ℕ) where
  /-- Vertex set of each of the `k` tours. -/
  verts : Fin k → Finset V
  /-- Bottleneck tour on each vertex set `verts c`. -/
  tour : ∀ c : Fin k, BottleneckTour (verts c)
  /-- The `k` tours are pairwise vertex-disjoint. -/
  pairwiseDisjoint : Pairwise fun c₁ c₂ => Disjoint (verts c₁) (verts c₂)
  /-- Each tour visits exactly `n` vertices. -/
  cardVerts : ∀ c : Fin k, (verts c).card = n

/-- Bottleneck of a $k$-PTSP solution: the maximum bottleneck over all `k` tours. -/
noncomputable def PTSPSolution.bottleneck {V : Type*} [PseudoMetricSpace V]
    {k n : ℕ} (sol : PTSPSolution V k n) : ℝ :=
  ((Finset.univ.sup fun c : Fin k => Real.toNNReal (sol.tour c).bottleneck : NNReal) : ℝ)

theorem PTSPSolution.bottleneck_tour_le {V : Type*} [PseudoMetricSpace V]
    {k n : ℕ} (sol : PTSPSolution V k n) (c : Fin k) :
    (sol.tour c).bottleneck ≤ sol.bottleneck := by
  have h1 : Real.toNNReal (sol.tour c).bottleneck ≤
      Finset.univ.sup (fun c : Fin k => Real.toNNReal (sol.tour c).bottleneck) :=
    Finset.le_sup (f := fun c : Fin k => Real.toNNReal (sol.tour c).bottleneck) (Finset.mem_univ c)
  have h2 : ((Real.toNNReal (sol.tour c).bottleneck : NNReal) : ℝ) ≤ sol.bottleneck := by
    exact_mod_cast h1
  rwa [Real.coe_toNNReal _ (sol.tour c).bottleneck_nonneg] at h2

/-- **Section 1.2 (`main.tex:139-141`)**: Converting each tree of the `k`-PBST solution from
**Theorem 8** into a bottleneck tour via Karaganis's theorem (`T³` is Hamiltonian) yields a
`3 * pbstApproxFactor k`-approximation (`6` for `k = 2, 3`, `9` for `k ≥ 4`) for metric
`k`-PTSP. -/
theorem exists_kPTSP_approx {V : Type*} [Fintype V] [PseudoMetricSpace V]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hcard : Fintype.card V = k * n) :
    ∃ sol : PTSPSolution V k n,
      ∀ opt : PTSPSolution V k n,
        sol.bottleneck ≤ (3 * (pbstApproxFactor k : ℝ)) * opt.bottleneck := by
  classical
  obtain ⟨pbst, hpbst⟩ := exists_kPBST_approx hk hn hcard
  have htour : ∀ c : Fin k, ∃ τ : BottleneckTour (pbst.verts c),
      τ.bottleneck ≤ 3 * bottleneck (pbst.tree c) := fun c =>
    exists_tour_of_isTree_le_three_mul (pbst.isTree c)
  let sol : PTSPSolution V k n :=
    { verts := pbst.verts
      tour := fun c => (htour c).choose
      pairwiseDisjoint := pbst.pairwiseDisjoint
      cardVerts := pbst.cardVerts }
  refine ⟨sol, fun opt => ?_⟩
  have htr_opt : ∀ c : Fin k, ∃ T : SimpleGraph (opt.verts c),
      T.IsTree ∧ bottleneck T ≤ (opt.tour c).bottleneck := by
    intro c
    have : Nonempty (opt.verts c) :=
      Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by rw [opt.cardVerts c]; omega))
    exact exists_isTree_of_tour_le (opt.tour c)
  let optTree : PBSTSolution V k n :=
    { verts := opt.verts
      tree := fun c => (htr_opt c).choose
      isTree := fun c => (htr_opt c).choose_spec.1
      pairwiseDisjoint := opt.pairwiseDisjoint
      cardVerts := opt.cardVerts }
  have hopt_le : optTree.bottleneck ≤ opt.bottleneck := by
    have hnn : 0 ≤ opt.bottleneck := NNReal.coe_nonneg _
    rw [PBSTSolution.bottleneck_le_iff _ hnn]
    intro c
    exact (htr_opt c).choose_spec.2.trans (opt.bottleneck_tour_le c)
  have hsol_le : sol.bottleneck ≤ 3 * pbst.bottleneck := by
    have hnn : 0 ≤ 3 * pbst.bottleneck := mul_nonneg (by norm_num) pbst.bottleneck_nonneg
    lift (3 * pbst.bottleneck) to NNReal using hnn with B hB
    rw [PTSPSolution.bottleneck, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro c _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sol.tour c).bottleneck_nonneg, hB]
    exact ((htour c).choose_spec).trans
      (mul_le_mul_of_nonneg_left (pbst.bottleneck_tree_le c) (by norm_num))
  calc sol.bottleneck ≤ 3 * pbst.bottleneck := hsol_le
    _ ≤ 3 * ((pbstApproxFactor k : ℝ) * optTree.bottleneck) :=
      mul_le_mul_of_nonneg_left (hpbst optTree) (by norm_num)
    _ ≤ 3 * ((pbstApproxFactor k : ℝ) * opt.bottleneck) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hopt_le (Nat.cast_nonneg _)) (by norm_num)
    _ = (3 * (pbstApproxFactor k : ℝ)) * opt.bottleneck := by ring

end Papers.arxiv_2111_05780
