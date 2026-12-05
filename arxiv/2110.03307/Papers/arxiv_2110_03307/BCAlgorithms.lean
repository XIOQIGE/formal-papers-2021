module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long
   Li, Hua Wang, Xiao-Dong Zhang, "Subtrees and BC-subtrees of maximum degree no more than k in
   trees", arXiv:2110.03307 (v1), https://arxiv.org/abs/2110.03307. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03307.BCOddEvenTheorems
public import Papers.arxiv_2110_03307.BCContraction
public import Papers.arxiv_2110_03307.BCEdgeSplit
public import Papers.arxiv_2110_03307.BCPathAndBase

/-!
# Recursive Algorithms for BC-Subtree Generating Functions of Bounded Degree

Recursive edge-splitting and leaf-contraction algorithms computing the generating functions for
BC-subtrees of maximum degree at most `k` in a finite weighted tree `T`, covering all BC-subtrees,
BC-subtrees containing a prescribed vertex `v_t`, and BC-subtrees containing two distinct vertices
`v_i, v_j`, together with full correctness proofs, initial-weight specializations, and exact-degree
count differences.

## Main declarations

- **Algorithm 5 (`Contract3` + `\label{equ:ntlongformule}`)**: `algBCGenFun`,
  `algBCGenFun_of_subsingleton`, `algBCGenFun_eq`, `algBCGenFun_edge_split`,
  `algBCGenFun_init_eq_lit`, `algBCGenFun_init_eq_count`, `algBCGenFun_init_succ_sub`.
- **Algorithm 6 (`Contract4` + `\label{equ:bcntlongformule}`)**: `algBCGenFunVert`,
  `algBCGenFunVert_of_subsingleton`, `algBCGenFunVert_eq`, `algBCGenFunVert_edge_split`,
  `algBCGenFunVert_init_eq_lit`, `algBCGenFunVert_init_eq_count`,
  `algBCGenFunVert_init_succ_sub`.
- **Algorithm 7 (`Contract5` + `\label{equ:bctwoverticeslongformule}`,
  `\label{equ:bc2twoverticeslongformule}`)**:
  `algBCGenFunTwoVerts`, `algBCGenFunTwoVerts_of_eq_path_even`,
  `algBCGenFunTwoVerts_of_eq_path_odd`, `algBCGenFunTwoVerts_eq`,
  `algBCGenFunTwoVerts_leaf_contraction`, `algBCGenFunTwoVerts_init_eq_lit`,
  `algBCGenFunTwoVerts_init_eq_count`, `algBCGenFunTwoVerts_init_succ_sub`.

## Source correspondence

Formalizes Section 5 (`\label{sec:algoforbcsubtree}`): Algorithm 5
(`\label{Algorithm:degereekbcsubtreenum}`, L865–905, `\label{equ:ntlongformule}`),
Algorithm 6 (`\label{Algorithm:BCsubtreenumaxfixedkcontavertex}`, L917–950,
`\label{equ:bcntlongformule}`), Algorithm 7 (`\label{Algorithm:BCsubtreenumaxfixedkconttwovertex}`,
L965–1015, `\label{equ:bctwoverticeslongformule}`, `\label{equ:bc2twoverticeslongformule}`),
and the exact-degree difference identity (L1017) of `ESandBCsdegk.tex` (`arXiv:2110.03307v1`).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### Private Termination and Tree Helpers -/

section Helpers

private lemma card_compl_singleton_lt {V : Type*} [Finite V] (u : V) :
    Nat.card ({u}ᶜ : Set V) < Nat.card V := by
  have h1 : ({u} : Set V).ncard + ({u}ᶜ : Set V).ncard = Nat.card V :=
    Set.ncard_add_ncard_compl {u}
  rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at h1
  omega

private lemma card_sector_lt {V : Type*} {T : SimpleGraph V} [Finite V] (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    Nat.card (hT.sector u v) < Nat.card V := by
  have hsum : (hT.sector u v).ncard + (hT.sector u v)ᶜ.ncard = Nat.card V :=
    Set.ncard_add_ncard_compl (hT.sector u v)
  have hpos : 0 < (hT.sector v u).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hT.self_mem_sector v u⟩
  rw [compl_sector_eq_sector hT huv.symm, ← Nat.card_coe_set_eq] at hsum
  omega

private lemma exists_adj_of_nontrivial {V : Type*} {T : SimpleGraph V} [Nontrivial V]
    (hT : T.IsTree) (v : V) : ∃ u : V, T.Adj u v := by
  obtain ⟨w, hwv⟩ := exists_ne v
  obtain ⟨p, _⟩ := hT.connected.exists_isPath v w
  cases p with
  | nil => exact absurd rfl hwv
  | @cons _ u _ hvu _ => exact ⟨u, hvu.symm⟩

private lemma not_exists_isLeaf_of_eq_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v_i v_j : V} (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support) :
    ¬ ∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j := by
  rintro ⟨u, hu, hui, huj⟩
  obtain ⟨v, huv⟩ := hu.nonempty_neighborSet
  have hu_path : u ∈ (hT.pathSubgraph v_i v_j).verts :=
    hT.mem_verts_pathSubgraph_iff.mpr (hpath u)
  have hp_tree := hT.isSubtree_pathSubgraph v_i v_j
  have hvi_path : v_i ∈ (hT.pathSubgraph v_i v_j).verts :=
    hT.left_mem_verts_pathSubgraph v_i v_j
  have hvj_path : v_j ∈ (hT.pathSubgraph v_i v_j).verts :=
    hT.right_mem_verts_pathSubgraph v_i v_j
  obtain ⟨q₁, _⟩ := hp_tree.isTree.connected.exists_isPath ⟨u, hu_path⟩ ⟨v_i, hvi_path⟩
  cases q₁ with
  | nil => exact absurd rfl hui
  | @cons _ x₁ _ hux₁ _ =>
    have hx₁_eq : x₁.1 = v := hu.eq_of_adj ((hT.pathSubgraph v_i v_j).adj_sub hux₁) huv
    have hv_path : v ∈ (hT.pathSubgraph v_i v_j).verts := hx₁_eq ▸ x₁.2
    have hdel : ((hT.pathSubgraph v_i v_j).deleteVerts {u}).IsSubtree :=
      (attachLeaf_deleteVerts_eq hT hu huv hp_tree hu_path hv_path).1
    have hle := hT.pathSubgraph_le_of_isSubtree hdel ⟨hvi_path, hui.symm⟩ ⟨hvj_path, huj.symm⟩
    exact absurd (hle.1 hu_path).2 (not_not.mpr rfl)

end Helpers

/-! ### 1. Recursive Edge-Splitting Algorithm for All BC-Subtrees -/

section Algorithm5

/-- Recursive edge-splitting algorithm computing the BC-subtree generating function
`F_{BC_{≤ k}}(T; f, g)` of a finite weighted tree `T` by decomposing across an edge `s(u, p)`
into complementary sector subtrees `T_u` and `T_p` and calling `algOddRootGenFun` and
`algEvenRootGenFun` on each side. -/
noncomputable def algBCGenFun {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) : R :=
  let _ := Classical.propDecidable (Subsingleton V)
  if hsub : Subsingleton V then 0
  else
    have _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let p := hT.nonempty.some
    let hex := exists_adj_of_nontrivial hT p
    let u := Classical.choose hex
    let Tu := T.induce (hT.sector p u)
    let Tp := T.induce (hT.sector u p)
    have hTu : Tu.IsTree := isTree_induce_sector hT u p
    have hTp : Tp.IsTree := isTree_induce_sector hT p u
    algBCGenFun Tu hTu k (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
    algBCGenFun Tp hTp k (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
    ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
        algOddRootGenFun Tp hTp k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨p, hT.self_mem_sector u p⟩ i else 0) *
      (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
        algEvenRootGenFun Tu hTu k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨u, hT.self_mem_sector p u⟩ i else 0) +
     (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
        algEvenRootGenFun Tp hTp k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨p, hT.self_mem_sector u p⟩ i else 0) *
      (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
        algOddRootGenFun Tu hTu k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨u, hT.self_mem_sector p u⟩ i else 0)) * g s(u, p)
termination_by Nat.card V
decreasing_by
  · exact card_sector_lt hT (Classical.choose_spec hex).symm
  · exact card_sector_lt hT (Classical.choose_spec hex)

/-- Base-case unfolding of `algBCGenFun` on a single-vertex tree. -/
theorem algBCGenFun_of_subsingleton {V : Type*} (T : SimpleGraph V) [Finite V] [Subsingleton V]
    {R : Type*} [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) :
    algBCGenFun T hT k fo fe g = 0 := by
  let _ := Classical.propDecidable (Subsingleton V)
  rw [algBCGenFun]
  split_ifs
  rfl

/-- Correctness of `algBCGenFun`: on every finite weighted tree, it computes
`bcGenFun T k fo fe g`. -/
theorem algBCGenFun_eq {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*} [CommSemiring R]
    (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    algBCGenFun T hT k fo fe g = bcGenFun T k fo fe g := by
  let _ := Classical.propDecidable (Subsingleton V)
  rw [algBCGenFun]
  split_ifs with hsub
  · exact (bcGenFun_of_subsingleton k fo fe g).symm
  · dsimp only
    have _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let p := hT.nonempty.some
    let hex := exists_adj_of_nontrivial hT p
    let u := Classical.choose hex
    have hup : T.Adj u p := Classical.choose_spec hex
    let Tu := T.induce (hT.sector p u)
    let Tp := T.induce (hT.sector u p)
    have hTu : Tu.IsTree := isTree_induce_sector hT u p
    have hTp : Tp.IsTree := isTree_induce_sector hT p u
    have ihu := algBCGenFun_eq Tu hTu k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
      (fun e ↦ g (e.map Subtype.val))
    have ihp := algBCGenFun_eq Tp hTp k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
      (fun e ↦ g (e.map Subtype.val))
    rw [ihu, ihp]
    simp only [algOddRootGenFun_eq, algEvenRootGenFun_eq]
    exact (bcGenFun_edge_split hT hup k fo fe g).symm
termination_by Nat.card V
decreasing_by
  · exact card_sector_lt hT hup.symm
  · exact card_sector_lt hT hup

/-- Edge-splitting invariance of `algBCGenFun` along any edge `T.Adj u v`. -/
theorem algBCGenFun_edge_split {V : Type*} {T : SimpleGraph V} [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    algBCGenFun T hT k fo fe g =
      algBCGenFun (T.induce (hT.sector v u)) (isTree_induce_sector hT u v) k
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      algBCGenFun (T.induce (hT.sector u v)) (isTree_induce_sector hT v u) k
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          algOddRootGenFun (T.induce (hT.sector u v)) (isTree_induce_sector hT v u) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          algEvenRootGenFun (T.induce (hT.sector v u)) (isTree_induce_sector hT u v) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          algEvenRootGenFun (T.induce (hT.sector u v)) (isTree_induce_sector hT v u) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          algOddRootGenFun (T.induce (hT.sector v u)) (isTree_induce_sector hT u v) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0)) * g s(u, v) := by
  simp only [algBCGenFun_eq, algOddRootGenFun_eq, algEvenRootGenFun_eq]
  exact bcGenFun_edge_split hT huv k fo fe g

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `algBCGenFun` evaluates to the literal
BC-subtree generating function `bcGenFunLit`. -/
theorem algBCGenFun_init_eq_lit {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (y : R) (g : Sym2 V → R) :
    algBCGenFun T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g =
      bcGenFunLit T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g := by
  rw [algBCGenFun_eq, bcGenFun_init_eq_lit hT]

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `algBCGenFun` returns the
count `bcCount T k` of BC-subtrees with maximum degree at most `k`. -/
theorem algBCGenFun_init_eq_count {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) :
    algBCGenFun (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      (bcCount T k : R) := by
  rw [algBCGenFun_eq, bcGenFun_init_eq_count hT]

/-- Over a commutative ring `R`, the difference between `algBCGenFun` at `k + 1` and `k` on unit
initial weights counts the BC-subtrees of `T` with exact maximum degree `k + 1`. -/
theorem algBCGenFun_init_succ_sub {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommRing R] (hT : T.IsTree) (k : ℕ) :
    algBCGenFun (R := R) T hT (k + 1)
        (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) -
      algBCGenFun (R := R) T hT k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      ((subgraphFinset {H : T.Subgraph |
        IsBCSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H}).card : R) := by
  rw [algBCGenFun_eq, algBCGenFun_eq]
  exact bcGenFun_init_succ_sub hT k

end Algorithm5

/-! ### 2. Recursive Edge-Splitting Algorithm for BC-Subtrees Containing a Fixed Vertex -/

section Algorithm6

/-- Recursive edge-splitting algorithm computing the BC-subtree generating function
`F_{BC_{≤ k}}(T; f, g; v_t)` for BC-subtrees containing a prescribed vertex `v_t`, by removing an
incident edge `s(v_tmp, v_t)`, adding the crossing odd/even rooted product, and recursing on the
`v_t`-sector. -/
noncomputable def algBCGenFunVert {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (v_t : V) : R :=
  let _ := Classical.propDecidable (Subsingleton V)
  if hsub : Subsingleton V then 0
  else
    have _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let hex := exists_adj_of_nontrivial hT v_t
    let v_tmp := Classical.choose hex
    let Tvt := T.induce (hT.sector v_tmp v_t)
    let Tvtmp := T.induce (hT.sector v_t v_tmp)
    have hTvt : Tvt.IsTree := isTree_induce_sector hT v_t v_tmp
    have hTvtmp : Tvtmp.IsTree := isTree_induce_sector hT v_tmp v_t
    algBCGenFunVert Tvt hTvt k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_t, hT.self_mem_sector v_tmp v_t⟩ +
    ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
        algOddRootGenFun Tvt hTvt k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨v_t, hT.self_mem_sector v_tmp v_t⟩ i else 0) *
      (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
        algEvenRootGenFun Tvtmp hTvtmp k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨v_tmp, hT.self_mem_sector v_t v_tmp⟩ i else 0) +
     (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
        algEvenRootGenFun Tvt hTvt k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨v_t, hT.self_mem_sector v_tmp v_t⟩ i else 0) *
      (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
        algOddRootGenFun Tvtmp hTvtmp k
          (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
          ⟨v_tmp, hT.self_mem_sector v_t v_tmp⟩ i else 0)) * g s(v_tmp, v_t)
termination_by Nat.card V
decreasing_by
  exact card_sector_lt hT (Classical.choose_spec hex)

/-- Base-case unfolding of `algBCGenFunVert` on a single-vertex tree. -/
theorem algBCGenFunVert_of_subsingleton {V : Type*} (T : SimpleGraph V) [Finite V]
    [Subsingleton V] {R : Type*} [CommSemiring R] (hT : T.IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v_t : V) :
    algBCGenFunVert T hT k fo fe g v_t = 0 := by
  let _ := Classical.propDecidable (Subsingleton V)
  rw [algBCGenFunVert]
  split_ifs
  rfl

/-- Correctness of `algBCGenFunVert`: on every finite weighted tree, it computes
`bcGenFunVert T k fo fe g v_t`. -/
theorem algBCGenFunVert_eq {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (v_t : V) :
    algBCGenFunVert T hT k fo fe g v_t = bcGenFunVert T k fo fe g v_t := by
  let _ := Classical.propDecidable (Subsingleton V)
  rw [algBCGenFunVert]
  split_ifs with hsub
  · exact (bcGenFunVert_of_subsingleton k fo fe g v_t).symm
  · dsimp only
    have _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let hex := exists_adj_of_nontrivial hT v_t
    let v_tmp := Classical.choose hex
    have hvt : T.Adj v_tmp v_t := Classical.choose_spec hex
    let Tvt := T.induce (hT.sector v_tmp v_t)
    have hTvt : Tvt.IsTree := isTree_induce_sector hT v_t v_tmp
    have ih := algBCGenFunVert_eq Tvt hTvt k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_t, hT.self_mem_sector v_tmp v_t⟩
    rw [ih]
    simp only [algOddRootGenFun_eq, algEvenRootGenFun_eq]
    exact (bcGenFunVert_edge_split hT hvt k fo fe g).symm
termination_by Nat.card V
decreasing_by
  exact card_sector_lt hT hvt

/-- Edge-splitting invariance of `algBCGenFunVert` along any incident edge `T.Adj u v`. -/
theorem algBCGenFunVert_edge_split {V : Type*} {T : SimpleGraph V} [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    algBCGenFunVert T hT k fo fe g v =
      algBCGenFunVert (T.induce (hT.sector u v)) (isTree_induce_sector hT v u) k
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨v, hT.self_mem_sector u v⟩ +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          algOddRootGenFun (T.induce (hT.sector u v)) (isTree_induce_sector hT v u) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          algEvenRootGenFun (T.induce (hT.sector v u)) (isTree_induce_sector hT u v) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          algEvenRootGenFun (T.induce (hT.sector u v)) (isTree_induce_sector hT v u) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨v, hT.self_mem_sector u v⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          algOddRootGenFun (T.induce (hT.sector v u)) (isTree_induce_sector hT u v) k
            (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
            ⟨u, hT.self_mem_sector v u⟩ i else 0)) * g s(u, v) := by
  simp only [algBCGenFunVert_eq, algOddRootGenFun_eq, algEvenRootGenFun_eq]
  exact bcGenFunVert_edge_split hT huv k fo fe g

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `algBCGenFunVert` evaluates to the literal
vertex-containing BC-subtree generating function `bcGenFunLitVert`. -/
theorem algBCGenFunVert_init_eq_lit {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (v_t : V) (y : R) (g : Sym2 V → R) :
    algBCGenFunVert T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_t =
      bcGenFunLitVert T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_t := by
  rw [algBCGenFunVert_eq, bcGenFunVert_def, bcGenFunLitVert_def,
    bcGenFunContaining_init_eq_lit hT]

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `algBCGenFunVert` returns the
count `bcCountContaining T k {v_t}` of BC-subtrees containing `v_t` with maximum degree at most
`k`. -/
theorem algBCGenFunVert_init_eq_count {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (v_t : V) :
    algBCGenFunVert (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v_t =
      (bcCountContaining T k {v_t} : R) := by
  rw [algBCGenFunVert_eq, bcGenFunVert_def, bcGenFunContaining_init_eq_count hT]

/-- Over a commutative ring `R`, the difference between `algBCGenFunVert` at `k + 1` and `k` on
unit initial weights counts BC-subtrees containing `v_t` with exact maximum degree `k + 1`. -/
theorem algBCGenFunVert_init_succ_sub {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommRing R] (hT : T.IsTree) (k : ℕ) (v_t : V) :
    algBCGenFunVert (R := R) T hT (k + 1)
        (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) v_t -
      algBCGenFunVert (R := R) T hT k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v_t =
      ((subgraphFinset {H : T.Subgraph |
        IsBCSubtreeMaxDegContaining T (k + 1) {v_t} H ∧ ¬ maxDegLe k H}).card : R) := by
  rw [algBCGenFunVert_eq, algBCGenFunVert_eq, bcGenFunVert_def, bcGenFunVert_def]
  exact bcGenFunContaining_init_succ_sub hT k {v_t}

end Algorithm6

/-! ### 3. Recursive Leaf-Contraction Algorithm for BC-Subtrees Containing Two Fixed Vertices -/

section Algorithm7

/-- Recursive leaf-contraction algorithm computing the BC-subtree generating function
`F_{BC_{≤ k}}(T; f, g; v_i, v_j)` for BC-subtrees containing two distinct vertices `v_i ≠ v_j`,
by contracting pendant vertices outside `{v_i, v_j}` until only the unique `v_i`–`v_j` path
remains, and then evaluating the even- or odd-length path formula. -/
noncomputable def algBCGenFunTwoVerts {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (v_i v_j : V) (hvij : v_i ≠ v_j) : R :=
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  let _ := Classical.decEq V
  if hex : ∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j then
    let u := Classical.choose hex
    have hu : T.IsLeaf u := (Classical.choose_spec hex).1
    have hui : u ≠ v_i := (Classical.choose_spec hex).2.1
    have huj : u ≠ v_j := (Classical.choose_spec hex).2.2
    let v := Classical.choose hu.nonempty_neighborSet
    algBCGenFunTwoVerts (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hui.symm⟩ ⟨v_j, huj.symm⟩
      (fun h ↦ hvij (congrArg Subtype.val h))
  else
    let p := hT.uniquePath v_i v_j
    let l := p.length
    if Even l then
      (∏ r ∈ Finset.range l, g s(p.getVert r, p.getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 * sumPosLe (fo v_j) 1 *
          (∏ r ∈ Finset.Ico 1 l,
            if Even r then sumLe (fo (p.getVert r)) 2 else sumLe (fe (p.getVert r)) 2) +
         sumLe (fe v_i) 1 * sumLe (fe v_j) 1 *
          (∏ r ∈ Finset.Ico 1 l,
            if Even r then sumLe (fe (p.getVert r)) 2 else sumLe (fo (p.getVert r)) 2))
    else
      (∏ r ∈ Finset.range l, g s(p.getVert r, p.getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 * sumLe (fe v_j) 1 *
          (∏ r ∈ Finset.Ico 1 l,
            if Even r then sumLe (fo (p.getVert r)) 2 else sumLe (fe (p.getVert r)) 2) +
         sumLe (fe v_i) 1 * sumPosLe (fo v_j) 1 *
          (∏ r ∈ Finset.Ico 1 l,
            if Even r then sumLe (fe (p.getVert r)) 2 else sumLe (fo (p.getVert r)) 2))
termination_by Nat.card V
decreasing_by
  exact card_compl_singleton_lt _

/-- Base-case unfolding of `algBCGenFunTwoVerts` when `T` equals the unique `v_i`–`v_j` path of
even length. -/
theorem algBCGenFunTwoVerts_of_eq_path_even {V : Type*} (T : SimpleGraph V) [Finite V]
    {R : Type*} [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) {v_i v_j : V} (hvij : v_i ≠ v_j)
    (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support)
    (heven : Even (hT.uniquePath v_i v_j).length) :
    algBCGenFunTwoVerts T hT k fo fe g v_i v_j hvij =
      (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
        g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 * sumPosLe (fo v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2) +
         sumLe (fe v_i) 1 * sumLe (fe v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2)) := by
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  rw [algBCGenFunTwoVerts]
  split_ifs with hex
  · exact absurd hex (not_exists_isLeaf_of_eq_path hT hpath)
  · simp [heven]

/-- Base-case unfolding of `algBCGenFunTwoVerts` when `T` equals the unique `v_i`–`v_j` path of
odd length. -/
theorem algBCGenFunTwoVerts_of_eq_path_odd {V : Type*} (T : SimpleGraph V) [Finite V]
    {R : Type*} [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) {v_i v_j : V} (hvij : v_i ≠ v_j)
    (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support)
    (hodd : Odd (hT.uniquePath v_i v_j).length) :
    algBCGenFunTwoVerts T hT k fo fe g v_i v_j hvij =
      (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
        g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 * sumLe (fe v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2) +
         sumLe (fe v_i) 1 * sumPosLe (fo v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2)) := by
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  rw [algBCGenFunTwoVerts]
  split_ifs with hex
  · exact absurd hex (not_exists_isLeaf_of_eq_path hT hpath)
  · have hne : ¬ Even (hT.uniquePath v_i v_j).length := Nat.not_even_iff_odd.mpr hodd
    simp [hne]

/-- Correctness of `algBCGenFunTwoVerts`: on every finite weighted tree and distinct vertices
`v_i ≠ v_j`, it computes `bcGenFunTwoVerts T k fo fe g v_i v_j`. -/
theorem algBCGenFunTwoVerts_eq {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (fo fe : V → Fin (k + 1) → R)
    (g : Sym2 V → R) (v_i v_j : V) (hvij : v_i ≠ v_j) :
    algBCGenFunTwoVerts T hT k fo fe g v_i v_j hvij = bcGenFunTwoVerts T k fo fe g v_i v_j := by
  let _ := Classical.propDecidable (∃ u : V, T.IsLeaf u ∧ u ≠ v_i ∧ u ≠ v_j)
  let _ := Classical.decEq V
  rw [algBCGenFunTwoVerts]
  split_ifs with hex
  · dsimp only
    let u := Classical.choose hex
    have hu : T.IsLeaf u := (Classical.choose_spec hex).1
    have hui : u ≠ v_i := (Classical.choose_spec hex).2.1
    have huj : u ≠ v_j := (Classical.choose_spec hex).2.2
    let v := Classical.choose hu.nonempty_neighborSet
    have huv : T.Adj u v := Classical.choose_spec hu.nonempty_neighborSet
    rw [algBCGenFunTwoVerts_eq (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
      (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
      (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hui.symm⟩ ⟨v_j, huj.symm⟩
      (fun h ↦ hvij (congrArg Subtype.val h)),
      ← bcGenFunTwoVerts_leaf_contraction hT hu huv hui.symm huj.symm hvij k fo fe g]
  · have hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support := by
      rcases exists_isLeaf_not_mem_pair_or_eq_path hT v_i v_j with h | h
      · exact absurd h hex
      · exact h
    dsimp only
    split_ifs with heven
    · exact (bcGenFunTwoVerts_of_eq_path_even hT hvij hpath heven k fo fe g).symm
    · have hodd : Odd (hT.uniquePath v_i v_j).length := Nat.not_even_iff_odd.mp heven
      exact (bcGenFunTwoVerts_of_eq_path_odd hT hvij hpath hodd k fo fe g).symm
termination_by Nat.card V
decreasing_by
  exact card_compl_singleton_lt _

/-- Leaf-contraction invariance of `algBCGenFunTwoVerts` along any leaf `u ∉ {v_i, v_j}`. -/
theorem algBCGenFunTwoVerts_leaf_contraction {V : Type*} {T : SimpleGraph V} [Finite V]
    {R : Type*} [CommSemiring R] (hT : T.IsTree) {u v : V} (hu : T.IsLeaf u) (huv : T.Adj u v)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) {v_i v_j : V}
    (hvi : v_i ≠ u) (hvj : v_j ≠ u) (hvij : v_i ≠ v_j) [DecidableEq V] :
    algBCGenFunTwoVerts T hT k fo fe g v_i v_j hvij =
      algBCGenFunTwoVerts (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_singleton hT hu) k
        (bcContractOdd fo fe g u v) (bcContractEven fo fe g u v)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩
        (fun h ↦ hvij (congrArg Subtype.val h)) := by
  rw [algBCGenFunTwoVerts_eq, algBCGenFunTwoVerts_eq]
  exact bcGenFunTwoVerts_leaf_contraction hT hu huv hvi hvj hvij k fo fe g

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `algBCGenFunTwoVerts` evaluates to the
literal two-vertex BC-subtree generating function `bcGenFunLitTwoVerts`. -/
theorem algBCGenFunTwoVerts_init_eq_lit {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (v_i v_j : V) (hvij : v_i ≠ v_j)
    (y : R) (g : Sym2 V → R) :
    algBCGenFunTwoVerts T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_i v_j hvij =
      bcGenFunLitTwoVerts T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v_i v_j := by
  rw [algBCGenFunTwoVerts_eq, bcGenFunTwoVerts_def, bcGenFunLitTwoVerts_def,
    bcGenFunContaining_init_eq_lit hT]

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `algBCGenFunTwoVerts` returns
the count `bcCountContaining T k {v_i, v_j}` of BC-subtrees containing `v_i` and `v_j` with
maximum degree at most `k`. -/
theorem algBCGenFunTwoVerts_init_eq_count {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommSemiring R] (hT : T.IsTree) (k : ℕ) (v_i v_j : V) (hvij : v_i ≠ v_j) :
    algBCGenFunTwoVerts (R := R) T hT k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1)
        v_i v_j hvij =
      (bcCountContaining T k {v_i, v_j} : R) := by
  rw [algBCGenFunTwoVerts_eq, bcGenFunTwoVerts_def, bcGenFunContaining_init_eq_count hT]

/-- Over a commutative ring `R`, the difference between `algBCGenFunTwoVerts` at `k + 1` and `k`
on unit initial weights counts BC-subtrees containing `v_i` and `v_j` with exact maximum degree
`k + 1`. -/
theorem algBCGenFunTwoVerts_init_succ_sub {V : Type*} (T : SimpleGraph V) [Finite V] {R : Type*}
    [CommRing R] (hT : T.IsTree) (k : ℕ) (v_i v_j : V) (hvij : v_i ≠ v_j) :
    algBCGenFunTwoVerts (R := R) T hT (k + 1)
        (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) v_i v_j hvij -
      algBCGenFunTwoVerts (R := R) T hT k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v_i v_j hvij =
      ((subgraphFinset {H : T.Subgraph |
        IsBCSubtreeMaxDegContaining T (k + 1) {v_i, v_j} H ∧ ¬ maxDegLe k H}).card : R) := by
  rw [algBCGenFunTwoVerts_eq, algBCGenFunTwoVerts_eq, bcGenFunTwoVerts_def, bcGenFunTwoVerts_def]
  exact bcGenFunContaining_init_succ_sub hT k {v_i, v_j}

end Algorithm7

end Papers.arxiv_2110_03307
