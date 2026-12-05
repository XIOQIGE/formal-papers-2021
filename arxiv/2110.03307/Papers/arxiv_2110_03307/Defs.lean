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

public import Papers.arxiv_2110_03307.WeightShift
public import Papers.arxiv_2110_03307.TreeTools

/-!
# Generating Functions and Weights for Degree-Bounded Subtrees and BC-Subtrees

Core definitions from Section 2 (`Sec:Terminology`) and contraction weight updates from
Sections 3 and 5 (`sec:theojustifica`, `sec:algoforbcsubtree`) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`), together with base
simplification, induced-subgraph transfer, and initial-weight specialization lemmas.

## Main declarations

- **Finset helpers**: `vertFinset`, `edgeFinset`, `subgraphFinset`.
- **Subtree predicates & weights**: `maxDegLe`, `IsSubtreeMaxDeg`, `IsSubtreeMaxDegContaining`,
  `subtreeWeight`, `subtreeGenFun`, `subtreeGenFunContaining`, `subtreeGenFunVert`,
  `subtreeGenFunTwoVerts`, `subtreeCount`, `subtreeCountContaining`, `subtreeContractWeight`.
- **Odd/even rooted subtrees & weights**: `IsOddRootedSubtree` (repaired `L(T_1) \ {v}`),
  `IsOddRootedSubtreeLit` (literal `L(T_1)`), `IsEvenRootedSubtree`, `bcVertFactor`,
  `oddRootWeight`, `evenRootWeight`, `oddRootGenFun`, `evenRootGenFun`, `oddRootGenFunRestricted`,
  `evenRootGenFunRestricted`, `bcContractOdd`, `bcContractEven`.
- **BC-subtrees & weights**: `IsBCSubtree`, `IsBCSubtreeMaxDeg`, `IsBCSubtreeMaxDegContaining`,
  `bcHalfWeight`, `bcWeight`, `bcWeight_eq_of_base`, `bcGenFun`, `bcGenFunContaining`,
  `bcGenFunVert`, `bcGenFunTwoVerts`, `bcGenFunLit`, `bcGenFunLitContaining`, `bcGenFunLitVert`,
  `bcGenFunLitTwoVerts`, `bcCount`, `bcCountContaining`.
- **Initial-weight specializations**: `subtreeGenFun_init_eq_count`,
  `oddRootGenFun_init_eq_restricted`, `evenRootGenFun_init_eq_restricted`,
  `bcGenFun_init_eq_lit`, `bcGenFunContaining_init_eq_lit`, `bcGenFun_init_eq_count`.

## Source correspondence

Formalizes Section 2 (`Sec:Terminology`, L169–290), Eq. (1) (`equ:genertreetrans`, L296–302),
and the BC-subtree contraction weight rules (L546–562) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`).

## Formalization notes

See `Papers/arxiv-2110.03307/README.md` (`## Formalization Notes`) regarding
`IsOddRootedSubtreeLit` (L186–190), restricted vs full odd/even generating functions (L244–246),
and extended vs literal BC-subtree generating functions (L269, L274).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 1. Finite Vertex, Edge, and Subgraph Sets -/

section FinsetHelpers

variable {V : Type*} {T : SimpleGraph V}

/-- Finite vertex set `V(H)` of a subgraph `H` on a finite vertex type `V`. -/
noncomputable def vertFinset [Finite V] (H : T.Subgraph) : Finset V :=
  (Set.toFinite H.verts).toFinset

/-- Finite edge set `E(H)` of a subgraph `H` on a finite vertex type `V`. -/
noncomputable def edgeFinset [Finite V] (H : T.Subgraph) : Finset (Sym2 V) :=
  (Set.toFinite H.edgeSet).toFinset

/-- Finite set of subgraphs corresponding to a subset `S : Set T.Subgraph`. -/
noncomputable def subgraphFinset [Finite V] (S : Set T.Subgraph) : Finset T.Subgraph :=
  let _ : Finite T.Subgraph := finite_subgraph T
  (Set.toFinite S).toFinset

@[simp]
theorem mem_vertFinset [Finite V] {H : T.Subgraph} {v : V} :
    v ∈ vertFinset H ↔ v ∈ H.verts := by
  simp [vertFinset]

@[simp]
theorem mem_edgeFinset [Finite V] {H : T.Subgraph} {e : Sym2 V} :
    e ∈ edgeFinset H ↔ e ∈ H.edgeSet := by
  simp [edgeFinset]

@[simp]
theorem mem_subgraphFinset [Finite V] {S : Set T.Subgraph} {H : T.Subgraph} :
    H ∈ subgraphFinset S ↔ H ∈ S := by
  simp [subgraphFinset]

theorem vertFinset_singleton [Finite V] (T : SimpleGraph V) (v : V) :
    vertFinset (T.singletonSubgraph v) = {v} := by
  ext x; simp

theorem edgeFinset_singleton [Finite V] (T : SimpleGraph V) (v : V) :
    edgeFinset (T.singletonSubgraph v) = ∅ := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    simp

theorem subgraphDegree_singleton (T : SimpleGraph V) (v : V) :
    subgraphDegree (T.singletonSubgraph v) v = 0 := by
  have hnb : (T.singletonSubgraph v).neighborSet v = ∅ := by
    ext w; simp
  rw [subgraphDegree_def, hnb, Set.ncard_empty]

theorem vertFinset_attachLeaf [Finite V] [DecidableEq V] {u v : V} (huv : T.Adj u v)
    {H : T.Subgraph} (hv : v ∈ H.verts) :
    vertFinset (attachLeaf T u v huv H) = insert u (vertFinset H) := by
  ext x; simp [attachLeaf_verts huv hv]

theorem edgeFinset_attachLeaf [Finite V] [DecidableEq V] {u v : V} (huv : T.Adj u v)
    (H : T.Subgraph) :
    edgeFinset (attachLeaf T u v huv H) = insert s(u, v) (edgeFinset H) := by
  ext e; simp [attachLeaf_edgeSet huv H]

theorem vertFinset_liftInduceSubgraph [Finite V] {s : Set V} (H : (T.induce s).Subgraph) :
    vertFinset (liftInduceSubgraph T s H) =
      (vertFinset H).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x
  simp only [mem_vertFinset, mem_verts_liftInduceSubgraph, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hx, hH⟩; exact ⟨⟨x, hx⟩, hH, rfl⟩
  · rintro ⟨⟨y, hy⟩, hH, rfl⟩; exact ⟨hy, hH⟩

theorem edgeFinset_liftInduceSubgraph [Finite V] {s : Set V} (H : (T.induce s).Subgraph) :
    edgeFinset (liftInduceSubgraph T s H) =
      (edgeFinset H).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
  ext e
  induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, Subgraph.mem_edgeSet, liftInduceSubgraph_def, Subgraph.map_adj,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact ⟨s(x, y), hxy, rfl⟩
    · rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with | _ x y =>
        change s(x.1, y.1) = s(a, b) at hmap
        rw [Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x, y, he', rfl, rfl⟩
        · exact ⟨y, x, he'.symm, rfl, rfl⟩

end FinsetHelpers

/-! ### 2. Subtrees of Maximum Degree `≤ k` and Their Generating Functions -/

section SubtreeDefs

variable {V : Type*} {R : Type*} [CommSemiring R]

/-- A subgraph `H` has maximum degree at most `k` if every vertex `v ∈ V(H)` has degree `≤ k`. -/
def maxDegLe {T : SimpleGraph V} (k : ℕ) (H : T.Subgraph) : Prop :=
  ∀ v ∈ H.verts, subgraphDegree H v ≤ k

/-- The predicate `H ∈ S_{≤ k}(T)`: `H` is a subtree of `T` with maximum degree at most `k`. -/
def IsSubtreeMaxDeg (T : SimpleGraph V) (k : ℕ) (H : T.Subgraph) : Prop :=
  H.IsSubtree ∧ maxDegLe k H

/-- The predicate `H ∈ S_{≤ k}(T; V_S)`: `H ∈ S_{≤ k}(T)` and `V_S ⊆ V(H)`. -/
def IsSubtreeMaxDegContaining (T : SimpleGraph V) (k : ℕ) (V_S : Set V) (H : T.Subgraph) : Prop :=
  IsSubtreeMaxDeg T k H ∧ V_S ⊆ H.verts

theorem maxDegLe_def {T : SimpleGraph V} (k : ℕ) (H : T.Subgraph) :
    maxDegLe k H ↔ ∀ v ∈ H.verts, subgraphDegree H v ≤ k := Iff.rfl

theorem isSubtreeMaxDeg_def (T : SimpleGraph V) (k : ℕ) (H : T.Subgraph) :
    IsSubtreeMaxDeg T k H ↔ H.IsSubtree ∧ maxDegLe k H := Iff.rfl

theorem isSubtreeMaxDegContaining_def (T : SimpleGraph V) (k : ℕ) (V_S : Set V) (H : T.Subgraph) :
    IsSubtreeMaxDegContaining T k V_S H ↔ IsSubtreeMaxDeg T k H ∧ V_S ⊆ H.verts := Iff.rfl

theorem isSubtreeMaxDeg_singleton (T : SimpleGraph V) (k : ℕ) (v : V) :
    IsSubtreeMaxDeg T k (T.singletonSubgraph v) := by
  refine ⟨Subgraph.isSubtree_singletonSubgraph T v, fun w hw ↦ ?_⟩
  rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw
  subst hw
  rw [subgraphDegree_singleton]
  exact Nat.zero_le k

theorem isSubtreeMaxDeg_liftInduceSubgraph_iff {T : SimpleGraph V} {s : Set V} {k : ℕ}
    {H : (T.induce s).Subgraph} :
    IsSubtreeMaxDeg T k (liftInduceSubgraph T s H) ↔ IsSubtreeMaxDeg (T.induce s) k H := by
  refine and_congr liftInduceSubgraph_isSubtree_iff ?_
  constructor
  · intro h v hv
    have hv' : v.1 ∈ (liftInduceSubgraph T s H).verts :=
      mem_verts_liftInduceSubgraph.mpr ⟨v.2, hv⟩
    simpa [liftInduceSubgraph_subgraphDegree] using h v.1 hv'
  · intro h w hw
    obtain ⟨hws, hwH⟩ := mem_verts_liftInduceSubgraph.mp hw
    simpa [liftInduceSubgraph_subgraphDegree H ⟨w, hws⟩] using h ⟨w, hws⟩ hwH

/-- Max-`k`-degree subtree weight `ω_k(T_s)` (Section 2, L206):
`(∏_{v ∈ V(H)} ∑_{i=0}^{k - deg_H(v)} f(v)_i) * ∏_{e ∈ E(H)} g(e)`. -/
noncomputable def subtreeWeight [Finite V] {T : SimpleGraph V} (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (H : T.Subgraph) : R :=
  (∏ v ∈ vertFinset H, sumLe (f v) (subgraphDegree H v)) * ∏ e ∈ edgeFinset H, g e

theorem subtreeWeight_def [Finite V] {T : SimpleGraph V} (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (H : T.Subgraph) :
    subtreeWeight k f g H =
      (∏ v ∈ vertFinset H, sumLe (f v) (subgraphDegree H v)) * ∏ e ∈ edgeFinset H, g e := by
  rfl

theorem subtreeWeight_singleton [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) :
    subtreeWeight k f g (T.singletonSubgraph v) = sumLe (f v) 0 := by
  simp [subtreeWeight, vertFinset_singleton, edgeFinset_singleton, subgraphDegree_singleton]

theorem subtreeWeight_liftInduceSubgraph [Finite V] {T : SimpleGraph V} {s : Set V} (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (H : (T.induce s).Subgraph) :
    subtreeWeight k f g (liftInduceSubgraph T s H) =
      subtreeWeight k (fun v : s ↦ f v.1) (fun e : Sym2 s ↦ g (e.map Subtype.val)) H := by
  simp only [subtreeWeight, vertFinset_liftInduceSubgraph, edgeFinset_liftInduceSubgraph,
    Finset.prod_map, Function.Embedding.coeFn_mk]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [liftInduceSubgraph_subgraphDegree]

/-- Max-`k`-degree subtree generating function `F_{≤ k}(T; f, g)` (Section 2, L212). -/
noncomputable def subtreeGenFun [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}, subtreeWeight k f g H

/-- Max-`k`-degree subtree generating function `F_{≤ k}(T; f, g; V_S)` containing `V_S` (L216). -/
noncomputable def subtreeGenFunContaining [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (V_S : Set V) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
    subtreeWeight k f g H

/-- Generating function `F_{≤ k}(T; f, g; v)` of subtrees containing a single vertex `v`. -/
noncomputable def subtreeGenFunVert [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) : R :=
  subtreeGenFunContaining T k f g {v}

/-- Generating function `F_{≤ k}(T; f, g; v₁, v₂)` of subtrees containing two vertices. -/
noncomputable def subtreeGenFunTwoVerts [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v₁ v₂ : V) : R :=
  subtreeGenFunContaining T k f g {v₁, v₂}

/-- Count `η_{≤ k}(T)` of subtrees of `T` with maximum degree at most `k` (L198). -/
noncomputable def subtreeCount [Finite V] (T : SimpleGraph V) (k : ℕ) : ℕ :=
  (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}).card

/-- Count `η_{≤ k}(T; V_S)` of subtrees of `T` containing `V_S` with maximum degree `≤ k`. -/
noncomputable def subtreeCountContaining [Finite V] (T : SimpleGraph V) (k : ℕ) (V_S : Set V) : ℕ :=
  (subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}).card

/-- Leaf-contraction vertex-weight update `f'` for subtree enumeration (Eq. 1, L297–300):
contracts leaf `u` into neighbor `v` along `s(u, v)` on `V' = {u}ᶜ`. -/
def subtreeContractWeight {k : ℕ} (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (u v : V)
    [DecidableEq V] : ({u}ᶜ : Set V) → Fin (k + 1) → R :=
  fun w ↦
    if w.1 = v then contractStep (f v) (g s(u, v) * sumLe (f u) 1)
    else f w.1

theorem subtreeGenFun_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    subtreeGenFun T k f g =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H},
        subtreeWeight k f g H := by rfl

theorem subtreeGenFunContaining_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (V_S : Set V) :
    subtreeGenFunContaining T k f g V_S =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
        subtreeWeight k f g H := by rfl

theorem subtreeGenFunVert_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) :
    subtreeGenFunVert T k f g v = subtreeGenFunContaining T k f g {v} := by rfl

theorem subtreeGenFunTwoVerts_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (v₁ v₂ : V) :
    subtreeGenFunTwoVerts T k f g v₁ v₂ = subtreeGenFunContaining T k f g {v₁, v₂} := by rfl

theorem subtreeContractWeight_def {k : ℕ} (f : V → Fin (k + 1) → R) (g : Sym2 V → R) (u v : V)
    [DecidableEq V] :
    subtreeContractWeight f g u v = fun w : ({u}ᶜ : Set V) ↦
      if w.1 = v then contractStep (f v) (g s(u, v) * sumLe (f u) 1) else f w.1 := by rfl

theorem subtreeContractWeight_self {k : ℕ} (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} (hvu : v ≠ u) [DecidableEq V] :
    subtreeContractWeight f g u v ⟨v, hvu⟩ =
      contractStep (f v) (g s(u, v) * sumLe (f u) 1) := by
  simp [subtreeContractWeight]

theorem subtreeContractWeight_ne {k : ℕ} (f : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} [DecidableEq V] (w : ({u}ᶜ : Set V)) (hw : w.1 ≠ v) :
    subtreeContractWeight f g u v w = f w.1 := by
  simp [subtreeContractWeight, hw]

/-- On initial weights `(y, 0, ..., 0)` and edge weight `z`, `ω_k(H) = y^|V(H)| * z^|E(H)|`. -/
theorem subtreeWeight_init [Finite V] {T : SimpleGraph V} {k : ℕ} {H : T.Subgraph}
    (hdeg : maxDegLe k H) (y z : R) :
    subtreeWeight k (fun _ ↦ initVec k y) (fun _ ↦ z) H =
      y ^ (vertFinset H).card * z ^ (edgeFinset H).card := by
  rw [subtreeWeight_def]
  congr 1
  · calc
      ∏ v ∈ vertFinset H, sumLe (initVec k y) (subgraphDegree H v)
          = ∏ _v ∈ vertFinset H, y := by
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            exact sumLe_initVec y (hdeg v (mem_vertFinset.mp hv))
      _ = y ^ (vertFinset H).card := Finset.prod_const y
  · exact Finset.prod_const z

/-- Equation (L280): substituting `f(v) = (1, 0, ..., 0)` and `g = 1` recovers `η_{≤ k}(T)`. -/
theorem subtreeGenFun_init_eq_count [Finite V] (T : SimpleGraph V) (k : ℕ) :
    subtreeGenFun (R := R) T k (fun _ ↦ initVec k 1) (fun _ ↦ 1) = (subtreeCount T k : R) := by
  rw [subtreeGenFun_def, subtreeCount]
  calc
    ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H},
        subtreeWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ (1 : R)) H
        = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}, (1 : R) := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          rw [subtreeWeight_init (mem_subgraphFinset.mp hH).2 1 1]
          simp
    _ = ((subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H}).card : R) := by
          simp

/-- Equation (L280): substituting `f(v) = (1, 0, ..., 0)` and `g = 1` recovers `η_{≤ k}(T; V_S)`.
-/
theorem subtreeGenFunContaining_init_eq_count [Finite V] (T : SimpleGraph V) (k : ℕ)
    (V_S : Set V) :
    subtreeGenFunContaining (R := R) T k (fun _ ↦ initVec k 1) (fun _ ↦ 1) V_S =
      (subtreeCountContaining T k V_S : R) := by
  rw [subtreeGenFunContaining_def, subtreeCountContaining]
  calc
    ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
        subtreeWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ (1 : R)) H
        = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H},
            (1 : R) := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          rw [subtreeWeight_init (mem_subgraphFinset.mp hH).1.2 1 1]
          simp
    _ = ((subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H}).card : R) := by
          simp

end SubtreeDefs

/-! ### 3. Odd/Even Rooted Subtrees, BC-Subtrees, and Their Generating Functions -/

section BCDefs

variable {V : Type*} {R : Type*} [CommSemiring R]

/-- Repaired definition of `S_{≤ k, o_j}(T; v)` (Section 2, L186–187, Erratum 1):
subtrees `H ∈ S_{≤ k}(T; v)` with `deg_H(v) = j` such that every leaf `l ∈ L(H) \ {v}` has odd
distance from `v`. -/
def IsOddRootedSubtree (T : SimpleGraph V) (k : ℕ) (v : V) (j : ℕ) (H : T.Subgraph) : Prop :=
  IsSubtreeMaxDeg T k H ∧ v ∈ H.verts ∧ subgraphDegree H v = j ∧
    ∀ l ∈ H.verts, l ≠ v → subgraphDegree H l = 1 → Odd (T.dist v l)

/-- Literal Section 2 definition of `S_{≤ k, o_j}(T; v)` (L186) quantifying over all `l ∈ L(H)`
including `v`, which is empty whenever `j = 1` (see Erratum 1). -/
def IsOddRootedSubtreeLit (T : SimpleGraph V) (k : ℕ) (v : V) (j : ℕ) (H : T.Subgraph) : Prop :=
  IsSubtreeMaxDeg T k H ∧ v ∈ H.verts ∧ subgraphDegree H v = j ∧
    ∀ l ∈ H.verts, subgraphDegree H l = 1 → Odd (T.dist v l)

/-- Definition of `S_{≤ k, e_j}(T; v)` (Section 2, L189–190):
subtrees `H ∈ S_{≤ k}(T; v)` with `deg_H(v) = j` such that every leaf `l ∈ L(H)` has even distance
from `v`. -/
def IsEvenRootedSubtree (T : SimpleGraph V) (k : ℕ) (v : V) (j : ℕ) (H : T.Subgraph) : Prop :=
  IsSubtreeMaxDeg T k H ∧ v ∈ H.verts ∧ subgraphDegree H v = j ∧
    ∀ l ∈ H.verts, subgraphDegree H l = 1 → Even (T.dist v l)

/-- A BC-subtree of `T` (Section 1, L149; Section 2, L193, L253) is a subtree `H` on at least two
vertices in which the distance between any two leaves of `H` is even. -/
def IsBCSubtree (T : SimpleGraph V) (H : T.Subgraph) : Prop :=
  H.IsSubtree ∧ 2 ≤ H.verts.ncard ∧
    ∀ l₁ ∈ H.verts, ∀ l₂ ∈ H.verts,
      subgraphDegree H l₁ = 1 → subgraphDegree H l₂ = 1 → Even (T.dist l₁ l₂)

/-- The predicate `H ∈ S_{BC_{≤ k}}(T)` (L193). -/
def IsBCSubtreeMaxDeg (T : SimpleGraph V) (k : ℕ) (H : T.Subgraph) : Prop :=
  IsBCSubtree T H ∧ maxDegLe k H

/-- The predicate `H ∈ S_{BC_{≤ k}}(T; V_S)` (L194). -/
def IsBCSubtreeMaxDegContaining (T : SimpleGraph V) (k : ℕ) (V_S : Set V) (H : T.Subgraph) : Prop :=
  IsBCSubtreeMaxDeg T k H ∧ V_S ⊆ H.verts

/-- Per-vertex factor in `ω_{k, o_j}^v`, `ω_{k, e_j}^v`, and `ω_{bc}^k`:
uses `sumLe (fe u) d` when `isEven` holds, `sumPosLe (fo u) 1` when `¬ isEven` and `d = 1` (leaf),
and `sumLe (fo u) d` otherwise. -/
noncomputable def bcVertFactor {k : ℕ} (fo fe : V → Fin (k + 1) → R) (u : V) (d : ℕ)
    (isEven : Prop) : R :=
  let _ := Classical.propDecidable isEven
  if isEven then sumLe (fe u) d
  else if d = 1 then sumPosLe (fo u) 1
  else sumLe (fo u) d

theorem bcVertFactor_pos {k : ℕ} (fo fe : V → Fin (k + 1) → R) (u : V) (d : ℕ) {p : Prop}
    (hp : p) :
    bcVertFactor fo fe u d p = sumLe (fe u) d := by
  classical
  simp [bcVertFactor, hp]

theorem bcVertFactor_neg_leaf {k : ℕ} (fo fe : V → Fin (k + 1) → R) (u : V) {p : Prop}
    (hp : ¬ p) :
    bcVertFactor fo fe u 1 p = sumPosLe (fo u) 1 := by
  classical
  simp [bcVertFactor, hp]

theorem bcVertFactor_neg_nonleaf {k : ℕ} (fo fe : V → Fin (k + 1) → R) (u : V) {d : ℕ} {p : Prop}
    (hp : ¬ p) (hd : d ≠ 1) :
    bcVertFactor fo fe u d p = sumLe (fo u) d := by
  classical
  simp [bcVertFactor, hp, hd]

theorem bcVertFactor_congr {k : ℕ} (fo fe : V → Fin (k + 1) → R) (u : V) (d : ℕ)
    {p q : Prop} (hpq : p ↔ q) :
    bcVertFactor fo fe u d p = bcVertFactor fo fe u d q := by
  classical
  by_cases hp : p
  · have hq : q := hpq.mp hp
    simp [bcVertFactor, hp, hq]
  · have hq : ¬ q := fun h ↦ hp (hpq.mpr h)
    simp [bcVertFactor, hp, hq]

/-- Weight `ω_{k, o_j}^v(H)` (Section 2, L226–233). Agrees with `fo v j` on `{v}` and with
`a_1 a_2 a_3 a_4 a_5` on multi-vertex subtrees. -/
noncomputable def oddRootWeight [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) (H : T.Subgraph) : R :=
  let _ := Classical.decEq V
  evalShift (fo v) j (subgraphDegree H v) *
    (∏ u ∈ (vertFinset H).erase v,
      bcVertFactor fo fe u (subgraphDegree H u) (¬ Even (T.dist v u))) *
    ∏ e ∈ edgeFinset H, g e

/-- Weight `ω_{k, e_j}^v(H)` (Section 2, L234–240). Agrees with `fe v j` on `{v}` and with
`a_6 a_7 a_8 a_9 a_{10}` on multi-vertex subtrees. -/
noncomputable def evenRootWeight [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) (H : T.Subgraph) : R :=
  let _ := Classical.decEq V
  evalShift (fe v) j (subgraphDegree H v) *
    (∏ u ∈ (vertFinset H).erase v,
      bcVertFactor fo fe u (subgraphDegree H u) (Even (T.dist v u))) *
    ∏ e ∈ edgeFinset H, g e

theorem oddRootWeight_def [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) (H : T.Subgraph)
    [DecidableEq V] :
    oddRootWeight k fo fe g v j H =
      evalShift (fo v) j (subgraphDegree H v) *
        (∏ u ∈ (vertFinset H).erase v,
          bcVertFactor fo fe u (subgraphDegree H u) (¬ Even (T.dist v u))) *
        ∏ e ∈ edgeFinset H, g e := by
  classical
  simp only [oddRootWeight]
  congr 2
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext x; simp

theorem evenRootWeight_def [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) (H : T.Subgraph)
    [DecidableEq V] :
    evenRootWeight k fo fe g v j H =
      evalShift (fe v) j (subgraphDegree H v) *
        (∏ u ∈ (vertFinset H).erase v,
          bcVertFactor fo fe u (subgraphDegree H u) (Even (T.dist v u))) *
        ∏ e ∈ edgeFinset H, g e := by
  classical
  simp only [evenRootWeight]
  congr 2
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext x; simp

theorem oddRootWeight_singleton [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) :
    oddRootWeight k fo fe g v j (T.singletonSubgraph v) = fo v j := by
  simp [oddRootWeight, vertFinset_singleton, edgeFinset_singleton, subgraphDegree_singleton]

theorem evenRootWeight_singleton [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) :
    evenRootWeight k fo fe g v j (T.singletonSubgraph v) = fe v j := by
  simp [evenRootWeight, vertFinset_singleton, edgeFinset_singleton, subgraphDegree_singleton]

theorem oddRootWeight_liftInduceSubgraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hs : (T.induce s).IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : s) (j : Fin (k + 1))
    (H : (T.induce s).Subgraph) :
    oddRootWeight k fo fe g v.1 j (liftInduceSubgraph T s H) =
      oddRootWeight k (fun x : s ↦ fo x.1) (fun x : s ↦ fe x.1)
        (fun e : Sym2 s ↦ g (e.map Subtype.val)) v j H := by
  classical
  rw [oddRootWeight_def, oddRootWeight_def, vertFinset_liftInduceSubgraph,
    edgeFinset_liftInduceSubgraph, liftInduceSubgraph_subgraphDegree, Finset.prod_map]
  have herase :
      ((vertFinset H).map ⟨Subtype.val, Subtype.val_injective⟩).erase v.1 =
        ((vertFinset H).erase v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, y, hy, rfl⟩
      exact ⟨y, ⟨fun h ↦ hne (congrArg Subtype.val h), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
      exact ⟨fun h ↦ hne (Subtype.ext h), y, hy, rfl⟩
  rw [herase, Finset.prod_map]
  congr 2
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [liftInduceSubgraph_subgraphDegree, dist_induce_eq_of_isTree hT hs]
  rfl

theorem evenRootWeight_liftInduceSubgraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hs : (T.induce s).IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : s) (j : Fin (k + 1))
    (H : (T.induce s).Subgraph) :
    evenRootWeight k fo fe g v.1 j (liftInduceSubgraph T s H) =
      evenRootWeight k (fun x : s ↦ fo x.1) (fun x : s ↦ fe x.1)
        (fun e : Sym2 s ↦ g (e.map Subtype.val)) v j H := by
  classical
  rw [evenRootWeight_def, evenRootWeight_def, vertFinset_liftInduceSubgraph,
    edgeFinset_liftInduceSubgraph, liftInduceSubgraph_subgraphDegree, Finset.prod_map]
  have herase :
      ((vertFinset H).map ⟨Subtype.val, Subtype.val_injective⟩).erase v.1 =
        ((vertFinset H).erase v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, y, hy, rfl⟩
      exact ⟨y, ⟨fun h ↦ hne (congrArg Subtype.val h), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
      exact ⟨fun h ↦ hne (Subtype.ext h), y, hy, rfl⟩
  rw [herase, Finset.prod_map]
  congr 2
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [liftInduceSubgraph_subgraphDegree, dist_induce_eq_of_isTree hT hs]
  rfl

/-- Generating function `F_{≤ k, o_j}(T; f, g; v)` (Section 2, L244, left-hand definition). -/
noncomputable def oddRootGenFun [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v} H},
    oddRootWeight k fo fe g v j H

/-- Generating function `F_{≤ k, e_j}(T; f, g; v)` (Section 2, L246, left-hand definition). -/
noncomputable def evenRootGenFun [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v} H},
    evenRootWeight k fo fe g v j H

/-- Restricted sum over `S_{≤ k, o_j}(T; v)` (repaired `L(T_1) \ {v}`). -/
noncomputable def oddRootGenFunRestricted [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v j.1 H},
    oddRootWeight k fo fe g v j H

/-- Restricted sum over `S_{≤ k, e_j}(T; v)`. -/
noncomputable def evenRootGenFunRestricted [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v j.1 H},
    evenRootWeight k fo fe g v j H

theorem oddRootGenFun_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) :
    oddRootGenFun T k fo fe g v j =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v} H},
        oddRootWeight k fo fe g v j H := by rfl

theorem evenRootGenFun_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) :
    evenRootGenFun T k fo fe g v j =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k {v} H},
        evenRootWeight k fo fe g v j H := by rfl

theorem oddRootGenFunRestricted_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) :
    oddRootGenFunRestricted T k fo fe g v j =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v j.1 H},
        oddRootWeight k fo fe g v j H := by rfl

theorem evenRootGenFunRestricted_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) (j : Fin (k + 1)) :
    evenRootGenFunRestricted T k fo fe g v j =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v j.1 H},
        evenRootWeight k fo fe g v j H := by rfl

/-- Single-orientation vertex product in `ω_{bc}^k(H)`: equals `b_1 b_2 b_3` for `isEven` and
`b_4 b_5 b_6` for `¬ isEven`. -/
noncomputable def bcHalfWeight [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (H : T.Subgraph) (isEven : V → Prop) : R :=
  ∏ u ∈ vertFinset H, bcVertFactor fo fe u (subgraphDegree H u) (isEven u)

theorem bcHalfWeight_def [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (H : T.Subgraph) (isEven : V → Prop) :
    bcHalfWeight k fo fe H isEven =
      ∏ u ∈ vertFinset H, bcVertFactor fo fe u (subgraphDegree H u) (isEven u) := by rfl

theorem bcHalfWeight_congr [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (H : T.Subgraph) {p q : V → Prop}
    (hpq : ∀ u ∈ H.verts, p u ↔ q u) :
    bcHalfWeight k fo fe H p = bcHalfWeight k fo fe H q := by
  rw [bcHalfWeight_def, bcHalfWeight_def]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  exact bcVertFactor_congr fo fe u (subgraphDegree H u) (hpq u (mem_vertFinset.mp hu))

/-- Max-`k`-degree BC-subtree weight `ω_{bc}^k(H) = (b_1 b_2 b_3 + b_4 b_5 b_6) b_7` (L256–265),
well-defined on every nonempty subgraph and independent of the choice of reference vertex in a
tree. -/
noncomputable def bcWeight [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (H : T.Subgraph) : R :=
  let _ := Classical.propDecidable H.verts.Nonempty
  if h : H.verts.Nonempty then
    (bcHalfWeight k fo fe H (fun u ↦ Even (T.dist h.some u)) +
      bcHalfWeight k fo fe H (fun u ↦ ¬ Even (T.dist h.some u))) *
      ∏ e ∈ edgeFinset H, g e
  else 0

/-- In a tree `T`, `bcWeight k fo fe g H` can be evaluated relative to any base vertex `r : V`
(in particular, any leaf `v_l ∈ L(H)` as in Section 2, L250–253). -/
theorem bcWeight_eq_of_base [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) {H : T.Subgraph} (hH : H.verts.Nonempty)
    (r : V) :
    bcWeight k fo fe g H =
      (bcHalfWeight k fo fe H (fun u ↦ Even (T.dist r u)) +
        bcHalfWeight k fo fe H (fun u ↦ ¬ Even (T.dist r u))) *
        ∏ e ∈ edgeFinset H, g e := by
  classical
  simp only [bcWeight, hH, ↓reduceDIte]
  congr 1
  by_cases hr : Even (T.dist hH.some r)
  · have h1 : ∀ u ∈ H.verts, Even (T.dist hH.some u) ↔ Even (T.dist r u) := fun u _ ↦ by
      rw [even_dist_iff_of_tree hT hH.some r u]; simp [hr]
    rw [bcHalfWeight_congr k fo fe H h1,
      bcHalfWeight_congr k fo fe H (fun u hu ↦ not_congr (h1 u hu))]
  · have h1 : ∀ u ∈ H.verts, Even (T.dist hH.some u) ↔ ¬ Even (T.dist r u) := fun u _ ↦ by
      rw [even_dist_iff_of_tree hT hH.some r u]; simp [hr]
    have h2 : ∀ u ∈ H.verts, (¬ Even (T.dist hH.some u)) ↔ Even (T.dist r u) := fun u hu ↦ by
      rw [h1 u hu, not_not]
    rw [bcHalfWeight_congr k fo fe H h1, bcHalfWeight_congr k fo fe H h2, add_comm]

theorem bcWeight_liftInduceSubgraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {s : Set V} (hs : (T.induce s).IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) {H : (T.induce s).Subgraph}
    (hH : H.verts.Nonempty) :
    bcWeight k fo fe g (liftInduceSubgraph T s H) =
      bcWeight k (fun x : s ↦ fo x.1) (fun x : s ↦ fe x.1)
        (fun e : Sym2 s ↦ g (e.map Subtype.val)) H := by
  obtain ⟨r, hr⟩ := hH
  have hH' : (liftInduceSubgraph T s H).verts.Nonempty :=
    ⟨r.1, mem_verts_liftInduceSubgraph.mpr ⟨r.2, hr⟩⟩
  rw [bcWeight_eq_of_base hT k fo fe g hH' r.1, bcWeight_eq_of_base hs k _ _ _ ⟨r, hr⟩ r]
  have h0 : bcHalfWeight k fo fe (liftInduceSubgraph T s H) (fun u ↦ Even (T.dist r.1 u)) =
      bcHalfWeight k (fun x : s ↦ fo x.1) (fun x : s ↦ fe x.1) H
        (fun u ↦ Even ((T.induce s).dist r u)) := by
    simp only [bcHalfWeight_def, vertFinset_liftInduceSubgraph, Finset.prod_map,
      Function.Embedding.coeFn_mk]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [liftInduceSubgraph_subgraphDegree, dist_induce_eq_of_isTree hT hs]
    rfl
  have h1 : bcHalfWeight k fo fe (liftInduceSubgraph T s H) (fun u ↦ ¬ Even (T.dist r.1 u)) =
      bcHalfWeight k (fun x : s ↦ fo x.1) (fun x : s ↦ fe x.1) H
        (fun u ↦ ¬ Even ((T.induce s).dist r u)) := by
    simp only [bcHalfWeight_def, vertFinset_liftInduceSubgraph, Finset.prod_map,
      Function.Embedding.coeFn_mk]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [liftInduceSubgraph_subgraphDegree, dist_induce_eq_of_isTree hT hs]
    rfl
  rw [h0, h1, edgeFinset_liftInduceSubgraph, Finset.prod_map]
  rfl

/-- Repaired BC-subtree generating function `F_{BC_{≤ k}}(T; f, g)` summing `ω_{bc}^k` over all
subtrees of `S_{≤ k}(T)` with at least two vertices (agrees with the literal sum on initial
weights; see Erratum 2). -/
noncomputable def bcGenFun [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ 2 ≤ H.verts.ncard},
    bcWeight k fo fe g H

/-- Repaired BC-subtree generating function `F_{BC_{≤ k}}(T; f, g; V_S)` containing `V_S`. -/
noncomputable def bcGenFunContaining [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (V_S : Set V) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDegContaining T k V_S H ∧ 2 ≤ H.verts.ncard},
    bcWeight k fo fe g H

/-- Repaired BC-subtree generating function `F_{BC_{≤ k}}(T; f, g; v)` containing vertex `v`. -/
noncomputable def bcGenFunVert [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) : R :=
  bcGenFunContaining T k fo fe g {v}

/-- Repaired BC-subtree generating function `F_{BC_{≤ k}}(T; f, g; v₁, v₂)` containing `v₁, v₂`. -/
noncomputable def bcGenFunTwoVerts [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v₁ v₂ : V) : R :=
  bcGenFunContaining T k fo fe g {v₁, v₂}

/-- Literal Section 2 BC-subtree generating function `∑_{H ∈ S_{BC_{≤ k}}(T)} ω_{bc}^k(H)` (L269).
-/
noncomputable def bcGenFunLit [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}, bcWeight k fo fe g H

/-- Literal Section 2 BC-subtree generating function containing `V_S` (L274). -/
noncomputable def bcGenFunLitContaining [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (V_S : Set V) : R :=
  ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
    bcWeight k fo fe g H

/-- Literal BC-subtree generating function containing a single vertex `v`. -/
noncomputable def bcGenFunLitVert [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) : R :=
  bcGenFunLitContaining T k fo fe g {v}

/-- Literal BC-subtree generating function containing two vertices `v₁, v₂`. -/
noncomputable def bcGenFunLitTwoVerts [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v₁ v₂ : V) : R :=
  bcGenFunLitContaining T k fo fe g {v₁, v₂}

/-- Count `η_{BC_{≤ k}}(T)` of BC-subtrees of `T` with maximum degree at most `k` (L199). -/
noncomputable def bcCount [Finite V] (T : SimpleGraph V) (k : ℕ) : ℕ :=
  (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}).card

/-- Count `η_{BC_{≤ k}}(T; V_S)` of BC-subtrees containing `V_S` with maximum degree `≤ k`. -/
noncomputable def bcCountContaining [Finite V] (T : SimpleGraph V) (k : ℕ) (V_S : Set V) : ℕ :=
  (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H}).card

theorem isOddRootedSubtree_def (T : SimpleGraph V) (k : ℕ) (v : V) (j : ℕ) (H : T.Subgraph) :
    IsOddRootedSubtree T k v j H ↔
      IsSubtreeMaxDeg T k H ∧ v ∈ H.verts ∧ subgraphDegree H v = j ∧
        ∀ l ∈ H.verts, l ≠ v → subgraphDegree H l = 1 → Odd (T.dist v l) := by rfl

theorem isOddRootedSubtreeLit_def (T : SimpleGraph V) (k : ℕ) (v : V) (j : ℕ) (H : T.Subgraph) :
    IsOddRootedSubtreeLit T k v j H ↔
      IsSubtreeMaxDeg T k H ∧ v ∈ H.verts ∧ subgraphDegree H v = j ∧
        ∀ l ∈ H.verts, subgraphDegree H l = 1 → Odd (T.dist v l) := by rfl

theorem isEvenRootedSubtree_def (T : SimpleGraph V) (k : ℕ) (v : V) (j : ℕ) (H : T.Subgraph) :
    IsEvenRootedSubtree T k v j H ↔
      IsSubtreeMaxDeg T k H ∧ v ∈ H.verts ∧ subgraphDegree H v = j ∧
        ∀ l ∈ H.verts, subgraphDegree H l = 1 → Even (T.dist v l) := by rfl

theorem isBCSubtree_def (T : SimpleGraph V) (H : T.Subgraph) :
    IsBCSubtree T H ↔
      H.IsSubtree ∧ 2 ≤ H.verts.ncard ∧
        ∀ l₁ ∈ H.verts, ∀ l₂ ∈ H.verts,
          subgraphDegree H l₁ = 1 → subgraphDegree H l₂ = 1 → Even (T.dist l₁ l₂) := by rfl

theorem isBCSubtreeMaxDeg_def (T : SimpleGraph V) (k : ℕ) (H : T.Subgraph) :
    IsBCSubtreeMaxDeg T k H ↔ IsBCSubtree T H ∧ maxDegLe k H := by rfl

theorem isBCSubtreeMaxDegContaining_def (T : SimpleGraph V) (k : ℕ) (V_S : Set V)
    (H : T.Subgraph) :
    IsBCSubtreeMaxDegContaining T k V_S H ↔ IsBCSubtreeMaxDeg T k H ∧ V_S ⊆ H.verts := by rfl

theorem bcGenFun_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFun T k fo fe g =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧ 2 ≤ H.verts.ncard},
        bcWeight k fo fe g H := by rfl

theorem bcGenFunContaining_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (V_S : Set V) :
    bcGenFunContaining T k fo fe g V_S =
      ∑ H ∈ subgraphFinset {H : T.Subgraph |
          IsSubtreeMaxDegContaining T k V_S H ∧ 2 ≤ H.verts.ncard},
        bcWeight k fo fe g H := by rfl

theorem bcGenFunVert_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) :
    bcGenFunVert T k fo fe g v = bcGenFunContaining T k fo fe g {v} := by rfl

theorem bcGenFunTwoVerts_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v₁ v₂ : V) :
    bcGenFunTwoVerts T k fo fe g v₁ v₂ = bcGenFunContaining T k fo fe g {v₁, v₂} := by rfl

theorem bcGenFunLit_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFunLit T k fo fe g =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H},
        bcWeight k fo fe g H := by rfl

theorem bcGenFunLitContaining_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (V_S : Set V) :
    bcGenFunLitContaining T k fo fe g V_S =
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
        bcWeight k fo fe g H := by rfl

theorem bcGenFunLitVert_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) :
    bcGenFunLitVert T k fo fe g v = bcGenFunLitContaining T k fo fe g {v} := by rfl

theorem bcGenFunLitTwoVerts_def [Finite V] (T : SimpleGraph V) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v₁ v₂ : V) :
    bcGenFunLitTwoVerts T k fo fe g v₁ v₂ = bcGenFunLitContaining T k fo fe g {v₁, v₂} := by rfl

/-- Leaf-contraction odd-weight update `f'_o` (Section 5, L547–551). -/
def bcContractOdd {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (u v : V)
    [DecidableEq V] : ({u}ᶜ : Set V) → Fin (k + 1) → R :=
  fun w ↦
    if w.1 = v then contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)
    else fo w.1

/-- Leaf-contraction even-weight update `f'_e` (Section 5, L555–559). -/
def bcContractEven {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (u v : V)
    [DecidableEq V] : ({u}ᶜ : Set V) → Fin (k + 1) → R :=
  fun w ↦
    if w.1 = v then contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1)
    else fe w.1

theorem bcContractOdd_self {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} (hvu : v ≠ u) [DecidableEq V] :
    bcContractOdd fo fe g u v ⟨v, hvu⟩ =
      contractStep (fo v) (g s(u, v) * sumLe (fe u) 1) := by
  simp [bcContractOdd]

theorem bcContractOdd_ne {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} [DecidableEq V] (w : ({u}ᶜ : Set V)) (hw : w.1 ≠ v) :
    bcContractOdd fo fe g u v w = fo w.1 := by
  simp [bcContractOdd, hw]

theorem bcContractEven_self {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} (hvu : v ≠ u) [DecidableEq V] :
    bcContractEven fo fe g u v ⟨v, hvu⟩ =
      contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1) := by
  simp [bcContractEven]

theorem bcContractEven_ne {k : ℕ} (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R)
    {u v : V} [DecidableEq V] (w : ({u}ᶜ : Set V)) (hw : w.1 ≠ v) :
    bcContractEven fo fe g u v w = fe w.1 := by
  simp [bcContractEven, hw]

end BCDefs

/-! ### 4. Initial-Weight Specializations and Counting Identities -/

section InitialWeights

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private lemma exists_leaf_in_subtree [Finite V] {H : T.Subgraph} (hH : H.IsSubtree)
    (hcard : 2 ≤ H.verts.ncard) : ∃ l ∈ H.verts, subgraphDegree H l = 1 := by
  classical
  have _ : Fintype H.verts := Fintype.ofFinite H.verts
  have hnt_set : H.verts.Nontrivial := (Set.one_lt_ncard_iff_nontrivial).mp (by omega)
  have _ : Nontrivial H.verts := hnt_set.coe_sort
  obtain ⟨u, _, _, hu, _⟩ := hH.isTree.exists_ne_and_degree_eq_one
  have hleaf : H.coe.IsLeaf u := isLeaf_iff_degree_eq_one.mpr hu
  exact ⟨u.1, u.2, (isLeaf_coe_iff_subgraphDegree u).mp hleaf⟩

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `oddRootWeight` vanishes outside
`S_{≤ k, o_j}(T; v)` (repaired with `L(T_1) \ {v}`). -/
theorem oddRootWeight_init_eq_zero_of_not_mem [Finite V] {k : ℕ} {v : V} {j : Fin (k + 1)}
    {H : T.Subgraph} (hH : IsSubtreeMaxDegContaining T k {v} H)
    (hnot : ¬ IsOddRootedSubtree T k v j.1 H) (y : R) (g : Sym2 V → R) :
    oddRootWeight k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v j H = 0 := by
  have hv : v ∈ H.verts := hH.2 (Set.mem_singleton v)
  by_cases hd : subgraphDegree H v = j.1
  · have hbad : ¬ ∀ l ∈ H.verts, l ≠ v → subgraphDegree H l = 1 → Odd (T.dist v l) := fun hall ↦
      hnot ⟨hH.1, hv, hd, hall⟩
    push Not at hbad
    obtain ⟨l, hlH, hlv, hldeg, heven⟩ := hbad
    classical
    rw [oddRootWeight_def]
    have hlmem : l ∈ (vertFinset H).erase v := Finset.mem_erase.mpr ⟨hlv, mem_vertFinset.mpr hlH⟩
    have hzero : bcVertFactor (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k y) l
        (subgraphDegree H l) (¬ Even (T.dist v l)) = 0 := by
      rw [hldeg, bcVertFactor_neg_leaf _ _ _ (not_not.mpr heven), sumPosLe_initVec]
    have hprod : (∏ u ∈ (vertFinset H).erase v,
        bcVertFactor (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k y) u
          (subgraphDegree H u) (¬ Even (T.dist v u))) = 0 :=
      Finset.prod_eq_zero hlmem hzero
    rw [hprod, mul_zero, zero_mul]
  · classical
    rw [oddRootWeight_def, evalShift_initVec]
    have hne : j.1 ≠ subgraphDegree H v := Ne.symm hd
    simp [hne]

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `evenRootWeight` vanishes outside
`S_{≤ k, e_j}(T; v)`. -/
theorem evenRootWeight_init_eq_zero_of_not_mem [Finite V] {k : ℕ} {v : V} {j : Fin (k + 1)}
    {H : T.Subgraph} (hH : IsSubtreeMaxDegContaining T k {v} H)
    (hnot : ¬ IsEvenRootedSubtree T k v j.1 H) (y : R) (g : Sym2 V → R) :
    evenRootWeight k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v j H = 0 := by
  have hv : v ∈ H.verts := hH.2 (Set.mem_singleton v)
  by_cases hd : subgraphDegree H v = j.1
  · have hbad : ¬ ∀ l ∈ H.verts, subgraphDegree H l = 1 → Even (T.dist v l) := fun hall ↦
      hnot ⟨hH.1, hv, hd, hall⟩
    push Not at hbad
    obtain ⟨l, hlH, hldeg, hodd⟩ := hbad
    have hnoteven : ¬ Even (T.dist v l) := Nat.not_even_iff_odd.mpr hodd
    have hlv : l ≠ v := by
      intro h; subst h; exact hnoteven (by simp)
    classical
    rw [evenRootWeight_def]
    have hlmem : l ∈ (vertFinset H).erase v := Finset.mem_erase.mpr ⟨hlv, mem_vertFinset.mpr hlH⟩
    have hzero : bcVertFactor (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k y) l
        (subgraphDegree H l) (Even (T.dist v l)) = 0 := by
      rw [hldeg, bcVertFactor_neg_leaf _ _ _ hnoteven, sumPosLe_initVec]
    have hprod : (∏ u ∈ (vertFinset H).erase v,
        bcVertFactor (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k y) u
          (subgraphDegree H u) (Even (T.dist v u))) = 0 :=
      Finset.prod_eq_zero hlmem hzero
    rw [hprod, mul_zero, zero_mul]
  · classical
    rw [evenRootWeight_def, evalShift_initVec]
    have hne : j.1 ≠ subgraphDegree H v := Ne.symm hd
    simp [hne]

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `oddRootGenFun` agrees with the restricted
sum over `S_{≤ k, o_j}(T; v)` (repaired with `L(T_1) \ {v}`). -/
theorem oddRootGenFun_init_eq_restricted [Finite V] (T : SimpleGraph V) (k : ℕ)
    (v : V) (j : Fin (k + 1)) (y : R) (g : Sym2 V → R) :
    oddRootGenFun T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v j =
      oddRootGenFunRestricted T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v j := by
  rw [oddRootGenFun, oddRootGenFunRestricted]
  symm
  refine Finset.sum_subset ?_ fun H hH hnot ↦ ?_
  · intro H hH
    rw [mem_subgraphFinset] at hH ⊢
    exact ⟨hH.1, Set.singleton_subset_iff.mpr hH.2.1⟩
  · exact oddRootWeight_init_eq_zero_of_not_mem (mem_subgraphFinset.mp hH)
      (fun h ↦ hnot (mem_subgraphFinset.mpr h)) y g

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `evenRootGenFun` agrees with the restricted
sum over `S_{≤ k, e_j}(T; v)`. -/
theorem evenRootGenFun_init_eq_restricted [Finite V] (T : SimpleGraph V) (k : ℕ)
    (v : V) (j : Fin (k + 1)) (y : R) (g : Sym2 V → R) :
    evenRootGenFun T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v j =
      evenRootGenFunRestricted T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g v j := by
  rw [evenRootGenFun, evenRootGenFunRestricted]
  symm
  refine Finset.sum_subset ?_ fun H hH hnot ↦ ?_
  · intro H hH
    rw [mem_subgraphFinset] at hH ⊢
    exact ⟨hH.1, Set.singleton_subset_iff.mpr hH.2.1⟩
  · exact evenRootWeight_init_eq_zero_of_not_mem (mem_subgraphFinset.mp hH)
      (fun h ↦ hnot (mem_subgraphFinset.mpr h)) y g

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `bcWeight` vanishes on any non-BC subtree
with at least two vertices. -/
theorem bcWeight_init_eq_zero_of_not_bc [Finite V] (hT : T.IsTree) {k : ℕ} {H : T.Subgraph}
    (hH : IsSubtreeMaxDeg T k H) (hcard : 2 ≤ H.verts.ncard) (hnot : ¬ IsBCSubtree T H)
    (y : R) (g : Sym2 V → R) :
    bcWeight k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g H = 0 := by
  have hbad : ¬ ∀ l₁ ∈ H.verts, ∀ l₂ ∈ H.verts,
      subgraphDegree H l₁ = 1 → subgraphDegree H l₂ = 1 → Even (T.dist l₁ l₂) :=
    fun h ↦ hnot ⟨hH.1, hcard, h⟩
  push Not at hbad
  obtain ⟨l₁, hl₁, l₂, hl₂, hd₁, hd₂, hodd⟩ := hbad
  rw [bcWeight_eq_of_base hT k _ _ _ ⟨l₁, hl₁⟩ l₁]
  have h1 : bcHalfWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k y) H
      (fun u ↦ Even (T.dist l₁ u)) = 0 := by
    rw [bcHalfWeight_def]
    refine Finset.prod_eq_zero (mem_vertFinset.mpr hl₂) ?_
    rw [hd₂, bcVertFactor_neg_leaf _ _ _ (Nat.not_even_iff_odd.mpr hodd), sumPosLe_initVec]
  have h2 : bcHalfWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k y) H
      (fun u ↦ ¬ Even (T.dist l₁ u)) = 0 := by
    rw [bcHalfWeight_def]
    refine Finset.prod_eq_zero (mem_vertFinset.mpr hl₁) ?_
    have hev : Even (T.dist l₁ l₁) := by simp
    rw [hd₁, bcVertFactor_neg_leaf _ _ _ (not_not.mpr hev), sumPosLe_initVec]
  rw [h1, h2, add_zero, zero_mul]

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `bcWeight` equals `1` on every
BC-subtree of maximum degree `≤ k`. -/
theorem bcWeight_init_one [Finite V] (hT : T.IsTree) {k : ℕ} {H : T.Subgraph}
    (hH : IsBCSubtreeMaxDeg T k H) :
    bcWeight (R := R) k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) H = 1 := by
  obtain ⟨l, hl, hldeg⟩ := exists_leaf_in_subtree hH.1.1 hH.1.2.1
  rw [bcWeight_eq_of_base hT k _ _ _ ⟨l, hl⟩ l]
  have h1 : bcHalfWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k 1) H
      (fun u ↦ Even (T.dist l u)) = 1 := by
    rw [bcHalfWeight_def]
    refine Finset.prod_eq_one fun u hu ↦ ?_
    have huH : u ∈ H.verts := mem_vertFinset.mp hu
    have hdk : subgraphDegree H u ≤ k := hH.2 u huH
    by_cases hev : Even (T.dist l u)
    · rw [bcVertFactor_pos _ _ _ _ hev, sumLe_initVec 1 hdk]
    · have hne1 : subgraphDegree H u ≠ 1 := fun h1 ↦ hev (hH.1.2.2 l hl u huH hldeg h1)
      rw [bcVertFactor_neg_nonleaf _ _ _ hev hne1, sumLe_initVec 1 hdk]
  have h2 : bcHalfWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k 1) H
      (fun u ↦ ¬ Even (T.dist l u)) = 0 := by
    rw [bcHalfWeight_def]
    refine Finset.prod_eq_zero (mem_vertFinset.mpr hl) ?_
    have hev : Even (T.dist l l) := by simp
    rw [hldeg, bcVertFactor_neg_leaf _ _ _ (not_not.mpr hev), sumPosLe_initVec]
  rw [h1, h2, add_zero, one_mul, Finset.prod_const_one]

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, the repaired `bcGenFun` agrees identically
with the literal Section 2 sum `bcGenFunLit`. -/
theorem bcGenFun_init_eq_lit [Finite V] (hT : T.IsTree) (k : ℕ) (y : R) (g : Sym2 V → R) :
    bcGenFun T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g =
      bcGenFunLit T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g := by
  rw [bcGenFun, bcGenFunLit]
  symm
  refine Finset.sum_subset ?_ fun H hH hnot ↦ ?_
  · intro H hH
    rw [mem_subgraphFinset] at hH ⊢
    exact ⟨⟨hH.1.1, hH.2⟩, hH.1.2.1⟩
  · have hmem := mem_subgraphFinset.mp hH
    exact bcWeight_init_eq_zero_of_not_bc hT hmem.1 hmem.2
      (fun hbc ↦ hnot (mem_subgraphFinset.mpr ⟨hbc, hmem.1.2⟩)) y g

/-- On initial weights `(1, 0, ..., 0; y, 0, ..., 0)`, `bcGenFunContaining` agrees identically with
`bcGenFunLitContaining`. -/
theorem bcGenFunContaining_init_eq_lit [Finite V] (hT : T.IsTree) (k : ℕ) (V_S : Set V)
    (y : R) (g : Sym2 V → R) :
    bcGenFunContaining T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g V_S =
      bcGenFunLitContaining T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k y) g V_S := by
  rw [bcGenFunContaining, bcGenFunLitContaining]
  symm
  refine Finset.sum_subset ?_ fun H hH hnot ↦ ?_
  · intro H hH
    rw [mem_subgraphFinset] at hH ⊢
    exact ⟨⟨⟨hH.1.1.1, hH.1.2⟩, hH.2⟩, hH.1.1.2.1⟩
  · have hmem := mem_subgraphFinset.mp hH
    exact bcWeight_init_eq_zero_of_not_bc hT hmem.1.1 hmem.2
      (fun hbc ↦ hnot (mem_subgraphFinset.mpr ⟨⟨hbc, hmem.1.1.2⟩, hmem.1.2⟩)) y g

/-- Equation (L283): substituting `f = (1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1` recovers
`η_{BC_{≤ k}}(T)`. -/
theorem bcGenFun_init_eq_count [Finite V] (hT : T.IsTree) (k : ℕ) :
    bcGenFun (R := R) T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      (bcCount T k : R) := by
  rw [bcGenFun_init_eq_lit hT, bcGenFunLit, bcCount]
  calc
    ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H},
        bcWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k (1 : R)) (fun _ ↦ (1 : R)) H
        = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}, (1 : R) := by
          refine Finset.sum_congr rfl fun H hH ↦ bcWeight_init_one hT (mem_subgraphFinset.mp hH)
    _ = ((subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}).card : R) := by simp

/-- Equation (L287): substituting `f = (1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1` recovers
`η_{BC_{≤ k}}(T; V_S)`. -/
theorem bcGenFunContaining_init_eq_count [Finite V] (hT : T.IsTree) (k : ℕ) (V_S : Set V) :
    bcGenFunContaining (R := R) T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) V_S =
      (bcCountContaining T k V_S : R) := by
  rw [bcGenFunContaining_init_eq_lit hT, bcGenFunLitContaining, bcCountContaining]
  calc
    ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
        bcWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k (1 : R)) (fun _ ↦ (1 : R)) H
        = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
            (1 : R) := by
          refine Finset.sum_congr rfl fun H hH ↦
            bcWeight_init_one hT (mem_subgraphFinset.mp hH).1
    _ = ((subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H}).card : R) := by
          simp

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `oddRootGenFun` counts
repaired `v_{o_j}^k`-subtrees `|S_{≤ k, o_j}(T; v)|`. -/
theorem oddRootGenFun_init_eq_card [Finite V] (T : SimpleGraph V) (k : ℕ)
    (v : V) (j : Fin (k + 1)) :
    oddRootGenFun (R := R) T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v j =
      ((subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v j.1 H}).card : R) := by
  rw [oddRootGenFun_init_eq_restricted, oddRootGenFunRestricted]
  calc
    ∑ H ∈ subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v j.1 H},
        oddRootWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v j H
        = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v j.1 H}, (1 : R) := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hmem := mem_subgraphFinset.mp hH
          classical
          rw [oddRootWeight_def, evalShift_initVec,
            ite_eq_left_iff.mpr (fun h ↦ absurd hmem.2.2.1.symm h),
            one_mul, Finset.prod_const_one, mul_one]
          refine Finset.prod_eq_one fun u hu ↦ ?_
          have hne : u ≠ v := (Finset.mem_erase.mp hu).1
          have huH : u ∈ H.verts := mem_vertFinset.mp (Finset.mem_erase.mp hu).2
          have hdk : subgraphDegree H u ≤ k := hmem.1.2 u huH
          by_cases hodd : ¬ Even (T.dist v u)
          · rw [bcVertFactor_pos _ _ _ _ hodd, sumLe_initVec 1 hdk]
          · have hne1 : subgraphDegree H u ≠ 1 := fun h1 ↦
              hodd (Nat.not_even_iff_odd.mpr (hmem.2.2.2 u huH hne h1))
            rw [bcVertFactor_neg_nonleaf _ _ _ hodd hne1, sumLe_initVec 1 hdk]
    _ = ((subgraphFinset {H : T.Subgraph | IsOddRootedSubtree T k v j.1 H}).card : R) := by simp

/-- On initial weights `(1, 0, ..., 0; 1, 0, ..., 0)` and `g = 1`, `evenRootGenFun` counts
`v_{e_j}^k`-subtrees `|S_{≤ k, e_j}(T; v)|`. -/
theorem evenRootGenFun_init_eq_card [Finite V] (T : SimpleGraph V) (k : ℕ)
    (v : V) (j : Fin (k + 1)) :
    evenRootGenFun (R := R) T k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v j =
      ((subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v j.1 H}).card : R) := by
  rw [evenRootGenFun_init_eq_restricted, evenRootGenFunRestricted]
  calc
    ∑ H ∈ subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v j.1 H},
        evenRootWeight k (fun _ ↦ initVec k (1 : R)) (fun _ ↦ initVec k 1) (fun _ ↦ 1) v j H
        = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v j.1 H}, (1 : R) := by
          refine Finset.sum_congr rfl fun H hH ↦ ?_
          have hmem := mem_subgraphFinset.mp hH
          classical
          rw [evenRootWeight_def, evalShift_initVec,
            ite_eq_left_iff.mpr (fun h ↦ absurd hmem.2.2.1.symm h),
            one_mul, Finset.prod_const_one, mul_one]
          refine Finset.prod_eq_one fun u hu ↦ ?_
          have huH : u ∈ H.verts := mem_vertFinset.mp (Finset.mem_erase.mp hu).2
          have hdk : subgraphDegree H u ≤ k := hmem.1.2 u huH
          by_cases hev : Even (T.dist v u)
          · rw [bcVertFactor_pos _ _ _ _ hev, sumLe_initVec 1 hdk]
          · have hne1 : subgraphDegree H u ≠ 1 := fun h1 ↦ hev (hmem.2.2.2 u huH h1)
            rw [bcVertFactor_neg_nonleaf _ _ _ hev hne1, sumLe_initVec 1 hdk]
    _ = ((subgraphFinset {H : T.Subgraph | IsEvenRootedSubtree T k v j.1 H}).card : R) := by simp

end InitialWeights

end Papers.arxiv_2110_03307
