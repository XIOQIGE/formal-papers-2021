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

public import Papers.arxiv_2110_03307.SubtreeTheorems
public import Papers.arxiv_2110_03307.BCOddEvenTheorems
public import Papers.arxiv_2110_03307.BCContraction
public import Papers.arxiv_2110_03307.BCEdgeSplit
public import Papers.arxiv_2110_03307.BCPathAndBase

import Mathlib.Tactic.Ring

/-!
# Worked Example 1 for Degree-Bounded Subtree Enumeration

Formalizes Section 6, Example 1 (`\label{sec:algoforimplementanddiscuss}`, Fig. 1, L1021–1042) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`), verifying the
generating-function polynomials and subtree counts for `k = 4` on the 11-vertex double star
`D(4, 5)` over `{A, B, C, D, E, F, G, H, I, J, K}`:

- `ex1_subtreeGenFunTwoVerts` and `ex1_subtreeCountTwoVerts`:
  `F_{≤ 4}(T; (y, 0, 0, 0, 0), z; A, H)` and `η_{≤ 4}(T; A, H) = 165`.
- `ex1_subtreeGenFunVert` and `ex1_subtreeCountVert`:
  `F_{≤ 4}(T; (y, 0, 0, 0, 0), z; A)` and `η_{≤ 4}(T; A) = 406`.
- `ex1_subtreeGenFun` and `ex1_subtreeCount`:
  `F_{≤ 4}(T; (y, 0, 0, 0, 0), z)` and `η_{≤ 4}(T) = 446`.

See `Papers/arxiv-2110.03307/Example2.lean` for Example 2 (`k = 3`, 15-vertex tree).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 1. Induced-Subgraph Contraction Helpers -/

section InduceHelpers

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private def updVert [DecidableEq V] {k : ℕ} (f : V → Fin (k + 1) → R) (v : V)
    (w_new : Fin (k + 1) → R) : V → Fin (k + 1) → R :=
  fun x ↦ if x = v then w_new else f x

private def univIso [Fintype V] (T : SimpleGraph V) :
    T.induce ((Finset.univ : Finset V) : Set V) ≃g T where
  toFun x := x.1
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def eraseIso [DecidableEq V] {S : Finset V} {u : V} (hu : u ∈ S) :
    T.induce ((S.erase u : Finset V) : Set V) ≃g
      (T.induce (S : Set V)).induce ({(⟨u, hu⟩ : S)}ᶜ : Set S) where
  toFun x :=
    ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
      fun h ↦ (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val h)⟩
  invFun x := ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma induce_isLeaf {S : Finset V} [Fintype S] [DecidableRel (T.induce (S : Set V)).Adj]
    {u : V} (hu : u ∈ S) (hdeg : (T.induce (S : Set V)).degree ⟨u, hu⟩ = 1) :
    (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩ :=
  isLeaf_iff_degree_eq_one.mpr hdeg

private lemma isTree_induce_univ [Fintype V] (hT : T.IsTree) :
    (T.induce ((Finset.univ : Finset V) : Set V)).IsTree :=
  (univIso T).isTree_iff.mpr hT

private lemma isTree_induce_erase [DecidableEq V] {S : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u : V} (hu : u ∈ S)
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩) :
    (T.induce ((S.erase u : Finset V) : Set V)).IsTree :=
  (eraseIso (T := T) hu).isTree_iff.mpr (isTree_induce_compl_singleton hS hleaf)

private lemma subtreeContractWeight_eraseIso_eq [DecidableEq V] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    (fun x : ((S.erase u : Finset V) : Set V) ↦
      subtreeContractWeight (fun y : (S : Set V) ↦ f y.1)
        (fun e : Sym2 (S : Set V) ↦ g (e.map Subtype.val))
        ⟨u, hu⟩ ⟨v, hv⟩ (eraseIso (T := T) hu x)) =
      fun x ↦ updVert f v (contractStep (f v) (g s(u, v) * sumLe (f u) 1)) x.1 := by
  ext x j
  by_cases hxv : x.1 = v
  · have hvu : (⟨v, hv⟩ : (S : Set V)) ≠ ⟨u, hu⟩ :=
      fun h ↦ Finset.ne_of_mem_erase x.2 (hxv.trans (congrArg Subtype.val h))
    have hsub : eraseIso (T := T) hu x = ⟨⟨v, hv⟩, hvu⟩ :=
      Subtype.ext (Subtype.ext hxv)
    simp only [updVert, hxv, ↓reduceIte]
    rw [hsub, subtreeContractWeight_self _ _ hvu]
    rfl
  · have hsub : ((eraseIso (T := T) hu x).1 : (S : Set V)) ≠ ⟨v, hv⟩ :=
      fun h ↦ hxv (congrArg Subtype.val h)
    simp only [updVert, hxv, ↓reduceIte]
    rw [subtreeContractWeight_ne _ _ _ hsub]
    rfl

omit [CommSemiring R] in
private lemma edgeWeight_eraseIso_eq [DecidableEq V] {S : Finset V} {u : V} (hu : u ∈ S)
    (g : Sym2 V → R) :
    (fun e : Sym2 ((S.erase u : Finset V) : Set V) ↦
      g (((e.map (eraseIso (T := T) hu)).map Subtype.val).map Subtype.val)) =
      fun e ↦ g (e.map Subtype.val) := by
  ext e
  induction e using Sym2.ind with | _ a b => rfl

private lemma induce_subtreeGenFun_step [DecidableEq V] {S : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩)
    (hadj : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    subtreeGenFun (T.induce (S : Set V)) k (fun x ↦ f x.1) (fun e ↦ g (e.map Subtype.val)) =
      subtreeGenFun (T.induce ((S.erase u : Finset V) : Set V)) k
        (fun x ↦ updVert f v (contractStep (f v) (g s(u, v) * sumLe (f u) 1)) x.1)
        (fun e ↦ g (e.map Subtype.val)) + ∑ j : Fin (k + 1), f u j := by
  let _ : DecidableEq S := Subtype.instDecidableEq
  have h1 := subtreeGenFun_leaf_contraction hS hleaf hadj k (fun x : S ↦ f x.1)
    (fun e : Sym2 S ↦ g (e.map Subtype.val))
  have h2 := subtreeGenFun_congr_iso (eraseIso (T := T) hu) k
    (subtreeContractWeight (fun x : S ↦ f x.1) (fun e : Sym2 S ↦ g (e.map Subtype.val))
      ⟨u, hu⟩ ⟨v, hv⟩)
    (fun e ↦ g ((e.map Subtype.val).map Subtype.val))
  refine h1.trans ?_
  congr 1
  refine h2.symm.trans ?_
  congr 1
  · exact subtreeContractWeight_eraseIso_eq hu hv k f g
  · exact edgeWeight_eraseIso_eq hu g

private lemma induce_subtreeGenFunVert_step [DecidableEq V] {S : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u v v_i : V} (hu : u ∈ S) (hv : v ∈ S)
    (hvi : v_i ∈ S.erase u)
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩)
    (hadj : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    subtreeGenFunVert (T.induce (S : Set V)) k (fun x ↦ f x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, Finset.mem_of_mem_erase hvi⟩ =
      subtreeGenFunVert (T.induce ((S.erase u : Finset V) : Set V)) k
        (fun x ↦ updVert f v (contractStep (f v) (g s(u, v) * sumLe (f u) 1)) x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ := by
  let _ : DecidableEq S := Subtype.instDecidableEq
  have hne : (⟨v_i, Finset.mem_of_mem_erase hvi⟩ : S) ∈ ({(⟨u, hu⟩ : S)}ᶜ : Set S) :=
    Subtype.ext_iff.not.mpr (Finset.ne_of_mem_erase hvi)
  have h1 := subtreeGenFunVert_leaf_contraction hS hleaf hadj k (fun x : S ↦ f x.1)
    (fun e : Sym2 S ↦ g (e.map Subtype.val)) hne
  have h2 := subtreeGenFunVert_congr_iso (eraseIso (T := T) hu) k
    (subtreeContractWeight (fun x : S ↦ f x.1) (fun e : Sym2 S ↦ g (e.map Subtype.val))
      ⟨u, hu⟩ ⟨v, hv⟩)
    (fun e ↦ g ((e.map Subtype.val).map Subtype.val)) ⟨v_i, hvi⟩
  refine h1.trans (h2.symm.trans ?_)
  congr 1
  · exact subtreeContractWeight_eraseIso_eq hu hv k f g
  · exact edgeWeight_eraseIso_eq hu g

private lemma induce_subtreeGenFunTwoVerts_step [DecidableEq V] {S : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u v v_i v_j : V} (hu : u ∈ S) (hv : v ∈ S)
    (hvi : v_i ∈ S.erase u) (hvj : v_j ∈ S.erase u) (hvij : v_i ≠ v_j)
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩)
    (hadj : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (k : ℕ) (f : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    subtreeGenFunTwoVerts (T.induce (S : Set V)) k (fun x ↦ f x.1)
        (fun e ↦ g (e.map Subtype.val))
        ⟨v_i, Finset.mem_of_mem_erase hvi⟩ ⟨v_j, Finset.mem_of_mem_erase hvj⟩ =
      subtreeGenFunTwoVerts (T.induce ((S.erase u : Finset V) : Set V)) k
        (fun x ↦ updVert f v (contractStep (f v) (g s(u, v) * sumLe (f u) 1)) x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩ := by
  let _ : DecidableEq S := Subtype.instDecidableEq
  have hne_i : (⟨v_i, Finset.mem_of_mem_erase hvi⟩ : S) ∈ ({(⟨u, hu⟩ : S)}ᶜ : Set S) :=
    Subtype.ext_iff.not.mpr (Finset.ne_of_mem_erase hvi)
  have hne_j : (⟨v_j, Finset.mem_of_mem_erase hvj⟩ : S) ∈ ({(⟨u, hu⟩ : S)}ᶜ : Set S) :=
    Subtype.ext_iff.not.mpr (Finset.ne_of_mem_erase hvj)
  have hne_ij : (⟨v_i, Finset.mem_of_mem_erase hvi⟩ : S) ≠ ⟨v_j, Finset.mem_of_mem_erase hvj⟩ :=
    fun h ↦ hvij (congrArg Subtype.val h)
  have h1 := subtreeGenFunTwoVerts_leaf_contraction hS hleaf hadj k (fun x : S ↦ f x.1)
    (fun e : Sym2 S ↦ g (e.map Subtype.val)) hne_i hne_j hne_ij
  have h2 := subtreeGenFunTwoVerts_congr_iso (eraseIso (T := T) hu) k
    (subtreeContractWeight (fun x : S ↦ f x.1) (fun e : Sym2 S ↦ g (e.map Subtype.val))
      ⟨u, hu⟩ ⟨v, hv⟩)
    (fun e ↦ g ((e.map Subtype.val).map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩
  refine h1.trans (h2.symm.trans ?_)
  congr 1
  · exact subtreeContractWeight_eraseIso_eq hu hv k f g
  · exact edgeWeight_eraseIso_eq hu g

end InduceHelpers

/-! ### 2. Example 1 (`k = 4`, Double Star `D(4, 5)`) -/

section Example1

/-- Vertex set `{A, B, C, D, E, F, G, H, I, J, K}` of the 11-vertex tree in Example 1 (Fig. 1). -/
inductive Ex1Vert
  | A | B | C | D | E | F | G | H | I | J | K
  deriving DecidableEq

instance : Nonempty Ex1Vert := ⟨.A⟩

instance : Fintype Ex1Vert :=
  ⟨{.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K}, fun x ↦ by cases x <;> simp⟩

/-- Adjacency predicate for the 11-vertex double star `D(4, 5)` of Example 1. -/
@[expose] def ex1Adj : Ex1Vert → Ex1Vert → Bool
  | .A, .F | .F, .A => true
  | .A, .B | .B, .A | .A, .C | .C, .A | .A, .D | .D, .A | .A, .E | .E, .A => true
  | .F, .G | .G, .F | .F, .H | .H, .F | .F, .I | .I, .F | .F, .J | .J, .F | .F, .K | .K, .F => true
  | _, _ => false

/-- The 11-vertex double star `D(4, 5)` of Example 1 (`k = 4`): central edge `(A, F)`, leaves
`B, C, D, E` attached to `A`, and leaves `G, H, I, J, K` attached to `F`. -/
@[expose] def ex1Tree : SimpleGraph Ex1Vert where
  Adj u v := ex1Adj u v = true
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> decide⟩
  loopless := ⟨fun u ↦ by cases u <;> decide⟩

instance : DecidableRel ex1Tree.Adj := fun u v ↦ Bool.decEq (ex1Adj u v) true

/-- The graph `ex1Tree` is a tree (connected with `10 + 1 = 11` vertices). -/
theorem ex1Tree_isTree : ex1Tree.IsTree := by
  have hreach : ∀ v : Ex1Vert, ex1Tree.Reachable Ex1Vert.A v := by
    intro v
    cases v
    · exact Reachable.refl Ex1Vert.A
    · exact Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.B)
    · exact Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.C)
    · exact Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.D)
    · exact Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.E)
    · exact Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.F)
    · exact (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.F)).trans
        (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.F Ex1Vert.G))
    · exact (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.F)).trans
        (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.F Ex1Vert.H))
    · exact (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.F)).trans
        (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.F Ex1Vert.I))
    · exact (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.F)).trans
        (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.F Ex1Vert.J))
    · exact (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.A Ex1Vert.F)).trans
        (Adj.reachable (by decide : ex1Tree.Adj Ex1Vert.F Ex1Vert.K))
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
  decide

section Ex1Eval

private def ex1Vec {R : Type*} (a0 a1 a2 a3 a4 : R) : Fin 5 → R
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

@[simp] private lemma ex1Vec_0 {R : Type*} (a0 a1 a2 a3 a4 : R) :
    ex1Vec a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] private lemma ex1Vec_1 {R : Type*} (a0 a1 a2 a3 a4 : R) :
    ex1Vec a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] private lemma ex1Vec_2 {R : Type*} (a0 a1 a2 a3 a4 : R) :
    ex1Vec a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] private lemma ex1Vec_3 {R : Type*} (a0 a1 a2 a3 a4 : R) :
    ex1Vec a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] private lemma ex1Vec_4 {R : Type*} (a0 a1 a2 a3 a4 : R) :
    ex1Vec a0 a1 a2 a3 a4 4 = a4 := rfl

variable {R : Type*} [CommSemiring R]

private lemma sumLe_ex1Vec_1 (a0 a1 a2 a3 a4 : R) :
    sumLe (ex1Vec a0 a1 a2 a3 a4) 1 = a0 + a1 + a2 + a3 := by
  rw [sumLe_def, Fin.sum_univ_five]
  simp [add_assoc]

private lemma sumLe_ex1Vec_2 (a0 a1 a2 a3 a4 : R) :
    sumLe (ex1Vec a0 a1 a2 a3 a4) 2 = a0 + a1 + a2 := by
  rw [sumLe_def, Fin.sum_univ_five]
  simp [add_assoc]

private lemma sum_ex1Vec (a0 a1 a2 a3 a4 : R) :
    (∑ j : Fin 5, ex1Vec a0 a1 a2 a3 a4 j) = a0 + a1 + a2 + a3 + a4 := by
  rw [Fin.sum_univ_five]
  simp [add_assoc]

private lemma contractStep_ex1Vec (a0 a1 a2 a3 a4 c : R) :
    contractStep (ex1Vec a0 a1 a2 a3 a4) c =
      ex1Vec a0 (a1 + a0 * c) (a2 + a1 * c) (a3 + a2 * c) (a4 + a3 * c) := by
  rw [contractStep_def]
  ext i
  fin_cases i <;> rfl

private lemma initVec_4_eq_ex1Vec (y : R) :
    initVec 4 y = ex1Vec y 0 0 0 0 := by
  rw [initVec_def]
  ext i
  fin_cases i <;> rfl

private def ex1W0 (y : R) : Fin 5 → R := ex1Vec y 0 0 0 0
private def ex1W1 (y z : R) : Fin 5 → R := ex1Vec y (y ^ 2 * z) 0 0 0
private def ex1W2 (y z : R) : Fin 5 → R :=
  ex1Vec y (2 * y ^ 2 * z) (y ^ 3 * z ^ 2) 0 0
private def ex1W3 (y z : R) : Fin 5 → R :=
  ex1Vec y (3 * y ^ 2 * z) (3 * y ^ 3 * z ^ 2) (y ^ 4 * z ^ 3) 0
private def ex1W4 (y z : R) : Fin 5 → R :=
  ex1Vec y (4 * y ^ 2 * z) (6 * y ^ 3 * z ^ 2) (4 * y ^ 4 * z ^ 3) (y ^ 5 * z ^ 4)
private def ex1W5 (y z : R) : Fin 5 → R :=
  ex1Vec y (5 * y ^ 2 * z) (10 * y ^ 3 * z ^ 2) (10 * y ^ 4 * z ^ 3) (5 * y ^ 5 * z ^ 4)
private def ex1WFinal (y z : R) : Fin 5 → R :=
  ex1Vec y
    (5 * y ^ 2 * z + 5 * y ^ 3 * z ^ 2 + 10 * y ^ 4 * z ^ 3 + 10 * y ^ 5 * z ^ 4)
    (10 * y ^ 3 * z ^ 2 + 20 * y ^ 4 * z ^ 3 + 40 * y ^ 5 * z ^ 4 + 40 * y ^ 6 * z ^ 5)
    (10 * y ^ 4 * z ^ 3 + 30 * y ^ 5 * z ^ 4 + 60 * y ^ 6 * z ^ 5 + 60 * y ^ 7 * z ^ 6)
    (5 * y ^ 5 * z ^ 4 + 20 * y ^ 6 * z ^ 5 + 40 * y ^ 7 * z ^ 6 + 40 * y ^ 8 * z ^ 7)

private lemma step_w0_w1 (y z : R) :
    contractStep (ex1W0 y) (z * sumLe (ex1W0 y) 1) = ex1W1 y z := by
  simp only [ex1W0, ex1W1, sumLe_ex1Vec_1, contractStep_ex1Vec]
  ext i; fin_cases i <;> dsimp [ex1Vec] <;> ring

private lemma step_w1_w2 (y z : R) :
    contractStep (ex1W1 y z) (z * sumLe (ex1W0 y) 1) = ex1W2 y z := by
  simp only [ex1W0, ex1W1, ex1W2, sumLe_ex1Vec_1, contractStep_ex1Vec]
  ext i; fin_cases i <;> dsimp [ex1Vec] <;> ring

private lemma step_w2_w3 (y z : R) :
    contractStep (ex1W2 y z) (z * sumLe (ex1W0 y) 1) = ex1W3 y z := by
  simp only [ex1W0, ex1W2, ex1W3, sumLe_ex1Vec_1, contractStep_ex1Vec]
  ext i; fin_cases i <;> dsimp [ex1Vec] <;> ring

private lemma step_w3_w4 (y z : R) :
    contractStep (ex1W3 y z) (z * sumLe (ex1W0 y) 1) = ex1W4 y z := by
  simp only [ex1W0, ex1W3, ex1W4, sumLe_ex1Vec_1, contractStep_ex1Vec]
  ext i; fin_cases i <;> dsimp [ex1Vec] <;> ring

private lemma step_w4_w5 (y z : R) :
    contractStep (ex1W4 y z) (z * sumLe (ex1W0 y) 1) = ex1W5 y z := by
  simp only [ex1W0, ex1W4, ex1W5, sumLe_ex1Vec_1, contractStep_ex1Vec]
  ext i; fin_cases i <;> dsimp [ex1Vec] <;> ring

private lemma step_w4_wFinal (y z : R) :
    contractStep (ex1W4 y z) (z * sumLe (ex1W5 y z) 1) = ex1WFinal y z := by
  simp only [ex1W4, ex1W5, ex1WFinal, sumLe_ex1Vec_1, contractStep_ex1Vec]
  ext i; fin_cases i <;> dsimp [ex1Vec] <;> ring

private abbrev ex1S1 : Finset Ex1Vert := (Finset.univ : Finset Ex1Vert).erase .B
private abbrev ex1S2 : Finset Ex1Vert := ex1S1.erase .C
private abbrev ex1S3 : Finset Ex1Vert := ex1S2.erase .D
private abbrev ex1S4 : Finset Ex1Vert := ex1S3.erase .E
private abbrev ex1S5 : Finset Ex1Vert := ex1S4.erase .G
private abbrev ex1S6 : Finset Ex1Vert := ex1S5.erase .I
private abbrev ex1S7 : Finset Ex1Vert := ex1S6.erase .J
private abbrev ex1S8 : Finset Ex1Vert := ex1S7.erase .K
private abbrev ex1S9 : Finset Ex1Vert := ex1S8.erase .H
private abbrev ex1S10 : Finset Ex1Vert := ex1S9.erase .F

private def ex1F0 (y : R) : Ex1Vert → Fin 5 → R := fun _ ↦ ex1W0 y
private def ex1F1 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W1 y z
  | _ => ex1W0 y
private def ex1F2 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W2 y z
  | _ => ex1W0 y
private def ex1F3 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W3 y z
  | _ => ex1W0 y
private def ex1F4 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W4 y z
  | _ => ex1W0 y
private def ex1F5 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W4 y z
  | .F => ex1W1 y z
  | _ => ex1W0 y
private def ex1F6 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W4 y z
  | .F => ex1W2 y z
  | _ => ex1W0 y
private def ex1F7 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W4 y z
  | .F => ex1W3 y z
  | _ => ex1W0 y
private def ex1F8 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W4 y z
  | .F => ex1W4 y z
  | _ => ex1W0 y
private def ex1F9 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1W4 y z
  | .F => ex1W5 y z
  | _ => ex1W0 y
private def ex1F10 (y z : R) : Ex1Vert → Fin 5 → R
  | .A => ex1WFinal y z
  | .F => ex1W5 y z
  | _ => ex1W0 y

private lemma ex1_upd1 (y z : R) :
    updVert (ex1F0 y) .A (contractStep (ex1F0 y .A) (z * sumLe (ex1F0 y .B) 1)) = ex1F1 y z := by
  ext x; cases x <;> simp [updVert, ex1F0, ex1F1, step_w0_w1]

private lemma ex1_upd2 (y z : R) :
    updVert (ex1F1 y z) .A (contractStep (ex1F1 y z .A) (z * sumLe (ex1F1 y z .C) 1)) =
      ex1F2 y z := by
  ext x; cases x <;> simp [updVert, ex1F1, ex1F2, step_w1_w2]

private lemma ex1_upd3 (y z : R) :
    updVert (ex1F2 y z) .A (contractStep (ex1F2 y z .A) (z * sumLe (ex1F2 y z .D) 1)) =
      ex1F3 y z := by
  ext x; cases x <;> simp [updVert, ex1F2, ex1F3, step_w2_w3]

private lemma ex1_upd4 (y z : R) :
    updVert (ex1F3 y z) .A (contractStep (ex1F3 y z .A) (z * sumLe (ex1F3 y z .E) 1)) =
      ex1F4 y z := by
  ext x; cases x <;> simp [updVert, ex1F3, ex1F4, step_w3_w4]

private lemma ex1_upd5 (y z : R) :
    updVert (ex1F4 y z) .F (contractStep (ex1F4 y z .F) (z * sumLe (ex1F4 y z .G) 1)) =
      ex1F5 y z := by
  ext x; cases x <;> simp [updVert, ex1F4, ex1F5, step_w0_w1]

private lemma ex1_upd6 (y z : R) :
    updVert (ex1F5 y z) .F (contractStep (ex1F5 y z .F) (z * sumLe (ex1F5 y z .I) 1)) =
      ex1F6 y z := by
  ext x; cases x <;> simp [updVert, ex1F5, ex1F6, step_w1_w2]

private lemma ex1_upd7 (y z : R) :
    updVert (ex1F6 y z) .F (contractStep (ex1F6 y z .F) (z * sumLe (ex1F6 y z .J) 1)) =
      ex1F7 y z := by
  ext x; cases x <;> simp [updVert, ex1F6, ex1F7, step_w2_w3]

private lemma ex1_upd8 (y z : R) :
    updVert (ex1F7 y z) .F (contractStep (ex1F7 y z .F) (z * sumLe (ex1F7 y z .K) 1)) =
      ex1F8 y z := by
  ext x; cases x <;> simp [updVert, ex1F7, ex1F8, step_w3_w4]

private lemma ex1_upd9 (y z : R) :
    updVert (ex1F8 y z) .F (contractStep (ex1F8 y z .F) (z * sumLe (ex1F8 y z .H) 1)) =
      ex1F9 y z := by
  ext x; cases x <;> simp [updVert, ex1F8, ex1F9, step_w4_w5]

private lemma ex1_upd10 (y z : R) :
    updVert (ex1F9 y z) .A (contractStep (ex1F9 y z .A) (z * sumLe (ex1F9 y z .F) 1)) =
      ex1F10 y z := by
  ext x; cases x <;> simp [updVert, ex1F9, ex1F10, step_w4_wFinal]

private lemma ex1S1_isTree : (ex1Tree.induce (ex1S1 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase (isTree_induce_univ ex1Tree_isTree)
    (u := .B) (Finset.mem_univ _) (induce_isLeaf (Finset.mem_univ _) (by decide))

private lemma ex1S2_isTree : (ex1Tree.induce (ex1S2 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S1_isTree (u := .C) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S3_isTree : (ex1Tree.induce (ex1S3 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S2_isTree (u := .D) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S4_isTree : (ex1Tree.induce (ex1S4 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S3_isTree (u := .E) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S5_isTree : (ex1Tree.induce (ex1S5 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S4_isTree (u := .G) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S6_isTree : (ex1Tree.induce (ex1S6 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S5_isTree (u := .I) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S7_isTree : (ex1Tree.induce (ex1S7 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S6_isTree (u := .J) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S8_isTree : (ex1Tree.induce (ex1S8 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S7_isTree (u := .K) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S9_isTree : (ex1Tree.induce (ex1S9 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S8_isTree (u := .H) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1S10_isTree : (ex1Tree.induce (ex1S10 : Set Ex1Vert)).IsTree :=
  isTree_induce_erase ex1S9_isTree (u := .F) (by decide) (induce_isLeaf (by decide) (by decide))

private lemma ex1_path_AFH_eval (y z : R) :
    subtreeGenFunTwoVerts (ex1Tree.induce (ex1S8 : Set Ex1Vert)) 4
        (fun x ↦ ex1F8 y z x.1) (fun _ ↦ z)
        ⟨.A, by decide⟩ ⟨.H, by decide⟩ =
      24 * y ^ 8 * z ^ 7 + 52 * y ^ 7 * z ^ 6 + 52 * y ^ 6 * z ^ 5 +
        28 * y ^ 5 * z ^ 4 + 8 * y ^ 4 * z ^ 3 + y ^ 3 * z ^ 2 := by
  let T8 := ex1Tree.induce (ex1S8 : Set Ex1Vert)
  let a8 : ex1S8 := ⟨.A, by decide⟩
  let f8 : ex1S8 := ⟨.F, by decide⟩
  let h8 : ex1S8 := ⟨.H, by decide⟩
  have hT8 : T8.IsTree := ex1S8_isTree
  let p0 : T8.Walk a8 h8 :=
    Walk.cons (v := f8) (by decide) (Walk.cons (v := h8) (by decide) Walk.nil)
  have hp0 : p0.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [f8, h8]))
      (by simp [a8, f8, h8])
  have hpath : ∀ w : ex1S8, w ∈ (hT8.uniquePath a8 h8).support := by
    have _ := isAcyclic_iff_subsingleton_path.mp hT8.isAcyclic a8 h8
    have hpeq : hT8.uniquePath a8 h8 = p0 :=
      congrArg Subtype.val (Subsingleton.elim ⟨hT8.uniquePath a8 h8, hT8.uniquePath_isPath a8 h8⟩
        (⟨p0, hp0⟩ : T8.Path a8 h8))
    rw [hpeq]
    intro w
    rcases w with ⟨w, hw⟩
    fin_cases w <;> first | exact absurd hw (by decide) | simp [p0, a8, f8, h8]
  rw [subtreeGenFunTwoVerts_of_eq_path hT8 (by decide) hpath 4 _ _]
  have _ := isAcyclic_iff_subsingleton_path.mp hT8.isAcyclic a8 h8
  have hpeq : hT8.uniquePath a8 h8 = p0 :=
    congrArg Subtype.val (Subsingleton.elim ⟨hT8.uniquePath a8 h8, hT8.uniquePath_isPath a8 h8⟩
      (⟨p0, hp0⟩ : T8.Path a8 h8))
  rw [hpeq]
  have hlen : p0.length = 2 := rfl
  have hico : Finset.Ico 1 p0.length = {1} := by rw [hlen]; decide
  have hrng : Finset.range p0.length = {0, 1} := by rw [hlen]; decide
  rw [hico, hrng, Finset.prod_singleton, Finset.prod_pair (by decide)]
  change sumLe (ex1W4 y z) 1 * sumLe (ex1W0 y) 1 * sumLe (ex1W4 y z) 2 * (z * z) = _
  simp only [ex1W4, ex1W0, sumLe_ex1Vec_1, sumLe_ex1Vec_2]
  ring

/-- Example 1 (L1039): generating function `F_{≤ 4}(T; (y, 0, 0, 0, 0), z; A, H)` of subtrees
containing vertices `A` and `H` with maximum degree at most `4`. -/
theorem ex1_subtreeGenFunTwoVerts (y z : R) :
    subtreeGenFunTwoVerts ex1Tree 4 (fun _ ↦ initVec 4 y) (fun _ ↦ z) Ex1Vert.A Ex1Vert.H =
      24 * y ^ 8 * z ^ 7 + 52 * y ^ 7 * z ^ 6 + 52 * y ^ 6 * z ^ 5 +
        28 * y ^ 5 * z ^ 4 + 8 * y ^ 4 * z ^ 3 + y ^ 3 * z ^ 2 := by
  have hinit : (fun _ : Ex1Vert ↦ initVec 4 y) = ex1F0 y := by
    rw [initVec_4_eq_ex1Vec]; rfl
  have h0 := subtreeGenFunTwoVerts_congr_iso (univIso ex1Tree) 4
    (ex1F0 y) (fun _ ↦ z) ⟨.A, Finset.mem_univ _⟩ ⟨.H, Finset.mem_univ _⟩
  rw [hinit]
  refine h0.symm.trans ?_
  change subtreeGenFunTwoVerts (ex1Tree.induce ((Finset.univ : Finset Ex1Vert) : Set Ex1Vert)) 4
    (fun x ↦ ex1F0 y x.1) (fun e ↦ (fun _ ↦ z) (e.map Subtype.val))
    ⟨.A, Finset.mem_univ _⟩ ⟨.H, Finset.mem_univ _⟩ = _
  rw [induce_subtreeGenFunTwoVerts_step (f := ex1F0 y) (g := fun _ ↦ z)
      (isTree_induce_univ ex1Tree_isTree) (u := .B) (v := .A) (Finset.mem_univ _)
      (Finset.mem_univ _) (by decide) (by decide) (by decide)
      (induce_isLeaf (Finset.mem_univ _) (by decide)) (by decide) 4,
    ex1_upd1,
    induce_subtreeGenFunTwoVerts_step (f := ex1F1 y z) (g := fun _ ↦ z)
      ex1S1_isTree (u := .C) (v := .A) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd2,
    induce_subtreeGenFunTwoVerts_step (f := ex1F2 y z) (g := fun _ ↦ z)
      ex1S2_isTree (u := .D) (v := .A) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd3,
    induce_subtreeGenFunTwoVerts_step (f := ex1F3 y z) (g := fun _ ↦ z)
      ex1S3_isTree (u := .E) (v := .A) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd4,
    induce_subtreeGenFunTwoVerts_step (f := ex1F4 y z) (g := fun _ ↦ z)
      ex1S4_isTree (u := .G) (v := .F) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd5,
    induce_subtreeGenFunTwoVerts_step (f := ex1F5 y z) (g := fun _ ↦ z)
      ex1S5_isTree (u := .I) (v := .F) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd6,
    induce_subtreeGenFunTwoVerts_step (f := ex1F6 y z) (g := fun _ ↦ z)
      ex1S6_isTree (u := .J) (v := .F) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd7,
    induce_subtreeGenFunTwoVerts_step (f := ex1F7 y z) (g := fun _ ↦ z)
      ex1S7_isTree (u := .K) (v := .F) (by decide) (by decide) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd8]
  exact ex1_path_AFH_eval y z

/-- Example 1 (L1042): `η_{≤ 4}(T; A, H) = 165`. -/
theorem ex1_subtreeCountTwoVerts :
    subtreeCountContaining ex1Tree 4 {Ex1Vert.A, Ex1Vert.H} = 165 := by
  have h := ex1_subtreeGenFunTwoVerts (R := ℕ) 1 1
  rw [subtreeGenFunTwoVerts_def, subtreeGenFunContaining_init_eq_count] at h
  norm_num at h
  exact h

private lemma ex1S10_subsingleton : Subsingleton ex1S10 := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  fin_cases x <;> fin_cases y <;>
    (first | exact absurd hx (by decide) | exact absurd hy (by decide) | rfl)

/-- Example 1 (L1039): generating function `F_{≤ 4}(T; (y, 0, 0, 0, 0), z; A)` of subtrees
containing vertex `A` with maximum degree at most `4`. -/
theorem ex1_subtreeGenFunVert (y z : R) :
    subtreeGenFunVert ex1Tree 4 (fun _ ↦ initVec 4 y) (fun _ ↦ z) Ex1Vert.A =
      40 * y ^ 8 * z ^ 7 + 100 * y ^ 7 * z ^ 6 + 120 * y ^ 6 * z ^ 5 +
        85 * y ^ 5 * z ^ 4 + 40 * y ^ 4 * z ^ 3 + 15 * y ^ 3 * z ^ 2 +
        5 * y ^ 2 * z + y := by
  have hinit : (fun _ : Ex1Vert ↦ initVec 4 y) = ex1F0 y := by
    rw [initVec_4_eq_ex1Vec]; rfl
  have h0 := subtreeGenFunVert_congr_iso (univIso ex1Tree) 4
    (ex1F0 y) (fun _ ↦ z) ⟨.A, Finset.mem_univ _⟩
  rw [hinit]
  refine h0.symm.trans ?_
  change subtreeGenFunVert (ex1Tree.induce ((Finset.univ : Finset Ex1Vert) : Set Ex1Vert)) 4
    (fun x ↦ ex1F0 y x.1) (fun e ↦ (fun _ ↦ z) (e.map Subtype.val))
    ⟨.A, Finset.mem_univ _⟩ = _
  rw [induce_subtreeGenFunVert_step (f := ex1F0 y) (g := fun _ ↦ z)
      (isTree_induce_univ ex1Tree_isTree) (u := .B) (v := .A) (Finset.mem_univ _)
      (Finset.mem_univ _) (by decide) (induce_isLeaf (Finset.mem_univ _) (by decide))
      (by decide) 4,
    ex1_upd1,
    induce_subtreeGenFunVert_step (f := ex1F1 y z) (g := fun _ ↦ z)
      ex1S1_isTree (u := .C) (v := .A) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd2,
    induce_subtreeGenFunVert_step (f := ex1F2 y z) (g := fun _ ↦ z)
      ex1S2_isTree (u := .D) (v := .A) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd3,
    induce_subtreeGenFunVert_step (f := ex1F3 y z) (g := fun _ ↦ z)
      ex1S3_isTree (u := .E) (v := .A) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd4,
    induce_subtreeGenFunVert_step (f := ex1F4 y z) (g := fun _ ↦ z)
      ex1S4_isTree (u := .G) (v := .F) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd5,
    induce_subtreeGenFunVert_step (f := ex1F5 y z) (g := fun _ ↦ z)
      ex1S5_isTree (u := .I) (v := .F) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd6,
    induce_subtreeGenFunVert_step (f := ex1F6 y z) (g := fun _ ↦ z)
      ex1S6_isTree (u := .J) (v := .F) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd7,
    induce_subtreeGenFunVert_step (f := ex1F7 y z) (g := fun _ ↦ z)
      ex1S7_isTree (u := .K) (v := .F) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd8,
    induce_subtreeGenFunVert_step (f := ex1F8 y z) (g := fun _ ↦ z)
      ex1S8_isTree (u := .H) (v := .F) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd9,
    induce_subtreeGenFunVert_step (f := ex1F9 y z) (g := fun _ ↦ z)
      ex1S9_isTree (u := .F) (v := .A) (by decide) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd10]
  have _ : Subsingleton ex1S10 := ex1S10_subsingleton
  rw [subtreeGenFunVert_of_subsingleton]
  simp only [ex1F10, ex1WFinal]
  rw [Fin.sum_univ_five]
  dsimp [ex1Vec]
  ring

/-- Example 1 (L1042): `η_{≤ 4}(T; A) = 406`. -/
theorem ex1_subtreeCountVert :
    subtreeCountContaining ex1Tree 4 {Ex1Vert.A} = 406 := by
  have h := ex1_subtreeGenFunVert (R := ℕ) 1 1
  rw [subtreeGenFunVert_def, subtreeGenFunContaining_init_eq_count] at h
  norm_num at h
  exact h

/-- Example 1 (L1039): generating function `F_{≤ 4}(T; (y, 0, 0, 0, 0), z)` of all subtrees
maximum degree at most `4`. -/
theorem ex1_subtreeGenFun (y z : R) :
    subtreeGenFun ex1Tree 4 (fun _ ↦ initVec 4 y) (fun _ ↦ z) =
      11 * y + 10 * y ^ 2 * z + 25 * y ^ 3 * z ^ 2 + 50 * y ^ 4 * z ^ 3 +
        90 * y ^ 5 * z ^ 4 + 120 * y ^ 6 * z ^ 5 + 100 * y ^ 7 * z ^ 6 + 40 * y ^ 8 * z ^ 7 := by
  have hinit : (fun _ : Ex1Vert ↦ initVec 4 y) = ex1F0 y := by
    rw [initVec_4_eq_ex1Vec]; rfl
  have h0 := subtreeGenFun_congr_iso (univIso ex1Tree) 4 (ex1F0 y) (fun _ ↦ z)
  rw [hinit]
  refine h0.symm.trans ?_
  change subtreeGenFun (ex1Tree.induce ((Finset.univ : Finset Ex1Vert) : Set Ex1Vert)) 4
    (fun x ↦ ex1F0 y x.1) (fun e ↦ (fun _ ↦ z) (e.map Subtype.val)) = _
  rw [induce_subtreeGenFun_step (f := ex1F0 y) (g := fun _ ↦ z)
      (isTree_induce_univ ex1Tree_isTree) (u := .B) (v := .A) (Finset.mem_univ _)
      (Finset.mem_univ _) (induce_isLeaf (Finset.mem_univ _) (by decide)) (by decide) 4,
    ex1_upd1,
    induce_subtreeGenFun_step (f := ex1F1 y z) (g := fun _ ↦ z)
      ex1S1_isTree (u := .C) (v := .A) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd2,
    induce_subtreeGenFun_step (f := ex1F2 y z) (g := fun _ ↦ z)
      ex1S2_isTree (u := .D) (v := .A) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd3,
    induce_subtreeGenFun_step (f := ex1F3 y z) (g := fun _ ↦ z)
      ex1S3_isTree (u := .E) (v := .A) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd4,
    induce_subtreeGenFun_step (f := ex1F4 y z) (g := fun _ ↦ z)
      ex1S4_isTree (u := .G) (v := .F) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd5,
    induce_subtreeGenFun_step (f := ex1F5 y z) (g := fun _ ↦ z)
      ex1S5_isTree (u := .I) (v := .F) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd6,
    induce_subtreeGenFun_step (f := ex1F6 y z) (g := fun _ ↦ z)
      ex1S6_isTree (u := .J) (v := .F) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd7,
    induce_subtreeGenFun_step (f := ex1F7 y z) (g := fun _ ↦ z)
      ex1S7_isTree (u := .K) (v := .F) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd8,
    induce_subtreeGenFun_step (f := ex1F8 y z) (g := fun _ ↦ z)
      ex1S8_isTree (u := .H) (v := .F) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd9,
    induce_subtreeGenFun_step (f := ex1F9 y z) (g := fun _ ↦ z)
      ex1S9_isTree (u := .F) (v := .A) (by decide) (by decide)
      (induce_isLeaf (by decide) (by decide)) (by decide) 4,
    ex1_upd10]
  have _ : Subsingleton ex1S10 := ex1S10_subsingleton
  rw [subtreeGenFun_of_subsingleton _ 4 _ _ ⟨.A, by decide⟩]
  simp only [ex1F0, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, ex1F8, ex1F9, ex1F10,
    ex1WFinal, ex1W5, ex1W0]
  rw [sum_ex1Vec, sum_ex1Vec, sum_ex1Vec]
  ring

/-- Example 1 (L1042): `η_{≤ 4}(T) = 446`. -/
theorem ex1_subtreeCount :
    subtreeCount ex1Tree 4 = 446 := by
  have h := ex1_subtreeGenFun (R := ℕ) 1 1
  rw [subtreeGenFun_init_eq_count] at h
  norm_num at h
  exact h

end Ex1Eval

end Example1

end Papers.arxiv_2110_03307
