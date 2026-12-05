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

public import Papers.arxiv_2110_03307.BCAlgorithms

import Mathlib.Tactic.Ring

/-!
# Setup and Helpers for Worked Example 2

Defines the 15-vertex tree `ex2Tree` (`Ex2Vert`, Section 6, Example 2 of
`ESandBCsdegk.tex`, `arXiv:2110.03307v1`) together with its tree
proof `ex2Tree_isTree`, induced-subgraph leaf-contraction and sector-splitting helpers, and
compact `Fin 4` generating-function vector utilities for `Papers/arxiv-2110.03307/Example2.lean`.
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 1. Example 2 Tree (`k = 3`, 15 Vertices) -/

section Ex2Tree

/-- Vertex set `{A, B, C, D, E, F, G, H, I, J, K, L, M, N, P}` of the 15-vertex tree in
Example 2 (`Figs. 2–4`, L1045–1101). -/
inductive Ex2Vert
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | P
  deriving DecidableEq

instance : Nonempty Ex2Vert := ⟨.A⟩

instance : Fintype Ex2Vert :=
  ⟨{.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M, .N, .P},
    fun x ↦ by cases x <;> simp⟩

/-- Adjacency predicate for the 15-vertex tree of Example 2. -/
@[expose] def ex2Adj : Ex2Vert → Ex2Vert → Bool
  | .A, .B | .B, .A | .A, .C | .C, .A | .A, .D | .D, .A | .A, .E | .E, .A => true
  | .E, .F | .F, .E | .E, .G | .G, .E | .G, .H | .H, .G | .E, .I | .I, .E => true
  | .I, .J | .J, .I | .I, .K | .K, .I => true
  | .K, .L | .L, .K | .K, .M | .M, .K | .K, .N | .N, .K | .N, .P | .P, .N => true
  | _, _ => false

/-- The 15-vertex tree of Example 2 (`k = 3`). -/
@[expose] def ex2Tree : SimpleGraph Ex2Vert where
  Adj u v := ex2Adj u v = true
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> decide⟩
  loopless := ⟨fun u ↦ by cases u <;> decide⟩

instance : DecidableRel ex2Tree.Adj := fun u v ↦ Bool.decEq (ex2Adj u v) true

/-- The graph `ex2Tree` is a tree (connected with `14 + 1 = 15` vertices). -/
theorem ex2Tree_isTree : ex2Tree.IsTree := by
  have hreach : ∀ v : Ex2Vert, ex2Tree.Reachable Ex2Vert.A v := by
    have hAE : ex2Tree.Reachable Ex2Vert.A .E :=
      Adj.reachable (by decide : ex2Tree.Adj Ex2Vert.A .E)
    have hAI : ex2Tree.Reachable .A .I :=
      hAE.trans (Adj.reachable (by decide : ex2Tree.Adj .E .I))
    have hAK : ex2Tree.Reachable .A .K :=
      hAI.trans (Adj.reachable (by decide : ex2Tree.Adj .I .K))
    intro v
    cases v
    · exact Reachable.refl Ex2Vert.A
    · exact Adj.reachable (by decide : ex2Tree.Adj .A .B)
    · exact Adj.reachable (by decide : ex2Tree.Adj .A .C)
    · exact Adj.reachable (by decide : ex2Tree.Adj .A .D)
    · exact hAE
    · exact hAE.trans (Adj.reachable (by decide : ex2Tree.Adj .E .F))
    · exact hAE.trans (Adj.reachable (by decide : ex2Tree.Adj .E .G))
    · exact (hAE.trans (Adj.reachable (by decide : ex2Tree.Adj .E .G))).trans
        (Adj.reachable (by decide : ex2Tree.Adj .G .H))
    · exact hAI
    · exact hAI.trans (Adj.reachable (by decide : ex2Tree.Adj .I .J))
    · exact hAK
    · exact hAK.trans (Adj.reachable (by decide : ex2Tree.Adj .K .L))
    · exact hAK.trans (Adj.reachable (by decide : ex2Tree.Adj .K .M))
    · exact hAK.trans (Adj.reachable (by decide : ex2Tree.Adj .K .N))
    · exact (hAK.trans (Adj.reachable (by decide : ex2Tree.Adj .K .N))).trans
        (Adj.reachable (by decide : ex2Tree.Adj .N .P))
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
  decide

end Ex2Tree

/-! ### 2. Induced-Subgraph Contraction and Sector-Splitting Helpers -/

section InduceHelpers

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

/-- Pointwise vertex weight update at `v`. -/
@[expose] def ex2UpdVert [DecidableEq V] {k : ℕ} (f : V → Fin (k + 1) → R) (v : V)
    (w_new : Fin (k + 1) → R) : V → Fin (k + 1) → R :=
  fun x ↦ if x = v then w_new else f x

/-- Graph isomorphism between `T.induce Finset.univ` and `T`. -/
@[expose] def ex2UnivIso [Fintype V] (T : SimpleGraph V) :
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

/-- A vertex of degree `1` in `T.induce S` is a leaf of `T.induce S`. -/
lemma ex2_induce_isLeaf {S : Finset V} [Fintype S]
    [DecidableRel (T.induce (S : Set V)).Adj] {u : V} (hu : u ∈ S)
    (hdeg : (T.induce (S : Set V)).degree ⟨u, hu⟩ = 1) :
    (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩ :=
  isLeaf_iff_degree_eq_one.mpr hdeg

/-- `T.induce Finset.univ` is a tree when `T` is a tree. -/
lemma ex2_isTree_induce_univ [Fintype V] (hT : T.IsTree) :
    (T.induce ((Finset.univ : Finset V) : Set V)).IsTree :=
  (ex2UnivIso T).isTree_iff.mpr hT

/-- Erasing a leaf `u` from `T.induce S` yields a tree `T.induce (S.erase u)`. -/
lemma ex2_isTree_induce_erase [DecidableEq V] {S : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u : V} (hu : u ∈ S)
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩) :
    (T.induce ((S.erase u : Finset V) : Set V)).IsTree :=
  (eraseIso (T := T) hu).isTree_iff.mpr (isTree_induce_compl_singleton hS hleaf)

/-- Erasing a leaf `u` from `T.induce S` yields a tree on `S' = S.erase u`. -/
lemma ex2_isTree_erase_eq [DecidableEq V] {S S' : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u : V} (hu : u ∈ S)
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩) (hS' : S' = S.erase u) :
    (T.induce (S' : Set V)).IsTree :=
  hS' ▸ ex2_isTree_induce_erase hS hu hleaf

private lemma bcContractOdd_eraseIso_eq [DecidableEq V] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    (fun x : ((S.erase u : Finset V) : Set V) ↦
      bcContractOdd (fun y : (S : Set V) ↦ fo y.1) (fun y : (S : Set V) ↦ fe y.1)
        (fun e : Sym2 (S : Set V) ↦ g (e.map Subtype.val))
        ⟨u, hu⟩ ⟨v, hv⟩ (eraseIso (T := T) hu x)) =
      fun x ↦ ex2UpdVert fo v (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) x.1 := by
  ext x j
  by_cases hxv : x.1 = v
  · have hvu : (⟨v, hv⟩ : (S : Set V)) ≠ ⟨u, hu⟩ :=
      fun h ↦ Finset.ne_of_mem_erase x.2 (hxv.trans (congrArg Subtype.val h))
    have hsub : eraseIso (T := T) hu x = ⟨⟨v, hv⟩, hvu⟩ := Subtype.ext (Subtype.ext hxv)
    simp only [ex2UpdVert, hxv, ↓reduceIte]
    rw [hsub, bcContractOdd_self _ _ _ hvu]
    rfl
  · have hsub : ((eraseIso (T := T) hu x).1 : (S : Set V)) ≠ ⟨v, hv⟩ :=
      fun h ↦ hxv (congrArg Subtype.val h)
    simp only [ex2UpdVert, hxv, ↓reduceIte]
    rw [bcContractOdd_ne _ _ _ _ hsub]
    rfl

private lemma bcContractEven_eraseIso_eq [DecidableEq V] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    (fun x : ((S.erase u : Finset V) : Set V) ↦
      bcContractEven (fun y : (S : Set V) ↦ fo y.1) (fun y : (S : Set V) ↦ fe y.1)
        (fun e : Sym2 (S : Set V) ↦ g (e.map Subtype.val))
        ⟨u, hu⟩ ⟨v, hv⟩ (eraseIso (T := T) hu x)) =
      fun x ↦ ex2UpdVert fe v (contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1)) x.1 := by
  ext x j
  by_cases hxv : x.1 = v
  · have hvu : (⟨v, hv⟩ : (S : Set V)) ≠ ⟨u, hu⟩ :=
      fun h ↦ Finset.ne_of_mem_erase x.2 (hxv.trans (congrArg Subtype.val h))
    have hsub : eraseIso (T := T) hu x = ⟨⟨v, hv⟩, hvu⟩ := Subtype.ext (Subtype.ext hxv)
    simp only [ex2UpdVert, hxv, ↓reduceIte]
    rw [hsub, bcContractEven_self _ _ _ hvu]
    rfl
  · have hsub : ((eraseIso (T := T) hu x).1 : (S : Set V)) ≠ ⟨v, hv⟩ :=
      fun h ↦ hxv (congrArg Subtype.val h)
    simp only [ex2UpdVert, hxv, ↓reduceIte]
    rw [bcContractEven_ne _ _ _ _ hsub]
    rfl

omit [CommSemiring R] in
private lemma edgeWeight_eraseIso_eq [DecidableEq V] {S : Finset V} {u : V} (hu : u ∈ S)
    (g : Sym2 V → R) :
    (fun e : Sym2 ((S.erase u : Finset V) : Set V) ↦
      g (((e.map (eraseIso (T := T) hu)).map Subtype.val).map Subtype.val)) =
      fun e ↦ g (e.map Subtype.val) := by
  ext e
  induction e using Sym2.ind with | _ a b => rfl

/-- Single leaf-contraction step for `oddRootGenFun` on an induced subtree `T.induce S`. -/
lemma ex2_induce_oddRootGenFun_step [DecidableEq V] {S S' : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u v v_i : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS' : S' = S.erase u) (hvi0 : v_i ∈ S) (hvi : v_i ∈ S')
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩)
    (hadj : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) :
    oddRootGenFun (T.induce (S : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi0⟩ j =
      oddRootGenFun (T.induce (S' : Set V)) k
        (fun x ↦ ex2UpdVert fo v (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) x.1)
        (fun x ↦ ex2UpdVert fe v (contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1)) x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  subst hS'
  let _ : DecidableEq S := Subtype.instDecidableEq
  have hne : v_i ≠ u := Finset.ne_of_mem_erase hvi
  have hne_s : (⟨v_i, hvi0⟩ : S) ≠ ⟨u, hu⟩ := Subtype.ext_iff.not.mpr hne
  have h1 := oddRootGenFun_leaf_contraction hS hleaf hadj hne_s k (fun x : S ↦ fo x.1)
    (fun x : S ↦ fe x.1) (fun e : Sym2 S ↦ g (e.map Subtype.val)) j
  have h2 := oddRootGenFun_congr_iso (eraseIso (T := T) hu) k
    (bcContractOdd (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1)
      (fun e : Sym2 S ↦ g (e.map Subtype.val)) ⟨u, hu⟩ ⟨v, hv⟩)
    (bcContractEven (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1)
      (fun e : Sym2 S ↦ g (e.map Subtype.val)) ⟨u, hu⟩ ⟨v, hv⟩)
    (fun e ↦ g ((e.map Subtype.val).map Subtype.val)) ⟨v_i, hvi⟩ j
  refine h1.trans (h2.symm.trans ?_)
  congr 1
  · exact bcContractOdd_eraseIso_eq hu hv k fo fe g
  · exact bcContractEven_eraseIso_eq hu hv k fo fe g
  · exact edgeWeight_eraseIso_eq hu g

/-- Single leaf-contraction step for `evenRootGenFun` on an induced subtree `T.induce S`. -/
lemma ex2_induce_evenRootGenFun_step [DecidableEq V] {S S' : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u v v_i : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS' : S' = S.erase u) (hvi0 : v_i ∈ S) (hvi : v_i ∈ S')
    (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩)
    (hadj : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (j : Fin (k + 1)) :
    evenRootGenFun (T.induce (S : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi0⟩ j =
      evenRootGenFun (T.induce (S' : Set V)) k
        (fun x ↦ ex2UpdVert fo v (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) x.1)
        (fun x ↦ ex2UpdVert fe v (contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1)) x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ j := by
  subst hS'
  let _ : DecidableEq S := Subtype.instDecidableEq
  have hne : v_i ≠ u := Finset.ne_of_mem_erase hvi
  have hne_s : (⟨v_i, hvi0⟩ : S) ≠ ⟨u, hu⟩ := Subtype.ext_iff.not.mpr hne
  have h1 := evenRootGenFun_leaf_contraction hS hleaf hadj hne_s k (fun x : S ↦ fo x.1)
    (fun x : S ↦ fe x.1) (fun e : Sym2 S ↦ g (e.map Subtype.val)) j
  have h2 := evenRootGenFun_congr_iso (eraseIso (T := T) hu) k
    (bcContractOdd (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1)
      (fun e : Sym2 S ↦ g (e.map Subtype.val)) ⟨u, hu⟩ ⟨v, hv⟩)
    (bcContractEven (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1)
      (fun e : Sym2 S ↦ g (e.map Subtype.val)) ⟨u, hu⟩ ⟨v, hv⟩)
    (fun e ↦ g ((e.map Subtype.val).map Subtype.val)) ⟨v_i, hvi⟩ j
  refine h1.trans (h2.symm.trans ?_)
  congr 1
  · exact bcContractOdd_eraseIso_eq hu hv k fo fe g
  · exact bcContractEven_eraseIso_eq hu hv k fo fe g
  · exact edgeWeight_eraseIso_eq hu g

/-- Single leaf-contraction step for `bcGenFunTwoVerts` on an induced subtree `T.induce S`. -/
lemma ex2_induce_bcGenFunTwoVerts_step [DecidableEq V] {S S' : Finset V}
    (hS : (T.induce (S : Set V)).IsTree) {u v v_i v_j : V} (hu : u ∈ S) (hv : v ∈ S)
    (hS' : S' = S.erase u) (hvi0 : v_i ∈ S) (hvj0 : v_j ∈ S) (hvi : v_i ∈ S') (hvj : v_j ∈ S')
    (hvij : v_i ≠ v_j) (hleaf : (T.induce (S : Set V)).IsLeaf ⟨u, hu⟩)
    (hadj : (T.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFunTwoVerts (T.induce (S : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi0⟩ ⟨v_j, hvj0⟩ =
      bcGenFunTwoVerts (T.induce (S' : Set V)) k
        (fun x ↦ ex2UpdVert fo v (contractStep (fo v) (g s(u, v) * sumLe (fe u) 1)) x.1)
        (fun x ↦ ex2UpdVert fe v (contractStep (fe v) (g s(u, v) * sumPosLe (fo u) 1)) x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩ := by
  subst hS'
  let _ : DecidableEq S := Subtype.instDecidableEq
  have hne_i : (⟨v_i, hvi0⟩ : S) ≠ ⟨u, hu⟩ :=
    Subtype.ext_iff.not.mpr (Finset.ne_of_mem_erase hvi)
  have hne_j : (⟨v_j, hvj0⟩ : S) ≠ ⟨u, hu⟩ :=
    Subtype.ext_iff.not.mpr (Finset.ne_of_mem_erase hvj)
  have hne_ij : (⟨v_i, hvi0⟩ : S) ≠ ⟨v_j, hvj0⟩ :=
    fun h ↦ hvij (congrArg Subtype.val h)
  have h1 := bcGenFunTwoVerts_leaf_contraction hS hleaf hadj hne_i hne_j hne_ij k
    (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1) (fun e : Sym2 S ↦ g (e.map Subtype.val))
  have h2 := bcGenFunTwoVerts_congr_iso (ex2_isTree_induce_erase hS hu hleaf)
    (eraseIso (T := T) hu) k
    (bcContractOdd (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1)
      (fun e : Sym2 S ↦ g (e.map Subtype.val)) ⟨u, hu⟩ ⟨v, hv⟩)
    (bcContractEven (fun x : S ↦ fo x.1) (fun x : S ↦ fe x.1)
      (fun e : Sym2 S ↦ g (e.map Subtype.val)) ⟨u, hu⟩ ⟨v, hv⟩)
    (fun e ↦ g ((e.map Subtype.val).map Subtype.val)) ⟨v_i, hvi⟩ ⟨v_j, hvj⟩
  refine h1.trans (h2.symm.trans ?_)
  congr 1
  · exact bcContractOdd_eraseIso_eq hu hv k fo fe g
  · exact bcContractEven_eraseIso_eq hu hv k fo fe g
  · exact edgeWeight_eraseIso_eq hu g

private lemma walk_mem_of_cut {V : Type*} {T : SimpleGraph V} {u v : V} (S : Set V)
    (hcut : ∀ x ∈ S, ∀ y ∉ S, T.Adj x y → x = v ∧ y = u) :
    ∀ {a b : V} (q : T.Walk a b), a ∉ S → b ∈ S → v ∈ q.support := by
  intro a b q
  induction q with
  | nil => intro ha hb; exact absurd hb ha
  | @cons a c b hac q ih =>
    intro ha hb
    by_cases hc : c ∈ S
    · obtain ⟨rfl, _⟩ := hcut c hc a ha hac.symm
      exact List.mem_cons.mpr (Or.inr q.start_mem_support)
    · exact List.mem_cons.mpr (Or.inr (ih hc hb))

private lemma sector_eq_of_cut {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (S : Set V) (hv : v ∈ S) (hu : u ∉ S)
    (hcut : ∀ x ∈ S, ∀ y ∉ S, T.Adj x y → x = v ∧ y = u) :
    hT.sector u v = S := by
  have hcut' : ∀ x ∈ Sᶜ, ∀ y ∉ Sᶜ, T.Adj x y → x = u ∧ y = v := by
    intro x hx y hy hxy
    have hyS : y ∈ S := not_not.mp hy
    obtain ⟨hyv, hxu⟩ := hcut y hyS x hx hxy.symm
    exact ⟨hxu, hyv⟩
  ext w
  constructor
  · intro hw
    by_contra hwS
    have hu_sup : u ∈ (hT.uniquePath v w).support :=
      walk_mem_of_cut Sᶜ hcut' (hT.uniquePath v w) (not_not.mpr hv) hwS
    have hw_vu : w ∈ hT.sector v u :=
      hT.mem_sector_iff.mpr ((hT.isAncestor_def v u w).mpr hu_sup)
    exact Set.disjoint_left.mp (disjoint_sector_sector hT huv) hw_vu hw
  · intro hwS
    have hv_sup : v ∈ (hT.uniquePath u w).support :=
      walk_mem_of_cut S hcut (hT.uniquePath u w) hu hwS
    exact hT.mem_sector_iff.mpr ((hT.isAncestor_def u v w).mpr hv_sup)

private def induceSectorIso {S0 S1 : Finset V} (hsub : S1 ⊆ S0)
    (hT0 : (T.induce (S0 : Set V)).IsTree) {u v : V} (hu0 : u ∈ S0) (hv0 : v ∈ S0)
    (huv : T.Adj u v) (hv1 : v ∈ S1) (hu1 : u ∉ S1)
    (hcut : ∀ x ∈ S0, x ∈ S1 → ∀ y ∈ S0, y ∉ S1 → T.Adj x y → x = v ∧ y = u) :
    (T.induce (S0 : Set V)).induce (hT0.sector ⟨u, hu0⟩ ⟨v, hv0⟩) ≃g
      T.induce (S1 : Set V) :=
  have huv' : (T.induce (S0 : Set V)).Adj ⟨u, hu0⟩ ⟨v, hv0⟩ := huv
  have hsec : hT0.sector ⟨u, hu0⟩ ⟨v, hv0⟩ = {x : S0 | x.1 ∈ S1} :=
    sector_eq_of_cut hT0 huv' {x : S0 | x.1 ∈ S1} hv1 hu1 fun x hx y hy hxy ↦
      let ⟨h1, h2⟩ := hcut x.1 x.2 hx y.1 y.2 hy hxy
      ⟨Subtype.ext h1, Subtype.ext h2⟩
  { toFun := fun x ↦ ⟨x.1.1, (Set.ext_iff.mp hsec x.1).mp x.2⟩
    invFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, (Set.ext_iff.mp hsec ⟨x.1, hsub x.2⟩).mpr x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

/-- An induced subgraph on a cut-verified sector `S1 ⊆ S0` is a tree. -/
lemma ex2_isTree_induce_sector_finset {S0 S1 : Finset V} (hsub : S1 ⊆ S0)
    (hT0 : (T.induce (S0 : Set V)).IsTree) {u v : V} (hu0 : u ∈ S0) (hv0 : v ∈ S0)
    (huv : T.Adj u v) (hv1 : v ∈ S1) (hu1 : u ∉ S1)
    (hcut : ∀ x ∈ S0, x ∈ S1 → ∀ y ∈ S0, y ∉ S1 → T.Adj x y → x = v ∧ y = u) :
    (T.induce (S1 : Set V)).IsTree := by
  classical
  exact (induceSectorIso hsub hT0 hu0 hv0 huv hv1 hu1 hcut).isTree_iff.mp
    (isTree_induce_sector hT0 ⟨v, hv0⟩ ⟨u, hu0⟩)

/-- Edge-splitting of `bcGenFun` on `T.induce S0` across `(u, v)` into complementary finsets
`S1` and `S2`. -/
lemma ex2_induce_bcGenFun_split [DecidableEq V] {S0 S1 S2 : Finset V}
    (hT0 : (T.induce (S0 : Set V)).IsTree) {u v : V}
    (hu1 : u ∈ S1) (hv2 : v ∈ S2) (hdisj : Disjoint S1 S2) (hunion : S1 ∪ S2 = S0)
    (huv : T.Adj u v) (hcut : ∀ x ∈ S1, ∀ y ∈ S2, T.Adj x y → x = u ∧ y = v)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFun (T.induce (S0 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) =
      bcGenFun (T.induce (S1 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) +
      bcGenFun (T.induce (S2 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (S2 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨v, hv2⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (S1 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨u, hu1⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (S2 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨v, hv2⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (S1 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨u, hu1⟩ i else 0)) * g s(u, v) := by
  have hsub1 : S1 ⊆ S0 := hunion ▸ Finset.subset_union_left
  have hsub2 : S2 ⊆ S0 := hunion ▸ Finset.subset_union_right
  have hu0 : u ∈ S0 := hsub1 hu1
  have hv0 : v ∈ S0 := hsub2 hv2
  have hu2 : u ∉ S2 := Finset.disjoint_left.mp hdisj hu1
  have hv1 : v ∉ S1 := Finset.disjoint_right.mp hdisj hv2
  have hcut1 : ∀ x ∈ S0, x ∈ S1 → ∀ y ∈ S0, y ∉ S1 → T.Adj x y → x = u ∧ y = v := by
    intro x _ hx1 y hy0 hy1 hxy
    have hy2 : y ∈ S2 := by
      rw [← hunion, Finset.mem_union] at hy0
      exact hy0.resolve_left hy1
    exact hcut x hx1 y hy2 hxy
  have hcut2 : ∀ x ∈ S0, x ∈ S2 → ∀ y ∈ S0, y ∉ S2 → T.Adj x y → x = v ∧ y = u := by
    intro x _ hx2 y hy0 hy2 hxy
    have hy1 : y ∈ S1 := by
      rw [← hunion, Finset.mem_union] at hy0
      exact hy0.resolve_right hy2
    obtain ⟨hyu, hxv⟩ := hcut y hy1 x hx2 hxy.symm
    exact ⟨hxv, hyu⟩
  let e1 := induceSectorIso hsub1 hT0 hv0 hu0 huv.symm hu1 hv1 hcut1
  let e2 := induceSectorIso hsub2 hT0 hu0 hv0 huv hv2 hu2 hcut2
  have hsplit := bcGenFun_edge_split hT0 (u := ⟨u, hu0⟩) (v := ⟨v, hv0⟩) huv k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
  rw [hsplit]
  have he1_g : (fun ed : Sym2 (hT0.sector ⟨v, hv0⟩ ⟨u, hu0⟩) ↦
        g ((ed.map e1).map Subtype.val)) =
      fun ed ↦ g ((ed.map Subtype.val).map Subtype.val) := by
    ext ed; induction ed using Sym2.ind with | _ a b => rfl
  have he2_g : (fun ed : Sym2 (hT0.sector ⟨u, hu0⟩ ⟨v, hv0⟩) ↦
        g ((ed.map e2).map Subtype.val)) =
      fun ed ↦ g ((ed.map Subtype.val).map Subtype.val) := by
    ext ed; induction ed using Sym2.ind with | _ a b => rfl
  have he1_f : ∀ (f : V → Fin (k + 1) → R), (fun x ↦ f (e1 x).1) = fun x ↦ f x.1.1 :=
    fun _ ↦ rfl
  have he2_f : ∀ (f : V → Fin (k + 1) → R), (fun x ↦ f (e2 x).1) = fun x ↦ f x.1.1 :=
    fun _ ↦ rfl
  have he1_u : e1 ⟨⟨u, hu0⟩, hT0.self_mem_sector ⟨v, hv0⟩ ⟨u, hu0⟩⟩ = ⟨u, hu1⟩ := rfl
  have he2_v : e2 ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩ = ⟨v, hv2⟩ := rfl
  have hbc1 := bcGenFun_congr_iso (isTree_induce_sector hT0 ⟨u, hu0⟩ ⟨v, hv0⟩) e1 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
  have hbc2 := bcGenFun_congr_iso (isTree_induce_sector hT0 ⟨v, hv0⟩ ⟨u, hu0⟩) e2 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
  have hodd1 := fun i ↦ oddRootGenFun_congr_iso e1 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨u, hu0⟩, hT0.self_mem_sector ⟨v, hv0⟩ ⟨u, hu0⟩⟩ i
  have heven1 := fun i ↦ evenRootGenFun_congr_iso e1 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨u, hu0⟩, hT0.self_mem_sector ⟨v, hv0⟩ ⟨u, hu0⟩⟩ i
  have hodd2 := fun i ↦ oddRootGenFun_congr_iso e2 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩ i
  have heven2 := fun i ↦ evenRootGenFun_congr_iso e2 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩ i
  simp only [he1_f, he1_g, he1_u] at hbc1 hodd1 heven1
  simp only [he2_f, he2_g, he2_v] at hbc2 hodd2 heven2
  rw [hbc1, hbc2]
  simp_rw [hodd1, heven1, hodd2, heven2]
  rfl

/-- Edge-splitting of `bcGenFunVert` on `T.induce S0` across `(u, v)` with root `v ∈ S2`. -/
lemma ex2_induce_bcGenFunVert_split [DecidableEq V] {S0 S1 S2 : Finset V}
    (hT0 : (T.induce (S0 : Set V)).IsTree) {u v : V}
    (hu1 : u ∈ S1) (hv2 : v ∈ S2) (hdisj : Disjoint S1 S2) (hunion : S1 ∪ S2 = S0)
    (huv : T.Adj u v) (hcut : ∀ x ∈ S1, ∀ y ∈ S2, T.Adj x y → x = u ∧ y = v)
    (k : ℕ) (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    let hv0 : v ∈ S0 := hunion ▸ Finset.mem_union_right S1 hv2
    bcGenFunVert (T.induce (S0 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v, hv0⟩ =
      bcGenFunVert (T.induce (S2 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
        (fun e ↦ g (e.map Subtype.val)) ⟨v, hv2⟩ +
      ((∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (S2 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨v, hv2⟩ i else 0) *
        (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (S1 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨u, hu1⟩ i else 0) +
       (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then
          evenRootGenFun (T.induce (S2 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨v, hv2⟩ i else 0) *
        (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then
          oddRootGenFun (T.induce (S1 : Set V)) k (fun x ↦ fo x.1) (fun x ↦ fe x.1)
            (fun e ↦ g (e.map Subtype.val)) ⟨u, hu1⟩ i else 0)) * g s(u, v) := by
  dsimp only
  have hsub1 : S1 ⊆ S0 := hunion ▸ Finset.subset_union_left
  have hsub2 : S2 ⊆ S0 := hunion ▸ Finset.subset_union_right
  have hu0 : u ∈ S0 := hsub1 hu1
  have hv0 : v ∈ S0 := hsub2 hv2
  have hu2 : u ∉ S2 := Finset.disjoint_left.mp hdisj hu1
  have hv1 : v ∉ S1 := Finset.disjoint_right.mp hdisj hv2
  have hcut1 : ∀ x ∈ S0, x ∈ S1 → ∀ y ∈ S0, y ∉ S1 → T.Adj x y → x = u ∧ y = v := by
    intro x _ hx1 y hy0 hy1 hxy
    have hy2 : y ∈ S2 := by
      rw [← hunion, Finset.mem_union] at hy0
      exact hy0.resolve_left hy1
    exact hcut x hx1 y hy2 hxy
  have hcut2 : ∀ x ∈ S0, x ∈ S2 → ∀ y ∈ S0, y ∉ S2 → T.Adj x y → x = v ∧ y = u := by
    intro x _ hx2 y hy0 hy2 hxy
    have hy1 : y ∈ S1 := by
      rw [← hunion, Finset.mem_union] at hy0
      exact hy0.resolve_right hy2
    obtain ⟨hyu, hxv⟩ := hcut y hy1 x hx2 hxy.symm
    exact ⟨hxv, hyu⟩
  let e1 := induceSectorIso hsub1 hT0 hv0 hu0 huv.symm hu1 hv1 hcut1
  let e2 := induceSectorIso hsub2 hT0 hu0 hv0 huv hv2 hu2 hcut2
  have hsplit := bcGenFunVert_edge_split hT0 (u := ⟨u, hu0⟩) (v := ⟨v, hv0⟩) huv k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
  rw [hsplit]
  have he1_g : (fun ed : Sym2 (hT0.sector ⟨v, hv0⟩ ⟨u, hu0⟩) ↦
        g ((ed.map e1).map Subtype.val)) =
      fun ed ↦ g ((ed.map Subtype.val).map Subtype.val) := by
    ext ed; induction ed using Sym2.ind with | _ a b => rfl
  have he2_g : (fun ed : Sym2 (hT0.sector ⟨u, hu0⟩ ⟨v, hv0⟩) ↦
        g ((ed.map e2).map Subtype.val)) =
      fun ed ↦ g ((ed.map Subtype.val).map Subtype.val) := by
    ext ed; induction ed using Sym2.ind with | _ a b => rfl
  have he1_f : ∀ (f : V → Fin (k + 1) → R), (fun x ↦ f (e1 x).1) = fun x ↦ f x.1.1 :=
    fun _ ↦ rfl
  have he2_f : ∀ (f : V → Fin (k + 1) → R), (fun x ↦ f (e2 x).1) = fun x ↦ f x.1.1 :=
    fun _ ↦ rfl
  have he1_u : e1 ⟨⟨u, hu0⟩, hT0.self_mem_sector ⟨v, hv0⟩ ⟨u, hu0⟩⟩ = ⟨u, hu1⟩ := rfl
  have he2_v : e2 ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩ = ⟨v, hv2⟩ := rfl
  have hbv2 := bcGenFunVert_congr_iso (isTree_induce_sector hT0 ⟨v, hv0⟩ ⟨u, hu0⟩) e2 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩
  have hodd1 := fun i ↦ oddRootGenFun_congr_iso e1 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨u, hu0⟩, hT0.self_mem_sector ⟨v, hv0⟩ ⟨u, hu0⟩⟩ i
  have heven1 := fun i ↦ evenRootGenFun_congr_iso e1 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨u, hu0⟩, hT0.self_mem_sector ⟨v, hv0⟩ ⟨u, hu0⟩⟩ i
  have hodd2 := fun i ↦ oddRootGenFun_congr_iso e2 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩ i
  have heven2 := fun i ↦ evenRootGenFun_congr_iso e2 k
    (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
    ⟨⟨v, hv0⟩, hT0.self_mem_sector ⟨u, hu0⟩ ⟨v, hv0⟩⟩ i
  simp only [he1_f, he1_g, he1_u] at hodd1 heven1
  simp only [he2_f, he2_g, he2_v] at hbv2 hodd2 heven2
  rw [hbv2]
  simp_rw [hodd1, heven1, hodd2, heven2]
  rfl

end InduceHelpers

/-! ### 3. Compact `Fin 4` Vector Helpers -/

section Ex2VecHelpers

/-- Compact 4-tuple representation of `Fin 4 → R` for `k = 3`. -/
@[expose] def ex2Vec {R : Type*} (a0 a1 a2 a3 : R) : Fin 4 → R
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3

@[simp] lemma ex2Vec_0 {R : Type*} (a0 a1 a2 a3 : R) : ex2Vec a0 a1 a2 a3 0 = a0 := rfl
@[simp] lemma ex2Vec_1 {R : Type*} (a0 a1 a2 a3 : R) : ex2Vec a0 a1 a2 a3 1 = a1 := rfl
@[simp] lemma ex2Vec_2 {R : Type*} (a0 a1 a2 a3 : R) : ex2Vec a0 a1 a2 a3 2 = a2 := rfl
@[simp] lemma ex2Vec_3 {R : Type*} (a0 a1 a2 a3 : R) : ex2Vec a0 a1 a2 a3 3 = a3 := rfl

/-- Parameterized weight assignment on `Ex2Vert` tracking the 6 internal vertices `A, E, G, I, K,
N` and common leaf weight `d`. -/
@[expose] def ex2Assign {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) : Ex2Vert → Fin 4 → R
  | .A => vA
  | .E => vE
  | .G => vG
  | .I => vI
  | .K => vK
  | .N => vN
  | _ => d

@[simp] lemma ex2UpdVert_self {V R : Type*} [DecidableEq V] {k : ℕ}
    (f : V → Fin (k + 1) → R) (v : V) (w : Fin (k + 1) → R) :
    ex2UpdVert f v w v = w := by
  simp [ex2UpdVert]

lemma ex2Vec_ext {R : Type*} {a0 a1 a2 a3 b0 b1 b2 b3 : R}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    ex2Vec a0 a1 a2 a3 = ex2Vec b0 b1 b2 b3 := by
  subst h0 h1 h2 h3; rfl

@[simp] lemma ex2Assign_A {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .A = vA := rfl
@[simp] lemma ex2Assign_E {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .E = vE := rfl
@[simp] lemma ex2Assign_G {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .G = vG := rfl
@[simp] lemma ex2Assign_I {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .I = vI := rfl
@[simp] lemma ex2Assign_K {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .K = vK := rfl
@[simp] lemma ex2Assign_N {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .N = vN := rfl
@[simp] lemma ex2Assign_B {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .B = d := rfl
@[simp] lemma ex2Assign_C {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .C = d := rfl
@[simp] lemma ex2Assign_D {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .D = d := rfl
@[simp] lemma ex2Assign_F {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .F = d := rfl
@[simp] lemma ex2Assign_H {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .H = d := rfl
@[simp] lemma ex2Assign_J {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .J = d := rfl
@[simp] lemma ex2Assign_L {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .L = d := rfl
@[simp] lemma ex2Assign_M {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .M = d := rfl
@[simp] lemma ex2Assign_P {R : Type*} (vA vE vG vI vK vN d : Fin 4 → R) :
    ex2Assign vA vE vG vI vK vN d .P = d := rfl

@[simp] lemma ex2UpdVert_A {R : Type*} (vA vE vG vI vK vN d w : Fin 4 → R) :
    ex2UpdVert (ex2Assign vA vE vG vI vK vN d) .A w = ex2Assign w vE vG vI vK vN d := by
  ext x; cases x <;> rfl

@[simp] lemma ex2UpdVert_E {R : Type*} (vA vE vG vI vK vN d w : Fin 4 → R) :
    ex2UpdVert (ex2Assign vA vE vG vI vK vN d) .E w = ex2Assign vA w vG vI vK vN d := by
  ext x; cases x <;> rfl

@[simp] lemma ex2UpdVert_G {R : Type*} (vA vE vG vI vK vN d w : Fin 4 → R) :
    ex2UpdVert (ex2Assign vA vE vG vI vK vN d) .G w = ex2Assign vA vE w vI vK vN d := by
  ext x; cases x <;> rfl

@[simp] lemma ex2UpdVert_I {R : Type*} (vA vE vG vI vK vN d w : Fin 4 → R) :
    ex2UpdVert (ex2Assign vA vE vG vI vK vN d) .I w = ex2Assign vA vE vG w vK vN d := by
  ext x; cases x <;> rfl

@[simp] lemma ex2UpdVert_K {R : Type*} (vA vE vG vI vK vN d w : Fin 4 → R) :
    ex2UpdVert (ex2Assign vA vE vG vI vK vN d) .K w = ex2Assign vA vE vG vI w vN d := by
  ext x; cases x <;> rfl

@[simp] lemma ex2UpdVert_N {R : Type*} (vA vE vG vI vK vN d w : Fin 4 → R) :
    ex2UpdVert (ex2Assign vA vE vG vI vK vN d) .N w = ex2Assign vA vE vG vI vK w d := by
  ext x; cases x <;> rfl

variable {R : Type*} [CommSemiring R]

/-- `initVec 3 a` equals `ex2Vec a 0 0 0`. -/
lemma initVec_3_eq_ex2Vec (a : R) : initVec 3 a = ex2Vec a 0 0 0 := by
  rw [initVec_def]
  ext i
  fin_cases i <;> rfl

/-- `sumLe (ex2Vec a0 a1 a2 a3) 1 = a0 + a1 + a2`. -/
@[simp] lemma sumLe_ex2Vec_1 (a0 a1 a2 a3 : R) :
    sumLe (ex2Vec a0 a1 a2 a3) 1 = a0 + a1 + a2 := by
  rw [sumLe_def, Fin.sum_univ_four]
  simp [add_assoc]

/-- `sumLe (ex2Vec a0 a1 a2 a3) 2 = a0 + a1`. -/
@[simp] lemma sumLe_ex2Vec_2 (a0 a1 a2 a3 : R) :
    sumLe (ex2Vec a0 a1 a2 a3) 2 = a0 + a1 := by
  rw [sumLe_def, Fin.sum_univ_four]
  simp

/-- `sumPosLe (ex2Vec a0 a1 a2 a3) 1 = a1 + a2`. -/
@[simp] lemma sumPosLe_ex2Vec_1 (a0 a1 a2 a3 : R) :
    sumPosLe (ex2Vec a0 a1 a2 a3) 1 = a1 + a2 := by
  rw [sumPosLe_def, Fin.sum_univ_four]
  simp

/-- `contractStep` on `ex2Vec`. -/
lemma contractStep_ex2Vec (a0 a1 a2 a3 c : R) :
    contractStep (ex2Vec a0 a1 a2 a3) c =
      ex2Vec a0 (a1 + a0 * c) (a2 + a1 * c) (a3 + a2 * c) := by
  rw [contractStep_def]
  ext i
  fin_cases i <;> rfl

/-- Sum of degree-`1` and degree-`2` odd coefficients in the edge-splitting crossing term. -/
lemma sum_oddCross_k3 (v : Fin 4 → R) :
    (∑ i : Fin 4, if 1 ≤ i.1 ∧ i.1 + 1 ≤ 3 then v i else 0) = v 1 + v 2 := by
  rw [Fin.sum_univ_four]
  simp

/-- Sum of degree-`0, 1, 2` even coefficients in the edge-splitting crossing term. -/
lemma sum_evenCross_k3 (v : Fin 4 → R) :
    (∑ i : Fin 4, if i.1 + 1 ≤ 3 then v i else 0) = v 0 + v 1 + v 2 := by
  rw [Fin.sum_univ_four]
  simp [add_assoc]

omit [CommSemiring R] in
private lemma ex2UnivIso_edgeWeight (g : Sym2 Ex2Vert → R) :
    (fun e : Sym2 ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert) ↦
      g (e.map (ex2UnivIso ex2Tree))) = fun e ↦ g (e.map Subtype.val) := by
  ext e; induction e using Sym2.ind with | _ a b => rfl

/-- Transfers `oddRootGenFun ex2Tree` to `ex2Tree.induce Finset.univ`. -/
lemma ex2_univ_odd (fo fe : Ex2Vert → Fin 4 → R) (g : Sym2 Ex2Vert → R) (v : Ex2Vert)
    (j : Fin 4) :
    oddRootGenFun ex2Tree 3 fo fe g v j =
      oddRootGenFun (ex2Tree.induce ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) 3
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨v, Finset.mem_univ v⟩ j := by
  have h := oddRootGenFun_congr_iso (ex2UnivIso ex2Tree) 3 fo fe g ⟨v, Finset.mem_univ v⟩ j
  rw [ex2UnivIso_edgeWeight] at h
  exact h.symm

/-- Transfers `evenRootGenFun ex2Tree` to `ex2Tree.induce Finset.univ`. -/
lemma ex2_univ_even (fo fe : Ex2Vert → Fin 4 → R) (g : Sym2 Ex2Vert → R) (v : Ex2Vert)
    (j : Fin 4) :
    evenRootGenFun ex2Tree 3 fo fe g v j =
      evenRootGenFun (ex2Tree.induce ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) 3
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨v, Finset.mem_univ v⟩ j := by
  have h := evenRootGenFun_congr_iso (ex2UnivIso ex2Tree) 3 fo fe g ⟨v, Finset.mem_univ v⟩ j
  rw [ex2UnivIso_edgeWeight] at h
  exact h.symm

/-- Transfers `bcGenFun ex2Tree` to `ex2Tree.induce Finset.univ`. -/
lemma ex2_univ_bc (fo fe : Ex2Vert → Fin 4 → R) (g : Sym2 Ex2Vert → R) :
    bcGenFun ex2Tree 3 fo fe g =
      bcGenFun (ex2Tree.induce ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) 3
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val)) := by
  have h := bcGenFun_congr_iso (ex2_isTree_induce_univ ex2Tree_isTree) (ex2UnivIso ex2Tree) 3
    fo fe g
  rw [ex2UnivIso_edgeWeight] at h
  exact h.symm

/-- Transfers `bcGenFunVert ex2Tree` to `ex2Tree.induce Finset.univ`. -/
lemma ex2_univ_bcVert (fo fe : Ex2Vert → Fin 4 → R) (g : Sym2 Ex2Vert → R) (v : Ex2Vert) :
    bcGenFunVert ex2Tree 3 fo fe g v =
      bcGenFunVert (ex2Tree.induce ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) 3
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨v, Finset.mem_univ v⟩ := by
  have h := bcGenFunVert_congr_iso (ex2_isTree_induce_univ ex2Tree_isTree) (ex2UnivIso ex2Tree)
    3 fo fe g ⟨v, Finset.mem_univ v⟩
  rw [ex2UnivIso_edgeWeight] at h
  exact h.symm

/-- Transfers `bcGenFunTwoVerts ex2Tree` to `ex2Tree.induce Finset.univ`. -/
lemma ex2_univ_bcTwoVerts (fo fe : Ex2Vert → Fin 4 → R) (g : Sym2 Ex2Vert → R)
    (v₁ v₂ : Ex2Vert) :
    bcGenFunTwoVerts ex2Tree 3 fo fe g v₁ v₂ =
      bcGenFunTwoVerts (ex2Tree.induce ((Finset.univ : Finset Ex2Vert) : Set Ex2Vert)) 3
        (fun x ↦ fo x.1) (fun x ↦ fe x.1) (fun e ↦ g (e.map Subtype.val))
        ⟨v₁, Finset.mem_univ v₁⟩ ⟨v₂, Finset.mem_univ v₂⟩ := by
  have h := bcGenFunTwoVerts_congr_iso (ex2_isTree_induce_univ ex2Tree_isTree)
    (ex2UnivIso ex2Tree) 3 fo fe g ⟨v₁, Finset.mem_univ v₁⟩ ⟨v₂, Finset.mem_univ v₂⟩
  rw [ex2UnivIso_edgeWeight] at h
  exact h.symm

end Ex2VecHelpers

end Papers.arxiv_2110_03307
