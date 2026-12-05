module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.PerfectCode
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2107_13615.Basic
public import Papers.arxiv_2107_13615.TernaryCompound

/-!
# The 2-Hive $[[\emptyset]] \subset \Gamma_2$ and Non-Isolated Perfect Dominating Sets

This module formalizes the $81$-vertex $2$-hive $[[\emptyset]] \subset \Gamma_2$, the gluing and
intersection structure of its $16$ component tersquares ($[\emptyset]$, $[^x_i]$, $[^y_j]$, and
$[^{xy}_{ij}]$), non-isolated perfect dominating sets, the contrast between $\Lambda_n$ and
$\Gamma_n$ regarding non-isolated PDSs, the nonexistence of isolated PDSs (perfect codes) in
$[[\emptyset]]$, the $18$-vertex non-isolated PDS (`1-PTMC[Q_1^2, Q_2^2, Q_1^3 \square Q_1^2;
4, 1, 1]`) of Theorem `6c`, and the Section 4 open problem on non-isolated PDSs in $\Gamma_n$
from Dejter, Fuentes, and Araujo / Martinez (`arXiv:2107.13615`, `dm051022.tex`, Remark `ter`
and Section 4).

## Main declarations

- **The $2$-hive $[[\emptyset]] \subset \Gamma_2$**: `hive1Verts`, `Hive1Vertex`, `hive1Graph`,
  `hive1Equiv`, `card_hive1Vertex`, `hive2Verts`, `Hive2Vertex`, `hive2Graph`,
  `hive2GraphIsoInduce`, `card_hive2Vertex`, `Hive1Tri`, `hive1TriVertex`, `tersquareVert`,
  `tersquareEmb`, `tersquareSet`, `iUnion_tersquareSet`,
  `tersquareSet_subcentral_x_inter_center`, `tersquareSet_subcentral_y_inter_center`,
  `tersquareSet_corner_inter_subcentral_x`, `tersquareSet_corner_inter_subcentral_y`,
  `tersquareSet_corner_inter_center`.
- **Non-isolated PDSs and Remark `ter`**: `IsNonIsolatedPDS`, `IsNonIsolatedPDS.isDominatingSet`,
  `isPerfectCode_imp_isNonIsolatedPDS`, `isNonIsolatedPDS_intLatticeGraph_iff_isPDS`,
  `not_exists_isPerfectCode_hive2`, `not_exists_isPerfectCode_hive2_finset`.
- **Theorem `6c` and Section 4 Problem**: `sixCCompA`–`sixCCompF`, `sixCPDS`, `sixCComp`,
  `isNonIsolatedPDS_sixCPDS`, `not_isPDS_sixCPDS`, `sixCPDSConnectedComponentEquiv`,
  `card_connectedComponent_sixCPDS`, `inducedCompVerts_sixCPDS_symm`, `sixC`,
  `NonIsolatedPDSGammaProblem`.

## Source correspondence

- `dm051022.tex`:
  - Remark `ter` (non-isolated PDSs vs PDSs): `IsNonIsolatedPDS`,
    `isNonIsolatedPDS_intLatticeGraph_iff_isPDS`, `not_isPDS_sixCPDS`.
  - Section 4 ($2$-hive $[[\emptyset]]$ and $16$ tersquares): `hive2Graph`,
    `hive2GraphIsoInduce`, `tersquareVert`, `tersquareEmb`, `tersquareSet`,
    `tersquareSet_subcentral_x_inter_center`, `tersquareSet_subcentral_y_inter_center`,
    `tersquareSet_corner_inter_subcentral_x`, `tersquareSet_corner_inter_subcentral_y`,
    `tersquareSet_corner_inter_center`.
  - Line 305 claim (no isolated PDS in $[[\emptyset]]$): `not_exists_isPerfectCode_hive2`.
  - Theorem `6c` (lines 308–329): `sixCPDS`, `isNonIsolatedPDS_sixCPDS`, `sixC`.
  - Section 4 Problem (lines 351–353): `NonIsolatedPDSGammaProblem`.

## Formalization Notes

None affecting the formalized statements; in the proof of Theorem `6c`, item `(f)` refers
parenthetically to `[^{xy}_{22}]` on edge `(02, 22)` of `[^x_1]` where `[^{xy}_{12}]` is the
adjacent corner tersquare, and Section 4 labels $[^y_2]$ once as $[^x_2]$ in prose.
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

open SimpleGraph

/-! ### 1. The $9$-Vertex $1$-Hive and $81$-Vertex $2$-Hive $[[\emptyset]] \subset \Gamma_2$ -/

section Hive2

/-- Vertex set of the $1$-hive in $T_1$: words of length at most $2$. -/
def hive1Verts : Set TriVertex := { u | u.1.length ≤ 2 }

/-- Subtype of vertices of the $1$-hive in $T_1$. -/
def Hive1Vertex : Type := { u : TriVertex // u.1.length ≤ 2 }

/-- Decidable equality on `Hive1Vertex`. -/
instance instDecidableEqHive1Vertex : DecidableEq Hive1Vertex :=
  inferInstanceAs (DecidableEq { u : TriVertex // u.1.length ≤ 2 })

/-- Induced subgraph on the $9$ vertices of the $1$-hive in $T_1$. -/
def hive1Graph : SimpleGraph Hive1Vertex := triTree.induce hive1Verts

@[simp, grind =]
lemma hive1Graph_adj {u v : Hive1Vertex} :
    hive1Graph.Adj u v ↔ triTree.Adj u.1 v.1 := Iff.rfl

/-- Decidable adjacency on `hive1Graph`. -/
instance instDecidableRelHive1GraphAdj : DecidableRel hive1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triTree.Adj u.1 v.1))

/-- Equivalence enumerating the $9$ vertices of the $1$-hive (`3` root + `6` branch vertices). -/
def hive1Equiv : (Fin 3 ⊕ { p : Fin 3 × Fin 3 // p.1 ≠ p.2 }) ≃ Hive1Vertex where
  toFun
    | .inl a => ⟨⟨[a], List.cons_ne_nil a [], List.isChain_singleton a⟩, by simp⟩
    | .inr ⟨⟨a, b⟩, hab⟩ =>
      ⟨⟨[a, b], List.cons_ne_nil a [b], List.isChain_pair.mpr hab⟩, by simp⟩
  invFun u := match hw : u.1.1 with
    | [] => False.elim (u.1.2.1 hw)
    | [a] => .inl a
    | [a, b] => .inr ⟨⟨a, b⟩, by have hc := u.1.2.2; rw [hw, List.isChain_pair] at hc; exact hc⟩
    | _ :: _ :: _ :: _ => False.elim (by have hlen := u.2; rw [hw] at hlen; simp at hlen)
  left_inv x := by rcases x with a | ⟨⟨a, b⟩, hab⟩ <;> rfl
  right_inv u := by
    rcases u with ⟨⟨w, hwne, hwch⟩, hlen⟩; cases w with
    | nil => exact False.elim (hwne rfl)
    | cons a l => cases l with
      | nil => rfl
      | cons b l' => cases l' with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega

/-- `Fintype` instance on `Hive1Vertex`. -/
instance instFintypeHive1Vertex : Fintype Hive1Vertex := Fintype.ofEquiv _ hive1Equiv

/-- The $1$-hive has `9` vertices. -/
@[simp]
theorem card_hive1Vertex : Fintype.card Hive1Vertex = 9 := by
  rw [← Fintype.card_congr hive1Equiv, Fintype.card_sum, Fintype.card_fin]
  have h6 : Fintype.card { p : Fin 3 × Fin 3 // p.1 ≠ p.2 } = 6 := by decide
  rw [h6]

/-- Vertex set of the $2$-hive $[[\emptyset]]$ inside $\Gamma_2$. -/
def hive2Verts : Set (Fin 2 → TriVertex) := { v | ∀ i : Fin 2, v i ∈ hive1Verts }

/-- Vertex type of the $2$-hive $[[\emptyset]]$. -/
abbrev Hive2Vertex : Type := Fin 2 → Hive1Vertex

/-- The $81$-vertex $2$-hive $[[\emptyset]] \subset \Gamma_2$ as `boxPower 2 hive1Graph`. -/
def hive2Graph : SimpleGraph Hive2Vertex := SimpleGraph.boxPower 2 hive1Graph

/-- Decidable adjacency on `hive2Graph`. -/
instance instDecidableRelHive2GraphAdj : DecidableRel hive2Graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.boxPower 2 hive1Graph).Adj)

@[simp, grind =]
lemma hive2Graph_adj {u v : Hive2Vertex} :
    hive2Graph.Adj u v ↔
      ∃ i : Fin 2, hive1Graph.Adj (u i) (v i) ∧ ∀ j : Fin 2, j ≠ i → u j = v j := Iff.rfl

/-- The $2$-hive $[[\emptyset]]$ has `81` vertices. -/
theorem card_hive2Vertex : Fintype.card Hive2Vertex = 81 := by
  rw [Fintype.card_fun, card_hive1Vertex, Fintype.card_fin]; norm_num

/-- Graph isomorphism identifying `hive2Graph` with the induced subgraph of `Γ_2` on
`hive2Verts`. -/
def hive2GraphIsoInduce : hive2Graph ≃g (ternaryCompoundGraph 2).induce hive2Verts where
  toFun v := ⟨fun i ↦ (v i).1, fun i ↦ (v i).2⟩
  invFun w i := ⟨w.1 i, w.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change ((ternaryCompoundGraph 2).induce hive2Verts).Adj ⟨fun i ↦ (u i).1, fun i ↦ (u i).2⟩
      ⟨fun i ↦ (v i).1, fun i ↦ (v i).2⟩ ↔ hive2Graph.Adj u v
    simp only [induce_adj, ternaryCompoundGraph_adj, hive2Graph_adj, hive1Graph_adj]
    exact exists_congr fun i ↦ and_congr Iff.rfl
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦ Subtype.ext_iff.symm)

@[simp, grind =]
lemma hive2GraphIsoInduce_apply (v : Hive2Vertex) :
    (hive2GraphIsoInduce v).1 = fun i ↦ (v i).1 := rfl

/-- `Hive1Vertex` is nonempty. -/
instance instNonemptyHive1Vertex : Nonempty Hive1Vertex := ⟨⟨triVertex triNodeNil 0, by simp⟩⟩

/-- The $1$-hive `hive1Graph` is connected. -/
theorem connected_hive1Graph : hive1Graph.Connected := by
  have h0 : ∀ w : Hive1Vertex, hive1Graph.Reachable w (⟨triVertex triNodeNil 0, by simp⟩) := by
    rintro ⟨w, hwlen⟩
    have hcases : w.1.length = 1 ∨ w.1.length = 2 := by
      have hp := List.length_pos_iff.mpr w.2.1; omega
    rcases hcases with h1 | h2
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      by_cases ha0 : a = 0
      · subst ha0
        have heq : (⟨w, hwlen⟩ : Hive1Vertex) = ⟨triVertex triNodeNil 0, by simp⟩ := by
          apply Subtype.ext; apply Subtype.ext; exact ha
        exact heq ▸ Reachable.refl _
      · have hadj : hive1Graph.Adj (⟨w, hwlen⟩ : Hive1Vertex)
            ⟨triVertex triNodeNil 0, by simp⟩ := by
          change triTree.Adj w (triVertex triNodeNil 0)
          rw [triTree_adj]
          refine ⟨fun h ↦ ha0 (by
            have h1 := congrArg (fun x : TriVertex ↦ x.1) h
            rw [ha, triVertex_nil_val] at h1
            exact (List.cons.inj h1).1), Or.inl (by rw [ha, triVertex_nil_val]; rfl)⟩
        exact Adj.reachable hadj
    · rcases w with ⟨l, hlne, hlch⟩
      cases l with
      | nil => exact False.elim (hlne rfl)
      | cons a l' =>
        have hl' : l'.length = 1 := by rw [List.length_cons] at h2; omega
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hl'
        have h1 : hive1Graph.Adj (⟨⟨a :: l', hlne, hlch⟩, hwlen⟩ : Hive1Vertex)
            ⟨triVertex triNodeNil b, by simp⟩ := by
          change triTree.Adj ⟨a :: l', hlne, hlch⟩ (triVertex triNodeNil b)
          rw [triTree_adj]
          refine ⟨fun h ↦ by
            have hh := congrArg (fun x : TriVertex ↦ x.1.length) h
            change (a :: l').length = (triVertex triNodeNil b).1.length at hh
            rw [List.length_cons, hl', triVertex_nil_val] at hh
            simp at hh, Or.inr (Or.inl (by rw [List.tail_cons, hb, triVertex_nil_val]))⟩
        by_cases hb0 : b = 0
        · subst hb0; exact Adj.reachable h1
        · have h2' : hive1Graph.Adj (⟨triVertex triNodeNil b, by simp⟩ : Hive1Vertex)
              ⟨triVertex triNodeNil 0, by simp⟩ := by
            change triTree.Adj (triVertex triNodeNil b) (triVertex triNodeNil 0)
            rw [triTree_adj]
            exact ⟨fun h ↦ hb0 (by simpa using congrArg (fun x : TriVertex ↦ x.1) h), Or.inl rfl⟩
          exact (Adj.reachable h1).trans (Adj.reachable h2')
  exact ⟨fun u v ↦ (h0 u).trans (h0 v).symm⟩

/-- The $2$-hive $[[\emptyset]]$ (`hive2Graph`) is connected. -/
theorem connected_hive2Graph : hive2Graph.Connected :=
  SimpleGraph.boxPower_connected connected_hive1Graph

/-- The four triangles constituting the $1$-hive (`center` and three `branch c` triangles). -/
inductive Hive1Tri : Type
  | center : Hive1Tri
  | branch (c : Fin 3) : Hive1Tri
  deriving DecidableEq

/-- Equivalence between `Option (Fin 3)` and `Hive1Tri`. -/
def hive1TriEquivOption : Option (Fin 3) ≃ Hive1Tri where
  toFun | none => .center | some c => .branch c
  invFun | .center => none | .branch c => some c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `Fintype` instance on `Hive1Tri`. -/
instance instFintypeHive1Tri : Fintype Hive1Tri := Fintype.ofEquiv _ hive1TriEquivOption

/-- Embedding of `Hive1Tri` into `TriNode`. -/
def Hive1Tri.toTriNode : Hive1Tri → TriNode
  | .center => triNodeNil
  | .branch c => ⟨[c], List.isChain_singleton c⟩

/-- Vertex of triangle `t : Hive1Tri` at color `c : Fin 3` inside `Hive1Vertex`. -/
def hive1TriVertex (t : Hive1Tri) (c : Fin 3) : Hive1Vertex :=
  ⟨triVertex t.toTriNode c, by cases t with
    | center => simp [Hive1Tri.toTriNode]
    | branch a => by_cases hca : c = a <;> simp [Hive1Tri.toTriNode, hca]⟩

@[simp]
lemma hive1TriVertex_injective (t : Hive1Tri) : Function.Injective (hive1TriVertex t) :=
  fun _ _ h ↦ triVertex_injective t.toTriNode (congrArg Subtype.val h)

lemma hive1TriVertex_adj_iff (t : Hive1Tri) {c₁ c₂ : Fin 3} :
    hive1Graph.Adj (hive1TriVertex t c₁) (hive1TriVertex t c₂) ↔ c₁ ≠ c₂ :=
  triVertex_adj_iff t.toTriNode

lemma hive1TriVertex_branch_eq_center_iff {i x y : Fin 3} :
    hive1TriVertex (.branch i) x = hive1TriVertex .center y ↔ x = i ∧ y = i := by
  constructor
  · intro h; have hv := congrArg (fun u : Hive1Vertex ↦ u.1.1) h
    have hy : (hive1TriVertex .center y).1.1 = [y] := by simp [hive1TriVertex, Hive1Tri.toTriNode]
    rw [hy] at hv
    by_cases hxi : x = i
    · subst hxi
      have hx : (hive1TriVertex (.branch x) x).1.1 = [x] := by
        simp [hive1TriVertex, Hive1Tri.toTriNode]
      rw [hx] at hv; exact ⟨rfl, (List.cons.inj hv).1.symm⟩
    · simp [hive1TriVertex, Hive1Tri.toTriNode, hxi] at hv
  · rintro ⟨rfl, rfl⟩; apply Subtype.ext; apply Subtype.ext
    simp [hive1TriVertex, Hive1Tri.toTriNode]

@[simp]
lemma hive1TriVertex_branch_self (i : Fin 3) :
    hive1TriVertex (.branch i) i = hive1TriVertex .center i :=
  hive1TriVertex_branch_eq_center_iff.mpr ⟨rfl, rfl⟩

/-- Vertex `(x, y)` of the `(tx, ty)`-tersquare in the $2$-hive $[[\emptyset]]$. -/
def tersquareVert (tx ty : Hive1Tri) (x y : Fin 3) : Hive2Vertex :=
  ![hive1TriVertex tx x, hive1TriVertex ty y]

@[simp, grind =]
lemma tersquareVert_zero (tx ty : Hive1Tri) (x y : Fin 3) :
    tersquareVert tx ty x y 0 = hive1TriVertex tx x := rfl

@[simp, grind =]
lemma tersquareVert_one (tx ty : Hive1Tri) (x y : Fin 3) :
    tersquareVert tx ty x y 1 = hive1TriVertex ty y := rfl

/-- Canonical embedding $Q_2^3 \hookrightarrow [[\emptyset]]$ onto the `(tx, ty)`-tersquare. -/
def tersquareEmb (tx ty : Hive1Tri) : SimpleGraph.uniformHammingGraph 2 3 ↪g hive2Graph where
  toFun p := tersquareVert tx ty (p 0) (p 1)
  inj' := by
    intro p q h; refine funext fun i ↦ ?_; fin_cases i
    · exact hive1TriVertex_injective tx (congrFun h 0)
    · exact hive1TriVertex_injective ty (congrFun h 1)
  map_rel_iff' {p q} := by
    change hive2Graph.Adj (tersquareVert tx ty (p 0) (p 1)) (tersquareVert tx ty (q 0) (q 1)) ↔
      (uniformHammingGraph 2 3).Adj p q
    simp only [hive2Graph_adj, uniformHammingGraph_adj]; constructor
    · rintro ⟨i, hadj, heq⟩; fin_cases i
      · exact ⟨0, (hive1TriVertex_adj_iff tx).mp hadj, fun j hj ↦ by
          fin_cases j <;> [exact False.elim (hj rfl);
            exact hive1TriVertex_injective ty (heq 1 (by decide))]⟩
      · exact ⟨1, (hive1TriVertex_adj_iff ty).mp hadj, fun j hj ↦ by
          fin_cases j <;> [exact hive1TriVertex_injective tx (heq 0 (by decide));
            exact False.elim (hj rfl)]⟩
    · rintro ⟨i, hne, heq⟩; fin_cases i
      · exact ⟨0, (hive1TriVertex_adj_iff tx).mpr hne, fun j hj ↦ by
          fin_cases j <;> [exact False.elim (hj rfl);
            exact congrArg (hive1TriVertex ty) (heq 1 (by decide))]⟩
      · exact ⟨1, (hive1TriVertex_adj_iff ty).mpr hne, fun j hj ↦ by
          fin_cases j <;> [exact congrArg (hive1TriVertex tx) (heq 0 (by decide));
            exact False.elim (hj rfl)]⟩

/-- Vertex set of the `(tx, ty)`-tersquare inside $[[\emptyset]]$. -/
def tersquareSet (tx ty : Hive1Tri) : Set Hive2Vertex :=
  Set.range fun p : Fin 3 × Fin 3 ↦ tersquareVert tx ty p.1 p.2

lemma tersquareSet_def (tx ty : Hive1Tri) :
    tersquareSet tx ty = Set.range (fun p : Fin 3 × Fin 3 ↦ tersquareVert tx ty p.1 p.2) := rfl

@[simp, grind =]
lemma mem_tersquareSet {tx ty : Hive1Tri} {v : Hive2Vertex} :
    v ∈ tersquareSet tx ty ↔ ∃ x y : Fin 3, tersquareVert tx ty x y = v := by
  simp [tersquareSet_def]

/-- The $16$ tersquares cover the entire vertex set of the $2$-hive $[[\emptyset]]$. -/
theorem iUnion_tersquareSet :
    (⋃ (tx : Hive1Tri) (ty : Hive1Tri), tersquareSet tx ty) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
  have hex : ∀ u : Hive1Vertex, ∃ t : Hive1Tri, ∃ c : Fin 3, hive1TriVertex t c = u := by
    rintro ⟨⟨w, hwne, hwch⟩, hlen⟩; cases w with
    | nil => exact False.elim (hwne rfl)
    | cons a l => cases l with
      | nil => exact ⟨.center, a, Subtype.ext (Subtype.ext
          (by simp [hive1TriVertex, Hive1Tri.toTriNode]))⟩
      | cons b l' => cases l' with
        | nil =>
          have hab : a ≠ b := List.isChain_pair.mp hwch
          exact ⟨.branch b, a, Subtype.ext (Subtype.ext
            (by simp [hive1TriVertex, Hive1Tri.toTriNode, hab]))⟩
        | cons _ _ => simp only [List.length_cons] at hlen; omega
  obtain ⟨tx, x, hx⟩ := hex (v 0); obtain ⟨ty, y, hy⟩ := hex (v 1)
  refine Set.mem_iUnion.mpr ⟨tx, Set.mem_iUnion.mpr ⟨ty, ⟨(x, y), funext fun i ↦ ?_⟩⟩⟩
  fin_cases i <;> assumption

private lemma tersquare_inter_aux (t : Hive1Tri) (i : Fin 3) :
    (tersquareSet (.branch i) t ∩ tersquareSet .center t =
      Set.range (fun y : Fin 3 ↦ tersquareVert .center t i y)) ∧
    (tersquareSet t (.branch i) ∩ tersquareSet t .center =
      Set.range (fun x : Fin 3 ↦ tersquareVert t .center x i)) := by
  constructor
  · ext v; simp only [Set.mem_inter_iff, tersquareSet, Set.mem_range, Prod.exists]; constructor
    · rintro ⟨⟨x, y, hv1⟩, ⟨x', y', hv2⟩⟩
      have h0 := hive1TriVertex_branch_eq_center_iff.mp (congrFun (hv1.trans hv2.symm) 0)
      exact ⟨y', hv2 ▸ congrArg (fun a ↦ tersquareVert .center t a y') h0.2.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨i, y, funext fun k ↦ by
        fin_cases k
        · exact hive1TriVertex_branch_eq_center_iff.mpr ⟨rfl, rfl⟩
        · rfl⟩, ⟨i, y, rfl⟩⟩
  · ext v; simp only [Set.mem_inter_iff, tersquareSet, Set.mem_range, Prod.exists]; constructor
    · rintro ⟨⟨x, y, hv1⟩, ⟨x', y', hv2⟩⟩
      have h1 := hive1TriVertex_branch_eq_center_iff.mp (congrFun (hv1.trans hv2.symm) 1)
      exact ⟨x', hv2 ▸ congrArg (fun b ↦ tersquareVert t .center x' b) h1.2.symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, i, funext fun k ↦ by
        fin_cases k
        · rfl
        · exact hive1TriVertex_branch_eq_center_iff.mpr ⟨rfl, rfl⟩⟩, ⟨x, i, rfl⟩⟩

/-- Subcentral tersquare $[^x_i]$ intersects $[\emptyset]$ along the triangle $x^i$. -/
theorem tersquareSet_subcentral_x_inter_center (i : Fin 3) :
    tersquareSet (.branch i) .center ∩ tersquareSet .center .center =
      Set.range (fun y : Fin 3 ↦ tersquareVert .center .center i y) :=
  (tersquare_inter_aux .center i).1

/-- Subcentral tersquare $[^y_j]$ intersects $[\emptyset]$ along the triangle $y^j$. -/
theorem tersquareSet_subcentral_y_inter_center (j : Fin 3) :
    tersquareSet .center (.branch j) ∩ tersquareSet .center .center =
      Set.range (fun x : Fin 3 ↦ tersquareVert .center .center x j) :=
  (tersquare_inter_aux .center j).2

/-- Corner tersquare $[^{xy}_{ij}]$ intersects $[^x_i]$ along the triangle $y^j[^x_i]$. -/
theorem tersquareSet_corner_inter_subcentral_x (i j : Fin 3) :
    tersquareSet (.branch i) (.branch j) ∩ tersquareSet (.branch i) .center =
      Set.range (fun x : Fin 3 ↦ tersquareVert (.branch i) .center x j) :=
  (tersquare_inter_aux (.branch i) j).2

/-- Corner tersquare $[^{xy}_{ij}]$ intersects $[^y_j]$ along the triangle $x^i[^y_j]$. -/
theorem tersquareSet_corner_inter_subcentral_y (i j : Fin 3) :
    tersquareSet (.branch i) (.branch j) ∩ tersquareSet .center (.branch j) =
      Set.range (fun y : Fin 3 ↦ tersquareVert .center (.branch j) i y) :=
  (tersquare_inter_aux (.branch j) i).1

/-- Corner tersquare $[^{xy}_{ij}]$ intersects the central tersquare $[\emptyset]$ in the
single vertex `ij`. -/
theorem tersquareSet_corner_inter_center (i j : Fin 3) :
    tersquareSet (.branch i) (.branch j) ∩ tersquareSet .center .center =
      {tersquareVert .center .center i j} := by
  ext v; simp only [Set.mem_inter_iff, tersquareSet, Set.mem_range, Prod.exists,
    Set.mem_singleton_iff]; constructor
  · rintro ⟨⟨x, y, hv1⟩, ⟨x', y', hv2⟩⟩; have hEq := hv1.trans hv2.symm
    have h0 := hive1TriVertex_branch_eq_center_iff.mp (congrFun hEq 0)
    have h1 := hive1TriVertex_branch_eq_center_iff.mp (congrFun hEq 1)
    rw [← hv2, h0.2, h1.2]
  · rintro rfl; exact ⟨⟨i, j, funext fun k ↦ by
      fin_cases k <;> exact hive1TriVertex_branch_eq_center_iff.mpr ⟨rfl, rfl⟩⟩, ⟨i, j, rfl⟩⟩

end Hive2

/-! ### 2. Non-Isolated PDS, Nonexistence of Isolated PDS in $[[\emptyset]]$, and Theorem `6c` -/

section NonIsolatedPDSAndSixC

/-- A subset `S` of `G` is a **non-isolated PDS** if every `v ∉ S` is adjacent either to a
unique vertex in `S` or to the two endpoints of an edge in `S`. -/
def IsNonIsolatedPDS {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v ∉ S, (∃! s : V, s ∈ S ∧ G.Adj v s) ∨
    ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ G.Adj u w ∧ (∀ s ∈ S, G.Adj v s ↔ s = u ∨ s = w)

lemma isNonIsolatedPDS_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsNonIsolatedPDS G S =
      (∀ v ∉ S, (∃! s : V, s ∈ S ∧ G.Adj v s) ∨
        ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ G.Adj u w ∧ (∀ s ∈ S, G.Adj v s ↔ s = u ∨ s = w)) := rfl

@[simp, grind =]
lemma isNonIsolatedPDS_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsNonIsolatedPDS G S ↔
      ∀ v ∉ S, (∃! s : V, s ∈ S ∧ G.Adj v s) ∨
        ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ G.Adj u w ∧ (∀ s ∈ S, G.Adj v s ↔ s = u ∨ s = w) := Iff.rfl

/-- Every non-isolated PDS is a dominating set. -/
theorem IsNonIsolatedPDS.isDominatingSet {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsNonIsolatedPDS G S) : G.IsDominatingSet S := fun v hv ↦ by
  rcases h v hv with ⟨s, hs, _⟩ | ⟨u, hu, _, _, _, _, hiff⟩
  · exact ⟨s, hs.1, hs.2⟩
  · exact ⟨u, hu, (hiff u hu).mpr (Or.inl rfl)⟩

/-- Every isolated PDS (perfect code) is a non-isolated PDS. -/
theorem isPerfectCode_imp_isNonIsolatedPDS {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : G.IsPerfectCode S) : IsNonIsolatedPDS G S := fun _ hv ↦ Or.inl (h.existsUnique_adj hv)

/-- Since $\Lambda_n$ is bipartite (hence triangle-free), every non-isolated PDS in $\Lambda_n$
is automatically a PDS. -/
theorem isNonIsolatedPDS_intLatticeGraph_iff_isPDS (n : ℕ) (S : Set (Fin n → ℤ)) :
    IsNonIsolatedPDS (SimpleGraph.intLatticeGraph n) S ↔
      IsPDS (SimpleGraph.intLatticeGraph n) S := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ Or.inl (h v hv)⟩
  rcases h v hv with huniq | ⟨u, huS, w, hwS, _, hadj_uw, hiff⟩
  · exact huniq
  · exfalso
    have hadj_vu : (SimpleGraph.intLatticeGraph n).Adj v u := (hiff u huS).mpr (Or.inl rfl)
    have hadj_vw : (SimpleGraph.intLatticeGraph n).Adj v w := (hiff w hwS).mpr (Or.inr rfl)
    have hpar : ∀ x y : Fin n → ℤ, (SimpleGraph.intLatticeGraph n).Adj x y →
        (∑ i : Fin n, x i - ∑ i : Fin n, y i) % 2 = 1 := by
      intro x y hxy
      obtain ⟨k, heq, hk⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hxy
      have hdiff : ∑ i : Fin n, x i - ∑ i : Fin n, y i = x k - y k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_single k (fun j _ hj ↦ sub_eq_zero.mpr (heq j hj))
          fun hk' ↦ False.elim (hk' (Finset.mem_univ k))
      rw [hdiff]
      rcases abs_eq zero_le_one |>.mp hk with hk1 | hk1 <;> omega
    have h1 := hpar v u hadj_vu
    have h2 := hpar v w hadj_vw
    have h3 := hpar u w hadj_uw
    omega

/-- Decidable finset characterization of `IsNonIsolatedPDS`. -/
theorem isNonIsolatedPDS_coe_iff {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    IsNonIsolatedPDS G (S : Set V) ↔
      ∀ v : V, v ∉ S →
        let nbrs := S.filter (fun s ↦ G.Adj v s)
        nbrs.card = 1 ∨ (nbrs.card = 2 ∧ ∀ u ∈ nbrs, ∀ w ∈ nbrs, u ≠ w → G.Adj u w) := by
  classical
  refine forall₂_congr fun v _ ↦ ?_
  set nbrs : Finset V := S.filter (fun s ↦ G.Adj v s)
  have hmem : ∀ s : V, s ∈ nbrs ↔ s ∈ (S : Set V) ∧ G.Adj v s := fun s ↦ by simp [nbrs]
  constructor
  · rintro (⟨s, hs, hu⟩ | ⟨u, huS, w, hwS, huw, hadj, hiff⟩)
    · left; rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨(hmem s).mpr hs,
        fun x hx ↦ hu x ((hmem x).mp hx)⟩, Finset.card_singleton]
    · right; have heq : nbrs = {u, w} := by
        ext s; rw [hmem, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hsS, hsa⟩ ↦ (hiff s hsS).mp hsa, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨huS, (hiff _ huS).mpr (Or.inl rfl)⟩
        · exact ⟨hwS, (hiff _ hwS).mpr (Or.inr rfl)⟩
      refine ⟨heq ▸ Finset.card_pair huw, fun a ha b hb hab ↦ ?_⟩
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact False.elim (hab rfl) | exact hadj | exact hadj.symm
  · rintro (h1 | ⟨h2, hcl⟩)
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
      exact Or.inl ⟨s, (hmem s).mp (hs ▸ Finset.mem_singleton_self s),
        fun x hx ↦ Finset.mem_singleton.mp (hs ▸ (hmem x).mpr hx)⟩
    · obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.mp h2
      have hu := (hmem u).mp (heq ▸ Finset.mem_insert_self u {w})
      have hw := (hmem w).mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      refine Or.inr ⟨u, hu.1, w, hw.1, huw, hcl u (heq ▸ Finset.mem_insert_self u {w})
        w (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) huw, fun s hsS ↦ ?_⟩
      rw [show G.Adj v s ↔ s ∈ nbrs from ⟨fun h ↦ (hmem s).mpr ⟨hsS, h⟩,
        fun h ↦ ((hmem s).mp h).2⟩, heq, Finset.mem_insert, Finset.mem_singleton]

private lemma hive1Graph_closed_branch_zero {a : Fin 3} (ha : a ≠ 0) (v : Hive1Vertex)
    (hv : v = hive1TriVertex (.branch 0) a ∨ hive1Graph.Adj (hive1TriVertex (.branch 0) a) v) :
    ∃ a' : Fin 3, v = hive1TriVertex (.branch 0) a' := by
  have hu : (hive1TriVertex (.branch 0) a).1.1 = [a, 0] := by
    simp [hive1TriVertex, Hive1Tri.toTriNode, ha]
  rcases hv with rfl | hadj
  · exact ⟨a, rfl⟩
  · rw [hive1Graph_adj, triTree_adj] at hadj; rcases hadj with ⟨_, h1 | h2 | h3⟩
    · obtain ⟨a', ha'⟩ := (triVertex_mem_iff (Hive1Tri.branch (0 : Fin 3)).toTriNode v.1).mpr
        (Or.inr (by rw [← h1, hu]; rfl)); exact ⟨a', Subtype.ext ha'.symm⟩
    · obtain ⟨a', ha'⟩ := (triVertex_mem_iff (Hive1Tri.branch (0 : Fin 3)).toTriNode v.1).mpr
        (Or.inl (by rw [← h2, hu]; rfl)); exact ⟨a', Subtype.ext ha'.symm⟩
    · have hl := congrArg List.length h3; have := v.2
      have hp := List.length_pos_iff.mpr v.1.2.1
      rw [hu, List.length_tail] at hl; simp only [List.length_cons, List.length_nil] at hl; omega

private lemma no_fin3_local_code (P : Fin 3 → Fin 3 → Prop)
    (hindep : ∀ q₁ q₂ : Fin 3 × Fin 3, P q₁.1 q₁.2 → P q₂.1 q₂.2 → q₁ ≠ q₂ →
      q₁.1 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2)
    (huniq : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
      ∃! q : Fin 3 × Fin 3, P q.1 q.2 ∧ (q.1 = a ∨ q.2 = b)) : False := by
  obtain ⟨q₁, ⟨hp₁, hcov₁⟩, huniq₁⟩ := huniq 1 1 (by decide) (by decide)
  obtain ⟨q₂, ⟨hp₂, hcov₂⟩, huniq₂⟩ := huniq 2 2 (by decide) (by decide)
  by_cases h12 : q₁ = q₂
  · rw [← h12] at hcov₂ huniq₂; rcases hcov₁ with h1 | h1 <;> rcases hcov₂ with h2 | h2
    · omega
    · obtain ⟨q₃, ⟨hp₃, hcov₃⟩, _⟩ := huniq 2 1 (by decide) (by decide)
      have hne : q₃ ≠ q₁ := fun h ↦ by rw [h, h1, h2] at hcov₃; rcases hcov₃ with h | h <;> omega
      rcases hcov₃ with h3 | h3
      · exact hne (huniq₂ q₃ ⟨hp₃, Or.inl h3⟩)
      · exact hne (huniq₁ q₃ ⟨hp₃, Or.inr h3⟩)
    · obtain ⟨q₃, ⟨hp₃, hcov₃⟩, _⟩ := huniq 1 2 (by decide) (by decide)
      have hne : q₃ ≠ q₁ := fun h ↦ by rw [h, h1, h2] at hcov₃; rcases hcov₃ with h | h <;> omega
      rcases hcov₃ with h3 | h3
      · exact hne (huniq₁ q₃ ⟨hp₃, Or.inl h3⟩)
      · exact hne (huniq₂ q₃ ⟨hp₃, Or.inr h3⟩)
    · omega
  · obtain ⟨h1ne, h2ne⟩ := hindep q₁ q₂ hp₁ hp₂ h12
    have hq₁_not2 : q₁.1 ≠ 2 ∧ q₁.2 ≠ 2 :=
      ⟨fun h ↦ h12 (huniq₂ q₁ ⟨hp₁, Or.inl h⟩), fun h ↦ h12 (huniq₂ q₁ ⟨hp₁, Or.inr h⟩)⟩
    have hq₂_not1 : q₂.1 ≠ 1 ∧ q₂.2 ≠ 1 :=
      ⟨fun h ↦ h12 (huniq₁ q₂ ⟨hp₂, Or.inl h⟩).symm, fun h ↦ h12 (huniq₁ q₂ ⟨hp₂, Or.inr h⟩).symm⟩
    obtain ⟨q12, _, hu12⟩ := huniq 1 2 (by decide) (by decide)
    obtain ⟨q21, _, hu21⟩ := huniq 2 1 (by decide) (by decide)
    by_cases hA : q₁.1 = 1 ∧ q₂.2 = 2
    · exact h12 ((hu12 q₁ ⟨hp₁, Or.inl hA.1⟩).trans (hu12 q₂ ⟨hp₂, Or.inr hA.2⟩).symm)
    · by_cases hB : q₁.2 = 1 ∧ q₂.1 = 2
      · exact h12 ((hu21 q₁ ⟨hp₁, Or.inr hB.1⟩).trans (hu21 q₂ ⟨hp₂, Or.inl hB.2⟩).symm)
      · have := q₁.1.isLt; have := q₁.2.isLt; have := q₂.1.isLt; have := q₂.2.isLt
        simp only [Fin.ext_iff] at hcov₁ hcov₂ h1ne h2ne hq₁_not2 hq₂_not1 hA hB; omega

private lemma hamming2_adj_vec {a b c d : Fin 3} (h : (a ≠ c ∧ b = d) ∨ (a = c ∧ b ≠ d)) :
    (uniformHammingGraph 2 3).Adj ![a, b] ![c, d] := by
  rw [uniformHammingGraph_adj]; rcases h with ⟨hac, rfl⟩ | ⟨rfl, hbd⟩
  · exact ⟨0, hac, fun j hj ↦ by fin_cases j <;> [exact False.elim (hj rfl); rfl]⟩
  · exact ⟨1, hbd, fun j hj ↦ by fin_cases j <;> [rfl; exact False.elim (hj rfl)]⟩

/-- The $2$-hive $[[\emptyset]]$ admits no isolated perfect dominating set (perfect code). -/
theorem not_exists_isPerfectCode_hive2 :
    ∀ S : Set Hive2Vertex, ¬ hive2Graph.IsPerfectCode S := by
  intro S hS
  let p : Fin 3 → Fin 3 → Hive2Vertex := fun a b ↦ tersquareVert (.branch 0) (.branch 0) a b
  let P : Fin 3 → Fin 3 → Prop := fun a b ↦ p a b ∈ S
  have hp_emb : ∀ a b : Fin 3, tersquareEmb (.branch 0) (.branch 0) ![a, b] = p a b :=
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
  have hp_inj : ∀ a₁ b₁ a₂ b₂ : Fin 3, p a₁ b₁ = p a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := fun _ _ _ _ h ↦
    ⟨hive1TriVertex_injective (.branch 0) (congrFun h 0),
      hive1TriVertex_injective (.branch 0) (congrFun h 1)⟩
  have hindep : ∀ q₁ q₂ : Fin 3 × Fin 3, P q₁.1 q₁.2 → P q₂.1 q₂.2 → q₁ ≠ q₂ →
      q₁.1 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2 := by
    intro q₁ q₂ hq₁ hq₂ hne; by_contra! hsame
    have hpq : (uniformHammingGraph 2 3).Adj ![q₁.1, q₁.2] ![q₂.1, q₂.2] := by
      by_cases h1 : q₁.1 = q₂.1
      · exact hamming2_adj_vec (Or.inr ⟨h1, fun h2 ↦ hne (Prod.ext h1 h2)⟩)
      · exact hamming2_adj_vec (Or.inl ⟨h1, hsame h1⟩)
    have hadj : hive2Graph.Adj (p q₁.1 q₁.2) (p q₂.1 q₂.2) := by
      rw [← hp_emb q₁.1 q₁.2, ← hp_emb q₂.1 q₂.2]
      exact (tersquareEmb (.branch 0) (.branch 0)).map_adj_iff.mpr hpq
    exact hS.isIndepSet hq₁ hq₂
      (fun h ↦ hne (Prod.ext (hp_inj _ _ _ _ h).1 (hp_inj _ _ _ _ h).2)) hadj
  have huniq : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
      ∃! q : Fin 3 × Fin 3, P q.1 q.2 ∧ (q.1 = a ∨ q.2 = b) := by
    intro a b ha hb; obtain ⟨s, ⟨hsS, hmem_s⟩, hsuniq⟩ := hS.existsUnique_closedNeighborSet (p a b)
    have hclosed : ∀ v : Hive2Vertex, p a b ∈ hive2Graph.closedNeighborSet v →
        ∃ a' b' : Fin 3, v = p a' b' ∧ (a' = a ∨ b' = b) := by
      intro v hv; rcases (hive2Graph.mem_closedNeighborSet v (p a b)).mp hv with hEq | hadj
      · exact ⟨a, b, hEq.symm, Or.inl rfl⟩
      · rw [hive2Graph_adj] at hadj; rcases hadj with ⟨i, hadj_i, heq_i⟩; fin_cases i
        · obtain ⟨a', ha'⟩ := hive1Graph_closed_branch_zero ha (v 0) (Or.inr hadj_i.symm)
          exact ⟨a', b, funext fun j ↦ by fin_cases j <;> [exact ha'; exact heq_i 1 (by decide)],
            Or.inr rfl⟩
        · obtain ⟨b', hb'⟩ := hive1Graph_closed_branch_zero hb (v 1) (Or.inr hadj_i.symm)
          exact ⟨a, b', funext fun j ↦ by fin_cases j <;> [exact heq_i 0 (by decide); exact hb'],
            Or.inl rfl⟩
    obtain ⟨a', b', rfl, hcov⟩ := hclosed s hmem_s
    refine ⟨(a', b'), ⟨hsS, hcov⟩, fun q ⟨hqP, hqcov⟩ ↦ ?_⟩
    have hmem_q : p a b ∈ hive2Graph.closedNeighborSet (p q.1 q.2) := by
      by_cases h1 : q.1 = a ∧ q.2 = b
      · rw [h1.1, h1.2]; exact hive2Graph.self_mem_closedNeighborSet _
      · rw [hive2Graph.mem_closedNeighborSet]; right
        have hadj_pq : (uniformHammingGraph 2 3).Adj ![q.1, q.2] ![a, b] := by
          rcases hqcov with hqa | hqb
          · exact hamming2_adj_vec (Or.inr ⟨hqa, fun h2 ↦ h1 ⟨hqa, h2⟩⟩)
          · exact hamming2_adj_vec (Or.inl ⟨fun h1' ↦ h1 ⟨h1', hqb⟩, hqb⟩)
        rw [← hp_emb q.1 q.2, ← hp_emb a b]
        exact (tersquareEmb (.branch 0) (.branch 0)).map_adj_iff.mpr hadj_pq
    have hij := hp_inj q.1 q.2 a' b' (hsuniq (p q.1 q.2) ⟨hqP, hmem_q⟩)
    exact Prod.ext hij.1 hij.2
  exact no_fin3_local_code P hindep huniq

/-- Finset form of `not_exists_isPerfectCode_hive2`. -/
theorem not_exists_isPerfectCode_hive2_finset (S : Finset Hive2Vertex) :
    ¬ hive2Graph.IsPerfectCode (S : Set Hive2Vertex) :=
  not_exists_isPerfectCode_hive2 (S : Set Hive2Vertex)

/-- Component `(a)` of `sixCPDS`: edge `(00, 01)` in $[^y_2]$. -/
def sixCCompA : Finset Hive2Vertex :=
  { tersquareVert .center (.branch 2) 0 0, tersquareVert .center (.branch 2) 0 1 }

/-- Component `(b)` of `sixCPDS`: edge `(10, 20)` in $[^x_0]$. -/
def sixCCompB : Finset Hive2Vertex :=
  { tersquareVert (.branch 0) .center 1 0, tersquareVert (.branch 0) .center 2 0 }

/-- Component `(c)` of `sixCPDS`: edge `(21, 22)` in $[^y_0]$. -/
def sixCCompC : Finset Hive2Vertex :=
  { tersquareVert .center (.branch 0) 2 1, tersquareVert .center (.branch 0) 2 2 }

/-- Component `(d)` of `sixCPDS`: edge `(00, 02)` in $[^y_1]$. -/
def sixCCompD : Finset Hive2Vertex :=
  { tersquareVert .center (.branch 1) 0 0, tersquareVert .center (.branch 1) 0 2 }

/-- Component `(e)` of `sixCPDS`: $4$-cycle in $[^x_2]$. -/
def sixCCompE : Finset Hive2Vertex :=
  { tersquareVert (.branch 2) .center 0 2, tersquareVert (.branch 2) .center 1 2,
    tersquareVert (.branch 2) .center 1 1, tersquareVert (.branch 2) .center 0 1 }

/-- Component `(f)` of `sixCPDS`: triangular prism in $[^x_1]$. -/
def sixCCompF : Finset Hive2Vertex :=
  { tersquareVert (.branch 1) .center 0 0, tersquareVert (.branch 1) .center 0 1,
    tersquareVert (.branch 1) .center 0 2, tersquareVert (.branch 1) .center 2 0,
    tersquareVert (.branch 1) .center 2 1, tersquareVert (.branch 1) .center 2 2 }

/-- The $18$-vertex non-isolated PDS `sixCPDS` of the $2$-hive $[[\emptyset]]$. -/
def sixCPDS : Finset Hive2Vertex :=
  sixCCompA ∪ sixCCompB ∪ sixCCompC ∪ sixCCompD ∪ sixCCompE ∪ sixCCompF

/-- Indexed enumeration of the $6$ connected components of `sixCPDS`. -/
def sixCComp : Fin 6 → Finset Hive2Vertex
  | 0 => sixCCompA | 1 => sixCCompB | 2 => sixCCompC
  | 3 => sixCCompD | 4 => sixCCompE | 5 => sixCCompF

/-- Explicit `Fin 9` indexing of the $9$ vertices of the $1$-hive. -/
def fin9EquivSum : Fin 9 ≃ (Fin 3 ⊕ { p : Fin 3 × Fin 3 // p.1 ≠ p.2 }) where
  toFun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2
    | 3 => .inr ⟨(1, 0), by decide⟩ | 4 => .inr ⟨(2, 0), by decide⟩
    | 5 => .inr ⟨(0, 1), by decide⟩ | 6 => .inr ⟨(2, 1), by decide⟩
    | 7 => .inr ⟨(0, 2), by decide⟩ | 8 => .inr ⟨(1, 2), by decide⟩
  invFun
    | .inl a => ⟨a.1, by omega⟩
    | .inr ⟨(a, b), _⟩ =>
      if b = 0 then (if a = 1 then 3 else 4)
      else if b = 1 then (if a = 0 then 5 else 6)
      else if a = 0 then 7 else 8
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by
    rintro (a | ⟨⟨a, b⟩, hab⟩)
    · fin_cases a <;> rfl
    · fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | rfl

/-- Equivalence `Fin 9 ≃ Hive1Vertex`. -/
def hive1Fin9Equiv : Fin 9 ≃ Hive1Vertex := fin9EquivSum.trans hive1Equiv

/-- Equivalence `Fin 9 × Fin 9 ≃ Hive2Vertex` for decidable checking on $[[\emptyset]]$. -/
def hive2Fin9Equiv : Fin 9 × Fin 9 ≃ Hive2Vertex where
  toFun p := ![hive1Fin9Equiv p.1, hive1Fin9Equiv p.2]
  invFun v := (hive1Fin9Equiv.symm (v 0), hive1Fin9Equiv.symm (v 1))
  left_inv := by rintro ⟨a, b⟩; ext <;> simp
  right_inv := by intro v; ext i; fin_cases i <;> simp

/-- Map from triangle-color coordinates `(t, c)` in the $1$-hive to `Fin 9`. -/
def hive1TriToFin9 : Hive1Tri → Fin 3 → Fin 9
  | .center, 0 => 0 | .center, 1 => 1 | .center, 2 => 2
  | .branch 0, 0 => 0 | .branch 0, 1 => 3 | .branch 0, 2 => 4
  | .branch 1, 0 => 5 | .branch 1, 1 => 1 | .branch 1, 2 => 6
  | .branch 2, 0 => 7 | .branch 2, 1 => 8 | .branch 2, 2 => 2

lemma hive1Fin9Equiv_hive1TriToFin9 (t : Hive1Tri) (c : Fin 3) :
    hive1Fin9Equiv (hive1TriToFin9 t c) = hive1TriVertex t c := by
  cases t with
  | center => fin_cases c <;> rfl
  | branch i => fin_cases i <;> fin_cases c <;> exact Subtype.ext (Subtype.ext (by decide))

lemma tersquareVert_eq_fin9 (t₁ t₂ : Hive1Tri) (x y : Fin 3) :
    tersquareVert t₁ t₂ x y = hive2Fin9Equiv (hive1TriToFin9 t₁ x, hive1TriToFin9 t₂ y) :=
  funext fun i ↦ by
    fin_cases i <;> simp [tersquareVert, hive2Fin9Equiv, hive1Fin9Equiv_hive1TriToFin9]

/-- Boolean adjacency predicate on `Fin 9` matching `hive1Graph`. -/
def adj9 (a b : Fin 9) : Bool :=
  a != b && ((a.val < 3 && b.val < 3) ||
    ((a == 0 || a == 3 || a == 4) && (b == 0 || b == 3 || b == 4)) ||
    ((a == 1 || a == 5 || a == 6) && (b == 1 || b == 5 || b == 6)) ||
    ((a == 2 || a == 7 || a == 8) && (b == 2 || b == 7 || b == 8)))

lemma adj9_iff (a b : Fin 9) :
    adj9 a b = true ↔ hive1Graph.Adj (hive1Fin9Equiv a) (hive1Fin9Equiv b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Boolean adjacency predicate on `Fin 9 × Fin 9` matching `hive2Graph`. -/
def adj99 (x y : Fin 9 × Fin 9) : Bool :=
  (adj9 x.1 y.1 && x.2 == y.2) || (x.1 == y.1 && adj9 x.2 y.2)

/-- Equivalence between `adj99` and `hive2Graph.Adj` under `hive2Fin9Equiv`. -/
lemma adj99_iff (x y : Fin 9 × Fin 9) :
    adj99 x y = true ↔ hive2Graph.Adj (hive2Fin9Equiv x) (hive2Fin9Equiv y) := by
  simp only [adj99, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, adj9_iff, hive2Graph_adj]
  constructor
  · rintro (⟨h, e⟩ | ⟨e, h⟩)
    · refine ⟨0, h, fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim (hj rfl)
      · exact congrArg hive1Fin9Equiv (by simpa using e)
    · refine ⟨1, h, fun j hj ↦ ?_⟩
      fin_cases j
      · exact congrArg hive1Fin9Equiv (by simpa using e)
      · exact False.elim (hj rfl)
  · rintro ⟨i, hadj, heq⟩; fin_cases i
    · exact Or.inl ⟨hadj, hive1Fin9Equiv.injective
        (by simpa [hive2Fin9Equiv] using heq 1 (by decide))⟩
    · exact Or.inr ⟨hive1Fin9Equiv.injective
        (by simpa [hive2Fin9Equiv] using heq 0 (by decide)), hadj⟩

/-- Explicit vertex lists of the $6$ components of `sixCPDS` in `Fin 9 × Fin 9`. -/
def sixCCompList : Fin 6 → List (Fin 9 × Fin 9)
  | 0 => [(0, 7), (0, 8)] | 1 => [(3, 0), (4, 0)] | 2 => [(2, 3), (2, 4)]
  | 3 => [(0, 5), (0, 6)] | 4 => [(7, 2), (8, 2), (8, 1), (7, 1)]
  | 5 => [(5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2)]

/-- Explicit $18$-element vertex list of `sixCPDS` in `Fin 9 × Fin 9`. -/
def sixCPDSList : List (Fin 9 × Fin 9) :=
  [(0, 7), (0, 8), (3, 0), (4, 0), (2, 3), (2, 4), (0, 5), (0, 6),
   (7, 2), (8, 2), (8, 1), (7, 1), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2)]

/-- Finset of the `k`-th component of `sixCPDS` in `Fin 9 × Fin 9`. -/
def sixCComp9 (k : Fin 6) : Finset (Fin 9 × Fin 9) := (sixCCompList k).toFinset

/-- Finset of `sixCPDS` in `Fin 9 × Fin 9`. -/
def sixCPDS9 : Finset (Fin 9 × Fin 9) := sixCPDSList.toFinset

lemma map_sixCComp9_eq (k : Fin 6) :
    (sixCComp9 k).map hive2Fin9Equiv.toEmbedding = sixCComp k := by
  fin_cases k <;>
    simp [sixCComp9, sixCCompList, sixCComp, sixCCompA, sixCCompB, sixCCompC,
      sixCCompD, sixCCompE, sixCCompF, tersquareVert_eq_fin9, hive1TriToFin9]

lemma map_sixCPDS9_eq : sixCPDS9.map hive2Fin9Equiv.toEmbedding = sixCPDS := by
  have hbi : sixCPDS9 = sixCComp9 0 ∪ sixCComp9 1 ∪ sixCComp9 2 ∪
      sixCComp9 3 ∪ sixCComp9 4 ∪ sixCComp9 5 := by decide
  rw [hbi]; simp only [Finset.map_union, map_sixCComp9_eq]; rfl

private lemma card_sixCComp_eq (k : Fin 6) (c : ℕ) (hc : (sixCComp9 k).card = c) :
    (sixCComp k).card = c := by
  rw [← map_sixCComp9_eq k, Finset.card_map, hc]

@[simp] lemma card_sixCCompA : sixCCompA.card = 2 := card_sixCComp_eq 0 2 (by decide)
@[simp] lemma card_sixCCompB : sixCCompB.card = 2 := card_sixCComp_eq 1 2 (by decide)
@[simp] lemma card_sixCCompC : sixCCompC.card = 2 := card_sixCComp_eq 2 2 (by decide)
@[simp] lemma card_sixCCompD : sixCCompD.card = 2 := card_sixCComp_eq 3 2 (by decide)
@[simp] lemma card_sixCCompE : sixCCompE.card = 4 := card_sixCComp_eq 4 4 (by decide)
@[simp] lemma card_sixCCompF : sixCCompF.card = 6 := card_sixCComp_eq 5 6 (by decide)
@[simp] lemma card_sixCPDS : sixCPDS.card = 18 := by
  rw [← map_sixCPDS9_eq, Finset.card_map]; decide

/-- Decidable check verifying the non-isolated PDS condition on `sixCPDS`. -/
def checkSixCPDS9 : Bool :=
  (List.finRange 9).all fun a ↦ (List.finRange 9).all fun b ↦
    sixCPDSList.elem (a, b) ||
      let nbrs := sixCPDSList.filter (fun s ↦ adj99 (a, b) s)
      nbrs.length == 1 ||
        (nbrs.length == 2 && nbrs.all fun u ↦ nbrs.all fun w ↦ u == w || adj99 u w)

/-- `sixCPDS` is a non-isolated PDS in `hive2Graph` ($[[\emptyset]]$). -/
theorem isNonIsolatedPDS_sixCPDS : IsNonIsolatedPDS hive2Graph (sixCPDS : Set Hive2Vertex) := by
  rw [isNonIsolatedPDS_coe_iff]
  have hnodup : sixCPDSList.Nodup := by decide
  have hchk : checkSixCPDS9 = true := by decide
  intro v hv; obtain ⟨⟨a, b⟩, rfl⟩ := hive2Fin9Equiv.surjective v
  have hcell := (List.all_eq_true.mp
    ((List.all_eq_true.mp hchk) a (List.mem_finRange a))) b (List.mem_finRange b)
  have hnot : sixCPDSList.elem (a, b) = false := by
    by_contra h
    exact hv (map_sixCPDS9_eq ▸ Finset.mem_map_of_mem _
      (List.mem_toFinset.mpr (List.mem_of_elem_eq_true (Bool.eq_true_of_not_eq_false h))))
  simp only [hnot, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hcell
  have hcard : (sixCPDS9.filter (fun s ↦ adj99 (a, b) s = true)).card =
      (sixCPDSList.filter (fun s ↦ adj99 (a, b) s)).length := by
    rw [show sixCPDS9.filter (fun s ↦ adj99 (a, b) s = true) =
        (sixCPDSList.filter (fun s ↦ adj99 (a, b) s)).toFinset by ext s; simp [sixCPDS9],
      List.toFinset_card_of_nodup (hnodup.filter _)]
  have hnbr : sixCPDS.filter (fun s ↦ hive2Graph.Adj (hive2Fin9Equiv (a, b)) s) =
      (sixCPDS9.filter (fun s ↦ adj99 (a, b) s = true)).map hive2Fin9Equiv.toEmbedding := by
    ext s; rw [← map_sixCPDS9_eq]
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]; constructor
    · rintro ⟨⟨p, hp, rfl⟩, hadj⟩; exact ⟨p, ⟨hp, (adj99_iff (a, b) p).mpr hadj⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hadj⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, (adj99_iff (a, b) p).mp hadj⟩
  dsimp only; rw [hnbr, Finset.card_map, hcard]
  rcases hcell with h1 | ⟨h2, hcl⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h2, fun u hu w hw huw ↦ ?_⟩
    simp only [Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding, sixCPDS9,
      List.mem_toFinset] at hu hw
    obtain ⟨u', ⟨hu', hudj⟩, rfl⟩ := hu; obtain ⟨w', ⟨hw', hwdj⟩, rfl⟩ := hw
    rcases (hcl u' (List.mem_filter.mpr ⟨hu', hudj⟩)) w' (List.mem_filter.mpr ⟨hw', hwdj⟩) with
      rfl | hadj
    · exact False.elim (huw rfl)
    · exact (adj99_iff u' w').mp hadj

/-- `sixCPDS` is not an ordinary PDS in $[[\emptyset]]$. -/
theorem not_isPDS_sixCPDS : ¬ IsPDS hive2Graph (sixCPDS : Set Hive2Vertex) := by
  intro hPDS
  let v := hive2Fin9Equiv (2, 2)
  have hv : v ∉ (sixCPDS : Set Hive2Vertex) := by
    rw [Finset.mem_coe, ← map_sixCPDS9_eq, Finset.mem_map]
    rintro ⟨p, hp, hpEq⟩
    have hEq := hive2Fin9Equiv.injective hpEq
    rw [hEq] at hp
    exact absurd hp (by decide)
  obtain ⟨s, -, hsuniq⟩ := hPDS v hv
  have h7S : hive2Fin9Equiv (7, 2) ∈ (sixCPDS : Set Hive2Vertex) := by
    rw [Finset.mem_coe, ← map_sixCPDS9_eq]
    exact Finset.mem_map_of_mem _ (by decide)
  have h8S : hive2Fin9Equiv (8, 2) ∈ (sixCPDS : Set Hive2Vertex) := by
    rw [Finset.mem_coe, ← map_sixCPDS9_eq]
    exact Finset.mem_map_of_mem _ (by decide)
  have h7adj : hive2Graph.Adj v (hive2Fin9Equiv (7, 2)) := (adj99_iff (2, 2) (7, 2)).mp (by decide)
  have h8adj : hive2Graph.Adj v (hive2Fin9Equiv (8, 2)) := (adj99_iff (2, 2) (8, 2)).mp (by decide)
  have hEq : hive2Fin9Equiv (7, 2) = hive2Fin9Equiv (8, 2) :=
    (hsuniq _ ⟨h7S, h7adj⟩).trans (hsuniq _ ⟨h8S, h8adj⟩).symm
  have h9 := hive2Fin9Equiv.injective hEq
  cases h9

/-- Component index of a vertex in `sixCPDS9`. -/
def sixCCompIdx9 (p : Fin 9 × Fin 9) : Fin 6 :=
  if (sixCCompList 0).elem p then 0 else if (sixCCompList 1).elem p then 1
  else if (sixCCompList 2).elem p then 2 else if (sixCCompList 3).elem p then 3
  else if (sixCCompList 4).elem p then 4 else 5

/-- Component index of a vertex in `sixCPDS`. -/
def sixCCompIdx (v : Hive2Vertex) : Fin 6 := sixCCompIdx9 (hive2Fin9Equiv.symm v)

/-- Representative vertex of each component `k : Fin 6` in `Fin 9 × Fin 9`. -/
def sixCRep9 : Fin 6 → Fin 9 × Fin 9
  | 0 => (0, 7) | 1 => (3, 0) | 2 => (2, 3) | 3 => (0, 5) | 4 => (7, 2) | 5 => (5, 0)

lemma sixCRep9_mem (k : Fin 6) : sixCRep9 k ∈ sixCPDS9 := by
  fin_cases k <;> simp [sixCRep9, sixCPDS9, sixCPDSList]

/-- Representative vertex of each component `k : Fin 6` in `sixCPDS`. -/
def sixCRep (k : Fin 6) : ↥(sixCPDS : Set Hive2Vertex) :=
  ⟨hive2Fin9Equiv (sixCRep9 k),
    map_sixCPDS9_eq ▸ Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (sixCRep9_mem k))⟩

private lemma sixCCompIdx9_adj_eq :
    ∀ u ∈ sixCPDSList, ∀ v ∈ sixCPDSList, adj99 u v = true → sixCCompIdx9 u = sixCCompIdx9 v := by
  have hchk : (sixCPDSList.all fun u ↦ sixCPDSList.all fun v ↦
      !adj99 u v || (sixCCompIdx9 u == sixCCompIdx9 v)) = true := by decide
  intro u hu v hv hadj
  simpa [hadj] using (List.all_eq_true.mp ((List.all_eq_true.mp hchk) u hu)) v hv

private lemma sixCCompIdx9_rep (k : Fin 6) : sixCCompIdx9 (sixCRep9 k) = k := by
  fin_cases k <;> decide

private lemma sixC_two_step_to_rep9 :
    ∀ u ∈ sixCPDSList, u = sixCRep9 (sixCCompIdx9 u) ∨
      adj99 u (sixCRep9 (sixCCompIdx9 u)) = true ∨
      ∃ w ∈ sixCPDSList, adj99 u w = true ∧ adj99 w (sixCRep9 (sixCCompIdx9 u)) = true := by
  have hchk : (sixCPDSList.all fun u ↦ let r := sixCRep9 (sixCCompIdx9 u)
      (u == r) || adj99 u r || sixCPDSList.any fun w ↦ adj99 u w && adj99 w r) = true := by decide
  intro u hu
  simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, or_assoc] using
    (List.all_eq_true.mp hchk) u hu

private lemma sixCCompIdx_adj_eq {u v : Hive2Vertex} (hu : u ∈ sixCPDS) (hv : v ∈ sixCPDS)
    (hadj : hive2Graph.Adj u v) : sixCCompIdx u = sixCCompIdx v := by
  obtain ⟨u', rfl⟩ := hive2Fin9Equiv.surjective u; obtain ⟨v', rfl⟩ := hive2Fin9Equiv.surjective v
  rw [← map_sixCPDS9_eq, Finset.mem_map] at hu hv
  obtain ⟨u'', hu'', hequ⟩ := hu; obtain ⟨v'', hv'', heqv⟩ := hv
  have huEq := hive2Fin9Equiv.injective hequ; have hvEq := hive2Fin9Equiv.injective heqv
  subst huEq; subst hvEq; simp only [sixCPDS9, List.mem_toFinset] at hu'' hv''
  simpa [sixCCompIdx] using sixCCompIdx9_adj_eq u'' hu'' v'' hv'' ((adj99_iff u'' v'').mpr hadj)

private lemma mem_sixCPDS_to_list {v : Hive2Vertex} (hv : v ∈ sixCPDS) :
    hive2Fin9Equiv.symm v ∈ sixCPDSList := by
  rw [← map_sixCPDS9_eq, Finset.mem_map] at hv; obtain ⟨p, hp, hpEq⟩ := hv
  have hEq : hive2Fin9Equiv.symm v = p := hive2Fin9Equiv.symm_apply_eq.mpr hpEq.symm
  rw [hEq]; exact List.mem_toFinset.mp hp

/-- Bijection between connected components of `hive2Graph[sixCPDS]` and `Fin 6`. -/
def sixCPDSConnectedComponentEquiv :
    (hive2Graph.induce (sixCPDS : Set Hive2Vertex)).ConnectedComponent ≃ Fin 6 where
  toFun := ConnectedComponent.lift (fun u ↦ sixCCompIdx u.1) fun u v p hp ↦ by
    clear hp; induction p with
    | nil => rfl | @cons x y z hxy q ih => exact (sixCCompIdx_adj_eq x.2 y.2 hxy).trans ih
  invFun k := (hive2Graph.induce (sixCPDS : Set Hive2Vertex)).connectedComponentMk (sixCRep k)
  left_inv C := by
    refine C.ind fun u ↦ ?_; simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
    rcases sixC_two_step_to_rep9 _ (mem_sixCPDS_to_list u.2) with h0 | h1 | ⟨w, hw, hxw, hwr⟩
    · rw [show sixCRep (sixCCompIdx u.1) = u from Subtype.ext (by
        change hive2Fin9Equiv (sixCRep9 (sixCCompIdx9 (hive2Fin9Equiv.symm u.1))) = u.1
        rw [← h0, hive2Fin9Equiv.apply_symm_apply])]
    · have hadj := (adj99_iff (hive2Fin9Equiv.symm u.1) (sixCRep9 (sixCCompIdx9 _))).mp h1
      rw [hive2Fin9Equiv.apply_symm_apply] at hadj; exact Adj.reachable hadj.symm
    · have hw_mem : hive2Fin9Equiv w ∈ (sixCPDS : Set Hive2Vertex) :=
        map_sixCPDS9_eq ▸ Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (List.mem_toFinset.mpr hw))
      have h1' : (hive2Graph.induce (sixCPDS : Set Hive2Vertex)).Adj
          (sixCRep (sixCCompIdx u.1)) ⟨hive2Fin9Equiv w, hw_mem⟩ := by
        change hive2Graph.Adj (hive2Fin9Equiv (sixCRep9 _)) (hive2Fin9Equiv w)
        rw [adj_comm]; exact (adj99_iff w (sixCRep9 _)).mp hwr
      have h2' : (hive2Graph.induce (sixCPDS : Set Hive2Vertex)).Adj
          ⟨hive2Fin9Equiv w, hw_mem⟩ u := by
        have hadj := (adj99_iff (hive2Fin9Equiv.symm u.1) w).mp hxw
        rw [hive2Fin9Equiv.apply_symm_apply] at hadj; exact hadj.symm
      exact (Adj.reachable h1').trans (Adj.reachable h2')
  right_inv k := by
    simp only [ConnectedComponent.lift_mk, sixCCompIdx, sixCRep, hive2Fin9Equiv.symm_apply_apply]
    exact sixCCompIdx9_rep k

/-- `hive2Graph[sixCPDS]` has `6` connected components. -/
theorem card_connectedComponent_sixCPDS :
    Nat.card (hive2Graph.induce (sixCPDS : Set Hive2Vertex)).ConnectedComponent = 6 := by
  simpa using Nat.card_congr sixCPDSConnectedComponentEquiv

/-- Support characterization for each connected component of `sixCPDS`. -/
theorem mem_sixCComp_iff_connectedComponent (k : Fin 6) (u : ↥(sixCPDS : Set Hive2Vertex)) :
    u ∈ (sixCPDSConnectedComponentEquiv.symm k).supp ↔ u.1 ∈ sixCComp k := by
  rw [ConnectedComponent.mem_supp_iff, ← sixCPDSConnectedComponentEquiv.apply_eq_iff_eq,
    sixCPDSConnectedComponentEquiv.apply_symm_apply k]
  change sixCCompIdx9 (hive2Fin9Equiv.symm u.1) = k ↔ u.1 ∈ sixCComp k
  have hmem : ∀ p ∈ sixCPDSList, (sixCCompIdx9 p = k ↔ p ∈ sixCCompList k) := by revert k; decide
  rw [hmem _ (mem_sixCPDS_to_list u.2), ← map_sixCComp9_eq k, Finset.mem_map]
  simp only [sixCComp9, List.mem_toFinset, Equiv.coe_toEmbedding]
  exact ⟨fun hp ↦ ⟨hive2Fin9Equiv.symm u.1, hp, hive2Fin9Equiv.apply_symm_apply u.1⟩,
    fun ⟨p, hp, hpEq⟩ ↦ by simpa [← hpEq] using hp⟩

/-- The underlying vertex set of the `k`-th connected component of `sixCPDS` equals `sixCComp k`. -/
theorem inducedCompVerts_sixCPDS_symm (k : Fin 6) :
    inducedCompVerts (G := hive2Graph) (sixCPDS : Set Hive2Vertex)
      (sixCPDSConnectedComponentEquiv.symm k) = (sixCComp k : Set Hive2Vertex) := by
  ext v
  rw [mem_inducedCompVerts]
  constructor
  · rintro ⟨hv, hC⟩
    have hmem : (⟨v, hv⟩ : ↥(sixCPDS : Set Hive2Vertex)) ∈
        (sixCPDSConnectedComponentEquiv.symm k).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hC
    exact (mem_sixCComp_iff_connectedComponent k ⟨v, hv⟩).mp hmem
  · intro hv
    have hsub : v ∈ (sixCPDS : Set Hive2Vertex) := by
      rw [Finset.mem_coe, ← map_sixCPDS9_eq, Finset.mem_map]
      rw [Finset.mem_coe, ← map_sixCComp9_eq k, Finset.mem_map] at hv
      obtain ⟨p, hp, hpEq⟩ := hv
      refine ⟨p, ?_, hpEq⟩
      have hsub9 : ∀ i : Fin 6, sixCComp9 i ⊆ sixCPDS9 := by decide
      exact hsub9 k hp
    have hmem := (mem_sixCComp_iff_connectedComponent k ⟨v, hsub⟩).mpr hv
    exact ⟨hsub, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hmem⟩

/-- Graph isomorphism from $Q_1^2$ (`hypercubeGraph 1`) onto a single edge `{u, v}` in
`hive2Graph`. -/
noncomputable def edgeIsoHypercubeOne (u v : Hive2Vertex) (S : Finset Hive2Vertex)
    (hS : S = {u, v}) (hne : u ≠ v) (hadj : hive2Graph.Adj u v) :
    SimpleGraph.hypercubeGraph 1 ≃g hive2Graph.induce (S : Set Hive2Vertex) where
  toFun b := ⟨if b 0 then v else u, by subst hS; cases hb : b 0 <;> simp⟩
  invFun w _ := decide (w.1 = v)
  left_inv b := funext fun i ↦ by rw [Fin.eq_zero i]; by_cases hb : b 0 <;> simp [hb, hne]
  right_inv w := Subtype.ext <| by
    rcases w with ⟨w, hw⟩; subst hS
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [hne]
  map_rel_iff' {b₁ b₂} := by
    have h₁ : ∀ x y : Fin 1 → Bool, (hypercubeGraph 1).Adj x y ↔ x 0 ≠ y 0 := fun x y ↦ by
      simp only [hypercubeGraph_adj, Fin.exists_fin_one, Fin.forall_fin_one]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h0 ↦ absurd rfl h0⟩⟩
    change hive2Graph.Adj (if b₁ 0 then v else u) (if b₂ 0 then v else u) ↔
      (hypercubeGraph 1).Adj b₁ b₂
    rw [h₁]; cases b₁ 0 <;> cases b₂ 0
    · exact iff_of_false (hive2Graph.loopless.irrefl _) (by decide)
    · exact iff_of_true hadj (by decide)
    · exact iff_of_true hadj.symm (by decide)
    · exact iff_of_false (hive2Graph.loopless.irrefl _) (by decide)

lemma sixCComp_pair_eq (k : Fin 6) (a b : Fin 9 × Fin 9) (hk : sixCCompList k = [a, b]) :
    sixCComp k = {hive2Fin9Equiv a, hive2Fin9Equiv b} := by
  rw [← map_sixCComp9_eq k]; simp [sixCComp9, hk]

/-- Graph isomorphism from $Q_1^2$ onto a $2$-vertex component `sixCComp k`. -/
noncomputable def sixCComp_pair_iso (k : Fin 6) (S : Finset Hive2Vertex)
    (a b : Fin 9 × Fin 9) (hk : sixCCompList k = [a, b]) (hS : S = sixCComp k)
    (hne : a ≠ b) (hadj : adj99 a b = true) :
    SimpleGraph.hypercubeGraph 1 ≃g hive2Graph.induce (S : Set Hive2Vertex) :=
  edgeIsoHypercubeOne (hive2Fin9Equiv a) (hive2Fin9Equiv b) S
    (hS.trans (sixCComp_pair_eq k a b hk))
    (fun h ↦ hne (hive2Fin9Equiv.injective h)) ((adj99_iff a b).mp hadj)

/-- Graph isomorphism $Q_1^2 \simeq_g [[\emptyset]][\text{sixCCompA}]$. -/
noncomputable def sixCCompAIso :
    SimpleGraph.hypercubeGraph 1 ≃g hive2Graph.induce (sixCCompA : Set Hive2Vertex) :=
  sixCComp_pair_iso 0 sixCCompA (0, 7) (0, 8) rfl rfl (by decide) (by decide)

/-- Graph isomorphism $Q_1^2 \simeq_g [[\emptyset]][\text{sixCCompB}]$. -/
noncomputable def sixCCompBIso :
    SimpleGraph.hypercubeGraph 1 ≃g hive2Graph.induce (sixCCompB : Set Hive2Vertex) :=
  sixCComp_pair_iso 1 sixCCompB (3, 0) (4, 0) rfl rfl (by decide) (by decide)

/-- Graph isomorphism $Q_1^2 \simeq_g [[\emptyset]][\text{sixCCompC}]$. -/
noncomputable def sixCCompCIso :
    SimpleGraph.hypercubeGraph 1 ≃g hive2Graph.induce (sixCCompC : Set Hive2Vertex) :=
  sixCComp_pair_iso 2 sixCCompC (2, 3) (2, 4) rfl rfl (by decide) (by decide)

/-- Graph isomorphism $Q_1^2 \simeq_g [[\emptyset]][\text{sixCCompD}]$. -/
noncomputable def sixCCompDIso :
    SimpleGraph.hypercubeGraph 1 ≃g hive2Graph.induce (sixCCompD : Set Hive2Vertex) :=
  sixCComp_pair_iso 3 sixCCompD (0, 5) (0, 6) rfl rfl (by decide) (by decide)

/-- Graph isomorphism $Q_2^2 \simeq_g [[\emptyset]][\text{sixCCompE}]$. -/
noncomputable def sixCCompEIso :
    SimpleGraph.hypercubeGraph 2 ≃g hive2Graph.induce (sixCCompE : Set Hive2Vertex) where
  toFun b := ⟨hive2Fin9Equiv (if b 0 then 8 else 7, if b 1 then 2 else 1), by
    change hive2Fin9Equiv _ ∈ (sixCComp 4 : Set Hive2Vertex)
    rw [← map_sixCComp9_eq 4, Finset.mem_coe, Finset.mem_map]
    exact ⟨_, by cases b 0 <;> cases b 1 <;> decide, rfl⟩⟩
  invFun u i :=
    let p := hive2Fin9Equiv.symm u.1
    if i = 0 then decide (p.1 = 8) else decide (p.2 = 2)
  left_inv b := funext fun i ↦ by
    fin_cases i <;> cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp [hb0, hb1]
  right_inv u := Subtype.ext <| by
    have hu : u.1 ∈ (sixCComp 4 : Set Hive2Vertex) := u.2
    rw [Finset.mem_coe, ← map_sixCComp9_eq 4, Finset.mem_map] at hu
    obtain ⟨p, hp, hpEq⟩ := hu
    have hdec : ∀ q ∈ sixCCompList 4, (if decide (q.1 = 8) then (8 : Fin 9) else 7,
      if decide (q.2 = 2) then (2 : Fin 9) else 1) = q := by decide
    change hive2Fin9Equiv (if decide ((hive2Fin9Equiv.symm u.1).1 = 8) then 8 else 7,
      if decide ((hive2Fin9Equiv.symm u.1).2 = 2) then 2 else 1) = u.1
    simp only [← hpEq, Equiv.coe_toEmbedding, hive2Fin9Equiv.symm_apply_apply]
    exact congrArg hive2Fin9Equiv (hdec p (List.mem_toFinset.mp hp))
  map_rel_iff' {b₁ b₂} := by
    change hive2Graph.Adj (hive2Fin9Equiv (if b₁ 0 then 8 else 7, if b₁ 1 then 2 else 1))
        (hive2Fin9Equiv (if b₂ 0 then 8 else 7, if b₂ 1 then 2 else 1)) ↔
      (hypercubeGraph 2).Adj b₁ b₂
    rw [← adj99_iff]
    have hfin2 : ∀ x y : Fin 2 → Bool, (hypercubeGraph 2).Adj x y ↔
        (x 0 ≠ y 0 ∧ x 1 = y 1) ∨ (x 1 ≠ y 1 ∧ x 0 = y 0) := fun x y ↦ by
      simp only [hypercubeGraph_adj, Fin.exists_fin_two, Fin.forall_fin_two]
      exact ⟨by rintro (⟨h0, -, h1⟩ | ⟨h1, h0, -⟩) <;> tauto,
        by rintro (⟨h0, h1⟩ | ⟨h1, h0⟩) <;> [exact Or.inl ⟨h0, by simp, fun _ ↦ h1⟩;
          exact Or.inr ⟨h1, fun _ ↦ h0, by simp⟩]⟩
    have h22 : ∀ a₁ a₂ b₁' b₂' : Bool,
        adj99 (if a₁ then 8 else 7, if b₁' then 2 else 1)
          (if a₂ then 8 else 7, if b₂' then 2 else 1) = true ↔
        ((a₁ ≠ a₂ ∧ b₁' = b₂') ∨ (b₁' ≠ b₂' ∧ a₁ = a₂)) := by decide
    rw [hfin2, h22]

/-- Graph isomorphism $(Q_1^3 \mathbin{\square} Q_1^2) \simeq_g [[\emptyset]][\text{sixCCompF}]$. -/
noncomputable def sixCCompFIso :
    (SimpleGraph.uniformHammingGraph 1 3 □ SimpleGraph.hypercubeGraph 1) ≃g
      hive2Graph.induce (sixCCompF : Set Hive2Vertex) where
  toFun p := ⟨hive2Fin9Equiv (if p.2 0 then 6 else 5, ⟨(p.1 0).1, by omega⟩), by
    change hive2Fin9Equiv _ ∈ (sixCComp 5 : Set Hive2Vertex)
    rw [← map_sixCComp9_eq 5, Finset.mem_coe, Finset.mem_map]
    have hmem : ∀ a : Fin 3, ∀ b : Bool,
        (if b then 6 else 5, ⟨a.1, by omega⟩) ∈ sixCComp9 5 := by decide
    exact ⟨_, hmem (p.1 0) (p.2 0), rfl⟩⟩
  invFun u :=
    let q := hive2Fin9Equiv.symm u.1
    (fun _ ↦ ⟨q.2.1 % 3, Nat.mod_lt _ (by decide)⟩, fun _ ↦ decide (q.1 = 6))
  left_inv := by
    rintro ⟨x, b⟩; ext i <;> rw [Fin.eq_zero i]
    · simp [Nat.mod_eq_of_lt (x 0).isLt]
    · cases hb : b 0 <;> simp [hb]
  right_inv u := Subtype.ext <| by
    have hu : u.1 ∈ (sixCComp 5 : Set Hive2Vertex) := u.2
    rw [Finset.mem_coe, ← map_sixCComp9_eq 5, Finset.mem_map] at hu
    obtain ⟨q, hq, hqEq⟩ := hu
    have hdec : ∀ p ∈ sixCCompList 5,
        (if decide (p.1 = 6) then (6 : Fin 9) else 5, ⟨p.2.1 % 3, by omega⟩) = p := by decide
    change hive2Fin9Equiv (if decide ((hive2Fin9Equiv.symm u.1).1 = 6) then 6 else 5,
      ⟨((hive2Fin9Equiv.symm u.1).2.1 % 3 : ℕ), by omega⟩) = u.1
    simp only [← hqEq, Equiv.coe_toEmbedding, hive2Fin9Equiv.symm_apply_apply]
    exact congrArg hive2Fin9Equiv (hdec q (List.mem_toFinset.mp hq))
  map_rel_iff' := by
    rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    change hive2Graph.Adj (hive2Fin9Equiv (if b₁ 0 then 6 else 5, ⟨(x₁ 0).1, by omega⟩))
        (hive2Fin9Equiv (if b₂ 0 then 6 else 5, ⟨(x₂ 0).1, by omega⟩)) ↔
      (uniformHammingGraph 1 3 □ hypercubeGraph 1).Adj (x₁, b₁) (x₂, b₂)
    rw [← adj99_iff]
    have hprod : ((uniformHammingGraph 1 3 □ hypercubeGraph 1).Adj (x₁, b₁) (x₂, b₂)) ↔
        (x₁ 0 ≠ x₂ 0 ∧ b₁ 0 = b₂ 0) ∨ (x₁ 0 = x₂ 0 ∧ b₁ 0 ≠ b₂ 0) := by
      simp only [boxProd_adj, uniformHammingGraph_adj, hypercubeGraph_adj,
        Fin.exists_fin_one, Fin.forall_fin_one, ne_eq, not_true_eq_false, IsEmpty.forall_iff,
        and_true, funext_iff]; tauto
    have h65 : ∀ a₁ a₂ : Fin 3, ∀ c₁ c₂ : Bool, adj99 (if c₁ then 6 else 5, ⟨a₁.1, by omega⟩)
        (if c₂ then 6 else 5, ⟨a₂.1, by omega⟩) = true ↔
        ((a₁ ≠ a₂ ∧ c₁ = c₂) ∨ (a₁ = a₂ ∧ c₁ ≠ c₂)) := by decide
    rw [hprod, h65]

/-- Boolean membership in the closed $1$-neighborhood of component `k` of `sixCPDS`. -/
def inClosedNbr99 (k : Fin 6) (y : Fin 9 × Fin 9) : Bool :=
  (sixCCompList k).elem y || (sixCCompList k).any (fun x ↦ adj99 x y)

/-- Finset of the closed $1$-neighborhood of component `k` of `sixCPDS` in `Fin 9 × Fin 9`. -/
def closedNbr99 (k : Fin 6) : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun y ↦ inClosedNbr99 k y = true

private lemma map_closedNbr99_eq (k : Fin 6) :
    (closedNbr99 k).map hive2Fin9Equiv.toEmbedding =
      hive2Graph.finsetClosedNeighborFinset (sixCComp k) := by
  ext v; obtain ⟨y, rfl⟩ := hive2Fin9Equiv.surjective v
  rw [Finset.mem_map, hive2Graph.mem_finsetClosedNeighborFinset, ← map_sixCComp9_eq k]
  simp only [closedNbr99, inClosedNbr99, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true,
    Equiv.coe_toEmbedding, Finset.mem_map, sixCComp9, List.mem_toFinset]
  constructor
  · rintro ⟨p, hp, hpEq⟩; obtain rfl := hive2Fin9Equiv.injective hpEq
    exact hp.elim (fun h ↦ Or.inl ⟨p, h, rfl⟩)
      fun ⟨x, hx, hadj⟩ ↦ Or.inr ⟨hive2Fin9Equiv x, ⟨x, hx, rfl⟩, (adj99_iff x p).mp hadj⟩
  · rintro (⟨x, hx, hxEq⟩ | ⟨_, ⟨x, hx, rfl⟩, hadj⟩)
    · obtain rfl := hive2Fin9Equiv.injective hxEq; exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨y, Or.inr ⟨x, hx, (adj99_iff x y).mpr hadj⟩, rfl⟩

/-- Exact cardinalities (`11, 11, 11, 11, 16, 21`) of the $6$ closed $1$-neighborhoods of the
components of `sixCPDS`. -/
theorem card_closedNeighbor_sixCComp :
    (hive2Graph.finsetClosedNeighborFinset (sixCComp 0)).card = 11 ∧
      (hive2Graph.finsetClosedNeighborFinset (sixCComp 1)).card = 11 ∧
      (hive2Graph.finsetClosedNeighborFinset (sixCComp 2)).card = 11 ∧
      (hive2Graph.finsetClosedNeighborFinset (sixCComp 3)).card = 11 ∧
      (hive2Graph.finsetClosedNeighborFinset (sixCComp 4)).card = 16 ∧
      (hive2Graph.finsetClosedNeighborFinset (sixCComp 5)).card = 21 := by
  simp only [← map_closedNbr99_eq, Finset.card_map]; decide

/-- The closed $1$-neighborhoods of the $6$ components of `sixCPDS` partition $V([[\emptyset]])$. -/
theorem pairwiseDisjoint_and_biUnion_closedNeighbor_sixCComp :
    ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
        (fun k ↦ hive2Graph.finsetClosedNeighborFinset (sixCComp k)) ∧
      Finset.univ.biUnion (fun k : Fin 6 ↦ hive2Graph.finsetClosedNeighborFinset (sixCComp k)) =
        Finset.univ := by
  refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
  · dsimp only [Function.onFun]
    rw [← map_closedNbr99_eq i, ← map_closedNbr99_eq j, Finset.disjoint_left]
    intro v hvi hvj; simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hvi hvj
    obtain ⟨p, hp, hpEq⟩ := hvi; obtain ⟨q, hq, hqp⟩ := hvj
    obtain rfl := hive2Fin9Equiv.injective (hqp.trans hpEq.symm)
    have hdisj : ((List.finRange 6).all fun a ↦ (List.finRange 6).all fun b ↦
        (a == b) || (List.finRange 9).all fun x ↦ (List.finRange 9).all fun y ↦
          !(inClosedNbr99 a (x, y) && inClosedNbr99 b (x, y))) = true := by decide
    have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hdisj) i (List.mem_finRange i)))
      j (List.mem_finRange j)
    rw [beq_false_of_ne hij, Bool.false_or] at h1
    have h2 := (List.all_eq_true.mp ((List.all_eq_true.mp h1) q.1 (List.mem_finRange q.1)))
      q.2 (List.mem_finRange q.2)
    simp only [closedNbr99, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rw [hp, hq] at h2; simp at h2
  · have hcov : ((List.finRange 9).all fun x ↦ (List.finRange 9).all fun y ↦
        (List.finRange 6).any fun k ↦ inClosedNbr99 k (x, y)) = true := by decide
    ext v; obtain ⟨⟨x, y⟩, rfl⟩ := hive2Fin9Equiv.surjective v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp
      ((List.all_eq_true.mp ((List.all_eq_true.mp hcov) x (List.mem_finRange x)))
        y (List.mem_finRange y))
    exact ⟨k, map_closedNbr99_eq k ▸ Finset.mem_map.mpr
      ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩⟩

/-- The $2$-hive $[[\emptyset]] \subset \Gamma_2$ admits an $18$-vertex non-isolated PDS $S$
(not an ordinary PDS) whose $6$ connected components consist of four copies of $Q_1^2$, one copy
of $Q_2^2$, and one copy of $Q_1^3 \square Q_1^2$, and whose closed $1$-neighborhoods of sizes
`11, 11, 11, 11, 16, 21` partition all `81` vertices of $[[\emptyset]]$. -/
theorem sixC :
    ∃ (S : Finset Hive2Vertex)
      (e : (hive2Graph.induce (S : Set Hive2Vertex)).ConnectedComponent ≃ Fin 6),
      IsNonIsolatedPDS hive2Graph (S : Set Hive2Vertex) ∧
      ¬ IsPDS hive2Graph (S : Set Hive2Vertex) ∧
      (∀ k : Fin 4, Nonempty (SimpleGraph.hypercubeGraph 1 ≃g
        hive2Graph.induce (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex)
          (e.symm (Fin.castLE (by decide) k))))) ∧
      Nonempty (SimpleGraph.hypercubeGraph 2 ≃g
        hive2Graph.induce (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex)
          (e.symm 4))) ∧
      Nonempty ((SimpleGraph.uniformHammingGraph 1 3 □ SimpleGraph.hypercubeGraph 1) ≃g
        hive2Graph.induce (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex)
          (e.symm 5))) ∧
      (Set.univ : Set (hive2Graph.induce (S : Set Hive2Vertex)).ConnectedComponent).PairwiseDisjoint
        (fun C ↦ hive2Graph.setClosedNeighborSet
          (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex) C)) ∧
      (⋃ C : (hive2Graph.induce (S : Set Hive2Vertex)).ConnectedComponent,
        hive2Graph.setClosedNeighborSet
          (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex) C)) = Set.univ ∧
      (∀ k : Fin 4, Nat.card (hive2Graph.setClosedNeighborSet
        (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex)
          (e.symm (Fin.castLE (by decide) k)))) = 11) ∧
      Nat.card (hive2Graph.setClosedNeighborSet
        (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex) (e.symm 4))) = 16 ∧
      Nat.card (hive2Graph.setClosedNeighborSet
        (inducedCompVerts (G := hive2Graph) (S : Set Hive2Vertex) (e.symm 5))) = 21 := by
  refine ⟨sixCPDS, sixCPDSConnectedComponentEquiv, isNonIsolatedPDS_sixCPDS, not_isPDS_sixCPDS,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [inducedCompVerts_sixCPDS_symm]
    fin_cases k <;> [exact ⟨sixCCompAIso⟩; exact ⟨sixCCompBIso⟩;
      exact ⟨sixCCompCIso⟩; exact ⟨sixCCompDIso⟩]
  · rw [inducedCompVerts_sixCPDS_symm 4]; exact ⟨sixCCompEIso⟩
  · rw [inducedCompVerts_sixCPDS_symm 5]; exact ⟨sixCCompFIso⟩
  · intro C₁ _ C₂ _ hne
    have hdisj := pairwiseDisjoint_and_biUnion_closedNeighbor_sixCComp.1
    let k₁ := sixCPDSConnectedComponentEquiv C₁
    let k₂ := sixCPDSConnectedComponentEquiv C₂
    have hkne : k₁ ≠ k₂ := fun h ↦ hne (sixCPDSConnectedComponentEquiv.injective h)
    have hd := hdisj (Finset.mem_univ k₁) (Finset.mem_univ k₂) hkne
    have hC₁ : inducedCompVerts (G := hive2Graph) (sixCPDS : Set Hive2Vertex) C₁ =
        (sixCComp k₁ : Set Hive2Vertex) := by
      simpa [k₁] using inducedCompVerts_sixCPDS_symm k₁
    have hC₂ : inducedCompVerts (G := hive2Graph) (sixCPDS : Set Hive2Vertex) C₂ =
        (sixCComp k₂ : Set Hive2Vertex) := by
      simpa [k₂] using inducedCompVerts_sixCPDS_symm k₂
    rw [Function.onFun, hC₁, hC₂, ← hive2Graph.coe_finsetClosedNeighborFinset,
      ← hive2Graph.coe_finsetClosedNeighborFinset]
    exact Finset.disjoint_coe.mpr hd
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hv : v ∈ Finset.univ.biUnion
        (fun k : Fin 6 ↦ hive2Graph.finsetClosedNeighborFinset (sixCComp k)) := by
      rw [pairwiseDisjoint_and_biUnion_closedNeighbor_sixCComp.2]
      exact Finset.mem_univ v
    obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hv
    refine ⟨sixCPDSConnectedComponentEquiv.symm k, ?_⟩
    rw [inducedCompVerts_sixCPDS_symm k, ← hive2Graph.coe_finsetClosedNeighborFinset]
    exact Finset.mem_coe.mpr hvk
  · intro k
    rw [inducedCompVerts_sixCPDS_symm, ← hive2Graph.coe_finsetClosedNeighborFinset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hc := card_closedNeighbor_sixCComp
    fin_cases k <;> simp [hc]
  · rw [inducedCompVerts_sixCPDS_symm 4, ← hive2Graph.coe_finsetClosedNeighborFinset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_closedNeighbor_sixCComp.2.2.2.2.1
  · rw [inducedCompVerts_sixCPDS_symm 5, ← hive2Graph.coe_finsetClosedNeighborFinset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_closedNeighbor_sixCComp.2.2.2.2.2

/-- Existence predicate for non-isolated PDSs in $\Gamma_n$ ($n \ge 2$) whose preimage along every
axis-pair sublattice embedding $\Lambda_n \hookrightarrow \Gamma_n$ is a lattice $1$-PTMC. -/
def NonIsolatedPDSGammaProblem : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ S : Set (Fin n → TriVertex),
      IsNonIsolatedPDS (ternaryCompoundGraph n) S ∧
      ∀ (a b : Fin n → Fin 3) (hab : ∀ i, a i ≠ b i),
        ∃ H : Set (Fin n → ℤ),
          IsLatticeTPTMC n 1 H (latticeEmbeddingTernaryCompoundOfAxes n a b hab ⁻¹' S)

lemma nonIsolatedPDSGammaProblem_def :
    NonIsolatedPDSGammaProblem =
      (∀ n : ℕ, 2 ≤ n →
        ∃ S : Set (Fin n → TriVertex),
          IsNonIsolatedPDS (ternaryCompoundGraph n) S ∧
          ∀ (a b : Fin n → Fin 3) (hab : ∀ i, a i ≠ b i),
            ∃ H : Set (Fin n → ℤ),
              IsLatticeTPTMC n 1 H (latticeEmbeddingTernaryCompoundOfAxes n a b hab ⁻¹' S)) := rfl

end NonIsolatedPDSAndSixC

end Papers.arxiv_2107_13615
