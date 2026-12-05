module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Jen Cheng, Louis Kao, Chih-Wen Weng,
   "Sharp bounds of the $A_\alpha$-spectral radii of mixed trees", arXiv:2112.01721,
   https://arxiv.org/abs/2112.01721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2112_01721.GraphPoset
public import Papers.arxiv_2112_01721.TreePoset

import PaperLib.LinearAlgebra.Matrix.NonnegEquitable
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# The Mixed-Tree Poset $\mathcal{T}(n, m)$ and Characteristic Polynomial Factorization

This module bridges the mixed-tree Kelmans poset $\mathcal{T}(n, m)$ to the mixed-graph poset
$\mathcal{G}(n, m)$ and proves the digon-component characteristic polynomial factorization for
$A_\alpha(T)$ (Section 5 of Yen-Jen Cheng, Louis Kao, and Chih-Wen Weng, *Sharp bounds of the
$A_\alpha$-spectral radii of mixed trees*, `arXiv:2112.01721`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Bridge from $\mathcal{T}(n, m)$ to $\mathcal{G}(n, m)$:
  `TreeKelmansStep.toKelmansStep`, `TreeKelmansLe.toKelmansLe`,
  `aAlphaRadius_le_of_treeKelmansLe`, `treeKelmansLe_congr_iso`, `MixedTreeOfSize`,
  `mixedTreeIsoSetoid`, `TreeClass`, `mkTreeClass`, `mkTreeClass_eq_iff`, `treeClassLe`,
  `instPartialOrderTreeClass`, `mkTreeClass_le_iff`, `treeClassToGraphClass`,
  `treeClassToGraphClass_injective`, `treeClassToGraphClass_mono`, `isMax_mkTreeClass_iff`.
* Digon-component factorization of $\mathrm{char}(A_\alpha(T))$:
  `charpoly_aAlphaMatrix_eq_prod_digon_components`,
  `charpoly_aAlphaMatrix_of_mixedSize_eq_pred`,
  `aAlphaRadius_of_mixedSize_eq_pred`.

## Source correspondence

Corresponds to Section `\label{s2.7}` (poset bridge) and Section `\label{s3}` of
`2021_12_3_mixed_tree_spectral-radius.tex` (`arXiv:2112.01721`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_01721

open scoped Matrix BigOperators Polynomial
open Finset

/-! ### 1. Bridge from $\mathcal{T}(n, m)$ to $\mathcal{G}(n, m)$ and poset structure -/

section TreePosetBridge

variable {V : Type*}

/-- Every admissible tree Kelmans step is a mixed-graph Kelmans step. -/
theorem TreeKelmansStep.toKelmansStep [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (h : TreeKelmansStep T₁ T₂) : KelmansStep T₁ T₂ := by
  rw [treeKelmansStep_def] at h
  rw [kelmansStep_def]
  obtain ⟨_, a, b, hadm, hiso⟩ := h
  exact ⟨a, b, hadm.noArcBetween, hiso⟩

/-- The tree Kelmans order implies the mixed-graph Kelmans order. -/
theorem TreeKelmansLe.toKelmansLe [DecidableEq V] {T₁ T₂ : MixedGraph V}
    (h : TreeKelmansLe T₁ T₂) : KelmansLe T₁ T₂ := by
  rw [treeKelmansLe_def] at h
  rw [kelmansLe_def]
  rcases h.2 with hiso | htr
  · exact Or.inl hiso
  · refine Or.inr ?_
    clear h
    induction htr with
    | single hs => exact Relation.TransGen.single hs.toKelmansStep
    | tail _ hs ih => exact Relation.TransGen.tail ih hs.toKelmansStep

/-- For $\alpha \in [0, 1]$, $\rho_\alpha$ is monotone along the mixed-tree Kelmans order. -/
theorem aAlphaRadius_le_of_treeKelmansLe [Fintype V] [DecidableEq V]
    {T₁ T₂ : MixedGraph V} [DecidableRel T₁.digon.Adj] [DecidableRel T₁.arc]
    [DecidableRel T₂.digon.Adj] [DecidableRel T₂.arc]
    (h : TreeKelmansLe T₁ T₂) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius T₁ α ≤ aAlphaRadius T₂ α :=
  aAlphaRadius_le_of_kelmansLe h.toKelmansLe hα0 hα1

/-- `TreeKelmansLe` is invariant under mixed-graph isomorphism on finite vertex types. -/
theorem treeKelmansLe_congr_iso [Finite V] [DecidableEq V]
    {T₁ T₂ S₁ S₂ : MixedGraph V} (h₁ : Nonempty (T₁.Iso S₁)) (h₂ : Nonempty (T₂.Iso S₂)) :
    TreeKelmansLe T₁ T₂ ↔ TreeKelmansLe S₁ S₂ := by
  obtain ⟨φ₁⟩ := h₁
  obtain ⟨φ₂⟩ := h₂
  have htree : ∀ {X Y : MixedGraph V}, X.Iso Y → (IsMixedTree X ↔ IsMixedTree Y) := by
    intro X Y φ
    rw [isMixedTree_iff, isMixedTree_iff]
    exact φ.toUnderlyingGraphIso.isTree_iff
  have hfwd : ∀ {X₁ X₂ Y₁ Y₂ : MixedGraph V},
      X₁.Iso Y₁ → X₂.Iso Y₂ → TreeKelmansLe X₁ X₂ → TreeKelmansLe Y₁ Y₂ := by
    intro X₁ X₂ Y₁ Y₂ ψ₁ ψ₂ hle
    have hX₁ : IsMixedTree X₁ := hle.isMixedTree_left
    have hY₁ : IsMixedTree Y₁ := (htree ψ₁).mp hX₁
    have hX₂ : IsMixedTree X₂ := hle.isMixedTree_right
    have hY₁X₁ : TreeKelmansLe Y₁ X₁ := (treeKelmansLe_def Y₁ X₁).mpr ⟨hY₁, Or.inl ⟨ψ₁.symm⟩⟩
    have hX₂Y₂ : TreeKelmansLe X₂ Y₂ := (treeKelmansLe_def X₂ Y₂).mpr ⟨hX₂, Or.inl ⟨ψ₂⟩⟩
    exact treeKelmansLe_trans (treeKelmansLe_trans hY₁X₁ hle) hX₂Y₂
  exact ⟨hfwd φ₁ φ₂, hfwd φ₁.symm φ₂.symm⟩

/-- Mixed trees on `Fin n` of size `m`. -/
@[expose]
def MixedTreeOfSize (n m : ℕ) : Type :=
  { T : MixedGraph (Fin n) //
    IsMixedTree T ∧
    @mixedSize (Fin n) _ T (Classical.decRel _) (Classical.decRel _) = m }

/-- Isomorphism equivalence relation on mixed trees of order `n` and size `m`. -/
@[expose]
def mixedTreeIsoSetoid (n m : ℕ) : Setoid (MixedTreeOfSize n m) where
  r T₁ T₂ := Nonempty (T₁.1.Iso T₂.1)
  iseqv :=
    ⟨fun T ↦ ⟨MixedGraph.Iso.refl T.1⟩,
     fun ⟨φ⟩ ↦ ⟨φ.symm⟩,
     fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- The set $\mathcal{T}(n, m)$ of isomorphism classes of mixed trees of order $n$ and size $m$. -/
@[expose]
def TreeClass (n m : ℕ) : Type :=
  Quotient (mixedTreeIsoSetoid n m)

/-- Construct the isomorphism class `[T] ∈ TreeClass n m` of a mixed tree `T` on `Fin n` of
size `m` (independent of the `DecidableRel` instances on `T`). -/
def mkTreeClass {n m : ℕ} (T : MixedGraph (Fin n))
    [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hT : IsMixedTree T) (hm : mixedSize T = m) : TreeClass n m :=
  Quotient.mk (mixedTreeIsoSetoid n m)
    ⟨T, hT, (@mixedSize_eq_of_iso (Fin n) _ (Fin n) _ T T _ _
      (Classical.decRel _) (Classical.decRel _) (MixedGraph.Iso.refl T)).trans hm⟩

/-- Two mixed trees of order `n` and size `m` represent the same element of `TreeClass n m`
iff they are isomorphic. -/
theorem mkTreeClass_eq_iff {n m : ℕ}
    (T₁ T₂ : MixedGraph (Fin n))
    [DecidableRel T₁.digon.Adj] [DecidableRel T₁.arc]
    [DecidableRel T₂.digon.Adj] [DecidableRel T₂.arc]
    (hT₁ : IsMixedTree T₁) (hm₁ : mixedSize T₁ = m)
    (hT₂ : IsMixedTree T₂) (hm₂ : mixedSize T₂ = m) :
    mkTreeClass T₁ hT₁ hm₁ = mkTreeClass T₂ hT₂ hm₂ ↔ Nonempty (T₁.Iso T₂) :=
  Quotient.eq (r := mixedTreeIsoSetoid n m)

/-- The tree Kelmans partial order relation on $\mathcal{T}(n, m)$. -/
@[expose]
def treeClassLe {n m : ℕ} : TreeClass n m → TreeClass n m → Prop :=
  Quotient.lift₂ (fun T₁ T₂ : MixedTreeOfSize n m ↦ TreeKelmansLe T₁.1 T₂.1) fun _ _ _ _ h₁ h₂ ↦
    propext (treeKelmansLe_congr_iso h₁ h₂)

/-- Definitional expansion of `treeClassLe`. -/
theorem treeClassLe_def {n m : ℕ} :
    (treeClassLe (n := n) (m := m)) =
      Quotient.lift₂ (fun T₁ T₂ : MixedTreeOfSize n m ↦ TreeKelmansLe T₁.1 T₂.1)
        fun _ _ _ _ h₁ h₂ ↦ propext (treeKelmansLe_congr_iso h₁ h₂) :=
  rfl

/-- The admissible tree Kelmans relation makes $\mathcal{T}(n, m)$ a partially ordered set. -/
scoped instance instPartialOrderTreeClass (n m : ℕ) : PartialOrder (TreeClass n m) where
  le := treeClassLe
  le_refl x := Quotient.inductionOn x fun T ↦ treeKelmansLe_refl T.2.1
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ treeKelmansLe_trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦
    Quotient.sound (treeKelmansLe_antisymm h₁ h₂)

/-- Characterization of `≤` on `TreeClass n m` in terms of `TreeKelmansLe`. -/
@[simp]
theorem mkTreeClass_le_iff {n m : ℕ}
    (T₁ T₂ : MixedGraph (Fin n))
    [DecidableRel T₁.digon.Adj] [DecidableRel T₁.arc]
    [DecidableRel T₂.digon.Adj] [DecidableRel T₂.arc]
    (hT₁ : IsMixedTree T₁) (hm₁ : mixedSize T₁ = m)
    (hT₂ : IsMixedTree T₂) (hm₂ : mixedSize T₂ = m) :
    mkTreeClass T₁ hT₁ hm₁ ≤ mkTreeClass T₂ hT₂ hm₂ ↔ TreeKelmansLe T₁ T₂ :=
  Iff.rfl

/-- Canonical inclusion $\mathcal{T}(n, m) \to \mathcal{G}(n, m)$. -/
def treeClassToGraphClass {n m : ℕ} : TreeClass n m → GraphClass n m :=
  Quotient.lift (fun T : MixedTreeOfSize n m ↦ Quotient.mk (mixedGraphIsoSetoid n m) ⟨T.1, T.2.2⟩)
    fun _ _ h ↦ Quotient.sound h

/-- The inclusion $\mathcal{T}(n, m) \to \mathcal{G}(n, m)$ is injective. -/
theorem treeClassToGraphClass_injective {n m : ℕ} :
    Function.Injective (treeClassToGraphClass (n := n) (m := m)) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun T₁ T₂ h ↦ ?_) hxy
  have hrel : Nonempty (T₁.1.Iso T₂.1) :=
    Quotient.exact (s := mixedGraphIsoSetoid n m) h
  exact Quotient.sound hrel

/-- The inclusion $\mathcal{T}(n, m) \to \mathcal{G}(n, m)$ is order-preserving. -/
theorem treeClassToGraphClass_mono {n m : ℕ} {x y : TreeClass n m} (hxy : x ≤ y) :
    treeClassToGraphClass x ≤ treeClassToGraphClass y := by
  refine Quotient.inductionOn₂ x y (fun T₁ T₂ h ↦ ?_) hxy
  exact h.toKelmansLe

/-- Maximality in the poset $(\mathcal{T}(n, m), \le)$ agrees with `IsMaximalMixedTree`. -/
theorem isMax_mkTreeClass_iff {n m : ℕ}
    (T : MixedGraph (Fin n)) [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hT : IsMixedTree T) (hm : mixedSize T = m) :
    IsMax (mkTreeClass T hT hm) ↔ IsMaximalMixedTree T := by
  rw [isMaximalMixedTree_iff_forall_treeKelmansLe hT]
  constructor
  · intro hmax T' hle
    let _ : DecidableRel T'.digon.Adj := Classical.decRel _
    let _ : DecidableRel T'.arc := Classical.decRel _
    have hm' : mixedSize T' = m := by
      have h1 := hle.mixedSize_eq
      have h2 : @mixedSize (Fin n) _ T (Classical.decRel _) (Classical.decRel _) = mixedSize T :=
        (@mixedSize_eq_of_iso (Fin n) _ (Fin n) _ T T _ _
          (Classical.decRel _) (Classical.decRel _) (MixedGraph.Iso.refl T))
      omega
    have hle_cls : mkTreeClass T hT hm ≤ mkTreeClass T' hle.isMixedTree_right hm' := hle
    have hge_cls : mkTreeClass T' hle.isMixedTree_right hm' ≤ mkTreeClass T hT hm :=
      hmax hle_cls
    exact treeKelmansLe_antisymm hle hge_cls
  · intro hmax y hy
    refine Quotient.inductionOn y (fun S hle ↦ ?_) hy
    have hiso : Nonempty (T.Iso S.1) := hmax S.1 hle
    obtain ⟨φ⟩ := hiso
    exact (treeKelmansLe_def S.1 T).mpr ⟨S.2.1, Or.inl ⟨φ.symm⟩⟩

end TreePosetBridge

/-! ### 2. Characteristic polynomial factorization over digon components -/

section DigonCharpoly

variable {V : Type*}

/-- Induced mixed graph on a subtype `S : Set V`. -/
private def induceMixed (T : MixedGraph V) (S : Set V) : MixedGraph S where
  digon := T.digon.induce S
  arc u v := T.arc u.1 v.1
  arc_asymm _ _ h1 h2 := T.arc_asymm h1 h2
  disjoint_digon_arc _ _ h1 h2 := T.disjoint_digon_arc h1 h2

private theorem induceMixed_underlyingGraph (T : MixedGraph V) (S : Set V) :
    (induceMixed T S).underlyingGraph = T.underlyingGraph.induce S := by
  ext u v
  simp [MixedGraph.underlyingGraph_adj, induceMixed]

private theorem induceMixed_toDigraph_adj (T : MixedGraph V) (S : Set V) (u v : S) :
    (induceMixed T S).toDigraph.Adj u v ↔ T.toDigraph.Adj u.1 v.1 := by
  simp [MixedGraph.toDigraph_adj, induceMixed]

private theorem matrix_charpoly_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (M.submatrix e e).charpoly = M.charpoly := by
  have hre : M.submatrix e e = M.reindex e.symm e.symm := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [hre, Matrix.charpoly_reindex]

private theorem charpoly_submatrix_sum_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (P : ι → Prop) [DecidablePred P]
    (hzero : ∀ u v : ι, ¬ P u → P v → M u v = 0) :
    M.charpoly =
      (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val).charpoly *
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) Subtype.val).charpoly := by
  let e : {x // P x} ⊕ {x // ¬ P x} ≃ ι := Equiv.sumCompl P
  rw [← matrix_charpoly_submatrix_equiv M e]
  have hblk : M.submatrix e e =
      Matrix.fromBlocks
        (M.submatrix (Subtype.val : {x // P x} → ι) Subtype.val)
        (M.submatrix (Subtype.val : {x // P x} → ι) (Subtype.val : {x // ¬ P x} → ι))
        0
        (M.submatrix (Subtype.val : {x // ¬ P x} → ι) Subtype.val) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · rfl
    · rfl
    · simp [e, hzero x.1 y.1 x.2 y.2]
    · rfl
  rw [hblk, charpoly_fromBlocks_upper]

private theorem walk_in_subset_of_no_cross {G : SimpleGraph V} {S : Set V}
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) {u v : V} (p : G.Walk u v) (hu : u ∈ S) :
    (∀ w ∈ p.support, w ∈ S) ∧ v ∈ S := by
  induction p with
  | nil =>
    refine ⟨fun w hw ↦ ?_, hu⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | @cons a b c hab p ih =>
    have hb : b ∈ S := by
      by_contra hnb
      exact hno a hu b hnb hab
    obtain ⟨hsupp, hc⟩ := ih hb
    refine ⟨fun w hw ↦ ?_, hc⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact hsupp w hw

private theorem walk_in_compl_of_no_cross {G : SimpleGraph V} {S : Set V}
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) {u v : V} (p : G.Walk u v) (hu : u ∉ S) :
    (∀ w ∈ p.support, w ∉ S) ∧ v ∉ S :=
  walk_in_subset_of_no_cross (S := Sᶜ)
    (fun a ha b hb hadj ↦ hno b (by simpa using hb) a ha hadj.symm) p hu

private theorem reachable_induce_of_support {G : SimpleGraph V} {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p ih =>
    have hb : b ∈ S := hp b (by simp)
    have htail : ∀ w ∈ p.support, w ∈ S := fun w hw ↦ hp w (by simp [hw])
    exact (SimpleGraph.Adj.reachable (G := G.induce S) (u := ⟨a, hu⟩) (v := ⟨b, hb⟩) hab).trans
      (ih hb hv htail)

private theorem exists_split_of_arc {T : MixedGraph V} (hT : IsMixedTree T)
    {i j : V} (hij : T.arc i j) :
    ∃ S : Set V,
      i ∈ S ∧ j ∉ S ∧
      (∀ u ∈ S, ∀ v ∉ S, ¬ T.digon.Adj u v) ∧
      (∀ u ∈ S, ∀ v ∉ S, ¬ T.toDigraph.Adj v u) ∧
      IsMixedTree (induceMixed T S) ∧
      IsMixedTree (induceMixed T Sᶜ) := by
  classical
  have hTree : T.underlyingGraph.IsTree := (isMixedTree_iff T).mp hT
  let G := T.underlyingGraph
  let G' := G.deleteEdges {s(i, j)}
  let S : Set V := {v : V | G'.Reachable i v}
  have hij_adj : G.Adj i j := Or.inr (Or.inl hij)
  have hbridge : G.IsBridge s(i, j) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hij_adj
  have hiS : i ∈ S := SimpleGraph.Reachable.refl i
  have hjS : j ∉ S := SimpleGraph.isBridge_iff.mp hbridge
  have hcross_eq : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → u = i ∧ v = j := by
    intro u hu v hv huv
    have hsym : s(u, v) = s(i, j) := by
      by_contra hne
      have hadj' : G'.Adj u v := ⟨huv, fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem.1)⟩
      exact hv (hu.trans hadj'.reachable)
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hv hiS).elim
  have hno_digon : ∀ u ∈ S, ∀ v ∉ S, ¬ T.digon.Adj u v := by
    intro u hu v hv hdig
    obtain ⟨rfl, rfl⟩ := hcross_eq u hu v hv (Or.inl hdig)
    exact T.disjoint_digon_arc hdig hij
  have hno_back : ∀ u ∈ S, ∀ v ∉ S, ¬ T.toDigraph.Adj v u := by
    intro u hu v hv hdir
    have huv : G.Adj u v := by
      rw [MixedGraph.toDigraph_adj] at hdir
      rcases hdir with hdig | harc
      · exact Or.inl hdig.symm
      · exact Or.inr (Or.inr harc)
    obtain ⟨rfl, rfl⟩ := hcross_eq u hu v hv huv
    rw [MixedGraph.toDigraph_adj] at hdir
    rcases hdir with hdig | harc
    · exact T.disjoint_digon_arc hdig.symm hij
    · exact T.arc_asymm hij harc
  have hneS : Nonempty ↥S := ⟨⟨i, hiS⟩⟩
  have hneSc : Nonempty ↥Sᶜ := ⟨⟨j, hjS⟩⟩
  have hconn1 : (G.induce S).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hfromi : ∀ w : ↥S, (G.induce S).Reachable ⟨i, hiS⟩ w := by
      intro w
      obtain ⟨p⟩ := w.2
      refine reachable_induce_of_support hiS w.2
        (p.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le _))) ?_
      intro x hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (p.takeUntil y hy).reachable
    exact (hfromi u).symm.trans (hfromi v)
  have hconn2 : (G.induce Sᶜ).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hwalk_compl : ∀ {a b : V} (q : G.Walk a b),
        b ∉ S → j ∉ q.support → ∀ x ∈ q.support, x ∉ S := by
      intro a b q hb hnj
      induction q with
      | nil =>
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hb
      | @cons a b c hab q' ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnj
        have hq' := ih hb hnj.2
        have hbS : b ∉ S := hq' b (SimpleGraph.Walk.start_mem_support q')
        have haS : a ∉ S := fun ha ↦
          hnj.2 ((hcross_eq a ha b hbS hab).2 ▸ SimpleGraph.Walk.start_mem_support q')
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact haS
        · exact hq' x hx'
    have hstay_aux : ∀ {v : V} (p : G.Walk j v),
        p.IsPath → v ∉ S → ∀ x ∈ p.support, x ∉ S := by
      intro v p hp hv
      cases p with
      | nil =>
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hjS
      | @cons _ b _ hjb p' =>
        have hnodup := hp.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hjS
        · exact hwalk_compl p' hv hnodup.1 x hx'
    have hfromj : ∀ w : ↥Sᶜ, (G.induce Sᶜ).Reachable ⟨j, hjS⟩ w := by
      intro w
      obtain ⟨p, hp, _⟩ := hTree.existsUnique_path j w.1
      exact reachable_induce_of_support hjS w.2 p (hstay_aux p hp w.2)
    exact (hfromj u).symm.trans (hfromj v)
  refine ⟨S, hiS, hjS, hno_digon, hno_back, ?_, ?_⟩
  · rw [isMixedTree_iff, induceMixed_underlyingGraph]
    exact ⟨hconn1, hTree.isAcyclic.induce S⟩
  · rw [isMixedTree_iff, induceMixed_underlyingGraph]
    exact ⟨hconn2, hTree.isAcyclic.induce Sᶜ⟩

private theorem digon_components_split_prod [DecidableEq V]
    (T : MixedGraph V) (S : Set V)
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ T.digon.Adj u v) (M : Matrix V V ℝ)
    [Fintype T.digon.ConnectedComponent]
    [∀ c : T.digon.ConnectedComponent, Fintype c.supp]
    [Fintype (induceMixed T S).digon.ConnectedComponent]
    [∀ c : (induceMixed T S).digon.ConnectedComponent, Fintype c.supp]
    [Fintype (induceMixed T Sᶜ).digon.ConnectedComponent]
    [∀ c : (induceMixed T Sᶜ).digon.ConnectedComponent, Fintype c.supp] :
    (∏ c : T.digon.ConnectedComponent,
        (M.submatrix (Subtype.val : c.supp → V) Subtype.val).charpoly) =
      (∏ c : (induceMixed T S).digon.ConnectedComponent,
        ((M.submatrix (Subtype.val : ↥S → V) Subtype.val).submatrix
          (Subtype.val : c.supp → ↥S) Subtype.val).charpoly) *
      (∏ c : (induceMixed T Sᶜ).digon.ConnectedComponent,
        ((M.submatrix (Subtype.val : ↥Sᶜ → V) Subtype.val).submatrix
          (Subtype.val : c.supp → ↥Sᶜ) Subtype.val).charpoly) := by
  classical
  let T₁ := induceMixed T S
  let T₂ := induceMixed T Sᶜ
  let map₁ : T₁.digon.ConnectedComponent → T.digon.ConnectedComponent :=
    Quot.lift (fun u : ↥S ↦ T.digon.connectedComponentMk u.1) fun u v (h : T₁.digon.Reachable u v) ↦
      SimpleGraph.ConnectedComponent.sound (h.map (SimpleGraph.Embedding.induce S).toHom)
  let map₂ : T₂.digon.ConnectedComponent → T.digon.ConnectedComponent :=
    Quot.lift (fun u : ↥Sᶜ ↦ T.digon.connectedComponentMk u.1)
      fun u v (h : T₂.digon.Reachable u v) ↦
        SimpleGraph.ConnectedComponent.sound (h.map (SimpleGraph.Embedding.induce Sᶜ).toHom)
  have hreach₁ : ∀ u v : ↥S, T.digon.Reachable u.1 v.1 → T₁.digon.Reachable u v := by
    intro u v ⟨p⟩
    exact reachable_induce_of_support u.2 v.2 p (walk_in_subset_of_no_cross hno p u.2).1
  have hreach₂ : ∀ u v : ↥Sᶜ, T.digon.Reachable u.1 v.1 → T₂.digon.Reachable u v := by
    intro u v ⟨p⟩
    exact reachable_induce_of_support u.2 v.2 p (walk_in_compl_of_no_cross hno p u.2).1
  let f : T₁.digon.ConnectedComponent ⊕ T₂.digon.ConnectedComponent → T.digon.ConnectedComponent :=
    Sum.elim map₁ map₂
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y
      · refine SimpleGraph.ConnectedComponent.ind (fun u ↦
            SimpleGraph.ConnectedComponent.ind (fun v h ↦ ?_) y) x hxy
        exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound
          (hreach₁ u v (SimpleGraph.ConnectedComponent.exact h)))
      · refine SimpleGraph.ConnectedComponent.ind (fun u ↦
            SimpleGraph.ConnectedComponent.ind (fun v h ↦ ?_) y) x hxy
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
        exact (v.2 (walk_in_subset_of_no_cross hno p u.2).2).elim
      · refine SimpleGraph.ConnectedComponent.ind (fun u ↦
            SimpleGraph.ConnectedComponent.ind (fun v h ↦ ?_) y) x hxy
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
        exact ((walk_in_compl_of_no_cross hno p u.2).2 v.2).elim
      · refine SimpleGraph.ConnectedComponent.ind (fun u ↦
            SimpleGraph.ConnectedComponent.ind (fun v h ↦ ?_) y) x hxy
        exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound
          (hreach₂ u v (SimpleGraph.ConnectedComponent.exact h)))
    · intro c
      refine SimpleGraph.ConnectedComponent.ind (fun u ↦ ?_) c
      by_cases hu : u ∈ S
      · exact ⟨Sum.inl (T₁.digon.connectedComponentMk ⟨u, hu⟩), rfl⟩
      · exact ⟨Sum.inr (T₂.digon.connectedComponentMk ⟨u, hu⟩), rfl⟩
  let e := Equiv.ofBijective f hf_bij
  rw [← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun c _ ↦ ?_
    refine SimpleGraph.ConnectedComponent.ind (fun u ↦ ?_) c
    let c₁ := T₁.digon.connectedComponentMk u
    have hmem : ∀ x : V, x ∈ (T.digon.connectedComponentMk u.1).supp ↔
        ∃ hx : x ∈ S, (⟨x, hx⟩ : ↥S) ∈ c₁.supp := by
      intro x
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, c₁]
      constructor
      · intro hr
        obtain ⟨p⟩ := hr.symm
        have hx : x ∈ S := (walk_in_subset_of_no_cross hno p u.2).2
        exact ⟨hx, (hreach₁ u ⟨x, hx⟩ hr.symm).symm⟩
      · rintro ⟨hx, hr⟩
        exact hr.map (SimpleGraph.Embedding.induce S).toHom
    let eS : c₁.supp ≃ (T.digon.connectedComponentMk u.1).supp :=
      { toFun := fun x ↦ ⟨x.1.1, (hmem x.1.1).mpr ⟨x.1.2, x.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, ((hmem y.1).mp y.2).1⟩, ((hmem y.1).mp y.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub : (M.submatrix Subtype.val Subtype.val).submatrix (Subtype.val : c₁.supp → ↥S)
        Subtype.val = (M.submatrix (Subtype.val : (T.digon.connectedComponentMk u.1).supp → V)
          Subtype.val).submatrix eS eS := by
      ext x y; rfl
    change (M.submatrix (Subtype.val : (T.digon.connectedComponentMk u.1).supp → V)
        Subtype.val).charpoly =
      ((M.submatrix Subtype.val Subtype.val).submatrix (Subtype.val : c₁.supp → ↥S)
        Subtype.val).charpoly
    rw [hsub, matrix_charpoly_submatrix_equiv]
  · refine Finset.prod_congr rfl fun c _ ↦ ?_
    refine SimpleGraph.ConnectedComponent.ind (fun u ↦ ?_) c
    let c₂ := T₂.digon.connectedComponentMk u
    have hmem : ∀ x : V, x ∈ (T.digon.connectedComponentMk u.1).supp ↔
        ∃ hx : x ∈ Sᶜ, (⟨x, hx⟩ : ↥Sᶜ) ∈ c₂.supp := by
      intro x
      simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, c₂]
      constructor
      · intro hr
        obtain ⟨p⟩ := hr.symm
        have hx : x ∈ Sᶜ := (walk_in_compl_of_no_cross hno p u.2).2
        exact ⟨hx, (hreach₂ u ⟨x, hx⟩ hr.symm).symm⟩
      · rintro ⟨hx, hr⟩
        exact hr.map (SimpleGraph.Embedding.induce Sᶜ).toHom
    let eS : c₂.supp ≃ (T.digon.connectedComponentMk u.1).supp :=
      { toFun := fun x ↦ ⟨x.1.1, (hmem x.1.1).mpr ⟨x.1.2, x.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, ((hmem y.1).mp y.2).1⟩, ((hmem y.1).mp y.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub :
        (M.submatrix Subtype.val Subtype.val).submatrix (Subtype.val : c₂.supp → ↥Sᶜ)
          Subtype.val = (M.submatrix (Subtype.val : (T.digon.connectedComponentMk u.1).supp → V)
            Subtype.val).submatrix eS eS := by
      ext x y; rfl
    change (M.submatrix (Subtype.val : (T.digon.connectedComponentMk u.1).supp → V)
        Subtype.val).charpoly =
      ((M.submatrix Subtype.val Subtype.val).submatrix (Subtype.val : c₂.supp → ↥Sᶜ)
        Subtype.val).charpoly
    rw [hsub, matrix_charpoly_submatrix_equiv]

universe u

private theorem charpoly_eq_prod_digon_components_aux (n : ℕ) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (T : MixedGraph W) [Fintype T.digon.ConnectedComponent]
        [∀ c : T.digon.ConnectedComponent, Fintype c.supp],
        IsMixedTree T →
        ∀ (M : Matrix W W ℝ), (∀ u v : W, u ≠ v → ¬ T.toDigraph.Adj u v → M u v = 0) →
        M.charpoly =
          ∏ c : T.digon.ConnectedComponent,
            (M.submatrix (Subtype.val : c.supp → W) Subtype.val).charpoly := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro W _ _ hcard T _ _ hT M hM
  classical
  by_cases harc : ∃ i j : W, T.arc i j
  · obtain ⟨i, j, hij⟩ := harc
    obtain ⟨S, hiS, hjS, hno_dig, hno_back, hT₁, hT₂⟩ := exists_split_of_arc hT hij
    have hzero : ∀ u v : W, ¬ (u ∈ S) → v ∈ S → M u v = 0 := by
      intro u v hu hv
      have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
      exact hM u v huv (hno_back v hv u hu)
    have hblk := charpoly_submatrix_sum_upper M (· ∈ S) hzero
    have hcard₁ : Fintype.card ↥S < n := by
      rw [← hcard]
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        fun hsurj ↦ by
          obtain ⟨⟨x, hx⟩, hxj⟩ := hsurj j
          dsimp only at hxj
          exact hjS (hxj ▸ hx)
    have hcard₂ : Fintype.card ↥Sᶜ < n := by
      rw [← hcard]
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        fun hsurj ↦ by
          obtain ⟨⟨x, hx⟩, hxi⟩ := hsurj i
          dsimp only at hxi
          exact hx (hxi.symm ▸ hiS)
    have hM₁ : ∀ u v : ↥S, u ≠ v → ¬ (induceMixed T S).toDigraph.Adj u v →
        (M.submatrix (Subtype.val : ↥S → W) Subtype.val) u v = 0 := by
      intro u v huv hna
      rw [induceMixed_toDigraph_adj] at hna
      exact hM u.1 v.1 (fun h ↦ huv (Subtype.ext h)) hna
    have hM₂ : ∀ u v : ↥Sᶜ, u ≠ v → ¬ (induceMixed T Sᶜ).toDigraph.Adj u v →
        (M.submatrix (Subtype.val : ↥Sᶜ → W) Subtype.val) u v = 0 := by
      intro u v huv hna
      rw [induceMixed_toDigraph_adj] at hna
      exact hM u.1 v.1 (fun h ↦ huv (Subtype.ext h)) hna
    have ih₁ := ih (Fintype.card ↥S) hcard₁ rfl (induceMixed T S) hT₁ _ hM₁
    have ih₂ := ih (Fintype.card ↥Sᶜ) hcard₂ rfl (induceMixed T Sᶜ) hT₂ _ hM₂
    have hsplit := digon_components_split_prod T S hno_dig M
    have hEqS : M.submatrix (Subtype.val : {x // x ∈ S} → W) (Subtype.val : {x // x ∈ S} → W) =
        M.submatrix (Subtype.val : ↥S → W) (Subtype.val : ↥S → W) := rfl
    have hEqSc :
        M.submatrix (Subtype.val : {x // ¬ x ∈ S} → W) (Subtype.val : {x // ¬ x ∈ S} → W) =
          M.submatrix (Subtype.val : ↥Sᶜ → W) (Subtype.val : ↥Sᶜ → W) := rfl
    rw [hblk, hEqS, hEqSc, ih₁, ih₂, ← hsplit]
  · push Not at harc
    have hTree : T.underlyingGraph.IsTree := (isMixedTree_iff T).mp hT
    have hdig_eq : T.digon = T.underlyingGraph := by
      ext u v
      simp [MixedGraph.underlyingGraph_adj, harc u v, harc v u]
    have hconn : T.digon.Connected := hdig_eq ▸ hTree.connected
    obtain ⟨v₀⟩ := hconn.nonempty
    let c₀ : T.digon.ConnectedComponent := T.digon.connectedComponentMk v₀
    have huniq : ∀ c : T.digon.ConnectedComponent, c = c₀ := by
      intro c
      refine SimpleGraph.ConnectedComponent.ind (fun w ↦ ?_) c
      exact SimpleGraph.ConnectedComponent.sound (hconn w v₀)
    let _ : Unique T.digon.ConnectedComponent := ⟨⟨c₀⟩, huniq⟩
    rw [Fintype.prod_unique]
    have hc₀_univ : ∀ w : W, w ∈ c₀.supp := fun w ↦ by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact hconn w v₀
    let e : c₀.supp ≃ W :=
      { toFun := Subtype.val
        invFun := fun w ↦ ⟨w, hc₀_univ w⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (matrix_charpoly_submatrix_equiv M e).symm

/-- For any finite mixed tree $T$ and any $\alpha \in \mathbb{R}$, the characteristic polynomial
of $A_\alpha(T)$ factors as the product of the characteristic polynomials of its principal
submatrices on the digon components of $T$. -/
theorem charpoly_aAlphaMatrix_eq_prod_digon_components [Fintype V] [DecidableEq V]
    {T : MixedGraph V} [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    [Fintype T.digon.ConnectedComponent]
    [∀ c : T.digon.ConnectedComponent, Fintype c.supp]
    (hT : IsMixedTree T) (α : ℝ) :
    (aAlphaMatrix T α).charpoly =
      ∏ c : T.digon.ConnectedComponent,
        ((aAlphaMatrix T α).submatrix (Subtype.val : c.supp → V) Subtype.val).charpoly := by
  have hM : ∀ u v : V, u ≠ v → ¬ T.toDigraph.Adj u v → aAlphaMatrix T α u v = 0 := by
    intro u v huv hna
    rw [aAlphaMatrix_apply_ne T α huv]
    exact ite_eq_right_iff.mpr fun h ↦ (hna ((MixedGraph.toDigraph_adj T u v).mpr h)).elim
  exact charpoly_eq_prod_digon_components_aux (Fintype.card V) rfl T hT (aAlphaMatrix T α) hM

/-- If $T$ is a finite mixed tree of order $n$ and size $n - 1$ (no undirected edges) and
$\alpha \in \mathbb{R}$, then
$\mathrm{char}(A_\alpha(T)) = \prod_{i \in V} (\lambda - \alpha d_i^+)$. -/
theorem charpoly_aAlphaMatrix_of_mixedSize_eq_pred [Fintype V] [DecidableEq V]
    {T : MixedGraph V} [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hT : IsMixedTree T) (hm : mixedSize T = Fintype.card V - 1) (α : ℝ) :
    (aAlphaMatrix T α).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (α * (outDeg T i : ℝ))) := by
  classical
  have hnodig : ∀ u v : V, ¬ T.digon.Adj u v :=
    (no_digons_iff_mixedSize_eq_pred hT).mpr hm
  have hbot : T.digon = ⊥ := by
    ext u v
    simp [hnodig u v]
  have hreach_eq : ∀ u v : V, T.digon.Reachable u v ↔ u = v := by
    intro u v
    rw [hbot]
    exact SimpleGraph.reachable_bot
  let e : V ≃ T.digon.ConnectedComponent :=
    Equiv.ofBijective T.digon.connectedComponentMk
      ⟨fun u v h ↦ (hreach_eq u v).mp (SimpleGraph.ConnectedComponent.exact h),
       fun c ↦ Quot.exists_rep c⟩
  rw [charpoly_aAlphaMatrix_eq_prod_digon_components hT α,
    ← Fintype.prod_equiv e _ _ (fun _ ↦ rfl)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let ci : T.digon.ConnectedComponent := T.digon.connectedComponentMk i
  have hmem : ∀ v : V, v ∈ ci.supp ↔ v = i := fun v ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, hreach_eq]
  let e1 : Fin 1 ≃ ci.supp :=
    { toFun := fun _ ↦ ⟨i, (hmem i).mpr rfl⟩
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim _ _
      right_inv := fun y ↦ Subtype.ext ((hmem y.1).mp y.2).symm }
  change ((aAlphaMatrix T α).submatrix (Subtype.val : ci.supp → V) Subtype.val).charpoly = _
  rw [← matrix_charpoly_submatrix_equiv _ e1]
  have h11 :
      (((aAlphaMatrix T α).submatrix (Subtype.val : ci.supp → V) Subtype.val).submatrix e1 e1) =
        Matrix.of fun _ _ : Fin 1 ↦ α * (outDeg T i : ℝ) := by
    ext a b
    simp [e1, aAlphaMatrix_apply_self]
  rw [h11, Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix]

/-- For a finite mixed tree $T$ of order $n$ and size $n - 1$ and $\alpha \in [0, 1]$,
$\rho_\alpha(T) = \alpha \max_{i \in V} d_i^+ \le \alpha (n - 1)$. -/
theorem aAlphaRadius_of_mixedSize_eq_pred [Fintype V] [DecidableEq V]
    {T : MixedGraph V} [DecidableRel T.digon.Adj] [DecidableRel T.arc]
    (hT : IsMixedTree T) (hm : mixedSize T = Fintype.card V - 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius T α = α * (maxOutDeg T : ℝ) ∧
      aAlphaRadius T α ≤ α * ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := ((isMixedTree_iff T).mp hT).connected.nonempty
  have hgr := Matrix.isGreatest_isRoot_charpoly_perronRoot (aAlphaMatrix_nonneg T hα0 hα1)
  rw [← aAlphaRadius_def T α, charpoly_aAlphaMatrix_of_mixedSize_eq_pred hT hm α] at hgr
  have hne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (outDeg T) hne
  have hmax_eq : maxOutDeg T = outDeg T v₀ := by
    rw [maxOutDeg_def]
    refine le_antisymm ?_ ?_
    · exact Finset.sup_le fun u _ ↦ hv₀_max u (Finset.mem_univ u)
    · exact Finset.le_sup (f := outDeg T) (Finset.mem_univ v₀)
  have hgr2 : IsGreatest
      {r : ℝ | (∏ i : V, (Polynomial.X - Polynomial.C (α * (outDeg T i : ℝ)))).IsRoot r}
      (α * (maxOutDeg T : ℝ)) := by
    refine ⟨?_, ?_⟩
    · change (∏ i : V, (Polynomial.X - Polynomial.C (α * (outDeg T i : ℝ)))).IsRoot _
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      simp [hmax_eq]
    · intro r hr
      change (∏ i : V, (Polynomial.X - Polynomial.C (α * (outDeg T i : ℝ)))).IsRoot r at hr
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod] at hr
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
      rw [hi, hmax_eq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hv₀_max i (Finset.mem_univ i))) hα0
  have hrad : aAlphaRadius T α = α * (maxOutDeg T : ℝ) := hgr.unique hgr2
  refine ⟨hrad, ?_⟩
  rw [hrad]
  have hout_le : outDeg T v₀ ≤ Fintype.card V - 1 := by
    rw [outDeg_def]
    have hsub : outNeighbors T v₀ ⊆ Finset.univ.erase v₀ := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      intro hEq
      subst hEq
      have hadj := (mem_outNeighbors T w w).mp hw
      simp [MixedGraph.toDigraph_adj] at hadj
    calc
      (outNeighbors T v₀).card ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hle_real : (maxOutDeg T : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    rw [hmax_eq]
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [← hcast]
    exact Nat.cast_le.mpr hout_le
  exact mul_le_mul_of_nonneg_left hle_real hα0

end DigonCharpoly

end Papers.arxiv_2112_01721
