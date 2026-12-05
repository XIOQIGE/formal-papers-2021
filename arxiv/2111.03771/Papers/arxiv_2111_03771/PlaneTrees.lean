module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.LeafHeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul

/-!
# Rooted Plane Trees, Fern Factorization, and Matrix Entry Identities

This module formalizes the rooted plane tree combinatorics and matrix entry formulas from
Mario DeFranco, *"On the Jacobian Conjecture and ideal membership for degree $d$-linear maps"*
(`arXiv:2111.03771`):

1. **Parameter ring and generic matrix**: the polynomial ring `ParamRing n = ℚ[a_{i,j}]`,
   coordinate indeterminates `paramVar i j` of homogeneous degree `1`, and the generic matrix
   `genericMatrix n`.
2. **Rooted plane trees, vertices, edges, labelings, and weights**: `PlaneTree` (reusing
   `OrderedTree Unit`), dependent vertex and edge families `TreeVertex` and `TreeEdge`, leaf and
   root-leaf subtypes `LeafVertex` and `RootLeafVertex`, vertex labelings `LabeledPlaneTree` and
   `RootLeafLabeledTree`, edge weights `edgeWeight`, tree weights `treeWeight`, root-leaf weight
   sums `rootLeafSum`, and leaf-restricted sums `leafRestrictedSum` with node factorization
   `leafRestrictedSum_node` and bridge `rootLeafSum_eq_leafRestrictedSum`.
3. **Leftmost paths, $d$-regular trees, fern trees, and fern factorization**: `IsDRegular`,
   `fernTree d n`, `leftmostPath`, `interiorLeftmostVertices`, `SameOutsideLeftmostPath`,
   `inducedFernLabeling`, and `fern_factorization`.
4. **Row-scaled and tuple-scaled matrices on fern trees**: `rowScaledMatrix`, `tupleScaledMatrix`,
   `fernTupleRootLeaf`, `fernMu`, `rootLeafSum_fernTupleRootLeaf`, and `rootLeafSum_fernMu`.

## Main declarations

- `ParamRing`, `paramVar`, `paramVar_def`, `isHomogeneous_paramVar`, `genericMatrix`,
  `genericMatrix_def`, `genericMatrix_apply`: polynomial parameter ring and generic matrix.
- `PlaneTree`, `TreeVertex`, `TreeVertex.isLeaf`, `TreeVertex.isRootOrLeaf`, `LeafVertex`,
  `RootLeafVertex`, `TreeEdge`, `TreeEdge.parent`, `TreeEdge.child`: planar tree incidence types.
- `LabeledPlaneTree`, `RootLeafLabeledTree`, `AgreesWithRootLeaf`, `agreeingLabelings`,
  `edgeWeight`, `treeWeight`, `rootLeafSum`, `leafRestrictedSum`, `leafRestrictedSum_node`,
  `rootLeafSum_eq_leafRestrictedSum`: tree weights and root-leaf sums.
- `IsDRegular`, `fernTree`, `isDRegular_fernTree`, `height_fernTree`, `leftmostPath`,
  `leftmostPath_zero`, `leftmostPath_injective`, `leftmostPath_step`,
  `interiorLeftmostVertices`, `SameOutsideLeftmostPath`, `inducedFernLabeling`,
  `fern_factorization`: fern trees and leftmost-path factorization.
- `rowScaledMatrix`, `tupleScaledMatrix`, `fernTupleRootLeaf`, `fernMu`,
  `rootLeafSum_fernTupleRootLeaf`, `rootLeafSum_fernMu`: matrix product formulas on fern trees.

## Source correspondence

- `main.tex` (Section 2 & Section 3):
  - Definition 2 (`R`, `A_{i,j} = a_{i,j}`): `ParamRing`, `paramVar`, `genericMatrix`.
  - Definition 3 (`V(T)`, `L(T,\mu)`, `w(e,\lambda)`, `w(T,\lambda)`, `z(T,\mu)`): `PlaneTree`,
    `TreeVertex`, `TreeEdge`, `LabeledPlaneTree`, `RootLeafLabeledTree`, `AgreesWithRootLeaf`,
    `agreeingLabelings`, `edgeWeight`, `treeWeight`, `rootLeafSum`.
  - Definition 4 (`h(T)`, `LP_n(T)`, `K(T,\lambda)`): `OrderedTree.height`, `leftmostPath`,
    `interiorLeftmostVertices`, `SameOutsideLeftmostPath`.
  - Definition 5 (`\mathrm{fern}_{d,n}`): `fernTree`, `isDRegular_fernTree`, `height_fernTree`.
  - Definition 6 (`d`-regular, `\lambda_{\mathrm{fern}}`): `IsDRegular`, `inducedFernLabeling`.
  - Lemma 2 (``): `fern_factorization`.
  - Definition 7 (`\mu(i,j,l)`): `fernMu`.
  - Lemma 4 (``): `rowScaledMatrix`, `rootLeafSum_fernMu`.

## Formalization Notes

None. (Routine standing assumptions $1 \le d$ and $1 \le n$ from Section 1 of the paper are stated
explicitly on `fern_factorization`, `rootLeafSum_fernTupleRootLeaf`, and `rootLeafSum_fernMu`.)
-/

@[expose] public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Parameter Ring and Generic Matrix -/

section ParameterRing

/-- Polynomial parameter ring $\mathbb{Q}[a_{i,j} : 1 \le i, j \le n]$ over $\mathbb{Q}$. -/
abbrev ParamRing (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) ℚ

/-- Coordinate indeterminate $a_{i,j}$ in `ParamRing n`. -/
noncomputable def paramVar {n : ℕ} (i j : Fin n) : ParamRing n :=
  MvPolynomial.X (i, j)

/-- Definitional characterization of `paramVar`. -/
theorem paramVar_def {n : ℕ} (i j : Fin n) : paramVar i j = MvPolynomial.X (i, j) :=
  rfl

/-- Each coordinate indeterminate `paramVar i j` is homogeneous of total degree `1`. -/
theorem isHomogeneous_paramVar {n : ℕ} (i j : Fin n) :
    (paramVar i j).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X ℚ (i, j)

/-- Generic $n \times n$ matrix $A$ with $(i,j)$-entry `paramVar i j`. -/
noncomputable def genericMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (ParamRing n) :=
  Matrix.of fun i j ↦ paramVar i j

/-- Definitional characterization of `genericMatrix`. -/
theorem genericMatrix_def (n : ℕ) :
    genericMatrix n = Matrix.of fun i j ↦ paramVar i j :=
  rfl

/-- Entry evaluation of `genericMatrix`. -/
@[simp, grind =]
theorem genericMatrix_apply (n : ℕ) (i j : Fin n) :
    genericMatrix n i j = paramVar i j :=
  rfl

end ParameterRing

/-! ### 2. Rooted Plane Trees, Vertices, Edges, and Weight Sums -/

section PlaneTreesAndWeights

/-- Unlabeled rooted plane tree, realized as `OrderedTree Unit`. -/
abbrev PlaneTree : Type := OrderedTree Unit

private theorem sizeOf_getElem_lt :
    ∀ (cs : List PlaneTree) (i : Fin cs.length), sizeOf cs[i] < sizeOf (OrderedTree.node () cs)
  | c :: cs, ⟨0, _⟩ => by
    dsimp only [GetElem.getElem, List.get]
    simp only [OrderedTree.node.sizeOf_spec, List.cons.sizeOf_spec]
    omega
  | c :: cs, ⟨i + 1, hi⟩ => by
    have ih := sizeOf_getElem_lt cs ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    dsimp only [GetElem.getElem, List.get] at ih ⊢
    simp only [OrderedTree.node.sizeOf_spec, List.cons.sizeOf_spec] at ih ⊢
    omega

/-- Vertex of a rooted plane tree `T`, addressed by path from the root. -/
inductive TreeVertex : PlaneTree → Type where
  /-- Root vertex of `.node () cs`. -/
  | root {cs : List PlaneTree} : TreeVertex (.node () cs)
  /-- Vertex `v` inside the `i`-th child subtree `cs[i]`. -/
  | child {cs : List PlaneTree} (i : Fin cs.length) (v : TreeVertex cs[i]) :
      TreeVertex (.node () cs)

/-- Canonical root vertex of any `T : PlaneTree`. -/
def TreeVertex.rootVertex : (T : PlaneTree) → TreeVertex T
  | .node () _ => .root

@[simp, grind =]
theorem TreeVertex.rootVertex_node (cs : List PlaneTree) :
    TreeVertex.rootVertex (.node () cs) = .root := rfl

/-- Structural decidable equality on `TreeVertex T`. -/
def TreeVertex.decEq : {T : PlaneTree} → (v₁ v₂ : TreeVertex T) → Decidable (v₁ = v₂)
  | .node () _, .root, .root => isTrue rfl
  | .node () _, .root, .child _ _ => isFalse (fun h ↦ by cases h)
  | .node () _, .child _ _, .root => isFalse (fun h ↦ by cases h)
  | .node () _, .child i₁ v₁, .child i₂ v₂ =>
    if hi : i₁ = i₂ then by
      subst hi
      exact match TreeVertex.decEq v₁ v₂ with
        | isTrue h => isTrue (congrArg (TreeVertex.child i₁) h)
        | isFalse h => isFalse (fun heq ↦ h (eq_of_heq (TreeVertex.child.inj heq).2))
    else isFalse (fun heq ↦ hi (TreeVertex.child.inj heq).1)

instance instDecidableEqTreeVertex (T : PlaneTree) : DecidableEq (TreeVertex T) := TreeVertex.decEq

/-- Equivalence splitting `TreeVertex (.node () cs)` into root and child subtrees. -/
def vertexEquiv (cs : List PlaneTree) :
    TreeVertex (.node () cs) ≃ Unit ⊕ (i : Fin cs.length) × TreeVertex cs[i] where
  toFun | .root => Sum.inl () | .child i v => Sum.inr ⟨i, v⟩
  invFun | Sum.inl () => .root | Sum.inr ⟨i, v⟩ => .child i v
  left_inv | .root => rfl | .child _ _ => rfl
  right_inv | Sum.inl () => rfl | Sum.inr ⟨_, _⟩ => rfl

instance instFintypeTreeVertex : (T : PlaneTree) → Fintype (TreeVertex T)
  | .node () cs =>
    have : ∀ i : Fin cs.length, Fintype (TreeVertex cs[i]) := fun i ↦ instFintypeTreeVertex cs[i]
    Fintype.ofEquiv _ (vertexEquiv cs).symm
termination_by T => T
decreasing_by exact sizeOf_getElem_lt cs i

/-- Boolean predicate checking whether a vertex `v` is a leaf (has no children). -/
def TreeVertex.isLeaf : {T : PlaneTree} → TreeVertex T → Bool
  | .node () cs, .root => cs.isEmpty
  | .node () _, .child _ v => v.isLeaf

@[simp, grind =]
theorem TreeVertex.isLeaf_root (cs : List PlaneTree) :
    (.root : TreeVertex (.node () cs)).isLeaf = cs.isEmpty := rfl

@[simp, grind =]
theorem TreeVertex.isLeaf_child {cs : List PlaneTree}
    (i : Fin cs.length) (v : TreeVertex cs[i]) : (TreeVertex.child i v).isLeaf = v.isLeaf := rfl

/-- Boolean predicate checking whether a vertex `v` is either the root or a leaf of `T`. -/
def TreeVertex.isRootOrLeaf : {T : PlaneTree} → TreeVertex T → Bool
  | .node () _, v => decide (v = .root) || v.isLeaf

@[simp, grind =]
theorem TreeVertex.isRootOrLeaf_root (cs : List PlaneTree) :
    (.root : TreeVertex (.node () cs)).isRootOrLeaf = true := rfl

@[simp, grind =]
theorem TreeVertex.isRootOrLeaf_child {cs : List PlaneTree}
    (i : Fin cs.length) (v : TreeVertex cs[i]) :
    (TreeVertex.child i v).isRootOrLeaf = v.isLeaf := rfl

@[simp, grind =]
theorem TreeVertex.isRootOrLeaf_rootVertex (T : PlaneTree) :
    (TreeVertex.rootVertex T).isRootOrLeaf = true := by cases T; rfl

theorem TreeVertex.isRootOrLeaf_of_isLeaf :
    ∀ {T : PlaneTree} {v : TreeVertex T}, v.isLeaf = true → v.isRootOrLeaf = true
  | .node () _, .root, _ => rfl
  | .node () _, .child _ _, hv => hv

theorem TreeVertex.eq_rootVertex_or_isLeaf :
    ∀ {T : PlaneTree} (v : TreeVertex T),
      v.isRootOrLeaf = true ↔ v = TreeVertex.rootVertex T ∨ v.isLeaf = true
  | .node () _, .root => by simp
  | .node () _, .child i w => by simp

/-- Subtype of leaf vertices of `T`. -/
abbrev LeafVertex (T : PlaneTree) : Type := { v : TreeVertex T // v.isLeaf = true }

/-- Subtype of vertices of `T` that are either the root or a leaf. -/
abbrev RootLeafVertex (T : PlaneTree) : Type := { v : TreeVertex T // v.isRootOrLeaf = true }

/-- Directed edge (from parent to child) of a rooted plane tree `T`. -/
inductive TreeEdge : PlaneTree → Type where
  /-- Edge from the root of `.node () cs` to the root of its `i`-th child `cs[i]`. -/
  | rootChild {cs : List PlaneTree} (i : Fin cs.length) : TreeEdge (.node () cs)
  /-- Edge `e` inside the `i`-th child subtree `cs[i]`. -/
  | subtree {cs : List PlaneTree} (i : Fin cs.length) (e : TreeEdge cs[i]) :
      TreeEdge (.node () cs)

/-- Structural decidable equality on `TreeEdge T`. -/
def TreeEdge.decEq : {T : PlaneTree} → (e₁ e₂ : TreeEdge T) → Decidable (e₁ = e₂)
  | .node () _, .rootChild i₁, .rootChild i₂ =>
    if hi : i₁ = i₂ then isTrue (congrArg TreeEdge.rootChild hi)
    else isFalse (fun heq ↦ hi (TreeEdge.rootChild.inj heq))
  | .node () _, .rootChild _, .subtree _ _ => isFalse (fun h ↦ by cases h)
  | .node () _, .subtree _ _, .rootChild _ => isFalse (fun h ↦ by cases h)
  | .node () _, .subtree i₁ e₁, .subtree i₂ e₂ =>
    if hi : i₁ = i₂ then by
      subst hi
      exact match TreeEdge.decEq e₁ e₂ with
        | isTrue h => isTrue (congrArg (TreeEdge.subtree i₁) h)
        | isFalse h => isFalse (fun heq ↦ h (eq_of_heq (TreeEdge.subtree.inj heq).2))
    else isFalse (fun heq ↦ hi (TreeEdge.subtree.inj heq).1)

instance instDecidableEqTreeEdge (T : PlaneTree) : DecidableEq (TreeEdge T) := TreeEdge.decEq

/-- Equivalence splitting `TreeEdge (.node () cs)` into root-incident edges and subtree edges. -/
def edgeEquiv (cs : List PlaneTree) :
    TreeEdge (.node () cs) ≃ Fin cs.length ⊕ (i : Fin cs.length) × TreeEdge cs[i] where
  toFun | .rootChild i => Sum.inl i | .subtree i e => Sum.inr ⟨i, e⟩
  invFun | Sum.inl i => .rootChild i | Sum.inr ⟨i, e⟩ => .subtree i e
  left_inv | .rootChild _ => rfl | .subtree _ _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl

@[simp]
theorem edgeEquiv_symm_inl (cs : List PlaneTree) (i : Fin cs.length) :
    (edgeEquiv cs).symm (Sum.inl i) = TreeEdge.rootChild i := rfl

@[simp]
theorem edgeEquiv_symm_inr (cs : List PlaneTree) (i : Fin cs.length) (e : TreeEdge cs[i]) :
    (edgeEquiv cs).symm (Sum.inr ⟨i, e⟩) = TreeEdge.subtree i e := rfl

instance instFintypeTreeEdge : (T : PlaneTree) → Fintype (TreeEdge T)
  | .node () cs =>
    have : ∀ i : Fin cs.length, Fintype (TreeEdge cs[i]) := fun i ↦ instFintypeTreeEdge cs[i]
    Fintype.ofEquiv _ (edgeEquiv cs).symm
termination_by T => T
decreasing_by exact sizeOf_getElem_lt cs i

/-- Parent endpoint of a directed edge in `T`. -/
def TreeEdge.parent : {T : PlaneTree} → TreeEdge T → TreeVertex T
  | .node () _, .rootChild _ => .root
  | .node () _, .subtree i e => .child i e.parent

/-- Child endpoint of a directed edge in `T`. -/
def TreeEdge.child : {T : PlaneTree} → TreeEdge T → TreeVertex T
  | .node () cs, .rootChild i => .child i (TreeVertex.rootVertex cs[i])
  | .node () _, .subtree i e => .child i e.child

@[simp, grind =]
theorem TreeEdge.parent_rootChild {cs : List PlaneTree} (i : Fin cs.length) :
    (TreeEdge.rootChild i).parent = .root := rfl

@[simp, grind =]
theorem TreeEdge.child_rootChild {cs : List PlaneTree} (i : Fin cs.length) :
    (TreeEdge.rootChild i).child = .child i (TreeVertex.rootVertex cs[i]) := rfl

@[simp, grind =]
theorem TreeEdge.parent_subtree {cs : List PlaneTree}
    (i : Fin cs.length) (e : TreeEdge cs[i]) :
    (TreeEdge.subtree i e).parent = .child i e.parent := rfl

@[simp, grind =]
theorem TreeEdge.child_subtree {cs : List PlaneTree}
    (i : Fin cs.length) (e : TreeEdge cs[i]) :
    (TreeEdge.subtree i e).child = .child i e.child := rfl

theorem TreeEdge.child_ne_rootVertex :
    ∀ {T : PlaneTree} (e : TreeEdge T), e.child ≠ TreeVertex.rootVertex T
  | .node () _, .rootChild i => by simp
  | .node () _, .subtree i e => by simp

theorem TreeEdge.child_injective :
    ∀ {T : PlaneTree}, Function.Injective (TreeEdge.child (T := T))
  | .node () _, .rootChild i₁, .rootChild i₂, h => by cases h; rfl
  | .node () _, .rootChild i₁, .subtree i₂ e₂, h => by
    dsimp [TreeEdge.child] at h
    obtain ⟨rfl, h'⟩ := TreeVertex.child.inj h
    exact False.elim (TreeEdge.child_ne_rootVertex e₂ (eq_of_heq h').symm)
  | .node () _, .subtree i₁ e₁, .rootChild i₂, h => by
    dsimp [TreeEdge.child] at h
    obtain ⟨rfl, h'⟩ := TreeVertex.child.inj h
    exact False.elim (TreeEdge.child_ne_rootVertex e₁ (eq_of_heq h'))
  | .node () _, .subtree i₁ e₁, .subtree i₂ e₂, h => by
    dsimp [TreeEdge.child] at h
    obtain ⟨rfl, h'⟩ := TreeVertex.child.inj h
    rw [TreeEdge.child_injective (eq_of_heq h')]

/-- Vertex labeling of a rooted plane tree `T` with labels in `Fin n`. -/
abbrev LabeledPlaneTree (T : PlaneTree) (n : ℕ) : Type := TreeVertex T → Fin n

/-- Root-and-leaf labeling of `T` with labels in `Fin n`. -/
abbrev RootLeafLabeledTree (T : PlaneTree) (n : ℕ) : Type := RootLeafVertex T → Fin n

/-- Predicate asserting that a vertex labeling `lam` restricts to `μ` on the root and leaves. -/
def AgreesWithRootLeaf (T : PlaneTree) {n : ℕ}
    (μ : RootLeafLabeledTree T n) (lam : LabeledPlaneTree T n) : Prop :=
  ∀ v : RootLeafVertex T, lam v.1 = μ v

instance instDecidablePredAgreesWithRootLeaf (T : PlaneTree) {n : ℕ}
    (μ : RootLeafLabeledTree T n) : DecidablePred (AgreesWithRootLeaf T μ) :=
  fun _ ↦ Fintype.decidableForallFintype

@[simp, grind =]
theorem agreesWithRootLeaf_iff (T : PlaneTree) {n : ℕ}
    (μ : RootLeafLabeledTree T n) (lam : LabeledPlaneTree T n) :
    AgreesWithRootLeaf T μ lam ↔ ∀ v : RootLeafVertex T, lam v.1 = μ v := Iff.rfl

/-- Finite set $L(T, \mu)$ of all vertex labelings agreeing with `μ` on the root and leaves. -/
def agreeingLabelings (T : PlaneTree) {n : ℕ}
    (μ : RootLeafLabeledTree T n) : Finset (LabeledPlaneTree T n) :=
  Finset.univ.filter (AgreesWithRootLeaf T μ)

@[simp, grind =]
theorem mem_agreeingLabelings {T : PlaneTree} {n : ℕ}
    {μ : RootLeafLabeledTree T n} {lam : LabeledPlaneTree T n} :
    lam ∈ agreeingLabelings T μ ↔ AgreesWithRootLeaf T μ lam := by simp [agreeingLabelings]

/-- Edge weight $w(e, \lambda) = A_{\lambda(\mathrm{parent}(e)), \lambda(\mathrm{child}(e))}$. -/
def edgeWeight {K : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {T : PlaneTree}
    (lam : LabeledPlaneTree T n) (e : TreeEdge T) : K :=
  A (lam e.parent) (lam e.child)

@[simp, grind =]
theorem edgeWeight_apply {K : Type*} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {T : PlaneTree}
    (lam : LabeledPlaneTree T n) (e : TreeEdge T) :
    edgeWeight A lam e = A (lam e.parent) (lam e.child) := rfl

/-- Tree weight $w(T, \lambda) = \prod_{e \in E(T)} w(e, \lambda)$. -/
def treeWeight {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (T : PlaneTree) (lam : LabeledPlaneTree T n) : K :=
  ∏ e : TreeEdge T, edgeWeight A lam e

theorem treeWeight_node {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (cs : List PlaneTree)
    (lam : LabeledPlaneTree (.node () cs) n) :
    treeWeight A (.node () cs) lam =
      ∏ i : Fin cs.length,
        A (lam .root) (lam (.child i (TreeVertex.rootVertex cs[i]))) *
          treeWeight A cs[i] (fun v ↦ lam (.child i v)) := by
  rw [treeWeight, Fintype.prod_equiv (edgeEquiv cs) (fun e ↦ edgeWeight A lam e)
    (fun x ↦ match x with
      | Sum.inl i => A (lam .root) (lam (.child i (TreeVertex.rootVertex cs[i])))
      | Sum.inr ⟨i, e⟩ => edgeWeight A (fun v ↦ lam (.child i v)) e)
    (fun e ↦ by cases e <;> rfl),
    Fintype.prod_sum_type, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
  rfl

/-- Root-leaf weight sum $z(T, \mu) = \sum_{\lambda \in L(T, \mu)} w(T, \lambda)$. -/
def rootLeafSum {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (T : PlaneTree) (μ : RootLeafLabeledTree T n) : K :=
  ∑ lam ∈ agreeingLabelings T μ, treeWeight A T lam

/-- Predicate asserting that `lam` assigns `r` to the root of `T` and agrees with `ν` on leaves. -/
def AgreesWithLeaf (T : PlaneTree) {n : ℕ}
    (r : Fin n) (ν : LeafVertex T → Fin n) (lam : LabeledPlaneTree T n) : Prop :=
  lam (TreeVertex.rootVertex T) = r ∧ ∀ v : LeafVertex T, lam v.1 = ν v

instance instDecidablePredAgreesWithLeaf (T : PlaneTree) {n : ℕ}
    (r : Fin n) (ν : LeafVertex T → Fin n) : DecidablePred (AgreesWithLeaf T r ν) :=
  fun _ ↦ instDecidableAnd

/-- Sum of `treeWeight A T lam` over all vertex labelings with root label `r` and leaf
labels `ν`. -/
def leafRestrictedSum {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (T : PlaneTree)
    (r : Fin n) (ν : LeafVertex T → Fin n) : K :=
  ∑ lam ∈ Finset.univ.filter (AgreesWithLeaf T r ν), treeWeight A T lam

/-- Equivalence decomposing `LabeledPlaneTree (.node () cs) n` into root label and child
labelings. -/
def labeledTreeEquiv (cs : List PlaneTree) (n : ℕ) :
    LabeledPlaneTree (.node () cs) n ≃
      Fin n × ((i : Fin cs.length) → LabeledPlaneTree cs[i] n) where
  toFun lam := (lam .root, fun i v ↦ lam (.child i v))
  invFun | (r, _), .root => r | (_, f), .child i v => f i v
  left_inv lam := by ext v; cases v <;> rfl
  right_inv | (_, _) => rfl

@[simp]
theorem labeledTreeEquiv_symm_root (cs : List PlaneTree) (n : ℕ)
    (r : Fin n) (f : (i : Fin cs.length) → LabeledPlaneTree cs[i] n) :
    (labeledTreeEquiv cs n).symm (r, f) .root = r := rfl

@[simp]
theorem labeledTreeEquiv_symm_child (cs : List PlaneTree) (n : ℕ)
    (r : Fin n) (f : (i : Fin cs.length) → LabeledPlaneTree cs[i] n)
    (i : Fin cs.length) (v : TreeVertex cs[i]) :
    (labeledTreeEquiv cs n).symm (r, f) (.child i v) = f i v := rfl

@[simp]
theorem leafRestrictedSum_leaf {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (r : Fin n)
    (ν : LeafVertex (.node () []) → Fin n) :
    leafRestrictedSum A (.node () []) r ν = if r = ν ⟨.root, rfl⟩ then 1 else 0 := by
  rw [leafRestrictedSum]
  have hsub : ∀ lam : LabeledPlaneTree (.node () []) n,
      AgreesWithLeaf (.node () []) r ν lam ↔ (r = ν ⟨.root, rfl⟩ ∧ lam = fun _ ↦ r) := by
    intro lam
    simp only [AgreesWithLeaf, TreeVertex.rootVertex_node]
    constructor
    · rintro ⟨hr, hv⟩
      refine ⟨hr.symm.trans (hv ⟨.root, rfl⟩), ?_⟩
      ext w
      cases w with | root => rw [hr] | child i => exact Fin.elim0 i
    · rintro ⟨heq, rfl⟩
      refine ⟨rfl, fun ⟨w, hw⟩ ↦ ?_⟩
      cases w with | root => exact heq | child i => exact Fin.elim0 i
  split_ifs with h
  · subst h
    have hfilt : (Finset.univ.filter (AgreesWithLeaf (.node () []) (ν ⟨.root, rfl⟩) ν)) =
        { (fun _ : TreeVertex (.node () []) ↦ ν ⟨.root, rfl⟩) } := by
      ext lam; simp [hsub lam]
    rw [hfilt, Finset.sum_singleton, treeWeight]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    cases e with | rootChild i => exact Fin.elim0 i | subtree i => exact Fin.elim0 i
  · have hfilt : (Finset.univ.filter (AgreesWithLeaf (.node () []) r ν)) = ∅ := by
      ext lam; simp [hsub lam, h]
    rw [hfilt, Finset.sum_empty]

private def AgreesOnLeavesOnly (T : PlaneTree) {n : ℕ}
    (ν : LeafVertex T → Fin n) (lam : LabeledPlaneTree T n) : Prop :=
  ∀ v : LeafVertex T, lam v.1 = ν v

private instance instDecidablePredAgreesOnLeavesOnly (T : PlaneTree) {n : ℕ}
    (ν : LeafVertex T → Fin n) : DecidablePred (AgreesOnLeavesOnly T ν) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- Recursive factorization of `leafRestrictedSum` at an internal node `.node () cs` (`cs ≠ []`). -/
theorem leafRestrictedSum_node {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {cs : List PlaneTree}
    (hcs : cs ≠ []) (r : Fin n) (ν : LeafVertex (.node () cs) → Fin n) :
    leafRestrictedSum A (.node () cs) r ν =
      ∏ i : Fin cs.length, ∑ x : Fin n,
        A r x * leafRestrictedSum A cs[i] x (fun v ↦ ν ⟨.child i v.1, by simp [v.2]⟩) := by
  let νc : ∀ i : Fin cs.length, LeafVertex cs[i] → Fin n :=
    fun i v ↦ ν ⟨.child i v.1, by simp [v.2]⟩
  have hagree : ∀ lam : LabeledPlaneTree (.node () cs) n,
      AgreesWithLeaf (.node () cs) r ν lam ↔
        lam .root = r ∧ ∀ i : Fin cs.length,
          AgreesOnLeavesOnly cs[i] (νc i) (fun v ↦ lam (.child i v)) := by
    intro lam
    simp only [AgreesWithLeaf, TreeVertex.rootVertex_node, AgreesOnLeavesOnly]
    refine and_congr Iff.rfl (Iff.intro (fun hv i v ↦ hv ⟨.child i v.1, by simp [v.2]⟩)
      (fun hv w ↦ by
        rcases w with ⟨w, hw⟩
        cases w with
        | root => rw [TreeVertex.isLeaf_root, List.isEmpty_iff] at hw; exact absurd hw hcs
        | child i v => exact hv i ⟨v, hw⟩))
  rw [leafRestrictedSum, show (∑ lam ∈ Finset.univ.filter (AgreesWithLeaf (.node () cs) r ν),
      treeWeight A (.node () cs) lam) =
      ∑ p ∈ Finset.univ.filter
        (fun p : Fin n × ((i : Fin cs.length) → LabeledPlaneTree cs[i] n) ↦
          p.1 = r ∧ ∀ i : Fin cs.length, AgreesOnLeavesOnly cs[i] (νc i) (p.2 i)),
        treeWeight A (.node () cs) ((labeledTreeEquiv cs n).symm p) from
    Finset.sum_nbij' (fun lam ↦ labeledTreeEquiv cs n lam)
      (fun p ↦ (labeledTreeEquiv cs n).symm p)
      (fun lam hlam ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hagree lam).mp (Finset.mem_filter.mp hlam).2⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hagree _).mpr (by simpa [labeledTreeEquiv] using (Finset.mem_filter.mp hp).2)⟩)
      (fun lam _ ↦ (labeledTreeEquiv cs n).left_inv lam)
      (fun p _ ↦ (labeledTreeEquiv cs n).right_inv p)
      (fun lam _ ↦ by rw [Equiv.symm_apply_apply (labeledTreeEquiv cs n) lam])]
  let S : ∀ i : Fin cs.length, Finset (LabeledPlaneTree cs[i] n) :=
    fun i ↦ Finset.univ.filter (AgreesOnLeavesOnly cs[i] (νc i))
  rw [show (∑ p ∈ Finset.univ.filter
      (fun p : Fin n × ((i : Fin cs.length) → LabeledPlaneTree cs[i] n) ↦
        p.1 = r ∧ ∀ i : Fin cs.length, AgreesOnLeavesOnly cs[i] (νc i) (p.2 i)),
      treeWeight A (.node () cs) ((labeledTreeEquiv cs n).symm p)) =
      ∑ f ∈ Fintype.piFinset S,
        ∏ i : Fin cs.length,
          A r (f i (TreeVertex.rootVertex cs[i])) * treeWeight A cs[i] (f i) from
    Finset.sum_nbij' (fun p ↦ p.2) (fun f ↦ (r, f))
      (fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2 i⟩)
      (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
        fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2⟩)
      (fun p hp ↦ Prod.ext (Finset.mem_filter.mp hp).2.1.symm rfl) (fun _ _ ↦ rfl)
      (fun p hp ↦ by
        have htree := treeWeight_node A cs ((labeledTreeEquiv cs n).symm p)
        simpa [labeledTreeEquiv, (Finset.mem_filter.mp hp).2.1] using htree),
    ← Finset.prod_univ_sum S
      (fun i g ↦ A r (g (TreeVertex.rootVertex cs[i])) * treeWeight A cs[i] g)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)))
    (g := fun g : LabeledPlaneTree cs[i] n ↦ g (TreeVertex.rootVertex cs[i]))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl (fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]),
    ← Finset.mul_sum, leafRestrictedSum]
  congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext g
  simp only [S, νc, Finset.mem_filter, Finset.mem_univ, true_and, AgreesWithLeaf,
    AgreesOnLeavesOnly, and_comm]

/-- Bridge expressing `rootLeafSum A T μ` in terms of `leafRestrictedSum`. -/
theorem rootLeafSum_eq_leafRestrictedSum {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (T : PlaneTree) (μ : RootLeafLabeledTree T n) :
    rootLeafSum A T μ =
      leafRestrictedSum A T
        (μ ⟨TreeVertex.rootVertex T, TreeVertex.isRootOrLeaf_rootVertex T⟩)
        (fun v ↦ μ ⟨v.1, TreeVertex.isRootOrLeaf_of_isLeaf v.2⟩) := by
  rw [rootLeafSum, leafRestrictedSum]
  congr 1; ext lam
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_agreeingLabelings,
    agreesWithRootLeaf_iff, AgreesWithLeaf]
  exact ⟨fun h ↦ ⟨h ⟨TreeVertex.rootVertex T, TreeVertex.isRootOrLeaf_rootVertex T⟩,
    fun v ↦ h ⟨v.1, TreeVertex.isRootOrLeaf_of_isLeaf v.2⟩⟩,
    fun ⟨hr, hl⟩ ⟨w, hw⟩ ↦
      (TreeVertex.eq_rootVertex_or_isLeaf w).mp hw |>.elim (fun h ↦ h ▸ hr) (fun h ↦ hl ⟨w, h⟩)⟩

end PlaneTreesAndWeights

/-! ### 3. Height, Leftmost Paths, Fern Trees, and Fern Factorization -/

section FernFactorization

/-- Predicate asserting that every vertex of `T` has out-degree `d` or `0`. -/
def IsDRegular (d : ℕ) : PlaneTree → Prop
  | .node () cs => (cs.length = d ∨ cs.length = 0) ∧ ∀ c ∈ cs, IsDRegular d c

@[simp, grind =]
theorem isDRegular_node_iff (d : ℕ) (cs : List PlaneTree) :
    IsDRegular d (.node () cs) ↔ (cs.length = d ∨ cs.length = 0) ∧ ∀ c ∈ cs, IsDRegular d c := by
  rw [IsDRegular]

/-- A single leaf `.node () []` is `d`-regular for every `d`. -/
theorem isDRegular_leaf (d : ℕ) : IsDRegular d (.node () []) := by simp

/-- The $d$-regular fern tree $\mathrm{fern}_{d,n}$ of height $n$. -/
def fernTree (d : ℕ) : ℕ → PlaneTree
  | 0 => .node () []
  | n + 1 => .node () (fernTree d n :: List.replicate (d - 1) (.node () []))

@[simp, grind =]
theorem fernTree_zero (d : ℕ) : fernTree d 0 = .node () [] := rfl

@[simp, grind =]
theorem fernTree_succ (d n : ℕ) :
    fernTree d (n + 1) = .node () (fernTree d n :: List.replicate (d - 1) (.node () [])) := rfl

/-- For `1 ≤ d`, `fernTree d n` is `d`-regular for every `n`. -/
theorem isDRegular_fernTree {d : ℕ} (hd : 1 ≤ d) : ∀ n : ℕ, IsDRegular d (fernTree d n)
  | 0 => isDRegular_leaf d
  | n + 1 => by
    rw [fernTree_succ, isDRegular_node_iff]
    refine ⟨Or.inl (by simp; omega), fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact isDRegular_fernTree hd n
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc'; exact isDRegular_leaf d

private theorem heightList_replicate_leaf (m : ℕ) :
    OrderedTree.heightList (List.replicate m (OrderedTree.node () [])) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, OrderedTree.heightList_cons, ih, OrderedTree.height_leaf, Nat.max_self]

/-- For `1 ≤ d`, `fernTree d n` has edge-length height `n`. -/
@[simp, grind =]
theorem height_fernTree {d : ℕ} (hd : 1 ≤ d) : ∀ n : ℕ, (fernTree d n).height = n
  | 0 => rfl
  | n + 1 => by
    cases d with
    | zero => omega
    | succ =>
      rw [fernTree_succ, OrderedTree.height_node_of_ne_nil () (List.cons_ne_nil _ _),
        OrderedTree.heightList_cons, height_fernTree hd n, heightList_replicate_leaf,
        Nat.max_zero, Nat.add_comm]

private theorem exists_child_height_ge :
    ∀ {cs : List PlaneTree} {k : ℕ},
      k + 1 ≤ (OrderedTree.node () cs).height → ∃ i : Fin cs.length, k ≤ cs[i].height
  | [], k, hk => by simp at hk
  | c :: cs, k, hk => by
    rw [OrderedTree.height_node_of_ne_nil () (List.cons_ne_nil _ _),
      OrderedTree.heightList_cons] at hk
    rcases le_max_iff.mp (by omega : k ≤ max c.height (OrderedTree.heightList cs)) with hc | hcs
    · exact ⟨0, hc⟩
    · cases cs with
      | nil =>
        simp only [OrderedTree.heightList_nil, Nat.le_zero] at hcs
        subst hcs; exact ⟨0, by omega⟩
      | cons c' cs' =>
        obtain ⟨i, hi⟩ := exists_child_height_ge (by
          rw [OrderedTree.height_node_of_ne_nil () (List.cons_ne_nil _ _)]; omega :
          k + 1 ≤ (OrderedTree.node () (c' :: cs')).height)
        exact ⟨i.succ, hi⟩

/-- Smallest child index of `.node () cs` whose subtree has height at least `k`. -/
def leftmostChildIndex (cs : List PlaneTree) (k : ℕ)
    (hk : k + 1 ≤ (OrderedTree.node () cs).height) : Fin cs.length :=
  (Finset.univ.filter fun i : Fin cs.length ↦ k ≤ cs[i].height).min'
    (by
      obtain ⟨i, hi⟩ := exists_child_height_ge hk
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

theorem leftmostChildIndex_spec (cs : List PlaneTree) (k : ℕ)
    (hk : k + 1 ≤ (OrderedTree.node () cs).height) :
    k ≤ cs[leftmostChildIndex cs k hk].height :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin cs.length ↦ k ≤ cs[i].height) _)).2

theorem leftmostChildIndex_minimal (cs : List PlaneTree) (k : ℕ)
    (hk : k + 1 ≤ (OrderedTree.node () cs).height)
    {j : Fin cs.length} (hj : j < leftmostChildIndex cs k hk) :
    cs[j].height < k := by
  by_contra! hle
  have hmem : j ∈ Finset.univ.filter (fun i : Fin cs.length ↦ k ≤ cs[i].height) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  exact absurd (Finset.min'_le _ j hmem) (not_le_of_gt hj)

/-- Leftmost $n$-path $LP_n(T)$ from the root of `T`, choosing at each step the smallest child
index whose subtree has height at least the remaining length. -/
def leftmostPath : (T : PlaneTree) → (n : ℕ) → (hn : n ≤ T.height) →
    Fin (n + 1) → TreeVertex T
  | .node () _, 0, _, _ => .root
  | .node () cs, k + 1, hk, j =>
    Fin.cases .root (fun j' ↦
      .child (leftmostChildIndex cs k hk)
        (leftmostPath cs[leftmostChildIndex cs k hk] k (leftmostChildIndex_spec cs k hk) j')) j

/-- The initial vertex of `leftmostPath T n hn` is the root of `T`. -/
theorem leftmostPath_zero (T : PlaneTree) (n : ℕ) (hn : n ≤ T.height) :
    leftmostPath T n hn 0 = TreeVertex.rootVertex T := by cases T; cases n <;> rfl

/-- The vertices along `leftmostPath T n hn` are pairwise distinct. -/
theorem leftmostPath_injective (T : PlaneTree) (n : ℕ) (hn : n ≤ T.height) :
    Function.Injective (leftmostPath T n hn) := by
  induction n generalizing T with
  | zero => intro a b _; exact Fin.ext (by omega)
  | succ k ih =>
    cases T with
    | node u cs =>
      rcases u with ⟨⟩; intro a b hab
      induction a using Fin.cases with
      | zero => induction b using Fin.cases with | zero => rfl | succ => simp [leftmostPath] at hab
      | succ a' =>
        induction b using Fin.cases with
        | zero => simp [leftmostPath] at hab
        | succ b' =>
          simp only [leftmostPath, Fin.cases_succ, TreeVertex.child.injEq,
            heq_eq_eq, true_and] at hab
          exact congrArg Fin.succ (ih _ _ hab)

/-- Consecutive vertices along `leftmostPath T n hn` are joined by a directed edge of `T`. -/
theorem leftmostPath_step (T : PlaneTree) (n : ℕ) (hn : n ≤ T.height) (k : Fin n) :
    ∃ e : TreeEdge T,
      e.parent = leftmostPath T n hn k.castSucc ∧
      e.child = leftmostPath T n hn k.succ := by
  induction n generalizing T with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases T with
    | node u cs =>
      rcases u with ⟨⟩
      induction k using Fin.cases with
      | zero =>
        refine ⟨.rootChild (leftmostChildIndex cs m hn), rfl, ?_⟩
        simp only [leftmostPath, Fin.cases_succ, leftmostPath_zero]; rfl
      | succ k' =>
        obtain ⟨e', hp, hc⟩ :=
          ih cs[leftmostChildIndex cs m hn] (leftmostChildIndex_spec cs m hn) k'
        exact ⟨.subtree (leftmostChildIndex cs m hn) e',
          by simp [TreeEdge.parent_subtree, hp, leftmostPath],
          by simp [TreeEdge.child_subtree, hc, leftmostPath]⟩

/-- Finite set of interior vertices on `leftmostPath T n hn` (indices `0 < k < n`). -/
def interiorLeftmostVertices (T : PlaneTree) (n : ℕ) (hn : n ≤ T.height) :
    Finset (TreeVertex T) :=
  (Finset.univ.filter fun k : Fin (n + 1) ↦ 0 < k.1 ∧ k.1 < n).image (leftmostPath T n hn)

@[simp, grind =]
theorem mem_interiorLeftmostVertices {T : PlaneTree} {n : ℕ} (hn : n ≤ T.height)
    (v : TreeVertex T) :
    v ∈ interiorLeftmostVertices T n hn ↔
      ∃ k : Fin (n + 1), 0 < k.1 ∧ k.1 < n ∧ leftmostPath T n hn k = v := by
  simp only [interiorLeftmostVertices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

@[simp]
theorem interiorLeftmostVertices_zero (T : PlaneTree) (hn : 0 ≤ T.height) :
    interiorLeftmostVertices T 0 hn = ∅ := by ext v; simp

@[simp]
theorem interiorLeftmostVertices_one (T : PlaneTree) (hn : 1 ≤ T.height) :
    interiorLeftmostVertices T 1 hn = ∅ := by
  ext v
  simp only [mem_interiorLeftmostVertices, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro k hk0 hk1; omega

/-- Equivalence class $K(T, \lambda)$ of vertex labelings agreeing with `lam` outside
`interiorLeftmostVertices T n hn`. -/
def SameOutsideLeftmostPath (T : PlaneTree) (n : ℕ) (hn : n ≤ T.height) {m : ℕ}
    (lam eta : LabeledPlaneTree T m) : Prop :=
  ∀ v : TreeVertex T, v ∉ interiorLeftmostVertices T n hn → eta v = lam v

instance instDecidablePredSameOutsideLeftmostPath (T : PlaneTree) (n : ℕ)
    (hn : n ≤ T.height) {m : ℕ} (lam : LabeledPlaneTree T m) :
    DecidablePred (SameOutsideLeftmostPath T n hn lam) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- Child index among the `d - 1` children of a `d`-regular node other than `i₀`. -/
def otherChildIndex {d m : ℕ} (hd : 1 ≤ d) (hm : m = d)
    (i₀ : Fin m) (q : Fin (d - 1)) : Fin m :=
  ((i₀.cast (by omega : m = (d - 1) + 1)).succAbove q).cast (by omega)

private theorem otherChildIndex_ne {d m : ℕ} (hd : 1 ≤ d) (hm : m = d)
    (i₀ : Fin m) (q : Fin (d - 1)) : otherChildIndex hd hm i₀ q ≠ i₀ := by
  intro h
  have h1 : (i₀.cast (by omega : m = (d - 1) + 1)).succAbove q =
      i₀.cast (by omega : m = (d - 1) + 1) :=
    Fin.ext (by simpa [otherChildIndex] using Fin.val_eq_of_eq h)
  exact Fin.succAbove_ne _ q h1

private theorem prod_univ_split_at {K : Type*} [CommMonoid K] {d m : ℕ}
    (hd : 1 ≤ d) (hm : m = d) (i₀ : Fin m) (f : Fin m → K) :
    (∏ i : Fin m, f i) = f i₀ * ∏ q : Fin (d - 1), f (otherChildIndex hd hm i₀ q) := by
  have hcast : (∏ i : Fin m, f i) =
      ∏ i : Fin ((d - 1) + 1), f (i.cast (by omega : (d - 1) + 1 = m)) :=
    Finset.prod_nbij' (fun i ↦ i.cast (by omega)) (fun i ↦ i.cast (by omega))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hcast, Fin.prod_univ_succAbove _ (i₀.cast (by omega : m = (d - 1) + 1))]
  rfl

/-- Induced root-leaf labeling $\lambda_{\mathrm{fern}}$ on `fernTree d n` associated to a
labeling `lam` of a `d`-regular tree `T` of height at least `n`. -/
def inducedFernLabeling {d : ℕ} (hd : 1 ≤ d) :
    (T : PlaneTree) → IsDRegular d T → {n : ℕ} → (hn : n ≤ T.height) →
    {m : ℕ} → LabeledPlaneTree T m → RootLeafLabeledTree (fernTree d n) m
  | T, _, 0, _, _, lam, _ => lam (TreeVertex.rootVertex T)
  | .node () [], _, k + 1, hk, _, _, _ => by simp only [OrderedTree.height_leaf] at hk; omega
  | .node () (c :: cs), hT, k + 1, hk, m, lam, v =>
    let children := c :: cs
    have hreg := (isDRegular_node_iff d children).mp hT
    have hlen : children.length = d := hreg.1.elim id (fun h ↦ by simp [children] at h)
    let i₀ := leftmostChildIndex children k hk
    have hk' : k ≤ children[i₀].height := leftmostChildIndex_spec children k hk
    have hc₀ : IsDRegular d children[i₀] := hreg.2 children[i₀] (List.getElem_mem _)
    let lam₀ : LabeledPlaneTree children[i₀] m := fun w ↦ lam (.child i₀ w)
    match v with
    | ⟨.root, _⟩ => lam .root
    | ⟨.child ⟨0, _⟩ w, hv⟩ =>
      inducedFernLabeling hd children[i₀] hc₀ hk' lam₀ ⟨w, TreeVertex.isRootOrLeaf_of_isLeaf hv⟩
    | ⟨.child ⟨q + 1, hq⟩ _, _⟩ =>
      have hq' : q < d - 1 := by
        simp only [List.length_cons, List.length_replicate, Nat.add_lt_add_iff_right] at hq
        exact hq
      let j := otherChildIndex hd hlen i₀ ⟨q, hq'⟩
      lam (.child j (TreeVertex.rootVertex children[j]))

private def fernChild0Leaf {d k : ℕ} (w : LeafVertex (fernTree d k)) :
    LeafVertex (fernTree d (k + 1)) :=
  ⟨.child ⟨0, Nat.zero_lt_succ _⟩ w.1, by
    dsimp only [fernTree]; rw [TreeVertex.isLeaf_child]; exact w.2⟩

private theorem isLeaf_rootVertex_replicate :
    ∀ (m : ℕ) (q : Fin m),
      (TreeVertex.rootVertex (List.replicate m (OrderedTree.node () []))[q.1]).isLeaf = true
  | _ + 1, ⟨0, _⟩ => rfl
  | m + 1, ⟨q + 1, hq⟩ => isLeaf_rootVertex_replicate m ⟨q, Nat.lt_of_succ_lt_succ hq⟩

private def fernReplicateLeaf (d k : ℕ) (q : Fin (d - 1)) :
    LeafVertex (fernTree d (k + 1)) :=
  ⟨.child ⟨q.1 + 1, by simp only [List.length_cons, List.length_replicate]; omega⟩
    (TreeVertex.rootVertex _), by
      dsimp only [fernTree]; rw [TreeVertex.isLeaf_child]
      exact isLeaf_rootVertex_replicate (d - 1) q⟩

private def updateRoot {T : PlaneTree} {m : ℕ}
    (lam : LabeledPlaneTree T m) (x : Fin m) : LabeledPlaneTree T m :=
  fun v ↦ if v = TreeVertex.rootVertex T then x else lam v

private theorem updateRoot_root {T : PlaneTree} {m : ℕ}
    (lam : LabeledPlaneTree T m) (x : Fin m) :
    updateRoot lam x (TreeVertex.rootVertex T) = x := by simp [updateRoot]

private theorem updateRoot_of_ne {T : PlaneTree} {m : ℕ}
    (lam : LabeledPlaneTree T m) (x : Fin m) {v : TreeVertex T}
    (hv : v ≠ TreeVertex.rootVertex T) : updateRoot lam x v = lam v := by simp [updateRoot, hv]

private theorem inducedFernLabeling_root {d : ℕ} (hd : 1 ≤ d) :
    ∀ (T : PlaneTree) (hT : IsDRegular d T) {n : ℕ} (hn : n ≤ T.height)
      {m : ℕ} (lam : LabeledPlaneTree T m),
      inducedFernLabeling hd T hT hn lam
        ⟨TreeVertex.rootVertex (fernTree d n), TreeVertex.isRootOrLeaf_rootVertex _⟩ =
        lam (TreeVertex.rootVertex T)
  | _, _, 0, _, _, _ => rfl
  | .node () [], _, k + 1, hk, _, _ => by simp only [OrderedTree.height_leaf] at hk; omega
  | .node () (_ :: _), _, _ + 1, _, _, _ => rfl

private theorem inducedFernLabeling_child0 {d : ℕ} (hd : 1 ≤ d)
    (c : PlaneTree) (cs : List PlaneTree) (hT : IsDRegular d (.node () (c :: cs)))
    {k : ℕ} (hk : k + 1 ≤ (OrderedTree.node () (c :: cs)).height)
    {m : ℕ} (lam : LabeledPlaneTree (.node () (c :: cs)) m)
    (w : LeafVertex (fernTree d k)) :
    inducedFernLabeling hd (.node () (c :: cs)) hT hk lam
      ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩ =
      inducedFernLabeling hd (c :: cs)[leftmostChildIndex (c :: cs) k hk]
        (((isDRegular_node_iff d (c :: cs)).mp hT).2 _ (List.getElem_mem _))
        (leftmostChildIndex_spec (c :: cs) k hk)
        (fun z ↦ lam (.child (leftmostChildIndex (c :: cs) k hk) z))
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ := rfl

private theorem inducedFernLabeling_updateRoot_leaf {d : ℕ} (hd : 1 ≤ d) :
    ∀ {k : ℕ} (T : PlaneTree) (hT : IsDRegular d T) (hk : k + 1 ≤ T.height)
      {m : ℕ} (lam : LabeledPlaneTree T m) (x : Fin m) (w : LeafVertex (fernTree d (k + 1))),
      inducedFernLabeling hd T hT hk (updateRoot lam x)
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
        inducedFernLabeling hd T hT hk lam ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩
  | _, .node () [], _, hk, _, _, _, _ => by simp only [OrderedTree.height_leaf] at hk; omega
  | k, .node () (c :: cs), hT, hk, m, lam, x, ⟨w, hw⟩ => by
    cases w with
    | root => exact absurd hw Bool.false_ne_true
    | child idx w' =>
      rcases idx with ⟨_ | q, hq⟩
      · simp only [inducedFernLabeling]
        cases k with
        | zero =>
          have hroot : w' = TreeVertex.rootVertex (fernTree d 0) := by
            cases w' with | root => rfl | child i => exact Fin.elim0 i
          subst hroot; rw [inducedFernLabeling_root, inducedFernLabeling_root]
          exact updateRoot_of_ne lam x (by simp)
        | succ k' =>
          have hsub :
              (fun z ↦ updateRoot lam x (.child (leftmostChildIndex (c :: cs) (k' + 1) hk) z)) =
              updateRoot (fun z ↦ lam (.child (leftmostChildIndex (c :: cs) (k' + 1) hk) z))
                (lam (.child (leftmostChildIndex (c :: cs) (k' + 1) hk)
                  (TreeVertex.rootVertex _))) := by
            ext z; by_cases hz : z = TreeVertex.rootVertex _
            · subst hz; rw [updateRoot_root, updateRoot_of_ne lam x (by simp)]
            · rw [updateRoot_of_ne _ _ hz, updateRoot_of_ne lam x (by simp)]
          rw [hsub]; exact inducedFernLabeling_updateRoot_leaf hd _ _ _ _ _ ⟨w', hw⟩
      · simp only [inducedFernLabeling]; exact updateRoot_of_ne lam x (by simp)

private theorem edge_filter_node_split {K : Type*} [CommRing K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (cs : List PlaneTree)
    (lam : LabeledPlaneTree (.node () cs) m)
    (P : TreeEdge (.node () cs) → Prop) [DecidablePred P]
    (hroot : ∀ i : Fin cs.length, ¬ P (.rootChild i)) :
    (∏ e ∈ Finset.univ.filter P, edgeWeight A lam e) =
      ∏ i : Fin cs.length,
        ∏ e ∈ Finset.univ.filter (fun e : TreeEdge cs[i] ↦ P (.subtree i e)),
          edgeWeight A (fun v ↦ lam (.child i v)) e := by
  have h1 : (∏ e ∈ Finset.univ.filter P, edgeWeight A lam e) =
      ∏ x ∈ (Finset.univ : Finset (Fin cs.length ⊕
        (i : Fin cs.length) × TreeEdge cs[i])).filter
        (fun x ↦ P ((edgeEquiv cs).symm x)),
        edgeWeight A lam ((edgeEquiv cs).symm x) :=
    Finset.prod_nbij' (fun e ↦ edgeEquiv cs e) (fun x ↦ (edgeEquiv cs).symm x)
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun e _ ↦ (edgeEquiv cs).left_inv e) (fun x _ ↦ (edgeEquiv cs).right_inv x)
      (fun e _ ↦ by rw [Equiv.symm_apply_apply (edgeEquiv cs) e])
  rw [h1, show ((Finset.univ : Finset (Fin cs.length ⊕
      (i : Fin cs.length) × TreeEdge cs[i])).filter
      (fun x ↦ P ((edgeEquiv cs).symm x))) =
      Finset.map ⟨Sum.inr, Sum.inr_injective⟩
        (Finset.univ.sigma fun i : Fin cs.length ↦
          Finset.univ.filter fun e : TreeEdge cs[i] ↦ P (.subtree i e)) by
    ext x; rcases x with i | ⟨i, e⟩ <;> simp [hroot i],
    Finset.prod_map, Finset.prod_sigma]
  rfl

private theorem mem_interiorLeftmostVertices_node_succ {c : PlaneTree} {cs : List PlaneTree}
    {k : ℕ} (hk : k + 2 ≤ (OrderedTree.node () (c :: cs)).height)
    (w : TreeVertex (.node () (c :: cs))) :
    w ∈ interiorLeftmostVertices (.node () (c :: cs)) (k + 2) hk ↔
      w = .child (leftmostChildIndex (c :: cs) (k + 1) hk) (TreeVertex.rootVertex _) ∨
      ∃ v : TreeVertex (c :: cs)[leftmostChildIndex (c :: cs) (k + 1) hk],
        v ∈ interiorLeftmostVertices _ (k + 1) (leftmostChildIndex_spec (c :: cs) (k + 1) hk) ∧
        w = .child (leftmostChildIndex (c :: cs) (k + 1) hk) v := by
  set i₀ := leftmostChildIndex (c :: cs) (k + 1) hk
  set hk' := leftmostChildIndex_spec (c :: cs) (k + 1) hk
  rw [mem_interiorLeftmostVertices]
  constructor
  · rintro ⟨⟨_ | j', hjlt⟩, hj0, _, rfl⟩
    · dsimp at hj0; omega
    · have hj'lt : j' < k + 2 := Nat.lt_of_succ_lt_succ hjlt
      have hsucc : (⟨j' + 1, hjlt⟩ : Fin (k + 3)) = Fin.succ ⟨j', hj'lt⟩ := rfl
      rw [hsucc]; simp only [leftmostPath, Fin.cases_succ]
      by_cases hj'0 : j' = 0
      · subst hj'0
        have h0 : (⟨0, hj'lt⟩ : Fin (k + 2)) = 0 := rfl
        rw [h0, leftmostPath_zero]; exact Or.inl rfl
      · refine Or.inr ⟨leftmostPath _ (k + 1) hk' ⟨j', hj'lt⟩, ?_, rfl⟩
        exact (mem_interiorLeftmostVertices hk' _).mpr
          ⟨⟨j', hj'lt⟩, Nat.pos_of_ne_zero hj'0, by dsimp at *; omega, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · refine ⟨Fin.succ 0, by simp, by simp, ?_⟩
      rw [leftmostPath, Fin.cases_succ, leftmostPath_zero]
    · obtain ⟨⟨j', hj'lt⟩, hj'0, hj'k, rfl⟩ := (mem_interiorLeftmostVertices hk' v).mp hv
      dsimp at hj'0 hj'k
      exact ⟨⟨j' + 1, by omega⟩, by simp, by simp; omega, rfl⟩

private theorem sameOutsideLeftmostPath_node_succ {c : PlaneTree} {cs : List PlaneTree}
    {k m : ℕ} (hk : k + 2 ≤ (OrderedTree.node () (c :: cs)).height)
    (lam eta : LabeledPlaneTree (.node () (c :: cs)) m) :
    SameOutsideLeftmostPath (.node () (c :: cs)) (k + 2) hk lam eta ↔
      eta .root = lam .root ∧
      (∀ v : TreeVertex (c :: cs)[leftmostChildIndex (c :: cs) (k + 1) hk],
        v ≠ TreeVertex.rootVertex _ →
        v ∉ interiorLeftmostVertices _ (k + 1)
          (leftmostChildIndex_spec (c :: cs) (k + 1) hk) →
        eta (.child (leftmostChildIndex (c :: cs) (k + 1) hk) v) =
          lam (.child (leftmostChildIndex (c :: cs) (k + 1) hk) v)) ∧
      (∀ i : Fin (c :: cs).length, i ≠ leftmostChildIndex (c :: cs) (k + 1) hk →
        ∀ v : TreeVertex (c :: cs)[i], eta (.child i v) = lam (.child i v)) := by
  set i₀ := leftmostChildIndex (c :: cs) (k + 1) hk
  constructor
  · intro h
    refine ⟨h .root (by simp [mem_interiorLeftmostVertices_node_succ hk]),
      fun v hvroot hvint ↦ h (.child i₀ v) ?_, fun i hi v ↦ h (.child i v) ?_⟩
    · rw [mem_interiorLeftmostVertices_node_succ hk]
      rintro (h1 | ⟨v', hv', h1⟩)
      · exact hvroot (eq_of_heq (TreeVertex.child.inj h1).2)
      · exact hvint ((eq_of_heq (TreeVertex.child.inj h1).2) ▸ hv')
    · rw [mem_interiorLeftmostVertices_node_succ hk]
      rintro (h1 | ⟨_, _, h1⟩) <;> exact hi (TreeVertex.child.inj h1).1
  · rintro ⟨hroot, hi₀, hother⟩ w hw
    rw [mem_interiorLeftmostVertices_node_succ hk, not_or] at hw
    cases w with
    | root => exact hroot
    | child i v =>
      by_cases hi : i = i₀
      · subst hi; refine hi₀ v (fun h1 ↦ hw.1 (congrArg _ h1)) (fun h1 ↦ hw.2 ⟨v, h1, rfl⟩)
      · exact hother i hi v

private theorem leafRestrictedSum_eq_leaf {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {T : PlaneTree} (hT : T = .node () [])
    (r : Fin n) (ν : LeafVertex T → Fin n) :
    leafRestrictedSum A T r ν =
      if r = ν ⟨TreeVertex.rootVertex T, by subst hT; rfl⟩ then 1 else 0 := by
  subst hT; exact leafRestrictedSum_leaf A r ν

private theorem leafRestrictedSum_fern_succ {K : Type*} [CommRing K] {d m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (k : ℕ) (r : Fin m)
    (ν : LeafVertex (fernTree d (k + 1)) → Fin m) :
    leafRestrictedSum A (fernTree d (k + 1)) r ν =
      ∏ i : Fin (fernTree d k :: List.replicate (d - 1) (OrderedTree.node () [])).length,
        ∑ x : Fin m, A r x * leafRestrictedSum A
          (fernTree d k :: List.replicate (d - 1) (OrderedTree.node () []))[i] x
          (fun v ↦ ν ⟨.child i v.1, by simp [v.2]⟩) :=
  leafRestrictedSum_node A (List.cons_ne_nil _ _) r ν

private theorem fern_rootLeafSum_step {K : Type*} [CommRing K] {d m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (k : ℕ)
    (r : Fin m) (ν : LeafVertex (fernTree d (k + 1)) → Fin m) :
    leafRestrictedSum A (fernTree d (k + 1)) r ν =
      (∑ x : Fin m, A r x *
        leafRestrictedSum A (fernTree d k) x (fun w ↦ ν (fernChild0Leaf w))) *
        ∏ q : Fin (d - 1), A r (ν (fernReplicateLeaf d k q)) := by
  rw [leafRestrictedSum_fern_succ A k r ν]
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  have hlen_rep : (List.replicate (d - 1) (OrderedTree.node () [])).length = d - 1 :=
    List.length_replicate
  refine congrArg₂ (· * ·) rfl (Finset.prod_nbij' (fun q ↦ q.cast hlen_rep)
    (fun q ↦ q.cast hlen_rep.symm) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦ ?_)
  have htree_eq : (List.replicate (d - 1) (OrderedTree.node () []))[q.1] =
      OrderedTree.node () [] := List.getElem_replicate (by simpa using q.2)
  simp [leafRestrictedSum_eq_leaf A htree_eq]
  rfl

private theorem rootVertex_not_mem_interior {T : PlaneTree} {n : ℕ} (hn : n ≤ T.height) :
    TreeVertex.rootVertex T ∉ interiorLeftmostVertices T n hn := by
  intro hmem
  obtain ⟨j, hj0, _, hj_eq⟩ := (mem_interiorLeftmostVertices hn _).mp hmem
  have hj_ne : j ≠ 0 := Fin.ne_of_val_ne (Nat.ne_of_gt hj0)
  have hinj := leftmostPath_injective T n hn
  rw [← leftmostPath_zero T n hn] at hj_eq
  exact hj_ne (hinj hj_eq)

private def nonLeftmostEdges (T : PlaneTree) (n : ℕ) (hn : n ≤ T.height) :
    Finset (TreeEdge T) :=
  Finset.univ.filter fun e : TreeEdge T ↦
    e.parent ≠ TreeVertex.rootVertex T ∧
    e.parent ∉ interiorLeftmostVertices T n hn ∧
    e.child ≠ TreeVertex.rootVertex T ∧
    e.child ∉ interiorLeftmostVertices T n hn

private theorem mem_nonLeftmostEdges {T : PlaneTree} {n : ℕ} (hn : n ≤ T.height)
    (e : TreeEdge T) :
    e ∈ nonLeftmostEdges T n hn ↔
      e.parent ≠ TreeVertex.rootVertex T ∧
      e.parent ∉ interiorLeftmostVertices T n hn ∧
      e.child ≠ TreeVertex.rootVertex T ∧
      e.child ∉ interiorLeftmostVertices T n hn := by
  simp [nonLeftmostEdges]

private theorem prod_nonLeftmostEdges_succ {K : Type*} [CommRing K] {d m : ℕ}
    (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin m) K)
    {c : PlaneTree} {cs : List PlaneTree} (hlen : (c :: cs).length = d)
    {k : ℕ} (hk : k + 2 ≤ (OrderedTree.node () (c :: cs)).height)
    (lam : LabeledPlaneTree (OrderedTree.node () (c :: cs)) m) :
    (∏ e ∈ nonLeftmostEdges (.node () (c :: cs)) (k + 2) hk, edgeWeight A lam e) =
      (∏ e ∈ nonLeftmostEdges (c :: cs)[leftmostChildIndex (c :: cs) (k + 1) hk] (k + 1)
          (leftmostChildIndex_spec (c :: cs) (k + 1) hk),
        edgeWeight A (fun v ↦ lam (.child (leftmostChildIndex (c :: cs) (k + 1) hk) v)) e) *
      ∏ q : Fin (d - 1),
        treeWeight A (c :: cs)[otherChildIndex hd hlen (leftmostChildIndex (c :: cs) (k + 1) hk) q]
          (fun v ↦ lam (.child
            (otherChildIndex hd hlen (leftmostChildIndex (c :: cs) (k + 1) hk) q) v)) := by
  set i₀ := leftmostChildIndex (c :: cs) (k + 1) hk
  set hk' := leftmostChildIndex_spec (c :: cs) (k + 1) hk
  rw [nonLeftmostEdges, edge_filter_node_split A (c :: cs) lam _ (fun i ↦ by simp),
    prod_univ_split_at hd hlen i₀]
  congr 1
  · refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_nonLeftmostEdges,
      TreeEdge.parent_subtree, TreeEdge.child_subtree, TreeVertex.rootVertex_node, ne_eq,
      reduceCtorEq, not_false_eq_true, true_and]
    have hmem_iff : ∀ v : TreeVertex (c :: cs)[i₀],
        (TreeVertex.child i₀ v ∈ interiorLeftmostVertices (.node () (c :: cs)) (k + 2) hk) ↔
          (v = TreeVertex.rootVertex (c :: cs)[i₀] ∨
            v ∈ interiorLeftmostVertices (c :: cs)[i₀] (k + 1) hk') := by
      intro v
      rw [mem_interiorLeftmostVertices_node_succ hk]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (eq_of_heq (TreeVertex.child.inj h1).2))
        (fun ⟨v', hv', h1⟩ ↦ Or.inr ((eq_of_heq (TreeVertex.child.inj h1).2) ▸ hv')),
        fun h ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ rfl)) (fun hv ↦ Or.inr ⟨v, hv, rfl⟩)⟩
    rw [hmem_iff e.parent, hmem_iff e.child, not_or, not_or]; tauto
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    set j := otherChildIndex hd hlen i₀ q
    have hnot_mem : ∀ v : TreeVertex (c :: cs)[j],
        TreeVertex.child j v ∉ interiorLeftmostVertices (.node () (c :: cs)) (k + 2) hk := by
      intro v hv
      rw [mem_interiorLeftmostVertices_node_succ hk] at hv
      rcases hv with h1 | ⟨_, _, h1⟩ <;>
        exact otherChildIndex_ne hd hlen i₀ q (TreeVertex.child.inj h1).1
    have hfilt_all : (Finset.univ.filter fun e : TreeEdge (c :: cs)[j] ↦
        (TreeEdge.subtree j e).parent ≠ TreeVertex.rootVertex (.node () (c :: cs)) ∧
        (TreeEdge.subtree j e).parent ∉ interiorLeftmostVertices (.node () (c :: cs)) (k + 2) hk ∧
        (TreeEdge.subtree j e).child ≠ TreeVertex.rootVertex (.node () (c :: cs)) ∧
        (TreeEdge.subtree j e).child ∉ interiorLeftmostVertices (.node () (c :: cs)) (k + 2) hk) =
        Finset.univ := by
      ext e
      simp [hnot_mem]
    rw [hfilt_all]; rfl

private theorem split_sum_sameOutsideLeftmostPath_succ {K : Type*} [CommRing K] {d m : ℕ}
    (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin m) K)
    {c : PlaneTree} {cs : List PlaneTree} (hlen : (c :: cs).length = d)
    {k : ℕ} (hk : k + 2 ≤ (OrderedTree.node () (c :: cs)).height)
    (lam : LabeledPlaneTree (OrderedTree.node () (c :: cs)) m) :
    (∑ eta ∈ Finset.univ.filter
      (SameOutsideLeftmostPath (.node () (c :: cs)) (k + 2) hk lam),
      treeWeight A (.node () (c :: cs)) eta) =
      ∑ x : Fin m,
        (∑ eta₀ ∈ (Finset.univ : Finset
            (LabeledPlaneTree (c :: cs)[leftmostChildIndex (c :: cs) (k + 1) hk] m)).filter
          (SameOutsideLeftmostPath (c :: cs)[leftmostChildIndex (c :: cs) (k + 1) hk] (k + 1)
            (leftmostChildIndex_spec (c :: cs) (k + 1) hk)
            (updateRoot (fun v ↦ lam (.child (leftmostChildIndex (c :: cs) (k + 1) hk) v)) x)),
          A (lam .root) x *
            treeWeight A (c :: cs)[leftmostChildIndex (c :: cs) (k + 1) hk] eta₀) *
        (∏ q : Fin (d - 1),
          A (lam .root) (lam (.child
            (otherChildIndex hd hlen (leftmostChildIndex (c :: cs) (k + 1) hk) q)
            (TreeVertex.rootVertex
              (c :: cs)[otherChildIndex hd hlen (leftmostChildIndex (c :: cs) (k + 1) hk) q])))) *
        (∏ q : Fin (d - 1),
          treeWeight A
            (c :: cs)[otherChildIndex hd hlen (leftmostChildIndex (c :: cs) (k + 1) hk) q]
            (fun v ↦ lam (.child
              (otherChildIndex hd hlen (leftmostChildIndex (c :: cs) (k + 1) hk) q) v))) := by
  set i₀ := leftmostChildIndex (c :: cs) (k + 1) hk
  set hk' := leftmostChildIndex_spec (c :: cs) (k + 1) hk
  let lam₀ : LabeledPlaneTree (c :: cs)[i₀] m := fun v ↦ lam (.child i₀ v)
  have hsplit : (∑ eta ∈ Finset.univ.filter
      (SameOutsideLeftmostPath (.node () (c :: cs)) (k + 2) hk lam),
      treeWeight A (.node () (c :: cs)) eta) =
      ∑ eta₀ ∈ (Finset.univ : Finset (LabeledPlaneTree (c :: cs)[i₀] m)).filter
        (fun eta₀ ↦ ∀ v : TreeVertex (c :: cs)[i₀], v ≠ TreeVertex.rootVertex (c :: cs)[i₀] →
          v ∉ interiorLeftmostVertices (c :: cs)[i₀] (k + 1) hk' → eta₀ v = lam₀ v),
        A (lam .root) (eta₀ (TreeVertex.rootVertex (c :: cs)[i₀])) *
          treeWeight A (c :: cs)[i₀] eta₀ *
          ((∏ q : Fin (d - 1), A (lam .root) (lam (.child (otherChildIndex hd hlen i₀ q)
            (TreeVertex.rootVertex (c :: cs)[otherChildIndex hd hlen i₀ q])))) *
          (∏ q : Fin (d - 1), treeWeight A (c :: cs)[otherChildIndex hd hlen i₀ q]
            (fun v ↦ lam (.child (otherChildIndex hd hlen i₀ q) v)))) :=
    Finset.sum_nbij' (fun eta v ↦ eta (.child i₀ v))
      (fun eta₀ ↦ (labeledTreeEquiv (c :: cs) m).symm
        (lam .root, fun i v ↦ if h : i = i₀ then eta₀ (h ▸ v) else lam (.child i v)))
      (fun eta heta ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((sameOutsideLeftmostPath_node_succ hk lam eta).mp (Finset.mem_filter.mp heta).2).2.1⟩)
      (fun eta₀ heta₀ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sameOutsideLeftmostPath_node_succ hk lam _).mpr ⟨rfl,
          fun v hv1 hv2 ↦ by
            simp only [labeledTreeEquiv_symm_child]
            split_ifs with h
            · exact (Finset.mem_filter.mp heta₀).2 v hv1 hv2
            · exact absurd rfl h,
          fun i hi v ↦ by
            simp only [labeledTreeEquiv_symm_child]
            split_ifs with h
            · exact absurd h hi
            · rfl⟩⟩)
      (fun eta heta ↦ by
        have hs := (sameOutsideLeftmostPath_node_succ hk lam eta).mp (Finset.mem_filter.mp heta).2
        funext w; cases w with
        | root => rw [labeledTreeEquiv_symm_root]; exact hs.1.symm
        | child i v =>
          rw [labeledTreeEquiv_symm_child]
          split_ifs with hi
          · subst hi; rfl
          · exact (hs.2.2 i hi v).symm)
      (fun eta₀ _ ↦ by
        funext v; rw [labeledTreeEquiv_symm_child]
        split_ifs with h
        · rfl
        · exact absurd rfl h)
      (fun eta heta ↦ by
        have hs := (sameOutsideLeftmostPath_node_succ hk lam eta).mp (Finset.mem_filter.mp heta).2
        rw [treeWeight_node, prod_univ_split_at hd hlen i₀]
        congr 1
        · rw [hs.1]
        · rw [Finset.prod_mul_distrib]
          congr 1
          · refine Finset.prod_congr rfl fun q _ ↦ ?_
            rw [hs.1, hs.2.2 _ (otherChildIndex_ne hd hlen i₀ q)]
          · refine Finset.prod_congr rfl fun q _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
            simp [edgeWeight, hs.2.2 _ (otherChildIndex_ne hd hlen i₀ q)])
  rw [hsplit, ← Finset.sum_mul,
    ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (g := fun eta₀ : LabeledPlaneTree (c :: cs)[i₀] m ↦
        eta₀ (TreeVertex.rootVertex (c :: cs)[i₀])) (fun _ _ ↦ Finset.mem_univ _)]
  have hroot_not_mem := rootVertex_not_mem_interior hk'
  have hfib : ∀ x ∈ (Finset.univ : Finset (Fin m)),
      (∑ eta₀ ∈ ((Finset.univ : Finset (LabeledPlaneTree (c :: cs)[i₀] m)).filter
        (fun eta₀ ↦ ∀ v : TreeVertex (c :: cs)[i₀], v ≠ TreeVertex.rootVertex (c :: cs)[i₀] →
          v ∉ interiorLeftmostVertices (c :: cs)[i₀] (k + 1) hk' → eta₀ v = lam₀ v)).filter
        (fun eta₀ ↦ eta₀ (TreeVertex.rootVertex (c :: cs)[i₀]) = x),
        A (lam .root) (eta₀ (TreeVertex.rootVertex (c :: cs)[i₀])) *
          treeWeight A (c :: cs)[i₀] eta₀) =
      ∑ eta₀ ∈ (Finset.univ : Finset (LabeledPlaneTree (c :: cs)[i₀] m)).filter
        (SameOutsideLeftmostPath (c :: cs)[i₀] (k + 1) hk' (updateRoot lam₀ x)),
        A (lam .root) x * treeWeight A (c :: cs)[i₀] eta₀ := by
    intro x _
    have hfilt_same : ((Finset.univ : Finset (LabeledPlaneTree (c :: cs)[i₀] m)).filter
        (fun eta₀ ↦ ∀ v : TreeVertex (c :: cs)[i₀], v ≠ TreeVertex.rootVertex (c :: cs)[i₀] →
          v ∉ interiorLeftmostVertices (c :: cs)[i₀] (k + 1) hk' → eta₀ v = lam₀ v)).filter
        (fun eta₀ ↦ eta₀ (TreeVertex.rootVertex (c :: cs)[i₀]) = x) =
        (Finset.univ : Finset (LabeledPlaneTree (c :: cs)[i₀] m)).filter
          (SameOutsideLeftmostPath (c :: cs)[i₀] (k + 1) hk' (updateRoot lam₀ x)) := by
      ext eta₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SameOutsideLeftmostPath]
      constructor
      · rintro ⟨h1, h2⟩ v hv
        by_cases hvr : v = TreeVertex.rootVertex (c :: cs)[i₀]
        · subst hvr; rw [h2, updateRoot_root]
        · rw [h1 v hvr hv, updateRoot_of_ne lam₀ x hvr]
      · intro h; exact ⟨fun v hvr hv ↦ by rw [h v hv, updateRoot_of_ne lam₀ x hvr],
          by rw [h _ hroot_not_mem, updateRoot_root]⟩
    rw [hfilt_same]
    refine Finset.sum_congr rfl fun eta₀ heta₀ ↦ ?_
    rw [(Finset.mem_filter.mp heta₀).2 _ hroot_not_mem, updateRoot_root]
  rw [Finset.sum_congr rfl hfib, Finset.sum_mul]; simp_rw [← mul_assoc]; rfl

private theorem fern_factorization_succ {K : Type*} [CommRing K] {d m : ℕ}
    (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin m) K) :
    ∀ (k : ℕ) (T : PlaneTree) (hT : IsDRegular d T) (hk : k + 1 ≤ T.height)
      (lam : LabeledPlaneTree T m),
      ∑ eta ∈ Finset.univ.filter (SameOutsideLeftmostPath T (k + 1) hk lam),
        treeWeight A T eta =
        rootLeafSum A (fernTree d (k + 1)) (inducedFernLabeling hd T hT hk lam) *
          ∏ e ∈ nonLeftmostEdges T (k + 1) hk, edgeWeight A lam e
  | 0, .node () [], _, hk, _ => by simp only [OrderedTree.height_leaf] at hk; omega
  | 0, .node () (c :: cs), hT, hk, lam => by
    have hreg := (isDRegular_node_iff d (c :: cs)).mp hT
    have hlen : (c :: cs).length = d := hreg.1.elim id (fun h ↦ by simp at h)
    set i₀ := leftmostChildIndex (c :: cs) 0 hk
    rw [show Finset.univ.filter (SameOutsideLeftmostPath (.node () (c :: cs)) 1 hk lam) = {lam} by
      ext eta; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        SameOutsideLeftmostPath, interiorLeftmostVertices_one, Finset.notMem_empty,
        not_false_eq_true, forall_true_left]
      exact ⟨fun h ↦ funext h, fun h v ↦ congrFun h v⟩,
      Finset.sum_singleton, treeWeight_node, Finset.prod_mul_distrib]
    have hfern : rootLeafSum A (fernTree d 1)
        (inducedFernLabeling hd (.node () (c :: cs)) hT hk lam) =
        ∏ i : Fin (c :: cs).length,
          A (lam .root) (lam (.child i (TreeVertex.rootVertex (c :: cs)[i]))) := by
      rw [rootLeafSum_eq_leafRestrictedSum, inducedFernLabeling_root, TreeVertex.rootVertex_node,
        fern_rootLeafSum_step]
      have hleaf0 : (fun w : LeafVertex (fernTree d 0) ↦
          inducedFernLabeling hd (.node () (c :: cs)) hT hk lam
            ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩) =
          fun _ ↦ lam (.child i₀ (TreeVertex.rootVertex (c :: cs)[i₀])) := by
        ext ⟨w, _⟩; cases w with | root => rfl | child i => exact Fin.elim0 i
      rw [show (∑ x : Fin m, A (lam .root) x * leafRestrictedSum A (fernTree d 0) x _) =
          A (lam .root) (lam (.child i₀ (TreeVertex.rootVertex (c :: cs)[i₀]))) by
        rw [hleaf0]; simp [fernTree_zero]]
      exact (prod_univ_split_at hd hlen i₀
        (fun i ↦ A (lam .root) (lam (.child i (TreeVertex.rootVertex (c :: cs)[i]))))).symm
    rw [hfern]; congr 1
    rw [nonLeftmostEdges, edge_filter_node_split A (c :: cs) lam _ (fun i ↦ by simp)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (Finset.univ.filter fun e : TreeEdge (c :: cs)[i] ↦
        (TreeEdge.subtree i e).parent ≠ TreeVertex.rootVertex (.node () (c :: cs)) ∧
        (TreeEdge.subtree i e).parent ∉ interiorLeftmostVertices (.node () (c :: cs)) 1 hk ∧
        (TreeEdge.subtree i e).child ≠ TreeVertex.rootVertex (.node () (c :: cs)) ∧
        (TreeEdge.subtree i e).child ∉ interiorLeftmostVertices (.node () (c :: cs)) 1 hk) =
        Finset.univ by ext e; simp]; rfl
  | k + 1, .node () [], _, hk, _ => by simp only [OrderedTree.height_leaf] at hk; omega
  | k + 1, .node () (c :: cs), hT, hk, lam => by
    have hreg := (isDRegular_node_iff d (c :: cs)).mp hT
    have hlen : (c :: cs).length = d := hreg.1.elim id (fun h ↦ by simp at h)
    set i₀ := leftmostChildIndex (c :: cs) (k + 1) hk
    have hk' : k + 1 ≤ (c :: cs)[i₀].height := leftmostChildIndex_spec (c :: cs) (k + 1) hk
    have hc₀ : IsDRegular d (c :: cs)[i₀] := hreg.2 (c :: cs)[i₀] (List.getElem_mem _)
    let lam₀ : LabeledPlaneTree (c :: cs)[i₀] m := fun v ↦ lam (.child i₀ v)
    let g₀ : K := ∏ e ∈ nonLeftmostEdges (c :: cs)[i₀] (k + 1) hk', edgeWeight A lam₀ e
    rw [split_sum_sameOutsideLeftmostPath_succ hd A hlen hk lam,
      prod_nonLeftmostEdges_succ hd A hlen hk lam]
    have hsub : ∀ x : Fin m,
        (∑ eta₀ ∈ (Finset.univ : Finset (LabeledPlaneTree (c :: cs)[i₀] m)).filter
          (SameOutsideLeftmostPath (c :: cs)[i₀] (k + 1) hk'
            (updateRoot (fun v ↦ lam (.child i₀ v)) x)),
          A (lam .root) x * treeWeight A (c :: cs)[i₀] eta₀) =
        A (lam .root) x * rootLeafSum A (fernTree d (k + 1))
          (inducedFernLabeling hd (c :: cs)[i₀] hc₀ hk' (updateRoot lam₀ x)) * g₀ := by
      intro x
      rw [← Finset.mul_sum, fern_factorization_succ hd A k _ hc₀ hk' (updateRoot lam₀ x)]
      have hg₀_eq : (∏ e ∈ nonLeftmostEdges (c :: cs)[i₀] (k + 1) hk',
          edgeWeight A (updateRoot lam₀ x) e) = g₀ := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have he' := (mem_nonLeftmostEdges hk' e).mp he
        simp only [edgeWeight_apply, updateRoot_of_ne lam₀ x he'.1,
          updateRoot_of_ne lam₀ x he'.2.2.1]
      rw [hg₀_eq, mul_assoc]
    rw [Finset.sum_congr rfl fun x _ ↦ by dsimp only [lam₀, g₀] at hsub; rw [hsub x]]
    simp_rw [← Finset.sum_mul]
    have hrhs_fern : rootLeafSum A (fernTree d (k + 2))
        (inducedFernLabeling hd (.node () (c :: cs)) hT hk lam) =
        (∑ x : Fin m, A (lam .root) x * rootLeafSum A (fernTree d (k + 1))
          (inducedFernLabeling hd (c :: cs)[i₀] hc₀ hk' (updateRoot lam₀ x))) *
        ∏ q : Fin (d - 1), A (lam .root) (lam (.child (otherChildIndex hd hlen i₀ q)
          (TreeVertex.rootVertex (c :: cs)[otherChildIndex hd hlen i₀ q]))) := by
      rw [rootLeafSum_eq_leafRestrictedSum, inducedFernLabeling_root, TreeVertex.rootVertex_node,
        fern_rootLeafSum_step]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
      rw [rootLeafSum_eq_leafRestrictedSum, inducedFernLabeling_root, updateRoot_root]
      congr 1; funext w; rw [inducedFernLabeling_child0]
      exact (inducedFernLabeling_updateRoot_leaf hd (c :: cs)[i₀] hc₀ hk' lam₀ x w).symm
    rw [hrhs_fern]; ring

/-- Lemma 2 (``): for `1 ≤ d`, `1 ≤ n`, a `d`-regular plane tree
`T` of height at least `n`, and a vertex labeling `lam`, summing `treeWeight A T eta` over all
labelings `eta` agreeing with `lam` outside `interiorLeftmostVertices T n hn` factors as
`rootLeafSum A (fernTree d n) (inducedFernLabeling hd T hT hn lam)` times the product of
`edgeWeight A lam e` over all edges `e` of `T` not incident to the root or
`interiorLeftmostVertices T n hn`. -/
theorem fern_factorization {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn₀ : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K)
    (T : PlaneTree) (hT : IsDRegular d T) (hn : n ≤ T.height)
    (lam : LabeledPlaneTree T m) :
    ∑ eta ∈ Finset.univ.filter (SameOutsideLeftmostPath T n hn lam),
      treeWeight A T eta =
      rootLeafSum A (fernTree d n) (inducedFernLabeling hd T hT hn lam) *
        ∏ e ∈ Finset.univ.filter (fun e : TreeEdge T ↦
          e.parent ≠ TreeVertex.rootVertex T ∧
          e.parent ∉ interiorLeftmostVertices T n hn ∧
          e.child ≠ TreeVertex.rootVertex T ∧
          e.child ∉ interiorLeftmostVertices T n hn),
          edgeWeight A lam e := by
  cases n with | zero => omega | succ k => exact fern_factorization_succ hd A k T hT hn lam

end FernFactorization

/-! ### 4. Row-Scaled and Tuple-Scaled Matrices on Fern Trees -/

section FernMatrixEntries

/-- Row-scaled matrix $B_{u,v} = A_{u,v} A_{u,l}^{d-1}$. -/
def rowScaledMatrix {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (l : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u v ↦ A u v * A u l ^ (d - 1)

/-- Definitional characterization of `rowScaledMatrix`. -/
theorem rowScaledMatrix_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (l : Fin n) :
    rowScaledMatrix A d l = Matrix.of fun u v ↦ A u v * A u l ^ (d - 1) := rfl

/-- Entry evaluation of `rowScaledMatrix`. -/
@[simp, grind =]
theorem rowScaledMatrix_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (l u v : Fin n) :
    rowScaledMatrix A d l u v = A u v * A u l ^ (d - 1) := rfl

/-- Tuple-scaled matrix $M(s)_{u,v} = A_{u,v} \prod_{q=0}^{d-2} A_{u, s_q}$. -/
def tupleScaledMatrix {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (s : Fin (d - 1) → Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u v ↦ A u v * ∏ q : Fin (d - 1), A u (s q)

/-- Definitional characterization of `tupleScaledMatrix`. -/
theorem tupleScaledMatrix_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (s : Fin (d - 1) → Fin n) :
    tupleScaledMatrix A s = Matrix.of fun u v ↦ A u v * ∏ q : Fin (d - 1), A u (s q) := rfl

/-- Entry evaluation of `tupleScaledMatrix`. -/
@[simp, grind =]
theorem tupleScaledMatrix_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (s : Fin (d - 1) → Fin n) (u v : Fin n) :
    tupleScaledMatrix A s u v = A u v * ∏ q : Fin (d - 1), A u (s q) := rfl

/-- Constant tuple scaling recovers `rowScaledMatrix`. -/
theorem tupleScaledMatrix_const {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (l : Fin n) :
    tupleScaledMatrix A (fun _ : Fin (d - 1) ↦ l) = rowScaledMatrix A d l := by
  ext u v
  simp [tupleScaledMatrix_apply, rowScaledMatrix_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Root-leaf labeling of `fernTree d n` specified by root label `r`, $(d-1)$-tuples `t k`
along the leftmost path, and endpoint leaf label `vn`. -/
def fernTupleRootLeaf (d : ℕ) : (n : ℕ) → {m : ℕ} →
    Fin m → (Fin n → Fin (d - 1) → Fin m) → Fin m →
    RootLeafLabeledTree (fernTree d n) m
  | 0, _, r, _, _, _ => r
  | _ + 1, _, r, _, _, ⟨.root, _⟩ => r
  | k + 1, _, _, t, vn, ⟨.child ⟨0, _⟩ w, hv⟩ =>
    fernTupleRootLeaf d k vn (fun j : Fin k ↦ t j.succ) vn
      ⟨w, TreeVertex.isRootOrLeaf_of_isLeaf hv⟩
  | _ + 1, _, _, t, _, ⟨.child ⟨q + 1, hq⟩ _, _⟩ =>
    have hq' : q < d - 1 := by
      simp only [List.length_cons, List.length_replicate, Nat.add_lt_add_iff_right] at hq
      exact hq
    t 0 ⟨q, hq'⟩

/-- Root-leaf labeling $\mu(i, j, l)$ of `fernTree d n` assigning `i` to the root, `j` to the
leftmost leaf $v_n$, and `l` to all remaining leaves. -/
def fernMu (d n : ℕ) {m : ℕ} (i j l : Fin m) : RootLeafLabeledTree (fernTree d n) m :=
  fernTupleRootLeaf d n i (fun _ _ ↦ l) j

private theorem fernTupleRootLeaf_child0 (d k : ℕ) {m : ℕ}
    (r : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m)
    (w : LeafVertex (fernTree d k)) :
    fernTupleRootLeaf d (k + 1) r t vn
      ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩ =
      fernTupleRootLeaf d k vn (fun j : Fin k ↦ t j.succ) vn
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ := rfl

private theorem fernTupleRootLeaf_replicateLeaf (d k : ℕ) {m : ℕ}
    (r : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m) (q : Fin (d - 1)) :
    fernTupleRootLeaf d (k + 1) r t vn ⟨(fernReplicateLeaf d k q).1,
      TreeVertex.isRootOrLeaf_of_isLeaf (fernReplicateLeaf d k q).2⟩ = t 0 q := rfl

private theorem fernTupleRootLeaf_succ_leaf_indep (d k : ℕ) {m : ℕ}
    (x₁ x₂ : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m)
    (w : LeafVertex (fernTree d (k + 1))) :
    fernTupleRootLeaf d (k + 1) x₁ t vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
      fernTupleRootLeaf d (k + 1) x₂ t vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ := by
  rcases w with ⟨w, hw⟩
  cases w with
  | root => exact absurd hw Bool.false_ne_true
  | child idx => rcases idx with ⟨_ | _⟩ <;> rfl

private theorem rootLeafSum_fernTupleRootLeaf_succ {K : Type*} [CommRing K] {d m : ℕ}
    (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin m) K) :
    ∀ (k : ℕ) (r : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m),
      rootLeafSum A (fernTree d (k + 1)) (fernTupleRootLeaf d (k + 1) r t vn) =
        ((List.ofFn fun j : Fin (k + 1) ↦ tupleScaledMatrix A (t j)).prod) r vn
  | 0, r, t, vn => by
    rw [rootLeafSum_eq_leafRestrictedSum,
      show fernTupleRootLeaf d 1 r t vn ⟨TreeVertex.rootVertex (fernTree d 1),
        TreeVertex.isRootOrLeaf_rootVertex (fernTree d 1)⟩ = r from rfl,
      fern_rootLeafSum_step,
      show (∑ x : Fin m, A r x * leafRestrictedSum A (fernTree d 0) x
        (fun w ↦ fernTupleRootLeaf d 1 r t vn
          ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩)) =
        A r vn by
        rw [show (fun w : LeafVertex (fernTree d 0) ↦ fernTupleRootLeaf d 1 r t vn
          ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩) =
          fun _ ↦ vn from rfl]
        simp [fernTree_zero]]
    simp_rw [fernTupleRootLeaf_replicateLeaf]; simp [List.ofFn_succ, tupleScaledMatrix_apply]
  | k + 1, r, t, vn => by
    rw [rootLeafSum_eq_leafRestrictedSum,
      show fernTupleRootLeaf d (k + 2) r t vn ⟨TreeVertex.rootVertex (fernTree d (k + 2)),
        TreeVertex.isRootOrLeaf_rootVertex (fernTree d (k + 2))⟩ = r from rfl,
      fern_rootLeafSum_step,
      show (∑ x : Fin m, A r x * leafRestrictedSum A (fernTree d (k + 1)) x
        (fun w : LeafVertex (fernTree d (k + 1)) ↦ fernTupleRootLeaf d (k + 2) r t vn
          ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩)) =
        ∑ x : Fin m, A r x *
          ((List.ofFn fun j : Fin (k + 1) ↦ tupleScaledMatrix A (t j.succ)).prod) x vn by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
        have hih := rootLeafSum_fernTupleRootLeaf_succ hd A k x (fun j : Fin (k + 1) ↦ t j.succ) vn
        rw [rootLeafSum_eq_leafRestrictedSum] at hih
        rw [show (fun w : LeafVertex (fernTree d (k + 1)) ↦ fernTupleRootLeaf d (k + 2) r t vn
            ⟨(fernChild0Leaf w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Leaf w).2⟩) =
            (fun w : LeafVertex (fernTree d (k + 1)) ↦
              fernTupleRootLeaf d (k + 1) x (fun j : Fin (k + 1) ↦ t j.succ) vn
                ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩) by
          funext w; rw [fernTupleRootLeaf_child0]
          exact fernTupleRootLeaf_succ_leaf_indep d k vn x (fun j : Fin (k + 1) ↦ t j.succ) vn w]
        exact hih]
    conv_rhs => rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [fernTupleRootLeaf_replicateLeaf, tupleScaledMatrix_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring

/-- General tuple-labeled fern weight identity: for `1 ≤ d` and `1 ≤ n`, `rootLeafSum` on
`fernTree d n` with labeling `fernTupleRootLeaf d n r t vn` equals the `(r, vn)`-entry of the
product of the tuple-scaled matrices `tupleScaledMatrix A (t k)`. -/
theorem rootLeafSum_fernTupleRootLeaf {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K)
    (r : Fin m) (t : Fin n → Fin (d - 1) → Fin m) (vn : Fin m) :
    rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t vn) =
      ((List.ofFn fun k : Fin n ↦ tupleScaledMatrix A (t k)).prod) r vn := by
  cases n with | zero => omega | succ k => exact rootLeafSum_fernTupleRootLeaf_succ hd A k r t vn

/-- Lemma 4 (``): for `1 ≤ d` and `1 ≤ n`,
`rootLeafSum A (fernTree d n) (fernMu d n i j l) = (rowScaledMatrix A d l ^ n) i j`. -/
theorem rootLeafSum_fernMu {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K)
    (i j l : Fin m) :
    rootLeafSum A (fernTree d n) (fernMu d n i j l) =
      (rowScaledMatrix A d l ^ n) i j := by
  rw [fernMu, rootLeafSum_fernTupleRootLeaf hd hn A i (fun _ _ ↦ l) j]
  simp [tupleScaledMatrix_const, List.ofFn_const]

end FernMatrixEntries

end Papers.arxiv_2111_03771

end
