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

public import PaperLib.RingTheory.Jacobian.Birational
public import Papers.arxiv_2111_03771.DegreeLinearDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal Inverse of Degree $d$-Linear Maps via Rooted Plane Trees

This module formalizes the Jacobian Conjecture truncation framework and rooted plane tree power
series expansion of the formal compositional inverse of a degree $d$-linear map from Sections 1
and 2 of Mario DeFranco, *"On the Jacobian Conjecture and ideal membership for degree $d$-linear
maps"* (`arXiv:2111.03771`), together with the $d = 1$ divergence counterexample:

1. **Leaf multi-degrees and leaf monomials**: multi-degree `leafMultidegree lam` of leaf labels,
   monomial product identity `prod_leafVertex_X_eq_monomial`, total degree formula
   `degree_leafMultidegree`, and leaf-count equivalence `card_leafVertex_eq_numLeaves`.
2. **Height bound and finite enumeration of $d$-regular trees**: strict bound
   `height_lt_numLeaves_of_isDRegular` ($h(T) < |\mathrm{Leaves}(T)|$ for $d \ge 2$) and explicit
   finite exhaustion `dRegularTreesLeHeight d h` (`mem_dRegularTreesLeHeight_iff`).
3. **Formal tree power series, formal inverse identity, and Section 1 truncation bridge**:
   formal series `degLinearTreeSeries A d i`, infinite-sum coefficient identity
   `coeff_degLinearTreeSeries_eq_finsum`, recursive tree factorization
   `degLinearTreeSeries_eq_X_add_pow`, compositional inverse identities
   `substComp_degLinearPowerSeries_degLinearTreeSeries` and
   `substComp_degLinearTreeSeries_degLinearPowerSeries`, formal inverse identification
   `formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries` (with coefficient corollary
   `coeff_formalCoordInv_degLinearPowerSeries_eq_finsum`), pointwise complex Jacobian
   equivalence `degLinearJacobian_eq_one_iff_eval`, polynomial truncation
   `hasPolyInverse_degLinearPolyMap_of_finite_support`, and conditional polynomial invertibility
   `hasPolyInverse_degLinearPolyMap_of_jacobianConjecture`.
4. **$d = 1$ divergence counterexample**: explicit $2 \times 2$ complex matrix
   `errataDegOneMatrix` satisfying `degLinearJacobian errataDegOneMatrix 1 = 1` and
   `MvPowerSeries.IsFormalCoordAuto (degLinearPowerSeries errataDegOneMatrix 1)` whose $d = 1$
   tree-summand family at the linear multi-degree $e_0$ has infinite support
   (`infinite_support_degOne_treeSummand`).

## Main declarations

- `leafMultidegree`, `prod_leafVertex_X_eq_monomial`, `degree_leafMultidegree`,
  `card_leafVertex_eq_numLeaves`, `one_le_numLeaves`: leaf multi-degrees, leaf counts, and
  coordinate monomial products.
- `height_lt_numLeaves_of_isDRegular`, `dRegularTreesLeHeight`, `mem_dRegularTreesLeHeight_iff`:
  height bound for $d \ge 2$ and finite sets of $d$-regular plane trees of bounded height.
- `degLinearTreeSeries`, `coeff_degLinearTreeSeries_eq_finsum`, `constantCoeff_degLinearTreeSeries`,
  `degLinearTreeSeries_eq_X_add_pow`, `substComp_degLinearPowerSeries_degLinearTreeSeries`,
  `substComp_degLinearTreeSeries_degLinearPowerSeries`,
  `formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries`,
  `coeff_formalCoordInv_degLinearPowerSeries_eq_finsum`: formal tree power series and formal
  compositional inverse of `degLinearPowerSeries A d` for $2 \le d$.
- `degLinearJacobian_eq_one_iff_eval`, `hasPolyInverse_degLinearPolyMap_of_finite_support`,
  `hasPolyInverse_degLinearPolyMap_of_jacobianConjecture`, `nonVacFiniteSupportMatrix`,
  `nonVac_finite_support_and_jacobian`: Section 1 Jacobian Conjecture bridge, formal-inverse
  truncation to a polynomial inverse, and non-vacuity witness on $\mathbb{C}^2$.
- `errataDegOneMatrix`, `degLinearJacobian_errataDegOneMatrix`,
  `isFormalCoordAuto_errataDegOneMatrix`, `infinite_support_degOne_treeSummand`: $d = 1$ formal
  series divergence witness on $\mathbb{C}^2$ with unit Jacobian determinant.

## Source correspondence

- `main.tex` (`arXiv:2111.03771`):
  - Section 1, Eq. `` and truncation discussion (`main.tex:50-58`):
    `degLinearJacobian_eq_one_iff_eval`, `hasPolyInverse_degLinearPolyMap_of_finite_support`,
    `hasPolyInverse_degLinearPolyMap_of_jacobianConjecture`.
  - Section 2, Lemma 1 (``, Eq. ``, `main.tex:134-159`):
    `degLinearTreeSeries`, `coeff_degLinearTreeSeries_eq_finsum`,
    `degLinearTreeSeries_eq_X_add_pow`, `substComp_degLinearPowerSeries_degLinearTreeSeries`,
    `formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries`,
    `coeff_formalCoordInv_degLinearPowerSeries_eq_finsum`.

## Formalization Notes

- Section 2, Lemma 1 (`main.tex:134-148`): under the standing hypothesis $d, n \ge 1$ of
  Section 1 (`main.tex:62`), the formal tree sum over $d$-regular rooted plane trees requires
  $2 \le d$. When $d = 1$, unary chain trees (`fernTree 1 m`) have height $m$ and a single leaf for
  every $m \in \mathbb{N}$, so infinitely many $1$-regular trees contribute nonzero terms to the
  same linear monomial even when $\mathrm{Jac}(f) = 1$; this is witnessed on $\mathbb{C}^2$ by
  `errataDegOneMatrix`, `degLinearJacobian_errataDegOneMatrix`,
  `isFormalCoordAuto_errataDegOneMatrix`, and `infinite_support_degOne_treeSummand`.
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Leaf Multi-Degrees, Leaf Counts, and Leaf Monomials -/

section LeafMultidegree

/-- Multi-degree in `Fin n →₀ ℕ` recording the multiplicity of each label in `Fin n` among the
leaves of a labeled plane tree `(T, lam)`. -/
noncomputable def leafMultidegree {T : PlaneTree} {n : ℕ}
    (lam : LabeledPlaneTree T n) : Fin n →₀ ℕ :=
  ∑ v : LeafVertex T, Finsupp.single (lam v.1) 1

/-- Definitional characterization of `leafMultidegree`. -/
theorem leafMultidegree_def {T : PlaneTree} {n : ℕ} (lam : LabeledPlaneTree T n) :
    leafMultidegree lam = ∑ v : LeafVertex T, Finsupp.single (lam v.1) 1 := by
  rfl

private theorem prod_X_finset_eq_monomial {K : Type*} [CommRing K] {T : PlaneTree} {n : ℕ}
    (lam : LabeledPlaneTree T n) (s : Finset (LeafVertex T)) :
    (∏ v ∈ s, (MvPowerSeries.X (lam v.1) : MvPowerSeries (Fin n) K)) =
      MvPowerSeries.monomial (∑ v ∈ s, Finsupp.single (lam v.1) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [MvPowerSeries.monomial_zero_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, one_mul]

/-- The product of coordinate power series `MvPowerSeries.X (lam v.1)` over all leaf vertices `v`
of `T` equals the unit-coefficient monomial of multi-degree `leafMultidegree lam`. -/
theorem prod_leafVertex_X_eq_monomial {K : Type*} [CommRing K] {T : PlaneTree} {n : ℕ}
    (lam : LabeledPlaneTree T n) :
    (∏ v : LeafVertex T, (MvPowerSeries.X (lam v.1) : MvPowerSeries (Fin n) K)) =
      MvPowerSeries.monomial (leafMultidegree lam) 1 := by
  rw [leafMultidegree_def]
  exact prod_X_finset_eq_monomial lam Finset.univ

/-- The total degree of `leafMultidegree lam` equals the cardinality of `LeafVertex T`. -/
theorem degree_leafMultidegree {T : PlaneTree} {n : ℕ} (lam : LabeledPlaneTree T n) :
    (leafMultidegree lam).degree = Fintype.card (LeafVertex T) := by
  rw [leafMultidegree_def, map_sum]
  simp [Finsupp.degree_single]

private def leafVertexLeafEquiv : LeafVertex (.node () []) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.root, TreeVertex.isLeaf_root []⟩
  left_inv v := by
    rcases v with ⟨w, hw⟩
    cases w with
    | root => rfl
    | child i => exact Fin.elim0 i
  right_inv | () => rfl

private def leafVertexNodeEquiv {cs : List PlaneTree} (hcs : cs ≠ []) :
    LeafVertex (.node () cs) ≃ (q : Fin cs.length) × LeafVertex cs[q] where
  toFun
    | ⟨.root, hv⟩ =>
      False.elim (hcs (List.isEmpty_iff.mp ((TreeVertex.isLeaf_root cs).symm.trans hv)))
    | ⟨.child q w, hv⟩ => ⟨q, ⟨w, (TreeVertex.isLeaf_child q w).symm.trans hv⟩⟩
  invFun p := ⟨.child p.1 p.2.1, (TreeVertex.isLeaf_child p.1 p.2.1).trans p.2.2⟩
  left_inv
    | ⟨.root, hv⟩ =>
      False.elim (hcs (List.isEmpty_iff.mp ((TreeVertex.isLeaf_root cs).symm.trans hv)))
    | ⟨.child _ _, _⟩ => rfl
  right_inv | ⟨_, ⟨_, _⟩⟩ => rfl

private theorem sum_fin_getElem_eq_map_sum {α : Type*} (f : α → ℕ) :
    ∀ cs : List α, (∑ q : Fin cs.length, f cs[q]) = (cs.map f).sum
  | [] => by simp
  | c :: cs => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [Fin.sum_univ_succ]
    exact congrArg (f c + ·) (sum_fin_getElem_eq_map_sum f cs)

/-- The finite type `LeafVertex T` of leaf vertices of a rooted plane tree `T` has cardinality
equal to `T.numLeaves`. -/
theorem card_leafVertex_eq_numLeaves (T : PlaneTree) :
    Fintype.card (LeafVertex T) = T.numLeaves := by
  induction T using OrderedTree.ind with
  | node u cs ih =>
    rcases u with ⟨⟩
    cases cs with
    | nil =>
      rw [Fintype.card_congr leafVertexLeafEquiv, Fintype.card_unit, OrderedTree.numLeaves_leaf]
    | cons c cs =>
      have hcs : c :: cs ≠ [] := List.cons_ne_nil c cs
      rw [Fintype.card_congr (leafVertexNodeEquiv hcs), Fintype.card_sigma,
        OrderedTree.numLeaves_node_of_ne_nil () hcs, ← sum_fin_getElem_eq_map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ ih (c :: cs)[q] (List.getElem_mem _)

/-- Every rooted plane tree has at least one leaf, equivalently `1 ≤ Fintype.card (LeafVertex T)`
and `1 ≤ T.numLeaves`. -/
theorem one_le_numLeaves (T : PlaneTree) : 1 ≤ T.numLeaves := by
  rw [← card_leafVertex_eq_numLeaves]
  exact T.one_le_numLeaves.trans_eq (card_leafVertex_eq_numLeaves T).symm

private theorem leafMultidegree_leaf {n : ℕ} (lam : LabeledPlaneTree (.node () []) n) :
    leafMultidegree lam = Finsupp.single (lam .root) 1 := by
  rw [leafMultidegree_def, Fintype.sum_equiv leafVertexLeafEquiv
    (fun v ↦ Finsupp.single (lam v.1) 1) (fun _ ↦ Finsupp.single (lam .root) 1)]
  · simp
  · rintro ⟨w, hw⟩
    cases w with
    | root => rfl
    | child i => exact Fin.elim0 i

private theorem leafMultidegree_node {cs : List PlaneTree} (hcs : cs ≠ []) {n : ℕ}
    (lam : LabeledPlaneTree (.node () cs) n) :
    leafMultidegree lam = ∑ q : Fin cs.length, leafMultidegree (fun w ↦ lam (.child q w)) := by
  rw [leafMultidegree_def,
    Fintype.sum_equiv (leafVertexNodeEquiv hcs) (fun v ↦ Finsupp.single (lam v.1) 1)
      (fun p ↦ Finsupp.single (lam (.child p.1 p.2.1)) 1)
      (fun v ↦ by
        rcases v with ⟨w, hw⟩
        cases w with
        | root =>
          exact False.elim (hcs (List.isEmpty_iff.mp ((TreeVertex.isLeaf_root cs).symm.trans hw)))
        | child q w => rfl),
    Fintype.sum_sigma]
  rfl

end LeafMultidegree

/-! ### 2. Height Bound and Finite Enumeration of $d$-Regular Plane Trees -/

section BoundedRegularTrees

/-- Every $d$-regular rooted plane tree with $2 \le d$ has edge-length height strictly smaller than
its leaf count: $h(T) < |\mathrm{Leaves}(T)|$. -/
theorem height_lt_numLeaves_of_isDRegular {d : ℕ} (hd : 2 ≤ d) {T : PlaneTree}
    (hT : IsDRegular d T) : T.height < T.numLeaves := by
  induction T using OrderedTree.ind with
  | node u cs ih =>
    rcases u with ⟨⟩
    cases cs with
    | nil => simp
    | cons c cs =>
      have hne : c :: cs ≠ [] := List.cons_ne_nil c cs
      obtain ⟨hlen_or, hreg⟩ := (isDRegular_node_iff d (c :: cs)).mp hT
      have hlen : (c :: cs).length = d := hlen_or.elim id (fun h0 ↦ by simp at h0)
      have hpos : 1 ≤ (OrderedTree.node () (c :: cs)).height := by
        rw [OrderedTree.height_node_of_ne_nil () hne]; omega
      have hk : ((OrderedTree.node () (c :: cs)).height - 1) + 1 ≤
          (OrderedTree.node () (c :: cs)).height := by omega
      let i₀ : Fin (c :: cs).length :=
        leftmostChildIndex (c :: cs) ((OrderedTree.node () (c :: cs)).height - 1) hk
      have hi₀_ge : (OrderedTree.node () (c :: cs)).height - 1 ≤ (c :: cs)[i₀].height :=
        leftmostChildIndex_spec (c :: cs) _ hk
      have hi₀_lt : (c :: cs)[i₀].height < (OrderedTree.node () (c :: cs)).height :=
        OrderedTree.height_child_lt_of_mem (List.getElem_mem _)
      have hi₀_ih : (c :: cs)[i₀].height < (c :: cs)[i₀].numLeaves :=
        ih (c :: cs)[i₀] (List.getElem_mem _) (hreg _ (List.getElem_mem _))
      let i₁ : Fin (c :: cs).length :=
        if i₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi₁_ne : i₁ ≠ i₀ := by
        intro heq
        have hval := congrArg Fin.val heq
        by_cases h0 : i₀.1 = 0
        · simp [i₁, h0] at hval
        · simp [i₁, h0] at hval
          exact h0 hval.symm
      have hi₁_pos : 1 ≤ (c :: cs)[i₁].numLeaves := OrderedTree.one_le_numLeaves _
      have hpair_le : (c :: cs)[i₀].numLeaves + (c :: cs)[i₁].numLeaves ≤
          ∑ q : Fin (c :: cs).length, (c :: cs)[q].numLeaves := by
        let f : Fin (c :: cs).length → ℕ := fun q ↦ (c :: cs)[q].numLeaves
        change f i₀ + f i₁ ≤ ∑ q : Fin (c :: cs).length, f q
        rw [← Finset.sum_pair hi₁_ne.symm]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hnode_lt : (OrderedTree.node () (c :: cs)).height <
          (c :: cs)[i₀].numLeaves + (c :: cs)[i₁].numLeaves := by
        omega
      rw [OrderedTree.numLeaves_node_of_ne_nil () hne, ← sum_fin_getElem_eq_map_sum]
      exact hnode_lt.trans_le hpair_le

/-- Finite set of all $d$-regular rooted plane trees of edge-length height at most `h`
(for $1 \le d$). -/
def dRegularTreesLeHeight (d : ℕ) : ℕ → Finset PlaneTree
  | 0 => {.node () []}
  | h + 1 =>
    insert (.node () [])
      ((Finset.univ : Finset (Fin d → dRegularTreesLeHeight d h)).image
        fun f ↦ .node () (List.ofFn fun q ↦ (f q).1))

/-- At height bound `0`, `dRegularTreesLeHeight d 0` consists solely of the single-vertex leaf. -/
@[simp, grind =]
theorem dRegularTreesLeHeight_zero (d : ℕ) :
    dRegularTreesLeHeight d 0 = {.node () []} := by
  rfl

/-- Recursive unfolding of `dRegularTreesLeHeight d (h + 1)`. -/
theorem dRegularTreesLeHeight_succ (d h : ℕ) :
    dRegularTreesLeHeight d (h + 1) =
      insert (.node () [])
        ((Finset.univ : Finset (Fin d → dRegularTreesLeHeight d h)).image
          fun f ↦ .node () (List.ofFn fun q ↦ (f q).1)) := by
  rfl

private theorem heightList_le_of_forall_le {h : ℕ} :
    ∀ {cs : List PlaneTree}, (∀ c ∈ cs, c.height ≤ h) → OrderedTree.heightList cs ≤ h
  | [], _ => by simp
  | c :: cs, hall => by
    rw [OrderedTree.heightList_cons]
    exact max_le (hall c List.mem_cons_self)
      (heightList_le_of_forall_le fun c' hc' ↦ hall c' (List.mem_cons_of_mem c hc'))

/-- For $1 \le d$, `dRegularTreesLeHeight d h` contains precisely those rooted plane trees `T` that
are $d$-regular and have edge-length height at most `h`. -/
theorem mem_dRegularTreesLeHeight_iff {d : ℕ} (hd : 1 ≤ d) (h : ℕ) (T : PlaneTree) :
    T ∈ dRegularTreesLeHeight d h ↔ IsDRegular d T ∧ T.height ≤ h := by
  induction h generalizing T with
  | zero =>
    rw [dRegularTreesLeHeight_zero, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨isDRegular_leaf d, by simp⟩
    · rintro ⟨_, hh⟩
      rcases T with ⟨u, cs⟩
      rcases u with ⟨⟩
      have hleaf : (OrderedTree.node () cs).IsLeaf :=
        (OrderedTree.height_eq_zero_iff_isLeaf _).mp (Nat.eq_zero_of_le_zero hh)
      rw [OrderedTree.isLeaf_node] at hleaf
      subst hleaf
      rfl
  | succ h ih =>
    rw [dRegularTreesLeHeight_succ, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨f, _, rfl⟩)
      · exact ⟨isDRegular_leaf d, by simp⟩
      · set cs := List.ofFn fun q : Fin d ↦ (f q).1
        have hlen : cs.length = d := List.length_ofFn
        have hne : cs ≠ [] := by intro hnil; rw [hnil, List.length_nil] at hlen; omega
        have hall : ∀ c ∈ cs, IsDRegular d c ∧ c.height ≤ h := by
          intro c hc
          obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hc
          exact (ih (f q).1).mp (f q).2
        refine ⟨(isDRegular_node_iff d cs).mpr ⟨Or.inl hlen, fun c hc ↦ (hall c hc).1⟩, ?_⟩
        rw [OrderedTree.height_node_of_ne_nil () hne]
        have hlist := heightList_le_of_forall_le (h := h) fun c hc ↦ (hall c hc).2
        omega
    · rintro ⟨hT, hh⟩
      rcases T with ⟨u, cs⟩
      rcases u with ⟨⟩
      by_cases hcs : cs = []
      · subst hcs; exact Or.inl rfl
      · right
        obtain ⟨hlen_or, hreg⟩ := (isDRegular_node_iff d cs).mp hT
        have hlen : cs.length = d :=
          hlen_or.elim id (fun h0 ↦ False.elim (hcs (List.length_eq_zero_iff.mp h0)))
        rw [OrderedTree.height_node_of_ne_nil () hcs] at hh
        have hmem_child : ∀ q : Fin d, cs[q.1]'(by omega) ∈ dRegularTreesLeHeight d h := by
          intro q
          have hmem_cs : cs[q.1]'(by omega) ∈ cs := List.getElem_mem _
          have hc_le : (cs[q.1]'(by omega)).height ≤ OrderedTree.heightList cs :=
            OrderedTree.height_le_heightList_of_mem hmem_cs
          exact (ih _).mpr ⟨hreg _ hmem_cs, by omega⟩
        refine ⟨fun q ↦ ⟨cs[q.1]'(by omega), hmem_child q⟩, Finset.mem_univ _, ?_⟩
        congr 1
        exact List.ext_getElem (by simp [hlen]) fun q h1 h2 ↦ by simp

end BoundedRegularTrees

/-! ### 3. Formal Tree Power Series and Formal Compositional Inverse -/

section TreePowerSeries

/-- Formal multivariate power series $\tilde{g}_i(x_1, \ldots, x_n) \in K[[x_1, \ldots, x_n]]$
whose coefficient at $\alpha$ sums $w(T, \lambda)$ over $d$-regular plane trees $T$ of height at
most $\deg(\alpha)$ and labelings $\lambda$ with root label $i$ and leaf multi-degree $\alpha$. -/
noncomputable def degLinearTreeSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) : MvPowerSeries (Fin n) K :=
  fun α ↦
    ∑ T ∈ dRegularTreesLeHeight d α.degree,
      ∑ lam ∈ Finset.univ.filter
        (fun lam : LabeledPlaneTree T n ↦
          lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α),
        treeWeight A T lam

/-- Definitional characterization of `degLinearTreeSeries`. -/
theorem degLinearTreeSeries_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    degLinearTreeSeries A d i =
      fun α ↦
        ∑ T ∈ dRegularTreesLeHeight d α.degree,
          ∑ lam ∈ Finset.univ.filter
            (fun lam : LabeledPlaneTree T n ↦
              lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α),
            treeWeight A T lam := by
  rfl

/-- Coefficient of $x^\alpha$ in `degLinearTreeSeries A d i`. -/
@[simp, grind =]
theorem coeff_degLinearTreeSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (degLinearTreeSeries A d i) =
      ∑ T ∈ dRegularTreesLeHeight d α.degree,
        ∑ lam ∈ Finset.univ.filter
          (fun lam : LabeledPlaneTree T n ↦
            lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α),
          treeWeight A T lam := by
  rfl

/-- Every component of `degLinearTreeSeries A d` has zero constant term, since every rooted plane
tree has at least one leaf whereas multi-degree `0` has degree `0`. -/
theorem constantCoeff_degLinearTreeSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    MvPowerSeries.constantCoeff (degLinearTreeSeries A d i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degLinearTreeSeries]
  refine Finset.sum_eq_zero fun T _ ↦ Finset.sum_eq_zero fun lam hlam ↦ ?_
  have hdeg := congrArg Finsupp.degree (Finset.mem_filter.mp hlam).2.2
  rw [degree_leafMultidegree, card_leafVertex_eq_numLeaves, map_zero] at hdeg
  have hpos := OrderedTree.one_le_numLeaves T
  omega

private theorem coeff_C_treeWeight_mul_prod_X {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {T : PlaneTree} (lam : LabeledPlaneTree T n)
    (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α
        (MvPowerSeries.C (treeWeight A T lam) *
          ∏ v : LeafVertex T, MvPowerSeries.X (lam v.1)) =
      if leafMultidegree lam = α then treeWeight A T lam else 0 := by
  rw [prod_leafVertex_X_eq_monomial, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
  split_ifs with h1 h2 h2
  · exact mul_one _
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · exact mul_zero _

/-- For $2 \le d$, each coefficient `MvPowerSeries.coeff α (degLinearTreeSeries A d i)` equals the
finitely supported `finsum` (`∑ᶠ`) of the tree-monomial coefficients over all $d$-regular labeled
plane trees with root labeled `i`. -/
theorem coeff_degLinearTreeSeries_eq_finsum {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (degLinearTreeSeries A d i) =
      ∑ᶠ (pl : { pl : Σ T : PlaneTree, LabeledPlaneTree T n //
          IsDRegular d pl.1 ∧ pl.2 (TreeVertex.rootVertex pl.1) = i }),
        MvPowerSeries.coeff α (MvPowerSeries.C (treeWeight A pl.1.1 pl.1.2) *
          ∏ v : LeafVertex pl.1.1, MvPowerSeries.X (pl.1.2 v.1)) := by
  have hd1 : 1 ≤ d := by omega
  let Idx := { pl : Σ T : PlaneTree, LabeledPlaneTree T n //
    IsDRegular d pl.1 ∧ pl.2 (TreeVertex.rootVertex pl.1) = i }
  let S : Finset (Σ T : PlaneTree, LabeledPlaneTree T n) :=
    (dRegularTreesLeHeight d α.degree).sigma fun T ↦
      Finset.univ.filter fun lam : LabeledPlaneTree T n ↦
        lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α
  have hS_valid : ∀ p ∈ S, IsDRegular d p.1 ∧ p.2 (TreeVertex.rootVertex p.1) = i := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hT, hlam⟩
    exact ⟨((mem_dRegularTreesLeHeight_iff hd1 α.degree p.1).mp hT).1,
      (Finset.mem_filter.mp hlam).2.1⟩
  let emb : { p // p ∈ S } ↪ Idx :=
    ⟨fun q ↦ ⟨q.1, hS_valid q.1 q.2⟩,
      fun q₁ q₂ hq ↦ Subtype.ext (congrArg (fun x : Idx ↦ x.1) hq)⟩
  let F : Finset Idx := S.attach.map emb
  let term : Idx → K := fun pl ↦
    MvPowerSeries.coeff α (MvPowerSeries.C (treeWeight A pl.1.1 pl.1.2) *
      ∏ v : LeafVertex pl.1.1, MvPowerSeries.X (pl.1.2 v.1))
  have hsupp : Function.support term ⊆ (F : Set Idx) := by
    intro pl hpl
    rw [Function.mem_support] at hpl
    dsimp only [term] at hpl
    rw [coeff_C_treeWeight_mul_prod_X] at hpl
    have hleaf : leafMultidegree pl.1.2 = α := by
      by_contra hne
      simp [hne] at hpl
    have hnum : pl.1.1.numLeaves = α.degree := by
      rw [← card_leafVertex_eq_numLeaves, ← degree_leafMultidegree pl.1.2, hleaf]
    have hht : pl.1.1.height ≤ α.degree :=
      Nat.le_of_lt ((height_lt_numLeaves_of_isDRegular hd pl.2.1).trans_eq hnum)
    have hmemS : pl.1 ∈ S :=
      Finset.mem_sigma.mpr ⟨(mem_dRegularTreesLeHeight_iff hd1 α.degree pl.1.1).mpr
        ⟨pl.2.1, hht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pl.2.2, hleaf⟩⟩
    rw [Finset.mem_coe]
    exact Finset.mem_map.mpr ⟨⟨pl.1, hmemS⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  change MvPowerSeries.coeff α (degLinearTreeSeries A d i) = ∑ᶠ pl : Idx, term pl
  rw [finsum_eq_sum_of_support_subset term hsupp, Finset.sum_map]
  have hattach : (∑ q ∈ S.attach, term (emb q)) = ∑ p ∈ S, treeWeight A p.1 p.2 := by
    have hcongr : (∑ q ∈ S.attach, term (emb q)) = ∑ q ∈ S.attach, treeWeight A q.1.1 q.1.2 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [emb, term]
      have hleaf_q : leafMultidegree q.1.2 = α :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp q.2).2).2.2
      rw [coeff_C_treeWeight_mul_prod_X]
      split_ifs with hne
      · rfl
      · exact absurd hleaf_q hne
    exact hcongr.trans (Finset.sum_attach S fun p ↦ treeWeight A p.1 p.2)
  rw [hattach, coeff_degLinearTreeSeries]
  exact (Finset.sum_sigma (dRegularTreesLeHeight d α.degree)
    (fun T ↦ Finset.univ.filter fun lam : LabeledPlaneTree T n ↦
      lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α)
    fun p ↦ treeWeight A p.1 p.2).symm

private theorem coeff_degLinearTreeSeries_eq_sum_of_le {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (α : Fin n →₀ ℕ)
    {H : ℕ} (hH : α.degree ≤ H + 1) :
    MvPowerSeries.coeff α (degLinearTreeSeries A d i) =
      ∑ T ∈ dRegularTreesLeHeight d H,
        ∑ lam ∈ Finset.univ.filter
          (fun lam : LabeledPlaneTree T n ↦
            lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α),
          treeWeight A T lam := by
  have hd1 : 1 ≤ d := by omega
  let inner : PlaneTree → K := fun T ↦
    ∑ lam ∈ Finset.univ.filter
      (fun lam : LabeledPlaneTree T n ↦
        lam (TreeVertex.rootVertex T) = i ∧ leafMultidegree lam = α),
      treeWeight A T lam
  have hvanish : ∀ {T : PlaneTree}, IsDRegular d T → inner T ≠ 0 →
      T.height < α.degree := by
    intro T hT hne
    obtain ⟨lam, hlam, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hdeg := congrArg Finsupp.degree (Finset.mem_filter.mp hlam).2.2
    rw [degree_leafMultidegree, card_leafVertex_eq_numLeaves] at hdeg
    exact (height_lt_numLeaves_of_isDRegular hd hT).trans_eq hdeg
  let M := max α.degree H
  have hsub₁ : dRegularTreesLeHeight d α.degree ⊆ dRegularTreesLeHeight d M := by
    intro T hT
    obtain ⟨hreg, hht⟩ := (mem_dRegularTreesLeHeight_iff hd1 α.degree T).mp hT
    exact (mem_dRegularTreesLeHeight_iff hd1 M T).mpr ⟨hreg, hht.trans (le_max_left _ _)⟩
  have hsub₂ : dRegularTreesLeHeight d H ⊆ dRegularTreesLeHeight d M := by
    intro T hT
    obtain ⟨hreg, hht⟩ := (mem_dRegularTreesLeHeight_iff hd1 H T).mp hT
    exact (mem_dRegularTreesLeHeight_iff hd1 M T).mpr ⟨hreg, hht.trans (le_max_right _ _)⟩
  rw [coeff_degLinearTreeSeries]
  change ∑ T ∈ dRegularTreesLeHeight d α.degree, inner T =
    ∑ T ∈ dRegularTreesLeHeight d H, inner T
  have heq₁ : ∑ T ∈ dRegularTreesLeHeight d α.degree, inner T =
      ∑ T ∈ dRegularTreesLeHeight d M, inner T := by
    refine Finset.sum_subset hsub₁ fun T hTM hTnot ↦ ?_
    by_contra hne
    obtain ⟨hreg, -⟩ := (mem_dRegularTreesLeHeight_iff hd1 M T).mp hTM
    have hlt := hvanish hreg hne
    exact hTnot ((mem_dRegularTreesLeHeight_iff hd1 α.degree T).mpr ⟨hreg, hlt.le⟩)
  have heq₂ : ∑ T ∈ dRegularTreesLeHeight d H, inner T =
      ∑ T ∈ dRegularTreesLeHeight d M, inner T := by
    refine Finset.sum_subset hsub₂ fun T hTM hTnot ↦ ?_
    by_contra hne
    obtain ⟨hreg, -⟩ := (mem_dRegularTreesLeHeight_iff hd1 M T).mp hTM
    have hlt := hvanish hreg hne
    exact hTnot ((mem_dRegularTreesLeHeight_iff hd1 H T).mpr ⟨hreg, by omega⟩)
  exact heq₁.trans heq₂.symm

private noncomputable def finsuppAntidiagTuple {n : ℕ} :
    (m : ℕ) → (Fin n →₀ ℕ) → Finset (Fin m → (Fin n →₀ ℕ))
  | 0, α => if α = 0 then {fun q ↦ Fin.elim0 q} else ∅
  | m + 1, α =>
    (Finset.antidiagonal α).biUnion fun p ↦
      (finsuppAntidiagTuple m p.2).image fun β ↦ Fin.cons (α := fun _ ↦ Fin n →₀ ℕ) p.1 β

private theorem mem_finsuppAntidiagTuple {n : ℕ} :
    ∀ (m : ℕ) (α : Fin n →₀ ℕ) (β : Fin m → (Fin n →₀ ℕ)),
      β ∈ finsuppAntidiagTuple m α ↔ ∑ q : Fin m, β q = α
  | 0, α, β => by
    dsimp [finsuppAntidiagTuple]
    split_ifs with hα
    · subst hα
      simp only [Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, iff_true]
      ext q; exact Fin.elim0 q
    · simp [Ne.symm hα]
  | m + 1, α, β => by
    dsimp [finsuppAntidiagTuple]
    simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image,
      mem_finsuppAntidiagTuple m]
    constructor
    · rintro ⟨⟨a, b⟩, rfl, γ, rfl, rfl⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp [Fin.cons_succ]
    · intro hsum
      refine ⟨(β 0, ∑ q : Fin m, β q.succ), ?_, fun q ↦ β q.succ, rfl, ?_⟩
      · rwa [← Fin.sum_univ_succ]
      · ext q; cases q using Fin.cases <;> rfl

private theorem coeff_pow_eq_sum_finsuppAntidiagTuple {K : Type*} [CommRing K] {n : ℕ}
    (P : MvPowerSeries (Fin n) K) :
    ∀ (m : ℕ) (α : Fin n →₀ ℕ),
      MvPowerSeries.coeff α (P ^ m) =
        ∑ β ∈ finsuppAntidiagTuple m α, ∏ q : Fin m, MvPowerSeries.coeff (β q) P
  | 0, α => by
    rw [pow_zero, MvPowerSeries.coeff_one]
    dsimp [finsuppAntidiagTuple]
    split_ifs with hα <;> simp
  | m + 1, α => by
    rw [pow_succ', MvPowerSeries.coeff_mul]
    dsimp [finsuppAntidiagTuple]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hinj : Function.Injective
          (fun β : Fin m → (Fin n →₀ ℕ) ↦ Fin.cons (α := fun _ ↦ Fin n →₀ ℕ) p.1 β) := by
        intro β₁ β₂ h
        funext q
        simpa [Fin.cons_succ] using congrFun h q.succ
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), coeff_pow_eq_sum_finsuppAntidiagTuple P m p.2,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp
    · intro p₁ _ p₂ _ hpne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro β hβ₁ hβ₂
      obtain ⟨γ₁, hγ₁, rfl⟩ := Finset.mem_image.mp hβ₁
      obtain ⟨γ₂, hγ₂, hcons⟩ := Finset.mem_image.mp hβ₂
      have hp1 : p₁.1 = p₂.1 := by simpa using (congrFun hcons 0).symm
      have hγ_eq : γ₁ = γ₂ := by
        funext q
        exact (by simpa [Fin.cons_succ] using congrFun hcons q.succ : γ₂ q = γ₁ q).symm
      have hp2 : p₁.2 = p₂.2 := by
        rw [← (mem_finsuppAntidiagTuple m p₁.2 γ₁).mp hγ₁,
          ← (mem_finsuppAntidiagTuple m p₂.2 γ₂).mp hγ₂, hγ_eq]
      exact hpne (Prod.ext hp1 hp2)

private noncomputable def childWeightSum {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (β : Fin n →₀ ℕ) (T : PlaneTree) : K :=
  ∑ lam ∈ Finset.univ.filter (fun lam : LabeledPlaneTree T n ↦ leafMultidegree lam = β),
    A i (lam (TreeVertex.rootVertex T)) * treeWeight A T lam

private theorem treeWeight_sum_leaf {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (α : Fin n →₀ ℕ) :
    (∑ lam ∈ Finset.univ.filter
        (fun lam : LabeledPlaneTree (.node () []) n ↦
          lam (TreeVertex.rootVertex (.node () [])) = i ∧ leafMultidegree lam = α),
        treeWeight A (.node () []) lam) =
      MvPowerSeries.coeff α (MvPowerSeries.X i) := by
  have hchar : ∀ lam : LabeledPlaneTree (.node () []) n,
      (lam (TreeVertex.rootVertex (.node () [])) = i ∧ leafMultidegree lam = α) ↔
        (α = Finsupp.single i 1 ∧ lam = fun _ ↦ i) := by
    intro lam
    rw [TreeVertex.rootVertex_node, leafMultidegree_leaf]
    constructor
    · rintro ⟨hr, hl⟩
      refine ⟨by rw [← hl, hr], ?_⟩
      funext w; cases w with | root => exact hr | child q => exact Fin.elim0 q
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  rw [MvPowerSeries.coeff_X]
  split_ifs with hα
  · have hfilt : (Finset.univ.filter
        (fun lam : LabeledPlaneTree (.node () []) n ↦
          lam (TreeVertex.rootVertex (.node () [])) = i ∧ leafMultidegree lam = α)) =
        {fun _ ↦ i} := by
      ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hchar lam]
      exact and_iff_right hα
    rw [hfilt, Finset.sum_singleton, treeWeight_node]
    simp
  · have hfilt : (Finset.univ.filter
        (fun lam : LabeledPlaneTree (.node () []) n ↦
          lam (TreeVertex.rootVertex (.node () [])) = i ∧ leafMultidegree lam = α)) = ∅ := by
      ext lam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hchar lam]
      exact fun ⟨h, _⟩ ↦ hα h
    rw [hfilt, Finset.sum_empty]

private theorem treeWeight_sum_node {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {cs : List PlaneTree} (hcs : cs ≠ [])
    (i : Fin n) (α : Fin n →₀ ℕ) :
    (∑ lam ∈ Finset.univ.filter
        (fun lam : LabeledPlaneTree (.node () cs) n ↦
          lam (TreeVertex.rootVertex (.node () cs)) = i ∧ leafMultidegree lam = α),
        treeWeight A (.node () cs) lam) =
      ∑ β ∈ finsuppAntidiagTuple cs.length α,
        ∏ q : Fin cs.length, childWeightSum A i (β q) cs[q] := by
  have hbij : (∑ lam ∈ Finset.univ.filter
        (fun lam : LabeledPlaneTree (.node () cs) n ↦
          lam (TreeVertex.rootVertex (.node () cs)) = i ∧ leafMultidegree lam = α),
        treeWeight A (.node () cs) lam) =
      ∑ g ∈ Finset.univ.filter
        (fun g : (q : Fin cs.length) → LabeledPlaneTree cs[q] n ↦
          ∑ q : Fin cs.length, leafMultidegree (g q) = α),
        ∏ q : Fin cs.length,
          A i (g q (TreeVertex.rootVertex cs[q])) * treeWeight A cs[q] (g q) := by
    refine (Finset.sum_nbij'
      (fun g : (q : Fin cs.length) → LabeledPlaneTree cs[q] n ↦
        (labeledTreeEquiv cs n).symm (i, g))
      (fun lam q w ↦ lam (.child q w))
      (fun g hg ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
        rw [leafMultidegree_node hcs]
        exact (Finset.mem_filter.mp hg).2)
      (fun lam hlam ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hl := (Finset.mem_filter.mp hlam).2.2
        rwa [leafMultidegree_node hcs] at hl)
      (fun g _ ↦ by ext q w; simp)
      (fun lam hlam ↦ by
        have hr : lam .root = i := by simpa using (Finset.mem_filter.mp hlam).2.1
        ext w; cases w with
        | root => simp [hr]
        | child q v => simp)
      (fun g _ ↦ by
        rw [treeWeight_node]
        simp)).symm
  rw [hbij,
    ← Finset.sum_fiberwise_of_maps_to (t := finsuppAntidiagTuple cs.length α)
      (g := fun g : (q : Fin cs.length) → LabeledPlaneTree cs[q] n ↦
        fun q ↦ leafMultidegree (g q))
      (fun g hg ↦ (mem_finsuppAntidiagTuple cs.length α _).mpr (Finset.mem_filter.mp hg).2)]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβ_sum : ∑ q : Fin cs.length, β q = α :=
    (mem_finsuppAntidiagTuple cs.length α β).mp hβ
  let S : ∀ q : Fin cs.length, Finset (LabeledPlaneTree cs[q] n) := fun q ↦
    Finset.univ.filter (fun lam : LabeledPlaneTree cs[q] n ↦ leafMultidegree lam = β q)
  have hfilt_pi : (Finset.univ.filter
        (fun g : (q : Fin cs.length) → LabeledPlaneTree cs[q] n ↦
          ∑ q : Fin cs.length, leafMultidegree (g q) = α)).filter
        (fun g ↦ (fun q ↦ leafMultidegree (g q)) = β) =
      Fintype.piFinset S := by
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    exact ⟨fun h q ↦ h.2 q, fun h ↦ ⟨by simp [h, hβ_sum], h⟩⟩
  rw [hfilt_pi, ← Finset.prod_univ_sum S
    (fun q lam ↦ A i (lam (TreeVertex.rootVertex cs[q])) * treeWeight A cs[q] lam)]
  rfl

private theorem treeWeight_sum_node_ofFn {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 1 ≤ d) (A : Matrix (Fin n) (Fin n) K) (h : Fin d → PlaneTree)
    (i : Fin n) (α : Fin n →₀ ℕ) :
    (∑ lam ∈ Finset.univ.filter
        (fun lam : LabeledPlaneTree (.node () (List.ofFn h)) n ↦
          lam (TreeVertex.rootVertex (.node () (List.ofFn h))) = i ∧ leafMultidegree lam = α),
        treeWeight A (.node () (List.ofFn h)) lam) =
      ∑ β ∈ finsuppAntidiagTuple d α,
        ∏ q : Fin d, childWeightSum A i (β q) (h q) := by
  have hlen : (List.ofFn h).length = d := List.length_ofFn
  have hcs : List.ofFn h ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen; omega
  rw [treeWeight_sum_node A hcs i α]
  let e : Fin (List.ofFn h).length ≃ Fin d := finCongr hlen
  refine Finset.sum_nbij' (fun β q ↦ β (e.symm q)) (fun β' q ↦ β' (e q))
    (fun β hβ ↦ (mem_finsuppAntidiagTuple d α _).mpr ?_)
    (fun β' hβ' ↦ (mem_finsuppAntidiagTuple (List.ofFn h).length α _).mpr ?_)
    (fun β _ ↦ by ext q; simp)
    (fun β' _ ↦ by ext q; simp)
    (fun β _ ↦ ?_)
  · rw [← (mem_finsuppAntidiagTuple (List.ofFn h).length α β).mp hβ]
    exact Equiv.sum_comp e.symm β
  · rw [← (mem_finsuppAntidiagTuple d α β').mp hβ']
    exact Equiv.sum_comp e β'
  · refine (Equiv.prod_comp e.symm fun q ↦
      childWeightSum A i (β q) (List.ofFn h)[q]).symm.trans ?_
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hget : (List.ofFn h)[(e.symm q).1] = h q := by
      simp [e]
    exact congrArg (childWeightSum A i (β (e.symm q))) hget

private theorem sum_childWeightSum_eq_coeff {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (i : Fin n)
    {H : ℕ} {β : Fin n →₀ ℕ} (hβ : β.degree ≤ H + 1) :
    (∑ T ∈ dRegularTreesLeHeight d H, childWeightSum A i β T) =
      MvPowerSeries.coeff β
        (∑ j : Fin n, MvPowerSeries.C (A i j) * degLinearTreeSeries A d j) := by
  have hterm : ∀ T : PlaneTree,
      childWeightSum A i β T =
        ∑ j : Fin n, A i j *
          ∑ lam ∈ Finset.univ.filter
            (fun lam : LabeledPlaneTree T n ↦
              lam (TreeVertex.rootVertex T) = j ∧ leafMultidegree lam = β),
            treeWeight A T lam := by
    intro T
    rw [childWeightSum,
      ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)))
        (g := fun lam : LabeledPlaneTree T n ↦ lam (TreeVertex.rootVertex T))
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun lam hlam ↦ by rw [(Finset.mem_filter.mp hlam).2]),
      ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext lam
    simp [and_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, MvPowerSeries.coeff_C_mul,
    coeff_degLinearTreeSeries_eq_sum_of_le hd A j β hβ]

/-- Recursive tree factorization of `degLinearTreeSeries`: for $2 \le d$,
$\tilde{g}_i = X_i + (\sum_j A_{i,j} \tilde{g}_j)^d$. -/
theorem degLinearTreeSeries_eq_X_add_pow {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    degLinearTreeSeries A d i =
      MvPowerSeries.X i +
        (∑ j : Fin n, MvPowerSeries.C (A i j) * degLinearTreeSeries A d j) ^ d := by
  have hd1 : 1 ≤ d := by omega
  ext α
  set H := α.degree
  rw [map_add, coeff_degLinearTreeSeries_eq_sum_of_le hd A i α (H := H + 1) (by omega),
    dRegularTreesLeHeight_succ]
  have hnot_mem : (.node () [] : PlaneTree) ∉
      (Finset.univ : Finset (Fin d → dRegularTreesLeHeight d H)).image
        (fun f ↦ .node () (List.ofFn fun q ↦ (f q).1)) := by
    rw [Finset.mem_image]
    rintro ⟨f, _, hf⟩
    have hcs : List.ofFn (fun q : Fin d ↦ (f q).1) = [] := by injection hf
    have hlen := congrArg List.length hcs
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  have hinj : Function.Injective
      (fun f : Fin d → dRegularTreesLeHeight d H ↦
        (.node () (List.ofFn fun q ↦ (f q).1) : PlaneTree)) := by
    intro f₁ f₂ hf
    have hlist : List.ofFn (fun q : Fin d ↦ (f₁ q).1) =
        List.ofFn (fun q : Fin d ↦ (f₂ q).1) := by injection hf
    funext q
    have hget := congrArg (fun l : List PlaneTree ↦ l[q.1]?) hlist
    simp only [List.getElem?_ofFn, q.2, ↓reduceDIte, Option.some.injEq] at hget
    exact Subtype.ext hget
  rw [Finset.sum_insert hnot_mem, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    treeWeight_sum_leaf A i α]
  congr 1
  simp_rw [treeWeight_sum_node_ofFn hd1 A _ i α]
  rw [Finset.sum_comm, coeff_pow_eq_sum_finsuppAntidiagTuple]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβ_sum : ∑ q : Fin d, β q = α := (mem_finsuppAntidiagTuple d α β).mp hβ
  have hβ_deg : ∀ q : Fin d, (β q).degree ≤ H + 1 := by
    intro q
    have hle : (β q).degree ≤ ∑ q' : Fin d, (β q').degree :=
      Finset.single_le_sum (f := fun q' : Fin d ↦ (β q').degree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
    have htot : (∑ q' : Fin d, (β q').degree) = H := by
      rw [← map_sum Finsupp.degree, hβ_sum]
    omega
  rw [← Fintype.prod_sum
    (fun q (T : dRegularTreesLeHeight d H) ↦ childWeightSum A i (β q) T.1)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_coe_sort (dRegularTreesLeHeight d H) (fun T ↦ childWeightSum A i (β q) T)]
  exact sum_childWeightSum_eq_coeff hd A i (hβ_deg q)

/-- Right compositional inverse identity: for $2 \le d$, substituting `degLinearTreeSeries A d`
into `degLinearPowerSeries A d` yields the identity coordinate tuple `MvPowerSeries.X`. -/
theorem substComp_degLinearPowerSeries_degLinearTreeSeries {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) :
    MvPowerSeries.substComp (degLinearPowerSeries A d) (degLinearTreeSeries A d) =
      MvPowerSeries.X := by
  have hg₀ : ∀ j : Fin n, MvPowerSeries.constantCoeff (degLinearTreeSeries A d j) = 0 :=
    constantCoeff_degLinearTreeSeries A d
  have hgs : MvPowerSeries.HasSubst (degLinearTreeSeries A d) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hg₀
  funext i
  rw [MvPowerSeries.substComp_apply, degLinearPowerSeries_apply_eq,
    ← MvPowerSeries.substAlgHom_apply hgs, map_sub, map_pow, map_sum,
    MvPowerSeries.substAlgHom_X]
  have hlin : (∑ j : Fin n,
        (MvPowerSeries.substAlgHom hgs) (MvPowerSeries.C (A i j) * MvPowerSeries.X j)) =
      ∑ j : Fin n, MvPowerSeries.C (A i j) * degLinearTreeSeries A d j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C]
  rw [hlin, degLinearTreeSeries_eq_X_add_pow hd A i, add_sub_cancel_right]

/-- For $2 \le d$, the formal coordinate inverse `MvPowerSeries.formalCoordInv` of
`degLinearPowerSeries A d` equals the rooted plane tree power series `degLinearTreeSeries A d`. -/
theorem formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries
    {K : Type*} [CommRing K] {d n : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) :
    MvPowerSeries.formalCoordInv (degLinearPowerSeries A d) = degLinearTreeSeries A d :=
  (MvPowerSeries.eq_formalCoordInv_of_substComp_right
    (fun i ↦ constantCoeff_degLinearPowerSeries A (by omega) i)
    (constantCoeff_degLinearTreeSeries A d)
    (substComp_degLinearPowerSeries_degLinearTreeSeries hd A)).symm

/-- Left compositional inverse identity: for $2 \le d$, substituting `degLinearPowerSeries A d`
into `degLinearTreeSeries A d` yields `MvPowerSeries.X`. -/
theorem substComp_degLinearTreeSeries_degLinearPowerSeries {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) :
    MvPowerSeries.substComp (degLinearTreeSeries A d) (degLinearPowerSeries A d) =
      MvPowerSeries.X := by
  have hdet : IsUnit (MvPowerSeries.originJacobian (degLinearPowerSeries A d)).det := by
    rw [originJacobian_degLinearPowerSeries A hd, Matrix.det_one]
    exact isUnit_one
  rw [← formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries hd A]
  exact MvPowerSeries.substComp_formalCoordInv_left
    (fun i ↦ constantCoeff_degLinearPowerSeries A (by omega) i) hdet

/-- Explicit infinite-sum coefficient formula for the formal compositional inverse of
`degLinearPowerSeries A d` when $2 \le d$: every coefficient equals the `finsum` over all
$d$-regular labeled plane trees with root labeled `i`. -/
theorem coeff_formalCoordInv_degLinearPowerSeries_eq_finsum {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (i : Fin n) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.formalCoordInv (degLinearPowerSeries A d) i) =
      ∑ᶠ (pl : { pl : Σ T : PlaneTree, LabeledPlaneTree T n //
          IsDRegular d pl.1 ∧ pl.2 (TreeVertex.rootVertex pl.1) = i }),
        MvPowerSeries.coeff α (MvPowerSeries.C (treeWeight A pl.1.1 pl.1.2) *
          ∏ v : LeafVertex pl.1.1, MvPowerSeries.X (pl.1.2 v.1)) := by
  rw [formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries hd A,
    coeff_degLinearTreeSeries_eq_finsum hd A i α]

/-- Over $\mathbb{C}$, the polynomial Jacobian identity `degLinearJacobian A d = 1` holds if and
only if the pointwise Jacobian determinant $\det(D(f)(x)) = 1$ holds for every $x \in \mathbb{C}^n$
(`main.tex:51-54`). -/
theorem degLinearJacobian_eq_one_iff_eval {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (d : ℕ) :
    degLinearJacobian A d = 1 ↔
      ∀ x : Fin n → ℂ,
        ((MvPolynomial.jacobianMatrix (degLinearPolyMap A d)).map
          (MvPolynomial.eval x)).det = 1 := by
  rw [degLinearJacobian_def]
  constructor
  · intro h x
    have hev := congrArg (MvPolynomial.eval x) h
    rw [RingHom.map_det, map_one] at hev
    exact hev
  · intro h
    refine MvPolynomial.funext fun x ↦ ?_
    rw [RingHom.map_det, map_one]
    exact h x

private theorem coeToMvPowerSeries_injective' {K : Type*} [CommRing K] {σ : Type*} :
    Function.Injective (fun p : MvPolynomial σ K ↦ (p : MvPowerSeries σ K)) := by
  intro p q hpq
  ext α
  have h := congrArg (MvPowerSeries.coeff α) hpq
  simpa only [MvPolynomial.coeff_coe] using h

/-- If the formal inverse series `degLinearTreeSeries A d` has finite monomial support in every
coordinate for $2 \le d$, then its truncation yields a two-sided polynomial inverse to
`degLinearPolyMap A d` (`main.tex:58`). -/
theorem hasPolyInverse_degLinearPolyMap_of_finite_support {K : Type*} [CommRing K] {d n : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K)
    (hfin : ∀ i : Fin n, (Function.support fun α : Fin n →₀ ℕ ↦
      MvPowerSeries.coeff α (degLinearTreeSeries A d i)).Finite) :
    MvPolynomial.HasPolyInverse (degLinearPolyMap A d) := by
  let Q : Fin n → MvPolynomial (Fin n) K := fun i ↦
    ∑ β ∈ (hfin i).toFinset,
      MvPolynomial.monomial β (MvPowerSeries.coeff β (degLinearTreeSeries A d i))
  have hQ_coe : ∀ i : Fin n, (Q i : MvPowerSeries (Fin n) K) = degLinearTreeSeries A d i := by
    intro i
    ext α
    rw [MvPolynomial.coeff_coe]
    dsimp [Q]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · by_contra hne
      exact hmem ((hfin i).mem_toFinset.mpr (Function.mem_support.mpr (Ne.symm hne)))
  have hdeg_eq :
      (fun s : Fin n ↦ (degLinearPolyMap A d s : MvPowerSeries (Fin n) K)) =
      degLinearPowerSeries A d :=
    funext fun s ↦ (degLinearPowerSeries_apply A d s).symm
  rw [MvPolynomial.hasPolyInverse_def]
  refine ⟨Q, (MvPolynomial.isPolyInverse_def _ _).mpr ⟨?_, ?_⟩⟩
  · funext i
    apply coeToMvPowerSeries_injective'
    dsimp only
    rw [MvPolynomial.compPoly_apply, ← MvPowerSeries.subst_coe_eq_coe_aeval, hQ_coe i, hdeg_eq]
    have hcomp := congrFun (substComp_degLinearTreeSeries_degLinearPowerSeries hd A) i
    simpa [MvPowerSeries.substComp_apply] using hcomp
  · funext i
    apply coeToMvPowerSeries_injective'
    dsimp only
    rw [MvPolynomial.compPoly_apply, ← MvPowerSeries.subst_coe_eq_coe_aeval]
    have hsub : (fun j : Fin n ↦ (Q j : MvPowerSeries (Fin n) K)) = degLinearTreeSeries A d :=
      funext hQ_coe
    rw [hsub, ← degLinearPowerSeries_apply A d i]
    have hcomp := congrFun (substComp_degLinearPowerSeries_degLinearTreeSeries hd A) i
    simpa [MvPowerSeries.substComp_apply] using hcomp

/-- Under the canonical Jacobian Conjecture hypothesis
`MvPolynomial.JacobianConjectureFor ℂ (Fin n)`, any complex degree $d$-linear map satisfying
$\det(D(f)(x)) = 1$ for all $x \in \mathbb{C}^n$ admits a polynomial inverse map on $\mathbb{C}^n$
(`main.tex:50-55`). -/
theorem hasPolyInverse_degLinearPolyMap_of_jacobianConjecture {n d : ℕ}
    (hjc : MvPolynomial.JacobianConjectureFor ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hjac : ∀ x : Fin n → ℂ,
      ((MvPolynomial.jacobianMatrix (degLinearPolyMap A d)).map
        (MvPolynomial.eval x)).det = 1) :
    ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      MvPolynomial.IsPolyInverse (degLinearPolyMap A d) Q ∧
        (∀ x : Fin n → ℂ,
          (fun i ↦ MvPolynomial.eval (degLinearEvalMap A d x) (Q i)) = x ∧
          degLinearEvalMap A d (fun i ↦ MvPolynomial.eval x (Q i)) = x) := by
  have hdet : (MvPolynomial.jacobianMatrix (degLinearPolyMap A d)).det = 1 := by
    rw [← degLinearJacobian_def]
    exact (degLinearJacobian_eq_one_iff_eval A d).mpr hjac
  have hhas := (MvPolynomial.jacobianConjectureFor_iff_det_eq_one.mp hjc)
    (degLinearPolyMap A d) hdet
  obtain ⟨Q, hQ⟩ := (MvPolynomial.hasPolyInverse_def _).mp hhas
  refine ⟨Q, hQ, fun x ↦ ?_⟩
  have hev := (MvPolynomial.isPolyInverse_iff_eval (degLinearPolyMap A d) Q).mp hQ
  simp only [degLinearEvalMap_def]
  exact ⟨hev.1 x, hev.2 x⟩

/-- Nonzero $2 \times 2$ nilpotent complex matrix $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
witnessing joint satisfiability of the hypotheses of
`hasPolyInverse_degLinearPolyMap_of_finite_support` and the Jacobian condition of
`hasPolyInverse_degLinearPolyMap_of_jacobianConjecture` for all $d \ge 2$. -/
noncomputable def nonVacFiniteSupportMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Definitional characterization of `nonVacFiniteSupportMatrix`. -/
theorem nonVacFiniteSupportMatrix_def :
    nonVacFiniteSupportMatrix = Matrix.of ![![0, 1], ![0, 0]] := by
  rfl

/-- For every $d \ge 2$, `nonVacFiniteSupportMatrix` is nonzero, satisfies $\det(D(f)(x)) = 1$
for all $x \in \mathbb{C}^2$, and has finitely supported `degLinearTreeSeries` in every
coordinate. -/
theorem nonVac_finite_support_and_jacobian {d : ℕ} (hd : 2 ≤ d) :
    nonVacFiniteSupportMatrix ≠ 0 ∧
      (∀ x : Fin 2 → ℂ,
        ((MvPolynomial.jacobianMatrix (degLinearPolyMap nonVacFiniteSupportMatrix d)).map
          (MvPolynomial.eval x)).det = 1) ∧
      (∀ i : Fin 2, (Function.support fun α : Fin 2 →₀ ℕ ↦
        MvPowerSeries.coeff α (degLinearTreeSeries nonVacFiniteSupportMatrix d i)).Finite) := by
  have hne0 : nonVacFiniteSupportMatrix ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [nonVacFiniteSupportMatrix_def] at h01
  have hjac : ∀ x : Fin 2 → ℂ,
      ((MvPolynomial.jacobianMatrix (degLinearPolyMap nonVacFiniteSupportMatrix d)).map
        (MvPolynomial.eval x)).det = 1 := by
    intro x
    rw [Matrix.det_fin_two]
    simp_rw [Matrix.map_apply, jacobianMatrix_degLinearPolyMap_apply]
    simp [nonVacFiniteSupportMatrix_def, Fin.sum_univ_two]
  have hd0 : d ≠ 0 := by omega
  let Q : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    fun i ↦ if i = 0 then MvPolynomial.X 0 + MvPolynomial.X 1 ^ d else MvPolynomial.X 1
  let Qs : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ (Q i : MvPowerSeries (Fin 2) ℂ)
  have hQ_const : ∀ i : Fin 2, MvPowerSeries.constantCoeff (Qs i) = 0 := by
    intro i
    change MvPolynomial.constantCoeff (Q i) = 0
    by_cases hi : i = 0
    · simp [Q, hi, hd0]
    · simp [Q, hi]
  have hQs_sub : MvPowerSeries.HasSubst Qs :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hQ_const
  have hcomp :
      MvPowerSeries.substComp (degLinearPowerSeries nonVacFiniteSupportMatrix d) Qs =
        MvPowerSeries.X := by
    funext i
    rw [MvPowerSeries.substComp_apply, degLinearPowerSeries_apply_eq,
      ← MvPowerSeries.substAlgHom_apply hQs_sub, map_sub, map_pow, map_sum,
      MvPowerSeries.substAlgHom_X]
    have hi_cases : i = 0 ∨ i = 1 := by
      rcases i with ⟨val, hval⟩
      obtain rfl | rfl : val = 0 ∨ val = 1 := by omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum :
        (∑ j : Fin 2, (MvPowerSeries.substAlgHom hQs_sub)
          (MvPowerSeries.C (nonVacFiniteSupportMatrix i j) * MvPowerSeries.X j)) =
          if i = 0 then Qs 1 else 0 := by
      rw [Fin.sum_univ_two]
      simp_rw [map_mul, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply,
        MvPowerSeries.subst_C, nonVacFiniteSupportMatrix_def]
      rcases hi_cases with rfl | rfl <;> simp
    have hQs0 : Qs 0 = MvPowerSeries.X 0 + MvPowerSeries.X 1 ^ d := by
      simp [Qs, Q, MvPolynomial.coe_add, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    have hQs1 : Qs 1 = MvPowerSeries.X 1 := by
      simp [Qs, Q, MvPolynomial.coe_X]
    rw [hsum]
    rcases hi_cases with rfl | rfl
    · simp [hQs0, hQs1]
    · simp [hQs1, zero_pow hd0]
  have htree : degLinearTreeSeries nonVacFiniteSupportMatrix d = Qs := by
    rw [← formalCoordInv_degLinearPowerSeries_eq_degLinearTreeSeries hd nonVacFiniteSupportMatrix]
    exact (MvPowerSeries.eq_formalCoordInv_of_substComp_right
      (fun i ↦ constantCoeff_degLinearPowerSeries nonVacFiniteSupportMatrix (by omega) i)
      hQ_const hcomp).symm
  refine ⟨hne0, hjac, fun i ↦ ?_⟩
  rw [htree]
  refine (Q i).support.finite_toSet.subset fun α hα ↦ ?_
  simpa [Qs, MvPolynomial.coeff_coe, Function.mem_support, MvPolynomial.mem_support_iff] using hα

end TreePowerSeries

/-! ### 4. $d = 1$ Formal Series Divergence Counterexample -/

section DegOneCounterexample

/-- Concrete $2 \times 2$ complex matrix $\begin{pmatrix} -1 & -1 \\ -1 & 0 \end{pmatrix}$ whose
associated degree-$1$-linear map has $\mathrm{Jac}(f) = \det(I - A) = 1$, yet whose $1$-regular
tree summands at the linear multi-degree $e_0$ have infinite support. -/
noncomputable def errataDegOneMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-1, -1], ![-1, 0]]

/-- Definitional characterization of `errataDegOneMatrix`. -/
theorem errataDegOneMatrix_def :
    errataDegOneMatrix = Matrix.of ![![-1, -1], ![-1, 0]] := by
  rfl

private theorem det_one_sub_errataDegOneMatrix :
    (1 - errataDegOneMatrix).det = 1 := by
  rw [Matrix.det_fin_two, errataDegOneMatrix_def]
  norm_num

/-- The degree-$1$-linear polynomial map determined by `errataDegOneMatrix` satisfies the Jacobian
condition $\mathrm{Jac}(f) = 1$ in $\mathbb{C}[x_1, x_2]$. -/
theorem degLinearJacobian_errataDegOneMatrix :
    degLinearJacobian errataDegOneMatrix 1 = 1 := by
  rw [degLinearJacobian_one, det_one_sub_errataDegOneMatrix, map_one]

/-- The formal power series map `degLinearPowerSeries errataDegOneMatrix 1` is a genuine formal
coordinate automorphism of $\mathbb{C}[[x_1, x_2]]$. -/
theorem isFormalCoordAuto_errataDegOneMatrix :
    MvPowerSeries.IsFormalCoordAuto (degLinearPowerSeries errataDegOneMatrix 1) := by
  rw [MvPowerSeries.isFormalCoordAuto_iff_isUnit_det]
  refine ⟨fun i ↦ constantCoeff_degLinearPowerSeries errataDegOneMatrix le_rfl i, ?_⟩
  have hjac : MvPowerSeries.originJacobian (degLinearPowerSeries errataDegOneMatrix 1) =
      1 - errataDegOneMatrix := by
    ext i j
    rw [MvPowerSeries.originJacobian_eq_coeff_single, degLinearPowerSeries_apply_eq, pow_one,
      map_sub, map_sum, MvPowerSeries.coeff_X, Finset.sum_eq_single j]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦
          hij (Finsupp.single_left_inj Nat.one_ne_zero |>.mp h.symm)
        simp [hij, hne]
    · intro k _ hkj
      have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h ↦
        hkj (Finsupp.single_left_inj Nat.one_ne_zero |>.mp h.symm)
      simp [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, hne]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  rw [hjac, det_one_sub_errataDegOneMatrix]
  exact isUnit_one

private theorem numLeaves_fernTree_one : ∀ m : ℕ, (fernTree 1 m).numLeaves = 1
  | 0 => by simp
  | m + 1 => by
    rw [fernTree_succ, Nat.sub_self, List.replicate_zero,
      OrderedTree.numLeaves_node_of_ne_nil () (List.cons_ne_nil _ _)]
    simp [numLeaves_fernTree_one m]

private theorem treeWeight_errataDegOneMatrix_fernTree_one :
    ∀ m : ℕ,
      treeWeight errataDegOneMatrix (fernTree 1 m) (fun _ ↦ (0 : Fin 2)) = (-1 : ℂ) ^ m
  | 0 => by
    rw [fernTree_zero, treeWeight_node]
    simp
  | m + 1 => by
    rw [fernTree_succ, Nat.sub_self, List.replicate_zero, treeWeight_node]
    rw [show (∏ i : Fin ([fernTree 1 m].length),
        errataDegOneMatrix 0 0 *
          treeWeight errataDegOneMatrix [fernTree 1 m][i] (fun _ ↦ (0 : Fin 2))) =
        errataDegOneMatrix 0 0 * treeWeight errataDegOneMatrix (fernTree 1 m) (fun _ ↦ 0) from
      Fin.prod_univ_one fun x : Fin 1 ↦
        errataDegOneMatrix 0 0 *
          treeWeight errataDegOneMatrix [fernTree 1 m][x] (fun _ ↦ (0 : Fin 2))]
    rw [treeWeight_errataDegOneMatrix_fernTree_one m, errataDegOneMatrix_def]
    simp [pow_succ']

/-- At $d = 1$, even for `errataDegOneMatrix` where $\mathrm{Jac}(f) = 1$, the map sending a
$1$-regular labeled plane tree with root label `0` to the $x_0$-coefficient of its weighted leaf
monomial has infinite support, so the formal tree sum over all $1$-regular trees is ill-defined as
an algebraic formal power series sum. -/
theorem infinite_support_degOne_treeSummand :
    (Function.support fun pl :
        { pl : Σ T : PlaneTree, LabeledPlaneTree T 2 //
          IsDRegular 1 pl.1 ∧ pl.2 (TreeVertex.rootVertex pl.1) = 0 } ↦
      MvPowerSeries.coeff (Finsupp.single 0 1)
        (MvPowerSeries.C (treeWeight errataDegOneMatrix pl.1.1 pl.1.2) *
          ∏ v : LeafVertex pl.1.1, MvPowerSeries.X (pl.1.2 v.1))).Infinite := by
  let witness : ℕ →
      { pl : Σ T : PlaneTree, LabeledPlaneTree T 2 //
        IsDRegular 1 pl.1 ∧ pl.2 (TreeVertex.rootVertex pl.1) = 0 } :=
    fun m ↦ ⟨⟨fernTree 1 m, fun _ ↦ 0⟩, isDRegular_fernTree le_rfl m, rfl⟩
  have hinj : Function.Injective witness := by
    intro m₁ m₂ hm
    have htree : fernTree 1 m₁ = fernTree 1 m₂ :=
      congrArg Sigma.fst (congrArg Subtype.val hm)
    simpa [height_fernTree le_rfl] using congrArg OrderedTree.height htree
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  rw [Function.mem_support, coeff_C_treeWeight_mul_prod_X]
  have hleaf : leafMultidegree (T := fernTree 1 m) (fun _ ↦ (0 : Fin 2)) =
      Finsupp.single 0 1 := by
    rw [leafMultidegree_def, Finset.sum_const, Finset.card_univ,
      card_leafVertex_eq_numLeaves, numLeaves_fernTree_one, one_smul]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hleaf h), treeWeight_errataDegOneMatrix_fernTree_one]
  exact pow_ne_zero m (by norm_num)

end DegOneCounterexample

end Papers.arxiv_2111_03771

end
