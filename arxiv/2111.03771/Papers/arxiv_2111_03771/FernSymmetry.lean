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

public import Papers.arxiv_2111_03771.SparsePolyVerify

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases

/-!
# Fern Label Symmetries, $S_n$-Equivariance, and Two-Variable Projection

This module provides structural reductions for Section 5 (``, `main.tex:427-488`)
of Mario DeFranco, *"On the Jacobian Conjecture and ideal membership for degree $d$-linear maps"*
(`arXiv:2111.03771`):

1. **Degree $d = 1$ ideal membership for all $1 \le n$ and all $\mu$**: every root-leaf
   labeling of `fernTree 1 n` collapses to `fernMu 1 n r vn l`, yielding
   `rootLeafSum_fernTree_one_mem_jacobianIdeal`, alongside `rootLeafSum_fernTree_zero` and
   `not_mem_jacobianIdeal_zero` at $n = 0$.
2. **Tuple sorting reduction on `fernTree d n`**: any $\mu$ equals a `fernTupleRootLeaf` tuple
   `(r, t, vn)`, invariant under permuting each `t k` (`rootLeafSum_fernTupleRootLeaf_perm`)
   and the last $d$-tuple `(vn, t (n - 1))` (`rootLeafSum_fernTupleRootLeaf_swapLast`), giving
   sorted forms for general `n`, `n = 2`, and `n = 3`.
3. **$S_n$-equivariance**: `permParamRing σ` preserves `degLinearJacobian`, `jacobianIdeal d n`,
   and `rootLeafSum`, reducing universal fern ideal membership on `Fin 2` and `Fin 3` to one
   canonical representative per $S_n$-orbit.
4. **Three-to-two variable projection**: `projParam32` maps `jacobianIdeal d 3` into
   `jacobianIdeal d 2`, and `dropRowCol2` / `fernDoubleProdSparse` support `checkIdealBatch`
   certificates for `n = 2`.

## Main declarations

- `rootLeafSum_fernTree_one_eq_fernMu`, `rootLeafSum_fernTree_one_mem_jacobianIdeal`,
  `rootLeafSum_fernTree_zero`, `not_mem_jacobianIdeal_zero`: $d = 1$ and $n = 0$ results.
- `rootLeafSum_fernTupleRootLeaf_perm`, `rootLeafSum_fernTupleRootLeaf_swapLast`,
  `rootLeafSum_fernTree_eq_fernTupleRootLeaf`, `rootLeafSum_fernTree_two_eq_sorted`,
  `rootLeafSum_fernTree_three_eq_sorted`: canonical sorted tuple reductions.
- `permParamRing`, `permParamRing_degLinearJacobian`, `permParamRing_mem_jacobianIdeal_iff`,
  `permParamRing_rootLeafSum`, `permParamRing_fernTupleRootLeaf`, `IsFin3OrbitRep`,
  `rootLeafSum_fernTree_fin2_orbit_reduce`, `rootLeafSum_fernTree_fin3_orbit_reduce`:
  $S_n$-equivariance and orbit reductions.
- `projParam32`, `projParam32_degLinearJacobian`, `projParam32_mem_jacobianIdeal`, `isMon2`,
  `dropRowCol2`, `dropRowCol2JacGens`, `projParam32_evalPoly_dropRowCol2`,
  `mem_jacobianIdeal_two_of_checkIdealBatch`, `fernDoubleProdSparse`,
  `projParam32_evalPoly_fernDoubleProdSparse`: $n = 3 \to n = 2$ projection and certificates.

## Source correspondence

- `main.tex` (Section 5 ``, `main.tex:427-451`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Degree $d = 1$ Ideal Membership and $n = 0$ Boundary -/

section DegreeOneAllMu

/-- For `n = 0`, `fernTree d 0` is a single leaf vertex, so `rootLeafSum A (fernTree d 0) μ = 1`
for every matrix `A` and every root-leaf labeling `μ`. -/
theorem rootLeafSum_fernTree_zero {K : Type*} [CommRing K] {d m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (μ : RootLeafLabeledTree (fernTree d 0) m) :
    rootLeafSum A (fernTree d 0) μ = 1 := by
  rw [rootLeafSum_eq_leafRestrictedSum]
  have h : ∀ (T : PlaneTree) (_ : T = .node () []) (μ' : RootLeafLabeledTree T m),
      leafRestrictedSum A T (μ' ⟨TreeVertex.rootVertex T, TreeVertex.isRootOrLeaf_rootVertex T⟩)
        (fun v ↦ μ' ⟨v.1, TreeVertex.isRootOrLeaf_of_isLeaf v.2⟩) = 1 := by
    rintro _ rfl μ'
    rw [leafRestrictedSum_leaf]
    simp
  exact h (fernTree d 0) (fernTree_zero d) μ

/-- For every `n`, `(1 : ParamRing n) ∉ jacobianIdeal 1 n` since all generators of
`jacobianIdeal 1 n` are homogeneous of positive degree and thus have zero constant term. -/
theorem not_mem_jacobianIdeal_one (n : ℕ) : (1 : ParamRing n) ∉ jacobianIdeal 1 n := by
  have hker : jacobianIdeal 1 n ≤ RingHom.ker (MvPolynomial.constantCoeff (R := ℚ)) := by
    rw [jacobianIdeal_one, Ideal.span_le]
    rintro p ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change (MvPolynomial.homogeneousComponent m (1 - genericMatrix n).det).coeff 0 = 0
    exact MvPolynomial.IsHomogeneous.coeff_eq_zero
      (MvPolynomial.homogeneousComponent_isHomogeneous m _) (by simp [hm.symm])
  intro h1
  have hc := RingHom.mem_ker.mp (hker h1)
  simp at hc

/-- Boundary witness at `n = 0`: `1 ∉ jacobianIdeal 1 0`. -/
theorem not_mem_jacobianIdeal_zero : (1 : ParamRing 0) ∉ jacobianIdeal 1 0 :=
  not_mem_jacobianIdeal_one 0

private def fernOneUniqueLeaf : (n : ℕ) → LeafVertex (fernTree 1 n)
  | 0 => ⟨.root, rfl⟩
  | k + 1 => ⟨.child ⟨0, by simp⟩ (fernOneUniqueLeaf k).1, by
    dsimp only [fernTree]
    rw [TreeVertex.isLeaf_child]
    exact (fernOneUniqueLeaf k).2⟩

private theorem eq_fernOneUniqueLeaf :
    ∀ (n : ℕ) (w : LeafVertex (fernTree 1 n)), w = fernOneUniqueLeaf n
  | 0, ⟨.root, _⟩ => rfl
  | 0, ⟨.child i _, _⟩ => Fin.elim0 i
  | k + 1, ⟨.root, hw⟩ => by
    dsimp only [fernTree] at hw
    rw [TreeVertex.isLeaf_root] at hw
    simp at hw
  | k + 1, ⟨.child ⟨0, _⟩ w, hw⟩ => by
    have hsub : (⟨w, hw⟩ : LeafVertex (fernTree 1 k)) = fernOneUniqueLeaf k :=
      eq_fernOneUniqueLeaf k _
    exact Subtype.ext (congrArg (TreeVertex.child ⟨0, by simp⟩) (congrArg Subtype.val hsub))
  | _ + 1, ⟨.child ⟨_ + 1, hq⟩ _, _⟩ => by
    simp only [List.length_cons, List.length_replicate, Nat.sub_self] at hq
    omega

private theorem fernMu_one_leaf :
    ∀ (k : ℕ) {m : ℕ} (r vn l : Fin m),
      fernMu 1 (k + 1) r vn l
        ⟨(fernOneUniqueLeaf (k + 1)).1,
          TreeVertex.isRootOrLeaf_of_isLeaf (fernOneUniqueLeaf (k + 1)).2⟩ = vn
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, vn, l => fernMu_one_leaf k vn vn l

private theorem fernTree_one_eq_fernMu {n m : ℕ} (hn : 1 ≤ n)
    (μ : RootLeafLabeledTree (fernTree 1 n) m) (l : Fin m) :
    ∃ r vn : Fin m, μ = fernMu 1 n r vn l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := μ ⟨TreeVertex.rootVertex (fernTree 1 (k + 1)), TreeVertex.isRootOrLeaf_rootVertex _⟩
  let vn := μ ⟨(fernOneUniqueLeaf (k + 1)).1,
    TreeVertex.isRootOrLeaf_of_isLeaf (fernOneUniqueLeaf (k + 1)).2⟩
  refine ⟨r, vn, ?_⟩
  ext ⟨v, hv⟩
  rcases (TreeVertex.eq_rootVertex_or_isLeaf v).mp hv with hroot | hleaf
  · rw [show (⟨v, hv⟩ : RootLeafVertex (fernTree 1 (k + 1))) =
        ⟨TreeVertex.rootVertex (fernTree 1 (k + 1)), TreeVertex.isRootOrLeaf_rootVertex _⟩
      from Subtype.ext hroot]
    rfl
  · have huniq := congrArg Subtype.val (eq_fernOneUniqueLeaf (k + 1) ⟨v, hleaf⟩)
    rw [show (⟨v, hv⟩ : RootLeafVertex (fernTree 1 (k + 1))) =
        ⟨(fernOneUniqueLeaf (k + 1)).1,
          TreeVertex.isRootOrLeaf_of_isLeaf (fernOneUniqueLeaf (k + 1)).2⟩
      from Subtype.ext huniq, fernMu_one_leaf]

/-- For `1 ≤ n` and any matrix `A`, every root-leaf labeling `μ` of `fernTree 1 n` has the same
`rootLeafSum` as `fernMu 1 n r vn ⟨0, hn⟩` for explicit `r, vn : Fin n`. -/
theorem rootLeafSum_fernTree_one_eq_fernMu {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (μ : RootLeafLabeledTree (fernTree 1 n) n) :
    ∃ r vn : Fin n,
      rootLeafSum A (fernTree 1 n) μ =
        rootLeafSum A (fernTree 1 n) (fernMu 1 n r vn ⟨0, hn⟩) := by
  obtain ⟨r, vn, hμ⟩ := fernTree_one_eq_fernMu hn μ ⟨0, hn⟩
  exact ⟨r, vn, by rw [hμ]⟩

/-- For all `1 ≤ n` and every `μ : RootLeafLabeledTree (fernTree 1 n) n`,
`rootLeafSum (genericMatrix n) (fernTree 1 n) μ ∈ jacobianIdeal 1 n` (`main.tex:436`). -/
theorem rootLeafSum_fernTree_one_mem_jacobianIdeal {n : ℕ} (hn : 1 ≤ n)
    (μ : RootLeafLabeledTree (fernTree 1 n) n) :
    rootLeafSum (genericMatrix n) (fernTree 1 n) μ ∈ jacobianIdeal 1 n := by
  obtain ⟨r, vn, hμ⟩ := rootLeafSum_fernTree_one_eq_fernMu hn (genericMatrix n) μ
  rw [hμ]
  exact rootLeafSum_fernMu_mem_jacobianIdeal (le_refl 1) hn r vn ⟨0, hn⟩

end DegreeOneAllMu

/-! ### 2. Tuple Identification and Canonical Sorting on `fernTree d n` -/

section FernTupleReduction

private def fernStepChild0 {d k : ℕ} (w : LeafVertex (fernTree d k)) :
    LeafVertex (fernTree d (k + 1)) :=
  ⟨.child ⟨0, Nat.zero_lt_succ _⟩ w.1, w.2⟩

private theorem isLeaf_replicate_root :
    ∀ (m : ℕ) (q : Fin m),
      (TreeVertex.rootVertex (List.replicate m (OrderedTree.node () []))[q.1]).isLeaf = true
  | _ + 1, ⟨0, _⟩ => rfl
  | m + 1, ⟨q + 1, hq⟩ => isLeaf_replicate_root m ⟨q, Nat.lt_of_succ_lt_succ hq⟩

private def fernStepReplicateLeaf (d k : ℕ) (q : Fin (d - 1)) :
    LeafVertex (fernTree d (k + 1)) :=
  ⟨.child ⟨q.1 + 1, by simp only [List.length_cons, List.length_replicate]; omega⟩
    (TreeVertex.rootVertex _), by simp [isLeaf_replicate_root]⟩

private def restrictFernChild0 {d k m : ℕ}
    (μ : RootLeafLabeledTree (fernTree d (k + 1)) m) : RootLeafLabeledTree (fernTree d k) m
  | ⟨w, _hw⟩ =>
    if hleaf : w.isLeaf = true then
      μ ⟨(fernStepChild0 ⟨w, hleaf⟩).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernStepChild0 ⟨w, hleaf⟩).2⟩
    else
      μ ⟨TreeVertex.rootVertex _, TreeVertex.isRootOrLeaf_rootVertex _⟩

private def extractFernRoot {d n m : ℕ} (μ : RootLeafLabeledTree (fernTree d n) m) : Fin m :=
  μ ⟨TreeVertex.rootVertex (fernTree d n), TreeVertex.isRootOrLeaf_rootVertex _⟩

private def extractFernTuples (d : ℕ) :
    (n : ℕ) → {m : ℕ} → RootLeafLabeledTree (fernTree d n) m → Fin n → Fin (d - 1) → Fin m
  | 0, _, _, j => Fin.elim0 j
  | k + 1, _, μ, j =>
    Fin.cases
      (fun q ↦ μ ⟨(fernStepReplicateLeaf d k q).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernStepReplicateLeaf d k q).2⟩)
      (fun j' ↦ extractFernTuples d k (restrictFernChild0 μ) j')
      j

private def extractFernLeaf (d : ℕ) :
    (n : ℕ) → {m : ℕ} → RootLeafLabeledTree (fernTree d n) m → Fin m
  | 0, _, μ => μ ⟨TreeVertex.rootVertex (fernTree d 0), TreeVertex.isRootOrLeaf_rootVertex _⟩
  | k + 1, _, μ => extractFernLeaf d k (restrictFernChild0 μ)

private theorem treeVertex_eq_root_of_eq_leaf {T : PlaneTree} (hT : T = .node () [])
    (w : TreeVertex T) : w = TreeVertex.rootVertex T := by
  subst hT
  cases w with
  | root => rfl
  | child i _ => exact Fin.elim0 i

private theorem fernTupleRootLeaf_leaf_indep {d k m : ℕ}
    (x₁ x₂ : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m)
    (w : LeafVertex (fernTree d (k + 1))) :
    fernTupleRootLeaf d (k + 1) x₁ t vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
      fernTupleRootLeaf d (k + 1) x₂ t vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ := by
  rcases w with ⟨w, hw⟩
  cases w with
  | root => exact absurd hw Bool.false_ne_true
  | child idx _ => rcases idx with ⟨_ | _⟩ <;> rfl

private theorem fernStepChild0_eq {d k m : ℕ}
    (r : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m)
    (w : LeafVertex (fernTree d k)) :
    fernTupleRootLeaf d (k + 1) r t vn
      ⟨(fernStepChild0 w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernStepChild0 w).2⟩ =
      fernTupleRootLeaf d k vn (fun j ↦ t j.succ) vn
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ := rfl

private theorem fernStepReplicateLeaf_eq {d k m : ℕ}
    (r : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m) (q : Fin (d - 1)) :
    fernTupleRootLeaf d (k + 1) r t vn ⟨(fernStepReplicateLeaf d k q).1,
      TreeVertex.isRootOrLeaf_of_isLeaf (fernStepReplicateLeaf d k q).2⟩ = t 0 q := rfl

private theorem fern_rootLeafVertex_cases (d k : ℕ)
    (v : RootLeafVertex (fernTree d (k + 1))) :
    v = ⟨TreeVertex.rootVertex (fernTree d (k + 1)), TreeVertex.isRootOrLeaf_rootVertex _⟩ ∨
    (∃ w : LeafVertex (fernTree d k),
      v = ⟨(fernStepChild0 w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernStepChild0 w).2⟩) ∨
    (∃ q : Fin (d - 1),
      v = ⟨(fernStepReplicateLeaf d k q).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernStepReplicateLeaf d k q).2⟩) := by
  rcases v with ⟨v, hv⟩
  cases v with
  | root => exact Or.inl rfl
  | child idx w =>
    rcases idx with ⟨_ | q, hq⟩
    · exact Or.inr (Or.inl ⟨⟨w, hv⟩, rfl⟩)
    · simp only [List.length_cons, List.length_replicate,
        Nat.add_lt_add_iff_right] at hq
      refine Or.inr (Or.inr ⟨⟨q, hq⟩, Subtype.ext ?_⟩)
      have hT : (fernTree d k :: List.replicate (d - 1) (.node () []))[q + 1] = .node () [] := by
        simp
      have hw := treeVertex_eq_root_of_eq_leaf hT w
      change TreeVertex.child ⟨q + 1, _⟩ w = TreeVertex.child ⟨q + 1, _⟩ (TreeVertex.rootVertex _)
      exact congrArg (TreeVertex.child ⟨q + 1, _⟩) hw

private theorem extractFernTuples_succ_zero {d k m : ℕ}
    (μ : RootLeafLabeledTree (fernTree d (k + 1)) m) (q : Fin (d - 1)) :
    extractFernTuples d (k + 1) μ 0 q =
      μ ⟨(fernStepReplicateLeaf d k q).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernStepReplicateLeaf d k q).2⟩ := by
  rw [extractFernTuples, Fin.cases_zero]

private theorem extractFernTuples_succ_succ {d k m : ℕ}
    (μ : RootLeafLabeledTree (fernTree d (k + 1)) m) (j : Fin k) :
    extractFernTuples d (k + 1) μ j.succ = extractFernTuples d k (restrictFernChild0 μ) j :=
  Fin.cases_succ j

private theorem fernTree_eq_fernTupleRootLeaf_succ (d : ℕ) :
    ∀ (k : ℕ) {m : ℕ} (μ : RootLeafLabeledTree (fernTree d (k + 1)) m),
      μ = fernTupleRootLeaf d (k + 1) (extractFernRoot μ)
        (extractFernTuples d (k + 1) μ) (extractFernLeaf d (k + 1) μ)
  | 0, _, μ => by
    funext v
    rcases fern_rootLeafVertex_cases d 0 v with rfl | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · have hw : w.1 = TreeVertex.rootVertex (fernTree d 0) :=
        treeVertex_eq_root_of_eq_leaf rfl w.1
      have hw' : w = ⟨TreeVertex.rootVertex (fernTree d 0), rfl⟩ := Subtype.ext hw
      rw [hw']
      rfl
    · rw [fernStepReplicateLeaf_eq, extractFernTuples_succ_zero]
  | k + 1, _, μ => by
    funext v
    rcases fern_rootLeafVertex_cases d (k + 1) v with rfl | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · have hval := congrFun (fernTree_eq_fernTupleRootLeaf_succ d k (restrictFernChild0 μ))
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩
      have hleft : restrictFernChild0 μ ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
          μ ⟨(fernStepChild0 w).1,
            TreeVertex.isRootOrLeaf_of_isLeaf (fernStepChild0 w).2⟩ := by
        simp only [restrictFernChild0, w.2, ↓reduceDIte]
      rw [← hleft, hval, fernStepChild0_eq]
      have htups : (fun j : Fin (k + 1) ↦ extractFernTuples d (k + 2) μ j.succ) =
          extractFernTuples d (k + 1) (restrictFernChild0 μ) := by
        funext j; exact extractFernTuples_succ_succ μ j
      have hleaf : extractFernLeaf d (k + 2) μ =
          extractFernLeaf d (k + 1) (restrictFernChild0 μ) := rfl
      rw [htups, hleaf]
      exact fernTupleRootLeaf_leaf_indep _ _ _ _ w
    · rw [fernStepReplicateLeaf_eq, extractFernTuples_succ_zero]

/-- Permuting a `(d - 1)`-tuple `s` does not change `tupleScaledMatrix A s`. -/
theorem tupleScaledMatrix_comp_perm {K : Type*} [CommRing K] {d m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (s : Fin (d - 1) → Fin m) (σ : Equiv.Perm (Fin (d - 1))) :
    tupleScaledMatrix A (s ∘ σ) = tupleScaledMatrix A s := by
  ext u v
  simp only [tupleScaledMatrix_apply, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun q ↦ A u (s q))]

/-- Permuting each vertex tuple `t k` by `σ k : Equiv.Perm (Fin (d - 1))` leaves `rootLeafSum`
invariant on `fernTree d n`. -/
theorem rootLeafSum_fernTupleRootLeaf_perm {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K)
    (r : Fin m) (t : Fin n → Fin (d - 1) → Fin m) (vn : Fin m)
    (σ : Fin n → Equiv.Perm (Fin (d - 1))) :
    rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r (fun k ↦ t k ∘ σ k) vn) =
      rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t vn) := by
  rw [rootLeafSum_fernTupleRootLeaf hd hn, rootLeafSum_fernTupleRootLeaf hd hn]
  simp [tupleScaledMatrix_comp_perm]

private theorem tupleScaledMatrix_last_eq_prod {K : Type*} [CommRing K] {d m : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin m) K) (p : Fin d → Fin m) (u : Fin m) :
    tupleScaledMatrix A (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega))) u (p ⟨0, hd⟩) =
      ∏ j : Fin d, A u (p j) := by
  rw [tupleScaledMatrix_apply]
  have heq : (∏ j : Fin d, A u (p j)) =
      ∏ j : Fin ((d - 1) + 1), A u (p (j.cast (by omega))) :=
    Fintype.prod_equiv (finCongr (by omega : d = (d - 1) + 1)) (fun j ↦ A u (p j))
      (fun j ↦ A u (p (j.cast (by omega)))) (fun _ ↦ rfl)
  rw [heq, Fin.prod_univ_succ]
  rfl

/-- Permuting a `d`-tuple `p : Fin d → Fin m` leaves `tupleScaledMatrix A (tail p) u (head p)`
invariant for every row `u : Fin m`. -/
theorem tupleScaledMatrix_last_perm {K : Type*} [CommRing K] {d m : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin m) K) (p : Fin d → Fin m) (π : Equiv.Perm (Fin d)) (u : Fin m) :
    tupleScaledMatrix A (fun i : Fin (d - 1) ↦ p (π (i.succ.cast (by omega)))) u
        (p (π ⟨0, hd⟩)) =
      tupleScaledMatrix A (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega))) u (p ⟨0, hd⟩) := by
  change tupleScaledMatrix A (fun i : Fin (d - 1) ↦ (p ∘ ⇑π) (i.succ.cast (by omega))) u
      ((p ∘ ⇑π) ⟨0, hd⟩) =
    tupleScaledMatrix A (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega))) u (p ⟨0, hd⟩)
  rw [tupleScaledMatrix_last_eq_prod hd A (p ∘ π), tupleScaledMatrix_last_eq_prod hd A p]
  exact Equiv.prod_comp π (fun j ↦ A u (p j))

/-- Permuting the `d`-tuple `(vn, t (n - 1))` at the last vertex $v_{n-1}$ by
`π : Equiv.Perm (Fin d)` leaves `rootLeafSum` invariant on `fernTree d n`. -/
theorem rootLeafSum_fernTupleRootLeaf_swapLast {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K) (r : Fin m)
    (t₀ : Fin n → Fin (d - 1) → Fin m) (p : Fin d → Fin m) (π : Equiv.Perm (Fin d)) :
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    let t₁ := Function.update t₀ lastIdx (fun i ↦ p (i.succ.cast (by omega)))
    let t₂ := Function.update t₀ lastIdx (fun i ↦ p (π (i.succ.cast (by omega))))
    rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t₂ (p (π ⟨0, hd⟩))) =
      rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t₁ (p ⟨0, hd⟩)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro lastIdx t₁ t₂
  have hlast : lastIdx = Fin.last k := Fin.ext (by simp [lastIdx])
  rw [rootLeafSum_fernTupleRootLeaf hd hn, rootLeafSum_fernTupleRootLeaf hd hn]
  have hpref :
      (List.ofFn fun j : Fin k ↦ tupleScaledMatrix A (t₂ j.castSucc)) =
        List.ofFn fun j : Fin k ↦ tupleScaledMatrix A (t₁ j.castSucc) := by
    congr 1; funext j
    have hne : j.castSucc ≠ lastIdx := by rw [hlast]; exact (Fin.castSucc_lt_last j).ne
    simp only [t₁, t₂, Function.update_of_ne hne]
  rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
    List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton, hpref, ← hlast]
  simp only [t₁, t₂, Function.update_self, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [tupleScaledMatrix_last_perm hd A p π u]

private theorem monotone_iff_pairwise_ofFn {α : Type*} [Preorder α] {k : ℕ} (f : Fin k → α) :
    Monotone f ↔ (List.ofFn f).Pairwise (· ≤ ·) := by
  rw [List.pairwise_ofFn]
  exact ⟨fun hm _ _ hij ↦ hm hij.le,
    fun hlt _ _ hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ hlt h)⟩

private theorem pairwise_cons_ofFn_iff {α : Type*} [Preorder α] {k : ℕ} (a : α) (f : Fin k → α) :
    (a :: List.ofFn f).Pairwise (· ≤ ·) ↔ (∀ i : Fin k, a ≤ f i) ∧ Monotone f := by
  rw [List.pairwise_cons, monotone_iff_pairwise_ofFn]; simp [List.mem_ofFn]

private theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] (a : α) :
    ∀ {m : ℕ} (g : Fin m → α),
      (List.ofFn g).count a = (Finset.univ.filter fun i : Fin m ↦ g i = a).card
  | 0, _ => by simp
  | _ + 1, g => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card a (fun i ↦ g i.succ), Fin.univ_succ,
      Finset.filter_cons]
    by_cases h0 : g 0 = a
    · simp [h0, Finset.filter_map, Finset.card_map]
    · simp [h0, Finset.filter_map, Finset.card_map]

private theorem count_ofFn_comp_perm {α : Type*} [DecidableEq α] {k : ℕ}
    (f : Fin k → α) (π : Equiv.Perm (Fin k)) (a : α) :
    (List.ofFn (f ∘ π)).count a = (List.ofFn f).count a := by
  rw [count_ofFn_eq_card a (f ∘ π), count_ofFn_eq_card a f]
  exact Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun j hj ↦ ⟨π.symm j, by simpa using hj, π.apply_symm_apply j⟩)

private theorem count_cons_ofFn_last {α : Type*} [DecidableEq α] {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → α) (a : α) :
    (p ⟨0, hd⟩ :: List.ofFn (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega)))).count a =
      (List.ofFn p).count a := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [List.ofFn_succ]; rfl

private theorem rootLeafSum_fernTupleRootLeaf_sort {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K)
    (r : Fin m) (t₀ : Fin n → Fin (d - 1) → Fin m) (vn₀ : Fin m) :
    ∃ (t : Fin n → Fin (d - 1) → Fin m) (vn : Fin m),
      (∀ k : Fin n, Monotone (t k)) ∧
      (∀ i : Fin (d - 1), vn ≤ t ⟨n - 1, by omega⟩ i) ∧
      (∀ k : Fin n, (List.ofFn (t k)).Pairwise (· ≤ ·)) ∧
      (vn :: List.ofFn (t ⟨n - 1, by omega⟩)).Pairwise (· ≤ ·) ∧
      (∀ k : Fin n, k.1 < n - 1 → ∀ a : Fin m,
        (List.ofFn (t k)).count a = (List.ofFn (t₀ k)).count a) ∧
      (∀ a : Fin m,
        (vn :: List.ofFn (t ⟨n - 1, by omega⟩)).count a =
          (vn₀ :: List.ofFn (t₀ ⟨n - 1, by omega⟩)).count a) ∧
      rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t₀ vn₀) =
        rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t vn) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let lastIdx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let p : Fin d → Fin m := fun j ↦
    if hj : j.1 = 0 then vn₀ else t₀ lastIdx ⟨j.1 - 1, by omega⟩
  have hp0 : p ⟨0, hd⟩ = vn₀ := by simp [p]
  have hpt : (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega))) = t₀ lastIdx := by
    funext i; simp [p]
  have ht₀_upd : Function.update t₀ lastIdx (fun i ↦ p (i.succ.cast (by omega))) = t₀ := by
    rw [hpt, Function.update_eq_self]
  let π := Tuple.sort p
  let t₁ := Function.update t₀ lastIdx (fun i ↦ p (π (i.succ.cast (by omega))))
  let vn := p (π ⟨0, hd⟩)
  let σ : Fin (k + 1) → Equiv.Perm (Fin (d - 1)) := fun j ↦
    if j = lastIdx then 1 else Tuple.sort (t₁ j)
  let t : Fin (k + 1) → Fin (d - 1) → Fin m := fun j ↦ t₁ j ∘ σ j
  have hswap := rootLeafSum_fernTupleRootLeaf_swapLast hd hn A r t₀ p π
  change rootLeafSum A (fernTree d (k + 1)) (fernTupleRootLeaf d (k + 1) r t₁ vn) =
    rootLeafSum A (fernTree d (k + 1))
      (fernTupleRootLeaf d (k + 1) r (Function.update t₀ lastIdx
        (fun i ↦ p (i.succ.cast (by omega)))) (p ⟨0, hd⟩)) at hswap
  rw [hp0, ht₀_upd] at hswap
  have hperm := rootLeafSum_fernTupleRootLeaf_perm hd hn A r t₁ vn σ
  have hp_mono : Monotone (p ∘ π) := Tuple.monotone_sort p
  have hlast_t : t lastIdx = fun i ↦ p (π (i.succ.cast (by omega))) := by
    simp only [t, σ, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id, t₁, Function.update_self]
  have hmono : ∀ j : Fin (k + 1), Monotone (t j) := by
    intro j
    by_cases hj : j = lastIdx
    · subst hj; rw [hlast_t]
      exact fun a b hab ↦ hp_mono (Fin.le_def.mpr (Nat.succ_le_succ hab))
    · simp only [t, σ, hj, ↓reduceIte]; exact Tuple.monotone_sort (t₁ j)
  have hvn_le : ∀ i : Fin (d - 1), vn ≤ t ⟨k, Nat.lt_succ_self k⟩ i := fun i ↦ by
    change p (π ⟨0, hd⟩) ≤ t lastIdx i; rw [hlast_t]
    exact hp_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hcnt_lt : ∀ j : Fin (k + 1), j.1 < k → ∀ a : Fin m,
      (List.ofFn (t j)).count a = (List.ofFn (t₀ j)).count a := fun j hj a ↦ by
    have hjne : j ≠ lastIdx := Fin.ne_of_val_ne (by simp [lastIdx]; omega)
    rw [show t j = t₀ j ∘ Tuple.sort (t₁ j) by simp [t, σ, hjne, t₁], count_ofFn_comp_perm]
  have hcnt_last : ∀ a : Fin m,
      (vn :: List.ofFn (t ⟨k, Nat.lt_succ_self k⟩)).count a =
        (vn₀ :: List.ofFn (t₀ ⟨k, Nat.lt_succ_self k⟩)).count a := fun a ↦ by
    change (p (π ⟨0, hd⟩) :: List.ofFn (t lastIdx)).count a =
      (vn₀ :: List.ofFn (t₀ lastIdx)).count a
    rw [hlast_t, ← hp0, ← hpt]
    change ((p ∘ ⇑π) ⟨0, hd⟩ :: List.ofFn (fun i ↦ (p ∘ ⇑π) (i.succ.cast (by omega)))).count a = _
    rw [count_cons_ofFn_last hd (p ∘ π), count_cons_ofFn_last hd p, count_ofFn_comp_perm p π]
  refine ⟨t, vn, hmono, hvn_le, fun j ↦ (monotone_iff_pairwise_ofFn (t j)).mp (hmono j),
    (pairwise_cons_ofFn_iff vn (t ⟨k, Nat.lt_succ_self k⟩)).mpr
      ⟨hvn_le, hmono ⟨k, Nat.lt_succ_self k⟩⟩,
    fun j hj ↦ hcnt_lt j (by simpa using hj), hcnt_last, by rw [← hswap, ← hperm]⟩

/-- Any root-leaf labeling `μ : RootLeafLabeledTree (fernTree d n) m` (`1 ≤ d`, `1 ≤ n`) has the
same `rootLeafSum` as `fernTupleRootLeaf d n r t vn` with monotone `t k` (`∀ k : Fin n`) and
monotone last `d`-tuple `vn :: List.ofFn (t ⟨n - 1, _⟩)`. -/
theorem rootLeafSum_fernTree_eq_fernTupleRootLeaf {K : Type*} [CommRing K] {d n m : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin m) K)
    (μ : RootLeafLabeledTree (fernTree d n) m) :
    ∃ (r : Fin m) (t : Fin n → Fin (d - 1) → Fin m) (vn : Fin m),
      (∀ k : Fin n, Monotone (t k)) ∧
      (∀ i : Fin (d - 1), vn ≤ t ⟨n - 1, by omega⟩ i) ∧
      (∀ k : Fin n, (List.ofFn (t k)).Pairwise (· ≤ ·)) ∧
      (vn :: List.ofFn (t ⟨n - 1, by omega⟩)).Pairwise (· ≤ ·) ∧
      rootLeafSum A (fernTree d n) μ =
        rootLeafSum A (fernTree d n) (fernTupleRootLeaf d n r t vn) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hμ := fernTree_eq_fernTupleRootLeaf_succ d k μ
  obtain ⟨t, vn, hmono, hvn, hpair, hlast, _, _, hsort⟩ :=
    rootLeafSum_fernTupleRootLeaf_sort hd hn A
      (extractFernRoot μ) (extractFernTuples d (k + 1) μ) (extractFernLeaf d (k + 1) μ)
  refine ⟨extractFernRoot μ, t, vn, hmono, hvn, hpair, hlast, ?_⟩
  conv_lhs => rw [hμ]
  exact hsort

/-- Specialization of `rootLeafSum_fernTree_eq_fernTupleRootLeaf` for `n = 2` (`Fin 2`). -/
theorem rootLeafSum_fernTree_two_eq_sorted {d : ℕ} (hd : 1 ≤ d)
    (μ : RootLeafLabeledTree (fernTree d 2) 2) :
    ∃ (r vn : Fin 2) (t : Fin 2 → Fin (d - 1) → Fin 2),
      (List.ofFn (t 0)).Pairwise (· ≤ ·) ∧
      (vn :: List.ofFn (t 1)).Pairwise (· ≤ ·) ∧
      rootLeafSum (genericMatrix 2) (fernTree d 2) μ =
        rootLeafSum (genericMatrix 2) (fernTree d 2) (fernTupleRootLeaf d 2 r t vn) := by
  obtain ⟨r, t, vn, _, _, hpair, hlast, hsum⟩ :=
    rootLeafSum_fernTree_eq_fernTupleRootLeaf hd (by omega : 1 ≤ 2) (genericMatrix 2) μ
  exact ⟨r, vn, t, hpair 0, hlast, hsum⟩

/-- Specialization of `rootLeafSum_fernTree_eq_fernTupleRootLeaf` for `n = 3` (`Fin 3`). -/
theorem rootLeafSum_fernTree_three_eq_sorted {d : ℕ} (hd : 1 ≤ d)
    (μ : RootLeafLabeledTree (fernTree d 3) 3) :
    ∃ (r vn : Fin 3) (t : Fin 3 → Fin (d - 1) → Fin 3),
      (List.ofFn (t 0)).Pairwise (· ≤ ·) ∧
      (List.ofFn (t 1)).Pairwise (· ≤ ·) ∧
      (vn :: List.ofFn (t 2)).Pairwise (· ≤ ·) ∧
      rootLeafSum (genericMatrix 3) (fernTree d 3) μ =
        rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 r t vn) := by
  obtain ⟨r, t, vn, _, _, hpair, hlast, hsum⟩ :=
    rootLeafSum_fernTree_eq_fernTupleRootLeaf hd (by omega : 1 ≤ 3) (genericMatrix 3) μ
  exact ⟨r, vn, t, hpair 0, hpair 1, hlast, hsum⟩

end FernTupleReduction

/-! ### 3. $S_n$-Equivariance and $S_2$ / $S_3$ Orbit Reductions -/

section SnEquivariance

/-- Simultaneous row-and-column permutation automorphism of `ParamRing n` induced by
`σ : Equiv.Perm (Fin n)`, mapping `paramVar i j ↦ paramVar (σ i) (σ j)`. -/
noncomputable def permParamRing {n : ℕ} (σ : Equiv.Perm (Fin n)) : ParamRing n ≃+* ParamRing n :=
  (MvPolynomial.renameEquiv ℚ (σ.prodCongr σ)).toRingEquiv

/-- Definitional characterization of `permParamRing`. -/
theorem permParamRing_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permParamRing σ = (MvPolynomial.renameEquiv ℚ (σ.prodCongr σ)).toRingEquiv := by rfl

@[simp, grind =]
theorem permParamRing_apply_C {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : ℚ) :
    permParamRing σ (MvPolynomial.C q) = MvPolynomial.C q := by
  simp [permParamRing_def]

@[simp, grind =]
theorem permParamRing_apply_paramVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permParamRing σ (paramVar i j) = paramVar (σ i) (σ j) := by
  simp [permParamRing_def, paramVar_def]

@[simp, grind =]
theorem permParamRing_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permParamRing σ).symm = permParamRing σ⁻¹ := by
  ext p
  simp [permParamRing_def]

@[simp]
theorem permParamRing_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : ParamRing n) :
    permParamRing σ⁻¹ (permParamRing σ p) = p := by
  rw [← permParamRing_symm, RingEquiv.symm_apply_apply]

/-- Mapping `degLinearJacobian (genericMatrix n) d` by `permParamRing σ` on coefficients and
`MvPolynomial.rename σ` on variables leaves `degLinearJacobian (genericMatrix n) d` invariant. -/
theorem permParamRing_degLinearJacobian {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ
        ((degLinearJacobian (genericMatrix n) d).map (permParamRing σ).toRingHom) =
      degLinearJacobian (genericMatrix n) d := by
  let Φ : MvPolynomial (Fin n) (ParamRing n) →+* MvPolynomial (Fin n) (ParamRing n) :=
    (MvPolynomial.rename σ).toRingHom.comp (MvPolynomial.map (permParamRing σ).toRingHom)
  change Φ (degLinearJacobian (genericMatrix n) d) = degLinearJacobian (genericMatrix n) d
  rw [degLinearJacobian_def, RingHom.map_det]
  have hmat :
      Φ.mapMatrix (MvPolynomial.jacobianMatrix (degLinearPolyMap (genericMatrix n) d)) =
        Matrix.reindex σ⁻¹ σ⁻¹
          (MvPolynomial.jacobianMatrix (degLinearPolyMap (genericMatrix n) d)) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      jacobianMatrix_degLinearPolyMap_apply, jacobianMatrix_degLinearPolyMap_apply]
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm, genericMatrix_apply]
    have hite : Φ (if i = j then (1 : MvPolynomial (Fin n) (ParamRing n)) else 0) =
        if σ i = σ j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, σ.injective.ne hij]
    have hcoeff : Φ (MvPolynomial.C ((d : ParamRing n) * paramVar i j)) =
        MvPolynomial.C ((d : ParamRing n) * paramVar (σ i) (σ j)) := by
      simp [Φ]
    have hsum :
        Φ (∑ r : Fin n, MvPolynomial.C (paramVar i r) * MvPolynomial.X r) =
          ∑ r : Fin n, MvPolynomial.C (paramVar (σ i) r) * MvPolynomial.X r := by
      simp only [Φ, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.rename_C,
        MvPolynomial.map_X, MvPolynomial.rename_X, RingEquiv.toRingHom_eq_coe,
        permParamRing_apply_paramVar]
      exact Equiv.sum_comp σ (fun r ↦ MvPolynomial.C (paramVar (σ i) r) * MvPolynomial.X r)
    rw [map_sub, map_mul, map_pow, hite, hcoeff, hsum]
  rw [hmat, Matrix.det_reindex_self]

/-- Equivalent form of `permParamRing_degLinearJacobian` expressing the coefficient action as
inverse variable renaming `MvPolynomial.rename (σ⁻¹ : Equiv.Perm (Fin n))`. -/
theorem map_permParamRing_degLinearJacobian {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (degLinearJacobian (genericMatrix n) d).map (permParamRing σ).toRingHom =
      MvPolynomial.rename (σ⁻¹ : Equiv.Perm (Fin n)) (degLinearJacobian (genericMatrix n) d) := by
  have h := congrArg (MvPolynomial.rename (σ⁻¹ : Equiv.Perm (Fin n)))
    (permParamRing_degLinearJacobian (d := d) σ)
  simpa [Equiv.Perm.inv_def] using h

/-- `permParamRing σ` sends `jacobianCoeff d n α` to `jacobianCoeff d n (α.mapDomain σ)`. -/
theorem permParamRing_jacobianCoeff {d n : ℕ} (σ : Equiv.Perm (Fin n)) (α : Fin n →₀ ℕ) :
    permParamRing σ (jacobianCoeff d n α) = jacobianCoeff d n (α.mapDomain σ) := by
  rw [jacobianCoeff_def, jacobianCoeff_def]
  conv_rhs => rw [← permParamRing_degLinearJacobian (d := d) σ]
  rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective, MvPolynomial.coeff_map,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

private theorem permParamRing_mem_jacobianIdeal {d n : ℕ} (hd : 1 ≤ d)
    (σ : Equiv.Perm (Fin n)) {p : ParamRing n} (hp : p ∈ jacobianIdeal d n) :
    permParamRing σ p ∈ jacobianIdeal d n := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hdet : permParamRing σ (1 - genericMatrix n).det = (1 - genericMatrix n).det := by
      have hmap := RingHom.map_det (permParamRing σ).toRingHom (1 - genericMatrix n)
      have hmat :
          (permParamRing σ).toRingHom.mapMatrix (1 - genericMatrix n) =
            Matrix.reindex σ⁻¹ σ⁻¹ (1 - genericMatrix n) := by
        ext i j
        have hinv : σ⁻¹.symm = σ := Equiv.symm_symm σ
        by_cases hij : i = j
        · subst hij; simp [hinv]
        · simp [hij, hinv]
      rw [hmat, Matrix.det_reindex_self] at hmap
      exact hmap
    have hle : jacobianIdeal 1 n ≤
        Ideal.comap (permParamRing σ).toRingHom (jacobianIdeal 1 n) := by
      rw [jacobianIdeal_one, Ideal.span_le]
      rintro q ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        permParamRing_def, AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_homogeneousComponent]
      have hdet' : MvPolynomial.rename (σ.prodCongr σ) (1 - genericMatrix n).det =
          (1 - genericMatrix n).det := by
        simpa [permParamRing_def, AlgEquiv.coe_toRingEquiv] using hdet
      rw [hdet', ← jacobianIdeal_one]
      exact homogeneousComponent_mem_jacobianIdeal_one hm
    exact hle hp
  · have hle : jacobianIdeal d n ≤
        Ideal.comap (permParamRing σ).toRingHom (jacobianIdeal d n) := by
      rw [jacobianIdeal_of_two_le hd2, Ideal.span_le]
      rintro q ⟨α, hα, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        permParamRing_jacobianCoeff]
      have hα' : α.mapDomain σ ≠ 0 := fun hz ↦
        hα (Finsupp.mapDomain_injective σ.injective (hz.trans Finsupp.mapDomain_zero.symm))
      rw [← jacobianIdeal_of_two_le hd2]
      exact jacobianCoeff_mem_jacobianIdeal hd2 hα'
    exact hle hp

/-- For `1 ≤ d` (i.e. `d = 1` or `2 ≤ d`), `n : ℕ`, `σ : Equiv.Perm (Fin n)`, and
`p : ParamRing n`, `permParamRing σ p ∈ jacobianIdeal d n ↔ p ∈ jacobianIdeal d n`. -/
theorem permParamRing_mem_jacobianIdeal_iff {d n : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin n))
    (p : ParamRing n) :
    permParamRing σ p ∈ jacobianIdeal d n ↔ p ∈ jacobianIdeal d n :=
  ⟨fun h ↦ by simpa using permParamRing_mem_jacobianIdeal hd σ⁻¹ h,
    permParamRing_mem_jacobianIdeal hd σ⟩

private theorem permParamRing_leafRestrictedSum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (T : PlaneTree) (r : Fin n) (ν : LeafVertex T → Fin n),
      permParamRing σ (leafRestrictedSum (genericMatrix n) T r ν) =
        leafRestrictedSum (genericMatrix n) T (σ r) (fun v ↦ σ (ν v)) := by
  intro T
  refine OrderedTree.rec
    (motive_2 := fun cs ↦ ∀ c ∈ cs, ∀ (r : Fin n) (ν : LeafVertex c → Fin n),
      permParamRing σ (leafRestrictedSum (genericMatrix n) c r ν) =
        leafRestrictedSum (genericMatrix n) c (σ r) (fun v ↦ σ (ν v)))
    (fun () cs ih r ν ↦ ?_) (fun _ hc ↦ by simp at hc)
    (fun head tail ihHead ihTail c hc ↦ (List.mem_cons.mp hc).elim
      (fun h ↦ h ▸ ihHead) (fun h ↦ ihTail c h)) T
  cases cs with
  | nil =>
    rw [leafRestrictedSum_leaf, leafRestrictedSum_leaf]
    simp [σ.injective.eq_iff]
  | cons c cs' =>
    rw [leafRestrictedSum_node _ (List.cons_ne_nil c cs'),
      leafRestrictedSum_node _ (List.cons_ne_nil c cs'), map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_sum, ← Equiv.sum_comp σ (fun y ↦ genericMatrix n (σ r) y *
      leafRestrictedSum (genericMatrix n) (c :: cs')[i] y
        (fun v ↦ σ (ν ⟨.child i v.1, by simp [v.2]⟩)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, genericMatrix_apply, permParamRing_apply_paramVar, genericMatrix_apply,
      ih (c :: cs')[i] (List.getElem_mem _) x]

/-- Applying `permParamRing σ` to `rootLeafSum (genericMatrix n) T μ` permutes the vertex labels
of `μ` by `σ`. -/
theorem permParamRing_rootLeafSum {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : PlaneTree) (μ : RootLeafLabeledTree T n) :
    permParamRing σ (rootLeafSum (genericMatrix n) T μ) =
      rootLeafSum (genericMatrix n) T (fun v ↦ σ (μ v)) := by
  rw [rootLeafSum_eq_leafRestrictedSum, rootLeafSum_eq_leafRestrictedSum]
  exact permParamRing_leafRestrictedSum σ T _ _

private theorem perm_fernTupleRootLeaf :
    ∀ {d n m : ℕ} (σ : Equiv.Perm (Fin m))
      (r : Fin m) (t : Fin n → Fin (d - 1) → Fin m) (vn : Fin m),
      (fun v ↦ σ (fernTupleRootLeaf d n r t vn v)) =
        fernTupleRootLeaf d n (σ r) (fun k q ↦ σ (t k q)) (σ vn)
  | _, 0, _, _, _, _, _ => rfl
  | d, k + 1, _, σ, r, t, vn => by
    funext v
    rcases fern_rootLeafVertex_cases d k v with rfl | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · rw [fernStepChild0_eq, fernStepChild0_eq]
      exact congrFun (perm_fernTupleRootLeaf (d := d) (n := k) σ vn (fun j ↦ t j.succ) vn)
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩
    · rw [fernStepReplicateLeaf_eq, fernStepReplicateLeaf_eq]

/-- Applying `permParamRing σ` to `rootLeafSum` of a `fernTupleRootLeaf` acts componentwise by `σ`
on `(r, t, vn)`. -/
theorem permParamRing_fernTupleRootLeaf {d n : ℕ} (σ : Equiv.Perm (Fin n))
    (r : Fin n) (t : Fin n → Fin (d - 1) → Fin n) (vn : Fin n) :
    permParamRing σ (rootLeafSum (genericMatrix n) (fernTree d n)
        (fernTupleRootLeaf d n r t vn)) =
      rootLeafSum (genericMatrix n) (fernTree d n)
        (fernTupleRootLeaf d n (σ r) (fun k q ↦ σ (t k q)) (σ vn)) := by
  rw [permParamRing_rootLeafSum, perm_fernTupleRootLeaf]

/-- $S_2$-orbit reduction: any `permParamRing`-invariant predicate `P` on `ParamRing 2` holds on
every `rootLeafSum (genericMatrix 2) (fernTree d 2) μ` (`1 ≤ d`) provided it holds on sorted
tuples with `r = 0`. -/
theorem rootLeafSum_fernTree_fin2_orbit_reduce {d : ℕ} (hd : 1 ≤ d)
    (P : ParamRing 2 → Prop)
    (hinv : ∀ (σ : Equiv.Perm (Fin 2)) (p : ParamRing 2), P p → P (permParamRing σ p))
    (hcanon : ∀ (t : Fin 2 → Fin (d - 1) → Fin 2) (vn : Fin 2),
      (List.ofFn (t 0)).Pairwise (· ≤ ·) →
      (vn :: List.ofFn (t 1)).Pairwise (· ≤ ·) →
      P (rootLeafSum (genericMatrix 2) (fernTree d 2) (fernTupleRootLeaf d 2 0 t vn)))
    (μ : RootLeafLabeledTree (fernTree d 2) 2) :
    P (rootLeafSum (genericMatrix 2) (fernTree d 2) μ) := by
  obtain ⟨r, vn₀, t₀, _, _, hsum⟩ := rootLeafSum_fernTree_two_eq_sorted hd μ
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 r
  have hσr : σ r = 0 := Equiv.swap_apply_right 0 r
  obtain ⟨t, vn, _, _, hpair, hlast, _, _, hsort⟩ :=
    rootLeafSum_fernTupleRootLeaf_sort hd (by omega : 1 ≤ 2) (genericMatrix 2)
      0 (fun k q ↦ σ (t₀ k q)) (σ vn₀)
  have hP := hcanon t vn (hpair 0) hlast
  rw [← hsort, ← hσr, ← permParamRing_fernTupleRootLeaf σ r t₀ vn₀] at hP
  have hP' := hinv σ⁻¹ _ hP
  rw [permParamRing_inv_apply] at hP'
  rwa [hsum]

/-- $S_2$-orbit ideal-membership reduction for `n = 2`. -/
theorem rootLeafSum_fernTree_fin2_mem_jacobianIdeal_of_canon {d : ℕ} (hd : 1 ≤ d)
    (hcanon : ∀ (t : Fin 2 → Fin (d - 1) → Fin 2) (vn : Fin 2),
      (List.ofFn (t 0)).Pairwise (· ≤ ·) →
      (vn :: List.ofFn (t 1)).Pairwise (· ≤ ·) →
      rootLeafSum (genericMatrix 2) (fernTree d 2) (fernTupleRootLeaf d 2 0 t vn) ∈
        jacobianIdeal d 2)
    (μ : RootLeafLabeledTree (fernTree d 2) 2) :
    rootLeafSum (genericMatrix 2) (fernTree d 2) μ ∈ jacobianIdeal d 2 :=
  rootLeafSum_fernTree_fin2_orbit_reduce hd (fun p ↦ p ∈ jacobianIdeal d 2)
    (fun σ p hp ↦ (permParamRing_mem_jacobianIdeal_iff hd σ p).mpr hp) hcanon μ

/-- Canonical `S_3`-orbit representative condition on sorted `(t, vn)` at `r = 0`:
each list is sorted, and the `(count 2, count 1)` lexicographic tie-breaker selects one
representative under `Equiv.swap 1 2`. -/
def IsFin3OrbitRep {d : ℕ} (t : Fin 3 → Fin (d - 1) → Fin 3) (vn : Fin 3) : Prop :=
  (List.ofFn (t 0)).Pairwise (· ≤ ·) ∧
  (List.ofFn (t 1)).Pairwise (· ≤ ·) ∧
  (vn :: List.ofFn (t 2)).Pairwise (· ≤ ·) ∧
  let l₀ := List.ofFn (t 0)
  let l₁ := List.ofFn (t 1)
  let l₂ := vn :: List.ofFn (t 2)
  l₀.count 2 ≤ l₀.count 1 ∧
    (l₀.count 2 = l₀.count 1 →
      l₁.count 2 ≤ l₁.count 1 ∧
        (l₁.count 2 = l₁.count 1 → l₂.count 2 ≤ l₂.count 1))

/-- Definitional characterization of `IsFin3OrbitRep`. -/
theorem isFin3OrbitRep_def {d : ℕ} (t : Fin 3 → Fin (d - 1) → Fin 3) (vn : Fin 3) :
    IsFin3OrbitRep t vn =
      ((List.ofFn (t 0)).Pairwise (· ≤ ·) ∧
      (List.ofFn (t 1)).Pairwise (· ≤ ·) ∧
      (vn :: List.ofFn (t 2)).Pairwise (· ≤ ·) ∧
      let l₀ := List.ofFn (t 0)
      let l₁ := List.ofFn (t 1)
      let l₂ := vn :: List.ofFn (t 2)
      l₀.count 2 ≤ l₀.count 1 ∧
        (l₀.count 2 = l₀.count 1 →
          l₁.count 2 ≤ l₁.count 1 ∧
            (l₁.count 2 = l₁.count 1 → l₂.count 2 ≤ l₂.count 1))) := by rfl

@[simp, grind =]
theorem isFin3OrbitRep_iff {d : ℕ} {t : Fin 3 → Fin (d - 1) → Fin 3} {vn : Fin 3} :
    IsFin3OrbitRep t vn ↔
      ((List.ofFn (t 0)).Pairwise (· ≤ ·) ∧
      (List.ofFn (t 1)).Pairwise (· ≤ ·) ∧
      (vn :: List.ofFn (t 2)).Pairwise (· ≤ ·) ∧
      let l₀ := List.ofFn (t 0)
      let l₁ := List.ofFn (t 1)
      let l₂ := vn :: List.ofFn (t 2)
      l₀.count 2 ≤ l₀.count 1 ∧
        (l₀.count 2 = l₀.count 1 →
          l₁.count 2 ≤ l₁.count 1 ∧
            (l₁.count 2 = l₁.count 1 → l₂.count 2 ≤ l₂.count 1))) := by exact Iff.rfl

private theorem count_map_swap12 (l : List (Fin 3)) (a : Fin 3) :
    (l.map (Equiv.swap (1 : Fin 3) 2)).count a = l.count (Equiv.swap (1 : Fin 3) 2 a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    fin_cases x <;> fin_cases a <;> simp [Equiv.swap_apply_def]

/-- $S_3$-orbit reduction: any `permParamRing`-invariant predicate `P` on `ParamRing 3` holds on
every `rootLeafSum (genericMatrix 3) (fernTree d 3) μ` (`1 ≤ d`) provided it holds on the
canonical representatives satisfying `IsFin3OrbitRep t vn` with `r = 0`. -/
theorem rootLeafSum_fernTree_fin3_orbit_reduce {d : ℕ} (hd : 1 ≤ d)
    (P : ParamRing 3 → Prop)
    (hinv : ∀ (σ : Equiv.Perm (Fin 3)) (p : ParamRing 3), P p → P (permParamRing σ p))
    (hcanon : ∀ (t : Fin 3 → Fin (d - 1) → Fin 3) (vn : Fin 3),
      IsFin3OrbitRep t vn →
      P (rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 0 t vn)))
    (μ : RootLeafLabeledTree (fernTree d 3) 3) :
    P (rootLeafSum (genericMatrix 3) (fernTree d 3) μ) := by
  obtain ⟨r, vn₀, t₀, _, _, _, hsum⟩ := rootLeafSum_fernTree_three_eq_sorted hd μ
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 r
  have hσ₁r : σ₁ r = 0 := Equiv.swap_apply_right 0 r
  obtain ⟨t₁, vn₁, _, _, hpair₁, hlast₁, _, _, hsort₁⟩ :=
    rootLeafSum_fernTupleRootLeaf_sort hd (by omega : 1 ≤ 3) (genericMatrix 3)
      0 (fun k q ↦ σ₁ (t₀ k q)) (σ₁ vn₀)
  by_cases hrep : IsFin3OrbitRep t₁ vn₁
  · have hP := hcanon t₁ vn₁ hrep
    rw [← hsort₁, ← hσ₁r, ← permParamRing_fernTupleRootLeaf σ₁ r t₀ vn₀] at hP
    have hP' := hinv σ₁⁻¹ _ hP
    rw [permParamRing_inv_apply] at hP'
    rwa [hsum]
  · let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hσ₂0 : σ₂ 0 = 0 := by decide
    obtain ⟨t₂, vn₂, _, _, hpair₂, hlast₂, hcnt_lt, hcnt_last, hsort₂⟩ :=
      rootLeafSum_fernTupleRootLeaf_sort hd (by omega : 1 ≤ 3) (genericMatrix 3)
        0 (fun k q ↦ σ₂ (t₁ k q)) (σ₂ vn₁)
    have h2 : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
    rw [h2] at hcnt_last
    have hc_lt : ∀ (k : Fin 3) (_ : k.1 < 2) (a : Fin 3),
        (List.ofFn (t₂ k)).count a = (List.ofFn (t₁ k)).count (σ₂ a) := fun k hk a ↦ by
      rw [hcnt_lt k (by simpa using hk), List.ofFn_comp', count_map_swap12]
    have hc_last : ∀ a : Fin 3,
        (vn₂ :: List.ofFn (t₂ 2)).count a = (vn₁ :: List.ofFn (t₁ 2)).count (σ₂ a) := fun a ↦ by
      rw [hcnt_last, show (σ₂ vn₁ :: List.ofFn fun q ↦ σ₂ (t₁ 2 q)) =
        (vn₁ :: List.ofFn (t₁ 2)).map σ₂ by simp [List.ofFn_comp'], count_map_swap12]
    have hrep₂ : IsFin3OrbitRep t₂ vn₂ := by
      rw [isFin3OrbitRep_iff] at hrep ⊢
      refine ⟨hpair₂ 0, hpair₂ 1, hlast₂, ?_⟩
      dsimp only
      rw [hc_lt 0 (by omega) 2, hc_lt 0 (by omega) 1, hc_lt 1 (by omega) 2,
        hc_lt 1 (by omega) 1, hc_last 2, hc_last 1]
      have hfail : ¬ ((List.ofFn (t₁ 0)).count 2 ≤ (List.ofFn (t₁ 0)).count 1 ∧
          ((List.ofFn (t₁ 0)).count 2 = (List.ofFn (t₁ 0)).count 1 →
            (List.ofFn (t₁ 1)).count 2 ≤ (List.ofFn (t₁ 1)).count 1 ∧
              ((List.ofFn (t₁ 1)).count 2 = (List.ofFn (t₁ 1)).count 1 →
                (vn₁ :: List.ofFn (t₁ 2)).count 2 ≤ (vn₁ :: List.ofFn (t₁ 2)).count 1))) :=
        fun h ↦ hrep ⟨hpair₁ 0, hpair₁ 1, hlast₁, h⟩
      have hs21 : σ₂ 2 = 1 := Equiv.swap_apply_right 1 2
      have hs12 : σ₂ 1 = 2 := Equiv.swap_apply_left 1 2
      rw [hs21, hs12]
      omega
    have hP := hcanon t₂ vn₂ hrep₂
    rw [← hsort₂, ← hσ₂0, ← permParamRing_fernTupleRootLeaf σ₂ 0 t₁ vn₁, ← hsort₁, ← hσ₁r,
      ← permParamRing_fernTupleRootLeaf σ₁ r t₀ vn₀] at hP
    have hP' := hinv σ₁⁻¹ _ (hinv σ₂⁻¹ _ hP)
    rw [permParamRing_inv_apply, permParamRing_inv_apply] at hP'
    rwa [hsum]

/-- $S_3$-orbit ideal-membership reduction for `n = 3`. -/
theorem rootLeafSum_fernTree_fin3_mem_jacobianIdeal_of_canon {d : ℕ} (hd : 1 ≤ d)
    (hcanon : ∀ (t : Fin 3 → Fin (d - 1) → Fin 3) (vn : Fin 3),
      IsFin3OrbitRep t vn →
      rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 0 t vn) ∈
        jacobianIdeal d 3)
    (μ : RootLeafLabeledTree (fernTree d 3) 3) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) μ ∈ jacobianIdeal d 3 :=
  rootLeafSum_fernTree_fin3_orbit_reduce hd (fun p ↦ p ∈ jacobianIdeal d 3)
    (fun σ p hp ↦ (permParamRing_mem_jacobianIdeal_iff hd σ p).mpr hp) hcanon μ

end SnEquivariance

/-! ### 4. Three-to-Two Variable Projection for `SparsePoly` Certificates -/

section Projection3To2

/-- Ring homomorphism `ParamRing 3 →+* ParamRing 2` projecting variables `a_{u,v}` with
`u, v < 2` to `ParamRing 2` and killing row `2` and column `2`. -/
noncomputable def projParam32 : ParamRing 3 →+* ParamRing 2 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun uv : Fin 3 × Fin 3 ↦
      if hu : uv.1.1 < 2 then
        if hv : uv.2.1 < 2 then paramVar ⟨uv.1.1, hu⟩ ⟨uv.2.1, hv⟩ else 0
      else 0)

/-- Definitional characterization of `projParam32`. -/
theorem projParam32_def :
    projParam32 =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun uv : Fin 3 × Fin 3 ↦
          if hu : uv.1.1 < 2 then
            if hv : uv.2.1 < 2 then paramVar ⟨uv.1.1, hu⟩ ⟨uv.2.1, hv⟩ else 0
          else 0) := by rfl

@[simp, grind =]
theorem projParam32_C (q : ℚ) : projParam32 (MvPolynomial.C q) = MvPolynomial.C q := by
  simp [projParam32_def]

@[simp, grind =]
theorem projParam32_paramVar_castSucc (i j : Fin 2) :
    projParam32 (paramVar i.castSucc j.castSucc) = paramVar i j := by
  fin_cases i <;> fin_cases j <;> simp [projParam32_def, paramVar_def]

@[simp, grind =]
theorem projParam32_paramVar_two_left (j : Fin 3) :
    projParam32 (paramVar 2 j) = 0 := by
  simp [projParam32_def, paramVar_def]

@[simp, grind =]
theorem projParam32_paramVar_two_right (i : Fin 3) :
    projParam32 (paramVar i 2) = 0 := by
  fin_cases i <;> simp [projParam32_def, paramVar_def]

/-- Mapping `degLinearJacobian (genericMatrix 3) d` by `projParam32` yields the embedded
two-variable Jacobian
`MvPolynomial.rename Fin.castSucc (degLinearJacobian (genericMatrix 2) d)`. -/
theorem projParam32_degLinearJacobian (d : ℕ) :
    (degLinearJacobian (genericMatrix 3) d).map projParam32 =
      MvPolynomial.rename Fin.castSucc (degLinearJacobian (genericMatrix 2) d) := by
  let Φ : MvPolynomial (Fin 3) (ParamRing 3) →+* MvPolynomial (Fin 3) (ParamRing 2) :=
    MvPolynomial.map projParam32
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  let J₂ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) (ParamRing 2)) :=
    (MvPolynomial.jacobianMatrix (degLinearPolyMap (genericMatrix 2) d)).map
      (MvPolynomial.rename Fin.castSucc)
  change Φ (degLinearJacobian (genericMatrix 3) d) = _
  rw [degLinearJacobian_def, RingHom.map_det, ← Matrix.det_reindex_self e.symm]
  have hblocks :
      Matrix.reindex e.symm e.symm
          (Φ.mapMatrix (MvPolynomial.jacobianMatrix (degLinearPolyMap (genericMatrix 3) d))) =
        Matrix.fromBlocks J₂ 0 0 1 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · have hi : e (Sum.inl i) = i.castSucc := rfl
      have hj : e (Sum.inl j) = j.castSucc := rfl
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hi, hj,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₁, J₂]
      rw [jacobianMatrix_degLinearPolyMap_apply, jacobianMatrix_degLinearPolyMap_apply]
      simp only [Φ, genericMatrix_apply, map_sub, map_mul, map_pow, MvPolynomial.map_C,
        MvPolynomial.rename_C, map_natCast, projParam32_paramVar_castSucc, map_sum,
        MvPolynomial.map_X, MvPolynomial.rename_X]
      rw [Fin.sum_univ_castSucc, show Fin.last 2 = (2 : Fin 3) from rfl]
      have hsum :
          (∑ x : Fin 2, MvPolynomial.C (projParam32 (paramVar i.castSucc x.castSucc)) *
            MvPolynomial.X x.castSucc) +
            MvPolynomial.C (projParam32 (paramVar i.castSucc 2)) * MvPolynomial.X 2 =
          ∑ x : Fin 2, MvPolynomial.C (paramVar i x) * MvPolynomial.X x.castSucc := by
        simp [projParam32_paramVar_castSucc, projParam32_paramVar_two_right]
      rw [hsum]
      by_cases hij : i = j <;> simp [hij]
    · have hi : e (Sum.inl i) = i.castSucc := rfl
      have hj : e (Sum.inr j) = 2 := by fin_cases j; rfl
      have hne : i.castSucc ≠ 2 := (Fin.castSucc_lt_last i).ne
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hi, hj,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [jacobianMatrix_degLinearPolyMap_apply]
      simp [Φ, hne]
    · have hi : e (Sum.inr i) = 2 := by fin_cases i; rfl
      have hj : e (Sum.inl j) = j.castSucc := rfl
      have hne : (2 : Fin 3) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne.symm
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hi, hj,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [jacobianMatrix_degLinearPolyMap_apply]
      simp [Φ, hne]
    · have hi : e (Sum.inr i) = 2 := by fin_cases i; rfl
      have hij : i = j := Subsingleton.elim i j
      subst hij
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hi,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.fromBlocks_apply₂₂]
      rw [jacobianMatrix_degLinearPolyMap_apply]
      simp [Φ]
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, degLinearJacobian_def]
  exact (RingHom.map_det
    (R := MvPolynomial (Fin 2) (ParamRing 2)) (S := MvPolynomial (Fin 3) (ParamRing 2))
    (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)).toRingHom _).symm

/-- For `2 ≤ d`, `projParam32` sends `jacobianIdeal d 3` into `jacobianIdeal d 2`. -/
theorem projParam32_mem_jacobianIdeal {d : ℕ} (hd : 2 ≤ d) {p : ParamRing 3}
    (hp : p ∈ jacobianIdeal d 3) : projParam32 p ∈ jacobianIdeal d 2 := by
  have hle : jacobianIdeal d 3 ≤ Ideal.comap projParam32 (jacobianIdeal d 2) := by
    rw [jacobianIdeal_of_two_le hd, Ideal.span_le]
    rintro q ⟨α, hα, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, jacobianCoeff_def, ← MvPolynomial.coeff_map,
      projParam32_degLinearJacobian]
    by_cases hα2 : α 2 = 0
    · let β : Fin 2 →₀ ℕ := Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1)
      have hmap : β.mapDomain Fin.castSucc = α := by
        ext i
        fin_cases i <;> simp [β, hα2, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      have hβ : β ≠ 0 := fun hz ↦ hα (by rw [← hmap, hz, Finsupp.mapDomain_zero])
      rw [← hmap,
        MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective (n := 2)),
        ← jacobianCoeff_def]
      exact jacobianCoeff_mem_jacobianIdeal hd hβ
    · have hzero :
          (MvPolynomial.rename Fin.castSucc (degLinearJacobian (genericMatrix 2) d)).coeff α =
            0 := by
        refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu ↦ False.elim <| hα2 ?_
        have hnot : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
          rintro ⟨x, hx⟩
          have hlt := Fin.castSucc_lt_last x
          rw [hx] at hlt
          exact lt_irrefl _ hlt
        exact (DFunLike.congr_fun hu 2).symm.trans (Finsupp.mapDomain_of_notMem_range u 2 hnot)
      rw [hzero]
      exact (jacobianIdeal d 2).zero_mem
  exact hle hp

/-- Check whether a packed 9-variable monomial `m` involves no row-2 or col-2 parameters. -/
@[expose] def isMon2 (m : ℕ) : Bool :=
  (monDigit m 2 == 0) && (monDigit m 5 == 0) && (monDigit m 6 == 0) &&
    (monDigit m 7 == 0) && (monDigit m 8 == 0)

/-- Drop all monomials of a `SparsePoly` involving row `2` or column `2` parameters. -/
@[expose] def dropRowCol2 (p : SparsePoly) : SparsePoly :=
  p.filter fun mc ↦ isMon2 mc.1

/-- Generator array for `J_{d, 2}` projected from `jacGenList d` via `dropRowCol2`. -/
@[expose] def dropRowCol2JacGens (d : ℕ) : Array SparsePoly :=
  (((jacGenList d).map fun ap ↦ dropRowCol2 ap.2).filter fun g ↦ !g.isEmpty).toArray

private theorem monDigit_eq (m k : ℕ) : monDigit m k = (m / 64 ^ k) % 64 := rfl

private theorem monMaxDigit_eq (m b : ℕ) :
    monMaxDigit m b = ((m < 64 ^ 9) && (List.finRange 9).all fun k ↦ monDigit m k.1 ≤ b) := rfl

private theorem monDigit_sub_pow64 {m k l : ℕ} (hk : 1 ≤ monDigit m k) :
    monDigit (m - 64 ^ k) l = if l = k then monDigit m k - 1 else monDigit m l := by
  have hm_ge : 64 ^ k ≤ m := by
    by_contra! hlt
    rw [monDigit_eq, Nat.div_eq_of_lt hlt] at hk
    omega
  rcases Nat.lt_trichotomy l k with hl | rfl | hl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl.ne), monDigit_eq, monDigit_eq]
    let t := k - l - 1
    have hpow : 64 ^ k = (64 * 64 ^ t) * 64 ^ l := by
      rw [← pow_succ', ← pow_add, show (t + 1) + l = k by omega]
    have hdiv : m / 64 ^ l = (m - 64 ^ k) / 64 ^ l + 64 * 64 ^ t := by
      conv_lhs => rw [show m = (m - 64 ^ k) + (64 * 64 ^ t) * 64 ^ l by rw [← hpow]; omega]
      exact Nat.add_mul_div_right _ _ (by positivity)
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [↓reduceIte]
    rw [monDigit_eq] at hk
    rw [monDigit_eq, monDigit_eq]
    have hm_div : m / 64 ^ l = (m - 64 ^ l) / 64 ^ l + 1 := by
      conv_lhs => rw [show m = (m - 64 ^ l) + 1 * 64 ^ l by omega]
      exact Nat.add_mul_div_right _ 1 (by positivity)
    rw [show (m - 64 ^ l) / 64 ^ l = m / 64 ^ l - 1 by rw [hm_div, Nat.add_sub_cancel]]
    set x := m / 64 ^ l
    have hx_pos : 1 ≤ x % 64 := hk
    have hlt : x % 64 < 64 := Nat.mod_lt x (by omega)
    have hq : x = 64 * (x / 64) + x % 64 := (Nat.div_add_mod x 64).symm
    have hx1 : x - 1 = (x % 64 - 1) + 64 * (x / 64) := by omega
    rw [hx1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl.ne'), monDigit_eq, monDigit_eq]
    rw [monDigit_eq] at hk
    let q := m / 64 ^ (k + 1)
    let r := (m / 64 ^ k) % 64
    have hr_pos : 1 ≤ r := hk
    have hr_lt : r < 64 := Nat.mod_lt _ (by omega)
    have hmk : m / 64 ^ k = r + 64 * q := by
      have hdiv64 : (m / 64 ^ k) / 64 = q := by
        dsimp [q]; rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h := (Nat.div_add_mod (m / 64 ^ k) 64).symm
      rw [hdiv64] at h; omega
    have hm_split : m = m % 64 ^ k + 64 ^ k * r + q * 64 ^ (k + 1) := by
      calc m = 64 ^ k * (m / 64 ^ k) + m % 64 ^ k := (Nat.div_add_mod m (64 ^ k)).symm
        _ = m % 64 ^ k + 64 ^ k * r + q * 64 ^ (k + 1) := by rw [hmk, pow_succ]; ring
    have hm_sub : m - 64 ^ k = (m % 64 ^ k + 64 ^ k * (r - 1)) + q * 64 ^ (k + 1) := by
      have h1 : 64 ^ k * r = 64 ^ k * (r - 1) + 64 ^ k := by
        calc 64 ^ k * r = 64 ^ k * ((r - 1) + 1) := by rw [Nat.sub_add_cancel hr_pos]
          _ = 64 ^ k * (r - 1) + 64 ^ k := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : m = ((m % 64 ^ k + 64 ^ k * (r - 1)) + q * 64 ^ (k + 1)) + 64 ^ k := by
        conv_lhs => rw [hm_split, h1]
        ring
      conv_lhs => rw [h2]
      rw [Nat.add_sub_cancel]
    have hrem_lt : m % 64 ^ k + 64 ^ k * (r - 1) < 64 ^ (k + 1) := by
      have hmod : m % 64 ^ k < 64 ^ k := Nat.mod_lt _ (by positivity)
      have hmul : 64 ^ k * (r - 1) ≤ 64 ^ k * 63 := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ]; omega
    have hdiv_k1 : (m - 64 ^ k) / 64 ^ (k + 1) = m / 64 ^ (k + 1) := by
      rw [hm_sub, Nat.add_mul_div_right _ q (by positivity), Nat.div_eq_of_lt hrem_lt, zero_add]
    have hpow_l : 64 ^ l = 64 ^ (k + 1) * 64 ^ (l - (k + 1)) := by
      rw [← pow_add, show (k + 1) + (l - (k + 1)) = l by omega]
    rw [hpow_l, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_k1]

private theorem projParam32_evalMon_of_not_isMon2 {m : ℕ}
    (hm_bd : monMaxDigit m 62 = true) (hm : isMon2 m = false) :
    projParam32 (evalMon m) = 0 := by
  have hex : ∃ k : Fin 9, (k.1 = 2 ∨ k.1 = 5 ∨ k.1 = 6 ∨ k.1 = 7 ∨ k.1 = 8) ∧
      1 ≤ monDigit m k.1 := by
    simp only [isMon2, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
    rcases hm with ((((h | h) | h) | h) | h)
    · exact ⟨⟨2, by omega⟩, Or.inl rfl, Nat.pos_of_ne_zero h⟩
    · exact ⟨⟨5, by omega⟩, Or.inr (Or.inl rfl), Nat.pos_of_ne_zero h⟩
    · exact ⟨⟨6, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), Nat.pos_of_ne_zero h⟩
    · exact ⟨⟨7, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Nat.pos_of_ne_zero h⟩
    · exact ⟨⟨8, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))), Nat.pos_of_ne_zero h⟩
  obtain ⟨k, hk, hdig⟩ := hex
  let i : Fin 3 := ⟨k.1 / 3, Nat.div_lt_of_lt_mul k.2⟩
  let j : Fin 3 := ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩
  have hvar : varMon i j = 64 ^ k.1 := congrArg (64 ^ ·) (by dsimp [i, j]; omega)
  have hle : varMon i j ≤ m := by
    rw [hvar]
    by_contra! hlt
    rw [monDigit_eq, Nat.div_eq_of_lt hlt] at hdig
    omega
  rw [monMaxDigit_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm_bd
  have hm'_bd : monMaxDigit (m - varMon i j) 62 = true := by
    rw [monMaxDigit_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hm_bd.1, fun l hl ↦ ?_⟩
    rw [decide_eq_true_eq, hvar, monDigit_sub_pow64 hdig]
    have hdk : monDigit m k.1 ≤ 62 := decide_eq_true_eq.mp (hm_bd.2 k (List.mem_finRange k))
    have hdl := decide_eq_true_eq.mp (hm_bd.2 l hl)
    split_ifs <;> omega
  have hev : evalMon m = paramVar i j * evalMon (m - varMon i j) := by
    conv_lhs => rw [show m = varMon i j + (m - varMon i j) by omega]
    rw [evalMon_add (monMaxDigit_varMon i j) hm'_bd (by omega), evalMon_varMon]
  have hz : projParam32 (paramVar i j) = 0 := by
    rcases hk with h | h | h | h | h
    · rw [show j = 2 from Fin.ext (by dsimp [j]; omega), projParam32_paramVar_two_right]
    · rw [show j = 2 from Fin.ext (by dsimp [j]; omega), projParam32_paramVar_two_right]
    · rw [show i = 2 from Fin.ext (by dsimp [i]; omega), projParam32_paramVar_two_left]
    · rw [show i = 2 from Fin.ext (by dsimp [i]; omega), projParam32_paramVar_two_left]
    · rw [show i = 2 from Fin.ext (by dsimp [i]; omega), projParam32_paramVar_two_left]
  rw [hev, map_mul, hz, zero_mul]

/-- Dropping row/col-2 monomials preserves `projParam32 (evalPoly p)` for bounded `p`. -/
theorem projParam32_evalPoly_dropRowCol2 {p : SparsePoly} (hp : polyMaxDigit 62 p = true) :
    projParam32 (evalPoly (dropRowCol2 p)) = projParam32 (evalPoly p) := by
  induction p with
  | nil => simp [dropRowCol2]
  | cons mc t ih =>
    rcases mc with ⟨m, c⟩
    rw [polyMaxDigit_cons] at hp
    rw [dropRowCol2, List.filter_cons]
    by_cases hm : isMon2 m = true
    · simp only [hm, ↓reduceIte, evalPoly_cons, map_add]
      change projParam32 (MvPolynomial.C (c : ℚ) * evalMon m) +
          projParam32 (evalPoly (dropRowCol2 t)) = _
      rw [ih hp.2]
    · have hfalse : isMon2 m = false := Bool.eq_false_iff.mpr hm
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, evalPoly_cons, map_add, map_mul,
        projParam32_evalMon_of_not_isMon2 hp.1 hfalse, mul_zero, zero_add]
      exact ih hp.2

/-- Filtering by `dropRowCol2` preserves the coordinate digit bound `polyMaxDigit b`. -/
theorem polyMaxDigit_dropRowCol2 {b : ℕ} {p : SparsePoly} (hp : polyMaxDigit b p = true) :
    polyMaxDigit b (dropRowCol2 p) = true := by
  induction p with
  | nil => simp [dropRowCol2, polyMaxDigit_nil]
  | cons mc t ih =>
    rw [polyMaxDigit_cons] at hp
    rw [dropRowCol2, List.filter_cons]
    split_ifs
    · exact polyMaxDigit_cons.mpr ⟨hp.1, ih hp.2⟩
    · exact ih hp.2

/-- Projected generators in `dropRowCol2JacGens d` evaluate under `projParam32` into
`jacobianIdeal d 2` and satisfy `polyMaxDigit 31`. -/
theorem dropRowCol2JacGens_spec {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true) :
    (∀ g ∈ (dropRowCol2JacGens d).toList, projParam32 (evalPoly g) ∈ jacobianIdeal d 2) ∧
      (∀ g ∈ (dropRowCol2JacGens d).toList, polyMaxDigit 31 g = true) := by
  obtain ⟨hmem, hbd⟩ := jacGenList_spec hd hd10 hs
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · simp only [dropRowCol2JacGens, List.toList_toArray, List.mem_filter, List.mem_map] at hg
    rcases hg.1 with ⟨⟨a, p⟩, hap, rfl⟩
    have hp31 := hbd p (List.mem_map.mpr ⟨(a, p), hap, rfl⟩)
    rw [projParam32_evalPoly_dropRowCol2 (polyMaxDigit_mono (by omega : 31 ≤ 62) hp31)]
    exact projParam32_mem_jacobianIdeal hd (hmem p (List.mem_map.mpr ⟨(a, p), hap, rfl⟩))
  · simp only [dropRowCol2JacGens, List.toList_toArray, List.mem_filter, List.mem_map] at hg
    rcases hg.1 with ⟨⟨a, p⟩, hap, rfl⟩
    exact polyMaxDigit_dropRowCol2 (hbd p (List.mem_map.mpr ⟨(a, p), hap, rfl⟩))

/-- Certified ideal membership in `jacobianIdeal d 2` via
`checkIdealBatch (dropRowCol2JacGens d)`. -/
theorem mem_jacobianIdeal_two_of_checkIdealBatch {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
    (items : List (SparsePoly × ℤ × List (ℤ × ℕ × ℕ)))
    (hbatch : checkIdealBatch (dropRowCol2JacGens d) items = true) :
    ∀ it ∈ items, projParam32 (evalPoly it.1) ∈ jacobianIdeal d 2 := by
  obtain ⟨hmem, hbd⟩ := dropRowCol2JacGens_spec hd hd10 hs
  exact evalPoly_mem_of_checkIdealBatch (I := Ideal.comap projParam32 (jacobianIdeal d 2))
    (dropRowCol2JacGens d) hmem hbd items hbatch

/-- Computable fern product `(M(t₀) * M(t₁))_{r, vn}` in `SparsePoly` over `{0, 1}`. -/
@[expose] def fernDoubleProdSparse (r vn : Fin 2) (t₀ t₁ : List (Fin 2)) : SparsePoly :=
  let m0 (u v : Fin 2) := tupleScaledSparse (t₀.map Fin.castSucc) u.castSucc v.castSucc
  let m1 (u v : Fin 2) := tupleScaledSparse (t₁.map Fin.castSucc) u.castSucc v.castSucc
  sumPolys ((List.finRange 2).map fun x ↦ mulPoly (m0 r x) (m1 x vn))

/-- Evaluating `fernDoubleProdSparse r vn (List.ofFn (t 0)) (List.ofFn (t 1))` and projecting via
`projParam32` yields
`rootLeafSum (genericMatrix 2) (fernTree d 2) (fernTupleRootLeaf d 2 r t vn)`. -/
theorem projParam32_evalPoly_fernDoubleProdSparse {d : ℕ} (hd1 : 1 ≤ d) (hd20 : d ≤ 20)
    (r vn : Fin 2) (t : Fin 2 → Fin (d - 1) → Fin 2) :
    projParam32 (evalPoly (fernDoubleProdSparse r vn (List.ofFn (t 0)) (List.ofFn (t 1)))) =
      rootLeafSum (genericMatrix 2) (fernTree d 2) (fernTupleRootLeaf d 2 r t vn) ∧
      polyMaxDigit (2 * d)
        (fernDoubleProdSparse r vn (List.ofFn (t 0)) (List.ofFn (t 1))) = true := by
  have hts : ∀ k u v,
      projParam32 (evalPoly (tupleScaledSparse ((List.ofFn (t k)).map Fin.castSucc)
        (Fin.castSucc u) (Fin.castSucc v))) = tupleScaledMatrix (genericMatrix 2) (t k) u v ∧
      polyMaxDigit d (tupleScaledSparse ((List.ofFn (t k)).map Fin.castSucc)
        (Fin.castSucc u) (Fin.castSucc v)) = true := by
    intro k u v
    rw [List.map_ofFn]
    obtain ⟨hev, hbd⟩ :=
      evalPoly_tupleScaledSparse hd1 hd20 (Fin.castSucc ∘ t k) (Fin.castSucc u) (Fin.castSucc v)
    refine ⟨?_, hbd⟩
    rw [hev, tupleScaledMatrix_apply, tupleScaledMatrix_apply, genericMatrix_apply,
      genericMatrix_apply, map_mul, projParam32_paramVar_castSucc, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun q _ ↦ by simp [genericMatrix_apply]
  have hev : ∀ k u v,
      projParam32 (evalPoly (tupleScaledSparse ((List.ofFn (t k)).map Fin.castSucc)
        (Fin.castSucc u) (Fin.castSucc v))) = tupleScaledMatrix (genericMatrix 2) (t k) u v :=
    fun k u v ↦ (hts k u v).1
  have hbd : ∀ k u v,
      polyMaxDigit d (tupleScaledSparse ((List.ofFn (t k)).map Fin.castSucc)
        (Fin.castSucc u) (Fin.castSucc v)) = true :=
    fun k u v ↦ (hts k u v).2
  refine ⟨?_, ?_⟩
  · rw [fernDoubleProdSparse, evalPoly_sumPolys, map_list_sum, List.map_map]
    have hterm : ∀ x : Fin 2,
        projParam32 (evalPoly (mulPoly
          (tupleScaledSparse ((List.ofFn (t 0)).map Fin.castSucc)
            (Fin.castSucc r) (Fin.castSucc x))
          (tupleScaledSparse ((List.ofFn (t 1)).map Fin.castSucc)
            (Fin.castSucc x) (Fin.castSucc vn)))) =
          tupleScaledMatrix (genericMatrix 2) (t 0) r x *
            tupleScaledMatrix (genericMatrix 2) (t 1) x vn := by
      intro x
      rw [evalPoly_mulPoly (hbd 0 r x) (hbd 1 x vn) (by omega), map_mul, hev 0, hev 1]
    rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, Function.comp_apply, List.sum_cons, List.sum_nil,
      add_zero, hterm, Fin.succ_zero_eq_one]
    rw [rootLeafSum_fernTupleRootLeaf hd1 (by omega : 1 ≤ 2) (genericMatrix 2) r t vn,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.succ_zero_eq_one]
  · rw [fernDoubleProdSparse]
    refine polyMaxDigit_sumPolys _ fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
    rw [show 2 * d = d + d by omega]
    exact polyMaxDigit_mulPoly (hbd 0 r x) (hbd 1 x vn) (by omega)

end Projection3To2

end Papers.arxiv_2111_03771

end
