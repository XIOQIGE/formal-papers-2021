module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adam Buzzard, Nathan Shank,
"Vertex and Mixed $k$-Diameter Component Connectivity", arXiv:2111.04262 (v1),
https://arxiv.org/abs/2111.04262. Original paper copyright (c) 2021 Adam Buzzard, Nathan Shank,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_04262.Defs
public import Papers.arxiv_2111_04262.RAryTree

/-!
# Vertex $k$-Diameter Component Connectivity of Perfect $r$-ary Trees

This module formalizes the $k$-diameter component vertex connectivity $CV_k(T_{r, l})$ of the
perfect $r$-ary tree $T_{r, l}$ of height $l \in \mathbb{N}$ from Section 3.5 ("Perfect $r$-ary
Trees") of Adam Buzzard and Nathan Shank, *Vertex and Mixed $k$-Diameter Component Connectivity*
(`arXiv:2111.04262v1`).

Let $V' \subseteq V(T_{r, l})$ (`SimpleGraph.perfectRAryTreeDisconnectingSet r l k`) consist of all
vertices whose $1$-indexed level is an integer multiple of $\lceil k / 2 \rceil + 1$. We prove:
1. Deleting $V'$ always places $T_{r, l}$ into a $k$-diameter failure state, so $V'$ is a
   $k$-diameter component vertex disconnecting set and $CV_k(T_{r, l}) \le \lvert V' \rvert$ for
   all $r, l, k \in \mathbb{N}$.
2. When $r \ge 2$, for every $v \in V'$ the induced height-$\lceil k / 2 \rceil$ descendant subtree
   $T_v^{\lceil k / 2 \rceil}$ has diameter $2 \lceil k / 2 \rceil \ge k$ and therefore contains a
   geodesic $k$-path of $T_{r, l}$. Because $\{T_v^{\lceil k / 2 \rceil} : v \in V'\}$ are pairwise
   vertex-disjoint, $T_{r, l}$ contains $\lvert V' \rvert$ pairwise vertex-disjoint $k$-paths.
3. Combining the upper and lower bounds yields $CV_k(T_{r, l}) = \lvert V' \rvert$ and the closed
   form for $r \ge 2$, together with its specialization to `SimpleGraph.perfectBinaryTree`, the
   exact formula $CV_k(T_{1, l}) = \lfloor (l + 1) / (k + 1) \rfloor$ at $r = 1$ ($k \ge 1$),
   boundary counterexamples at $r = 1$, and concrete evaluations on $T_{2, 3}$.

## Main declarations

* Disconnecting upper bound for $V'$:
  `SimpleGraph.perfectRAryTreeDisconnectingSet_zero`,
  `SimpleGraph.isKDiameterVertexDisconnecting_perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_le`.
* Subtree operational state and pairwise vertex-disjoint $k$-paths for $r \ge 2$:
  `SimpleGraph.not_isKDiameterFailureState_induce_perfectRArySubtreeSet`,
  `SimpleGraph.hasVertexDisjointKPaths_perfectRAryTree`.
* Exact $k$-diameter component vertex connectivity for $r \ge 2$ and binary specialization:
  `SimpleGraph.cvConnectivity_perfectRAryTree_eq_card`,
  `SimpleGraph.cvConnectivity_perfectRAryTree`,
  `SimpleGraph.isKDiameterVertexDisconnecting_card_eq_cvConnectivity_perfectRAryTree`,
  `SimpleGraph.cvConnectivity_perfectBinaryTree`.
* Unary ($r = 1$) exact formula, boundary counterexamples, and $T_{2, 3}$ benchmarks:
  `SimpleGraph.hasVertexDisjointKPaths_perfectRAryTree_one`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_one`,
  `SimpleGraph.diam_perfectRAryTree_one_ne_two_mul`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_one_one_two`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_one_one_two_ne_card`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_two_three_two`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_two_three_three`.

## Source correspondence

Corresponds to `Shank-Buzzard-May2021.tex` (`arXiv:2111.04262v1`),
Section 3.5 ("Perfect $r$-ary Trees", lines 288–328):
* Minimum disconnecting set summary (line 288):
  `SimpleGraph.not_isKDiameterFailureState_induce_perfectRArySubtreeSet`,
  `SimpleGraph.isKDiameterVertexDisconnecting_perfectRAryTreeDisconnectingSet`,
  `SimpleGraph.isKDiameterVertexDisconnecting_card_eq_cvConnectivity_perfectRAryTree`.
* Theorem 3.5 (`\label{VertexTrees}`, lines 291–327):
  `SimpleGraph.hasVertexDisjointKPaths_perfectRAryTree`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_le`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_eq_card`,
  `SimpleGraph.cvConnectivity_perfectRAryTree`.
* Figure 1 binary tree $T_{2, 3}$ ($r = 2, l = 3$, line 258):
  `SimpleGraph.cvConnectivity_perfectBinaryTree`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_two_three_two`,
  `SimpleGraph.cvConnectivity_perfectRAryTree_two_three_three`.

## Formalization notes

In `arXiv:2111.04262v1`, Section 3.5 (line 246 and `\label{VertexTrees}`, lines 291–296) states
that $r, l, k$ are positive integers (with $k \ge 2$ assumed across Section 3 on line 189), without
restricting the branching factor to $r \ge 2$:
1. At $r = 1$, the denominator $r^{\lceil k / 2 \rceil + 1} - 1$ in the displayed closed-form
   quotient equals $0$, and the proof step $\mathrm{diam}(T_{r, a}) = 2a$ (line 302) does not hold
   for $a \ge 1$ because $T_{1, a} \cong P_{a + 1}$ has diameter $a$ rather than $2a$
   (`SimpleGraph.diam_perfectRAryTree_one_ne_two_mul`).
2. Consequently, $V'$ need not be a minimum $k$-diameter disconnecting set when $r = 1$: at
   $r = 1, l = 1, k = 2$, $T_{1, 1} \cong P_2$ already has diameter $1 < 2$, so
   $CV_2(T_{1, 1}) = 0 \ne 1 = \lvert V' \rvert$
   (`SimpleGraph.cvConnectivity_perfectRAryTree_one_one_two`,
   `SimpleGraph.cvConnectivity_perfectRAryTree_one_one_two_ne_card`).
3. Imposing $r \ge 2$ makes both $CV_k(T_{r, l}) = \lvert V' \rvert$ and the closed-form quotient
   hold unconditionally for all $l, k \in \mathbb{N}$
   (`SimpleGraph.cvConnectivity_perfectRAryTree_eq_card`,
   `SimpleGraph.cvConnectivity_perfectRAryTree`), while for $r = 1$ and $k \ge 1$ the exact value
   is $CV_k(T_{1, l}) = \lfloor (l + 1) / (k + 1) \rfloor$
   (`SimpleGraph.cvConnectivity_perfectRAryTree_one`).
-/

public section

namespace Papers.arxiv_2111_04262

open SimpleGraph

/-! ### 1. Disconnecting Property of $V'$ and Upper Bound on $CV_k(T_{r, l})$ -/

/-- At threshold $k = 0$, the level-multiple disconnecting set contains every vertex of
$T_{r, l}$. -/
@[simp, grind =]
theorem perfectRAryTreeDisconnectingSet_zero (r l : ℕ) :
    perfectRAryTreeDisconnectingSet r l 0 = Finset.univ := by
  ext v
  simp [mem_perfectRAryTreeDisconnectingSet_iff]

/-- For all $r, l, k \in \mathbb{N}$, `perfectRAryTreeDisconnectingSet r l k` is a $k$-diameter
component vertex disconnecting set of `perfectRAryTree r l`. -/
theorem isKDiameterVertexDisconnecting_perfectRAryTreeDisconnectingSet (r l k : ℕ) :
    IsKDiameterVertexDisconnecting (perfectRAryTree r l) k
      (perfectRAryTreeDisconnectingSet r l k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [perfectRAryTreeDisconnectingSet_zero]
    exact isKDiameterVertexDisconnecting_univ (perfectRAryTree r l) 0
  · rw [isKDiameterVertexDisconnecting_iff_failureState,
      isKDiameterFailureState_iff_forall_edist_lt]
    intro x y hreach
    exact edist_lt_of_induce_compl_disconnectingSet hk hreach

/-- For all $r, l, k \in \mathbb{N}$, the $k$-diameter component vertex connectivity of $T_{r, l}$
is at most the cardinality of `perfectRAryTreeDisconnectingSet r l k`. -/
theorem cvConnectivity_perfectRAryTree_le (r l k : ℕ) :
    cvConnectivity (perfectRAryTree r l) k ≤ (perfectRAryTreeDisconnectingSet r l k).card :=
  cvConnectivity_le_card (G := perfectRAryTree r l) _
    (isKDiameterVertexDisconnecting_perfectRAryTreeDisconnectingSet r l k)

/-! ### 2. Subtree Operational State and Pairwise Vertex-Disjoint $k$-Paths -/

private lemma support_treeWalk_subset_subtreeSet {r l h : ℕ}
    {w x y : PerfectRAryTreeVertex r l}
    (hx : x ∈ perfectRArySubtreeSet w h) (hy : y ∈ perfectRArySubtreeSet w h) :
    ∀ z ∈ (treeWalk x y).support, z ∈ perfectRArySubtreeSet w h := by
  obtain ⟨hx_lo, hx_hi, hx_anc⟩ := mem_perfectRArySubtreeSet_iff_ancestor.mp hx
  obtain ⟨hy_lo, hy_hi, hy_anc⟩ := mem_perfectRArySubtreeSet_iff_ancestor.mp hy
  have hlca : x.lcaLevel y ≤ w.levelIdx.val :=
    PerfectRAryTreeVertex.lcaLevel_le_of_common_ancestor
      (max_le hx_hi hy_hi) (by have := w.levelIdx.isLt; omega) (hx_anc.trans hy_anc.symm)
  have arm_mem : ∀ {a : PerfectRAryTreeVertex r l} {s : ℕ},
      w.levelIdx.val - h ≤ a.levelIdx.val →
      a.ancestor (w.levelIdx.val - a.levelIdx.val) = w →
      a.levelIdx.val + s ≤ w.levelIdx.val →
      a.ancestor s ∈ perfectRArySubtreeSet w h := by
    intro a s hlo hanc hhi
    have hs : a.levelIdx.val + s ≤ l := by have := w.levelIdx.isLt; omega
    have hlvl := a.ancestor_levelIdx_val_of_le hs
    refine mem_perfectRArySubtreeSet_iff_ancestor.mpr ⟨by omega, by omega, ?_⟩
    rw [a.ancestor_ancestor,
      show s + (w.levelIdx.val - (a.ancestor s).levelIdx.val) =
        w.levelIdx.val - a.levelIdx.val by omega]
    exact hanc
  intro z hz
  rcases mem_support_treeWalk_iff.mp hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact arm_mem hx_lo hx_anc (by omega)
  · exact arm_mem hy_lo hy_anc (by omega)

/-- For $r \ge 2$ and every vertex `v ∈ perfectRAryTreeDisconnectingSet r l k`, the induced
height-$\lceil k / 2 \rceil$ descendant subtree on `perfectRArySubtreeSet v ((k + 1) / 2)` is not
in a $k$-diameter failure state. -/
theorem not_isKDiameterFailureState_induce_perfectRArySubtreeSet {r : ℕ} (hr : 2 ≤ r)
    {l k : ℕ} {v : PerfectRAryTreeVertex r l}
    (hv : v ∈ perfectRAryTreeDisconnectingSet r l k) :
    ¬ IsKDiameterFailureState ((perfectRAryTree r l).induce
      (perfectRArySubtreeSet v ((k + 1) / 2))) k := by
  have hh : (k + 1) / 2 ≤ v.levelIdx.val :=
    le_levelIdx_of_mem_perfectRAryTreeDisconnectingSet hv
  rw [Iso.isKDiameterFailureState_iff (perfectRArySubtreeIso hh),
    Connected.isKDiameterFailureState_iff_diam_lt (connected_perfectRAryTree r ((k + 1) / 2)),
    diam_perfectRAryTree hr ((k + 1) / 2)]
  omega

private lemma exists_kPath_in_perfectRArySubtreeSet {r : ℕ} (hr : 2 ≤ r) {l k : ℕ}
    {v : PerfectRAryTreeVertex r l} (hv : v ∈ perfectRAryTreeDisconnectingSet r l k) :
    ∃ x y : PerfectRAryTreeVertex r l,
      IsKPath (perfectRAryTree r l) k (treeWalk x y) ∧
        ∀ z ∈ (treeWalk x y).support, z ∈ perfectRArySubtreeSet v ((k + 1) / 2) := by
  have hnot := not_isKDiameterFailureState_induce_perfectRArySubtreeSet hr hv
  rw [isKDiameterFailureState_iff_not_exists_isKPair, exists_isKPair_iff] at hnot
  push Not at hnot
  obtain ⟨x, y, hxy⟩ := hnot
  rw [isKNeighbor_iff, edist_induce_perfectRArySubtreeSet] at hxy
  have hdist : x.1.treeDist y.1 = k := by
    have hed : (↑(x.1.treeDist y.1) : ℕ∞) = (k : ℕ∞) := by
      rw [← edist_perfectRAryTree, hxy]
    exact Nat.cast_injective hed
  refine ⟨x.1, y.1, ?_, support_treeWalk_subset_subtreeSet x.2 y.2⟩
  rw [isKPath_iff]
  exact ⟨isPath_treeWalk x.1 y.1, (treeWalk_length x.1 y.1).trans hdist, hxy⟩

/-- For $r \ge 2$ and all $l, k \in \mathbb{N}$, `perfectRAryTree r l` contains
`(perfectRAryTreeDisconnectingSet r l k).card` pairwise vertex-disjoint $k$-paths, constructed by
selecting one $k$-path inside each descendant subtree $T_v^{\lceil k / 2 \rceil}$ for $v \in V'$. -/
theorem hasVertexDisjointKPaths_perfectRAryTree {r : ℕ} (hr : 2 ≤ r) (l k : ℕ) :
    HasVertexDisjointKPaths (perfectRAryTree r l) k
      (perfectRAryTreeDisconnectingSet r l k).card := by
  let S := perfectRAryTreeDisconnectingSet r l k
  let L := S.toList
  have hlen : L.length = S.card := Finset.length_toList S
  have hnodup : L.Nodup := Finset.nodup_toList S
  let rootAt : Fin S.card → PerfectRAryTreeVertex r l :=
    fun i ↦ L[i.cast hlen.symm]
  have hroot_mem : ∀ i : Fin S.card, rootAt i ∈ S :=
    fun i ↦ Finset.mem_toList.mp (List.getElem_mem _)
  have hroot_inj : ∀ {i j : Fin S.card}, i ≠ j → rootAt i ≠ rootAt j := by
    intro i j hij heq
    have hidx : (i.cast hlen.symm).val = (j.cast hlen.symm).val :=
      (hnodup.getElem_inj_iff).mp heq
    exact hij (Fin.ext hidx)
  have hex : ∀ i : Fin S.card, ∃ x y : PerfectRAryTreeVertex r l,
      IsKPath (perfectRAryTree r l) k (treeWalk x y) ∧
        ∀ z ∈ (treeWalk x y).support, z ∈ perfectRArySubtreeSet (rootAt i) ((k + 1) / 2) :=
    fun i ↦ exists_kPath_in_perfectRArySubtreeSet hr (hroot_mem i)
  choose u v huv using hex
  rw [hasVertexDisjointKPaths_def]
  refine ⟨u, v, fun i ↦ treeWalk (u i) (v i), fun i ↦ (huv i).1, ?_⟩
  intro i j hij z hzi hzj
  have hdisj := disjoint_perfectRArySubtreeSet_of_mem_disconnectingSet
    (hroot_mem i) (hroot_mem j) (hroot_inj hij)
  exact Set.disjoint_left.mp hdisj ((huv i).2 z hzi) ((huv j).2 z hzj)

/-! ### 3. Exact $k$-Diameter Component Vertex Connectivity of $T_{r, l}$ ($r \ge 2$) -/

/-- For $r \ge 2$ and all $l, k \in \mathbb{N}$, the $k$-diameter component vertex connectivity of
$T_{r, l}$ equals the cardinality of `perfectRAryTreeDisconnectingSet r l k`. -/
theorem cvConnectivity_perfectRAryTree_eq_card {r : ℕ} (hr : 2 ≤ r) (l k : ℕ) :
    cvConnectivity (perfectRAryTree r l) k = (perfectRAryTreeDisconnectingSet r l k).card :=
  le_antisymm (cvConnectivity_perfectRAryTree_le r l k)
    (hasVertexDisjointKPaths_perfectRAryTree hr l k).le_cvConnectivity

/-- For $r \ge 2$ and all $l, k \in \mathbb{N}$, the $k$-diameter component vertex connectivity of
the perfect $r$-ary tree $T_{r, l}$ is given by
$$CV_k(T_{r, l}) =
  \frac{r^{l + 1} - r^{l + 1 - \lfloor (l + 1) / (\lceil k / 2 \rceil + 1) \rfloor
    (\lceil k / 2 \rceil + 1)}}{r^{\lceil k / 2 \rceil + 1} - 1}.$$ -/
theorem cvConnectivity_perfectRAryTree {r : ℕ} (hr : 2 ≤ r) (l k : ℕ) :
    cvConnectivity (perfectRAryTree r l) k =
      (r ^ (l + 1) - r ^ (l + 1 - (l + 1) / ((k + 1) / 2 + 1) * ((k + 1) / 2 + 1))) /
        (r ^ ((k + 1) / 2 + 1) - 1) := by
  rw [cvConnectivity_perfectRAryTree_eq_card hr l k, card_perfectRAryTreeDisconnectingSet hr l k]

/-- For $r \ge 2$ and all $l, k \in \mathbb{N}$, `perfectRAryTreeDisconnectingSet r l k` is a
minimum-cardinality $k$-diameter component vertex disconnecting set of `perfectRAryTree r l`. -/
theorem isKDiameterVertexDisconnecting_card_eq_cvConnectivity_perfectRAryTree
    {r : ℕ} (hr : 2 ≤ r) (l k : ℕ) :
    IsKDiameterVertexDisconnecting (perfectRAryTree r l) k
        (perfectRAryTreeDisconnectingSet r l k) ∧
      (perfectRAryTreeDisconnectingSet r l k).card = cvConnectivity (perfectRAryTree r l) k :=
  ⟨isKDiameterVertexDisconnecting_perfectRAryTreeDisconnectingSet r l k,
    (cvConnectivity_perfectRAryTree_eq_card hr l k).symm⟩

/-- Specialization of the closed-form $k$-diameter component vertex connectivity formula to the
inductive perfect binary tree `perfectBinaryTree l` of height $l \in \mathbb{N}$. -/
theorem cvConnectivity_perfectBinaryTree (l k : ℕ) :
    cvConnectivity (perfectBinaryTree l) k =
      (2 ^ (l + 1) - 2 ^ (l + 1 - (l + 1) / ((k + 1) / 2 + 1) * ((k + 1) / 2 + 1))) /
        (2 ^ ((k + 1) / 2 + 1) - 1) := by
  rw [← Iso.cvConnectivity_eq (perfectRAryTreeTwoIsoPerfectBinaryTree l) k,
    cvConnectivity_perfectRAryTree (by decide) l k]

/-! ### 4. Unary ($r = 1$) Exact Formula, Boundary Counterexamples, and $T_{2, 3}$ Benchmarks -/

private lemma lcaLevel_perfectRAryTreeVertex_one {l : ℕ} (u v : PerfectRAryTreeVertex 1 l) :
    u.lcaLevel v = max u.levelIdx.val v.levelIdx.val := by
  apply le_antisymm _ (u.max_levelIdx_le_lcaLevel v)
  have hu := u.levelIdx.isLt
  have hv := v.levelIdx.isLt
  refine PerfectRAryTreeVertex.lcaLevel_le_of_common_ancestor le_rfl (by omega)
    (PerfectRAryTreeVertex.ext_val (by
      rw [u.ancestor_levelIdx_val_of_le (by omega),
        v.ancestor_levelIdx_val_of_le (by omega)]; omega) ?_)
  have hp1 := (u.ancestor (max u.levelIdx.val v.levelIdx.val - u.levelIdx.val)).pos.isLt
  have hp2 := (v.ancestor (max u.levelIdx.val v.levelIdx.val - v.levelIdx.val)).pos.isLt
  simp only [one_pow] at hp1 hp2
  omega

/-- At branching factor $r = 1$, the unary tree $T_{1, l} \cong P_{l + 1}$ contains
$\lfloor (l + 1) / (k + 1) \rfloor$ pairwise vertex-disjoint $k$-paths for all
$l, k \in \mathbb{N}$. -/
theorem hasVertexDisjointKPaths_perfectRAryTree_one (l k : ℕ) :
    HasVertexDisjointKPaths (perfectRAryTree 1 l) k ((l + 1) / (k + 1)) := by
  let m := (l + 1) / (k + 1)
  have hbound : ∀ i : Fin m, i.val * (k + 1) + k ≤ l := by
    intro i
    have hmul : (i.val + 1) * (k + 1) ≤ l + 1 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp (by omega)
    rw [add_mul, one_mul] at hmul
    omega
  let u : Fin m → PerfectRAryTreeVertex 1 l :=
    fun i ↦ ⟨⟨i.val * (k + 1), by have := hbound i; omega⟩, ⟨0, by simp⟩⟩
  let v : Fin m → PerfectRAryTreeVertex 1 l :=
    fun i ↦ ⟨⟨i.val * (k + 1) + k, by have := hbound i; omega⟩, ⟨0, by simp⟩⟩
  have hlca : ∀ i : Fin m, (u i).lcaLevel (v i) = i.val * (k + 1) + k := fun i ↦ by
    rw [lcaLevel_perfectRAryTreeVertex_one]
    exact max_eq_right (Nat.le_add_right _ _)
  have htdist : ∀ i : Fin m, (u i).treeDist (v i) = k := fun i ↦ by
    rw [PerfectRAryTreeVertex.treeDist_def, hlca i]
    change (i.val * (k + 1) + k - i.val * (k + 1)) +
      (i.val * (k + 1) + k - (i.val * (k + 1) + k)) = k
    omega
  rw [hasVertexDisjointKPaths_def]
  refine ⟨u, v, fun i ↦ treeWalk (u i) (v i), fun i ↦ ?_, ?_⟩
  · rw [isKPath_iff, treeWalk_length, edist_perfectRAryTree, htdist i]
    exact ⟨isPath_treeWalk (u i) (v i), rfl, rfl⟩
  · have hdiv : ∀ (i : Fin m) {z : PerfectRAryTreeVertex 1 l},
        z ∈ (treeWalk (u i) (v i)).support → z.levelIdx.val / (k + 1) = i.val := by
      intro i z hz
      have hbi := hbound i
      have hrange : i.val * (k + 1) ≤ z.levelIdx.val ∧ z.levelIdx.val < (i.val + 1) * (k + 1) := by
        rcases mem_support_treeWalk_iff.mp hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · rw [hlca i] at hs
          change s ≤ i.val * (k + 1) + k - i.val * (k + 1) at hs
          rw [(u i).ancestor_levelIdx_val_of_le (by change i.val * (k + 1) + s ≤ l; omega)]
          change i.val * (k + 1) ≤ i.val * (k + 1) + s ∧
            i.val * (k + 1) + s < (i.val + 1) * (k + 1)
          rw [add_mul, one_mul]; omega
        · rw [hlca i] at hs
          change s ≤ i.val * (k + 1) + k - (i.val * (k + 1) + k) at hs
          obtain rfl : s = 0 := by omega
          simp only [PerfectRAryTreeVertex.ancestor_zero]
          change i.val * (k + 1) ≤ i.val * (k + 1) + k ∧
            i.val * (k + 1) + k < (i.val + 1) * (k + 1)
          rw [add_mul, one_mul]; omega
      exact (div_eq_iff_mul_le_and_lt (by omega : 1 ≤ k + 1)).mpr hrange
    intro i j hij z hzi hzj
    exact hij (Fin.ext ((hdiv i hzi).symm.trans (hdiv j hzj)))

private lemma edist_lt_induce_compl_one {l k : ℕ} (hk : 1 ≤ k)
    {x y : {v : PerfectRAryTreeVertex 1 l | v ∉ perfectRAryTreeDisconnectingSet 1 l (2 * k)}}
    (hxy : x.1.levelIdx.val ≤ y.1.levelIdx.val)
    (hreach : ((perfectRAryTree 1 l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet 1 l (2 * k)}).Reachable x y) :
    ((perfectRAryTree 1 l).induce
      {v | v ∉ perfectRAryTreeDisconnectingSet 1 l (2 * k)}).edist x y < k := by
  let S : Set (PerfectRAryTreeVertex 1 l) := {v | v ∉ perfectRAryTreeDisconnectingSet 1 l (2 * k)}
  obtain ⟨q'⟩ := hreach
  let q := q'.map (Embedding.induce S).toHom
  have hq_sub : ∀ z ∈ (treeWalk x.1 y.1).support, z ∈ S := by
    intro z hz
    have hzq : z ∈ q.support := support_treeWalk_subset_support q hz
    rw [Walk.support_map, List.mem_map] at hzq
    obtain ⟨w, _, rfl⟩ := hzq
    exact w.2
  have hlca : x.1.lcaLevel y.1 = y.1.levelIdx.val := by
    rw [lcaLevel_perfectRAryTreeVertex_one, max_eq_right hxy]
  have hlt : y.1.levelIdx.val - x.1.levelIdx.val < k := by
    by_contra! hge
    let a := x.1.levelIdx.val + 1
    let s := (k + 1 - a % (k + 1)) % (k + 1)
    have hs_lt : s < k + 1 := Nat.mod_lt _ (by omega)
    have hs_le : s ≤ y.1.levelIdx.val - x.1.levelIdx.val := by omega
    have hnot_mem : x.1.ancestor s ∈ S :=
      hq_sub _ (mem_support_treeWalk_iff.mpr (Or.inl ⟨s, by rw [hlca]; exact hs_le, rfl⟩))
    simp only [S, Set.mem_ofPred_eq, mem_perfectRAryTreeDisconnectingSet_iff] at hnot_mem
    rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega,
      x.1.ancestor_levelIdx_val_of_le (by have := y.1.levelIdx.isLt; omega)] at hnot_mem
    have hdvd : (k + 1) ∣ (a + s) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rcases Nat.eq_zero_or_pos (a % (k + 1)) with hmod0 | hmodpos
      · have hs0 : s = 0 := by dsimp [s]; rw [hmod0, Nat.sub_zero, Nat.mod_self]
        rw [hs0, add_zero]; exact hmod0
      · have hmodlt : a % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
        have hs_eq : s = k + 1 - a % (k + 1) :=
          Nat.mod_eq_of_lt (by omega : k + 1 - a % (k + 1) < k + 1)
        have hdm := Nat.div_add_mod a (k + 1)
        have hsum : a + s = (k + 1) * (a / (k + 1) + 1) := by rw [mul_add, mul_one]; omega
        rw [hsum, Nat.mul_mod_right]
    exact hnot_mem (by simpa [a, add_right_comm] using hdvd)
  let p' : ((perfectRAryTree 1 l).induce S).Walk x y := (treeWalk x.1 y.1).induce S hq_sub
  have hplen : p'.length < k := by
    have hl : p'.length = (treeWalk x.1 y.1).length := by
      have hm := congrArg Walk.length (Walk.map_induce (s := S) (treeWalk x.1 y.1) hq_sub)
      rwa [Walk.length_map] at hm
    rw [hl, treeWalk_length, PerfectRAryTreeVertex.treeDist_def, hlca]
    omega
  exact lt_of_le_of_lt p'.edist_le (by exact_mod_cast hplen)

/-- For $r = 1$ and $k \ge 1$, the $k$-diameter component vertex connectivity of the unary tree
$T_{1, l} \cong P_{l + 1}$ equals $\lfloor (l + 1) / (k + 1) \rfloor$. -/
theorem cvConnectivity_perfectRAryTree_one {l k : ℕ} (hk : 1 ≤ k) :
    cvConnectivity (perfectRAryTree 1 l) k = (l + 1) / (k + 1) := by
  apply le_antisymm
  · have hcard : (perfectRAryTreeDisconnectingSet 1 l (2 * k)).card = (l + 1) / (k + 1) := by
      rw [card_perfectRAryTreeDisconnectingSet_one, show (2 * k + 1) / 2 + 1 = k + 1 by omega]
    rw [← hcard]
    apply cvConnectivity_le_card_of_induce_failureState (G := perfectRAryTree 1 l)
    rw [isKDiameterFailureState_iff_forall_edist_lt]
    intro x y hreach
    rcases le_total x.1.levelIdx.val y.1.levelIdx.val with hxy | hyx
    · exact edist_lt_induce_compl_one hk hxy hreach
    · rw [edist_comm]
      exact edist_lt_induce_compl_one hk hyx hreach.symm
  · exact (hasVertexDisjointKPaths_perfectRAryTree_one l k).le_cvConnectivity

/-- For $r = 1$ and $l \ge 1$, the diameter of $T_{1, l}$ is $l$ and therefore strictly unequal to
$2l$. -/
theorem diam_perfectRAryTree_one_ne_two_mul {l : ℕ} (hl : 1 ≤ l) :
    (perfectRAryTree 1 l).diam ≠ 2 * l := by
  rw [diam_perfectRAryTree_one]
  omega

/-- At $r = 1$, $l = 1$, and $k = 2$, $T_{1, 1}$ has diameter $1 < 2$ and therefore satisfies
$CV_2(T_{1, 1}) = 0$. -/
theorem cvConnectivity_perfectRAryTree_one_one_two :
    cvConnectivity (perfectRAryTree 1 1) 2 = 0 := by
  rw [cvConnectivity_perfectRAryTree_one (by decide)]

/-- At $r = 1$, $l = 1$, and $k = 2$, $CV_2(T_{1, 1}) = 0$ whereas
`(perfectRAryTreeDisconnectingSet 1 1 2).card = 1`, showing that $V'$ is not a minimum $2$-diameter
component vertex disconnecting set when $r = 1$. -/
theorem cvConnectivity_perfectRAryTree_one_one_two_ne_card :
    cvConnectivity (perfectRAryTree 1 1) 2 ≠ (perfectRAryTreeDisconnectingSet 1 1 2).card := by
  rw [cvConnectivity_perfectRAryTree_one_one_two, card_perfectRAryTreeDisconnectingSet_one]
  decide

/-- On the height-$3$ perfect binary tree $T_{2, 3}$ ($15$ vertices), the $2$-diameter component
vertex connectivity equals $5$. -/
theorem cvConnectivity_perfectRAryTree_two_three_two :
    cvConnectivity (perfectRAryTree 2 3) 2 = 5 := by
  rw [cvConnectivity_perfectRAryTree (by decide) 3 2]
  decide

/-- On the height-$3$ perfect binary tree $T_{2, 3}$ ($15$ vertices), the $3$-diameter component
vertex connectivity equals $2$. -/
theorem cvConnectivity_perfectRAryTree_two_three_three :
    cvConnectivity (perfectRAryTree 2 3) 3 = 2 := by
  rw [cvConnectivity_perfectRAryTree (by decide) 3 3]
  decide

end Papers.arxiv_2111_04262
