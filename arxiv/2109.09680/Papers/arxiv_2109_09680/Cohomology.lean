module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João N. Esteves, "A Quantization of the
   Loday-Ronco Hopf Algebra", arXiv:2109.09680 (v2), https://arxiv.org/abs/2109.09680, DOI:
   https://doi.org/10.1007/s10468-024-10253-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarBinaryTree.Simplicial
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2109_09680.TopologicalRecursionSubalgebra

import Mathlib.Tactic.Abel

/-!
# Cohomology of the Quantum Loday-Ronco Algebra and Topological Recursion Subalgebra

This module formalizes Section 5 (*Cohomology of the quantum algebra*) of João N. Esteves,
*A Quantization of the Loday-Ronco Hopf Algebra* (`arXiv:2109.09680v2`), together with the
Frabetti simplicial-homotopy bridge (`PaperLib.Combinatorics.PlanarBinaryTree.Simplicial`) and
a joint non-vacuity witness over `ℂ`, proved under standard Lean axioms.

## Main declarations

- **Cochain differential $d_h$ on `QuantumLodayRonco R`**:
  `signedContract`, `quantumDiff`, `signedContract_comp_self`, `signedContract_comp_anticomm`,
  `quantumDiff_comp_self`, `quantumDiff_quantumDiff`, `quantumDiff_mem_bidegreeSubmodule`,
  `quantumDiff_mem_totalOrderSubmodule`, `bidegreeCycleSubmodule`, `bidegreeBoundarySubmodule`.
- **Graded Leibniz rule and explicit evaluations**:
  `quantumDiff_graftMap_of_mem_totalOrderSubmodule`,
  `quantumDiff_mul_of_mem_totalOrderSubmodule`,
  `quantumDiff_elementaryTree_mul_elementaryTree`, `quantumDiff_of_elementaryTree`,
  `quantumDiff_of_oneLoop`, `bidegreeCycleSubmodule_one_one_eq_bidegreeBoundarySubmodule`,
  `quantumDiff_of_treeOneTwo`, `quantumDiff_of_treeTwoOne`, `quantumDiff_elementaryTree_sq_add`,
  `quantumDiff_of_oneTwoLoopOne`.
- **Descent to $\mathcal{A}_{\mathrm{Reg}}^h$ and $\mathcal{A}^h_{\mathrm{TopRec}}$, Theorem 4,
  and Corollary 1**:
  `quantumDiff_mem_irregularIdeal`, `regularDiff`, `regularDiff_comp_self`,
  `regularDiff_mem_topRecBidegreeSubmodule`, `regularDiff_mem_topRecSubalgebra`, `topRecDiff`,
  `topRecCycleSubmodule`, `topRecBoundarySubmodule`, `TopRecCohomology`,
  `cohomologyClass_oneLoopReg_mul_treeReg_eq`, `topRecCohomologyTwoOneEquiv`,
  `finrank_topRecCohomology_two_one`.
- **Simplicial homotopy bridge, degree-0 homotopy note, and joint `ℂ` witness**:
  `treeChainToQuantum`, `treeChainToQuantum_injective`, `treeChainToQuantum_mem_bidegreeSubmodule`,
  `simplicialBoundary_comp_extraDegenLin_add_unit_aug`, `simplicialHomotopy_single_nil_ne`,
  `treeChainToQuantum_simplicialHomotopy_single_nil_ne`,
  `treeBoundarySubmodule_eq_treeCycleSubmodule`, `treeHomologyZeroEquiv`,
  `cohomology_nonvacuous_complex`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, Section 5 (lines 815–940):
  - Lines 833–850: Frabetti's almost-simplicial face/degeneracy complex on planar binary trees
    (`treeChainToQuantum`, `simplicialBoundary_comp_extraDegenLin_add_unit_aug`,
    `treeBoundarySubmodule_eq_treeCycleSubmodule`, `treeHomologyZeroEquiv`).
  - Lines 856–870 and Lemma 2: signed contractions $d^{g_i}$ and cochain differential $d_h$
    (`signedContract`, `quantumDiff`, `signedContract_comp_self`,
    `signedContract_comp_anticomm`, `quantumDiff_comp_self`).
  - Lines 874–896: explicit evaluations at orders $1$ and $2$, triviality of $H^{1,1}$, and
    annihilation of $\tree \ast_h \oneloop$ and $\oneloop \ast_h \tree$ in
    $\mathcal{A}_{\mathrm{Reg}}^h$ (`quantumDiff_of_elementaryTree`, `quantumDiff_of_oneLoop`,
    `bidegreeCycleSubmodule_one_one_eq_bidegreeBoundarySubmodule`, `quantumDiff_of_treeOneTwo`,
    `quantumDiff_of_treeTwoOne`, `quantumDiff_elementaryTree_sq_add`,
    `quantumDiff_of_oneTwoLoopOne`, `regularDiff_treeReg_mul_oneLoopReg`,
    `regularDiff_oneLoopReg_mul_treeReg`).
  - Lines 899–923, Theorem 4, and Corollary 1: cohomology
    $H^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, R) \simeq_R R$ of rank $1$
    (`topRecCohomologyTwoOneEquiv`, `finrank_topRecCohomology_two_one`).
  - Lines 929–938: graded Leibniz rule for $d_h$ (`quantumDiff_mul_of_mem_totalOrderSubmodule`).

## Formalization notes

* In `arXiv:2109.09680v2`, Section 5 (`Loday-Ronco-quantum-revised-arxiv.tex:842-851`), the
  simplicial
  contracting homotopy for Frabetti's planar-binary-tree complex is written as
  $d h + h d = \mathrm{id}$ on all degrees without the augmentation projector
  $\eta \circ \varepsilon$. On degree-$0$ chains supported at `.nil`,
  $(d h + h d)([\mathrm{nil}]) = 0 \ne [\mathrm{nil}]$ over every nontrivial commutative ring
  (`simplicialHomotopy_single_nil_ne` and `treeChainToQuantum_simplicialHomotopy_single_nil_ne`),
  and $H_0(\mathcal{T}; R) \simeq_R R$ (`treeHomologyZeroEquiv`). Restoring $\eta \circ \varepsilon$
  gives the homotopy $\partial h + h \partial + \eta \varepsilon = \mathrm{id}$
  (`simplicialBoundary_comp_extraDegenLin_add_unit_aug`) and exactness in every positive degree
  $n \ge 1$ (`treeBoundarySubmodule_eq_treeCycleSubmodule`).
-/

public section

namespace Papers.arxiv_2109_09680

open QuantumLodayRonco

universe u

/-! ### 1. Signed contractions and the cochain differential $d_h$ on `QuantumLodayRonco R` -/

section QuantumDiff
variable {R : Type u} [CommRing R]

variable (R) in
/-- The `i`-th signed leaf-contraction operator $d^{g_i} = (-1)^{g_i} {}_i\leftrightarrow_{i+1}$
on `QuantumLodayRonco R` (Section 5, Eq. 869). -/
noncomputable def signedContract (i : ℕ) :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R :=
  liftLinear R fun g ↦
    match contractLeaves i g with
    | none => 0
    | some g' => (-1 : R) ^ loopsBefore i g • of g'

@[simp, grind =] theorem signedContract_of (i : ℕ) (g : BinaryTree Bool) :
    signedContract R i (of g) =
      match contractLeaves i g with
      | none => 0
      | some g' => (-1 : R) ^ loopsBefore i g • of g' := by
  rw [signedContract, liftLinear_of]
  cases contractLeaves i g <;> rfl

theorem signedContract_of_nil (i : ℕ) : signedContract R i (of .nil) = 0 := by
  simp [signedContract_of]

theorem signedContract_of_ge {i : ℕ} {g : BinaryTree Bool} (hi : g.numNodes ≤ i) :
    signedContract R i (of g) = 0 := by
  rw [signedContract_of, contractLeaves_of_ge hi]

variable (R) in
/-- The cochain differential $d_h$ on `QuantumLodayRonco R`, sending `of g` to
$\sum_{i=0}^{|g|-1} (-1)^i d^{g_i}(g)$. -/
noncomputable def quantumDiff : QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R :=
  liftLinear R fun g ↦
    ∑ i ∈ Finset.range g.numNodes, (-1 : R) ^ i • signedContract R i (of g)

theorem quantumDiff_of (g : BinaryTree Bool) :
    quantumDiff R (of g) =
      ∑ i ∈ Finset.range g.numNodes, (-1 : R) ^ i • signedContract R i (of g) := by
  simp [quantumDiff]

theorem quantumDiff_of_range_succ (g : BinaryTree Bool) :
    quantumDiff R (of g) =
      ∑ i ∈ Finset.range (g.numNodes + 1), (-1 : R) ^ i • signedContract R i (of g) := by
  rw [quantumDiff_of, Finset.sum_range_succ, signedContract_of_ge le_rfl, smul_zero, add_zero]

@[simp, grind =] theorem quantumDiff_of_nil : quantumDiff R (of .nil) = 0 := by
  simp [quantumDiff_of]

@[simp, grind =] theorem quantumDiff_one : quantumDiff R 1 = 0 := by
  rw [one_def, quantumDiff_of_nil]

theorem quantumDiff_of_eq_sum_range {g : BinaryTree Bool} {N : ℕ} (hN : g.numNodes ≤ N) :
    quantumDiff R (of g) =
      ∑ i ∈ Finset.range N, (-1 : R) ^ i • signedContract R i (of g) := by
  rw [quantumDiff_of]
  refine Finset.sum_subset (Finset.range_mono hN) fun i _ hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [signedContract_of_ge hi, smul_zero]

variable (R) in
/-- Self-annihilation of each signed contraction: $(d^{g_i})^2 = 0$. -/
@[simp] theorem signedContract_comp_self (i : ℕ) :
    (signedContract R i).comp (signedContract R i) = 0 := by
  refine linearMap_ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, signedContract_of]
  have hself := contractLeaves_bind_self i g
  cases h₁ : contractLeaves i g with
  | none => simp
  | some g₁ =>
    rw [h₁, Option.bind_some] at hself
    simp [map_smul, hself]

variable (R) in
/-- Anticommutation of distinct signed contractions: $d^{g_i} d^{g_j} = - d^{g_j} d^{g_i}$ for
`i < j` (Eqs. 870–875). -/
theorem signedContract_comp_anticomm {i j : ℕ} (hij : i < j) :
    (signedContract R i).comp (signedContract R j) =
      -(signedContract R j).comp (signedContract R i) := by
  refine linearMap_ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, signedContract_of]
  have hcomm := contractLeaves_bind_comm i j g
  cases hj : contractLeaves j g with
  | none =>
    rw [hj, Option.bind_none] at hcomm
    cases hi : contractLeaves i g with
    | none => simp
    | some g₁ =>
      rw [hi, Option.bind_some] at hcomm
      simp [map_smul, hcomm]
  | some g₂ =>
    rw [hj, Option.bind_some] at hcomm
    cases hi : contractLeaves i g with
    | none =>
      rw [hi, Option.bind_none] at hcomm
      simp [map_smul, ← hcomm]
    | some g₁ =>
      rw [hi, Option.bind_some] at hcomm
      simp only [map_smul]
      cases hc : contractLeaves i g₂ with
      | none =>
        have hc' : contractLeaves j g₁ = none := hcomm.trans hc
        simp [signedContract_of, hc, hc']
      | some g'' =>
        have hc' : contractLeaves j g₁ = some g'' := hcomm.trans hc
        have hgt := loopsBefore_of_contractLeaves_gt hij hj
        have hlt := loopsBefore_of_contractLeaves_lt hij hi
        rw [signedContract_of, signedContract_of, hc, hc']
        dsimp only
        rw [hgt, hlt, smul_smul, smul_smul, ← pow_add, ← pow_add,
          show loopsBefore j g + loopsBefore i g = loopsBefore i g + loopsBefore j g by omega,
          show loopsBefore i g + (loopsBefore j g + 1) = (loopsBefore i g + loopsBefore j g) + 1
            by omega,
          pow_succ, mul_neg_one, neg_smul, neg_neg]

private lemma quantumDiff_signedContract_eq_sum (j : ℕ) (g : BinaryTree Bool) :
    quantumDiff R (signedContract R j (of g)) =
      ∑ i ∈ Finset.range g.numNodes,
        (-1 : R) ^ i • signedContract R i (signedContract R j (of g)) := by
  rw [signedContract_of]
  cases hj : contractLeaves j g with
  | none => simp
  | some g' =>
    rw [map_smul, quantumDiff_of_eq_sum_range (by rw [numNodes_of_contractLeaves hj]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_comm]

variable (R) in
/-- **Lemma 2**: $d_h \circ d_h = 0$ on `QuantumLodayRonco R` (Eqs. 878–883). -/
@[simp] theorem quantumDiff_comp_self :
    (quantumDiff R).comp (quantumDiff R) = 0 := by
  refine linearMap_ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [quantumDiff_of, map_sum]
  have hinner : ∀ j ∈ Finset.range g.numNodes,
      quantumDiff R ((-1 : R) ^ j • signedContract R j (of g)) =
        ∑ i ∈ Finset.range g.numNodes,
          (-1 : R) ^ (i + j) • signedContract R i (signedContract R j (of g)) := by
    intro j _
    rw [map_smul, quantumDiff_signedContract_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, pow_add, mul_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
  let S := Finset.range g.numNodes ×ˢ Finset.range g.numNodes
  let f : ℕ × ℕ → QuantumLodayRonco R := fun p ↦
    (-1 : R) ^ (p.2 + p.1) • signedContract R p.2 (signedContract R p.1 (of g))
  change ∑ p ∈ S, f p = 0
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p : ℕ × ℕ ↦ p.1 = p.2) f]
  have hdiag : ∑ p ∈ S.filter (fun p : ℕ × ℕ ↦ p.1 = p.2), f p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨_, heq⟩
    dsimp only [f]
    rw [heq]
    have h0 := LinearMap.congr_fun (signedContract_comp_self R p.2) (of g)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    rw [h0, smul_zero]
  rw [hdiag, zero_add]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (S.filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2) (fun p : ℕ × ℕ ↦ p.1 < p.2) f
  have hlt : ((S.filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2).filter fun p : ℕ × ℕ ↦ p.1 < p.2) =
      S.filter fun p : ℕ × ℕ ↦ p.1 < p.2 := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, hlt⟩ ↦ ⟨h, hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨⟨h, Nat.ne_of_lt hlt⟩, hlt⟩⟩
  have hgt : ((S.filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2).filter fun p : ℕ × ℕ ↦ ¬ p.1 < p.2) =
      S.filter fun p : ℕ × ℕ ↦ p.2 < p.1 := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, hne⟩, hnot⟩; exact ⟨h, Nat.lt_of_le_of_ne (Nat.not_lt.mp hnot) hne.symm⟩
    · rintro ⟨h, hgt⟩; exact ⟨⟨h, (Nat.ne_of_lt hgt).symm⟩, Nat.not_lt.mpr (Nat.le_of_lt hgt)⟩
  rw [hlt, hgt] at hsplit
  rw [← hsplit]
  have hpair : ∑ p ∈ S.filter (fun p : ℕ × ℕ ↦ p.1 < p.2), f p =
      -(∑ q ∈ S.filter (fun q : ℕ × ℕ ↦ q.2 < q.1), f q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
      (fun p₁ _ p₂ _ heq ↦ by simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1)
      (fun q hq ↦ ⟨(q.2, q.1), by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega,
        rfl⟩)
      (fun p hp ↦ by
        simp only [S, Finset.mem_filter] at hp
        dsimp only [f]
        have hanti := LinearMap.congr_fun (signedContract_comp_anticomm (R := R) hp.2) (of g)
        simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hanti
        rw [add_comm p.1 p.2, hanti, smul_neg, neg_neg])
  rw [hpair, neg_add_cancel]

@[simp, grind =] theorem quantumDiff_quantumDiff (x : QuantumLodayRonco R) :
    quantumDiff R (quantumDiff R x) = 0 :=
  LinearMap.congr_fun (quantumDiff_comp_self R) x

theorem signedContract_mem_bidegreeSubmodule {n g : ℕ} (i : ℕ) {x : QuantumLodayRonco R}
    (hx : x ∈ bidegreeSubmodule R n g) :
    signedContract R i x ∈ bidegreeSubmodule R n (g + 1) := by
  rw [bidegreeSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ signedContract R i u ∈ bidegreeSubmodule R n (g + 1)) hx
    (by simp) (fun h ⟨hhn, hhg⟩ r ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  rw [map_smul, signedContract_of]
  cases hc : contractLeaves i h with
  | none => simp
  | some h' =>
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rw [← (numNodes_of_contractLeaves hc).trans hhn, ← hhg, ← loopGenus_of_contractLeaves hc]
    exact of_mem_bidegreeSubmodule h'

theorem quantumDiff_mem_bidegreeSubmodule {n g : ℕ} {x : QuantumLodayRonco R}
    (hx : x ∈ bidegreeSubmodule R n g) :
    quantumDiff R x ∈ bidegreeSubmodule R n (g + 1) := by
  rw [bidegreeSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ quantumDiff R u ∈ bidegreeSubmodule R n (g + 1)) hx
    (by simp) (fun h ⟨hhn, hhg⟩ r ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  rw [map_smul, quantumDiff_of]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  have hmem := of_mem_bidegreeSubmodule (R := R) h
  rw [hhn, hhg] at hmem
  exact signedContract_mem_bidegreeSubmodule i hmem

theorem quantumDiff_mem_totalOrderSubmodule {m : ℕ} {x : QuantumLodayRonco R}
    (hx : x ∈ totalOrderSubmodule R m) :
    quantumDiff R x ∈ totalOrderSubmodule R (m + 1) := by
  rw [totalOrderSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ quantumDiff R u ∈ totalOrderSubmodule R (m + 1)) hx
    (by simp) (fun h hh r ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  have hd := bidegreeSubmodule_le_totalOrderSubmodule (R := R) h.numNodes (loopGenus h + 1)
    (quantumDiff_mem_bidegreeSubmodule (of_mem_bidegreeSubmodule h))
  have htot : h.numNodes + (loopGenus h + 1) = m + 1 := by
    rw [← hh, totalOrder_def]; omega
  rw [htot] at hd
  simpa only [map_smul] using Submodule.smul_mem _ r hd

variable (R) in
/-- Bidegree `(n, g)` cocycles in `QuantumLodayRonco R`. -/
noncomputable def bidegreeCycleSubmodule (n g : ℕ) : Submodule R (QuantumLodayRonco R) :=
  bidegreeSubmodule R n g ⊓ LinearMap.ker (quantumDiff R)

variable (R) in
/-- Bidegree `(n, g)` coboundaries in `QuantumLodayRonco R`. -/
noncomputable def bidegreeBoundarySubmodule (n : ℕ) : ℕ → Submodule R (QuantumLodayRonco R)
  | 0 => ⊥
  | g + 1 => Submodule.map (quantumDiff R) (bidegreeSubmodule R n g)

theorem bidegreeBoundarySubmodule_le_bidegreeCycleSubmodule (n g : ℕ) :
    bidegreeBoundarySubmodule R n g ≤ bidegreeCycleSubmodule R n g := by
  cases g with
  | zero => exact bot_le
  | succ g' =>
    rintro y ⟨x, hx, rfl⟩
    exact ⟨quantumDiff_mem_bidegreeSubmodule hx, quantumDiff_quantumDiff x⟩

end QuantumDiff

/-! ### 2. Graft-differential formula and graded Leibniz rule (Eqs. 942–951) -/

section Leibniz
variable {R : Type u} [CommRing R]

private lemma signedContract_of_node_lt (b : Bool) {i : ℕ} {l r : BinaryTree Bool}
    (hi : i < l.numNodes) :
    signedContract R i (of (.node b l r)) = graftMap b (signedContract R i (of l)) (of r) := by
  rw [signedContract_of, signedContract_of]
  have hcl : contractLeaves i (.node b l r) =
      (contractLeaves i l).map fun l' ↦ .node b l' r := by
    cases b
    · rw [node_false_eq_graftPlain, contractLeaves_graftPlain]
      simp [hi, ← node_false_eq_graftPlain]
    · rw [node_true_eq_graftBridge, contractLeaves_graftBridge]
      simp [hi, ← node_true_eq_graftBridge]
  have hlb : loopsBefore i (.node b l r) = loopsBefore i l := by
    cases b
    · rw [node_false_eq_graftPlain, loopsBefore_graftPlain]; simp [hi.le]
    · rw [node_true_eq_graftBridge, loopsBefore_graftBridge]; simp [hi.le]
  rw [hcl, hlb]
  cases contractLeaves i l with
  | none => simp only [Option.map_none, map_zero, LinearMap.zero_apply]
  | some l' => simp only [Option.map_some, map_smul, LinearMap.smul_apply, graftMap_of]

private lemma signedContract_of_node_eq (b : Bool) (l r : BinaryTree Bool) :
    (-1 : R) ^ l.numNodes • signedContract R l.numNodes (of (.node b l r)) =
      if b then 0 else (-1 : R) ^ totalOrder l • bridgeGraftLin (of l) (of r) := by
  cases b
  · have hcl : contractLeaves l.numNodes (.node false l r) = some (.node true l r) := by
      simp [node_false_eq_graftPlain, contractLeaves_graftPlain, graftBridge_eq]
    have hlb : loopsBefore l.numNodes (.node false l r) = loopGenus l := by
      rw [node_false_eq_graftPlain, loopsBefore_graftPlain]
      split_ifs <;> [exact loopsBefore_numNodes l; omega]
    simp [signedContract_of, hcl, hlb, totalOrder_def, pow_add, smul_smul, bridgeGraftLin_def]
  · have hcl : contractLeaves l.numNodes (.node true l r) = none := by
      simp [node_true_eq_graftBridge, contractLeaves_graftBridge]
    simp [signedContract_of, hcl]

private lemma signedContract_of_node_gt (b : Bool) (l r : BinaryTree Bool) (j : ℕ) :
    (-1 : R) ^ (l.numNodes + 1 + j) •
        signedContract R (l.numNodes + 1 + j) (of (.node b l r)) =
      (-1 : R) ^ (totalOrder l + if b then 2 else 1) •
        ((-1 : R) ^ j • graftMap b (of l) (signedContract R j (of r))) := by
  have hsub : l.numNodes + 1 + j - (l.numNodes + 1) = j := by omega
  have hcl : contractLeaves (l.numNodes + 1 + j) (.node b l r) =
      (contractLeaves j r).map fun r' ↦ .node b l r' := by
    cases b
    · rw [node_false_eq_graftPlain, contractLeaves_graftPlain]
      split_ifs <;> try omega
      simp [hsub, ← node_false_eq_graftPlain]
    · rw [node_true_eq_graftBridge, contractLeaves_graftBridge]
      split_ifs <;> try omega
      simp [hsub, ← node_true_eq_graftBridge]
  have hnot : ¬ (l.numNodes + 1 + j ≤ l.numNodes) := by omega
  have hlb : loopsBefore (l.numNodes + 1 + j) (.node b l r) =
      loopGenus l + (if b then 1 else 0) + loopsBefore j r := by
    cases b
    · simp [node_false_eq_graftPlain, loopsBefore_graftPlain, hnot, hsub]
    · simp [node_true_eq_graftBridge, loopsBefore_graftBridge, hnot, hsub]
  rw [signedContract_of, signedContract_of, hcl, hlb]
  cases contractLeaves j r with
  | none => simp only [Option.map_none, map_zero, smul_zero]
  | some r' =>
    simp only [Option.map_some, map_smul, graftMap_of]
    rw [smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add, ← pow_add]
    congr 2
    cases b <;> simp [totalOrder_def] <;> omega

private lemma quantumDiff_graftMap_of_of (b : Bool) (l r : BinaryTree Bool) :
    quantumDiff R (graftMap b (of l) (of r)) =
      graftMap b (quantumDiff R (of l)) (of r) +
        (if b then 0 else (-1 : R) ^ totalOrder l • bridgeGraftLin (of l) (of r)) +
        (-1 : R) ^ (totalOrder l + if b then 2 else 1) •
          graftMap b (of l) (quantumDiff R (of r)) := by
  rw [graftMap_of, quantumDiff_of, show (.node b l r : BinaryTree Bool).numNodes =
      (l.numNodes + 1) + r.numNodes by simp [BinaryTree.numNodes]; omega,
    Finset.sum_range_add, Finset.sum_range_succ]
  have hleft : ∑ i ∈ Finset.range l.numNodes,
      (-1 : R) ^ i • signedContract R i (of (.node b l r)) =
      graftMap b (quantumDiff R (of l)) (of r) := by
    rw [quantumDiff_of, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [signedContract_of_node_lt b (Finset.mem_range.mp hi), map_smul, LinearMap.smul_apply]
  have hmid := signedContract_of_node_eq (R := R) b l r
  have hright : ∑ j ∈ Finset.range r.numNodes,
      (-1 : R) ^ (l.numNodes + 1 + j) •
        signedContract R (l.numNodes + 1 + j) (of (.node b l r)) =
      (-1 : R) ^ (totalOrder l + if b then 2 else 1) •
        graftMap b (of l) (quantumDiff R (of r)) := by
    rw [quantumDiff_of, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [signedContract_of_node_gt b l r j, map_smul]
  rw [hleft, hmid, hright]

/-- Graft-differential formula: for `x ∈ totalOrderSubmodule R m`,
$d_h(\mathrm{graft}_b(x, y)) = \mathrm{graft}_b(d_h x, y) +
(\text{if } b \text{ then } 0 \text{ else } (-1)^m x \overset{\frown}{\vee} y) +
(-1)^{m + \delta_b} \mathrm{graft}_b(x, d_h y)$ where $\delta_{\mathrm{false}} = 1,
\delta_{\mathrm{true}} = 2$. -/
theorem quantumDiff_graftMap_of_mem_totalOrderSubmodule (b : Bool) {m : ℕ}
    {x : QuantumLodayRonco R} (hx : x ∈ totalOrderSubmodule R m) (y : QuantumLodayRonco R) :
    quantumDiff R (graftMap b x y) =
      graftMap b (quantumDiff R x) y +
        (if b then 0 else (-1 : R) ^ m • bridgeGraftLin x y) +
        (-1 : R) ^ (m + if b then 2 else 1) • graftMap b x (quantumDiff R y) := by
  rw [totalOrderSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ quantumDiff R (graftMap b u y) =
      graftMap b (quantumDiff R u) y +
        (if b then 0 else (-1 : R) ^ m • bridgeGraftLin u y) +
        (-1 : R) ^ (m + if b then 2 else 1) • graftMap b u (quantumDiff R y)) hx
    (by simp) (fun l hl s ↦ ?_) (fun u v _ _ ihu ihv ↦ ?_)
  · induction y using QuantumLodayRonco.induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂, smul_add]
      cases b <;> simp <;> abel
    | smul_of r t =>
      simp only [map_smul, LinearMap.smul_apply, ← hl]
      rw [quantumDiff_graftMap_of_of]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, smul_add, smul_smul, mul_comm, mul_left_comm,
          mul_assoc]
      · simp only [↓reduceIte, smul_add, add_zero, smul_smul, mul_comm, mul_left_comm, mul_assoc]
  · simp only [map_add, LinearMap.add_apply, ihu, ihv, smul_add]
    cases b <;> simp <;> abel

private lemma quantumDiff_of_mul_of_step {b₁ b₂ : Bool} {l₁ r₁ l₂ r₂ : BinaryTree Bool}
    (ih_l : quantumDiff R (of (.node b₁ l₁ r₁) * of l₂) =
      quantumDiff R (of (.node b₁ l₁ r₁)) * of l₂ +
        (-1 : R) ^ totalOrder (.node b₁ l₁ r₁) •
          (of (.node b₁ l₁ r₁) * quantumDiff R (of l₂)))
    (ih_r : quantumDiff R (of r₁ * of (.node b₂ l₂ r₂)) =
      quantumDiff R (of r₁) * of (.node b₂ l₂ r₂) +
        (-1 : R) ^ totalOrder r₁ • (of r₁ * quantumDiff R (of (.node b₂ l₂ r₂)))) :
    quantumDiff R (of (.node b₁ l₁ r₁) * of (.node b₂ l₂ r₂)) =
      quantumDiff R (of (.node b₁ l₁ r₁)) * of (.node b₂ l₂ r₂) +
        (-1 : R) ^ totalOrder (.node b₁ l₁ r₁) •
          (of (.node b₁ l₁ r₁) * quantumDiff R (of (.node b₂ l₂ r₂))) := by
  let G₁ : QuantumLodayRonco R := of (.node b₁ l₁ r₁)
  let G₂ : QuantumLodayRonco R := of (.node b₂ l₂ r₂)
  let m₁ : ℕ := totalOrder (.node b₁ l₁ r₁)
  let ml₁ : ℕ := totalOrder l₁
  let mr₁ : ℕ := totalOrder r₁
  let ml₂ : ℕ := totalOrder l₂
  have hm₁ : m₁ = ml₁ + (if b₁ then 2 else 1) + mr₁ := by
    cases b₁
    · rw [show m₁ = totalOrder (graftPlain l₁ r₁) by rw [graftPlain_eq]]
      rw [totalOrder_graftPlain]; dsimp [ml₁, mr₁]; omega
    · rw [show m₁ = totalOrder (graftBridge l₁ r₁) by rw [graftBridge_eq]]
      rw [totalOrder_graftBridge]; dsimp [ml₁, mr₁]; omega
  have hG₁_l₂ : G₁ * of l₂ ∈ totalOrderSubmodule R (m₁ + ml₂) :=
    of_mul_of_mem_totalOrderSubmodule (.node b₁ l₁ r₁) l₂
  have hl₁_mem : of (R := R) l₁ ∈ totalOrderSubmodule R ml₁ := of_mem_totalOrderSubmodule l₁
  have hm_l₂ : quantumDiff R (graftMap b₂ (G₁ * of l₂) (of r₂)) =
      graftMap b₂ (quantumDiff R G₁ * of l₂) (of r₂) +
        (-1 : R) ^ m₁ • graftMap b₂ (G₁ * quantumDiff R (of l₂)) (of r₂) +
        (if b₂ then 0 else (-1 : R) ^ (m₁ + ml₂) • bridgeGraftLin (G₁ * of l₂) (of r₂)) +
        (-1 : R) ^ (m₁ + ml₂ + if b₂ then 2 else 1) •
          graftMap b₂ (G₁ * of l₂) (quantumDiff R (of r₂)) := by
    rw [quantumDiff_graftMap_of_mem_totalOrderSubmodule b₂ hG₁_l₂, ih_l, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply]
  have hm_r₁ : quantumDiff R (graftMap b₁ (of l₁) (of r₁ * G₂)) =
      graftMap b₁ (quantumDiff R (of l₁)) (of r₁ * G₂) +
        (if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁ * G₂)) +
        (-1 : R) ^ (ml₁ + if b₁ then 2 else 1) • graftMap b₁ (of l₁) (quantumDiff R (of r₁) * G₂) +
        (-1 : R) ^ m₁ • graftMap b₁ (of l₁) (of r₁ * quantumDiff R G₂) := by
    rw [quantumDiff_graftMap_of_mem_totalOrderSubmodule b₁ hl₁_mem, ih_r, map_add, map_smul,
      smul_add, smul_smul, ← pow_add, ← hm₁]
    abel
  have hLHS : quantumDiff R (G₁ * G₂) =
      graftMap b₂ (quantumDiff R G₁ * of l₂) (of r₂) +
        (-1 : R) ^ m₁ • graftMap b₂ (G₁ * quantumDiff R (of l₂)) (of r₂) +
        (if b₂ then 0 else (-1 : R) ^ (m₁ + ml₂) • bridgeGraftLin (G₁ * of l₂) (of r₂)) +
        (-1 : R) ^ (m₁ + ml₂ + if b₂ then 2 else 1) •
          graftMap b₂ (G₁ * of l₂) (quantumDiff R (of r₂)) +
        graftMap b₁ (quantumDiff R (of l₁)) (of r₁ * G₂) +
        (if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁ * G₂)) +
        (-1 : R) ^ (ml₁ + if b₁ then 2 else 1) • graftMap b₁ (of l₁) (quantumDiff R (of r₁) * G₂) +
        (-1 : R) ^ m₁ • graftMap b₁ (of l₁) (of r₁ * quantumDiff R G₂) := by
    change quantumDiff R (of (.node b₁ l₁ r₁) * of (.node b₂ l₂ r₂)) = _
    rw [of_node_mul_of_node, map_add]
    change quantumDiff R (graftMap b₂ (G₁ * of l₂) (of r₂)) +
      quantumDiff R (graftMap b₁ (of l₁) (of r₁ * G₂)) = _
    rw [hm_l₂, hm_r₁]; abel
  have hQ₁ : quantumDiff R G₁ =
      graftMap b₁ (quantumDiff R (of l₁)) (of r₁) +
        (if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁)) +
        (-1 : R) ^ (ml₁ + if b₁ then 2 else 1) • graftMap b₁ (of l₁) (quantumDiff R (of r₁)) := by
    simpa [G₁, ml₁] using quantumDiff_graftMap_of_of (R := R) b₁ l₁ r₁
  have hQ₂ : quantumDiff R G₂ =
      graftMap b₂ (quantumDiff R (of l₂)) (of r₂) +
        (if b₂ then 0 else (-1 : R) ^ ml₂ • bridgeGraftLin (of l₂) (of r₂)) +
        (-1 : R) ^ (ml₂ + if b₂ then 2 else 1) • graftMap b₂ (of l₂) (quantumDiff R (of r₂)) := by
    simpa [G₂, ml₂] using quantumDiff_graftMap_of_of (R := R) b₂ l₂ r₂
  have hG₁ : G₁ = graftMap b₁ (of l₁) (of r₁) := by simp [G₁]
  have hG₂ : G₂ = graftMap b₂ (of l₂) (of r₂) := by simp [G₂]
  have hRHS1 : quantumDiff R G₁ * G₂ =
      graftMap b₂ (quantumDiff R G₁ * of l₂) (of r₂) +
        graftMap b₁ (quantumDiff R (of l₁)) (of r₁ * G₂) +
        (if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁ * G₂)) +
        (-1 : R) ^ (ml₁ + if b₁ then 2 else 1) •
          graftMap b₁ (of l₁) (quantumDiff R (of r₁) * G₂) := by
    have hsum : quantumDiff R G₁ * G₂ =
        graftMap b₁ (quantumDiff R (of l₁)) (of r₁) * graftMap b₂ (of l₂) (of r₂) +
        (if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁)) * G₂ +
        ((-1 : R) ^ (ml₁ + if b₁ then 2 else 1) • graftMap b₁ (of l₁) (quantumDiff R (of r₁))) *
          graftMap b₂ (of l₂) (of r₂) := by
      conv_lhs => rw [hQ₁]; simp only [add_mul]
      rw [hG₂]
    rw [hsum, mul_graftMap_graftMap, smul_mul_assoc, mul_graftMap_graftMap, ← hG₂]
    have hmid1 : (if b₁ then (0 : QuantumLodayRonco R) else
          (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁)) * G₂ =
        graftMap b₂ ((if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁)) *
            of l₂) (of r₂) +
          (if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁ * G₂)) := by
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hG₂, smul_mul_assoc, bridgeGraftLin_def, mul_graftMap_graftMap, smul_add,
          ← bridgeGraftLin_def, smul_mul_assoc, map_smul, LinearMap.smul_apply]
      · simp
    rw [hmid1]
    have hA1 : graftMap b₂ (quantumDiff R G₁ * of l₂) (of r₂) =
        graftMap b₂ (graftMap b₁ (quantumDiff R (of l₁)) (of r₁) * of l₂) (of r₂) +
        graftMap b₂ ((if b₁ then 0 else (-1 : R) ^ ml₁ • bridgeGraftLin (of l₁) (of r₁)) *
            of l₂) (of r₂) +
        (-1 : R) ^ (ml₁ + if b₁ then 2 else 1) •
          graftMap b₂ (graftMap b₁ (of l₁) (quantumDiff R (of r₁)) * of l₂) (of r₂) := by
      conv_lhs => rw [hQ₁]; simp only [add_mul, smul_mul_assoc, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply]
    rw [hA1]; simp only [smul_add]; abel
  have hRHS2 : (-1 : R) ^ m₁ • (G₁ * quantumDiff R G₂) =
      (-1 : R) ^ m₁ • graftMap b₂ (G₁ * quantumDiff R (of l₂)) (of r₂) +
        (if b₂ then 0 else (-1 : R) ^ (m₁ + ml₂) • bridgeGraftLin (G₁ * of l₂) (of r₂)) +
        (-1 : R) ^ (m₁ + ml₂ + if b₂ then 2 else 1) •
          graftMap b₂ (G₁ * of l₂) (quantumDiff R (of r₂)) +
        (-1 : R) ^ m₁ • graftMap b₁ (of l₁) (of r₁ * quantumDiff R G₂) := by
    have hsum : G₁ * quantumDiff R G₂ =
        graftMap b₁ (of l₁) (of r₁) * graftMap b₂ (quantumDiff R (of l₂)) (of r₂) +
        G₁ * (if b₂ then 0 else (-1 : R) ^ ml₂ • bridgeGraftLin (of l₂) (of r₂)) +
        graftMap b₁ (of l₁) (of r₁) *
          ((-1 : R) ^ (ml₂ + if b₂ then 2 else 1) • graftMap b₂ (of l₂) (quantumDiff R (of r₂)))
        := by
      conv_lhs => rw [hQ₂]; simp only [mul_add]
      rw [hG₁]
    rw [hsum, mul_graftMap_graftMap, mul_smul_comm, mul_graftMap_graftMap, ← hG₁]
    have hmid2 : G₁ * (if b₂ then (0 : QuantumLodayRonco R) else
          (-1 : R) ^ ml₂ • bridgeGraftLin (of l₂) (of r₂)) =
        (if b₂ then 0 else (-1 : R) ^ ml₂ • bridgeGraftLin (G₁ * of l₂) (of r₂)) +
          graftMap b₁ (of l₁) (of r₁ *
            (if b₂ then 0 else (-1 : R) ^ ml₂ • bridgeGraftLin (of l₂) (of r₂))) := by
      cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hG₁, mul_smul_comm, bridgeGraftLin_def, mul_graftMap_graftMap, smul_add,
          ← bridgeGraftLin_def, mul_smul_comm, map_smul]
      · simp
    rw [hmid2]
    have hB4 : graftMap b₁ (of l₁) (of r₁ * quantumDiff R G₂) =
        graftMap b₁ (of l₁) (of r₁ * graftMap b₂ (quantumDiff R (of l₂)) (of r₂)) +
        graftMap b₁ (of l₁) (of r₁ *
          (if b₂ then 0 else (-1 : R) ^ ml₂ • bridgeGraftLin (of l₂) (of r₂))) +
        (-1 : R) ^ (ml₂ + if b₂ then 2 else 1) •
          graftMap b₁ (of l₁) (of r₁ * graftMap b₂ (of l₂) (quantumDiff R (of r₂))) := by
      conv_lhs => rw [hQ₂]; simp only [mul_add, mul_smul_comm, map_add, map_smul]
    rw [hB4]
    cases b₂ <;> simp [smul_add, smul_smul, pow_add] <;> abel
  change quantumDiff R (G₁ * G₂) = quantumDiff R G₁ * G₂ + (-1 : R) ^ m₁ • (G₁ * quantumDiff R G₂)
  rw [hLHS, hRHS1, hRHS2]; abel

theorem quantumDiff_of_mul_of (g₁ g₂ : BinaryTree Bool) :
    quantumDiff R (of g₁ * of g₂) =
      quantumDiff R (of g₁) * of g₂ +
        (-1 : R) ^ totalOrder g₁ • (of g₁ * quantumDiff R (of g₂)) := by
  induction hn : g₁.numNodes + g₂.numNodes using Nat.strong_induction_on
      generalizing g₁ g₂ with
  | ind k ih =>
    cases g₁ with
    | nil => simp
    | node b₁ l₁ r₁ =>
      cases g₂ with
      | nil => simp
      | node b₂ l₂ r₂ =>
        have ih₁ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
          (.node b₁ l₁ r₁) l₂ rfl
        have ih₂ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
          r₁ (.node b₂ l₂ r₂) rfl
        exact quantumDiff_of_mul_of_step ih₁ ih₂

/-- **Graded Leibniz rule** for $d_h$ on `QuantumLodayRonco R` (Eqs. 942–951): for any
homogeneous `x ∈ totalOrderSubmodule R m` and `y : QuantumLodayRonco R`,
$d_h(x \ast_h y) = (d_h x) \ast_h y + (-1)^m x \ast_h (d_h y)$. -/
theorem quantumDiff_mul_of_mem_totalOrderSubmodule {m : ℕ} {x : QuantumLodayRonco R}
    (hx : x ∈ totalOrderSubmodule R m) (y : QuantumLodayRonco R) :
    quantumDiff R (x * y) = quantumDiff R x * y + (-1 : R) ^ m • (x * quantumDiff R y) := by
  rw [totalOrderSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ quantumDiff R (u * y) =
      quantumDiff R u * y + (-1 : R) ^ m • (u * quantumDiff R y)) hx
    (by simp) (fun g₁ hg₁ r ↦ ?_) (fun u v _ _ ihu ihv ↦ ?_)
  · induction y using QuantumLodayRonco.induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [mul_add, map_add, smul_add, ih₁, ih₂]; abel
    | smul_of g₂ s =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, quantumDiff_of_mul_of, hg₁, smul_add,
        smul_smul]
      congr 2; ring
  · simp only [add_mul, map_add, smul_add, ihu, ihv]; abel

theorem quantumDiff_mul_of_mem_bidegreeSubmodule {n g : ℕ} {x : QuantumLodayRonco R}
    (hx : x ∈ bidegreeSubmodule R n g) (y : QuantumLodayRonco R) :
    quantumDiff R (x * y) = quantumDiff R x * y + (-1 : R) ^ (n + g) • (x * quantumDiff R y) :=
  quantumDiff_mul_of_mem_totalOrderSubmodule (bidegreeSubmodule_le_totalOrderSubmodule n g hx) y

theorem quantumDiff_elementaryTree_mul_elementaryTree :
    quantumDiff R (of elementaryTree * of elementaryTree) =
      quantumDiff R (of elementaryTree) * of elementaryTree -
        of elementaryTree * quantumDiff R (of elementaryTree) := by
  have hmem : of (R := R) elementaryTree ∈ totalOrderSubmodule R 1 := by
    rw [show (1 : ℕ) = totalOrder elementaryTree by simp [elementaryTree_def]]
    exact of_mem_totalOrderSubmodule elementaryTree
  simpa [pow_one, sub_eq_add_neg] using
    quantumDiff_mul_of_mem_totalOrderSubmodule hmem (of elementaryTree)

end Leibniz

/-! ### 3. Explicit Section 5 evaluations (Eqs. 887–909) and triviality of $H^{1,1}$ -/

section ExplicitEvaluations
variable {R : Type u} [CommRing R]

@[simp, grind =] theorem quantumDiff_of_elementaryTree :
    quantumDiff R (of elementaryTree) = of oneLoop := by
  rw [quantumDiff_of, show elementaryTree.numNodes = 1 by simp [elementaryTree_def],
    Finset.sum_range_one]
  simp [signedContract_of, elementaryTree_def, oneLoop_def, contractLeaves_graftPlain,
    loopsBefore_graftPlain]

@[simp, grind =] theorem quantumDiff_of_oneLoop :
    quantumDiff R (of oneLoop) = 0 := by
  rw [quantumDiff_of, show oneLoop.numNodes = 1 by simp [oneLoop_def], Finset.sum_range_one]
  simp [signedContract_of, oneLoop_def, contractLeaves_graftBridge]

private lemma eq_oneLoop_of_numNodes_eq_one_loopGenus_eq_one {h : BinaryTree Bool}
    (hn : h.numNodes = 1) (hg : loopGenus h = 1) : h = oneLoop := by
  cases h with
  | nil => simp at hn
  | node b l r =>
    simp only [BinaryTree.numNodes] at hn
    have hl : l = .nil := loopGraph_numNodes_eq_zero_iff.mp (by omega)
    have hr : r = .nil := loopGraph_numNodes_eq_zero_iff.mp (by omega)
    subst hl hr
    cases b
    · simp [loopGenus_def] at hg
    · rw [oneLoop_def, graftBridge_eq]

/-- Every element of `bidegreeSubmodule R 1 1` is an `R`-multiple of `of oneLoop` and equals the
coboundary of `coeff oneLoop x • of elementaryTree`. -/
theorem eq_smul_of_oneLoop_of_mem_bidegreeSubmodule_one_one {x : QuantumLodayRonco R}
    (hx : x ∈ bidegreeSubmodule R 1 1) :
    x = coeff oneLoop x • of oneLoop ∧
      x = quantumDiff R (coeff oneLoop x • of elementaryTree) := by
  rw [mem_bidegreeSubmodule] at hx
  have hx1 : x = coeff oneLoop x • of oneLoop := by
    ext h
    by_cases hh : h = oneLoop
    · subst hh; simp
    · rw [map_smul, coeff_of_ne (Ne.symm hh), smul_zero]
      exact hx h fun ⟨hn, hg⟩ ↦ hh (eq_oneLoop_of_numNodes_eq_one_loopGenus_eq_one hn hg)
  refine ⟨hx1, ?_⟩
  rw [map_smul, quantumDiff_of_elementaryTree, ← hx1]

/-- Triviality of bidegree `(1, 1)` cohomology in `QuantumLodayRonco R`:
$Z^{1,1} = B^{1,1}$. -/
theorem bidegreeCycleSubmodule_one_one_eq_bidegreeBoundarySubmodule :
    bidegreeCycleSubmodule R 1 1 = bidegreeBoundarySubmodule R 1 1 := by
  refine le_antisymm ?_ (bidegreeBoundarySubmodule_le_bidegreeCycleSubmodule 1 1)
  intro x ⟨hx, _⟩
  have h10 : of (R := R) elementaryTree ∈ bidegreeSubmodule R 1 0 := by
    simpa [elementaryTree_def] using of_mem_bidegreeSubmodule (R := R) elementaryTree
  exact ⟨coeff oneLoop x • of elementaryTree, Submodule.smul_mem _ _ h10,
    (eq_smul_of_oneLoop_of_mem_bidegreeSubmodule_one_one hx).2.symm⟩

theorem quantumDiff_of_treeOneTwo :
    quantumDiff R (of treeOneTwo) = of oneTwoLoopOne - of oneTwoLoopTwo := by
  rw [quantumDiff_of, show treeOneTwo.numNodes = 2 by simp [treeOneTwo_def, elementaryTree_def],
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [signedContract_of, treeOneTwo_def, elementaryTree_def, oneTwoLoopOne_def,
    oneTwoLoopTwo_def, oneLoop_def, contractLeaves_graftPlain, loopsBefore_graftPlain,
    sub_eq_add_neg]

theorem quantumDiff_of_treeTwoOne :
    quantumDiff R (of treeTwoOne) = of twoOneLoopOne - of twoOneLoopTwo := by
  rw [quantumDiff_of, show treeTwoOne.numNodes = 2 by simp [treeTwoOne_def, elementaryTree_def],
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [signedContract_of, treeTwoOne_def, elementaryTree_def, twoOneLoopOne_def,
    twoOneLoopTwo_def, oneLoop_def, contractLeaves_graftPlain, loopsBefore_graftPlain,
    sub_eq_add_neg]

theorem quantumDiff_elementaryTree_sq_add :
    quantumDiff R (of elementaryTree * of elementaryTree) +
        of twoOneLoopTwo + of oneTwoLoopTwo =
      of oneTwoLoopOne + of twoOneLoopOne := by
  rw [of_elementaryTree_mul_of_elementaryTree, map_add, quantumDiff_of_treeTwoOne,
    quantumDiff_of_treeOneTwo]
  abel

theorem quantumDiff_of_oneTwoLoopOne :
    quantumDiff R (of oneTwoLoopOne) = of oneTwoLoopOneIrreg := by
  rw [quantumDiff_of, show oneTwoLoopOne.numNodes = 2 by simp [oneTwoLoopOne_def, oneLoop_def],
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [signedContract_of, oneTwoLoopOne_def, oneTwoLoopOneIrreg_def, oneLoop_def,
    contractLeaves_graftPlain, contractLeaves_graftBridge, loopsBefore_graftPlain,
    loopsBefore_graftBridge]

theorem quantumDiff_of_oneTwoLoopTwo :
    quantumDiff R (of oneTwoLoopTwo) = of oneTwoLoopOneIrreg := by
  rw [quantumDiff_of,
    show oneTwoLoopTwo.numNodes = 2 by simp [oneTwoLoopTwo_def, elementaryTree_def],
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [signedContract_of, oneTwoLoopTwo_def, oneTwoLoopOneIrreg_def, elementaryTree_def,
    oneLoop_def, contractLeaves_graftPlain, contractLeaves_graftBridge, loopsBefore_graftBridge]

theorem quantumDiff_of_twoOneLoopOne :
    quantumDiff R (of twoOneLoopOne) = of twoOneLoopOneIrreg := by
  rw [quantumDiff_of,
    show twoOneLoopOne.numNodes = 2 by simp [twoOneLoopOne_def, elementaryTree_def],
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [signedContract_of, twoOneLoopOne_def, twoOneLoopOneIrreg_def, elementaryTree_def,
    oneLoop_def, contractLeaves_graftPlain, contractLeaves_graftBridge, loopsBefore_graftBridge]

theorem quantumDiff_of_twoOneLoopTwo :
    quantumDiff R (of twoOneLoopTwo) = of twoOneLoopOneIrreg := by
  rw [quantumDiff_of, show twoOneLoopTwo.numNodes = 2 by simp [twoOneLoopTwo_def, oneLoop_def],
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [signedContract_of, twoOneLoopTwo_def, twoOneLoopOneIrreg_def, oneLoop_def,
    contractLeaves_graftPlain, contractLeaves_graftBridge, loopsBefore_graftPlain]

theorem of_oneTwoLoopOneIrreg_ne_zero [Nontrivial R] :
    of (R := R) oneTwoLoopOneIrreg ≠ 0 := fun h ↦ one_ne_zero (α := R) <| by
  have hc := congrArg (coeff (R := R) oneTwoLoopOneIrreg) h
  rwa [coeff_of_self, map_zero] at hc

end ExplicitEvaluations

/-! ### 4. Descent to `RegularQuantumAlgebra R` and restriction to `topRecSubalgebra R` -/

section RegularDescent
variable {R : Type u} [CommRing R]

theorem signedContract_mem_irregularIdeal (i : ℕ) {x : QuantumLodayRonco R}
    (hx : x ∈ irregularIdeal R) : signedContract R i x ∈ irregularIdeal R := by
  rw [mem_irregularIdeal_iff] at hx ⊢
  rw [irregularSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ signedContract R i u ∈ irregularSubmodule R) hx
    (by simp) (fun g hg r ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  rw [map_smul, signedContract_of]
  cases hc : contractLeaves i g with
  | none => simp
  | some g' =>
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (of_mem_irregularSubmodule (not_isRegularGraph_of_contractLeaves hg hc)))

theorem quantumDiff_mem_irregularIdeal {x : QuantumLodayRonco R}
    (hx : x ∈ irregularIdeal R) : quantumDiff R x ∈ irregularIdeal R := by
  rw [mem_irregularIdeal_iff] at hx ⊢
  rw [irregularSubmodule_def] at hx
  refine supportedSubmodule_induction_on
    (motive := fun u ↦ quantumDiff R u ∈ irregularSubmodule R) hx
    (by simp) (fun g hg r ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  rw [map_smul, quantumDiff_of]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
  exact mem_irregularIdeal_iff.mp
    (signedContract_mem_irregularIdeal i (of_mem_irregularIdeal hg))

variable (R) in
/-- The cochain differential $d_h$ descended to `RegularQuantumAlgebra R`. -/
noncomputable def regularDiff :
    RegularQuantumAlgebra R →ₗ[R] RegularQuantumAlgebra R where
  toFun q := Quot.liftOn q (fun x ↦ toRegular R (quantumDiff R x)) fun x y h ↦ by
    rw [toRegular_eq_iff, ← map_sub]
    exact quantumDiff_mem_irregularIdeal ((TwoSidedIdeal.rel_iff _ _ _).mp h)
  map_add' q₁ q₂ := Quot.inductionOn q₁ fun x ↦ Quot.inductionOn q₂ fun y ↦ by
    change toRegular R (quantumDiff R (x + y)) =
      toRegular R (quantumDiff R x) + toRegular R (quantumDiff R y)
    rw [map_add, map_add]
  map_smul' r q := Quot.inductionOn q fun x ↦ by
    change toRegular R (quantumDiff R (r • x)) = r • toRegular R (quantumDiff R x)
    rw [map_smul, map_smul]

@[simp, grind =] theorem regularDiff_toRegular (x : QuantumLodayRonco R) :
    regularDiff R (toRegular R x) = toRegular R (quantumDiff R x) := by
  conv_lhs => rw [toRegular_def, RingCon.mkₐ_apply, ← RingCon.quot_mk_eq_coe]
  rfl

variable (R) in
@[simp] theorem regularDiff_comp_self :
    (regularDiff R).comp (regularDiff R) = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  rcases toRegular_surjective (R := R) q with ⟨x, rfl⟩
  simp

@[simp, grind =] theorem regularDiff_regularDiff (q : RegularQuantumAlgebra R) :
    regularDiff R (regularDiff R q) = 0 :=
  LinearMap.congr_fun (regularDiff_comp_self R) q

@[simp, grind =] theorem regularDiff_one : regularDiff R 1 = 0 := by
  rw [← map_one (toRegular R), regularDiff_toRegular, quantumDiff_one, map_zero]

@[simp, grind =] theorem regularDiff_treeReg : regularDiff R treeReg = oneLoopReg := by
  rw [treeReg_def, ofReg_def, regularDiff_toRegular, quantumDiff_of_elementaryTree,
    ← ofReg_def, ← oneLoopReg_def]

@[simp, grind =] theorem regularDiff_oneLoopReg : regularDiff R oneLoopReg = 0 := by
  rw [oneLoopReg_def, ofReg_def, regularDiff_toRegular, quantumDiff_of_oneLoop, map_zero]

theorem regularDiff_toRegular_mul {m : ℕ} {x : QuantumLodayRonco R}
    (hx : x ∈ totalOrderSubmodule R m) (y : RegularQuantumAlgebra R) :
    regularDiff R (toRegular R x * y) =
      regularDiff R (toRegular R x) * y + (-1 : R) ^ m • (toRegular R x * regularDiff R y) := by
  rcases toRegular_surjective (R := R) y with ⟨y₀, rfl⟩
  rw [← map_mul, regularDiff_toRegular, quantumDiff_mul_of_mem_totalOrderSubmodule hx,
    map_add, map_smul, map_mul, map_mul, regularDiff_toRegular, regularDiff_toRegular]

theorem regularDiff_mul_of_mem_topRecBidegreeSubmodule {n g : ℕ}
    {x : RegularQuantumAlgebra R} (hx : x ∈ topRecBidegreeSubmodule R n g)
    (y : RegularQuantumAlgebra R) :
    regularDiff R (x * y) =
      regularDiff R x * y + (-1 : R) ^ (n + g) • (x * regularDiff R y) := by
  rcases topRecBidegreeSubmodule_le_map_bidegreeSubmodule n g hx with ⟨x₀, hx₀, rfl⟩
  exact regularDiff_toRegular_mul (bidegreeSubmodule_le_totalOrderSubmodule n g hx₀) y

theorem regularDiff_wordProductReg_mem (w : List Bool) :
    regularDiff R (wordProductReg (R := R) w) ∈
      topRecBidegreeSubmodule R w.length (w.count true + 1) := by
  induction w with
  | nil => simp
  | cons b rest ih =>
    rw [wordProductReg_cons]
    have hgen_mem : of (R := R) (if b then oneLoop else elementaryTree) ∈
        totalOrderSubmodule R (if b then 2 else 1) := by
      rw [show (if b then 2 else 1) = totalOrder (if b then oneLoop else elementaryTree) by
        cases b <;> simp [oneLoop_def, elementaryTree_def]]
      exact of_mem_totalOrderSubmodule _
    have hreg_eq : toRegular R (of (if b then oneLoop else elementaryTree)) =
        if b then oneLoopReg else treeReg := by
      cases b <;> simp [oneLoopReg_def, treeReg_def, ofReg_def]
    rw [← hreg_eq, regularDiff_toRegular_mul hgen_mem, hreg_eq]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [regularDiff_treeReg, show oneLoopReg (R := R) * wordProductReg rest =
          wordProductReg (true :: rest) by simp]
        by_cases hreg : IsRegularWord (true :: rest)
        · simpa [List.count_cons_self, List.count_cons_of_ne] using
            wordProductReg_mem_topRecBidegreeSubmodule (R := R) rfl rfl hreg
        · rw [wordProductReg_eq_zero_of_not_isRegularWord hreg]
          exact Submodule.zero_mem _
      · simp
    · have hb_mem : (if b then oneLoopReg (R := R) else treeReg) ∈
          topRecBidegreeSubmodule R 1 (if b then 1 else 0) := by
        cases b
        · simpa [wordProductReg_singleton_false] using
            wordProductReg_mem_topRecBidegreeSubmodule (R := R) (n := 1) (g := 0) (w := [false])
              rfl rfl (isRegularWord_singleton false)
        · simpa [wordProductReg_singleton_true] using
            wordProductReg_mem_topRecBidegreeSubmodule (R := R) (n := 1) (g := 1) (w := [true])
              rfl rfl (isRegularWord_singleton true)
      have hmul := mul_mem_topRecBidegreeSubmodule hb_mem ih
      have hn : 1 + rest.length = (b :: rest).length := by simp [Nat.add_comm]
      have hg : (if b then 1 else 0) + (rest.count true + 1) = (b :: rest).count true + 1 := by
        cases b <;> simp; omega
      rwa [hn, hg] at hmul

theorem regularDiff_mem_topRecBidegreeSubmodule {n g : ℕ} {x : RegularQuantumAlgebra R}
    (hx : x ∈ topRecBidegreeSubmodule R n g) :
    regularDiff R x ∈ topRecBidegreeSubmodule R n (g + 1) := by
  rw [topRecBidegreeSubmodule_def] at hx
  refine Submodule.span_induction
    (p := fun u _ ↦ regularDiff R u ∈ topRecBidegreeSubmodule R n (g + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rcases mem_regularWordsOfLengthGenus_iff.mp (Finset.mem_coe.mp hw) with ⟨hlen, hcount, _⟩
    simpa [hlen, hcount] using regularDiff_wordProductReg_mem (R := R) w
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha

theorem regularDiff_mem_topRecSubalgebra {x : RegularQuantumAlgebra R}
    (hx : x ∈ topRecSubalgebra R) :
    regularDiff R x ∈ topRecSubalgebra R := by
  have hx' : x ∈ (topRecSubalgebra R).toSubmodule := hx
  rw [← span_wordProductReg_eq_topRecSubalgebra] at hx'
  refine Submodule.span_induction
    (p := fun u _ ↦ regularDiff R u ∈ topRecSubalgebra R) ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨w, rfl⟩
    exact topRecBidegreeSubmodule_le_topRecSubalgebra _ _ (regularDiff_wordProductReg_mem w.1)
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r a _ ha; rw [map_smul]; exact Subalgebra.smul_mem _ ha r

variable (R) in
/-- Restriction of $d_h$ to the topological recursion subalgebra $\mathcal{A}^h_{\mathrm{TopRec}}$.
-/
noncomputable def topRecDiff : topRecSubalgebra R →ₗ[R] topRecSubalgebra R where
  toFun x := ⟨regularDiff R x.1, regularDiff_mem_topRecSubalgebra x.2⟩
  map_add' x y := Subtype.ext (map_add (regularDiff R) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (regularDiff R) r x.1)

@[simp, grind =] theorem topRecDiff_apply (x : topRecSubalgebra R) :
    (topRecDiff R x : RegularQuantumAlgebra R) = regularDiff R x.1 := by rfl

variable (R) in
@[simp] theorem topRecDiff_comp_self :
    (topRecDiff R).comp (topRecDiff R) = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp

theorem regularDiff_treeReg_mul_oneLoopReg :
    regularDiff R (treeReg * oneLoopReg) = 0 := by
  have hmem : treeReg (R := R) ∈ topRecBidegreeSubmodule R 1 0 := by
    simpa [wordProductReg_singleton_false] using
      wordProductReg_mem_topRecBidegreeSubmodule (R := R) (n := 1) (g := 0) (w := [false])
        rfl rfl (isRegularWord_singleton false)
  rw [regularDiff_mul_of_mem_topRecBidegreeSubmodule hmem, regularDiff_treeReg,
    regularDiff_oneLoopReg, mul_zero, smul_zero, add_zero, oneLoopReg_mul_self]

theorem regularDiff_oneLoopReg_mul_treeReg :
    regularDiff R (oneLoopReg * treeReg) = 0 := by
  have hmem : oneLoopReg (R := R) ∈ topRecBidegreeSubmodule R 1 1 := by
    simpa [wordProductReg_singleton_true] using
      wordProductReg_mem_topRecBidegreeSubmodule (R := R) (n := 1) (g := 1) (w := [true])
        rfl rfl (isRegularWord_singleton true)
  rw [regularDiff_mul_of_mem_topRecBidegreeSubmodule hmem, regularDiff_oneLoopReg, zero_mul,
    zero_add, regularDiff_treeReg, oneLoopReg_mul_self, smul_zero]

end RegularDescent

/-! ### 5. Cohomology $H^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, R)$, Theorem 4, and Corollary 1 -/

section CohomologyTwoOne
section
variable {R : Type u} [CommRing R]

variable (R) in
/-- Bidegree `(n, g)` cocycles inside $\mathcal{A}^h_{\mathrm{TopRec}}$. -/
noncomputable def topRecCycleSubmodule (n g : ℕ) : Submodule R (topRecSubalgebra R) :=
  (topRecBidegreeSubmodule R n g).comap (topRecSubalgebra R).val.toLinearMap ⊓
    LinearMap.ker (topRecDiff R)

variable (R) in
/-- Bidegree `(n, g)` coboundaries inside $\mathcal{A}^h_{\mathrm{TopRec}}$. -/
noncomputable def topRecBoundarySubmodule (n : ℕ) : ℕ → Submodule R (topRecSubalgebra R)
  | 0 => ⊥
  | g + 1 =>
      Submodule.map (topRecDiff R)
        ((topRecBidegreeSubmodule R n g).comap (topRecSubalgebra R).val.toLinearMap)

theorem mem_topRecCycleSubmodule_iff {n g : ℕ} {x : topRecSubalgebra R} :
    x ∈ topRecCycleSubmodule R n g ↔
      (x : RegularQuantumAlgebra R) ∈ topRecBidegreeSubmodule R n g ∧
        regularDiff R (x : RegularQuantumAlgebra R) = 0 := by
  simp [topRecCycleSubmodule, Subtype.ext_iff]

theorem topRecBoundarySubmodule_le_topRecCycleSubmodule (n g : ℕ) :
    topRecBoundarySubmodule R n g ≤ topRecCycleSubmodule R n g := by
  cases g with
  | zero => exact bot_le
  | succ g' =>
    rintro y ⟨x, hx, rfl⟩
    rw [mem_topRecCycleSubmodule_iff]
    exact ⟨regularDiff_mem_topRecBidegreeSubmodule hx, regularDiff_regularDiff x.1⟩

end

/-- Bidegree `(n, g)` cohomology $H^{n,g}(\mathcal{A}^h_{\mathrm{TopRec}}, R) =
Z^{n,g} / B^{n,g}$. -/
abbrev TopRecCohomology (R : Type u) [CommRing R] (n g : ℕ) : Type u :=
  ↥(topRecCycleSubmodule R n g) ⧸
    (topRecBoundarySubmodule R n g).comap (topRecCycleSubmodule R n g).subtype

section
variable {R : Type u} [CommRing R]

variable (R) in
private noncomputable def treeSqTopRec : topRecSubalgebra R :=
  ⟨treeReg * treeReg, mul_mem treeReg_mem_topRecSubalgebra treeReg_mem_topRecSubalgebra⟩

variable (R) in
private noncomputable def treeMulOneLoopTopRec : topRecSubalgebra R :=
  ⟨treeReg * oneLoopReg, mul_mem treeReg_mem_topRecSubalgebra oneLoopReg_mem_topRecSubalgebra⟩

variable (R) in
private noncomputable def oneLoopMulTreeTopRec : topRecSubalgebra R :=
  ⟨oneLoopReg * treeReg, mul_mem oneLoopReg_mem_topRecSubalgebra treeReg_mem_topRecSubalgebra⟩

private lemma topRecDiff_treeSqTopRec :
    topRecDiff R (treeSqTopRec R) = oneLoopMulTreeTopRec R - treeMulOneLoopTopRec R := by
  apply Subtype.ext
  have hmem : treeReg (R := R) ∈ topRecBidegreeSubmodule R 1 0 := by
    simpa [wordProductReg_singleton_false] using
      wordProductReg_mem_topRecBidegreeSubmodule (R := R) (n := 1) (g := 0) (w := [false])
        rfl rfl (isRegularWord_singleton false)
  change regularDiff R (treeReg * treeReg) = oneLoopReg * treeReg - treeReg * oneLoopReg
  rw [regularDiff_mul_of_mem_topRecBidegreeSubmodule hmem, regularDiff_treeReg]
  simp [sub_eq_add_neg]

theorem topRecCycleSubmodule_two_one :
    topRecCycleSubmodule R 2 1 =
      (topRecBidegreeSubmodule R 2 1).comap (topRecSubalgebra R).val.toLinearMap := by
  refine le_antisymm inf_le_left ?_
  intro x hx
  refine ⟨hx, ?_⟩
  have hx' : (x : RegularQuantumAlgebra R) ∈
      Submodule.span R {treeReg (R := R) * oneLoopReg, oneLoopReg * treeReg} := by
    rwa [← topRecBidegreeSubmodule_two_one]
  rcases Submodule.mem_span_pair.mp hx' with ⟨a, b, hab⟩
  apply Subtype.ext
  rw [topRecDiff_apply, ← hab, map_add, map_smul, map_smul,
    regularDiff_treeReg_mul_oneLoopReg, regularDiff_oneLoopReg_mul_treeReg, smul_zero, smul_zero,
    add_zero]
  rfl

private lemma topRecCycleSubmodule_two_one_eq_span :
    topRecCycleSubmodule R 2 1 =
      Submodule.span R {treeMulOneLoopTopRec R, oneLoopMulTreeTopRec R} := by
  rw [topRecCycleSubmodule_two_one]
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : (x : RegularQuantumAlgebra R) ∈
        Submodule.span R {treeReg (R := R) * oneLoopReg, oneLoopReg * treeReg} := by
      rwa [← topRecBidegreeSubmodule_two_one]
    rcases Submodule.mem_span_pair.mp hx' with ⟨a, b, hab⟩
    exact Submodule.mem_span_pair.mpr ⟨a, b, Subtype.ext hab⟩
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · change (treeMulOneLoopTopRec R : RegularQuantumAlgebra R) ∈ topRecBidegreeSubmodule R 2 1
      rw [topRecBidegreeSubmodule_two_one]
      exact Submodule.subset_span (by simp [treeMulOneLoopTopRec])
    · change (oneLoopMulTreeTopRec R : RegularQuantumAlgebra R) ∈ topRecBidegreeSubmodule R 2 1
      rw [topRecBidegreeSubmodule_two_one]
      exact Submodule.subset_span (by simp [oneLoopMulTreeTopRec])

variable (R) in
/-- Representative of $\tree \ast_h \oneloop$ in `topRecCycleSubmodule R 2 1`. -/
noncomputable def treeMulOneLoopCycle : ↥(topRecCycleSubmodule R 2 1) :=
  ⟨treeMulOneLoopTopRec R,
    (topRecCycleSubmodule_two_one_eq_span (R := R)).symm ▸ Submodule.subset_span (by simp)⟩

variable (R) in
/-- Representative of $\oneloop \ast_h \tree$ in `topRecCycleSubmodule R 2 1`. -/
noncomputable def oneLoopMulTreeCycle : ↥(topRecCycleSubmodule R 2 1) :=
  ⟨oneLoopMulTreeTopRec R,
    (topRecCycleSubmodule_two_one_eq_span (R := R)).symm ▸ Submodule.subset_span (by simp)⟩

theorem topRecBoundarySubmodule_two_one :
    topRecBoundarySubmodule R 2 1 =
      Submodule.span R {(oneLoopMulTreeCycle R : topRecSubalgebra R) - treeMulOneLoopCycle R} := by
  have hdom : (topRecBidegreeSubmodule R 2 0).comap (topRecSubalgebra R).val.toLinearMap =
      Submodule.span R {treeSqTopRec R} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have hx' : (x : RegularQuantumAlgebra R) ∈ Submodule.span R {treeReg (R := R) * treeReg} := by
        rwa [← topRecBidegreeSubmodule_two_zero]
      rcases Submodule.mem_span_singleton.mp hx' with ⟨c, hc⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change (treeSqTopRec R : RegularQuantumAlgebra R) ∈ topRecBidegreeSubmodule R 2 0
      rw [topRecBidegreeSubmodule_two_zero]
      exact Submodule.subset_span (Set.mem_singleton _)
  change Submodule.map (topRecDiff R)
      ((topRecBidegreeSubmodule R 2 0).comap (topRecSubalgebra R).val.toLinearMap) = _
  rw [hdom, Submodule.map_span, Set.image_singleton, topRecDiff_treeSqTopRec]
  rfl

variable (R) in
/-- Canonical `R`-basis of $Z^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, R)$ formed by
$\tree \ast_h \oneloop$ and $\oneloop \ast_h \tree$. -/
noncomputable def topRecCycleTwoOneBasis :
    Module.Basis (Fin 2) R ↥(topRecCycleSubmodule R 2 1) :=
  Module.Basis.mk (v := ![treeMulOneLoopCycle R, oneLoopMulTreeCycle R])
    (by
      let f : ↥(topRecCycleSubmodule R 2 1) →ₗ[R] RegularQuantumAlgebra R :=
        (topRecSubalgebra R).val.toLinearMap.comp (topRecCycleSubmodule R 2 1).subtype
      have hcomp : f ∘ ![treeMulOneLoopCycle R, oneLoopMulTreeCycle R] =
          ![treeReg (R := R) * oneLoopReg, oneLoopReg * treeReg] := by
        ext i
        fin_cases i <;>
          simp [f, treeMulOneLoopCycle, oneLoopMulTreeCycle, treeMulOneLoopTopRec,
            oneLoopMulTreeTopRec]
      exact LinearIndependent.of_comp f (hcomp ▸ linearIndependent_treeReg_oneLoopReg_pair))
    (by
      intro ⟨x, hx⟩ _
      have hx' := hx
      rw [topRecCycleSubmodule_two_one_eq_span] at hx'
      rcases Submodule.mem_span_pair.mp hx' with ⟨a, b, hab⟩
      have hvec : (⟨x, hx⟩ : ↥(topRecCycleSubmodule R 2 1)) =
          a • treeMulOneLoopCycle R + b • oneLoopMulTreeCycle R := Subtype.ext hab.symm
      rw [hvec]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩)

@[simp] theorem topRecCycleTwoOneBasis_zero :
    topRecCycleTwoOneBasis R 0 = treeMulOneLoopCycle R := by
  simp [topRecCycleTwoOneBasis]

@[simp] theorem topRecCycleTwoOneBasis_one :
    topRecCycleTwoOneBasis R 1 = oneLoopMulTreeCycle R := by
  simp [topRecCycleTwoOneBasis]

/-- **Theorem 4 (class identity)**: in $H^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, R)$,
$[\oneloop \ast_h \tree] = [\tree \ast_h \oneloop]$. -/
theorem cohomologyClass_oneLoopReg_mul_treeReg_eq :
    (Submodule.Quotient.mk (oneLoopMulTreeCycle R) : TopRecCohomology R 2 1) =
      Submodule.Quotient.mk (treeMulOneLoopCycle R) := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
    topRecBoundarySubmodule_two_one]
  exact Submodule.subset_span (Set.mem_singleton _)

variable (R) in
private noncomputable def topRecCycleTwoOneEval :
    ↥(topRecCycleSubmodule R 2 1) →ₗ[R] R :=
  (topRecCycleTwoOneBasis R).constr R ![1, 1]

private lemma topRecCycleTwoOneEval_treeMulOneLoop :
    topRecCycleTwoOneEval R (treeMulOneLoopCycle R) = 1 := by
  rw [← topRecCycleTwoOneBasis_zero, topRecCycleTwoOneEval, Module.Basis.constr_basis]
  rfl

private lemma topRecCycleTwoOneEval_oneLoopMulTree :
    topRecCycleTwoOneEval R (oneLoopMulTreeCycle R) = 1 := by
  rw [← topRecCycleTwoOneBasis_one, topRecCycleTwoOneEval, Module.Basis.constr_basis]
  rfl

private lemma topRecBoundaryTwoOne_le_ker_eval :
    (topRecBoundarySubmodule R 2 1).comap (topRecCycleSubmodule R 2 1).subtype ≤
      LinearMap.ker (topRecCycleTwoOneEval R) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply, topRecBoundarySubmodule_two_one,
    Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, hc⟩
  have hx' : x = c • (oneLoopMulTreeCycle R - treeMulOneLoopCycle R) := Subtype.ext hc.symm
  rw [LinearMap.mem_ker, hx', map_smul, map_sub, topRecCycleTwoOneEval_oneLoopMulTree,
    topRecCycleTwoOneEval_treeMulOneLoop, sub_self, smul_zero]

variable (R) in
/-- **Theorem 4**: canonical `R`-linear isomorphism $H^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, R)
\simeq_R R$ sending $a[\tree \ast_h \oneloop] + b[\oneloop \ast_h \tree] \mapsto a + b$. -/
noncomputable def topRecCohomologyTwoOneEquiv : TopRecCohomology R 2 1 ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (topRecCycleTwoOneEval R) topRecBoundaryTwoOne_le_ker_eval)
    ((Submodule.mkQ _).comp
      (LinearMap.toSpanSingleton R ↥(topRecCycleSubmodule R 2 1) (treeMulOneLoopCycle R)))
    (LinearMap.ext_ring <| by
      change topRecCycleTwoOneEval R ((1 : R) • treeMulOneLoopCycle R) = 1
      rw [one_smul, topRecCycleTwoOneEval_treeMulOneLoop])
    (LinearMap.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      let a : R := (topRecCycleTwoOneBasis R).repr z 0
      let b : R := (topRecCycleTwoOneBasis R).repr z 1
      have hz_repr : z = a • treeMulOneLoopCycle R + b • oneLoopMulTreeCycle R := by
        have hsum := (topRecCycleTwoOneBasis R).sum_repr z
        rw [Fin.sum_univ_two, topRecCycleTwoOneBasis_zero, topRecCycleTwoOneBasis_one] at hsum
        exact hsum.symm
      have heval : topRecCycleTwoOneEval R z = a + b := by
        rw [hz_repr, map_add, map_smul, map_smul, topRecCycleTwoOneEval_treeMulOneLoop,
          topRecCycleTwoOneEval_oneLoopMulTree, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      change Submodule.Quotient.mk ((topRecCycleTwoOneEval R z) • treeMulOneLoopCycle R) =
        Submodule.Quotient.mk z
      rw [heval, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
        topRecBoundarySubmodule_two_one, Submodule.mem_span_singleton]
      refine ⟨-b, ?_⟩
      have hdiff : ((a + b) • treeMulOneLoopCycle R - z : ↥(topRecCycleSubmodule R 2 1)) =
          (-b) • (oneLoopMulTreeCycle R - treeMulOneLoopCycle R) := by
        rw [hz_repr, add_smul]
        simp only [smul_sub, neg_smul]
        abel
      rw [← Submodule.coe_sub, ← Submodule.coe_smul]
      exact congrArg (topRecCycleSubmodule R 2 1).subtype hdiff.symm)

@[simp] theorem topRecCohomologyTwoOneEquiv_mk_treeMulOneLoop :
    topRecCohomologyTwoOneEquiv R (Submodule.Quotient.mk (treeMulOneLoopCycle R)) = 1 :=
  topRecCycleTwoOneEval_treeMulOneLoop

@[simp] theorem topRecCohomologyTwoOneEquiv_mk_oneLoopMulTree :
    topRecCohomologyTwoOneEquiv R (Submodule.Quotient.mk (oneLoopMulTreeCycle R)) = 1 :=
  topRecCycleTwoOneEval_oneLoopMulTree

theorem topRecCohomologyTwoOneEquiv_mk_linearCombination (a b : R) :
    topRecCohomologyTwoOneEquiv R
        (a • Submodule.Quotient.mk (treeMulOneLoopCycle R) +
          b • Submodule.Quotient.mk (oneLoopMulTreeCycle R)) = a + b := by
  rw [map_add, map_smul, map_smul, topRecCohomologyTwoOneEquiv_mk_treeMulOneLoop,
    topRecCohomologyTwoOneEquiv_mk_oneLoopMulTree, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

@[simp] theorem topRecCohomologyTwoOneEquiv_symm_apply (r : R) :
    (topRecCohomologyTwoOneEquiv R).symm r =
      Submodule.Quotient.mk (r • treeMulOneLoopCycle R) := by rfl

theorem cohomologyClass_treeMulOneLoop_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk (treeMulOneLoopCycle R) : TopRecCohomology R 2 1) ≠ 0 := by
  intro h
  have h1 := congrArg (topRecCohomologyTwoOneEquiv R) h
  rw [topRecCohomologyTwoOneEquiv_mk_treeMulOneLoop, map_zero] at h1
  exact one_ne_zero h1

end

/-- **Corollary 1**: $\mathrm{rank}_R H^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, R) = 1$ over any
commutative ring `R`. -/
theorem finrank_topRecCohomology_two_one (R : Type u) [CommRing R] :
    Module.finrank R (TopRecCohomology R 2 1) = 1 := by
  rw [(topRecCohomologyTwoOneEquiv R).finrank_eq, CommSemiring.finrank_self]

/-- **Corollary 1 (field case)**: $\dim_k H^{2,1}(\mathcal{A}^h_{\mathrm{TopRec}}, k) = 1$ over
any field `k`. -/
theorem finrank_topRecCohomology_two_one_field (k : Type u) [Field k] :
    Module.finrank k (TopRecCohomology k 2 1) = 1 :=
  finrank_topRecCohomology_two_one k

end CohomologyTwoOne

/-! ### 6. Frabetti simplicial homotopy bridge (`Simplicial.lean`) and degree-0 homotopy note -/

section SimplicialBridge
variable {R : Type u} [CommRing R]

variable (R) in
/-- Canonical `R`-linear embedding of Frabetti's simplicial planar-binary-tree chains
`(BinaryTree Unit →₀ R)` into `QuantumLodayRonco R` via `t ↦ of (embedTree t)`. -/
noncomputable def treeChainToQuantum :
    (BinaryTree Unit →₀ R) →ₗ[R] QuantumLodayRonco R :=
  Finsupp.linearCombination R fun t ↦ of (embedTree t)

@[simp, grind =] theorem treeChainToQuantum_single (t : BinaryTree Unit) (r : R) :
    treeChainToQuantum R (Finsupp.single t r) = r • of (embedTree t) := by
  simp [treeChainToQuantum]

theorem coeff_embedTree_treeChainToQuantum (t : BinaryTree Unit)
    (x : BinaryTree Unit →₀ R) :
    coeff (embedTree t) (treeChainToQuantum R x) = x t := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv => simp [ihu, ihv]
  | single s r => simp [treeChainToQuantum_single, embedTree_inj, Finsupp.single_apply]

theorem treeChainToQuantum_injective : Function.Injective (treeChainToQuantum R) := by
  intro x y hxy
  ext t
  rw [← coeff_embedTree_treeChainToQuantum t x, ← coeff_embedTree_treeChainToQuantum t y, hxy]

theorem treeChainToQuantum_mem_bidegreeSubmodule {n : ℕ} {x : BinaryTree Unit →₀ R}
    (hx : x ∈ BinaryTree.treeHomogeneousSubmodule R n) :
    treeChainToQuantum R x ∈ bidegreeSubmodule R n 0 := by
  rw [BinaryTree.mem_treeHomogeneousSubmodule_iff] at hx
  have hxsum : x = ∑ t ∈ x.support, Finsupp.single t (x t) := by
    conv_lhs => rw [← x.sum_single]
    rfl
  rw [hxsum, map_sum]
  refine Submodule.sum_mem _ fun t ht ↦ ?_
  rw [treeChainToQuantum_single]
  have hmem := of_mem_bidegreeSubmodule (R := R) (embedTree t)
  rw [numNodes_embedTree, hx t ht, loopGenus_embedTree] at hmem
  exact Submodule.smul_mem _ _ hmem

@[simp] theorem counit_treeChainToQuantum (x : BinaryTree Unit →₀ R) :
    Coalgebra.counit (R := R) (treeChainToQuantum R x) = BinaryTree.treeAugmentation R x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv => simp [ihu, ihv]
  | single t r =>
    rw [treeChainToQuantum_single, map_smul, QuantumLodayRonco.counit_of, smul_eq_mul]
    cases t with
    | nil => simp
    | node u l r => simp

theorem treeChainToQuantum_treeUnitLin (r : R) :
    treeChainToQuantum R (BinaryTree.treeUnitLin R r) = r • (1 : QuantumLodayRonco R) := by
  rw [BinaryTree.treeUnitLin_apply, treeChainToQuantum_single, embedTree_nil, one_def]

@[simp] theorem treeChainToQuantum_extraDegenLin (x : BinaryTree Unit →₀ R) :
    treeChainToQuantum R (BinaryTree.extraDegenLin R x) =
      plainGraftLin (of .nil) (treeChainToQuantum R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv => simp [ihu, ihv]
  | single t r =>
    rw [BinaryTree.extraDegenLin_single, treeChainToQuantum_single, treeChainToQuantum_single,
      map_smul, plainGraftLin_of, BinaryTree.extraDegen_apply, embedTree_node, embedTree_nil]

variable (R) in
/-- **Augmented contracting homotopy** on Frabetti's planar-binary-tree complex:
$\partial \circ h + h \circ \partial + \eta \circ \varepsilon = \mathrm{id}$. -/
theorem simplicialBoundary_comp_extraDegenLin_add_unit_aug :
    (BinaryTree.simplicialBoundary R).comp (BinaryTree.extraDegenLin R) +
      (BinaryTree.extraDegenLin R).comp (BinaryTree.simplicialBoundary R) +
      (BinaryTree.treeUnitLin R).comp (BinaryTree.treeAugmentation R) = LinearMap.id :=
  BinaryTree.simplicialBoundary_comp_extraDegenLin_add_unit_aug R

theorem treeChainToQuantum_comp_homotopy_add_unit_aug (x : BinaryTree Unit →₀ R) :
    treeChainToQuantum R
        (((BinaryTree.simplicialBoundary R).comp (BinaryTree.extraDegenLin R) +
          (BinaryTree.extraDegenLin R).comp (BinaryTree.simplicialBoundary R) +
          (BinaryTree.treeUnitLin R).comp (BinaryTree.treeAugmentation R)) x) =
      treeChainToQuantum R x := by
  rw [simplicialBoundary_comp_extraDegenLin_add_unit_aug, LinearMap.id_apply]

variable (R) in
/-- **Formalization note 3**: over any nontrivial commutative ring `R`, the unaugmented homotopy
$d \circ h + h \circ d$ in `Loday-Ronco-quantum-revised-arxiv.tex:842-851` fails on degree-$0$
chains
(`Finsupp.single .nil 1`). -/
theorem simplicialHomotopy_single_nil_ne [Nontrivial R] :
    ((BinaryTree.simplicialBoundary R).comp (BinaryTree.extraDegenLin R) +
      (BinaryTree.extraDegenLin R).comp (BinaryTree.simplicialBoundary R))
        (Finsupp.single .nil 1) ≠ Finsupp.single .nil 1 :=
  BinaryTree.simplicialHomotopy_single_nil_ne R

variable (R) in
/-- Image of the **Formalization note 3** obstruction inside `QuantumLodayRonco R`:
`treeChainToQuantum R` annihilates $(d h + h d)([\mathrm{nil}])$, whereas
`treeChainToQuantum R [nil] = 1 ≠ 0`. -/
theorem treeChainToQuantum_simplicialHomotopy_single_nil_ne [Nontrivial R] :
    treeChainToQuantum R
        (((BinaryTree.simplicialBoundary R).comp (BinaryTree.extraDegenLin R) +
          (BinaryTree.extraDegenLin R).comp (BinaryTree.simplicialBoundary R))
            (Finsupp.single .nil 1)) ≠ (1 : QuantumLodayRonco R) := by
  rw [BinaryTree.simplicialHomotopy_single_nil, map_zero]
  exact zero_ne_one

variable (R) in
/-- Sharp positive-degree acyclicity of Frabetti's tree complex: $B_n(\mathcal{T}; R) =
Z_n(\mathcal{T}; R)$ for all `n ≥ 1`. -/
theorem treeBoundarySubmodule_eq_treeCycleSubmodule {n : ℕ} (hn : 1 ≤ n) :
    BinaryTree.treeBoundarySubmodule R n = BinaryTree.treeCycleSubmodule R n :=
  BinaryTree.treeBoundarySubmodule_eq_treeCycleSubmodule R hn

variable (R) in
/-- Degree-$0$ homology of Frabetti's planar-binary-tree complex:
$H_0(\mathcal{T}; R) \simeq_R R$. -/
noncomputable def treeHomologyZeroEquiv :
    (↥(BinaryTree.treeCycleSubmodule R 0) ⧸
      (BinaryTree.treeBoundarySubmodule R 0).comap
        (BinaryTree.treeCycleSubmodule R 0).subtype) ≃ₗ[R] R :=
  BinaryTree.treeHomologyZeroEquiv R

end SimplicialBridge

/-! ### 7. Joint non-vacuity witness over `ℂ` -/

section ComplexWitness

/-- Joint non-vacuity witness over `ℂ` exercising the differential $d_h$ on `QuantumLodayRonco ℂ`,
its descent `regularDiff ℂ`, nontrivial $1$-dimensional cohomology $H^{2,1} \simeq_{\mathbb{C}}
\mathbb{C}$ (`Module.finrank ℂ (TopRecCohomology ℂ 2 1) = 1`), and the degree-$0$ simplicial
homotopy obstruction. -/
theorem cohomology_nonvacuous_complex :
    quantumDiff ℂ (of elementaryTree) = of oneLoop ∧
      of (R := ℂ) oneTwoLoopOneIrreg ≠ 0 ∧
      (regularDiff ℂ).comp (regularDiff ℂ) = 0 ∧
      regularDiff ℂ (treeReg * oneLoopReg) = 0 ∧
      regularDiff ℂ (oneLoopReg * treeReg) = 0 ∧
      (∃ x : TopRecCohomology ℂ 2 1,
        x ≠ 0 ∧ topRecCohomologyTwoOneEquiv ℂ x = 1) ∧
      Module.finrank ℂ (TopRecCohomology ℂ 2 1) = 1 ∧
      ((BinaryTree.simplicialBoundary ℂ).comp (BinaryTree.extraDegenLin ℂ) +
        (BinaryTree.extraDegenLin ℂ).comp (BinaryTree.simplicialBoundary ℂ))
          (Finsupp.single .nil 1) ≠ Finsupp.single .nil 1 := by
  refine ⟨quantumDiff_of_elementaryTree, of_oneTwoLoopOneIrreg_ne_zero, regularDiff_comp_self ℂ,
    regularDiff_treeReg_mul_oneLoopReg, regularDiff_oneLoopReg_mul_treeReg,
    ⟨Submodule.Quotient.mk (treeMulOneLoopCycle ℂ), cohomologyClass_treeMulOneLoop_ne_zero,
      topRecCohomologyTwoOneEquiv_mk_treeMulOneLoop⟩,
    finrank_topRecCohomology_two_one_field ℂ, simplicialHomotopy_single_nil_ne ℂ⟩

end ComplexWitness

end Papers.arxiv_2109_09680
