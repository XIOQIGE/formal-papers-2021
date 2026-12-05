module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Papers.arxiv_2109_12993.Defs
public import Papers.arxiv_2109_12993.DegreeRealizations
public import Papers.arxiv_2109_12993.MaxSumDP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_12993.ForestCaterpillar
import Papers.arxiv_2109_12993.IntegerProgram

/-!
# Forest, Tree, and Caterpillar Integer Programming Feasibility (Theorem 21)

Formalization of the gate-free integer programming feasibility characterizations for forest,
tree, and caterpillar `(D, F)` realizations (Section 4, Theorem 21, `main.tex:657-700`) of
Uroš Čibej, Aaron Li, István Miklós, Sohaib Nasir, and Varun Srikanth, *Constructing bounded
degree graphs with prescribed degree and neighbor degree sequences* (`arXiv:2109.12993`,
`main.tex`).

## Main declarations

- **IP variable type**: `TreeIPVar`, `treeIPVarEquiv`, `card_treeIPVar`, `sum_treeIPVar`.
- **Gate-free IP formulations**: `forestIP`, `treeIP`, `caterpillarIP`, together with bounded-size
  constraint-count theorems (`forestIP_constraints_length`, `treeIP_constraints_length`,
  `caterpillarIP_constraints_length`) and explicit constraint characterizations
  (`forestIP_satisfiedBy_iff`, `treeIP_satisfiedBy_iff`, `caterpillarIP_satisfiedBy_iff`).
- **Main equivalence theorems (`Theorem 21`)**: `isForestDFRealizable_iff_forestIP`,
  `isForestDFRealizable_iff_forestIP_of_fintype`, `isForestDFRealizable_iff_forestIP_sup`,
  `isTreeDFRealizable_iff_treeIP`, `isTreeDFRealizable_iff_treeIP_of_fintype`,
  `isTreeDFRealizable_iff_treeIP_sup`, `isCaterpillarDFRealizable_iff_caterpillarIP`,
  `isCaterpillarDFRealizable_iff_caterpillarIP_of_fintype`,
  `isCaterpillarDFRealizable_iff_caterpillarIP_sup`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`, Section 4):
- Theorem 21 (`main.tex:659-700`), equations `eq:t-forced-bipartite` (`main.tex:667`) and
  `eq:t-parity` (`main.tex:672`), multichromatic forest inequalities (`main.tex:675-689`), and
  caterpillar forbidden-stub equations (`main.tex:693-696`): `TreeIPVar`, `forestIP`, `treeIP`,
  `caterpillarIP`, `isForestDFRealizable_iff_forestIP`, `isTreeDFRealizable_iff_treeIP`,
  `isCaterpillarDFRealizable_iff_caterpillarIP`, and their `_of_fintype`/`_sup` corollaries.

## Formalization Notes

- **Positive-degree and nonempty-vertex assumptions (`main.tex:659-697`)**: since
  `BoundedPartition Δ` restricts to positive-degree partitions (`h(λ) ≥ 1`, `main.tex:207`), the
  IP equivalences make `∀ v, 1 ≤ D v` and `∀ v, D v ≤ Δ` explicit (and `1 ≤ n` /
  `1 ≤ Fintype.card V` for trees and caterpillars, since trees require a nonempty vertex set).
- **Missing tree degree-sum equation (`main.tex:660-691`)**: the inequality system in
  `main.tex:661-691` characterizes forest `(D, F)` realizations rather than connected trees;
  `treeIP` adjoins the linear degree-sum equation `∑_λ h(λ) x_λ = 2n - 2`.
- **Inactive/empty color subsets & unordered pairs (`main.tex:675-689`)**: when `supp(D_I) = ∅`
  (e.g. `I = ∅` or an unused color subset), the unguarded RHS `2 * supp(D_I) - 2` evaluates to
  `-2` (`0 ≤ -2`), and writing `(h(λ), j) ∈ I` for an ordered pair omits `h(λ) = j`; `forestIP`
  uses unordered `s(h(λ), j) ∈ I` and a binary activity indicator `b_I ∈ {0, 1}` with
  `supp(D_I) ≤ n * (1 - b_I)` and `+ 2 * b_I`.
- **Reversed caterpillar inequality (`main.tex:693-696`)**: `main.tex:696` prints
  `∑_{j > 1} N(λ, j) ≤ 2` instead of `∑_{j > 1} N(λ, j) > 2`; `caterpillarIP` sets `x_λ = 0`
  when `1 < h(λ)` and `2 < ∑_{j = 2}^Δ N(λ, j)`.
-/

public section

namespace Papers.arxiv_2109_12993

open scoped Graph Sym2

universe u

/-! ### 1. Variable Index Type `TreeIPVar` and Cardinality Bound -/

section Variables

/-- Variable index type for the forest, tree, and caterpillar integer programs with degree
bound `Δ`: stub-star partition counts `x_λ`, monochromatic parity variables `p_i`, and binary
activity indicators `b_I` for color subsets `I ⊆ colorSet Δ`. -/
inductive TreeIPVar (Δ : ℕ) : Type where
  | part : BoundedPartition Δ → TreeIPVar Δ
  | parity : Fin Δ → TreeIPVar Δ
  | colorSub : (I : Finset (Sym2 ℕ)) → I ⊆ colorSet Δ → TreeIPVar Δ
  deriving DecidableEq

private def varElim {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α) (f₂ : Fin Δ → α)
    (f₃ : ∀ I : Finset (Sym2 ℕ), I ⊆ colorSet Δ → α) : TreeIPVar Δ → α
  | .part p => f₁ p
  | .parity i => f₂ i
  | .colorSub I hI => f₃ I hI

@[simp] private lemma varElim_part {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ : ∀ I : Finset (Sym2 ℕ), I ⊆ colorSet Δ → α)
    (p : BoundedPartition Δ) : varElim f₁ f₂ f₃ (.part p) = f₁ p := rfl

@[simp] private lemma varElim_parity {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ : ∀ I : Finset (Sym2 ℕ), I ⊆ colorSet Δ → α) (i : Fin Δ) :
    varElim f₁ f₂ f₃ (.parity i) = f₂ i := rfl

@[simp] private lemma varElim_colorSub {Δ : ℕ} {α : Type*} (f₁ : BoundedPartition Δ → α)
    (f₂ : Fin Δ → α) (f₃ : ∀ I : Finset (Sym2 ℕ), I ⊆ colorSet Δ → α)
    (I : Finset (Sym2 ℕ)) (hI : I ⊆ colorSet Δ) :
    varElim f₁ f₂ f₃ (.colorSub I hI) = f₃ I hI := rfl

/-- Canonical equivalence decomposing `TreeIPVar Δ` into partition, parity, and color-subset
variables. -/
def treeIPVarEquiv (Δ : ℕ) :
    TreeIPVar Δ ≃ BoundedPartition Δ ⊕ Fin Δ ⊕ { I : Finset (Sym2 ℕ) // I ∈ (colorSet Δ).powerset }
    where
  toFun
    | .part p => Sum.inl p
    | .parity i => Sum.inr (Sum.inl i)
    | .colorSub I hI => Sum.inr (Sum.inr ⟨I, Finset.mem_powerset.mpr hI⟩)
  invFun
    | Sum.inl p => .part p
    | Sum.inr (Sum.inl i) => .parity i
    | Sum.inr (Sum.inr I) => .colorSub I.1 (Finset.mem_powerset.mp I.2)
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with p | i | ⟨I, hI⟩ <;> rfl

/-- Explicit `Fintype` instance on `TreeIPVar Δ`. -/
instance instFintypeTreeIPVar (Δ : ℕ) : Fintype (TreeIPVar Δ) :=
  Fintype.ofEquiv _ (treeIPVarEquiv Δ).symm

/-- The total number of IP variables in `TreeIPVar Δ` depends only on `Δ`. -/
theorem card_treeIPVar (Δ : ℕ) :
    Fintype.card (TreeIPVar Δ) =
      (boundedPartitionFinset Δ).card + Δ + 2 ^ (colorSet Δ).card := by
  rw [Fintype.card_congr (treeIPVarEquiv Δ), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_coe, Finset.card_powerset, add_assoc]
  have h1 : Fintype.card (BoundedPartition Δ) = (boundedPartitionFinset Δ).card := by
    rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext s
    simp [mem_boundedPartitionFinset_iff]
  rw [h1]

/-- Decomposition of a sum over `TreeIPVar Δ` into partition, parity, and color-subset sums. -/
theorem sum_treeIPVar {Δ : ℕ} {M : Type*} [AddCommMonoid M] (f : TreeIPVar Δ → M) :
    (∑ v : TreeIPVar Δ, f v) =
      (∑ p : BoundedPartition Δ, f (.part p)) +
        (∑ i : Fin Δ, f (.parity i)) +
        ∑ I ∈ (colorSet Δ).powerset.attach, f (.colorSub I.1 (Finset.mem_powerset.mp I.2)) := by
  rw [← Equiv.sum_comp (treeIPVarEquiv Δ).symm f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← add_assoc]
  congr 1

end Variables

/-! ### 2. Gate-Free Forest, Tree, and Caterpillar IP Feasibility Problems -/

section IPDefinitions

private def eqConstraints {Var : Type*} (e₁ e₂ : AffineExpr Var) :
    List (LinearInequality Var) :=
  [e₁.leConstraint e₂, e₂.leConstraint e₁]

@[simp] private lemma length_eqConstraints {Var : Type*} (e₁ e₂ : AffineExpr Var) :
    (eqConstraints e₁ e₂).length = 2 := rfl

@[simp] private lemma forall_mem_eqConstraints_iff {Var : Type*} [Fintype Var]
    (e₁ e₂ : AffineExpr Var) (x : Var → ℤ) :
    (∀ c ∈ eqConstraints e₁ e₂, c.SatisfiedBy x) ↔ e₁.eval x = e₂.eval x := by
  simp only [eqConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineExpr.satisfiedBy_leConstraint]
  omega

private def sumPartExpr (Δ : ℕ) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_sumPartExpr {Δ : ℕ} (x : TreeIPVar Δ → ℤ) :
    (sumPartExpr Δ).eval x = ∑ p : BoundedPartition Δ, x (.part p) := by
  simp [sumPartExpr, sum_treeIPVar]

private def dfBucketExpr (Δ d f : ℕ) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = d ∧ p.1.labelSum = f then 1 else 0)
    (fun _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_dfBucketExpr {Δ d f : ℕ} (x : TreeIPVar Δ → ℤ) :
    (dfBucketExpr Δ d f).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = d ∧ p.1.labelSum = f, x (.part p) := by
  simp [dfBucketExpr, sum_treeIPVar, Finset.sum_filter]

private def colorHalfDegExpr (Δ i j : ℕ) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun p ↦ if p.1.degree = i then (p.1.count j : ℤ) else 0)
    (fun _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_colorHalfDegExpr {Δ i j : ℕ} (x : TreeIPVar Δ → ℤ) :
    (colorHalfDegExpr Δ i j).eval x =
      ∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count j : ℤ) * x (.part p) := by
  simp [colorHalfDegExpr, sum_treeIPVar, Finset.sum_filter, ite_mul]

private def twoParityExpr (Δ : ℕ) (i : Fin Δ) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun _ ↦ 0) (fun j ↦ if j = i then 2 else 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_twoParityExpr {Δ : ℕ} (i : Fin Δ) (x : TreeIPVar Δ → ℤ) :
    (twoParityExpr Δ i).eval x = 2 * x (.parity i) := by
  simp [twoParityExpr, sum_treeIPVar, ite_mul]

private def supportCountExpr (Δ : ℕ) (I : Finset (Sym2 ℕ)) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun p ↦ (min 1 (multiChromaticDeg I p.1) : ℤ))
    (fun _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_supportCountExpr {Δ : ℕ} (I : Finset (Sym2 ℕ)) (x : TreeIPVar Δ → ℤ) :
    (supportCountExpr Δ I).eval x =
      ∑ p : BoundedPartition Δ, (min 1 (multiChromaticDeg I p.1) : ℤ) * x (.part p) := by
  simp [supportCountExpr, sum_treeIPVar]

private def inactiveGuardRhsExpr {Δ : ℕ} (n : ℕ) (I : Finset (Sym2 ℕ)) (_ : I ⊆ colorSet Δ) :
    AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun _ ↦ 0) (fun _ ↦ 0) (fun J _ ↦ if J = I then -(n : ℤ) else 0), (n : ℤ)⟩

@[simp] private lemma eval_inactiveGuardRhsExpr {Δ : ℕ} (n : ℕ) (I : Finset (Sym2 ℕ))
    (hI : I ⊆ colorSet Δ) (x : TreeIPVar Δ → ℤ) :
    (inactiveGuardRhsExpr n I hI).eval x = (n : ℤ) * (1 - x (.colorSub I hI)) := by
  let target : { J : Finset (Sym2 ℕ) // J ∈ (colorSet Δ).powerset } :=
    ⟨I, Finset.mem_powerset.mpr hI⟩
  have hmem : target ∈ (colorSet Δ).powerset.attach := Finset.mem_attach _ _
  simp only [AffineExpr.eval_mk, inactiveGuardRhsExpr, sum_treeIPVar, varElim_part,
    varElim_parity, varElim_colorSub, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single target]
  · simp [target]; ring
  · intro J _ hne
    have hJ : J.1 ≠ I := fun h ↦ hne (Subtype.ext h)
    simp [hJ]
  · intro hnot; exact absurd hmem hnot

private def forestEdgeBoundCoeff (Δ : ℕ) (I : Finset (Sym2 ℕ)) (p : BoundedPartition Δ) : ℤ :=
  (∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
    ((if p.1.degree = q.1 then (p.1.count q.2 : ℤ) else 0) +
     (if p.1.degree = q.2 then (p.1.count q.1 : ℤ) else 0))) +
  ∑ i ∈ (Finset.Icc 1 Δ).filter (fun i ↦ s(i, i) ∈ I),
    if p.1.degree = i then (p.1.count i : ℤ) else 0

private def forestEdgeBoundLhsExpr (Δ : ℕ) (I : Finset (Sym2 ℕ)) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (forestEdgeBoundCoeff Δ I) (fun _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_forestEdgeBoundLhsExpr {Δ : ℕ} (I : Finset (Sym2 ℕ))
    (x : TreeIPVar Δ → ℤ) :
    (forestEdgeBoundLhsExpr Δ I).eval x =
      (∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
        ((∑ p : BoundedPartition Δ with p.1.degree = q.1, (p.1.count q.2 : ℤ) * x (.part p)) +
         (∑ p : BoundedPartition Δ with p.1.degree = q.2, (p.1.count q.1 : ℤ) * x (.part p)))) +
      ∑ i ∈ (Finset.Icc 1 Δ).filter (fun i ↦ s(i, i) ∈ I),
        ∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count i : ℤ) * x (.part p) := by
  simp only [AffineExpr.eval_mk, forestEdgeBoundLhsExpr, sum_treeIPVar, varElim_part,
    varElim_parity, varElim_colorSub, zero_mul, Finset.sum_const_zero, add_zero,
    forestEdgeBoundCoeff, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_filter]
      simp_rw [ite_mul, zero_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_filter]
      simp_rw [ite_mul, zero_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    simp_rw [ite_mul, zero_mul]

private def forestEdgeBoundRhsExpr (Δ : ℕ) (I : Finset (Sym2 ℕ)) (_ : I ⊆ colorSet Δ) :
    AffineExpr (TreeIPVar Δ) :=
  ⟨varElim
      (fun p ↦ 2 * (min 1 (∑ j ∈ (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I),
        p.1.count j) : ℤ))
      (fun _ ↦ 0)
      (fun J _ ↦ if J = I then 2 else 0),
    -2⟩

@[simp] private lemma eval_forestEdgeBoundRhsExpr {Δ : ℕ} (I : Finset (Sym2 ℕ))
    (hI : I ⊆ colorSet Δ) (x : TreeIPVar Δ → ℤ) :
    (forestEdgeBoundRhsExpr Δ I hI).eval x =
      2 * (∑ p : BoundedPartition Δ,
        (min 1 (∑ j ∈ (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I),
          p.1.count j) : ℤ) * x (.part p)) - 2 + 2 * x (.colorSub I hI) := by
  let target : { J : Finset (Sym2 ℕ) // J ∈ (colorSet Δ).powerset } :=
    ⟨I, Finset.mem_powerset.mpr hI⟩
  have hmem : target ∈ (colorSet Δ).powerset.attach := Finset.mem_attach _ _
  simp only [AffineExpr.eval_mk, forestEdgeBoundRhsExpr, sum_treeIPVar, varElim_part,
    varElim_parity, varElim_colorSub, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single target]
  · simp only [target, ↓reduceIte]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  · intro J _ hne
    have hJ : J.1 ≠ I := fun h ↦ hne (Subtype.ext h)
    simp [hJ]
  · intro hnot; exact absurd hmem hnot

private def degreeSumExpr (Δ : ℕ) : AffineExpr (TreeIPVar Δ) :=
  ⟨varElim (fun p ↦ (p.1.degree : ℤ)) (fun _ ↦ 0) (fun _ _ ↦ 0), 0⟩

@[simp] private lemma eval_degreeSumExpr {Δ : ℕ} (x : TreeIPVar Δ → ℤ) :
    (degreeSumExpr Δ).eval x = ∑ p : BoundedPartition Δ, (p.1.degree : ℤ) * x (.part p) := by
  simp [degreeSumExpr, sum_treeIPVar]

private noncomputable def strictColorPairsList (Δ : ℕ) : List (ℕ × ℕ) :=
  ((Finset.Icc 1 Δ ×ˢ Finset.Icc 1 Δ).filter fun p ↦ p.1 < p.2).toList

/-- Gate-free integer programming feasibility problem for forest `(D, F)` realizations with
maximum degree bound `Δ` (`main.tex:660-691`, repaired with unordered `s(h(λ), j) ∈ I` and
binary activity indicators `b_I` for inactive color subsets). -/
noncomputable def forestIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ) :
    IPFeasibilityProblem (TreeIPVar Δ) where
  constraints :=
    ((Finset.univ : Finset (BoundedPartition Δ)).toList.map fun p ↦
      (AffineExpr.ofConst (TreeIPVar Δ) 0).leConstraint (AffineExpr.ofVar (.part p))) ++
    eqConstraints (sumPartExpr Δ) (AffineExpr.ofConst (TreeIPVar Δ) (n : ℤ)) ++
    ((Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ)).toList.flatMap fun df ↦
      eqConstraints (dfBucketExpr Δ df.1 df.2)
        (AffineExpr.ofConst (TreeIPVar Δ) (dfPairCount D F df.1 df.2 : ℤ))) ++
    ((strictColorPairsList Δ).flatMap fun ij ↦
      eqConstraints (colorHalfDegExpr Δ ij.1 ij.2) (colorHalfDegExpr Δ ij.2 ij.1)) ++
    ((Finset.univ : Finset (Fin Δ)).toList.flatMap fun i ↦
      eqConstraints (colorHalfDegExpr Δ (i.1 + 1) (i.1 + 1)) (twoParityExpr Δ i)) ++
    ((colorSet Δ).powerset.attach.toList.flatMap
      fun (I : { J : Finset (Sym2 ℕ) // J ∈ (colorSet Δ).powerset }) ↦
        let hI : I.1 ⊆ colorSet Δ := Finset.mem_powerset.mp I.2
        [ (AffineExpr.ofConst (TreeIPVar Δ) 0).leConstraint (AffineExpr.ofVar (.colorSub I.1 hI)),
          (AffineExpr.ofVar (.colorSub I.1 hI)).leConstraint (AffineExpr.ofConst (TreeIPVar Δ) 1),
          (supportCountExpr Δ I.1).leConstraint (inactiveGuardRhsExpr n I.1 hI),
          (forestEdgeBoundLhsExpr Δ I.1).leConstraint (forestEdgeBoundRhsExpr Δ I.1 hI) ])

/-- Gate-free integer programming feasibility problem for tree `(D, F)` realizations with
maximum degree bound `Δ` (`main.tex:659-691`, adjoining `∑_λ h(λ) x_λ = 2n - 2`). -/
noncomputable def treeIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ) :
    IPFeasibilityProblem (TreeIPVar Δ) where
  constraints :=
    (forestIP D F Δ).constraints ++
    eqConstraints (degreeSumExpr Δ) (AffineExpr.ofConst (TreeIPVar Δ) (2 * (n : ℤ) - 2))

/-- Gate-free integer programming feasibility problem for caterpillar `(D, F)` realizations
with maximum degree bound `Δ` (`main.tex:692-696`, setting `x_λ = 0` when
`1 < h(λ)` and `2 < ∑_{j = 2}^Δ N(λ, j)`). -/
noncomputable def caterpillarIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ) :
    IPFeasibilityProblem (TreeIPVar Δ) where
  constraints :=
    (treeIP D F Δ).constraints ++
    (((Finset.univ : Finset (BoundedPartition Δ)).filter fun p ↦
        1 < p.1.degree ∧ 2 < ∑ j ∈ Finset.Icc 2 Δ, p.1.count j).toList.flatMap fun p ↦
      eqConstraints (AffineExpr.ofVar (.part p)) (AffineExpr.ofConst (TreeIPVar Δ) 0))

/-- The number of linear constraints in `forestIP D F Δ` depends only on `Δ`. -/
theorem forestIP_constraints_length {n₁ n₂ : ℕ} (D₁ F₁ : Fin n₁ → ℕ) (D₂ F₂ : Fin n₂ → ℕ)
    (Δ : ℕ) :
    (forestIP D₁ F₁ Δ).constraints.length = (forestIP D₂ F₂ Δ).constraints.length := by
  simp only [forestIP, List.length_append, List.length_map, List.length_flatMap,
    length_eqConstraints, List.length_cons, List.length_nil]

/-- The number of linear constraints in `treeIP D F Δ` depends only on `Δ`. -/
theorem treeIP_constraints_length {n₁ n₂ : ℕ} (D₁ F₁ : Fin n₁ → ℕ) (D₂ F₂ : Fin n₂ → ℕ)
    (Δ : ℕ) :
    (treeIP D₁ F₁ Δ).constraints.length = (treeIP D₂ F₂ Δ).constraints.length := by
  simp only [treeIP, List.length_append, length_eqConstraints,
    forestIP_constraints_length D₁ F₁ D₂ F₂ Δ]

/-- The number of linear constraints in `caterpillarIP D F Δ` depends only on `Δ`. -/
theorem caterpillarIP_constraints_length {n₁ n₂ : ℕ} (D₁ F₁ : Fin n₁ → ℕ) (D₂ F₂ : Fin n₂ → ℕ)
    (Δ : ℕ) :
    (caterpillarIP D₁ F₁ Δ).constraints.length =
      (caterpillarIP D₂ F₂ Δ).constraints.length := by
  simp only [caterpillarIP, List.length_append, treeIP_constraints_length D₁ F₁ D₂ F₂ Δ]

/-- Explicit characterization of assignments `x : TreeIPVar Δ → ℤ` satisfying `forestIP D F Δ`. -/
theorem forestIP_satisfiedBy_iff {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ) (x : TreeIPVar Δ → ℤ) :
    (forestIP D F Δ).SatisfiedBy x ↔
      (∀ p : BoundedPartition Δ, 0 ≤ x (.part p)) ∧
      (∑ p : BoundedPartition Δ, x (.part p)) = n ∧
      (∀ df ∈ Finset.Icc 1 Δ ×ˢ Finset.Icc 1 (Δ * Δ),
        (∑ p : BoundedPartition Δ with p.1.degree = df.1 ∧ p.1.labelSum = df.2, x (.part p)) =
          dfPairCount D F df.1 df.2) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
        (∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count j : ℤ) * x (.part p)) =
          ∑ p : BoundedPartition Δ with p.1.degree = j, (p.1.count i : ℤ) * x (.part p)) ∧
      (∀ i : Fin Δ,
        (∑ p : BoundedPartition Δ with p.1.degree = i.1 + 1,
          (p.1.count (i.1 + 1) : ℤ) * x (.part p)) = 2 * x (.parity i)) ∧
      (∀ (I : Finset (Sym2 ℕ)) (hI : I ⊆ colorSet Δ),
        0 ≤ x (.colorSub I hI) ∧ x (.colorSub I hI) ≤ 1 ∧
        (∑ p : BoundedPartition Δ, (min 1 (multiChromaticDeg I p.1) : ℤ) * x (.part p)) ≤
          (n : ℤ) * (1 - x (.colorSub I hI)) ∧
        ((∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
            ((∑ p : BoundedPartition Δ with p.1.degree = q.1, (p.1.count q.2 : ℤ) * x (.part p)) +
             (∑ p : BoundedPartition Δ with p.1.degree = q.2,
               (p.1.count q.1 : ℤ) * x (.part p)))) +
          ∑ i ∈ (Finset.Icc 1 Δ).filter (fun i ↦ s(i, i) ∈ I),
            ∑ p : BoundedPartition Δ with p.1.degree = i, (p.1.count i : ℤ) * x (.part p)) ≤
          2 * (∑ p : BoundedPartition Δ,
            (min 1 (∑ j ∈ (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I),
              p.1.count j) : ℤ) * x (.part p)) - 2 + 2 * x (.colorSub I hI)) := by
  simp only [IPFeasibilityProblem.satisfiedBy_iff, forestIP, List.mem_append, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, List.mem_flatMap, Finset.mem_attach,
    strictColorPairsList, Finset.mem_filter, Finset.mem_product, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      have hc := hall _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))))
      simpa using hc
    · have hc := (forall_mem_eqConstraints_iff (sumPartExpr Δ)
        (AffineExpr.ofConst (TreeIPVar Δ) (n : ℤ)) x).mp
        fun c hc ↦ hall c (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      simpa using hc
    · intro df hdf
      have hc := (forall_mem_eqConstraints_iff (dfBucketExpr Δ df.1 df.2)
        (AffineExpr.ofConst (TreeIPVar Δ) (dfPairCount D F df.1 df.2 : ℤ)) x).mp
        fun c hc ↦ hall c (Or.inl (Or.inl (Or.inl (Or.inr ⟨df, hdf, hc⟩))))
      simpa using hc
    · intro i hi j hj hij
      have hc := (forall_mem_eqConstraints_iff (colorHalfDegExpr Δ i j)
        (colorHalfDegExpr Δ j i) x).mp
        fun c hc ↦ hall c (Or.inl (Or.inl (Or.inr ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, hc⟩)))
      simpa using hc
    · intro i
      have hc := (forall_mem_eqConstraints_iff (colorHalfDegExpr Δ (i.1 + 1) (i.1 + 1))
        (twoParityExpr Δ i) x).mp
        fun c hc ↦ hall c (Or.inl (Or.inr ⟨i, hc⟩))
      simpa using hc
    · intro I hI
      let I' : { J : Finset (Sym2 ℕ) // J ∈ (colorSet Δ).powerset } :=
        ⟨I, Finset.mem_powerset.mpr hI⟩
      have h0 := hall _ (Or.inr ⟨I', Or.inl rfl⟩)
      have h1 := hall _ (Or.inr ⟨I', Or.inr (Or.inl rfl)⟩)
      have h2 := hall _ (Or.inr ⟨I', Or.inr (Or.inr (Or.inl rfl))⟩)
      have h3 := hall _ (Or.inr ⟨I', Or.inr (Or.inr (Or.inr rfl))⟩)
      simp only [AffineExpr.satisfiedBy_leConstraint, AffineExpr.eval_ofConst,
        AffineExpr.eval_ofVar, eval_supportCountExpr, eval_inactiveGuardRhsExpr,
        eval_forestEdgeBoundLhsExpr, eval_forestEdgeBoundRhsExpr] at h0 h1 h2 h3
      exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨hnonneg, htot, hbox, hbip, hpar, hcol⟩ c hc
    rcases hc with ((((⟨p, rfl⟩ | hc) | ⟨df, hdf, hc⟩) | ⟨ij, hij, hc⟩) | ⟨i, hc⟩) |
        ⟨⟨I, hI⟩, hc⟩
    · simpa using hnonneg p
    · exact (forall_mem_eqConstraints_iff _ _ x).mpr (by simpa using htot) c hc
    · exact (forall_mem_eqConstraints_iff _ _ x).mpr (by simpa using hbox df hdf) c hc
    · exact (forall_mem_eqConstraints_iff _ _ x).mpr
        (by simpa using hbip ij.1 hij.1.1 ij.2 hij.1.2 hij.2) c hc
    · exact (forall_mem_eqConstraints_iff _ _ x).mpr (by simpa using hpar i) c hc
    · obtain ⟨h0, h1, h2, h3⟩ := hcol I (Finset.mem_powerset.mp hI)
      rcases hc with rfl | rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · simpa [AffineExpr.satisfiedBy_leConstraint] using h2
      · simpa [AffineExpr.satisfiedBy_leConstraint] using h3

/-- Explicit characterization of assignments `x : TreeIPVar Δ → ℤ` satisfying `treeIP D F Δ`. -/
theorem treeIP_satisfiedBy_iff {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ) (x : TreeIPVar Δ → ℤ) :
    (treeIP D F Δ).SatisfiedBy x ↔
      (forestIP D F Δ).SatisfiedBy x ∧
      (∑ p : BoundedPartition Δ, (p.1.degree : ℤ) * x (.part p)) = 2 * (n : ℤ) - 2 := by
  simp only [IPFeasibilityProblem.satisfiedBy_iff, treeIP, List.mem_append]
  constructor
  · intro hall
    refine ⟨fun c hc ↦ hall c (Or.inl hc), ?_⟩
    have hc := (forall_mem_eqConstraints_iff (degreeSumExpr Δ)
      (AffineExpr.ofConst (TreeIPVar Δ) (2 * (n : ℤ) - 2)) x).mp
      fun c hc ↦ hall c (Or.inr hc)
    simpa using hc
  · rintro ⟨hfor, hdeg⟩ c (hc | hc)
    · exact hfor c hc
    · exact (forall_mem_eqConstraints_iff _ _ x).mpr (by simpa using hdeg) c hc

/-- Explicit characterization of assignments `x : TreeIPVar Δ → ℤ` satisfying
`caterpillarIP D F Δ`. -/
theorem caterpillarIP_satisfiedBy_iff {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ) (x : TreeIPVar Δ → ℤ) :
    (caterpillarIP D F Δ).SatisfiedBy x ↔
      (treeIP D F Δ).SatisfiedBy x ∧
      ∀ p : BoundedPartition Δ, 1 < p.1.degree →
        2 < (∑ j ∈ Finset.Icc 2 Δ, p.1.count j) → x (.part p) = 0 := by
  simp only [IPFeasibilityProblem.satisfiedBy_iff, caterpillarIP, List.mem_append,
    List.mem_flatMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    refine ⟨fun c hc ↦ hall c (Or.inl hc), fun p hd hcnt ↦ ?_⟩
    have heq := (forall_mem_eqConstraints_iff (AffineExpr.ofVar (.part p))
      (AffineExpr.ofConst (TreeIPVar Δ) 0) x).mp fun c hc ↦ hall c (Or.inr ⟨p, ⟨hd, hcnt⟩, hc⟩)
    simpa using heq
  · rintro ⟨htree, hcat⟩ c (hc | ⟨p, ⟨hd, hcnt⟩, hc⟩)
    · exact htree c hc
    · exact (forall_mem_eqConstraints_iff _ _ x).mpr (by simpa using hcat p hd hcnt) c hc

end IPDefinitions

/-! ### 3. Forest, Tree, and Caterpillar `(D, F)` IP Equivalences (`Theorem 21`) -/

section Equivalence

private lemma ncard_neighborSet_comap {A B : Type*} (φ : A ≃ B)
    (G : SimpleGraph B) (a : A) :
    ((G.comap φ).neighborSet a).ncard = (G.neighborSet (φ a)).ncard := by
  have hset : (G.comap φ).neighborSet a = φ.symm '' G.neighborSet (φ a) := by
    ext x; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
    exact ⟨fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [hset, Set.ncard_image_of_injective _ φ.symm.injective]

private lemma simpleStubLabels_comap {A B : Type*} [Fintype A] [Fintype B]
    (φ : A ≃ B) (G : SimpleGraph B) (a : A) :
    simpleStubLabels (G.comap φ) a = simpleStubLabels G (φ a) := by
  classical
  have hfin : (Set.toFinite ((G.comap φ).neighborSet a)).toFinset =
      (Set.toFinite (G.neighborSet (φ a))).toFinset.map φ.symm.toEmbedding := by
    ext x; simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [simpleStubLabels_def, simpleStubLabels_def, hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ ↦ by
    simpa [Function.comp_def] using ncard_neighborSet_comap φ G (φ.symm w)

private lemma isSimpleDFRealization_comap {A B : Type*} [Fintype A] [Fintype B]
    (φ : A ≃ B) {G : SimpleGraph B} {D F : B → ℕ} (hG : IsSimpleDFRealization G D F) :
    IsSimpleDFRealization (G.comap φ) (D ∘ φ) (F ∘ φ) := by
  rw [isSimpleDFRealization_iff] at hG ⊢
  refine ⟨fun a ↦ (ncard_neighborSet_comap φ G a).trans (hG.1 (φ a)), fun a ↦ ?_⟩
  rw [← sum_simpleStubLabels, simpleStubLabels_comap φ G a, sum_simpleStubLabels,
    Function.comp_apply, hG.2 (φ a)]

private lemma exists_graph_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ)
    (PV : SimpleGraph V → Prop) (PFin : SimpleGraph (Fin (Fintype.card V)) → Prop)
    (hP : ∀ G : SimpleGraph V, PFin (G.comap (Fintype.equivFin V).symm) ↔ PV G) :
    (∃ G : SimpleGraph V, PV G ∧ IsSimpleDFRealization G D F) ↔
      ∃ G₀ : SimpleGraph (Fin (Fintype.card V)), PFin G₀ ∧
        IsSimpleDFRealization G₀ (D ∘ (Fintype.equivFin V).symm)
          (F ∘ (Fintype.equivFin V).symm) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  constructor
  · rintro ⟨G, hPG, hG⟩
    exact ⟨G.comap e, (hP G).mpr hPG, isSimpleDFRealization_comap e hG⟩
  · rintro ⟨G₀, hPG₀, hG₀⟩
    have hcomp : (G₀.comap e.symm).comap e = G₀ := by ext i j; simp [e]
    refine ⟨G₀.comap e.symm, (hP _).mp (hcomp.symm ▸ hPG₀), ?_⟩
    simpa [e, Function.comp_def] using isSimpleDFRealization_comap e.symm hG₀

private lemma isForestDFRealizable_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsForestDFRealizable D F ↔
      IsForestDFRealizable (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) := by
  rw [isForestDFRealizable_iff, isForestDFRealizable_iff]
  exact exists_graph_iff_fin D F SimpleGraph.IsAcyclic SimpleGraph.IsAcyclic fun G ↦
    ⟨fun h ↦ by
      have h' := h.of_comap (Fintype.equivFin V).toEmbedding
      have hcomp :
          (G.comap (Fintype.equivFin V).symm).comap (Fintype.equivFin V).toEmbedding = G := by
        ext i j; simp
      rwa [hcomp] at h',
    fun h ↦ h.of_comap (Fintype.equivFin V).symm.toEmbedding⟩

private lemma isTreeDFRealizable_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsTreeDFRealizable D F ↔
      IsTreeDFRealizable (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) := by
  rw [isTreeDFRealizable_iff, isTreeDFRealizable_iff]
  exact exists_graph_iff_fin D F SimpleGraph.IsTree SimpleGraph.IsTree fun G ↦
    (SimpleGraph.Iso.comap (Fintype.equivFin V).symm G).isTree_iff

private lemma isCaterpillarDFRealizable_iff_fin {V : Type u} [Fintype V] (D F : V → ℕ) :
    IsCaterpillarDFRealizable D F ↔
      IsCaterpillarDFRealizable (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) := by
  rw [isCaterpillarDFRealizable_iff, isCaterpillarDFRealizable_iff]
  exact exists_graph_iff_fin D F SimpleGraph.IsCaterpillar SimpleGraph.IsCaterpillar fun G ↦
    (SimpleGraph.Iso.comap (Fintype.equivFin V).symm G).isCaterpillar_iff

private lemma multiChromaticDeg_eq_sum_filter_count {Δ : ℕ} {I : Finset (Sym2 ℕ)}
    (hI : I ⊆ colorSet Δ) (p : BoundedPartition Δ) :
    multiChromaticDeg I p.1 =
      ∑ j ∈ (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I), p.1.count j := by
  let S₀ := (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I)
  have himg : S₀.image (fun j ↦ s(p.1.degree, j)) ⊆ I := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hj).2
  rw [multiChromaticDeg_def, ← Finset.sum_subset himg]
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun j _ ↦ chromaticDeg_of_degree_eq_left rfl
    · intro j₁ _ j₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1]
  · intro c hcI hnot
    induction c using Sym2.ind with | _ i j =>
    have hcΔ := mk_mem_colorSet_iff.mp (hI hcI)
    rw [Sym2.lift_mk]
    refine chromaticDeg_of_ne_of_ne (fun hi ↦ hnot ?_) (fun hj ↦ hnot ?_)
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hcΔ.2, by rwa [hi]⟩, by rw [hi]⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hcΔ.1, by rwa [hj, Sym2.eq_swap]⟩, by rw [hj, Sym2.eq_swap]⟩

private lemma sum_rhs_filter_min_eq {Δ : ℕ} {I : Finset (Sym2 ℕ)} (hI : I ⊆ colorSet Δ)
    (x : TreeIPVar Δ → ℤ) :
    (∑ p : BoundedPartition Δ,
      (min 1 (∑ j ∈ (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I),
        p.1.count j) : ℤ) * x (.part p)) =
      ∑ p : BoundedPartition Δ, (min 1 (multiChromaticDeg I p.1) : ℤ) * x (.part p) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcast :
      (∑ j ∈ (Finset.Icc 1 Δ).filter (fun j ↦ s(p.1.degree, j) ∈ I), (p.1.count j : ℤ)) =
        (multiChromaticDeg I p.1 : ℤ) := by
    exact_mod_cast (multiChromaticDeg_eq_sum_filter_count hI p).symm
  rw [hcast]

private lemma card_filter_pos_eq_zero_iff {n : ℕ} (f : Fin n → ℕ) :
    (Finset.univ.filter fun v : Fin n ↦ 0 < f v).card = 0 ↔ ∀ v, f v = 0 := by
  simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Nat.pos_iff_ne_zero]

private lemma sum_part_count_eq_filter {n Δ : ℕ} (S : Fin n → StubStar) (i j : ℕ) :
    (∑ p : BoundedPartition Δ with p.1.degree = i,
        (p.1.count j : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i),
          ensembleCount S s * s.count j : ℕ) : ℤ) := by
  rw [sum_subtype_boundedPartition_eq (fun s ↦ s.degree = i)
    (fun s ↦ (s.count j : ℤ) * (ensembleCount S s : ℤ))]
  push_cast
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

private lemma sum_min_multiChromaticDeg_ensembleCount_eq {n Δ : ℕ} (S : Fin n → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (I : Finset (Sym2 ℕ)) :
    (∑ p : BoundedPartition Δ,
        (min 1 (multiChromaticDeg I p.1) : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((Finset.univ.filter fun v : Fin n ↦ 0 < multiChromaticDegSeq I S v).card : ℤ) := by
  have hcast : (∑ p : BoundedPartition Δ,
        (min 1 (multiChromaticDeg I p.1) : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ p : BoundedPartition Δ,
        ensembleCount S p.1 * min 1 (multiChromaticDeg I p.1) : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hcast, Nat.cast_inj,
    ← Finset.sum_subtype (boundedPartitionFinset Δ)
      (fun _ ↦ mem_boundedPartitionFinset_iff)
      (fun s ↦ ensembleCount S s * min 1 (multiChromaticDeg I s)),
    ← sum_comp_ensemble_eq_sum_ensembleCount S hS (fun s ↦ min 1 (multiChromaticDeg I s)),
    Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [multiChromaticDegSeq_apply]
  split_ifs <;> omega

private lemma sum_part_count_ensembleCount_eq {n Δ : ℕ} (S : Fin n → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (i j : ℕ) :
    (∑ p : BoundedPartition Δ with p.1.degree = i,
        (p.1.count j : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ v : Fin n, bipartiteDegLeft i j S v : ℕ) : ℤ) := by
  rw [sum_part_count_eq_filter, Nat.cast_inj, Finset.sum_filter]
  have hmul : (∑ a ∈ boundedPartitionFinset Δ,
      if a.degree = i then ensembleCount S a * a.count j else 0) =
      ∑ a ∈ boundedPartitionFinset Δ,
        ensembleCount S a * (if a.degree = i then a.count j else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  rw [hmul, ← sum_comp_ensemble_eq_sum_ensembleCount S hS
    (fun s ↦ if s.degree = i then s.count j else 0)]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [bipartiteDegLeft_apply]

private lemma chromaticDeg_eq_bipartiteDegLeft_add {n : ℕ} (S : Fin n → StubStar)
    {i j : ℕ} (hij : i ≠ j) (v : Fin n) :
    bipartiteDegLeft i j S v + bipartiteDegLeft j i S v = chromaticDeg i j (S v) := by
  simp only [bipartiteDegLeft_apply, chromaticDeg_def]
  by_cases hvi : (S v).degree = i <;> by_cases hvj : (S v).degree = j <;>
    simp [hvi, hvj, hij, hij.symm]

private lemma sum_orderedColorPairs_filter_chromaticDeg_eq {Δ : ℕ} {I : Finset (Sym2 ℕ)}
    (hI : I ⊆ colorSet Δ) (s : StubStar) :
    ∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I), chromaticDeg q.1 q.2 s =
      multiChromaticDeg I s := by
  have himg : ((orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I)).image
      (fun q ↦ s(q.1, q.2)) = I := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
    refine ⟨fun ⟨_, _, ⟨_, hc⟩, heq⟩ ↦ heq ▸ hc, fun hc ↦ ?_⟩
    have hcΔ : c ∈ (orderedColorPairs Δ).image (fun p ↦ s(p.1, p.2)) := by
      rw [image_orderedColorPairs_eq_colorSet]
      exact hI hc
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hcΔ
    exact ⟨a, b, ⟨hab, hc⟩, rfl⟩
  have hinj : (↑((orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I)) : Set (ℕ × ℕ)).InjOn
      (fun q : ℕ × ℕ ↦ s(q.1, q.2)) := fun q₁ hq₁ q₂ hq₂ heq ↦
    injOn_orderedColorPairs Δ (Finset.mem_coe.mpr (Finset.mem_filter.mp hq₁).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hq₂).1) heq
  have hsum_img := Finset.sum_image (f := fun c : Sym2 ℕ ↦
      Sym2.lift ⟨chromaticDeg, chromaticDeg_comm⟩ c s) hinj
  simp only [Sym2.lift_mk] at hsum_img
  rw [multiChromaticDeg_def, ← hsum_img, himg]

private lemma sum_multiChromaticDegSeq_eq_split {n Δ : ℕ} (S : Fin n → StubStar)
    {I : Finset (Sym2 ℕ)} (hI : I ⊆ colorSet Δ) :
    (∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
        ((∑ v : Fin n, bipartiteDegLeft q.1 q.2 S v) +
         (∑ v : Fin n, bipartiteDegLeft q.2 q.1 S v))) +
      ∑ i ∈ (Finset.Icc 1 Δ).filter (fun i ↦ s(i, i) ∈ I),
        ∑ v : Fin n, monoDegSeq i S v =
      ∑ v : Fin n, multiChromaticDegSeq I S v := by
  have hoff : (∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
        ((∑ v : Fin n, bipartiteDegLeft q.1 q.2 S v) +
         (∑ v : Fin n, bipartiteDegLeft q.2 q.1 S v))) =
      ∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
        ∑ v : Fin n, chromaticDeg q.1 q.2 (S v) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦
      chromaticDeg_eq_bipartiteDegLeft_add S (Finset.mem_filter.mp hq).2.2 v
  have hdiag : (∑ i ∈ (Finset.Icc 1 Δ).filter (fun i ↦ s(i, i) ∈ I),
        ∑ v : Fin n, monoDegSeq i S v) =
      ∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 = q.2),
        ∑ v : Fin n, chromaticDeg q.1 q.2 (S v) := by
    refine Finset.sum_bij (fun i _ ↦ (i, i)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) (fun q hq ↦ ?_) (fun i _ ↦ ?_)
    · rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr
        ⟨mem_orderedColorPairs_iff.mpr ⟨(Finset.mem_Icc.mp hi.1).1, le_rfl,
          (Finset.mem_Icc.mp hi.1).2⟩, hi.2, rfl⟩
    · rw [Finset.mem_filter] at hq
      have hqp := mem_orderedColorPairs_iff.mp hq.1
      refine ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.1, hqp.2.1.trans hqp.2.2⟩,
        ?_⟩, Prod.ext rfl hq.2.2⟩
      simpa [hq.2.2] using hq.2.1
    · exact Finset.sum_congr rfl fun v _ ↦ by simp [monoDegSeq_apply]
  rw [hoff, hdiag, add_comm]
  have hcomb : (∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 = q.2),
        ∑ v : Fin n, chromaticDeg q.1 q.2 (S v)) +
      ∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
        ∑ v : Fin n, chromaticDeg q.1 q.2 (S v) =
      ∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I),
        ∑ v : Fin n, chromaticDeg q.1 q.2 (S v) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I))
      (fun q ↦ q.1 = q.2) (fun q ↦ ∑ v : Fin n, chromaticDeg q.1 q.2 (S v))
    simpa only [Finset.filter_filter] using hsplit
  rw [hcomb, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [multiChromaticDegSeq_apply]
    exact sum_orderedColorPairs_filter_chromaticDeg_eq hI (S v)

private lemma sum_forestEdgeBound_eq_sum_multiChromaticDegSeq {n Δ : ℕ} (S : Fin n → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) {I : Finset (Sym2 ℕ)} (hI : I ⊆ colorSet Δ) :
    ((∑ q ∈ (orderedColorPairs Δ).filter (fun q ↦ s(q.1, q.2) ∈ I ∧ q.1 ≠ q.2),
        ((∑ p : BoundedPartition Δ with p.1.degree = q.1,
            (p.1.count q.2 : ℤ) * (ensembleCount S p.1 : ℤ)) +
         (∑ p : BoundedPartition Δ with p.1.degree = q.2,
            (p.1.count q.1 : ℤ) * (ensembleCount S p.1 : ℤ)))) +
      ∑ i ∈ (Finset.Icc 1 Δ).filter (fun i ↦ s(i, i) ∈ I),
        ∑ p : BoundedPartition Δ with p.1.degree = i,
          (p.1.count i : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ v : Fin n, multiChromaticDegSeq I S v : ℕ) : ℤ) := by
  simp_rw [sum_part_count_ensembleCount_eq S hS]
  have hmono : ∀ i : ℕ, (∑ v : Fin n, bipartiteDegLeft i i S v) =
      ∑ v : Fin n, monoDegSeq i S v := fun i ↦
    Finset.sum_congr rfl fun v _ ↦ by
      simp [bipartiteDegLeft_apply, monoDegSeq_apply, chromaticDeg_self]
  simp_rw [hmono]
  exact_mod_cast sum_multiChromaticDegSeq_eq_split S hI

private lemma even_sum_multiChromaticDegSeq_of_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) (hcond : EnsembleMultigraphCond Δ S)
    {I : Finset (Sym2 ℕ)} (hI : I ⊆ colorSet Δ) :
    Even (∑ v : Fin n, multiChromaticDegSeq I S v) := by
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v _ ↦ hS v
  obtain ⟨heven, hcross⟩ := (ensembleMultigraphCond_iff_degSeq hsub).mp hcond
  rw [← sum_multiChromaticDegSeq_eq_split S hI]
  refine Even.add (Finset.even_sum _ fun q hq ↦ ?_) (Finset.even_sum _ fun i hi ↦ ?_)
  · rw [Finset.mem_filter] at hq
    have hqp := mem_orderedColorPairs_iff.mp hq.1
    have hc := hcross q.1 (Finset.mem_Icc.mpr ⟨hqp.1, hqp.2.1.trans hqp.2.2⟩)
      q.2 (Finset.mem_Icc.mpr ⟨hqp.1.trans hqp.2.1, hqp.2.2⟩) hq.2.2
    have hrl : (∑ v : Fin n, bipartiteDegRight q.1 q.2 S v) =
        ∑ v : Fin n, bipartiteDegLeft q.2 q.1 S v :=
      Finset.sum_congr rfl fun v _ ↦ by simp [bipartiteDegRight_apply, bipartiteDegLeft_apply]
    rw [← hrl, ← hc]
    exact ⟨∑ v : Fin n, bipartiteDegLeft q.1 q.2 S v, rfl⟩
  · exact heven i (Finset.mem_filter.mp hi).1

private lemma sum_degree_ensembleCount_eq {n Δ : ℕ} (S : Fin n → StubStar)
    (hS : ∀ v, S v ∈ boundedPartitionFinset Δ) :
    (∑ p : BoundedPartition Δ, (p.1.degree : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ v : Fin n, (S v).degree : ℕ) : ℤ) := by
  have hcast : (∑ p : BoundedPartition Δ, (p.1.degree : ℤ) * (ensembleCount S p.1 : ℤ)) =
      ((∑ p : BoundedPartition Δ, ensembleCount S p.1 * p.1.degree : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hcast, Nat.cast_inj,
    ← Finset.sum_subtype (boundedPartitionFinset Δ)
      (fun _ ↦ mem_boundedPartitionFinset_iff) (fun s ↦ ensembleCount S s * s.degree),
    ← sum_comp_ensemble_eq_sum_ensembleCount S hS (fun s ↦ s.degree)]

private lemma exists_forestIP_witness_of_ensemble {n : ℕ} {D F : Fin n → ℕ} {Δ : ℕ}
    {S : Fin n → StubStar} (hS : ∀ v, S v ∈ boundedPartitionFinset Δ)
    (halign : ∀ v, (S v).degree = D v ∧ (S v).labelSum = F v)
    (hens : IsForestEnsembleRealizable S) :
    ∃ x : TreeIPVar Δ → ℤ, (forestIP D F Δ).SatisfiedBy x ∧
      ∀ p : BoundedPartition Δ, x (.part p) = (ensembleCount S p.1 : ℤ) := by
  classical
  have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦
    (mem_boundedPartitionFinset_iff.mp (hS v)).2.1
  have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
    (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
  obtain ⟨hmulti, hfor⟩ := (isForestEnsembleRealizable_iff_cond hdeg_le hlab_le).mp hens
  obtain ⟨heven, hcross⟩ := ensembleMultigraphCond_iff.mp
    ((isMultigraphEnsembleRealizable_iff_cond hdeg_le hlab_le).mp hmulti)
  have hx_eq := (exists_aligned_ensemble_iff_dfEquations D F Δ
    (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr ⟨S, hS, halign, fun _ ↦ rfl⟩
  have hbox := (dfBoundedEquations_iff_forall D F Δ
    (fun p ↦ (ensembleCount S p.1 : ℤ))).mpr hx_eq.2
  have hex_p : ∀ i : Fin Δ, ∃ z : ℤ,
      ((∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = i.1 + 1),
        ensembleCount S s * s.count (i.1 + 1) : ℕ) : ℤ) = 2 * z := fun i ↦ by
    obtain ⟨z, hz⟩ := (even_nat_iff_exists_int_double _).mp
      (heven (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact ⟨z, hz⟩
  let x : TreeIPVar Δ → ℤ
    | .part p => (ensembleCount S p.1 : ℤ)
    | .parity i => Classical.choose (hex_p i)
    | .colorSub I _ =>
        if (Finset.univ.filter fun v : Fin n ↦ 0 < multiChromaticDegSeq I S v).card = 0
        then 1 else 0
  refine ⟨x, ?_, fun _ ↦ rfl⟩
  refine (forestIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_eq.1, by simpa [Fintype.card_fin] using hbox.1,
    fun df hdf ↦ hbox.2 df hdf, fun i hi j hj hij ↦ ?_, fun i ↦ ?_, fun I hI ↦ ?_⟩
  · rw [sum_part_count_eq_filter, sum_part_count_eq_filter, hcross i hi j hj (ne_of_lt hij)]
  · rw [sum_part_count_eq_filter]
    exact Classical.choose_spec (hex_p i)
  · obtain ⟨_, hsum_le⟩ := (SimpleGraph.isForestRealizable_iff_even_and_sum_le _).mp (hfor I hI)
    have hmin_eq := sum_rhs_filter_min_eq hI x
    have hxpart : ∀ p : BoundedPartition Δ, x (.part p) = (ensembleCount S p.1 : ℤ) :=
      fun _ ↦ rfl
    simp_rw [hxpart] at hmin_eq
    rw [hmin_eq, sum_min_multiChromaticDeg_ensembleCount_eq S hS I,
      sum_forestEdgeBound_eq_sum_multiChromaticDegSeq S hS hI]
    by_cases hK0 :
        (Finset.univ.filter fun v : Fin n ↦ 0 < multiChromaticDegSeq I S v).card = 0
    · have hsum0 : ∑ v : Fin n, multiChromaticDegSeq I S v = 0 :=
        Finset.sum_eq_zero fun v _ ↦ (card_filter_pos_eq_zero_iff _).mp hK0 v
      have hx1 : x (.colorSub I hI) = 1 := by dsimp only [x]; split_ifs; rfl
      rw [hx1, hK0, hsum0]; omega
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hK0)
      have hv₀_pos : 0 < multiChromaticDegSeq I S v₀ := (Finset.mem_filter.mp hv₀).2
      have hsum_ne : ∑ v : Fin n, multiChromaticDegSeq I S v ≠ 0 := ne_of_gt
        (lt_of_lt_of_le hv₀_pos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ v₀)))
      have hbound := hsum_le.resolve_left hsum_ne
      have hKn : (Finset.univ.filter fun v : Fin n ↦ 0 < multiChromaticDegSeq I S v).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun v ↦ 0 < multiChromaticDegSeq I S v)
      have hx0 : x (.colorSub I hI) = 0 := by dsimp only [x]; split_ifs; rfl
      rw [hx0]; omega

private lemma exists_ensemble_of_forestIP_satisfiedBy {n : ℕ} {D F : Fin n → ℕ} {Δ : ℕ}
    {x : TreeIPVar Δ → ℤ} (hx : (forestIP D F Δ).SatisfiedBy x) :
    ∃ S : Fin n → StubStar, (∀ v, S v ∈ boundedPartitionFinset Δ) ∧
      (∀ v, (S v).degree = D v ∧ (S v).labelSum = F v) ∧
      (∀ p : BoundedPartition Δ, x (.part p) = (ensembleCount S p.1 : ℤ)) ∧
      IsForestEnsembleRealizable S := by
  classical
  obtain ⟨hnonneg, htot, hbox, hbip, hpar, hcol⟩ := (forestIP_satisfiedBy_iff D F Δ x).mp hx
  have hall := (dfBoundedEquations_iff_forall D F Δ (fun p ↦ x (.part p))).mp
    ⟨by simpa [Fintype.card_fin] using htot, hbox⟩
  obtain ⟨S, hS, halign, hxS⟩ :=
    (exists_aligned_ensemble_iff_dfEquations D F Δ (fun p ↦ x (.part p))).mp ⟨hnonneg, hall⟩
  have hcond : EnsembleMultigraphCond Δ S := by
    rw [ensembleMultigraphCond_iff]
    have hlt_eq : ∀ a ∈ Finset.Icc 1 Δ, ∀ b ∈ Finset.Icc 1 Δ, a < b →
        (∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = a),
          ensembleCount S s * s.count b) =
        ∑ s ∈ (boundedPartitionFinset Δ).filter (fun s ↦ s.degree = b),
          ensembleCount S s * s.count a := fun a ha b hb hab ↦ by
      refine Int.ofNat_inj.mp ?_
      rw [← sum_part_count_eq_filter, ← sum_part_count_eq_filter]
      calc (∑ p : BoundedPartition Δ with p.1.degree = a,
              (p.1.count b : ℤ) * (ensembleCount S p.1 : ℤ))
          = ∑ p : BoundedPartition Δ with p.1.degree = a, (p.1.count b : ℤ) * x (.part p) :=
            Finset.sum_congr rfl fun p _ ↦ by rw [hxS p]
        _ = ∑ p : BoundedPartition Δ with p.1.degree = b, (p.1.count a : ℤ) * x (.part p) :=
            hbip a ha b hb hab
        _ = ∑ p : BoundedPartition Δ with p.1.degree = b,
              (p.1.count a : ℤ) * (ensembleCount S p.1 : ℤ) :=
            Finset.sum_congr rfl fun p _ ↦ by rw [hxS p]
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · rw [Finset.mem_Icc] at hi
      let i' : Fin Δ := ⟨i - 1, by omega⟩
      refine (even_nat_iff_exists_int_double _).mpr ⟨x (.parity i'), ?_⟩
      rw [← sum_part_count_eq_filter]
      have hp := hpar i'; rw [Nat.sub_add_cancel hi.1] at hp; simpa only [hxS] using hp
    · rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hlt_eq i hi j hj hlt
      · exact absurd heq hij
      · exact (hlt_eq j hj i hi hgt).symm
  have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦ (mem_boundedPartitionFinset_iff.mp (hS v)).2.1
  have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
    (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
  have hmulti := (isMultigraphEnsembleRealizable_iff_cond hdeg_le hlab_le).mpr hcond
  have hfor : ∀ I ⊆ colorSet Δ, SimpleGraph.IsForestRealizable (multiChromaticDegSeq I S) := by
    intro I hI
    rw [SimpleGraph.isForestRealizable_iff_even_and_sum_le]
    refine ⟨even_sum_multiChromaticDegSeq_of_cond hS hcond hI, ?_⟩
    obtain ⟨hb0, hb1, hsupp, hedge⟩ := hcol I hI
    rw [sum_rhs_filter_min_eq hI x] at hedge
    simp_rw [hxS, sum_min_multiChromaticDeg_ensembleCount_eq S hS I] at hsupp hedge
    rw [sum_forestEdgeBound_eq_sum_multiChromaticDegSeq S hS hI] at hedge
    rcases (by omega : x (.colorSub I hI) = 0 ∨ x (.colorSub I hI) = 1) with hb | hb
    · rw [hb] at hedge; exact Or.inr (by omega)
    · rw [hb] at hsupp
      exact Or.inl (Finset.sum_eq_zero fun v _ ↦ (card_filter_pos_eq_zero_iff _).mp (by omega) v)
  exact ⟨S, hS, halign, hxS,
    (isForestEnsembleRealizable_iff_cond hdeg_le hlab_le).mpr ⟨hmulti, hfor⟩⟩

private lemma boundedPartition_mem_of_forest {n Δ : ℕ} {D F : Fin n → ℕ}
    {S : Fin n → StubStar} (halign : ∀ v, (S v).degree = D v ∧ (S v).labelSum = F v)
    (hfor : IsForestEnsembleRealizable S) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    ∀ v, S v ∈ boundedPartitionFinset Δ := by
  obtain ⟨G, _, hG⟩ := isForestEnsembleRealizable_iff.mp hfor
  obtain ⟨β, H, _, hH⟩ := (isSimpleEnsembleRealizable_iff_graphSimple S).mp
    (isSimpleEnsembleRealizable_iff.mpr ⟨G, hG⟩)
  have hdeg_le : ∀ v, (S v).degree ≤ Δ := fun v ↦ (halign v).1.le.trans (hD_le v)
  obtain ⟨hlab, _, _⟩ := ensembleMultigraphCondUnbounded_bounds hdeg_le
    ((isMultigraphEnsembleRealizable_iff_unbounded S).mp
      (isMultigraphEnsembleRealizable_iff.mpr ⟨β, H, hH⟩))
  exact fun v ↦ mem_boundedPartitionFinset_iff.mpr
    ⟨(halign v).1 ▸ hD_pos v, hdeg_le v, fun y hy ↦ (hlab v y hy).2⟩

/-- Forest `(D, F)` IP feasibility equivalence (`main.tex:660-691`): for `D F : Fin n → ℕ`
with `1 ≤ D v ≤ Δ`, `(D, F)` is forest realizable if and only if `forestIP D F Δ` is
feasible. -/
theorem isForestDFRealizable_iff_forestIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ)
    (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsForestDFRealizable D F ↔ (forestIP D F Δ).IsFeasible := by
  rw [IPFeasibilityProblem.isFeasible_iff]
  constructor
  · intro hreal
    obtain ⟨S, halign, hens⟩ := (isForestDFRealizable_iff_exists_aligned_ensemble D F).mp hreal
    obtain ⟨x, hx, _⟩ := exists_forestIP_witness_of_ensemble
      (boundedPartition_mem_of_forest halign hens hD_pos hD_le) halign hens
    exact ⟨x, IPFeasibilityProblem.satisfiedBy_iff.mp hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨S, _, halign, _, hens⟩ := exists_ensemble_of_forestIP_satisfiedBy
      (IPFeasibilityProblem.satisfiedBy_iff.mpr hx)
    exact (isForestDFRealizable_iff_exists_aligned_ensemble D F).mpr ⟨S, halign, hens⟩

/-- Forest `(D, F)` IP feasibility equivalence on an arbitrary finite vertex type `V`. -/
theorem isForestDFRealizable_iff_forestIP_of_fintype {V : Type u} [Fintype V]
    (D F : V → ℕ) (Δ : ℕ) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsForestDFRealizable D F ↔
      (forestIP (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) Δ).IsFeasible := by
  rw [isForestDFRealizable_iff_fin D F]
  exact isForestDFRealizable_iff_forestIP _ _ Δ (fun _ ↦ hD_pos _) (fun _ ↦ hD_le _)

/-- Forest `(D, F)` IP feasibility equivalence specialized to `Δ = Finset.univ.sup D`. -/
theorem isForestDFRealizable_iff_forestIP_sup {V : Type u} [Fintype V]
    (D F : V → ℕ) (hD_pos : ∀ v, 1 ≤ D v) :
    IsForestDFRealizable D F ↔
      (forestIP (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) (Finset.univ.sup D)).IsFeasible :=
  isForestDFRealizable_iff_forestIP_of_fintype D F (Finset.univ.sup D) hD_pos
    fun v ↦ Finset.le_sup (Finset.mem_univ v)

/-- Tree `(D, F)` IP feasibility equivalence (`main.tex:659-691`): for `D F : Fin n → ℕ`
with `1 ≤ n` and `1 ≤ D v ≤ Δ`, `(D, F)` is tree realizable if and only if `treeIP D F Δ`
is feasible. -/
theorem isTreeDFRealizable_iff_treeIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ)
    (hn : 1 ≤ n) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsTreeDFRealizable D F ↔ (treeIP D F Δ).IsFeasible := by
  rw [IPFeasibilityProblem.isFeasible_iff]
  have hcard : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  constructor
  · intro hreal
    obtain ⟨S, halign, hens⟩ := (isTreeDFRealizable_iff_exists_aligned_ensemble D F).mp hreal
    obtain ⟨hfor, hsum⟩ := (isTreeEnsembleRealizable_iff_forest_and_sum S hcard).mp hens
    have hS := boundedPartition_mem_of_forest halign hfor hD_pos hD_le
    obtain ⟨x, hx_for, hxS⟩ := exists_forestIP_witness_of_ensemble hS halign hfor
    refine ⟨x, IPFeasibilityProblem.satisfiedBy_iff.mp
      ((treeIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_for, ?_⟩)⟩
    simp_rw [hxS, sum_degree_ensembleCount_eq S hS]
    rw [Fintype.card_fin] at hsum; rw [hsum]; omega
  · rintro ⟨x, hx⟩
    obtain ⟨hx_for, hdeg_sum⟩ := (treeIP_satisfiedBy_iff D F Δ x).mp
      (IPFeasibilityProblem.satisfiedBy_iff.mpr hx)
    obtain ⟨S, hS, halign, hxS, hfor⟩ := exists_ensemble_of_forestIP_satisfiedBy hx_for
    simp_rw [hxS, sum_degree_ensembleCount_eq S hS] at hdeg_sum
    exact (isTreeDFRealizable_iff_exists_aligned_ensemble D F).mpr
      ⟨S, halign, (isTreeEnsembleRealizable_iff_forest_and_sum S hcard).mpr
        ⟨hfor, by rw [Fintype.card_fin]; omega⟩⟩

/-- Tree `(D, F)` IP feasibility equivalence on an arbitrary nonempty finite vertex type `V`. -/
theorem isTreeDFRealizable_iff_treeIP_of_fintype {V : Type u} [Fintype V]
    (D F : V → ℕ) (Δ : ℕ) (hV : 1 ≤ Fintype.card V)
    (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsTreeDFRealizable D F ↔
      (treeIP (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) Δ).IsFeasible := by
  rw [isTreeDFRealizable_iff_fin D F]
  exact isTreeDFRealizable_iff_treeIP _ _ Δ hV (fun _ ↦ hD_pos _) (fun _ ↦ hD_le _)

/-- Tree `(D, F)` IP feasibility equivalence specialized to `Δ = Finset.univ.sup D`. -/
theorem isTreeDFRealizable_iff_treeIP_sup {V : Type u} [Fintype V]
    (D F : V → ℕ) (hV : 1 ≤ Fintype.card V) (hD_pos : ∀ v, 1 ≤ D v) :
    IsTreeDFRealizable D F ↔
      (treeIP (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) (Finset.univ.sup D)).IsFeasible :=
  isTreeDFRealizable_iff_treeIP_of_fintype D F (Finset.univ.sup D) hV hD_pos
    fun v ↦ Finset.le_sup (Finset.mem_univ v)

/-- Caterpillar `(D, F)` IP feasibility equivalence (`main.tex:692-696`): for
`D F : Fin n → ℕ` with `1 ≤ n` and `1 ≤ D v ≤ Δ`, `(D, F)` is caterpillar realizable if
and only if `caterpillarIP D F Δ` is feasible. -/
theorem isCaterpillarDFRealizable_iff_caterpillarIP {n : ℕ} (D F : Fin n → ℕ) (Δ : ℕ)
    (hn : 1 ≤ n) (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsCaterpillarDFRealizable D F ↔ (caterpillarIP D F Δ).IsFeasible := by
  rw [IPFeasibilityProblem.isFeasible_iff]
  have hcard : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  constructor
  · intro hreal
    obtain ⟨S, halign, hcat⟩ :=
      (isCaterpillarDFRealizable_iff_exists_aligned_ensemble D F).mp hreal
    obtain ⟨htree, _⟩ := (isCaterpillarEnsembleRealizable_iff_filter S).mp hcat
    obtain ⟨hfor, hsum⟩ := (isTreeEnsembleRealizable_iff_forest_and_sum S hcard).mp htree
    have hS := boundedPartition_mem_of_forest halign hfor hD_pos hD_le
    have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
    have hcnt := ((isCaterpillarEnsembleRealizable_iff_tree S hlab_le).mp hcat).2
    obtain ⟨x, hx_for, hxS⟩ := exists_forestIP_witness_of_ensemble hS halign hfor
    have hx_tree : (treeIP D F Δ).SatisfiedBy x := by
      refine (treeIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_for, ?_⟩
      simp_rw [hxS, sum_degree_ensembleCount_eq S hS]
      rw [Fintype.card_fin] at hsum; rw [hsum]; omega
    refine ⟨x, IPFeasibilityProblem.satisfiedBy_iff.mp
      ((caterpillarIP_satisfiedBy_iff D F Δ x).mpr ⟨hx_tree, fun p _ hgt ↦ ?_⟩)⟩
    rw [hxS p]
    have hzero : ensembleCount S p.1 = 0 := by
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun v : Fin n ↦ S v = p.1).card := by
        rw [← ensembleCount_def]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hv_cnt := hcnt v
      rw [(Finset.mem_filter.mp hv).2] at hv_cnt; omega
    simp [hzero]
  · rintro ⟨x, hx⟩
    obtain ⟨hx_tree, hcat_ip⟩ := (caterpillarIP_satisfiedBy_iff D F Δ x).mp
      (IPFeasibilityProblem.satisfiedBy_iff.mpr hx)
    obtain ⟨hx_for, hdeg_sum⟩ := (treeIP_satisfiedBy_iff D F Δ x).mp hx_tree
    obtain ⟨S, hS, halign, hxS, hfor⟩ := exists_ensemble_of_forestIP_satisfiedBy hx_for
    simp_rw [hxS, sum_degree_ensembleCount_eq S hS] at hdeg_sum
    have htree : IsTreeEnsembleRealizable S :=
      (isTreeEnsembleRealizable_iff_forest_and_sum S hcard).mpr
        ⟨hfor, by rw [Fintype.card_fin]; omega⟩
    have hlab_le : ∀ v y, y ∈ (S v).labels → y ≤ Δ := fun v ↦
      (mem_boundedPartitionFinset_iff.mp (hS v)).2.2
    have hcnt : ∀ v : Fin n, (∑ j ∈ Finset.Icc 2 Δ, (S v).count j) ≤ 2 := fun v ↦ by
      let p : BoundedPartition Δ := ⟨S v, mem_boundedPartitionFinset_iff.mp (hS v)⟩
      by_cases hpdeg : 1 < p.1.degree
      · by_contra hgt
        have hx0 := hcat_ip p hpdeg (by simpa [p] using hgt)
        have hpos : 0 < ensembleCount S p.1 := by
          rw [ensembleCount_def, Finset.card_pos]
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
        rw [hxS p] at hx0; omega
      · have hsub : Finset.Icc 2 Δ ⊆ Finset.Icc 1 Δ := fun j hj ↦
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            (Finset.mem_Icc.mp hj).2⟩
        have hle_sum := Finset.sum_le_sum_of_subset (f := (S v).count) hsub
        rw [(S v).sum_count_eq_degree (hlab_le v)] at hle_sum
        dsimp only [p] at hpdeg; omega
    exact (isCaterpillarDFRealizable_iff_exists_aligned_ensemble D F).mpr
      ⟨S, halign, (isCaterpillarEnsembleRealizable_iff_tree S hlab_le).mpr ⟨htree, hcnt⟩⟩

/-- Caterpillar `(D, F)` IP feasibility equivalence on an arbitrary nonempty finite vertex
type `V`. -/
theorem isCaterpillarDFRealizable_iff_caterpillarIP_of_fintype {V : Type u} [Fintype V]
    (D F : V → ℕ) (Δ : ℕ) (hV : 1 ≤ Fintype.card V)
    (hD_pos : ∀ v, 1 ≤ D v) (hD_le : ∀ v, D v ≤ Δ) :
    IsCaterpillarDFRealizable D F ↔
      (caterpillarIP (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) Δ).IsFeasible := by
  rw [isCaterpillarDFRealizable_iff_fin D F]
  exact isCaterpillarDFRealizable_iff_caterpillarIP _ _ Δ hV (fun _ ↦ hD_pos _) (fun _ ↦ hD_le _)

/-- Caterpillar `(D, F)` IP feasibility equivalence specialized to `Δ = Finset.univ.sup D`. -/
theorem isCaterpillarDFRealizable_iff_caterpillarIP_sup {V : Type u} [Fintype V]
    (D F : V → ℕ) (hV : 1 ≤ Fintype.card V) (hD_pos : ∀ v, 1 ≤ D v) :
    IsCaterpillarDFRealizable D F ↔
      (caterpillarIP (D ∘ (Fintype.equivFin V).symm)
        (F ∘ (Fintype.equivFin V).symm) (Finset.univ.sup D)).IsFeasible :=
  isCaterpillarDFRealizable_iff_caterpillarIP_of_fintype D F (Finset.univ.sup D) hV hD_pos
    fun v ↦ Finset.le_sup (Finset.mem_univ v)

end Equivalence

end Papers.arxiv_2109_12993
