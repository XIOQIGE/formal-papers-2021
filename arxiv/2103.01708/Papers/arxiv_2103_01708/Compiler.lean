module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashiyat Zaman, Kotaro Tanahashi, Shu
   Tanaka, "PyQUBO: Python Library for Mapping Combinatorial Optimization Problems to QUBO
   Form", arXiv:2103.01708, https://arxiv.org/abs/2103.01708. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2103_01708.QuboIsing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PyQUBO Expression AST, Multilinear Expansion, Order Reduction, and Sorted-Set Operations

This module formalizes Sections 6.2.3, 7.2, and 10 (Codeblocks 5, 7, 10, 11) of
M. Zaman, K. Tanahashi, and S. Tanaka, *"PyQUBO: Python Library for Mapping Combinatorial
Optimization Problems to QUBO Form"* (`arXiv:2103.01708`).

## Main definitions

* `Papers.arxiv_2103_01708.Expr`: binary-tree AST representing PyQUBO Hamiltonian
  expressions with constants, `Placeholder` parameters, `Binary` variables, `Spin` variables,
  addition, and multiplication (`main.tex:401-430, 553-570, 975-977`).
* `Papers.arxiv_2103_01708.BinaryPoly`, `polySum`, `polyProd`, `expand`, `expandParam`:
  set-indexed multilinear polynomial representation (`Finset V →₀ ℝ`) using binary idempotence
  `x^2 = x`, symbolic placeholder compilation, and recursive AST expansion (Codeblock 11,
  `main.tex:987-1017`).
* `Papers.arxiv_2103_01708.andPenalty`, `cubicReduction`, `andPenaltyPoly`: Rosenberg
  quadratic penalty `xy - 2a(x + y) + 3a` and 3-body / general `k`-body order reduction
  (`main.tex:459-478, 983-985`).
* `Papers.arxiv_2103_01708.sortedEq`, `sortedUnion`, `sortedEqSteps`, `sortedUnionSteps`:
  sorted-array set equality and merge union with exact worst-case step counts
  (`main.tex:1019-1038`).

## Main results

* `evalPoly_polySum`, `evalPoly_polyProd`, `evalPoly_expand`: exact semantic soundness of
  PyQUBO Step-1 AST expansion (`expand`) via `Cslib.BitString.monomial`.
* `evalParamPoly_expandParam`: placeholder compilation commutes with `feed_dict` evaluation
  (Section 7.2, `main.tex:553-570`).
* `evalPoly_mem_lowDegree`: every expanded polynomial of degree `≤ D` lies in
  `Cslib.BitString.lowDegree ℝ V D`.
* `cubicReduction_ge`, `cubicReduction_gt_of_ne`, `cubicReduction_sharp`: exact threshold
  `|c| ≤ α` (unique minimizer for `|c| < α`, sharpness at `α < 1`) for 3-body reduction.
* `exists_quadratic_order_reduction`, `compile_expr_to_qubo`: general `k`-body order
  reduction and end-to-end AST-to-graph-QUBO compilation soundness preserving exact minima
  over auxiliary binary variables.
* `sortedEq_eq_true_iff_toFinset`, `sortedEqSteps_le`, `sortedUnion_pairwise_lt`,
  `toFinset_sortedUnion`, `sortedUnionSteps_le`: correctness and exact linear `O(k)`
  worst-case comparison complexity of sorted-array monomial sets.
* `two_mul_listCopyCost`: `Θ(n^2)` list-copying vs `O(n)` binary-tree expression
  construction step counts (`main.tex:1058-1060`).
-/

public section

namespace Papers.arxiv_2103_01708

universe u

open Cslib.BitString

/-! ### Section 10.1–10.2 & Section 7.2: Expression AST, Placeholders, and Multilinear Expansion -/

/-- Binary-tree AST (`Express`) for PyQUBO Hamiltonians (`main.tex:401-430, 553-570, 975-977`),
supporting numeric constants, `Placeholder` parameters, `Binary` variables, `Spin` variables,
addition, and multiplication. -/
inductive Expr (V P : Type*) where
  /-- Numeric constant leaf (`Num`). -/
  | num (c : ℝ) : Expr V P
  /-- Symbolic placeholder parameter leaf (`Placeholder`). -/
  | placeholder (p : P) : Expr V P
  /-- Binary variable leaf taking values in `{0, 1}` (`Binary`). -/
  | binary (v : V) : Expr V P
  /-- Spin variable leaf taking values in `{-1, 1}` (`Spin`). -/
  | spin (v : V) : Expr V P
  /-- Sum internal node (`Add`). -/
  | add (l r : Expr V P) : Expr V P
  /-- Product internal node (`Mul`). -/
  | mul (l r : Expr V P) : Expr V P

/-- Direct evaluation of a PyQUBO expression tree at placeholder values `feed` (`feed_dict`)
and binary assignment `x : V → Bool`. -/
def evalExpr {V P : Type*} (feed : P → ℝ) (x : V → Bool) : Expr V P → ℝ
  | .num c => c
  | .placeholder p => feed p
  | .binary v => bitVal ℝ (x v)
  | .spin v => spinVal (x v)
  | .add l r => evalExpr feed x l + evalExpr feed x r
  | .mul l r => evalExpr feed x l * evalExpr feed x r

/-- Set-indexed multilinear polynomial representation of a binary Hamiltonian
(`Finset V →₀ ℝ`; `main.tex:987-990`), where each `Finset V` key encodes a square-free
product of binary variables via `x^2 = x`. -/
abbrev BinaryPoly (V : Type*) := Finset V →₀ ℝ

/-- Evaluation of a set-indexed multilinear polynomial at a binary assignment `x : V → Bool`
using `Cslib.BitString.monomial`. -/
def evalPoly {V : Type*} (p : BinaryPoly V) (x : V → Bool) : ℝ :=
  p.sum fun S c ↦ c * monomial ℝ S x

/-- Sum of two set-indexed multilinear polynomials (`poly_sum`, Codeblock 11). -/
noncomputable def polySum {V : Type*} (p q : BinaryPoly V) : BinaryPoly V :=
  p + q

/-- Product of two set-indexed multilinear polynomials (`poly_prod`, Codeblock 11),
multiplying monomials via set union `S ∪ T` (`main.tex:1020-1025`). -/
noncomputable def polyProd {V : Type*} [DecidableEq V] (p q : BinaryPoly V) : BinaryPoly V :=
  p.sum fun S c ↦ q.sum fun T d ↦ Finsupp.single (S ∪ T) (c * d)

/-- Maximum cardinality of a monomial in the support of a `BinaryPoly`. -/
def polyDegree {V : Type*} (p : BinaryPoly V) : ℕ :=
  p.support.sup Finset.card

/-- Evaluation of a single monomial term. -/
@[simp]
theorem evalPoly_single {V : Type*} (S : Finset V) (c : ℝ) (x : V → Bool) :
    evalPoly (Finsupp.single S c) x = c * monomial ℝ S x := by
  classical
  simp [evalPoly, Finsupp.sum_single_index]

/-- Evaluation of the zero polynomial is zero. -/
@[simp]
theorem evalPoly_zero {V : Type*} (x : V → Bool) :
    evalPoly (0 : BinaryPoly V) x = 0 := by
  simp [evalPoly]

/-- Evaluation respects addition (`poly_sum`). -/
theorem evalPoly_add {V : Type*} (p q : BinaryPoly V) (x : V → Bool) :
    evalPoly (p + q) x = evalPoly p x + evalPoly q x := by
  classical
  simpa [evalPoly] using Finsupp.sum_add_index' (f := p) (g := q)
    (fun S ↦ by simp) (fun S c₁ c₂ ↦ by ring)

/-- Evaluation respects `polySum`. -/
theorem evalPoly_polySum {V : Type*} (p q : BinaryPoly V) (x : V → Bool) :
    evalPoly (polySum p q) x = evalPoly p x + evalPoly q x :=
  evalPoly_add p q x

/-- Evaluation respects scalar multiplication. -/
theorem evalPoly_smul {V : Type*} (α : ℝ) (p : BinaryPoly V) (x : V → Bool) :
    evalPoly (α • p) x = α * evalPoly p x := by
  classical
  induction p using Finsupp.induction with
  | zero => simp
  | single_add S c f hS hc ih =>
    rw [smul_add, Finsupp.smul_single, evalPoly_add, evalPoly_add, evalPoly_single,
      evalPoly_single, ih]
    ring

/-- Evaluation of a `Finsupp.sum` of `BinaryPoly` terms. -/
private lemma evalPoly_finsupp_sum {α V : Type*} {M : Type*} [Zero M]
    (f : α →₀ M) (g : α → M → BinaryPoly V) (x : V → Bool) :
    evalPoly (f.sum g) x = f.sum fun a m ↦ evalPoly (g a m) x := by
  classical
  simp only [Finsupp.sum]
  induction f.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalPoly_add, ih]

/-- Evaluation respects `polyProd` (`main.tex:1020-1025`), using `Cslib.BitString.monomial_mul`. -/
theorem evalPoly_polyProd {V : Type*} [DecidableEq V] (p q : BinaryPoly V) (x : V → Bool) :
    evalPoly (polyProd p q) x = evalPoly p x * evalPoly q x := by
  unfold polyProd
  rw [evalPoly_finsupp_sum]
  simp_rw [evalPoly_finsupp_sum, evalPoly_single]
  unfold evalPoly
  simp only [Finsupp.sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hmul : monomial ℝ (S ∪ T) x = monomial ℝ S x * monomial ℝ T x := by
    have h := congrFun (monomial_mul (R := ℝ) S T) x
    simpa [Pi.mul_apply] using h.symm
  rw [hmul]
  ring

private lemma polyProd_single_single {V : Type*} [DecidableEq V]
    (S T : Finset V) (c d : ℝ) :
    polyProd (Finsupp.single S c) (Finsupp.single T d) = Finsupp.single (S ∪ T) (c * d) := by
  simp [polyProd, Finsupp.sum_single_index]

private lemma polyProd_add_left {V : Type*} [DecidableEq V] (p₁ p₂ q : BinaryPoly V) :
    polyProd (p₁ + p₂) q = polyProd p₁ q + polyProd p₂ q := by
  unfold polyProd
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun S c₁ c₂ ↦ by
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun T _ ↦ ?_
    rw [add_mul, Finsupp.single_add])

private lemma polyProd_add_right {V : Type*} [DecidableEq V] (p q₁ q₂ : BinaryPoly V) :
    polyProd p (q₁ + q₂) = polyProd p q₁ + polyProd p q₂ := by
  unfold polyProd
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun S _ ↦ ?_
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun T d₁ d₂ ↦ by
    rw [mul_add, Finsupp.single_add])

/-- Recursive AST expansion into a set-indexed multilinear polynomial
(Codeblock 11 `expand(node)`, `main.tex:1006-1017`). -/
noncomputable def expand {V P : Type*} [DecidableEq V] (feed : P → ℝ) :
    Expr V P → BinaryPoly V
  | .num c => Finsupp.single ∅ c
  | .placeholder p => Finsupp.single ∅ (feed p)
  | .binary v => Finsupp.single {v} 1
  | .spin v => Finsupp.single {v} 2 + Finsupp.single ∅ (-1)
  | .add l r => polySum (expand feed l) (expand feed r)
  | .mul l r => polyProd (expand feed l) (expand feed r)

/-- Exact semantic soundness of PyQUBO Step-1 compilation (`expand`, Codeblock 11):
evaluating the expanded set-indexed polynomial agrees with evaluating the AST on every
binary assignment `x : V → Bool`. -/
theorem evalPoly_expand {V P : Type*} [DecidableEq V]
    (feed : P → ℝ) (e : Expr V P) (x : V → Bool) :
    evalPoly (expand feed e) x = evalExpr feed x e := by
  induction e with
  | num c =>
    simp [expand, evalExpr, monomial_empty]
  | placeholder p =>
    simp [expand, evalExpr, monomial_empty]
  | binary v =>
    simp [expand, evalExpr, monomial_singleton]
  | spin v =>
    rw [expand, evalPoly_add, evalPoly_single, evalPoly_single]
    cases hxv : x v <;>
      norm_num [evalExpr, monomial_singleton, monomial_empty, hxv, bitVal_false, bitVal_true]
  | add l r ihl ihr =>
    rw [expand, evalPoly_polySum, ihl, ihr, evalExpr]
  | mul l r ihl ihr =>
    rw [expand, evalPoly_polyProd, ihl, ihr, evalExpr]

/-- Every set-indexed multilinear polynomial `p` evaluates to a function in the upstream
`Cslib.BitString.lowDegree ℝ V (polyDegree p)` subspace. -/
theorem evalPoly_mem_lowDegree {V : Type*} (p : BinaryPoly V) :
    evalPoly p ∈ lowDegree ℝ V (polyDegree p) := by
  have heq : evalPoly p = ∑ S ∈ p.support, p S • monomial ℝ S := by
    ext x
    simp [evalPoly, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ (p S) ?_
  exact monomial_mem_lowDegree (Finset.le_sup (f := Finset.card) hS)

/-- Symbolic compilation preserving `Placeholder` parameters as multivariate polynomials
`MvPolynomial P ℝ` (Section 7.2, `main.tex:553-570`). -/
noncomputable def expandParam {V P : Type*} [DecidableEq V] :
    Expr V P → (Finset V →₀ MvPolynomial P ℝ)
  | .num c => Finsupp.single ∅ (MvPolynomial.C c)
  | .placeholder p => Finsupp.single ∅ (MvPolynomial.X p)
  | .binary v => Finsupp.single {v} 1
  | .spin v => Finsupp.single {v} (MvPolynomial.C 2) + Finsupp.single ∅ (MvPolynomial.C (-1))
  | .add l r => expandParam l + expandParam r
  | .mul l r =>
    (expandParam l).sum fun S c ↦ (expandParam r).sum fun T d ↦ Finsupp.single (S ∪ T) (c * d)

/-- Evaluating placeholder parameters (`feed_dict`) on a pre-compiled symbolic polynomial
without recompiling the AST (`main.tex:556-569`). -/
noncomputable def evalParamPoly {V P : Type*} (feed : P → ℝ)
    (p : Finset V →₀ MvPolynomial P ℝ) : BinaryPoly V :=
  p.mapRange (MvPolynomial.eval feed) (map_zero _)

private lemma evalParamPoly_add {V P : Type*} (feed : P → ℝ)
    (p q : Finset V →₀ MvPolynomial P ℝ) :
    evalParamPoly feed (p + q) = evalParamPoly feed p + evalParamPoly feed q := by
  ext S
  simp [evalParamPoly]

private lemma evalParamPoly_finsupp_sum {α V P : Type*} {M : Type*} [Zero M]
    (feed : P → ℝ) (f : α →₀ M) (g : α → M → (Finset V →₀ MvPolynomial P ℝ)) :
    evalParamPoly feed (f.sum g) = f.sum fun a m ↦ evalParamPoly feed (g a m) := by
  classical
  simp only [Finsupp.sum]
  induction f.support using Finset.induction_on with
  | empty => simp [evalParamPoly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalParamPoly_add, ih]

/-- Placeholder compilation commutativity (Section 7.2, `main.tex:553-570`): compiling an
expression with placeholders once (`expandParam`) and substituting `feed_dict` afterwards
yields the exact same multilinear polynomial as expanding with concrete values `feed`. -/
theorem evalParamPoly_expandParam {V P : Type*} [DecidableEq V]
    (feed : P → ℝ) (e : Expr V P) :
    evalParamPoly feed (expandParam e) = expand feed e := by
  induction e with
  | num c =>
    ext S
    simp [evalParamPoly, expandParam, expand, Finsupp.single_apply]
  | placeholder p =>
    ext S
    simp [evalParamPoly, expandParam, expand, Finsupp.single_apply]
  | binary v =>
    ext S
    simp [evalParamPoly, expandParam, expand, Finsupp.single_apply]
  | spin v =>
    rw [expandParam, evalParamPoly_add]
    ext S
    simp [evalParamPoly, expand, Finsupp.single_apply]
  | add l r ihl ihr =>
    rw [expandParam, evalParamPoly_add, ihl, ihr, expand, polySum]
  | mul l r ihl ihr =>
    rw [expandParam, expand, polyProd, ← ihl, ← ihr]
    rw [evalParamPoly_finsupp_sum]
    simp_rw [evalParamPoly_finsupp_sum]
    have hsingle : ∀ (S T : Finset V) (c d : MvPolynomial P ℝ),
        evalParamPoly feed (Finsupp.single (S ∪ T) (c * d)) =
          Finsupp.single (S ∪ T) (MvPolynomial.eval feed c * MvPolynomial.eval feed d) := by
      intro S T c d
      ext U
      simp [evalParamPoly, Finsupp.single_apply]
    simp_rw [hsingle]
    unfold evalParamPoly
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun S _ ↦ ?_
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]

/-- Concrete verification of Codeblock 7 (`main.tex:560-570`): `a * x * y + 2 * x` compiled
symbolically and evaluated at `a = 3` and `a = 5`. -/
theorem placeholder_example_eval :
    let e : Expr (Fin 2) Unit :=
      .add (.mul (.mul (.placeholder ()) (.binary 0)) (.binary 1))
        (.mul (.num 2) (.binary 0))
    evalParamPoly (fun _ ↦ (3 : ℝ)) (expandParam e) {0} = 2 ∧
      evalParamPoly (fun _ ↦ (3 : ℝ)) (expandParam e) {0, 1} = 3 ∧
      evalParamPoly (fun _ ↦ (5 : ℝ)) (expandParam e) {0, 1} = 5 := by
  intro e
  rw [evalParamPoly_expandParam, evalParamPoly_expandParam]
  have hval : ∀ a : ℝ, expand (fun _ ↦ a) e =
      Finsupp.single {0, 1} a + Finsupp.single {0} 2 := fun a ↦ by
    have hpair : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
    simp only [e, expand, polySum, polyProd_single_single, Finset.empty_union, hpair, mul_one]
  have hne : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  rw [hval 3, hval 5]
  simp [hne, hne.symm]

/-- Concrete verification of Codeblock 10 & Fig. 6 (`main.tex:994-1002`):
`(x + 2) * (x * y + 3)` expands via `x^2 y = x y` to `6 + 3x + 3xy`. -/
theorem codeblock10_expand_example :
    let e : Expr (Fin 2) PEmpty :=
      .mul (.add (.binary 0) (.num 2)) (.add (.mul (.binary 0) (.binary 1)) (.num 3))
    expand PEmpty.elim e =
      Finsupp.single ∅ 6 + Finsupp.single {0} 3 + Finsupp.single {0, 1} 3 := by
  intro e
  have h01 : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := by decide
  have h001 : ({0} : Finset (Fin 2)) ∪ {0, 1} = {0, 1} := by decide
  simp only [e, expand, polySum, polyProd_add_left, polyProd_add_right, polyProd_single_single,
    h01, h001, Finset.empty_union, Finset.union_empty]
  ext S
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-! ### Section 6.2.3 & 10.2: Rosenberg Quadratic Order Reduction and Full Compilation -/

/-- Rosenberg quadratic `AND` penalty `AND(a, x, y) = x y - 2 a (x + y) + 3 a`
(`main.tex:464`), which is `0` iff `a = x ∧ y` and `≥ 1` otherwise. -/
def andPenalty (a x y : Bool) : ℝ :=
  bitVal ℝ x * bitVal ℝ y - 2 * bitVal ℝ a * (bitVal ℝ x + bitVal ℝ y) + 3 * bitVal ℝ a

/-- Exact truth-table values of the Rosenberg `AND` penalty: `0` when `a = x && y`,
`3` at `(a, x, y) = (1, 0, 0)`, and `1` on the remaining three violating triples. -/
theorem andPenalty_val (a x y : Bool) :
    andPenalty a x y = if a = (x && y) then 0 else if !x && !y && a then 3 else 1 := by
  cases a <;> cases x <;> cases y <;> norm_num [andPenalty, bitVal_false, bitVal_true]

/-- The Rosenberg `AND` penalty is always nonnegative. -/
theorem andPenalty_nonneg (a x y : Bool) : 0 ≤ andPenalty a x y := by
  cases a <;> cases x <;> cases y <;> norm_num [andPenalty, bitVal_false, bitVal_true]

/-- The Rosenberg `AND` penalty vanishes if and only if `a = (x && y)`. -/
theorem andPenalty_eq_zero_iff (a x y : Bool) :
    andPenalty a x y = 0 ↔ a = (x && y) := by
  cases a <;> cases x <;> cases y <;> norm_num [andPenalty, bitVal_false, bitVal_true]

/-- Every violation `a ≠ (x && y)` incurs penalty at least `1`. -/
theorem one_le_andPenalty_of_ne {a x y : Bool} (h : a ≠ (x && y)) :
    1 ≤ andPenalty a x y := by
  cases a <;> cases x <;> cases y <;> simp_all [andPenalty, bitVal_false, bitVal_true] <;> norm_num

/-- Quadratic order-reduced Hamiltonian `c * a * z + α * AND(a, x, y)` for the 3-body
interaction `c * x * y * z` (`main.tex:464`). -/
def cubicReduction (c α : ℝ) (x y z a : Bool) : ℝ :=
  c * bitVal ℝ a * bitVal ℝ z + α * andPenalty a x y

/-- Exact 3-body order reduction (`main.tex:464`): whenever `|c| ≤ α`,
`cubicReduction c α x y z a ≥ c * x * y * z` for all `a ∈ {0, 1}`, with equality at
`a = x && y`. -/
theorem cubicReduction_ge {c α : ℝ} (hα : |c| ≤ α) (x y z a : Bool) :
    c * bitVal ℝ x * bitVal ℝ y * bitVal ℝ z ≤ cubicReduction c α x y z a := by
  have hneg : -α ≤ c := (abs_le.1 hα).1
  have hpos : c ≤ α := (abs_le.1 hα).2
  cases x <;> cases y <;> cases z <;> cases a <;>
    simp only [cubicReduction, andPenalty, bitVal_false, bitVal_true] <;> linarith

/-- Equality holds in `cubicReduction` at the intended auxiliary assignment `a = x && y`. -/
theorem cubicReduction_eq_at_and (c α : ℝ) (x y z : Bool) :
    cubicReduction c α x y z (x && y) = c * bitVal ℝ x * bitVal ℝ y * bitVal ℝ z := by
  cases x <;> cases y <;> cases z <;>
    norm_num [cubicReduction, andPenalty, bitVal_false, bitVal_true]

/-- Unique minimizer property: when `|c| < α`, `a = x && y` is the unique auxiliary
assignment attaining the minimum `c * x * y * z`. -/
theorem cubicReduction_gt_of_ne {c α : ℝ} (hα : |c| < α) {x y z a : Bool}
    (hne : a ≠ (x && y)) :
    c * bitVal ℝ x * bitVal ℝ y * bitVal ℝ z < cubicReduction c α x y z a := by
  have hneg : -α < c := (abs_lt.1 hα).1
  have hpos : c < α := (abs_lt.1 hα).2
  cases x <;> cases y <;> cases z <;> cases a <;>
    simp_all [cubicReduction, andPenalty, bitVal_false, bitVal_true] <;> linarith

/-- Sharpness of the penalty threshold `α ≥ 1` for `H = x y z`: for any `α < 1`, setting
`x = y = z = 1` and `a = 0` gives energy `α < 1 = x y z`. -/
theorem cubicReduction_sharp {α : ℝ} (hα : α < 1) :
    cubicReduction 1 α true true true false <
      1 * bitVal ℝ true * bitVal ℝ true * bitVal ℝ true := by
  simp only [cubicReduction, andPenalty, bitVal_false, bitVal_true]
  linarith

/-- Multilinear polynomial representation of `andPenalty` on three variable labels `a, u, v`. -/
noncomputable def andPenaltyPoly {W : Type*} [DecidableEq W] (a u v : W) : BinaryPoly W :=
  Finsupp.single {u, v} 1 + Finsupp.single {a, u} (-2) +
    Finsupp.single {a, v} (-2) + Finsupp.single {a} 3

private lemma evalPoly_andPenaltyPoly {W : Type*} [DecidableEq W]
    (a u v : W) (x : W → Bool) :
    evalPoly (andPenaltyPoly a u v) x = andPenalty (x a) (x u) (x v) := by
  unfold andPenaltyPoly
  rw [evalPoly_add, evalPoly_add, evalPoly_add,
    evalPoly_single, evalPoly_single, evalPoly_single, evalPoly_single]
  have hpair : ∀ s t : W, monomial ℝ ({s, t} : Finset W) x = bitVal ℝ (x s) * bitVal ℝ (x t) := by
    intro s t
    have hu : ({s, t} : Finset W) = {s} ∪ {t} := by ext z; simp
    rw [hu]
    have hm := congrFun (monomial_mul (R := ℝ) ({s} : Finset W) {t}) x
    simpa [Pi.mul_apply, monomial_singleton] using hm.symm
  rw [hpair u v, hpair a u, hpair a v]
  simp only [monomial_singleton, andPenalty]
  ring

private lemma polyDegree_add_le {W : Type*} (p q : BinaryPoly W) :
    polyDegree (p + q) ≤ max (polyDegree p) (polyDegree q) := by
  classical
  unfold polyDegree
  refine Finset.sup_le fun S hS ↦ ?_
  have hmem : S ∈ p.support ∪ q.support := Finsupp.support_add hS
  rcases Finset.mem_union.1 hmem with hp | hq
  · exact le_trans (Finset.le_sup (f := Finset.card) hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := Finset.card) hq) (le_max_right _ _)

private lemma polyDegree_single_le {W : Type*} (S : Finset W) (c : ℝ) :
    polyDegree (Finsupp.single S c) ≤ S.card := by
  unfold polyDegree
  refine Finset.sup_le fun T hT ↦ ?_
  have hEq : T = S := Finset.mem_singleton.1 (Finsupp.support_single_subset hT)
  rw [hEq]

private lemma polyDegree_andPenaltyPoly_le {W : Type*} [DecidableEq W] (a u v : W) :
    polyDegree (andPenaltyPoly a u v) ≤ 2 := by
  unfold andPenaltyPoly
  have h1 : ({u, v} : Finset W).card ≤ 2 := Finset.card_le_two
  have h2 : ({a, u} : Finset W).card ≤ 2 := Finset.card_le_two
  have h3 : ({a, v} : Finset W).card ≤ 2 := Finset.card_le_two
  have h4 : ({a} : Finset W).card ≤ 2 := by simp
  refine le_trans (polyDegree_add_le _ _) (max_le ?_ (le_trans (polyDegree_single_le _ _) h4))
  refine le_trans (polyDegree_add_le _ _) (max_le ?_ (le_trans (polyDegree_single_le _ _) h3))
  refine le_trans (polyDegree_add_le _ _) (max_le
    (le_trans (polyDegree_single_le _ _) h1)
    (le_trans (polyDegree_single_le _ _) h2))

/-- Termination measure for general `k`-body order reduction: sum of excess degrees
`#S - 2` over all monomials `S` in `p.support`. -/
private def excessDegree {W : Type*} (p : BinaryPoly W) : ℕ :=
  ∑ S ∈ p.support, (S.card - 2)

private lemma excessDegree_eq_zero_iff {W : Type*} (p : BinaryPoly W) :
    excessDegree p = 0 ↔ polyDegree p ≤ 2 := by
  unfold excessDegree polyDegree
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    refine Finset.sup_le fun S hS ↦ ?_
    have hsub := h S hS
    omega
  · intro h S hS
    have hle : S.card ≤ 2 := le_trans (Finset.le_sup (f := Finset.card) hS) h
    omega

private lemma excessDegree_add_le {W : Type*} (p q : BinaryPoly W) :
    excessDegree (p + q) ≤ excessDegree p + excessDegree q := by
  classical
  unfold excessDegree
  have hunion :
      ∑ S ∈ p.support ∪ q.support, (S.card - 2) +
        ∑ S ∈ p.support ∩ q.support, (S.card - 2) =
      ∑ S ∈ p.support, (S.card - 2) + ∑ S ∈ q.support, (S.card - 2) :=
    Finset.sum_union_inter
  have hsub : ∑ S ∈ (p + q).support, (S.card - 2) ≤
      ∑ S ∈ p.support ∪ q.support, (S.card - 2) :=
    Finset.sum_le_sum_of_subset Finsupp.support_add
  omega

private lemma excessDegree_smul_le {W : Type*} (α : ℝ) (p : BinaryPoly W) :
    excessDegree (α • p) ≤ excessDegree p := by
  unfold excessDegree
  exact Finset.sum_le_sum_of_subset Finsupp.support_smul

private lemma excessDegree_finsupp_sum_le {α W : Type*} {M : Type*} [Zero M]
    (f : α →₀ M) (g : α → M → BinaryPoly W) :
    excessDegree (f.sum g) ≤ f.sum fun a m ↦ excessDegree (g a m) := by
  classical
  simp only [Finsupp.sum]
  induction f.support using Finset.induction_on with
  | empty => simp [excessDegree]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (excessDegree_add_le _ _) (Nat.add_le_add_left ih _)

private lemma excessDegree_single_le {W : Type*} (S : Finset W) (c : ℝ) :
    excessDegree (Finsupp.single S c) ≤ S.card - 2 := by
  unfold excessDegree
  calc ∑ T ∈ (Finsupp.single S c).support, (T.card - 2)
      ≤ ∑ T ∈ ({S} : Finset (Finset W)), (T.card - 2) :=
        Finset.sum_le_sum_of_subset Finsupp.support_single_subset
    _ = S.card - 2 := by simp

/-- Replace the variable pair `{u, v}` with the fresh auxiliary variable `none : Option W`
whenever both `u` and `v` appear in monomial `T`. -/
private def replacePair {W : Type*} [DecidableEq W] (u v : W) (T : Finset W) :
    Finset (Option W) :=
  if u ∈ T ∧ v ∈ T then
    insert none (((T.erase u).erase v).image some)
  else
    T.image some

private lemma card_replacePair_of_mem {W : Type*} [DecidableEq W]
    {u v : W} (huv : u ≠ v) {T : Finset W} (hu : u ∈ T) (hv : v ∈ T) :
    (replacePair u v T).card = T.card - 1 := by
  have hmem : v ∈ T.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have hnotmem : none ∉ (((T.erase u).erase v).image some : Finset (Option W)) := by
    simp
  have h2 : 2 ≤ T.card := by
    have hsub : ({u, v} : Finset W) ⊆ T := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard_pair : ({u, v} : Finset W).card = 2 := Finset.card_pair huv
    exact hcard_pair ▸ Finset.card_le_card hsub
  simp only [replacePair, hu, hv, and_self, ↓reduceIte]
  rw [Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (Option.some_injective W),
    Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hu]
  omega

private lemma card_replacePair_of_not_mem {W : Type*} [DecidableEq W]
    {u v : W} {T : Finset W} (h : ¬ (u ∈ T ∧ v ∈ T)) :
    (replacePair u v T).card = T.card := by
  simp only [replacePair, h, ↓reduceIte]
  exact Finset.card_image_of_injective _ (Option.some_injective W)

private lemma monomial_replacePair_eq_at_and {W : Type*} [DecidableEq W]
    (u v : W) (T : Finset W) (x : W → Bool) :
    monomial ℝ (replacePair u v T) (Option.elim' (x u && x v) x) = monomial ℝ T x := by
  rw [monomial_apply, monomial_apply]
  by_cases h : u ∈ T ∧ v ∈ T
  · simp only [replacePair, h]
    have hiff :
        (∀ w ∈ insert none (((T.erase u).erase v).image some),
          Option.elim' (x u && x v) x w = true) ↔
        (∀ z ∈ T, x z = true) := by
      constructor
      · intro hw z hz
        by_cases hzu : z = u
        · subst hzu
          have h0 := hw none (Finset.mem_insert_self _ _)
          simp only [Option.elim'_none, Bool.and_eq_true] at h0
          exact h0.1
        · by_cases hzv : z = v
          · subst hzv
            have h0 := hw none (Finset.mem_insert_self _ _)
            simp only [Option.elim'_none, Bool.and_eq_true] at h0
            exact h0.2
          · have hz' : some z ∈ insert none (((T.erase u).erase v).image some) :=
              Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
                (Finset.mem_erase.2 ⟨hzv, Finset.mem_erase.2 ⟨hzu, hz⟩⟩))
            simpa using hw (some z) hz'
      · intro hx w hw
        rcases Finset.mem_insert.1 hw with rfl | hw'
        · simp [hx u h.1, hx v h.2]
        · rcases Finset.mem_image.1 hw' with ⟨z, hz, rfl⟩
          exact hx z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    exact if_congr hiff rfl rfl
  · simp only [replacePair, h, ↓reduceIte]
    have hiff :
        (∀ w ∈ T.image some, Option.elim' (x u && x v) x w = true) ↔
        (∀ z ∈ T, x z = true) := by
      simp
    exact if_congr hiff rfl rfl

private lemma monomial_abs_sub_le_one {α β : Type*}
    (S : Finset α) (x : α → Bool) (T : Finset β) (y : β → Bool) :
    |monomial ℝ S x - monomial ℝ T y| ≤ 1 := by
  rw [monomial_apply, monomial_apply]
  split_ifs <;> norm_num

/-- Single Rosenberg order-reduction step replacing `{u, v}` by fresh auxiliary variable `none`
with penalty strength `α = ∑ T ∈ p.support, |p T|`. -/
private noncomputable def reduceOnePair {W : Type*} [DecidableEq W]
    (p : BinaryPoly W) (u v : W) : BinaryPoly (Option W) :=
  let α : ℝ := ∑ T ∈ p.support, |p T|
  (p.sum fun T c ↦ Finsupp.single (replacePair u v T) c) +
    α • andPenaltyPoly none (some u) (some v)

private lemma reduceOnePair_eval_eq_at_and {W : Type*} [DecidableEq W]
    (p : BinaryPoly W) (u v : W) (x : W → Bool) :
    evalPoly (reduceOnePair p u v) (Option.elim' (x u && x v) x) = evalPoly p x := by
  unfold reduceOnePair
  rw [evalPoly_add, evalPoly_finsupp_sum, evalPoly_smul, evalPoly_andPenaltyPoly]
  have hpen : andPenalty (x u && x v) (x u) (x v) = 0 := (andPenalty_eq_zero_iff _ _ _).2 rfl
  simp only [Option.elim'_none, Option.elim'_some, hpen, mul_zero, add_zero]
  simp_rw [evalPoly_single, monomial_replacePair_eq_at_and]
  rfl

private lemma reduceOnePair_eval_ge {W : Type*} [DecidableEq W]
    (p : BinaryPoly W) (u v : W) (x : W → Bool) (a : Bool) :
    evalPoly p x ≤ evalPoly (reduceOnePair p u v) (Option.elim' a x) := by
  by_cases ha : a = (x u && x v)
  · rw [ha, reduceOnePair_eval_eq_at_and]
  · unfold reduceOnePair
    rw [evalPoly_add, evalPoly_finsupp_sum, evalPoly_smul, evalPoly_andPenaltyPoly]
    simp only [Option.elim'_none, Option.elim'_some]
    simp_rw [evalPoly_single]
    have hpen : 1 ≤ andPenalty a (x u) (x v) := one_le_andPenalty_of_ne ha
    have hα_nonneg : 0 ≤ ∑ T ∈ p.support, |p T| :=
      Finset.sum_nonneg fun T _ ↦ abs_nonneg (p T)
    have hdiff : evalPoly p x -
        p.sum (fun T c ↦ c * monomial ℝ (replacePair u v T) (Option.elim' a x)) ≤
        ∑ T ∈ p.support, |p T| := by
      unfold evalPoly
      simp only [Finsupp.sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      calc p T * monomial ℝ T x -
            p T * monomial ℝ (replacePair u v T) (Option.elim' a x)
          = p T * (monomial ℝ T x - monomial ℝ (replacePair u v T) (Option.elim' a x)) := by ring
        _ ≤ |p T * (monomial ℝ T x -
              monomial ℝ (replacePair u v T) (Option.elim' a x))| := le_abs_self _
        _ = |p T| * |monomial ℝ T x -
              monomial ℝ (replacePair u v T) (Option.elim' a x)| := abs_mul _ _
        _ ≤ |p T| * 1 :=
            mul_le_mul_of_nonneg_left (monomial_abs_sub_le_one _ _ _ _) (abs_nonneg _)
        _ = |p T| := mul_one _
    have hmul : (∑ T ∈ p.support, |p T|) * 1 ≤
        (∑ T ∈ p.support, |p T|) * andPenalty a (x u) (x v) :=
      mul_le_mul_of_nonneg_left hpen hα_nonneg
    linarith

private lemma excessDegree_reduceOnePair_lt {W : Type*} [DecidableEq W]
    (p : BinaryPoly W) {S : Finset W} (hS : S ∈ p.support) (hcard : 3 ≤ S.card)
    {u v : W} (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) :
    excessDegree (reduceOnePair p u v) < excessDegree p := by
  unfold reduceOnePair
  have hpen0 :
      excessDegree ((∑ T ∈ p.support, |p T|) • andPenaltyPoly none (some u) (some v)) = 0 :=
    Nat.eq_zero_of_le_zero <| le_trans (excessDegree_smul_le _ _) <|
      le_of_eq <| (excessDegree_eq_zero_iff _).2 (polyDegree_andPenaltyPoly_le _ _ _)
  refine lt_of_le_of_lt (excessDegree_add_le _ _) ?_
  rw [hpen0, add_zero]
  refine lt_of_le_of_lt (excessDegree_finsupp_sum_le _ _) ?_
  calc (p.sum fun T c ↦ excessDegree (Finsupp.single (replacePair u v T) c))
      ≤ ∑ T ∈ p.support, ((replacePair u v T).card - 2) := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun T _ ↦ excessDegree_single_le _ _
    _ < ∑ T ∈ p.support, (T.card - 2) := by
        refine Finset.sum_lt_sum ?_ ⟨S, hS, ?_⟩
        · intro T _
          by_cases hT : u ∈ T ∧ v ∈ T
          · rw [card_replacePair_of_mem huv hT.1 hT.2]; omega
          · rw [card_replacePair_of_not_mem hT]
        · rw [card_replacePair_of_mem huv hu hv]; omega

/-- Equivalence on finite subsets induced by a bijection `e : α ≃ β`. -/
private def finsetEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext a; simp
  right_inv t := by ext b; simp

/-- Reindexing variables of a `BinaryPoly` along an equivalence `e : α ≃ β`. -/
private noncomputable def renamePoly {α β : Type*} (e : α ≃ β) (p : BinaryPoly α) :
    BinaryPoly β :=
  p.equivMapDomain (finsetEquiv e)

private lemma polyDegree_renamePoly {α β : Type*} (e : α ≃ β) (p : BinaryPoly α) :
    polyDegree (renamePoly e p) = polyDegree p := by
  classical
  unfold polyDegree renamePoly
  have hsupp : (p.equivMapDomain (finsetEquiv e)).support =
      p.support.map (finsetEquiv e).toEmbedding := by
    ext T
    simp only [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨(finsetEquiv e).symm T, h, by simp⟩
    · rintro ⟨S, hS, rfl⟩
      simpa using hS
  rw [hsupp, Finset.sup_map]
  refine Finset.sup_congr rfl fun S _ ↦ ?_
  simp [finsetEquiv]

private lemma evalPoly_renamePoly {α β : Type*} (e : α ≃ β) (p : BinaryPoly α) (y : β → Bool) :
    evalPoly (renamePoly e p) y = evalPoly p (y ∘ e) := by
  classical
  unfold evalPoly renamePoly
  rw [Finsupp.sum_equivMapDomain]
  refine Finsupp.sum_congr fun S _ ↦ ?_
  congr 1
  rw [monomial_apply, monomial_apply]
  have hiff : (∀ b ∈ finsetEquiv e S, y b = true) ↔ ∀ a ∈ S, y (e a) = true := by
    simp only [finsetEquiv, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h a ha
      exact h (e a) ⟨a, ha, rfl⟩
    · rintro h _ ⟨a, ha, rfl⟩
      exact h a ha
  exact if_congr hiff rfl rfl

private lemma exists_quadratic_order_reduction_aux :
    ∀ (n : ℕ) {W : Type u} (p : BinaryPoly W),
      excessDegree p ≤ n →
      ∃ (m : ℕ) (q : BinaryPoly (W ⊕ ULift.{u} (Fin m))),
        polyDegree q ≤ 2 ∧
        (∀ (x : W → Bool) (a : ULift.{u} (Fin m) → Bool),
          evalPoly p x ≤ evalPoly q (Sum.elim x a)) ∧
        (∀ (x : W → Bool), ∃ a : ULift.{u} (Fin m) → Bool,
          evalPoly q (Sum.elim x a) = evalPoly p x)
  | 0, W, p, hle => by
    have hdeg : polyDegree p ≤ 2 := (excessDegree_eq_zero_iff p).1 (Nat.eq_zero_of_le_zero hle)
    let e : W ≃ W ⊕ ULift.{u} (Fin 0) :=
      { toFun := Sum.inl
        invFun := fun s ↦ s.elim id fun u ↦ Fin.elim0 u.down
        left_inv := fun _ ↦ rfl
        right_inv := fun s ↦ by
          rcases s with w | u
          · rfl
          · exact Fin.elim0 u.down }
    refine ⟨0, renamePoly e p, ?_, ?_, ?_⟩
    · rw [polyDegree_renamePoly]; exact hdeg
    · intro x a
      rw [evalPoly_renamePoly]
      have hcomp : Sum.elim x a ∘ e = x := funext fun _ ↦ rfl
      rw [hcomp]
    · intro x
      refine ⟨fun u ↦ Fin.elim0 u.down, ?_⟩
      rw [evalPoly_renamePoly]
      have hcomp : Sum.elim x (fun u : ULift.{u} (Fin 0) ↦ Fin.elim0 u.down) ∘ e = x :=
        funext fun _ ↦ rfl
      rw [hcomp]
  | n + 1, W, p, hle => by
    classical
    by_cases hdeg : polyDegree p ≤ 2
    · exact exists_quadratic_order_reduction_aux 0 p
        (le_of_eq ((excessDegree_eq_zero_iff p).2 hdeg))
    · have hex : ∃ S ∈ p.support, 3 ≤ S.card := by
        by_contra hall
        push Not at hall
        apply hdeg
        unfold polyDegree
        refine Finset.sup_le fun S hS ↦ ?_
        have hlt := hall S hS
        omega
      obtain ⟨S, hS, hcard⟩ := hex
      have h1lt : 1 < S.card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h1lt
      let p₁ : BinaryPoly (Option W) := reduceOnePair p u v
      have hlt : excessDegree p₁ < excessDegree p :=
        excessDegree_reduceOnePair_lt p hS hcard huv hu hv
      have hle₁ : excessDegree p₁ ≤ n := by omega
      obtain ⟨m₁, q₁, hdeg₁, hge₁, heq₁⟩ := exists_quadratic_order_reduction_aux n p₁ hle₁
      let e : Option W ⊕ ULift.{u} (Fin m₁) ≃ W ⊕ ULift.{u} (Fin (m₁ + 1)) :=
        { toFun := fun s ↦ match s with
            | Sum.inl none => Sum.inr (ULift.up 0)
            | Sum.inl (some w) => Sum.inl w
            | Sum.inr i => Sum.inr (ULift.up i.down.succ)
          invFun := fun s ↦ match s with
            | Sum.inl w => Sum.inl (some w)
            | Sum.inr i =>
              Fin.cases (Sum.inl none) (fun j ↦ Sum.inr (ULift.up j)) i.down
          left_inv := fun s ↦ by
            rcases s with (none | w) | ⟨i⟩ <;> simp
          right_inv := fun s ↦ by
            rcases s with w | u
            · rfl
            · cases u with
              | up i => exact Fin.cases (by simp) (fun j ↦ by simp) i }
      refine ⟨m₁ + 1, renamePoly e q₁, ?_, ?_, ?_⟩
      · rw [polyDegree_renamePoly]; exact hdeg₁
      · intro x a
        rw [evalPoly_renamePoly]
        let a₀ : Bool := a (ULift.up 0)
        let a' : ULift.{u} (Fin m₁) → Bool := fun i ↦ a (ULift.up i.down.succ)
        have hcomp : Sum.elim x a ∘ e = Sum.elim (Option.elim' a₀ x) a' := by
          ext s
          rcases s with (none | w) | ⟨i⟩ <;> rfl
        rw [hcomp]
        exact le_trans (reduceOnePair_eval_ge p u v x a₀) (hge₁ (Option.elim' a₀ x) a')
      · intro x
        obtain ⟨a', ha'⟩ := heq₁ (Option.elim' (x u && x v) x)
        let a : ULift.{u} (Fin (m₁ + 1)) → Bool := fun i ↦
          Fin.cases (x u && x v) (fun j ↦ a' (ULift.up j)) i.down
        refine ⟨a, ?_⟩
        rw [evalPoly_renamePoly]
        have hcomp : Sum.elim x a ∘ e = Sum.elim (Option.elim' (x u && x v) x) a' := by
          ext s
          rcases s with (none | w) | ⟨i⟩ <;> simp [e, a]
        rw [hcomp, ha', reduceOnePair_eval_eq_at_and]

/-- General `k`-body Rosenberg order reduction (`main.tex:462, 983-985`): every multilinear
binary polynomial `p : BinaryPoly V` can be reduced to a quadratic (`polyDegree q ≤ 2`)
multilinear polynomial `q` over `V ⊕ ULift (Fin m)` whose minimum over the auxiliary binary
variables equals `evalPoly p x` for every assignment `x : V → Bool`. -/
theorem exists_quadratic_order_reduction {V : Type u} (p : BinaryPoly V) :
    ∃ (m : ℕ) (q : BinaryPoly (V ⊕ ULift.{u} (Fin m))),
      polyDegree q ≤ 2 ∧
      (∀ (x : V → Bool) (a : ULift.{u} (Fin m) → Bool),
        evalPoly p x ≤ evalPoly q (Sum.elim x a)) ∧
      (∀ (x : V → Bool), ∃ a : ULift.{u} (Fin m) → Bool,
        evalPoly q (Sum.elim x a) = evalPoly p x) :=
  exists_quadratic_order_reduction_aux (excessDegree p) p le_rfl

/-- Any quadratic (`polyDegree q ≤ 2`) multilinear polynomial on a finite variable set `W`
equals a graph QUBO Hamiltonian on the complete graph `⊤ : SimpleGraph W` plus a constant
offset `q ∅`. -/
theorem evalPoly_eq_quboHamiltonian_add_const {W : Type*} [Fintype W] [DecidableEq W]
    (q : BinaryPoly W) (hdeg : polyDegree q ≤ 2) (x : W → Bool) :
    let a : W → ℝ := fun i ↦ q {i}
    let b : W → W → ℝ := fun i j ↦ if i = j then 0 else q {i, j}
    evalPoly q x =
      quboHamiltonian (⊤ : SimpleGraph W) a b
        (fun i j ↦ by
          by_cases h : i = j
          · simp [b, h]
          · have hpair : ({i, j} : Finset W) = {j, i} := Finset.pair_comm i j
            have hne : j ≠ i := Ne.symm h
            simp [b, h, hne, hpair]) x + q ∅ := by
  intro a b
  let S0 : Finset (Finset W) := {∅}
  let S1 : Finset (Finset W) := Finset.univ.image (fun i : W ↦ ({i} : Finset W))
  let S2 : Finset (Finset W) := (⊤ : SimpleGraph W).edgeFinset.image Sym2.toFinset
  have hsub : q.support ⊆ (S0 ∪ S1) ∪ S2 := by
    intro S hS
    have hcard : S.card ≤ 2 := le_trans (Finset.le_sup (f := Finset.card) hS) hdeg
    rcases Nat.le_succ_iff.1 hcard with hle1 | h2
    · rcases Nat.le_succ_iff.1 hle1 with h0 | h1
      · have h0' : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero h0)
        simp [S0, h0']
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
        simp [S1]
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h2
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨s(i, j), ?_, ?_⟩)
      · exact SimpleGraph.mem_edgeFinset.2 hij
      · ext z; simp
  have heval_sum : evalPoly q x = ∑ S ∈ (S0 ∪ S1) ∪ S2, q S * monomial ℝ S x := by
    unfold evalPoly
    rw [Finsupp.sum]
    exact Finset.sum_subset hsub fun S _ hS ↦ by
      have h0 : q S = 0 := Finsupp.notMem_support_iff.1 hS
      simp [h0]
  have hd01 : Disjoint S0 S1 := by
    refine Finset.disjoint_left.2 fun S h0 h1 ↦ ?_
    simp only [S0, Finset.mem_singleton] at h0
    rcases Finset.mem_image.1 h1 with ⟨i, _, hi⟩
    exact Finset.singleton_ne_empty i (hi.trans h0)
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    refine Finset.disjoint_left.2 fun S h01 h2 ↦ ?_
    rcases Finset.mem_image.1 h2 with ⟨e, he, rfl⟩
    have hcard2 : e.toFinset.card = 2 :=
      SimpleGraph.card_toFinset_mem_edgeFinset (G := (⊤ : SimpleGraph W)) ⟨e, he⟩
    rcases Finset.mem_union.1 h01 with h0 | h1
    · simp only [S0, Finset.mem_singleton] at h0
      rw [h0] at hcard2; simp at hcard2
    · rcases Finset.mem_image.1 h1 with ⟨i, _, hi⟩
      rw [← hi] at hcard2; simp at hcard2
  rw [heval_sum, Finset.sum_union hd012, Finset.sum_union hd01]
  have hsum0 : ∑ S ∈ S0, q S * monomial ℝ S x = q ∅ := by
    simp [S0, monomial_empty]
  have hsum1 : ∑ S ∈ S1, q S * monomial ℝ S x = ∑ i : W, a i * bitVal ℝ (x i) := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [a, monomial_singleton]
  have hsum2 : ∑ S ∈ S2, q S * monomial ℝ S x =
      ∑ e ∈ (⊤ : SimpleGraph W).edgeFinset,
        Sym2.lift ⟨fun i j ↦ b i j * bitVal ℝ (x i) * bitVal ℝ (x j),
          fun i j ↦ by
            dsimp only
            by_cases h : i = j
            · simp [b, h]
            · have hpair : ({i, j} : Finset W) = {j, i} := Finset.pair_comm i j
              have hne : j ≠ i := Ne.symm h
              simp [b, h, hne, hpair]; ring⟩ e := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases e with ⟨i, j⟩
      have hij : i ≠ j := SimpleGraph.mem_edgeFinset.1 he
      have hto : (s(i, j) : Sym2 W).toFinset = {i, j} := by ext z; simp
      have hmon : monomial ℝ ({i, j} : Finset W) x = bitVal ℝ (x i) * bitVal ℝ (x j) := by
        have hu : ({i, j} : Finset W) = {i} ∪ {j} := by ext z; simp
        rw [hu]
        have hm := congrFun (monomial_mul (R := ℝ) ({i} : Finset W) {j}) x
        simpa [Pi.mul_apply, monomial_singleton] using hm.symm
      simp only [hto, hmon, Sym2.lift_mk, b, hij, ↓reduceIte]
      ring
    · intro e₁ he₁ e₂ he₂ heq
      rcases e₁ with ⟨i₁, j₁⟩
      rcases e₂ with ⟨i₂, j₂⟩
      have h1 : i₁ ≠ j₁ := SimpleGraph.mem_edgeFinset.1 he₁
      have ht1 : (s(i₁, j₁) : Sym2 W).toFinset = {i₁, j₁} := by ext z; simp
      have ht2 : (s(i₂, j₂) : Sym2 W).toFinset = {i₂, j₂} := by ext z; simp
      rw [ht1, ht2] at heq
      have hi₁ : i₁ ∈ ({i₂, j₂} : Finset W) := heq ▸ Finset.mem_insert_self i₁ {j₁}
      have hj₁ : j₁ ∈ ({i₂, j₂} : Finset W) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
      rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
      · exact absurd rfl h1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl h1
  rw [hsum0, hsum1, hsum2, quboHamiltonian_eq_sum_edges]
  ring

/-- End-to-end PyQUBO compilation soundness (Sections 6.2 & 10.2, `main.tex:431-478, 979-1017`):
every expression AST `e : Expr V P` over a finite variable set `V` compiles (via `expand`
followed by iterated Rosenberg order reduction) into a graph QUBO Hamiltonian on
`V ⊕ ULift (Fin m)` plus a constant offset `c`, preserving the exact minimum over auxiliary
variables for every `x : V → Bool`. -/
theorem compile_expr_to_qubo {V : Type u} {P : Type*} [Fintype V] [DecidableEq V]
    (feed : P → ℝ) (e : Expr V P) :
    ∃ (m : ℕ) (a : V ⊕ ULift.{u} (Fin m) → ℝ)
      (b : V ⊕ ULift.{u} (Fin m) → V ⊕ ULift.{u} (Fin m) → ℝ)
      (hb : ∀ i j, b i j = b j i) (c : ℝ),
      (∀ (x : V → Bool) (aux : ULift.{u} (Fin m) → Bool),
        evalExpr feed x e ≤ quboHamiltonian ⊤ a b hb (Sum.elim x aux) + c) ∧
      (∀ (x : V → Bool), ∃ aux : ULift.{u} (Fin m) → Bool,
        quboHamiltonian ⊤ a b hb (Sum.elim x aux) + c = evalExpr feed x e) := by
  obtain ⟨m, q, hdeg, hge, heq⟩ := exists_quadratic_order_reduction (expand feed e)
  refine ⟨m, fun i ↦ q {i}, fun i j ↦ if i = j then 0 else q {i, j}, ?_, q ∅, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · simp [h]
    · have hpair : ({i, j} : Finset (V ⊕ ULift.{u} (Fin m))) = {j, i} := Finset.pair_comm i j
      have hne : j ≠ i := Ne.symm h
      simp [h, hne, hpair]
  · intro x aux
    rw [← evalPoly_expand feed e x, ← evalPoly_eq_quboHamiltonian_add_const q hdeg]
    exact hge x aux
  · intro x
    obtain ⟨aux, haux⟩ := heq x
    refine ⟨aux, ?_⟩
    rw [← evalPoly_eq_quboHamiltonian_add_const q hdeg, haux, evalPoly_expand]

/-! ### Section 10.3 & 10.5: Sorted-Array Monomial Sets and Linear Complexity Bounds -/

/-- Head-to-head equality comparison for strictly sorted variable-product lists
(`main.tex:1038`). -/
def sortedEq {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && sortedEq xs ys
  | _, _ => false

/-- Number of head-comparison steps executed by `sortedEq`. -/
def sortedEqSteps {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], [] => 1
  | x :: xs, y :: ys => if x = y then 1 + sortedEqSteps xs ys else 1
  | _, _ => 1

/-- Linear merge union for strictly sorted variable-product lists (`main.tex:1038`),
deduplicating equal elements in a single pass. -/
def sortedUnion {α : Type*} [LinearOrder α] : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: sortedUnion xs (y :: ys)
    else if y < x then y :: sortedUnion (x :: xs) ys
    else x :: sortedUnion xs ys

/-- Number of head-comparison/emission steps executed by `sortedUnion`. -/
def sortedUnionSteps {α : Type*} [LinearOrder α] : List α → List α → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys =>
    if x < y then 1 + sortedUnionSteps xs (y :: ys)
    else if y < x then 1 + sortedUnionSteps (x :: xs) ys
    else 1 + sortedUnionSteps xs ys

/-- `sortedEq` decides exact list equality. -/
theorem sortedEq_eq_true_iff_eq {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    sortedEq l₁ l₂ = true ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [sortedEq]
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [sortedEq]
    | cons y ys => simp [sortedEq, ih]

/-- Two strictly sorted lists have the same `Finset` of elements iff they are equal,
so `sortedEq` decides set equality on sorted arrays (`main.tex:1038`). -/
theorem sortedEq_eq_true_iff_toFinset {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    sortedEq l₁ l₂ = true ↔ l₁.toFinset = l₂.toFinset := by
  rw [sortedEq_eq_true_iff_eq]
  constructor
  · rintro rfl; rfl
  · intro hset
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ ([] : List α).toFinset := by rw [hset]; simp
        simp at hy
    | cons x xs ih =>
      cases l₂ with
      | nil =>
        have hx : x ∈ ([] : List α).toFinset := by rw [← hset]; simp
        simp at hx
      | cons y ys =>
        rw [List.pairwise_cons] at h₁ h₂
        have hx_in : x ∈ y :: ys := by
          have : x ∈ (y :: ys).toFinset := by rw [← hset]; simp
          exact List.mem_toFinset.1 this
        have hy_in : y ∈ x :: xs := by
          have : y ∈ (x :: xs).toFinset := by rw [hset]; simp
          exact List.mem_toFinset.1 this
        have hxy : x = y := by
          rcases List.mem_cons.1 hx_in with rfl | hx'
          · rfl
          · rcases List.mem_cons.1 hy_in with rfl | hy'
            · rfl
            · exact absurd (lt_trans (h₁.1 y hy') (h₂.1 x hx')) (lt_irrefl _)
        subst hxy
        congr 1
        refine ih h₁.2 h₂.2 ?_
        ext z
        simp only [List.mem_toFinset]
        have hmem := Finset.ext_iff.1 hset z
        simp only [List.mem_toFinset, List.mem_cons] at hmem
        constructor
        · intro hz
          have hzx : z ≠ x := ne_of_gt (h₁.1 z hz)
          exact (hmem.1 (Or.inr hz)).resolve_left hzx
        · intro hz
          have hzx : z ≠ x := ne_of_gt (h₂.1 z hz)
          exact (hmem.2 (Or.inr hz)).resolve_left hzx

/-- Worst-case linear step bound for sorted-array equality (`main.tex:1038`):
`sortedEqSteps l₁ l₂ ≤ min l₁.length l₂.length + 1` (`O(k)`). -/
theorem sortedEqSteps_le {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    sortedEqSteps l₁ l₂ ≤ min l₁.length l₂.length + 1 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [sortedEqSteps]
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [sortedEqSteps]
    | cons y ys =>
      simp only [sortedEqSteps, List.length_cons]
      split_ifs
      · have h := ih ys
        omega
      · omega

/-- Membership characterization of `sortedUnion`. -/
theorem mem_sortedUnion {α : Type*} [LinearOrder α] (l₁ l₂ : List α) (z : α) :
    z ∈ sortedUnion l₁ l₂ ↔ z ∈ l₁ ∨ z ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [sortedUnion]
  | cons x xs ih =>
    induction l₂ with
    | nil => simp [sortedUnion]
    | cons y ys ihy =>
      unfold sortedUnion
      split_ifs with hxy hyx
      · simp only [List.mem_cons, ih]
        tauto
      · simp only [List.mem_cons, ihy]
        tauto
      · have heq : x = y := le_antisymm (not_lt.1 hyx) (not_lt.1 hxy)
        subst heq
        simp only [List.mem_cons, ih]
        tauto

/-- `sortedUnion` computes exact set union on finite sets (`main.tex:1025, 1038`). -/
theorem toFinset_sortedUnion {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    (sortedUnion l₁ l₂).toFinset = l₁.toFinset ∪ l₂.toFinset := by
  ext z
  simp [mem_sortedUnion]

/-- `sortedUnion` preserves strict sortedness (`List.Pairwise (· < ·)`). -/
theorem sortedUnion_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    (sortedUnion l₁ l₂).Pairwise (· < ·) := by
  induction l₁ generalizing l₂ with
  | nil => simpa [sortedUnion] using h₂
  | cons x xs ih =>
    induction l₂ with
    | nil => simpa [sortedUnion] using h₁
    | cons y ys ihy =>
      rw [List.pairwise_cons] at h₁ h₂
      unfold sortedUnion
      split_ifs with hxy hyx
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih h₁.2 (List.pairwise_cons.2 h₂)⟩
        rw [mem_sortedUnion] at hz
        rcases hz with hzx | hzy
        · exact h₁.1 z hzx
        · rcases List.mem_cons.1 hzy with rfl | hzy'
          · exact hxy
          · exact lt_trans hxy (h₂.1 z hzy')
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ihy h₂.2⟩
        rw [mem_sortedUnion] at hz
        rcases hz with hzx | hzy
        · rcases List.mem_cons.1 hzx with rfl | hzx'
          · exact hyx
          · exact lt_trans hyx (h₁.1 z hzx')
        · exact h₂.1 z hzy
      · have heq : x = y := le_antisymm (not_lt.1 hyx) (not_lt.1 hxy)
        subst heq
        rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih h₁.2 h₂.2⟩
        rw [mem_sortedUnion] at hz
        rcases hz with hzx | hzy
        · exact h₁.1 z hzx
        · exact h₂.1 z hzy

/-- Worst-case linear step bound for sorted-array merge union (`main.tex:1038`):
`sortedUnionSteps l₁ l₂ ≤ l₁.length + l₂.length` (`O(k)`). -/
theorem sortedUnionSteps_le {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    sortedUnionSteps l₁ l₂ ≤ l₁.length + l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [sortedUnionSteps]
  | cons x xs ih =>
    induction l₂ with
    | nil => simp [sortedUnionSteps]
    | cons y ys ihy =>
      unfold sortedUnionSteps
      split_ifs with hxy hyx
      · have h := ih (y :: ys)
        simp only [List.length_cons] at h ⊢
        omega
      · have h := ihy
        simp only [List.length_cons] at h ⊢
        omega
      · have h := ih ys
        simp only [List.length_cons] at h ⊢
        omega

/-- Total element-copy cost of building an `n`-term sum by copying the whole list at each
addition (`main.tex:1058-1059`): `∑ i ∈ range n, (i + 1) = n (n + 1) / 2 = Θ(n^2)`. -/
def listCopyCost (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (i + 1)

/-- Closed form `2 * listCopyCost n = n * (n + 1)` demonstrating quadratic `O(n^2)` list
construction cost versus linear `O(n)` binary-tree construction (`main.tex:1058-1060`). -/
theorem two_mul_listCopyCost (n : ℕ) : 2 * listCopyCost n = n * (n + 1) := by
  induction n with
  | zero => simp [listCopyCost]
  | succ k ih =>
    unfold listCopyCost at ih ⊢
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-! ### Non-Degenerate Witness -/

/-- Non-degenerate concrete witness of sorted-array monomial multiplication
`{0, 1} ∪ {1, 2} = {0, 1, 2}` (`xy * yz = xyz`, `main.tex:1022-1025`) with step count `≤ 4`. -/
theorem sortedUnion_xyz_witness :
    sortedUnion ([0, 1] : List ℕ) [1, 2] = [0, 1, 2] ∧
      sortedUnionSteps ([0, 1] : List ℕ) [1, 2] ≤ 4 := by
  simp [sortedUnion, sortedUnionSteps]

end Papers.arxiv_2103_01708
