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

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Penalty Formulations, QUBO, and the Ising Model

This module formalizes Sections 3, 4, and 6.1.2 (Eqs. 1–11 and Codeblock 4) of
M. Zaman, K. Tanahashi, and S. Tanaka, *"PyQUBO: Python Library for Mapping Combinatorial
Optimization Problems to QUBO Form"* (`arXiv:2103.01708`).

## Main definitions

* `Papers.arxiv_2103_01708.IsConstrainedMinimizer`: global minimizer of a cost function over a
  feasible subset of a finite search domain.
* `Papers.arxiv_2103_01708.equalityPenaltyObj`, `inequalityPenaltyObj`,
  `generalizedHamiltonian`: unconstrained penalty reformulations (Eqs. `eq:comb_opt_equality`,
  `eq:comb_opt_inequality`, and `eq:generalized`).
* `Papers.arxiv_2103_01708.spinVal`: the spin encoding `{-1, 1}` aligned with
  `x = (s + 1) / 2` (`Cslib.BitString.bitVal`).
* `Papers.arxiv_2103_01708.isingHamiltonian`, `quboHamiltonian`, `quboMatrix`: graph Ising
  and QUBO Hamiltonians on `SimpleGraph V` and the upper-triangular matrix representation
  (`main.tex:215-265`).
* `Papers.arxiv_2103_01708.quboToIsingField`, `quboToIsingCoupling`, `quboToIsingOffset`:
  repaired QUBO-to-Ising transformation and its inverse.

## Main results

* `isGlobalMinimizer_equalityPenaltyObj_iff`, `isGlobalMinimizer_inequalityPenaltyObj_iff`,
  `isGlobalMinimizer_generalizedHamiltonian_iff`: exact penalty equivalence for sufficiently
  large penalty weight `λ`.
* `quboHamiltonian_eq_sum_le`, `quboHamiltonian_eq_quadraticForm`: equivalence between the
  graph QUBO Hamiltonian and the upper-triangular quadratic form `xᵀ Q x`.
* `qubo_matrix_eval_eq_iff_symmetrized`: two QUBO matrices induce identical energies on
  `{0, 1}^V` iff their symmetrizations `Q + Qᵀ` agree (underlying `assert_qubo_equal`,
  `main.tex:327`).
* `quboHamiltonian_eq_isingHamiltonian_add_offset`, `qubo_ising_minimizers_eq`: exact
  equivalence (up to constant offset) between QUBO and Ising Hamiltonians.
* `quboToIsingFieldLiteral_not_equiv_constant` and
  `orderedEdge_qubo_not_eq_quboMatrix`: compiling witnesses documenting the factor-of-2
  edge-convention discrepancy between Eq. `eq:a_to_h` (`main.tex:240`) and the matrix/PyQUBO
  convention (`main.tex:249-264`, Codeblock 4).
* `simpleExampleHamiltonian_eq_qubo`, `simpleExampleHamiltonian_eq_ising`,
  `simpleExampleHamiltonian_not_minimized_at_single_one`: analysis of `H = (a * b - 1)^2`
  (`main.tex:420-456`).
-/

public section

namespace Papers.arxiv_2103_01708

open Cslib.BitString

/-! ### Section 3 & 4.3: Constrained Optimization and Exact Penalty Methods -/

/-- A point `z` in a finite domain `D` is a constrained minimizer of `f` over `{x ∈ D | P x}`
if it lies in `D`, satisfies `P`, and achieves minimum cost among all feasible points in `D`
(Eq. `eq:comb_opt`, `main.tex:188-191`). -/
def IsConstrainedMinimizer {α : Type*} (D : Finset α) (P : α → Prop)
    (f : α → ℝ) (z : α) : Prop :=
  z ∈ D ∧ P z ∧ ∀ x ∈ D, P x → f z ≤ f x

/-- A point `z` is a global minimizer of `F` over a finite domain `D`. -/
def IsGlobalMinimizer {α : Type*} (D : Finset α) (F : α → ℝ) (z : α) : Prop :=
  z ∈ D ∧ ∀ x ∈ D, F z ≤ F x

/-- Equality-constraint penalty objective `f(z) + λ * (g(z))^2`
(Eq. `eq:comb_opt_equality`, `main.tex:197`). -/
def equalityPenaltyObj {α : Type*} (f : α → ℝ) (g : α → ℤ) (lam : ℝ) (z : α) : ℝ :=
  f z + lam * ((g z : ℝ) ^ 2)

/-- Inequality-constraint penalty objective `f(z) + λ * max(h(z), 0)`
(Eq. `eq:comb_opt_inequality`, `main.tex:202`). -/
def inequalityPenaltyObj {α : Type*} (f : α → ℝ) (h : α → ℤ) (lam : ℝ) (z : α) : ℝ :=
  f z + lam * max (h z : ℝ) 0

/-- Generalized constrained Hamiltonian `H_cost(x) + λ * H_const(x)`
(Eq. `eq:generalized`, `main.tex:274`). -/
def generalizedHamiltonian {α : Type*} (hCost hConst : α → ℝ) (lam : ℝ) (x : α) : ℝ :=
  hCost x + lam * hConst x

/-- Exact penalty equivalence for the generalized Hamiltonian `H_cost + λ * H_const`
(Eq. `eq:generalized`, `main.tex:272-275`). If the feasible set `{x ∈ D | hConst x = 0}` is
nonempty, infeasible states incur penalty at least `δ > 0`, and `λ` strictly exceeds the
cost-improvement margin divided by `δ`, then global minimizers of `H_cost + λ * H_const` over
`D` coincide with constrained minimizers of `H_cost` over `{x ∈ D | hConst x = 0}`. -/
theorem isGlobalMinimizer_generalizedHamiltonian_iff {α : Type*}
    {D : Finset α} {hCost hConst : α → ℝ} {δ lam : ℝ}
    (hδ : 0 < δ)
    (hnonneg : ∀ x ∈ D, 0 ≤ hConst x)
    (hgap : ∀ x ∈ D, hConst x ≠ 0 → δ ≤ hConst x)
    (hfeas : ∃ x₀ ∈ D, hConst x₀ = 0)
    (hlam : ∀ x₀ ∈ D, hConst x₀ = 0 → ∀ x ∈ D, hCost x₀ - hCost x < lam * δ)
    {z : α} :
    IsGlobalMinimizer D (generalizedHamiltonian hCost hConst lam) z ↔
      IsConstrainedMinimizer D (fun x ↦ hConst x = 0) hCost z := by
  constructor
  · rintro ⟨hzD, hmin⟩
    have hconst_zero : hConst z = 0 := by
      by_contra hne
      obtain ⟨x₀, hx₀D, hx₀⟩ := hfeas
      have hle := hmin x₀ hx₀D
      have hmargin := hlam x₀ hx₀D hx₀ z hzD
      have hlam_pos : 0 < lam := by
        have hself := hlam x₀ hx₀D hx₀ x₀ hx₀D
        rw [sub_self] at hself
        exact pos_of_mul_pos_left hself (le_of_lt hδ)
      have hpen : lam * δ ≤ lam * hConst z :=
        mul_le_mul_of_nonneg_left (hgap z hzD hne) (le_of_lt hlam_pos)
      simp only [generalizedHamiltonian, hx₀, mul_zero, add_zero] at hle
      linarith
    refine ⟨hzD, hconst_zero, fun x hxD hx ↦ ?_⟩
    have hle := hmin x hxD
    simp only [generalizedHamiltonian, hconst_zero, hx, mul_zero, add_zero] at hle
    exact hle
  · rintro ⟨hzD, hz0, hmin⟩
    refine ⟨hzD, fun x hxD ↦ ?_⟩
    by_cases hx0 : hConst x = 0
    · simp only [generalizedHamiltonian, hz0, hx0, mul_zero, add_zero]
      exact hmin x hxD hx0
    · have hlam_pos : 0 < lam := by
        have hself := hlam z hzD hz0 z hzD
        rw [sub_self] at hself
        exact pos_of_mul_pos_left hself (le_of_lt hδ)
      have hmargin := hlam z hzD hz0 x hxD
      have hpen : lam * δ ≤ lam * hConst x :=
        mul_le_mul_of_nonneg_left (hgap x hxD hx0) (le_of_lt hlam_pos)
      have hnn := hnonneg x hxD
      simp only [generalizedHamiltonian, hz0, mul_zero, add_zero]
      linarith

/-- Exact penalty equivalence for integer equality constraints `g(z) = 0`
(Eq. `eq:comb_opt_equality`, `main.tex:195-198`): for any finite search domain `D` containing a
feasible point and any penalty coefficient `λ` exceeding the maximum cost spread
`f(x₀) - f(x)`, the unconstrained minimizers of `f(z) + λ * (g(z))^2` coincide with the
constrained minimizers of `f` subject to `g(z) = 0`. -/
theorem isGlobalMinimizer_equalityPenaltyObj_iff {α : Type*}
    {D : Finset α} {f : α → ℝ} {g : α → ℤ} {lam : ℝ}
    (hfeas : ∃ x₀ ∈ D, g x₀ = 0)
    (hlam : ∀ x₀ ∈ D, g x₀ = 0 → ∀ x ∈ D, f x₀ - f x < lam)
    {z : α} :
    IsGlobalMinimizer D (equalityPenaltyObj f g lam) z ↔
      IsConstrainedMinimizer D (fun x ↦ g x = 0) f z := by
  have hzero_iff : ∀ x, ((g x : ℝ) ^ 2) = 0 ↔ g x = 0 := fun x ↦ by simp
  have hgen := isGlobalMinimizer_generalizedHamiltonian_iff
    (D := D) (hCost := f) (hConst := fun x ↦ (g x : ℝ) ^ 2) (δ := 1) (lam := lam)
    (by norm_num)
    (fun x _ ↦ sq_nonneg _)
    (fun x _ hne ↦ by
      have hgx : g x ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have habs : (1 : ℤ) ≤ |g x| := Int.one_le_abs hgx
      have hreal : (1 : ℝ) ≤ |(g x : ℝ)| := by exact_mod_cast habs
      have hsq : (1 : ℝ) ^ 2 ≤ |(g x : ℝ)| ^ 2 := by nlinarith
      simpa [sq_abs] using hsq)
    (by
      obtain ⟨x₀, hx₀D, hx₀⟩ := hfeas
      exact ⟨x₀, hx₀D, (hzero_iff x₀).2 hx₀⟩)
    (fun x₀ hx₀D hx₀ x hxD ↦ by
      rw [mul_one]
      exact hlam x₀ hx₀D ((hzero_iff x₀).1 hx₀) x hxD)
    (z := z)
  have hobj : equalityPenaltyObj f g lam = generalizedHamiltonian f (fun x ↦ (g x : ℝ) ^ 2) lam :=
    rfl
  rw [hobj, hgen]
  simp only [IsConstrainedMinimizer, hzero_iff]

/-- Exact penalty equivalence for integer inequality constraints `h(z) ≤ 0`
(Eq. `eq:comb_opt_inequality`, `main.tex:200-203`): for any finite domain `D` containing a
feasible point and any penalty coefficient `λ` exceeding the maximum cost spread
`f(x₀) - f(x)`, the unconstrained minimizers of `f(z) + λ * max(h(z), 0)` coincide with the
constrained minimizers of `f` subject to `h(z) ≤ 0`. -/
theorem isGlobalMinimizer_inequalityPenaltyObj_iff {α : Type*}
    {D : Finset α} {f : α → ℝ} {h : α → ℤ} {lam : ℝ}
    (hfeas : ∃ x₀ ∈ D, h x₀ ≤ 0)
    (hlam : ∀ x₀ ∈ D, h x₀ ≤ 0 → ∀ x ∈ D, f x₀ - f x < lam)
    {z : α} :
    IsGlobalMinimizer D (inequalityPenaltyObj f h lam) z ↔
      IsConstrainedMinimizer D (fun x ↦ h x ≤ 0) f z := by
  have hzero_iff : ∀ x, max (h x : ℝ) 0 = 0 ↔ h x ≤ 0 := fun x ↦ by
    constructor
    · intro hmax
      have hle : (h x : ℝ) ≤ 0 := hmax ▸ le_max_left (h x : ℝ) 0
      exact_mod_cast hle
    · intro hle
      have hr : (h x : ℝ) ≤ 0 := by exact_mod_cast hle
      exact max_eq_right hr
  have hgen := isGlobalMinimizer_generalizedHamiltonian_iff
    (D := D) (hCost := f) (hConst := fun x ↦ max (h x : ℝ) 0) (δ := 1) (lam := lam)
    (by norm_num)
    (fun x _ ↦ le_max_right _ _)
    (fun x _ hne ↦ by
      have hgt : ¬ h x ≤ 0 := fun hle ↦ hne ((hzero_iff x).2 hle)
      have h1 : (1 : ℤ) ≤ h x := by omega
      have h1r : (1 : ℝ) ≤ (h x : ℝ) := by exact_mod_cast h1
      exact le_trans h1r (le_max_left _ _))
    (by
      obtain ⟨x₀, hx₀D, hx₀⟩ := hfeas
      exact ⟨x₀, hx₀D, (hzero_iff x₀).2 hx₀⟩)
    (fun x₀ hx₀D hx₀ x hxD ↦ by
      rw [mul_one]
      exact hlam x₀ hx₀D ((hzero_iff x₀).1 hx₀) x hxD)
    (z := z)
  have hobj :
      inequalityPenaltyObj f h lam = generalizedHamiltonian f (fun x ↦ max (h x : ℝ) 0) lam :=
    rfl
  rw [hobj, hgen]
  simp only [IsConstrainedMinimizer, hzero_iff]

/-! ### Section 4: Spin/Binary Encoding, Graph Ising Model, QUBO, and Matrix Form -/

/-- Spin value in `{-1, 1}` corresponding to a binary variable via `x = (s + 1) / 2`,
i.e., `s = 2x - 1` (`false ↦ -1`, `true ↦ 1`; `main.tex:216, 237`). -/
def spinVal (b : Bool) : ℝ :=
  2 * bitVal ℝ b - 1

@[simp]
theorem spinVal_false : spinVal false = -1 := by
  norm_num [spinVal, bitVal_false]

@[simp]
theorem spinVal_true : spinVal true = 1 := by
  norm_num [spinVal, bitVal_true]

/-- The spin encoding `spinVal` is the negation of `Cslib.BitString.signVal`. -/
theorem spinVal_eq_neg_signVal (b : Bool) : spinVal b = -signVal b := by
  cases b <;> norm_num [spinVal, bitVal_false, bitVal_true, signVal_false, signVal_true]

/-- Spin-to-binary affine bijection `x = (s + 1) / 2` (`main.tex:237`). -/
theorem bitVal_eq_half_spinVal_add_one (b : Bool) :
    bitVal ℝ b = (spinVal b + 1) / 2 := by
  cases b <;> norm_num [bitVal_false, bitVal_true]

/-- Every spin variable satisfies `s^2 = 1`. -/
theorem spinVal_sq (b : Bool) : spinVal b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Every binary variable satisfies `x^2 = x`. -/
theorem bitVal_sq (b : Bool) : bitVal ℝ b ^ 2 = bitVal ℝ b := by
  cases b <;> norm_num [bitVal_false, bitVal_true]

/-- Helper for lifting a symmetric edge weight function on `SimpleGraph V` to `Sym2 V`. -/
private def symEdgeEval {V : Type*} (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (v : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ w i j * v i * v j, fun i j ↦ by dsimp only; rw [hw i j]; ring⟩

private lemma symEdgeEval_mk {V : Type*} (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (v : V → ℝ) (i j : V) :
    symEdgeEval w hw v s(i, j) = w i j * v i * v j := by
  simp [symEdgeEval]

/-- Double-counting lemma on `SimpleGraph.edgeFinset`: twice the sum of a symmetric function
over unordered edges equals the sum over ordered adjacent vertex pairs `(i, j)`. -/
private lemma two_mul_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, f i j := by
  classical
  have h1 : ∑ d : G.Dart, f d.fst d.snd =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, f i j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun d : G.Dart ↦ d.fst)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib := G.dart_fst_fiber i
    convert congrArg (fun s : Finset G.Dart ↦ ∑ d ∈ s, f d.fst d.snd) hfib |>.trans _ using 1
    rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (congrArg (fun d ↦ d.toProd.2) hab))]
    rw [← Finset.sum_coe_sort (G.neighborFinset i)]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun j ↦
      (SimpleGraph.mem_neighborFinset G i j).symm) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have h2 : ∑ d : G.Dart, f d.fst d.snd =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := fun d : G.Dart ↦ d.edge)
      (fun d _ ↦ SimpleGraph.mem_edgeFinset.2 d.edge_mem)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
        f d.fst d.snd = Sym2.lift ⟨f, hf⟩ e := by
      intro d hd
      have hde : d.edge = e := (Finset.mem_filter.1 hd).2
      rw [← hde]
      exact (Sym2.lift_mk ⟨f, hf⟩ d.fst d.snd).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card = 2 :=
      G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he)
    rw [hcard, nsmul_eq_mul]
    norm_num
  linarith

/-- Rewriting a sum over unordered edges `G.edgeFinset` as a sum over strictly ordered
adjacent pairs `i < j` when `V` carries a linear order. -/
private lemma sum_edgeFinset_eq_sum_lt {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j), f i j := by
  let S : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
  have hsigma : ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j), f i j =
      ∑ p ∈ S, f p.1 p.2 := by
    rw [Finset.sum_filter]
    have hprod : ∑ p : V × V, (if p.1 < p.2 ∧ G.Adj p.1 p.2 then f p.1 p.2 else 0) =
        ∑ i : V, ∑ j : V, (if i < j ∧ G.Adj i j then f i j else 0) :=
      Fintype.sum_prod_type _
    rw [hprod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hsigma]
  symm
  refine Finset.sum_nbij (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have h := (Finset.mem_filter.1 hp).2
    exact SimpleGraph.mem_edgeFinset.2 h.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := (Finset.mem_filter.1 hp₁).2
    have h₂ := (Finset.mem_filter.1 hp₂).2
    rcases Sym2.eq_iff.1 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (lt_trans h₁.1 (hb ▸ ha ▸ h₂.1)) (lt_irrefl _)
  · intro e he
    rcases e with ⟨u, v⟩
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
    have hne : u ≠ v := G.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt, hadj.symm⟩, Sym2.eq_swap⟩
  · intro p _
    exact (Sym2.lift_mk ⟨f, hf⟩ p.1 p.2).symm

/-- The Ising model Hamiltonian on an undirected graph `G = (V, E)`
(Eq. `eq:hamiltonian-graph`, `main.tex:216`):
`H_Ising(s) = ∑ i ∈ V, h_i s_i + ∑ {i, j} ∈ E, J_{ij} s_i s_j`, where `s_i ∈ {-1, 1}`. -/
def isingHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (J : V → V → ℝ) (hJ : ∀ i j, J i j = J j i)
    (s : V → Bool) : ℝ :=
  ∑ i : V, h i * spinVal (s i) + ∑ e ∈ G.edgeFinset, symEdgeEval J hJ (fun i ↦ spinVal (s i)) e

/-- Explicit edge-sum formula for `isingHamiltonian`. -/
theorem isingHamiltonian_eq_sum_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (J : V → V → ℝ) (hJ : ∀ i j, J i j = J j i)
    (s : V → Bool) :
    isingHamiltonian G h J hJ s =
      ∑ i : V, h i * spinVal (s i) +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ J i j * spinVal (s i) * spinVal (s j),
            fun i j ↦ by dsimp only; rw [hJ i j]; ring⟩ e := by
  rfl

/-- The QUBO Hamiltonian on an undirected graph `G = (V, E)` (`main.tex:222`):
`H_QUBO(x) = ∑ i ∈ V, a_i x_i + ∑ {i, j} ∈ E, b_{ij} x_i x_j`, where `x_i ∈ {0, 1}` and
`b_{ij} = b_{ji}`. -/
def quboHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i)
    (x : V → Bool) : ℝ :=
  ∑ i : V, a i * bitVal ℝ (x i) + ∑ e ∈ G.edgeFinset, symEdgeEval b hb (fun i ↦ bitVal ℝ (x i)) e

/-- Explicit edge-sum formula for `quboHamiltonian`. -/
theorem quboHamiltonian_eq_sum_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i)
    (x : V → Bool) :
    quboHamiltonian G a b hb x =
      ∑ i : V, a i * bitVal ℝ (x i) +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ b i j * bitVal ℝ (x i) * bitVal ℝ (x j),
            fun i j ↦ by dsimp only; rw [hb i j]; ring⟩ e := by
  rfl

/-- Upper-triangular QUBO matrix `Q` associated with `(G, a, b)` (`main.tex:249-254`):
`Q_{ii} = a_i`, `Q_{ij} = b_{ij}` when `i < j` and `G.Adj i j`, and `0` otherwise. -/
def quboMatrix {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then a i
    else if i < j ∧ G.Adj i j then b i j
    else 0

/-- Matrix upper-triangular summation identity `H_QUBO(x) = ∑_{i ≤ j} Q_{ij} x_i x_j`
(`main.tex:263`). -/
theorem quboHamiltonian_eq_sum_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i)
    (x : V → Bool) :
    quboHamiltonian G a b hb x =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i ≤ j),
        quboMatrix G a b i j * bitVal ℝ (x i) * bitVal ℝ (x j) := by
  unfold quboHamiltonian
  have hedge := sum_edgeFinset_eq_sum_lt G
    (fun i j ↦ b i j * bitVal ℝ (x i) * bitVal ℝ (x j))
    (fun i j ↦ by rw [hb i j]; ring)
  change ∑ i : V, a i * bitVal ℝ (x i) +
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ b i j * bitVal ℝ (x i) * bitVal ℝ (x j), _⟩ e = _
  rw [hedge, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : Finset.univ.filter (fun j : V ↦ i ≤ j) =
      insert i (Finset.univ.filter (fun j : V ↦ i < j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
    tauto
  rw [hsplit, Finset.sum_insert (by simp)]
  have hdiag : quboMatrix G a b i i * bitVal ℝ (x i) * bitVal ℝ (x i) = a i * bitVal ℝ (x i) := by
    simp only [quboMatrix, Matrix.of_apply, ↓reduceIte]
    calc a i * bitVal ℝ (x i) * bitVal ℝ (x i)
        = a i * bitVal ℝ (x i) ^ 2 := by ring
      _ = a i * bitVal ℝ (x i) := by rw [bitVal_sq]
  rw [hdiag]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : i < j
  · have hne : i ≠ j := ne_of_lt hlt
    by_cases hadj : G.Adj i j
    · simp [quboMatrix, hne, hlt, hadj]
    · simp [quboMatrix, hne, hlt, hadj]
  · simp [hlt]

/-- Quadratic-form matrix identity `H_QUBO(x) = xᵀ Q x` (`main.tex:263`). -/
theorem quboHamiltonian_eq_quadraticForm {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i)
    (x : V → Bool) :
    quboHamiltonian G a b hb x =
      dotProduct (fun i ↦ bitVal ℝ (x i))
        ((quboMatrix G a b).mulVec (fun i ↦ bitVal ℝ (x i))) := by
  rw [quboHamiltonian_eq_sum_le]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hle : i ≤ j
  · simp only [hle, ↓reduceIte]
    ring
  · have hne : i ≠ j := fun h ↦ hle (le_of_eq h)
    have hnotlt : ¬ i < j := fun h ↦ hle (le_of_lt h)
    simp [quboMatrix, hle, hne, hnotlt]

/-- Two QUBO matrices `Q₁` and `Q₂` define the same quadratic energy `xᵀ Q x` on all binary
assignments `x ∈ {0, 1}^V` if and only if their symmetrizations `Q₁ + Q₁.transpose` and
`Q₂ + Q₂.transpose` coincide (justifying the symmetrized equality check `assert_qubo_equal`,
`main.tex:327`). -/
theorem qubo_matrix_eval_eq_iff_symmetrized {V : Type*} [Fintype V]
    (Q₁ Q₂ : Matrix V V ℝ) :
    (∀ x : V → Bool,
      dotProduct (fun i ↦ bitVal ℝ (x i)) (Q₁.mulVec (fun i ↦ bitVal ℝ (x i))) =
      dotProduct (fun i ↦ bitVal ℝ (x i)) (Q₂.mulVec (fun i ↦ bitVal ℝ (x i)))) ↔
    Q₁ + Q₁.transpose = Q₂ + Q₂.transpose := by
  classical
  have heval : ∀ (Q : Matrix V V ℝ) (x : V → Bool),
      dotProduct (fun i ↦ bitVal ℝ (x i)) (Q.mulVec (fun i ↦ bitVal ℝ (x i))) =
        ∑ i : V, ∑ j : V, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j) := fun Q x ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · intro h
    have hdiag : ∀ i : V, Q₁ i i = Q₂ i i := fun i ↦ by
      have hi := h (fun k ↦ decide (k = i))
      rw [heval, heval] at hi
      have hsingle : ∀ (Q : Matrix V V ℝ),
          ∑ a : V, ∑ b : V, Q a b * bitVal ℝ (decide (a = i)) * bitVal ℝ (decide (b = i)) =
            Q i i := fun Q ↦ by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [bitVal_true]
          · intro b _ hbi
            simp [hbi, bitVal_false]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hai, bitVal_false]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simpa [hsingle] using hi
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij
      linarith [hdiag i]
    · have hp := h (fun k ↦ decide (k = i ∨ k = j))
      rw [heval, heval] at hp
      have hpair : ∀ (Q : Matrix V V ℝ),
          ∑ a : V, ∑ b : V, Q a b * bitVal ℝ (decide (a = i ∨ a = j)) *
            bitVal ℝ (decide (b = i ∨ b = j)) =
            Q i i + Q i j + Q j i + Q j j := fun Q ↦ by
        have hsub : ∀ f : V → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
            ∑ k : V, f k = f i + f j := fun f hf ↦ by
          rw [← Finset.sum_subset (s₁ := ({i, j} : Finset V)) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hij]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact hf k hk.1 hk.2
        rw [hsub]
        · rw [hsub (fun b ↦ Q i b * bitVal ℝ (decide (i = i ∨ i = j)) *
            bitVal ℝ (decide (b = i ∨ b = j)))]
          · rw [hsub (fun b ↦ Q j b * bitVal ℝ (decide (j = i ∨ j = j)) *
              bitVal ℝ (decide (b = i ∨ b = j)))]
            · simp [bitVal_true]; ring
            · intro b hbi hbj; simp [hbi, hbj, bitVal_false]
          · intro b hbi hbj; simp [hbi, hbj, bitVal_false]
        · intro a hai haj
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hai, haj, bitVal_false]
      rw [hpair, hpair] at hp
      linarith [hdiag i, hdiag j]
  · intro hsym x
    rw [heval, heval]
    have htwice : ∀ (Q : Matrix V V ℝ),
        2 * ∑ i : V, ∑ j : V, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j) =
          ∑ i : V, ∑ j : V, (Q + Q.transpose) i j * bitVal ℝ (x i) * bitVal ℝ (x j) := fun Q ↦ by
      have hswap : ∑ i : V, ∑ j : V, Q j i * bitVal ℝ (x i) * bitVal ℝ (x j) =
          ∑ i : V, ∑ j : V, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hadd : ∑ i : V, ∑ j : V, (Q + Q.transpose) i j * bitVal ℝ (x i) * bitVal ℝ (x j) =
          ∑ i : V, ∑ j : V, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j) +
          ∑ i : V, ∑ j : V, Q j i * bitVal ℝ (x i) * bitVal ℝ (x j) := by
        simp only [Matrix.add_apply, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib]
      linarith
    have h1 := htwice Q₁
    have h2 := htwice Q₂
    rw [hsym] at h1
    linarith

/-! ### Exact QUBO ↔ Ising Equivalence and Eq. `eq:a_to_h` Formalization Note -/

/-- Repaired linear Ising field induced by a graph QUBO `(G, a, b)` under the unordered-edge
convention (`main.tex:238-244`, matching `main.tex:249-264` and Codeblock 4):
`h_i = a_i / 2 + ∑ j ∈ ∂_i, b_{ij} / 4`. -/
noncomputable def quboToIsingField {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (i : V) : ℝ :=
  a i / 2 + ∑ j ∈ G.neighborFinset i, b i j / 4

/-- Quadratic Ising coupling induced by a graph QUBO `(G, a, b)`
(Eq. `eq:b_to_j`, `main.tex:242`): `J_{ij} = b_{ij} / 4`. -/
noncomputable def quboToIsingCoupling {V : Type*} (b : V → V → ℝ) (i j : V) : ℝ :=
  b i j / 4

/-- Symmetry of the converted Ising coupling `quboToIsingCoupling`. -/
theorem quboToIsingCoupling_symm {V : Type*} (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i) :
    ∀ i j, quboToIsingCoupling b i j = quboToIsingCoupling b j i := fun i j ↦ by
  simp [quboToIsingCoupling, hb i j]

/-- Constant energy offset between the QUBO Hamiltonian and the converted Ising Hamiltonian:
`C = ∑ i ∈ V, a_i / 2 + ∑ {i, j} ∈ E, b_{ij} / 4`. -/
noncomputable def quboToIsingOffset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i) : ℝ :=
  ∑ i : V, a i / 2 +
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ b i j / 4, fun i j ↦ by dsimp only; rw [hb i j]⟩ e

/-- Exact QUBO-to-Ising energy equivalence on an undirected graph `G` (`main.tex:237-244`
with the unordered-edge coefficient `b_{ij} / 4` in `quboToIsingField`). -/
theorem quboHamiltonian_eq_isingHamiltonian_add_offset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i)
    (x : V → Bool) :
    quboHamiltonian G a b hb x =
      isingHamiltonian G (quboToIsingField G a b) (quboToIsingCoupling b)
        (quboToIsingCoupling_symm b hb) x +
      quboToIsingOffset G a b hb := by
  have hlin : ∑ i : V, a i * bitVal ℝ (x i) =
      ∑ i : V, (a i / 2) * spinVal (x i) + ∑ i : V, a i / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bitVal_eq_half_spinVal_add_one]
    ring
  have hcross_dc : 2 * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ b i j / 4 * (spinVal (x i) + spinVal (x j)),
        fun i j ↦ by dsimp only; rw [hb i j]; ring⟩ e =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * (spinVal (x i) + spinVal (x j)) :=
    two_mul_sum_edgeFinset G _ _
  have hcross_sym : ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * spinVal (x j) =
      ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * spinVal (x i) := by
    have hrew : ∀ (g : V → V → ℝ),
        ∑ i : V, ∑ j ∈ G.neighborFinset i, g i j =
          ∑ i : V, ∑ j : V, if G.Adj i j then g i j else 0 := fun g ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    rw [hrew, hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj j i
    · have hadj' : G.Adj i j := hadj.symm
      simp [hadj, hadj', hb j i]
    · have hadj' : ¬ G.Adj i j := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hcross_eq : ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ b i j / 4 * (spinVal (x i) + spinVal (x j)),
        fun i j ↦ by dsimp only; rw [hb i j]; ring⟩ e =
      ∑ i : V, (∑ j ∈ G.neighborFinset i, b i j / 4) * spinVal (x i) := by
    have hsplit : ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * (spinVal (x i) + spinVal (x j)) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * spinVal (x i) +
        ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * spinVal (x j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hmul : ∑ i : V, (∑ j ∈ G.neighborFinset i, b i j / 4) * spinVal (x i) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j / 4 * spinVal (x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    linarith
  have hedge : ∑ e ∈ G.edgeFinset, symEdgeEval b hb (fun i ↦ bitVal ℝ (x i)) e =
      ∑ e ∈ G.edgeFinset, symEdgeEval (quboToIsingCoupling b)
        (quboToIsingCoupling_symm b hb) (fun i ↦ spinVal (x i)) e +
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ b i j / 4 * (spinVal (x i) + spinVal (x j)),
        fun i j ↦ by dsimp only; rw [hb i j]; ring⟩ e +
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j ↦ b i j / 4, fun i j ↦ by dsimp only; rw [hb i j]⟩ e := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases e with ⟨i, j⟩
    simp only [symEdgeEval_mk, Sym2.lift_mk, quboToIsingCoupling]
    rw [bitVal_eq_half_spinVal_add_one, bitVal_eq_half_spinVal_add_one]
    ring
  have hfield : ∑ i : V, quboToIsingField G a b i * spinVal (x i) =
      ∑ i : V, (a i / 2) * spinVal (x i) +
      ∑ i : V, (∑ j ∈ G.neighborFinset i, b i j / 4) * spinVal (x i) := by
    simp only [quboToIsingField, add_mul, Finset.sum_add_distrib]
  unfold quboHamiltonian isingHamiltonian quboToIsingOffset
  linarith

/-- Global minimizers of a QUBO Hamiltonian coincide identically with the global minimizers
of its converted Ising Hamiltonian (`main.tex:237-244`). -/
theorem qubo_ising_minimizers_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (hb : ∀ i j, b i j = b j i)
    (x : V → Bool) :
    (∀ y : V → Bool, quboHamiltonian G a b hb x ≤ quboHamiltonian G a b hb y) ↔
      (∀ y : V → Bool,
        isingHamiltonian G (quboToIsingField G a b) (quboToIsingCoupling b)
          (quboToIsingCoupling_symm b hb) x ≤
        isingHamiltonian G (quboToIsingField G a b) (quboToIsingCoupling b)
          (quboToIsingCoupling_symm b hb) y) := by
  constructor <;> intro h y <;> have hy := h y
  · rw [quboHamiltonian_eq_isingHamiltonian_add_offset,
      quboHamiltonian_eq_isingHamiltonian_add_offset] at hy
    linarith
  · rw [quboHamiltonian_eq_isingHamiltonian_add_offset,
      quboHamiltonian_eq_isingHamiltonian_add_offset]
    linarith

/-- Linear QUBO weights induced by an Ising model `(G, h, J)` via `s_i = 2 x_i - 1`:
`a_i = 2 h_i - 2 ∑ j ∈ ∂_i, J_{ij}`. -/
def isingToQuboLinear {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (J : V → V → ℝ) (i : V) : ℝ :=
  2 * h i - 2 * ∑ j ∈ G.neighborFinset i, J i j

/-- Quadratic QUBO couplings induced by an Ising model `(G, h, J)`: `b_{ij} = 4 J_{ij}`. -/
def isingToQuboQuad {V : Type*} (J : V → V → ℝ) (i j : V) : ℝ :=
  4 * J i j

/-- Symmetry of the converted QUBO coupling `isingToQuboQuad`. -/
theorem isingToQuboQuad_symm {V : Type*} (J : V → V → ℝ) (hJ : ∀ i j, J i j = J j i) :
    ∀ i j, isingToQuboQuad J i j = isingToQuboQuad J j i := fun i j ↦ by
  simp [isingToQuboQuad, hJ i j]

/-- Constant offset converting an Ising Hamiltonian back to QUBO form:
`C = -∑ i ∈ V, h_i + ∑ {i, j} ∈ E, J_{ij}`. -/
def isingToQuboOffset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (J : V → V → ℝ) (hJ : ∀ i j, J i j = J j i) : ℝ :=
  -(∑ i : V, h i) + ∑ e ∈ G.edgeFinset, Sym2.lift ⟨J, hJ⟩ e

/-- Inverse Ising-to-QUBO equivalence identity on any undirected graph `G`. -/
theorem isingHamiltonian_eq_quboHamiltonian_add_offset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : V → ℝ) (J : V → V → ℝ) (hJ : ∀ i j, J i j = J j i)
    (s : V → Bool) :
    isingHamiltonian G h J hJ s =
      quboHamiltonian G (isingToQuboLinear G h J) (isingToQuboQuad J)
        (isingToQuboQuad_symm J hJ) s +
      isingToQuboOffset G h J hJ := by
  have hfwd := quboHamiltonian_eq_isingHamiltonian_add_offset G
    (isingToQuboLinear G h J) (isingToQuboQuad J)
    (isingToQuboQuad_symm J hJ) s
  have hfield : quboToIsingField G (isingToQuboLinear G h J) (isingToQuboQuad J) = h := by
    ext i
    simp only [quboToIsingField, isingToQuboLinear, isingToQuboQuad]
    have hdiv : ∑ j ∈ G.neighborFinset i, 4 * J i j / 4 = ∑ j ∈ G.neighborFinset i, J i j := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiv]
    ring
  have hoff : quboToIsingOffset G (isingToQuboLinear G h J) (isingToQuboQuad J)
      (isingToQuboQuad_symm J hJ) =
      -isingToQuboOffset G h J hJ := by
    unfold quboToIsingOffset isingToQuboOffset isingToQuboLinear isingToQuboQuad
    have hdc := two_mul_sum_edgeFinset G J hJ
    have hlin : ∑ i : V, (2 * h i - 2 * ∑ j ∈ G.neighborFinset i, J i j) / 2 =
        ∑ i : V, h i - ∑ i : V, ∑ j ∈ G.neighborFinset i, J i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hedge : ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j ↦ 4 * J i j / 4, fun i j ↦ by dsimp only; rw [hJ i j]⟩ e =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨J, hJ⟩ e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases e with ⟨i, j⟩
      simp only [Sym2.lift_mk]
      ring
    linarith
  have hising :
      isingHamiltonian G (quboToIsingField G (isingToQuboLinear G h J) (isingToQuboQuad J))
        (quboToIsingCoupling (isingToQuboQuad J))
        (quboToIsingCoupling_symm (isingToQuboQuad J) (isingToQuboQuad_symm J hJ)) s =
      isingHamiltonian G h J hJ s := by
    unfold isingHamiltonian
    rw [hfield]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases e with ⟨i, j⟩
    simp only [symEdgeEval_mk, quboToIsingCoupling, isingToQuboQuad]
    ring
  linarith

/-- Literal Eq. `eq:a_to_h` (`main.tex:240`) linear Ising field formula with `b_{ij} / 2`
instead of `b_{ij} / 4`. -/
noncomputable def quboToIsingFieldLiteral {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (i : V) : ℝ :=
  a i / 2 + ∑ j ∈ G.neighborFinset i, b i j / 2

/-- Formalization Note 1 (counterexample under unordered edges): on `K_2` with `a = 0` and
`b_{01} = b_{10} = -1` (matching `H = (ab - 1)^2 = -ab + 1` in Codeblock 4), the literal
coefficient `b_{ij} / 2` in Eq. `eq:a_to_h` (`main.tex:240`) fails to make
`H_QUBO(x) - H_Ising(s)` constant. -/
theorem quboToIsingFieldLiteral_not_equiv_constant :
    ¬ ∃ C : ℝ, ∀ x : Fin 2 → Bool,
      quboHamiltonian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ _ ↦ -1)
        (fun _ _ ↦ rfl) x =
      isingHamiltonian (⊤ : SimpleGraph (Fin 2))
        (quboToIsingFieldLiteral (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ _ ↦ -1))
        (quboToIsingCoupling (fun _ _ ↦ -1))
        (quboToIsingCoupling_symm (fun _ _ ↦ -1) (fun _ _ ↦ rfl)) x + C := by
  rintro ⟨C, hC⟩
  have h00 := hC (fun _ ↦ false)
  have h11 := hC (fun _ ↦ true)
  have hedge : ((⊤ : SimpleGraph (Fin 2)).edgeFinset : Finset (Sym2 (Fin 2))) = {s(0, 1)} := by
    decide
  have hnb0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have hnb1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  simp only [quboHamiltonian, isingHamiltonian, quboToIsingFieldLiteral, quboToIsingCoupling,
    hedge, Finset.sum_singleton, Fin.sum_univ_two, hnb0, hnb1, symEdgeEval_mk,
    bitVal_false, bitVal_true, spinVal_false, spinVal_true] at h00 h11
  linarith

/-- Ordered-pair QUBO Hamiltonian `∑ i, a_i x_i + ∑ i, ∑ j ∈ ∂_i, b_{ij} x_i x_j`, counting
each undirected edge twice. Under this convention Eq. `eq:a_to_h` holds, but the upper-triangular
matrix identity `xᵀ Q x` (`main.tex:249-264`) fails by a factor of 2 on off-diagonal terms. -/
def orderedEdgeQuboHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℝ) (b : V → V → ℝ) (x : V → Bool) : ℝ :=
  ∑ i : V, a i * bitVal ℝ (x i) +
    ∑ i : V, ∑ j ∈ G.neighborFinset i, b i j * bitVal ℝ (x i) * bitVal ℝ (x j)

/-- Formalization Note 1 (companion inconsistency check): if edge sums are instead read over
ordered adjacent pairs so that literal Eq. `eq:a_to_h` (`main.tex:240`) holds, then the
matrix identity `H_QUBO(x) = xᵀ Q x` with `Q_{ij} = b_{ij}` for `i < j` (`main.tex:249-264`)
fails on the same `K_2` instance at `x = (1, 1)`. -/
theorem orderedEdge_qubo_not_eq_quboMatrix :
    orderedEdgeQuboHamiltonian (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ _ ↦ -1)
      (fun _ ↦ true) ≠
    dotProduct (fun i : Fin 2 ↦ bitVal ℝ ((fun _ ↦ true) i))
      ((quboMatrix (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 0) (fun _ _ ↦ -1)).mulVec
        (fun i : Fin 2 ↦ bitVal ℝ ((fun _ ↦ true) i))) := by
  have hnb0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have hnb1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  have hlt : (0 : Fin 2) < 1 := by decide
  have hnlt : ¬ ((1 : Fin 2) < 0) := by decide
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [orderedEdgeQuboHamiltonian, dotProduct, Matrix.mulVec, quboMatrix, Matrix.of_apply,
    Fin.sum_univ_two, hnb0, hnb1, Finset.sum_singleton, bitVal_true, SimpleGraph.top_adj,
    hne01, hne10, hlt, hnlt, ↓reduceIte]
  norm_num

/-! ### Section 6.1.2 & Codeblock 4: The Example `H = (a b - 1)^2` -/

/-- Simple two-variable example Hamiltonian `H(a, b) = (a b - 1)^2`
(Eq. `eq:simple`, `main.tex:423`). -/
def simpleExampleHamiltonian (a b : Bool) : ℝ :=
  (bitVal ℝ a * bitVal ℝ b - 1) ^ 2

/-- Expanded QUBO form of `H = (a b - 1)^2` matching Codeblock 4 (`main.tex:448-451`):
coefficient `-1` on `a b` and offset `1`. -/
theorem simpleExampleHamiltonian_eq_qubo (a b : Bool) :
    simpleExampleHamiltonian a b = -bitVal ℝ a * bitVal ℝ b + 1 := by
  cases a <;> cases b <;> norm_num [simpleExampleHamiltonian, bitVal_false, bitVal_true]

/-- Converted Ising form of `H = (a b - 1)^2` matching Codeblock 4 (`main.tex:452-456`):
`h_a = h_b = -0.25`, `J_{ab} = -0.25`, and offset `0.75`. -/
theorem simpleExampleHamiltonian_eq_ising (a b : Bool) :
    simpleExampleHamiltonian a b =
      (-0.25) * spinVal a + (-0.25) * spinVal b + (-0.25) * spinVal a * spinVal b + 0.75 := by
  cases a <;> cases b <;>
    norm_num [simpleExampleHamiltonian, bitVal_false, bitVal_true, spinVal_false, spinVal_true]

/-- Exact minimizer characterization of `H = (a b - 1)^2`: nonnegativity and zero energy
iff both `a = true` and `b = true`. -/
theorem simpleExampleHamiltonian_eq_zero_iff (a b : Bool) :
    simpleExampleHamiltonian a b = 0 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> norm_num [simpleExampleHamiltonian, bitVal_false, bitVal_true]

/-- Formalization Note 2 (`main.tex:420`): `H(a, b) = (a b - 1)^2` has energy `1 > 0` when
exactly one of `a` or `b` is `1`, so it is minimized uniquely at `(1, 1)` rather than when
one of `a` or `b` is `1`. -/
theorem simpleExampleHamiltonian_not_minimized_at_single_one :
    simpleExampleHamiltonian true false = 1 ∧
      simpleExampleHamiltonian false true = 1 ∧
      simpleExampleHamiltonian true true = 0 := by
  norm_num [simpleExampleHamiltonian, bitVal_false, bitVal_true]

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness on `K_3` confirming that the penalty equivalence and
QUBO-Ising theorems are jointly inhabited with nontrivial linear and quadratic weights. -/
theorem qubo_ising_nondegenerate_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let a : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -2 else 3
    let b : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 2
    let x : Fin 3 → Bool := fun i ↦ decide (i ≠ 1)
    quboHamiltonian G a b (fun i j ↦ by by_cases h : i = j <;> simp [b, h, eq_comm]) x = 6 ∧
      quboToIsingOffset G a b (fun i j ↦ by by_cases h : i = j <;> simp [b, h, eq_comm]) = 5 / 2 :=
  by
  have hedge : ((⊤ : SimpleGraph (Fin 3)).edgeFinset : Finset (Sym2 (Fin 3))) =
      {s(0, 1), s(0, 2), s(1, 2)} := by decide
  constructor
  · simp only [quboHamiltonian, hedge]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.sum_univ_three, symEdgeEval_mk]
    norm_num [bitVal_true, bitVal_false]
  · simp only [quboToIsingOffset, hedge]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.sum_univ_three, Sym2.lift_mk]
    norm_num

end Papers.arxiv_2103_01708
